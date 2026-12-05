module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "Systematic
   Extraction of Exact Yang-Mills Solutions via Algebraic Tensor Ring Decomposition",
   arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06379.LieSu2
public import Papers.arxiv_2605_06379.TensorRingAlgebra
public import Papers.arxiv_2605_06379.YangMillsDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Exact Relativistic `SU(2)` Color Waves and Elliptic Ring Bifurcation

Formalization of Section III (`\label{sec:color_waves}`) of `Ring-Method-v4.tex` and Section I
(`\label{sec:sm_su2_waves}`) of `R-M-SM-v2.tex` (`arXiv:2605.06379v1`):

1. **Traveling-wave ansatz** (`su2WavePhase`, `su2WaveOmega`, `su2WaveK`, `su2WaveGamma`,
   `su2WaveAnsatz`), Maurer-Cartan background connection, and explicit field strengths `F_{μν}`.
2. **Yang-Mills differential ideals** (`ymCurrent_su2WaveAnsatz_{0,1,2,3}`), kinematic locking
   `K = -(ω / k) Ω` (`su2Wave_kinematic_locking`), unconditional sufficiency from the 3-ODE system
   (`isYangMillsSolution_su2WaveAnsatz_of_odes`), and `C²` equivalence
   (`isYangMillsSolution_su2WaveAnsatz_iff`).
3. **Elliptic ring bifurcation** (`su2Wave_elliptic_bifurcation_iff`) in `EllipticRing lam E0` into
   Branches A, B, and C, timelike dispersion `k² < ω²`, and global 4D `IsYangMillsSolution`
   realizations via `ellipticWaveProfile` (`su2WaveBranch{A,B,C}Ansatz`).
4. **Energy-momentum tensor and sum rule**: explicit `ρ = T₀₀` and `S_z = T^{03}` for Branches A,
   B, and C, spacetime constancy of Branch B, strict energy-density positivity, and
   `(1 / 2) ρ_A + ρ_C = ρ_B`, `(1 / 2) S_{z,A} + S_{z,C} = S_{z,B}` (`energyMomentum_sumRule`).

## Main declarations

* `Papers.«arxiv-2605.06379».su2WavePhase`, `Papers.«arxiv-2605.06379».su2WaveOmega`,
  `Papers.«arxiv-2605.06379».su2WaveK`, `Papers.«arxiv-2605.06379».su2WaveGamma`,
  `Papers.«arxiv-2605.06379».su2WaveAnsatz`
* `Papers.«arxiv-2605.06379».ymFieldStrength_su2WaveAnsatz_01`,
  `Papers.«arxiv-2605.06379».ymCurrent_su2WaveAnsatz_0`,
  `Papers.«arxiv-2605.06379».su2Wave_kinematic_locking`,
  `Papers.«arxiv-2605.06379».isYangMillsSolution_su2WaveAnsatz_of_odes`,
  `Papers.«arxiv-2605.06379».isYangMillsSolution_su2WaveAnsatz_iff`
* `Papers.«arxiv-2605.06379».su2Wave_elliptic_bifurcation_iff`,
  `Papers.«arxiv-2605.06379».su2WaveBranchAAnsatz`,
  `Papers.«arxiv-2605.06379».su2WaveBranchBAnsatz`,
  `Papers.«arxiv-2605.06379».su2WaveBranchCAnsatz`,
  `Papers.«arxiv-2605.06379».isYangMillsSolution_su2WaveBranchA`,
  `Papers.«arxiv-2605.06379».isYangMillsSolution_su2WaveBranchB`,
  `Papers.«arxiv-2605.06379».isYangMillsSolution_su2WaveBranchC`
* `Papers.«arxiv-2605.06379».ymEnergyMomentum_00_branchA`,
  `Papers.«arxiv-2605.06379».ymEnergyMomentum_00_branchB`,
  `Papers.«arxiv-2605.06379».ymEnergyMomentum_00_branchC`,
  `Papers.«arxiv-2605.06379».ymEnergyMomentum_branchB_const`,
  `Papers.«arxiv-2605.06379».branch_energyDensity_pos`,
  `Papers.«arxiv-2605.06379».energyMomentum_sumRule`

## Source correspondence

`Ring-Method-v4.tex` (`arXiv:2605.06379v1`) Section III
(`\label{sec:color_waves}`, lines 109–201) and `R-M-SM-v2.tex` Section I
(`\label{sec:sm_su2_waves}`, lines 42–205).
-/

public section

namespace Papers.arxiv_2605_06379

open Complex Matrix LieAlgebra.Unitary
open scoped Matrix Matrix.Norms.Elementwise Papers.arxiv_2605_06379

/-! ### Traveling-wave phase, longitudinal deformations, and `su(2)` ansatz -/

/-- Traveling-wave phase coordinate `v(x) = k x₃ - ω x₀` (`k z - ω t`) on 4D spacetime. -/
def su2WavePhase (ω k : ℝ) (x : Fin 4 → ℝ) : ℝ := k * x 3 - ω * x 0
theorem su2WavePhase_def (ω k : ℝ) : su2WavePhase ω k = fun x ↦ k * x 3 - ω * x 0 := by
  unfold su2WavePhase; rfl
@[simp] theorem su2WavePhase_apply (ω k : ℝ) (x : Fin 4 → ℝ) :
    su2WavePhase ω k x = k * x 3 - ω * x 0 := by unfold su2WavePhase; rfl

/-- Longitudinal temporal deformation `Ω(v) = c₀(v) + ω`. -/
def su2WaveOmega (ω : ℝ) (c0 : ℝ → ℝ) (v : ℝ) : ℝ := c0 v + ω
theorem su2WaveOmega_def (ω : ℝ) (c0 : ℝ → ℝ) : su2WaveOmega ω c0 = fun v ↦ c0 v + ω := by
  unfold su2WaveOmega; rfl
@[simp] theorem su2WaveOmega_apply (ω : ℝ) (c0 : ℝ → ℝ) (v : ℝ) :
    su2WaveOmega ω c0 v = c0 v + ω := by unfold su2WaveOmega; rfl

/-- Longitudinal spatial deformation `K(v) = c₃(v) - k`. -/
def su2WaveK (k : ℝ) (c3 : ℝ → ℝ) (v : ℝ) : ℝ := c3 v - k
theorem su2WaveK_def (k : ℝ) (c3 : ℝ → ℝ) : su2WaveK k c3 = fun v ↦ c3 v - k := by
  unfold su2WaveK; rfl
@[simp] theorem su2WaveK_apply (k : ℝ) (c3 : ℝ → ℝ) (v : ℝ) :
    su2WaveK k c3 v = c3 v - k := by unfold su2WaveK; rfl

/-- Geometric coupling constant `γ = (ω² - k²) / k²`. -/
noncomputable def su2WaveGamma (ω k : ℝ) : ℝ := (ω ^ 2 - k ^ 2) / k ^ 2
theorem su2WaveGamma_def (ω k : ℝ) : su2WaveGamma ω k = (ω ^ 2 - k ^ 2) / k ^ 2 := by
  unfold su2WaveGamma; rfl

/-- Relativistic `su(2)` color-wave ansatz in the locally rotated frame `{T₁(v), T₂(v), T₃}`. -/
noncomputable def su2WaveAnsatz (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) :
    Fin 4 → (Fin 4 → ℝ) → su (Fin 2)
  | 0, x => c0 (su2WavePhase ω k x) • su2Gen 2
  | 1, x => c1 (su2WavePhase ω k x) • su2RotT1 (su2WavePhase ω k x)
  | 2, x => c2 (su2WavePhase ω k x) • su2RotT2 (su2WavePhase ω k x)
  | 3, x => c3 (su2WavePhase ω k x) • su2Gen 2

theorem su2WaveAnsatz_def (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 = fun μ x ↦ match μ with
      | 0 => c0 (su2WavePhase ω k x) • su2Gen 2
      | 1 => c1 (su2WavePhase ω k x) • su2RotT1 (su2WavePhase ω k x)
      | 2 => c2 (su2WavePhase ω k x) • su2RotT2 (su2WavePhase ω k x)
      | 3 => c3 (su2WavePhase ω k x) • su2Gen 2 := by
  ext μ x; fin_cases μ <;> unfold su2WaveAnsatz <;> rfl

@[simp] theorem su2WaveAnsatz_zero (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 0 x = c0 (su2WavePhase ω k x) • su2Gen 2 := by
  unfold su2WaveAnsatz; rfl
@[simp] theorem su2WaveAnsatz_one (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 1 x =
      c1 (su2WavePhase ω k x) • su2RotT1 (su2WavePhase ω k x) := by unfold su2WaveAnsatz; rfl
@[simp] theorem su2WaveAnsatz_two (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 2 x =
      c2 (su2WavePhase ω k x) • su2RotT2 (su2WavePhase ω k x) := by unfold su2WaveAnsatz; rfl
@[simp] theorem su2WaveAnsatz_three (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 3 x = c3 (su2WavePhase ω k x) • su2Gen 2 := by
  unfold su2WaveAnsatz; rfl

@[simp] theorem deriv_su2WaveOmega (ω : ℝ) (c0 : ℝ → ℝ) :
    deriv (su2WaveOmega ω c0) = deriv c0 :=
  funext fun t ↦ by rw [su2WaveOmega_def, deriv_add_const]

@[simp] theorem deriv_su2WaveK (k : ℝ) (c3 : ℝ → ℝ) :
    deriv (su2WaveK k c3) = deriv c3 :=
  funext fun t ↦ by rw [su2WaveK_def, deriv_sub_const]

/-! ### Private traveling-wave calculus helpers -/

private lemma waveVec_zero (ω k : ℝ) : (![-ω, 0, 0, k] : Fin 4 → ℝ) 0 = -ω := rfl
private lemma waveVec_three (ω k : ℝ) : (![-ω, 0, 0, k] : Fin 4 → ℝ) 3 = k := rfl

private lemma su2WavePhase_eq_sum (ω k : ℝ) (x : Fin 4 → ℝ) :
    su2WavePhase ω k x = ∑ i : Fin 4, ![-ω, 0, 0, k] i * x i := by
  simp [Fin.sum_univ_four, su2WavePhase_apply]; ring

private lemma partialDeriv_comp_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω k : ℝ} {g : ℝ → E} {x : Fin 4 → ℝ} (hg : DifferentiableAt ℝ g (su2WavePhase ω k x))
    (μ : Fin 4) :
    partialDeriv μ (fun y ↦ g (su2WavePhase ω k y)) x =
      (![-ω, 0, 0, k] μ) • deriv g (su2WavePhase ω k x) := by
  have h1 : (fun y ↦ g (su2WavePhase ω k y)) =
      fun y ↦ g (∑ i : Fin 4, ![-ω, 0, 0, k] i * y i) :=
    funext fun y ↦ congrArg g (su2WavePhase_eq_sum ω k y)
  have hg' : DifferentiableAt ℝ g (∑ i : Fin 4, ![-ω, 0, 0, k] i * x i) := by
    rwa [← su2WavePhase_eq_sum]
  have h2 := partialDeriv_comp_affine (μ := μ) hg'
  rw [h1, h2, ← su2WavePhase_eq_sum]

private lemma su2WavePhase_update_one (ω k : ℝ) (x : Fin 4 → ℝ) (s : ℝ) :
    su2WavePhase ω k (Function.update x 1 s) = su2WavePhase ω k x := by
  simp [su2WavePhase_apply, Function.update]

private lemma su2WavePhase_update_two (ω k : ℝ) (x : Fin 4 → ℝ) (s : ℝ) :
    su2WavePhase ω k (Function.update x 2 s) = su2WavePhase ω k x := by
  simp [su2WavePhase_apply, Function.update]

private lemma partialDeriv_spatial_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (h : ∀ s : ℝ, F (Function.update x 1 s) = F x) :
    partialDeriv 1 F x = 0 := by
  rw [partialDeriv_def, show (fun s ↦ F (Function.update x 1 s)) = fun _ ↦ F x from funext h,
    deriv_const']

private lemma partialDeriv_spatial_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (h : ∀ s : ℝ, F (Function.update x 2 s) = F x) :
    partialDeriv 2 F x = 0 := by
  rw [partialDeriv_def, show (fun s ↦ F (Function.update x 2 s)) = fun _ ↦ F x from funext h,
    deriv_const']

private lemma partialDeriv_phase_gen2 {ω k : ℝ} {c : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c (su2WavePhase ω k x)) (μ : Fin 4) :
    partialDeriv μ (fun y ↦ c (su2WavePhase ω k y) • su2Gen 2) x =
      (![-ω, 0, 0, k] μ * deriv c (su2WavePhase ω k x)) • su2Gen 2 := by
  have hd : HasDerivAt (fun t ↦ c t • su2Gen 2) (deriv c (su2WavePhase ω k x) • su2Gen 2)
      (su2WavePhase ω k x) := hc.hasDerivAt.smul_const (su2Gen 2)
  rw [partialDeriv_comp_phase hd.differentiableAt μ, hd.deriv, smul_smul]

private lemma partialDeriv_phase_rotT1 {ω k : ℝ} {c : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c (su2WavePhase ω k x)) (μ : Fin 4) :
    partialDeriv μ (fun y ↦ c (su2WavePhase ω k y) • su2RotT1 (su2WavePhase ω k y)) x =
      (![-ω, 0, 0, k] μ) • (deriv c (su2WavePhase ω k x) • su2RotT1 (su2WavePhase ω k x) -
        c (su2WavePhase ω k x) • su2RotT2 (su2WavePhase ω k x)) := by
  have hd : HasDerivAt (fun t ↦ c t • su2RotT1 t)
      (deriv c (su2WavePhase ω k x) • su2RotT1 (su2WavePhase ω k x) -
        c (su2WavePhase ω k x) • su2RotT2 (su2WavePhase ω k x)) (su2WavePhase ω k x) :=
    (hc.hasDerivAt.smul (hasDerivAt_su2RotT1 _)).congr_deriv (by module)
  rw [partialDeriv_comp_phase hd.differentiableAt μ, hd.deriv]

private lemma partialDeriv_phase_rotT2 {ω k : ℝ} {c : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c (su2WavePhase ω k x)) (μ : Fin 4) :
    partialDeriv μ (fun y ↦ c (su2WavePhase ω k y) • su2RotT2 (su2WavePhase ω k y)) x =
      (![-ω, 0, 0, k] μ) • (deriv c (su2WavePhase ω k x) • su2RotT2 (su2WavePhase ω k x) +
        c (su2WavePhase ω k x) • su2RotT1 (su2WavePhase ω k x)) := by
  have hd : HasDerivAt (fun t ↦ c t • su2RotT2 t)
      (deriv c (su2WavePhase ω k x) • su2RotT2 (su2WavePhase ω k x) +
        c (su2WavePhase ω k x) • su2RotT1 (su2WavePhase ω k x)) (su2WavePhase ω k x) :=
    (hc.hasDerivAt.smul (hasDerivAt_su2RotT2 _)).congr_deriv (by module)
  rw [partialDeriv_comp_phase hd.differentiableAt μ, hd.deriv]

private lemma partialDeriv_phase_rotCombo {ω k : ℝ} {f g : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (su2WavePhase ω k x))
    (hg : DifferentiableAt ℝ g (su2WavePhase ω k x)) (μ : Fin 4) :
    partialDeriv μ (fun y ↦ f (su2WavePhase ω k y) • su2RotT1 (su2WavePhase ω k y) +
        g (su2WavePhase ω k y) • su2RotT2 (su2WavePhase ω k y)) x =
      (![-ω, 0, 0, k] μ) •
        ((deriv f (su2WavePhase ω k x) + g (su2WavePhase ω k x)) •
            su2RotT1 (su2WavePhase ω k x) +
          (deriv g (su2WavePhase ω k x) - f (su2WavePhase ω k x)) •
            su2RotT2 (su2WavePhase ω k x)) := by
  have hd : HasDerivAt (fun t ↦ f t • su2RotT1 t + g t • su2RotT2 t)
      ((deriv f (su2WavePhase ω k x) + g (su2WavePhase ω k x)) • su2RotT1 (su2WavePhase ω k x) +
        (deriv g (su2WavePhase ω k x) - f (su2WavePhase ω k x)) • su2RotT2 (su2WavePhase ω k x))
      (su2WavePhase ω k x) :=
    ((hf.hasDerivAt.smul (hasDerivAt_su2RotT1 (su2WavePhase ω k x))).add
      (hg.hasDerivAt.smul (hasDerivAt_su2RotT2 (su2WavePhase ω k x)))).congr_deriv (by module)
  rw [partialDeriv_comp_phase hd.differentiableAt μ, hd.deriv]

/-- Maurer-Cartan pure-gauge skeleton for `U(x) = exp(v(x) T₃)`:
`A_μ^{vac} = (![-ω, 0, 0, k] μ) • T₃`. -/
theorem maurerCartanConn_su2WaveExp (ω k : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    maurerCartanConn (fun y ↦ su2Exp (su2WavePhase ω k y)) μ x =
      (![-ω, 0, 0, k] μ) • (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [maurerCartanConn_def]
  have hd := hasDerivAt_su2Exp (su2WavePhase ω k x)
  rw [partialDeriv_comp_phase hd.differentiableAt μ, hd.deriv, Matrix.mul_smul,
    ← Matrix.mul_assoc, su2Exp_conjTranspose, su2Exp_neg_mul_su2Exp, Matrix.one_mul]

/-- Spacetime partial derivatives of the rotated basis `T₁(v(x))`. -/
theorem partialDeriv_su2RotT1_phase (ω k : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ su2RotT1 (su2WavePhase ω k y)) x =
      (-![-ω, 0, 0, k] μ) • su2RotT2 (su2WavePhase ω k x) := by
  have hd := hasDerivAt_su2RotT1 (su2WavePhase ω k x)
  rw [partialDeriv_comp_phase hd.differentiableAt μ, hd.deriv, smul_neg, neg_smul]

/-- Spacetime partial derivatives of the rotated basis `T₂(v(x))`. -/
theorem partialDeriv_su2RotT2_phase (ω k : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ su2RotT2 (su2WavePhase ω k y)) x =
      (![-ω, 0, 0, k] μ) • su2RotT1 (su2WavePhase ω k x) := by
  have hd := hasDerivAt_su2RotT2 (su2WavePhase ω k x)
  rw [partialDeriv_comp_phase hd.differentiableAt μ, hd.deriv]

/-! ### Explicit non-Abelian field strength components -/

private lemma su2WaveAnsatz_fun0 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 0 = fun y ↦ c0 (su2WavePhase ω k y) • su2Gen 2 :=
  funext (su2WaveAnsatz_zero ω k c0 c1 c2 c3)
private lemma su2WaveAnsatz_fun1 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 1 =
      fun y ↦ c1 (su2WavePhase ω k y) • su2RotT1 (su2WavePhase ω k y) :=
  funext (su2WaveAnsatz_one ω k c0 c1 c2 c3)
private lemma su2WaveAnsatz_fun2 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 2 =
      fun y ↦ c2 (su2WavePhase ω k y) • su2RotT2 (su2WavePhase ω k y) :=
  funext (su2WaveAnsatz_two ω k c0 c1 c2 c3)
private lemma su2WaveAnsatz_fun3 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) :
    su2WaveAnsatz ω k c0 c1 c2 c3 3 = fun y ↦ c3 (su2WavePhase ω k y) • su2Gen 2 :=
  funext (su2WaveAnsatz_three ω k c0 c1 c2 c3)

/-- Explicit covariant `F_{01}` (`F_{tx}`) color-electric field strength for `su2WaveAnsatz`. -/
theorem ymFieldStrength_su2WaveAnsatz_01 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hc1 : DifferentiableAt ℝ c1 (su2WavePhase ω k x)) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 0 1 x =
      (-ω * deriv c1 (su2WavePhase ω k x)) • su2RotT1 (su2WavePhase ω k x) +
        (su2WaveOmega ω c0 (su2WavePhase ω k x) * c1 (su2WavePhase ω k x)) •
          su2RotT2 (su2WavePhase ω k x) := by
  rw [ymFieldStrength_def, su2WaveAnsatz_fun1, su2WaveAnsatz_fun0, partialDeriv_phase_rotT1 hc1 0,
    partialDeriv_spatial_one fun s ↦ by simp only [su2WavePhase_update_one], waveVec_zero]
  simp only [smul_lie, lie_smul, su2Gen2_bracket_su2RotT1, su2WaveOmega_apply]; module

/-- Explicit covariant `F_{02}` (`F_{ty}`) color-electric field strength for `su2WaveAnsatz`. -/
theorem ymFieldStrength_su2WaveAnsatz_02 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hc2 : DifferentiableAt ℝ c2 (su2WavePhase ω k x)) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 0 2 x =
      (-(su2WaveOmega ω c0 (su2WavePhase ω k x) * c2 (su2WavePhase ω k x))) •
          su2RotT1 (su2WavePhase ω k x) +
        (-ω * deriv c2 (su2WavePhase ω k x)) • su2RotT2 (su2WavePhase ω k x) := by
  rw [ymFieldStrength_def, su2WaveAnsatz_fun2, su2WaveAnsatz_fun0, partialDeriv_phase_rotT2 hc2 0,
    partialDeriv_spatial_two fun s ↦ by simp only [su2WavePhase_update_two], waveVec_zero]
  simp only [smul_lie, lie_smul, su2Gen2_bracket_su2RotT2, su2WaveOmega_apply]; module

/-- Explicit covariant `F_{03}` (`F_{tz}`) longitudinal electric field strength. -/
theorem ymFieldStrength_su2WaveAnsatz_03 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hc0 : DifferentiableAt ℝ c0 (su2WavePhase ω k x))
    (hc3 : DifferentiableAt ℝ c3 (su2WavePhase ω k x)) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 0 3 x =
      (-(ω * deriv (su2WaveK k c3) (su2WavePhase ω k x) +
          k * deriv (su2WaveOmega ω c0) (su2WavePhase ω k x))) • su2Gen 2 := by
  rw [ymFieldStrength_def, su2WaveAnsatz_fun3, su2WaveAnsatz_fun0, partialDeriv_phase_gen2 hc3 0,
    partialDeriv_phase_gen2 hc0 3, waveVec_zero, waveVec_three]
  simp only [smul_lie, lie_smul, lie_self, smul_zero, add_zero, deriv_su2WaveK,
    deriv_su2WaveOmega]
  module

/-- Explicit covariant `F_{31}` (`F_{zx}`) color-magnetic field strength for `su2WaveAnsatz`. -/
theorem ymFieldStrength_su2WaveAnsatz_31 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hc1 : DifferentiableAt ℝ c1 (su2WavePhase ω k x)) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 3 1 x =
      (k * deriv c1 (su2WavePhase ω k x)) • su2RotT1 (su2WavePhase ω k x) +
        (su2WaveK k c3 (su2WavePhase ω k x) * c1 (su2WavePhase ω k x)) •
          su2RotT2 (su2WavePhase ω k x) := by
  rw [ymFieldStrength_def, su2WaveAnsatz_fun1, su2WaveAnsatz_fun3, partialDeriv_phase_rotT1 hc1 3,
    partialDeriv_spatial_one fun s ↦ by simp only [su2WavePhase_update_one], waveVec_three]
  simp only [smul_lie, lie_smul, su2Gen2_bracket_su2RotT1, su2WaveK_apply]; module

/-- Antisymmetry relation `F_{13} = -F_{31}` for `su2WaveAnsatz`. -/
theorem ymFieldStrength_su2WaveAnsatz_13 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 1 3 x =
      -(ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 3 1 x) :=
  ymFieldStrength_swap _ 3 1 x

/-- Explicit covariant `F_{23}` (`F_{yz}`) color-magnetic field strength for `su2WaveAnsatz`. -/
theorem ymFieldStrength_su2WaveAnsatz_23 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hc2 : DifferentiableAt ℝ c2 (su2WavePhase ω k x)) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 2 3 x =
      (su2WaveK k c3 (su2WavePhase ω k x) * c2 (su2WavePhase ω k x)) •
          su2RotT1 (su2WavePhase ω k x) +
        (-k * deriv c2 (su2WavePhase ω k x)) • su2RotT2 (su2WavePhase ω k x) := by
  rw [ymFieldStrength_def, su2WaveAnsatz_fun3, su2WaveAnsatz_fun2,
    partialDeriv_spatial_two fun s ↦ by simp only [su2WavePhase_update_two],
    partialDeriv_phase_rotT2 hc2 3, waveVec_three]
  simp only [smul_lie, lie_smul, su2RotT2_bracket_su2Gen2, su2WaveK_apply]; module

/-- Antisymmetry relation `F_{32} = -F_{23}` for `su2WaveAnsatz`. -/
theorem ymFieldStrength_su2WaveAnsatz_32 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 3 2 x =
      -(ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 2 3 x) :=
  ymFieldStrength_swap _ 2 3 x

/-- Explicit covariant `F_{12}` (`F_{xy}`) color-magnetic field strength for `su2WaveAnsatz`. -/
theorem ymFieldStrength_su2WaveAnsatz_12 (ω k : ℝ) (c0 c1 c2 c3 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 1 2 x =
      (c1 (su2WavePhase ω k x) * c2 (su2WavePhase ω k x)) • su2Gen 2 := by
  rw [ymFieldStrength_def, su2WaveAnsatz_fun2, su2WaveAnsatz_fun1,
    partialDeriv_spatial_one fun s ↦ by simp only [su2WavePhase_update_one],
    partialDeriv_spatial_two fun s ↦ by simp only [su2WavePhase_update_two]]
  simp only [sub_self, zero_add, smul_lie, lie_smul, su2RotT1_bracket_su2RotT2, smul_smul]
  rw [mul_comm]

/-! ### Yang-Mills current, kinematic locking, and ODE equivalence -/

private lemma contra_zero_pos {A : Fin 4 → (Fin 4 → ℝ) → su (Fin 2)} {ν : Fin 4} (hν : ν ≠ 0)
    (x : Fin 4 → ℝ) : ymContravariantField A 0 ν x = -ymFieldStrength A 0 ν x := by
  rw [ymContravariantField_eq, minkowskiEta_zero_zero, minkowskiEta_diag_ne_zero hν, one_mul,
    neg_one_smul]

private lemma contra_pos_zero {A : Fin 4 → (Fin 4 → ℝ) → su (Fin 2)} {μ : Fin 4} (hμ : μ ≠ 0)
    (x : Fin 4 → ℝ) : ymContravariantField A μ 0 x = ymFieldStrength A 0 μ x := by
  rw [ymContravariantField_swap, contra_zero_pos hμ, neg_neg]

private lemma contra_pos_pos {A : Fin 4 → (Fin 4 → ℝ) → su (Fin 2)} {μ ν : Fin 4} (hμ : μ ≠ 0)
    (hν : ν ≠ 0) (x : Fin 4 → ℝ) : ymContravariantField A μ ν x = ymFieldStrength A μ ν x := by
  rw [ymContravariantField_eq, minkowskiEta_diag_ne_zero hμ, minkowskiEta_diag_ne_zero hν,
    mul_neg_one, neg_neg, one_smul]

/-- Explicit `ν = 0` (`t`) longitudinal Yang-Mills current `(D_μ F^{μ0})(x)` (`I_t`). -/
theorem ymCurrent_su2WaveAnsatz_0 (ω k : ℝ) {c0 c1 c2 c3 : ℝ → ℝ}
    (hc0 : Differentiable ℝ c0) (hc0' : Differentiable ℝ (deriv c0))
    (hc1 : Differentiable ℝ c1) (hc2 : Differentiable ℝ c2)
    (hc3 : Differentiable ℝ c3) (hc3' : Differentiable ℝ (deriv c3)) (x : Fin 4 → ℝ) :
    ymCurrent (su2WaveAnsatz ω k c0 c1 c2 c3) 0 x =
      (-(k * (ω * deriv (deriv (su2WaveK k c3)) (su2WavePhase ω k x) +
          k * deriv (deriv (su2WaveOmega ω c0)) (su2WavePhase ω k x)) -
        su2WaveOmega ω c0 (su2WavePhase ω k x) *
          (c1 (su2WavePhase ω k x) ^ 2 + c2 (su2WavePhase ω k x) ^ 2))) • su2Gen 2 := by
  rw [ymCurrent_def, Fin.sum_univ_four]
  have hcf0 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 0 0 = 0 :=
    funext fun y ↦ by simp
  have hcf1 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 1 0 = fun y ↦
      (-ω * deriv c1 (su2WavePhase ω k y)) • su2RotT1 (su2WavePhase ω k y) +
        (su2WaveOmega ω c0 (su2WavePhase ω k y) * c1 (su2WavePhase ω k y)) •
          su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_pos_zero (by decide), ymFieldStrength_su2WaveAnsatz_01 _ _ _ _ _ _ _ (hc1 _)]
  have hcf2 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 2 0 = fun y ↦
      (-(su2WaveOmega ω c0 (su2WavePhase ω k y) * c2 (su2WavePhase ω k y))) •
          su2RotT1 (su2WavePhase ω k y) +
        (-ω * deriv c2 (su2WavePhase ω k y)) • su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_pos_zero (by decide), ymFieldStrength_su2WaveAnsatz_02 _ _ _ _ _ _ _ (hc2 _)]
  have hcf3 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 3 0 = fun y ↦
      (-(ω * deriv (su2WaveK k c3) (su2WavePhase ω k y) +
          k * deriv (su2WaveOmega ω c0) (su2WavePhase ω k y))) • su2Gen 2 := funext fun y ↦ by
    rw [contra_pos_zero (by decide),
      ymFieldStrength_su2WaveAnsatz_03 _ _ _ _ _ _ _ (hc0 _) (hc3 _)]
  have hK' : Differentiable ℝ (deriv (su2WaveK k c3)) := by rw [deriv_su2WaveK]; exact hc3'
  have hO' : Differentiable ℝ (deriv (su2WaveOmega ω c0)) := by
    rw [deriv_su2WaveOmega]; exact hc0'
  have hg3 : DifferentiableAt ℝ
      (fun t ↦ -(ω * deriv (su2WaveK k c3) t + k * deriv (su2WaveOmega ω c0) t))
      (su2WavePhase ω k x) := (((hK'.const_mul ω).add (hO'.const_mul k)).neg) _
  rw [hcf0, partialDeriv_zero, hcf1, hcf2, hcf3,
    partialDeriv_spatial_one fun s ↦ by simp only [su2WavePhase_update_one],
    partialDeriv_spatial_two fun s ↦ by simp only [su2WavePhase_update_two],
    partialDeriv_phase_gen2 hg3 3, waveVec_three,
    deriv.fun_neg, deriv_fun_add ((hK'.const_mul ω) _) ((hO'.const_mul k) _),
    deriv_const_mul _ (hK' _), deriv_const_mul _ (hO' _)]
  simp only [Pi.zero_apply, su2WaveAnsatz_zero, su2WaveAnsatz_one, su2WaveAnsatz_two,
    su2WaveAnsatz_three, lie_zero, add_zero, zero_add, lie_add, smul_lie, lie_smul, lie_self,
    smul_zero, su2RotT1_bracket_su2RotT2, su2RotT2_bracket_su2RotT1, smul_neg]
  module

/-- Explicit `ν = 3` (`z`) longitudinal Yang-Mills current `(D_μ F^{μ3})(x)` (`I_z`). -/
theorem ymCurrent_su2WaveAnsatz_3 (ω k : ℝ) {c0 c1 c2 c3 : ℝ → ℝ}
    (hc0 : Differentiable ℝ c0) (hc0' : Differentiable ℝ (deriv c0))
    (hc1 : Differentiable ℝ c1) (hc2 : Differentiable ℝ c2)
    (hc3 : Differentiable ℝ c3) (hc3' : Differentiable ℝ (deriv c3)) (x : Fin 4 → ℝ) :
    ymCurrent (su2WaveAnsatz ω k c0 c1 c2 c3) 3 x =
      (-(ω * (ω * deriv (deriv (su2WaveK k c3)) (su2WavePhase ω k x) +
          k * deriv (deriv (su2WaveOmega ω c0)) (su2WavePhase ω k x)) +
        su2WaveK k c3 (su2WavePhase ω k x) *
          (c1 (su2WavePhase ω k x) ^ 2 + c2 (su2WavePhase ω k x) ^ 2))) • su2Gen 2 := by
  rw [ymCurrent_def, Fin.sum_univ_four]
  have hcf0 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 0 3 = fun y ↦
      (ω * deriv (su2WaveK k c3) (su2WavePhase ω k y) +
        k * deriv (su2WaveOmega ω c0) (su2WavePhase ω k y)) • su2Gen 2 := funext fun y ↦ by
    rw [contra_zero_pos (by decide),
      ymFieldStrength_su2WaveAnsatz_03 _ _ _ _ _ _ _ (hc0 _) (hc3 _), neg_smul, neg_neg]
  have hcf1 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 1 3 = fun y ↦
      (-(k * deriv c1 (su2WavePhase ω k y))) • su2RotT1 (su2WavePhase ω k y) +
        (-(su2WaveK k c3 (su2WavePhase ω k y) * c1 (su2WavePhase ω k y))) •
          su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_pos_pos (by decide) (by decide), ymFieldStrength_su2WaveAnsatz_13,
      ymFieldStrength_su2WaveAnsatz_31 _ _ _ _ _ _ _ (hc1 _)]
    module
  have hcf2 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 2 3 = fun y ↦
      (su2WaveK k c3 (su2WavePhase ω k y) * c2 (su2WavePhase ω k y)) •
          su2RotT1 (su2WavePhase ω k y) +
        (-k * deriv c2 (su2WavePhase ω k y)) • su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_pos_pos (by decide) (by decide),
      ymFieldStrength_su2WaveAnsatz_23 _ _ _ _ _ _ _ (hc2 _)]
  have hcf3 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 3 3 = 0 :=
    funext fun y ↦ by simp
  have hK' : Differentiable ℝ (deriv (su2WaveK k c3)) := by rw [deriv_su2WaveK]; exact hc3'
  have hO' : Differentiable ℝ (deriv (su2WaveOmega ω c0)) := by
    rw [deriv_su2WaveOmega]; exact hc0'
  have hg0 : DifferentiableAt ℝ
      (fun t ↦ ω * deriv (su2WaveK k c3) t + k * deriv (su2WaveOmega ω c0) t)
      (su2WavePhase ω k x) := ((hK'.const_mul ω).add (hO'.const_mul k)) _
  rw [hcf0, hcf1, hcf2, hcf3, partialDeriv_zero, partialDeriv_phase_gen2 hg0 0, waveVec_zero,
    deriv_fun_add ((hK'.const_mul ω) _) ((hO'.const_mul k) _),
    deriv_const_mul _ (hK' _), deriv_const_mul _ (hO' _),
    partialDeriv_spatial_one fun s ↦ by simp only [su2WavePhase_update_one],
    partialDeriv_spatial_two fun s ↦ by simp only [su2WavePhase_update_two]]
  simp only [Pi.zero_apply, su2WaveAnsatz_zero, su2WaveAnsatz_one, su2WaveAnsatz_two,
    su2WaveAnsatz_three, lie_zero, add_zero, zero_add, lie_add, smul_lie, lie_smul, lie_self,
    smul_zero, su2RotT1_bracket_su2RotT2, su2RotT2_bracket_su2RotT1, smul_neg]
  module

/-- Explicit `ν = 1` (`x`) Yang-Mills current `(D_μ F^{μ1})(x)` for `su2WaveAnsatz`. -/
theorem ymCurrent_su2WaveAnsatz_1 (ω k : ℝ) {c0 c1 c2 c3 : ℝ → ℝ}
    (hc0 : Differentiable ℝ c0) (hc1 : Differentiable ℝ c1) (hc1' : Differentiable ℝ (deriv c1))
    (hc3 : Differentiable ℝ c3) (x : Fin 4 → ℝ) :
    ymCurrent (su2WaveAnsatz ω k c0 c1 c2 c3) 1 x =
      (-((ω ^ 2 - k ^ 2) * deriv (deriv c1) (su2WavePhase ω k x) +
          c1 (su2WavePhase ω k x) * (c2 (su2WavePhase ω k x) ^ 2 +
            (su2WaveK k c3 (su2WavePhase ω k x) ^ 2 -
              su2WaveOmega ω c0 (su2WavePhase ω k x) ^ 2)))) •
        su2RotT1 (su2WavePhase ω k x) +
      ((ω * deriv (su2WaveOmega ω c0) (su2WavePhase ω k x) +
            k * deriv (su2WaveK k c3) (su2WavePhase ω k x)) * c1 (su2WavePhase ω k x) +
          2 * (ω * su2WaveOmega ω c0 (su2WavePhase ω k x) +
            k * su2WaveK k c3 (su2WavePhase ω k x)) * deriv c1 (su2WavePhase ω k x)) •
        su2RotT2 (su2WavePhase ω k x) := by
  rw [ymCurrent_def, Fin.sum_univ_four]
  have hcf0 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 0 1 = fun y ↦
      (ω * deriv c1 (su2WavePhase ω k y)) • su2RotT1 (su2WavePhase ω k y) +
        (-(su2WaveOmega ω c0 (su2WavePhase ω k y) * c1 (su2WavePhase ω k y))) •
          su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_zero_pos (by decide), ymFieldStrength_su2WaveAnsatz_01 _ _ _ _ _ _ _ (hc1 _)]
    module
  have hcf1 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 1 1 = 0 :=
    funext fun y ↦ by simp
  have hcf2 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 2 1 = fun y ↦
      (-(c1 (su2WavePhase ω k y) * c2 (su2WavePhase ω k y))) • su2Gen 2 := funext fun y ↦ by
    rw [contra_pos_pos (by decide) (by decide), ymFieldStrength_swap _ 1 2 y,
      ymFieldStrength_su2WaveAnsatz_12, neg_smul]
  have hcf3 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 3 1 = fun y ↦
      (k * deriv c1 (su2WavePhase ω k y)) • su2RotT1 (su2WavePhase ω k y) +
        (su2WaveK k c3 (su2WavePhase ω k y) * c1 (su2WavePhase ω k y)) •
          su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_pos_pos (by decide) (by decide),
      ymFieldStrength_su2WaveAnsatz_31 _ _ _ _ _ _ _ (hc1 _)]
  have hO : Differentiable ℝ (su2WaveOmega ω c0) := by rw [su2WaveOmega_def]; exact hc0.add_const ω
  have hK : Differentiable ℝ (su2WaveK k c3) := by rw [su2WaveK_def]; exact hc3.sub_const k
  rw [hcf0, hcf1, hcf2, hcf3, partialDeriv_zero,
    partialDeriv_phase_rotCombo ((hc1' _).const_mul ω) ((hO _).fun_mul (hc1 _)).fun_neg 0,
    partialDeriv_spatial_two fun s ↦ by simp only [su2WavePhase_update_two],
    partialDeriv_phase_rotCombo ((hc1' _).const_mul k) ((hK _).fun_mul (hc1 _)) 3,
    waveVec_zero, waveVec_three, deriv_const_mul _ (hc1' _), deriv.fun_neg,
    deriv_fun_mul (hO _) (hc1 _), deriv_const_mul _ (hc1' _), deriv_fun_mul (hK _) (hc1 _)]
  simp only [Pi.zero_apply, lie_zero, su2WaveAnsatz_zero, su2WaveAnsatz_one, su2WaveAnsatz_two,
    su2WaveAnsatz_three, add_zero, zero_add, lie_add, smul_lie, lie_smul,
    su2Gen2_bracket_su2RotT1, su2Gen2_bracket_su2RotT2, su2RotT2_bracket_su2Gen2, smul_add,
    smul_neg, smul_smul]
  rw [show c0 (su2WavePhase ω k x) = su2WaveOmega ω c0 (su2WavePhase ω k x) - ω by
        simp [su2WaveOmega_apply],
      show c3 (su2WavePhase ω k x) = su2WaveK k c3 (su2WavePhase ω k x) + k by
        simp [su2WaveK_apply]]
  module

/-- Explicit `ν = 2` (`y`) Yang-Mills current `(D_μ F^{μ2})(x)` for `su2WaveAnsatz`. -/
theorem ymCurrent_su2WaveAnsatz_2 (ω k : ℝ) {c0 c1 c2 c3 : ℝ → ℝ}
    (hc0 : Differentiable ℝ c0) (hc2 : Differentiable ℝ c2) (hc2' : Differentiable ℝ (deriv c2))
    (hc3 : Differentiable ℝ c3) (x : Fin 4 → ℝ) :
    ymCurrent (su2WaveAnsatz ω k c0 c1 c2 c3) 2 x =
      (-((ω * deriv (su2WaveOmega ω c0) (su2WavePhase ω k x) +
            k * deriv (su2WaveK k c3) (su2WavePhase ω k x)) * c2 (su2WavePhase ω k x) +
          2 * (ω * su2WaveOmega ω c0 (su2WavePhase ω k x) +
            k * su2WaveK k c3 (su2WavePhase ω k x)) * deriv c2 (su2WavePhase ω k x))) •
        su2RotT1 (su2WavePhase ω k x) +
      (-((ω ^ 2 - k ^ 2) * deriv (deriv c2) (su2WavePhase ω k x) +
          c2 (su2WavePhase ω k x) * (c1 (su2WavePhase ω k x) ^ 2 +
            (su2WaveK k c3 (su2WavePhase ω k x) ^ 2 -
              su2WaveOmega ω c0 (su2WavePhase ω k x) ^ 2)))) •
        su2RotT2 (su2WavePhase ω k x) := by
  rw [ymCurrent_def, Fin.sum_univ_four]
  have hcf0 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 0 2 = fun y ↦
      (su2WaveOmega ω c0 (su2WavePhase ω k y) * c2 (su2WavePhase ω k y)) •
          su2RotT1 (su2WavePhase ω k y) +
        (ω * deriv c2 (su2WavePhase ω k y)) • su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_zero_pos (by decide), ymFieldStrength_su2WaveAnsatz_02 _ _ _ _ _ _ _ (hc2 _)]
    module
  have hcf1 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 1 2 = fun y ↦
      (c1 (su2WavePhase ω k y) * c2 (su2WavePhase ω k y)) • su2Gen 2 := funext fun y ↦ by
    rw [contra_pos_pos (by decide) (by decide), ymFieldStrength_su2WaveAnsatz_12]
  have hcf2 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 2 2 = 0 :=
    funext fun y ↦ by simp
  have hcf3 : ymContravariantField (su2WaveAnsatz ω k c0 c1 c2 c3) 3 2 = fun y ↦
      (-(su2WaveK k c3 (su2WavePhase ω k y) * c2 (su2WavePhase ω k y))) •
          su2RotT1 (su2WavePhase ω k y) +
        (k * deriv c2 (su2WavePhase ω k y)) • su2RotT2 (su2WavePhase ω k y) := funext fun y ↦ by
    rw [contra_pos_pos (by decide) (by decide), ymFieldStrength_su2WaveAnsatz_32,
      ymFieldStrength_su2WaveAnsatz_23 _ _ _ _ _ _ _ (hc2 _)]
    module
  have hO : Differentiable ℝ (su2WaveOmega ω c0) := by rw [su2WaveOmega_def]; exact hc0.add_const ω
  have hK : Differentiable ℝ (su2WaveK k c3) := by rw [su2WaveK_def]; exact hc3.sub_const k
  rw [hcf0, hcf1, hcf2, hcf3, partialDeriv_zero,
    partialDeriv_phase_rotCombo ((hO _).fun_mul (hc2 _)) ((hc2' _).const_mul ω) 0,
    partialDeriv_spatial_one fun s ↦ by simp only [su2WavePhase_update_one],
    partialDeriv_phase_rotCombo ((hK _).fun_mul (hc2 _)).fun_neg ((hc2' _).const_mul k) 3,
    waveVec_zero, waveVec_three, deriv_fun_mul (hO _) (hc2 _), deriv_const_mul _ (hc2' _),
    deriv.fun_neg, deriv_fun_mul (hK _) (hc2 _), deriv_const_mul _ (hc2' _)]
  simp only [Pi.zero_apply, lie_zero, su2WaveAnsatz_zero, su2WaveAnsatz_one, su2WaveAnsatz_two,
    su2WaveAnsatz_three, add_zero, zero_add, lie_add, smul_lie, lie_smul,
    su2Gen2_bracket_su2RotT1, su2Gen2_bracket_su2RotT2, su2RotT1_bracket_su2Gen2, smul_add,
    smul_neg, smul_smul]
  rw [show c0 (su2WavePhase ω k x) = su2WaveOmega ω c0 (su2WavePhase ω k x) - ω by
        simp [su2WaveOmega_apply],
      show c3 (su2WavePhase ω k x) = su2WaveK k c3 (su2WavePhase ω k x) + k by
        simp [su2WaveK_apply]]
  module

/-- Kinematic locking relation: if `k ≠ 0` and `c₁² + c₂² ≠ 0`, vanishing of `I_t` and `I_z`
forces `K(v) = -(ω / k) Ω(v)`. -/
theorem su2Wave_kinematic_locking {ω k : ℝ} (hk : k ≠ 0) {c1 c2 Ω K : ℝ → ℝ} {v : ℝ}
    (hamp : c1 v ^ 2 + c2 v ^ 2 ≠ 0)
    (hIt : k * (ω * deriv (deriv K) v + k * deriv (deriv Ω) v) -
        Ω v * (c1 v ^ 2 + c2 v ^ 2) = 0)
    (hIz : ω * (ω * deriv (deriv K) v + k * deriv (deriv Ω) v) +
        K v * (c1 v ^ 2 + c2 v ^ 2) = 0) :
    K v = -(ω / k) * Ω v := by
  have hlock : ω * Ω v + k * K v = 0 :=
    (mul_eq_zero.mp (by linear_combination -ω * hIt + k * hIz)).resolve_right hamp
  field_simp [hk]; linarith

private lemma gamma_mul_sq_eq {ω k Om K : ℝ} (hk : k ≠ 0) (hlock : K = -(ω / k) * Om) :
    K ^ 2 - Om ^ 2 = su2WaveGamma ω k * Om ^ 2 := by
  rw [hlock, su2WaveGamma_def]; field_simp [hk]

/-- Unconditional sufficiency: WITHOUT assuming `c₁² + c₂² ≠ 0`, if `k ≠ 0`, profiles are twice
differentiable, `K = -(ω / k) Ω` holds everywhere, and the three coupled oscillator ODEs hold on
`ℝ`, then `su2WaveAnsatz` is a global 4D Yang-Mills solution. -/
theorem isYangMillsSolution_su2WaveAnsatz_of_odes {ω k : ℝ} (hk : k ≠ 0)
    {c0 c1 c2 c3 : ℝ → ℝ}
    (hc0 : Differentiable ℝ c0) (hc0' : Differentiable ℝ (deriv c0))
    (hc1 : Differentiable ℝ c1) (hc1' : Differentiable ℝ (deriv c1))
    (hc2 : Differentiable ℝ c2) (hc2' : Differentiable ℝ (deriv c2))
    (hc3 : Differentiable ℝ c3) (hc3' : Differentiable ℝ (deriv c3))
    (hlock : ∀ v, su2WaveK k c3 v = -(ω / k) * su2WaveOmega ω c0 v)
    (hOmega : ∀ v, (ω ^ 2 - k ^ 2) * deriv (deriv (su2WaveOmega ω c0)) v +
        su2WaveOmega ω c0 v * (c1 v ^ 2 + c2 v ^ 2) = 0)
    (hc1Ode : ∀ v, (ω ^ 2 - k ^ 2) * deriv (deriv c1) v +
        c1 v * (c2 v ^ 2 + su2WaveGamma ω k * su2WaveOmega ω c0 v ^ 2) = 0)
    (hc2Ode : ∀ v, (ω ^ 2 - k ^ 2) * deriv (deriv c2) v +
        c2 v * (c1 v ^ 2 + su2WaveGamma ω k * su2WaveOmega ω c0 v ^ 2) = 0) :
    IsYangMillsSolution (su2WaveAnsatz ω k c0 c1 c2 c3) := by
  have hO : Differentiable ℝ (su2WaveOmega ω c0) := by rw [su2WaveOmega_def]; exact hc0.add_const ω
  have hKeq : su2WaveK k c3 = fun v ↦ -(ω / k) * su2WaveOmega ω c0 v := funext hlock
  have hK' : deriv (su2WaveK k c3) = fun v ↦ -(ω / k) * deriv (su2WaveOmega ω c0) v :=
    funext fun v ↦ by rw [hKeq, deriv_const_mul _ (hO v)]
  have hK'' : ∀ v, deriv (deriv (su2WaveK k c3)) v =
      -(ω / k) * deriv (deriv (su2WaveOmega ω c0)) v := fun v ↦ by
    rw [hK', deriv_const_mul]; rw [deriv_su2WaveOmega]; exact hc0' v
  rw [isYangMillsSolution_iff]
  intro x ν
  set v := su2WavePhase ω k x
  have hlin0 : ω * su2WaveOmega ω c0 v + k * su2WaveK k c3 v = 0 := by
    rw [hlock v]; field_simp [hk]; ring
  have hlin1 : ω * deriv (su2WaveOmega ω c0) v + k * deriv (su2WaveK k c3) v = 0 := by
    rw [hK']; field_simp [hk]; ring
  have hlin2 : ω * deriv (deriv (su2WaveK k c3)) v + k * deriv (deriv (su2WaveOmega ω c0)) v =
      -((ω ^ 2 - k ^ 2) / k) * deriv (deriv (su2WaveOmega ω c0)) v := by
    rw [hK'' v]; field_simp [hk]; ring
  fin_cases ν <;> dsimp
  · rw [ymCurrent_su2WaveAnsatz_0 ω k hc0 hc0' hc1 hc2 hc3 hc3' x]
    have hc : k * (ω * deriv (deriv (su2WaveK k c3)) v +
          k * deriv (deriv (su2WaveOmega ω c0)) v) -
        su2WaveOmega ω c0 v * (c1 v ^ 2 + c2 v ^ 2) = 0 := by
      rw [hlin2, show k * (-((ω ^ 2 - k ^ 2) / k) * deriv (deriv (su2WaveOmega ω c0)) v) =
        -((ω ^ 2 - k ^ 2) * deriv (deriv (su2WaveOmega ω c0)) v) by field_simp [hk]]
      linarith [hOmega v]
    rw [hc, neg_zero, zero_smul]
  · rw [ymCurrent_su2WaveAnsatz_1 ω k hc0 hc1 hc1' hc3 x, gamma_mul_sq_eq hk (hlock v),
      hc1Ode v, hlin1, hlin0]
    simp
  · rw [ymCurrent_su2WaveAnsatz_2 ω k hc0 hc2 hc2' hc3 x, gamma_mul_sq_eq hk (hlock v),
      hc2Ode v, hlin1, hlin0]
    simp
  · rw [ymCurrent_su2WaveAnsatz_3 ω k hc0 hc0' hc1 hc2 hc3 hc3' x]
    have hc : ω * (ω * deriv (deriv (su2WaveK k c3)) v +
          k * deriv (deriv (su2WaveOmega ω c0)) v) +
        su2WaveK k c3 v * (c1 v ^ 2 + c2 v ^ 2) = 0 := by
      rw [hlin2, hlock v]
      have h1 : ω * (-((ω ^ 2 - k ^ 2) / k) * deriv (deriv (su2WaveOmega ω c0)) v) +
          -(ω / k) * su2WaveOmega ω c0 v * (c1 v ^ 2 + c2 v ^ 2) =
          -(ω / k) * ((ω ^ 2 - k ^ 2) * deriv (deriv (su2WaveOmega ω c0)) v +
            su2WaveOmega ω c0 v * (c1 v ^ 2 + c2 v ^ 2)) := by field_simp [hk]; ring
      rw [h1, hOmega v, mul_zero]
    rw [hc, neg_zero, zero_smul]

private lemma su2Gen2_smul_eq_zero_iff (θ a : ℝ) : a • su2Gen 2 = 0 ↔ a = 0 := by
  have h := su2Rot_combo_eq_zero_iff θ 0 0 a
  rw [zero_smul, zero_add, zero_smul, zero_add] at h
  exact h.trans ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ ⟨rfl, rfl, ha⟩⟩

private lemma su2RotT2_smul_eq_zero_iff (θ b : ℝ) : b • su2RotT2 θ = 0 ↔ b = 0 := by
  have h := su2Rot_combo_eq_zero_iff θ 0 b 0
  rw [zero_smul, zero_add, zero_smul, add_zero] at h
  exact h.trans ⟨fun ⟨_, hb, _⟩ ↦ hb, fun hb ↦ ⟨rfl, hb, rfl⟩⟩

private lemma su2Rot_pair_eq_zero_iff (θ a b : ℝ) :
    a • su2RotT1 θ + b • su2RotT2 θ = 0 ↔ a = 0 ∧ b = 0 := by
  have h := su2Rot_combo_eq_zero_iff θ a b 0
  rw [zero_smul, add_zero] at h
  exact h.trans ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, rfl⟩⟩

private lemma diff_and_deriv_of_contDiff {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) :
    Differentiable ℝ c ∧ Differentiable ℝ (deriv c) :=
  ⟨hc.differentiable two_ne_zero,
    ((contDiff_succ_iff_deriv (n := 1)).mp hc).2.2.differentiable one_ne_zero⟩

/-- Differential-ideal equivalence for non-trivial transverse `su(2)` color waves: for `k ≠ 0`,
`C²` profiles, and `c₁(v)² + c₂(v)² ≠ 0` everywhere, `su2WaveAnsatz` is a global Yang-Mills
solution if and only if `K = -(ω / k) Ω` and the three coupled oscillator ODEs hold. -/
theorem isYangMillsSolution_su2WaveAnsatz_iff {ω k : ℝ} (hk : k ≠ 0)
    {c0 c1 c2 c3 : ℝ → ℝ}
    (hc0 : ContDiff ℝ 2 c0) (hc1 : ContDiff ℝ 2 c1)
    (hc2 : ContDiff ℝ 2 c2) (hc3 : ContDiff ℝ 2 c3)
    (hamp : ∀ v, c1 v ^ 2 + c2 v ^ 2 ≠ 0) :
    IsYangMillsSolution (su2WaveAnsatz ω k c0 c1 c2 c3) ↔
      (∀ v, su2WaveK k c3 v = -(ω / k) * su2WaveOmega ω c0 v) ∧
      (∀ v, (ω ^ 2 - k ^ 2) * deriv (deriv (su2WaveOmega ω c0)) v +
          su2WaveOmega ω c0 v * (c1 v ^ 2 + c2 v ^ 2) = 0) ∧
      (∀ v, (ω ^ 2 - k ^ 2) * deriv (deriv c1) v +
          c1 v * (c2 v ^ 2 + su2WaveGamma ω k * su2WaveOmega ω c0 v ^ 2) = 0) ∧
      (∀ v, (ω ^ 2 - k ^ 2) * deriv (deriv c2) v +
          c2 v * (c1 v ^ 2 + su2WaveGamma ω k * su2WaveOmega ω c0 v ^ 2) = 0) := by
  obtain ⟨hc0d, hc0'⟩ := diff_and_deriv_of_contDiff hc0
  obtain ⟨hc1d, hc1'⟩ := diff_and_deriv_of_contDiff hc1
  obtain ⟨hc2d, hc2'⟩ := diff_and_deriv_of_contDiff hc2
  obtain ⟨hc3d, hc3'⟩ := diff_and_deriv_of_contDiff hc3
  constructor
  · intro hsol
    rw [isYangMillsSolution_iff] at hsol
    have hphase : ∀ v : ℝ, ∃ x : Fin 4 → ℝ, su2WavePhase ω k x = v := fun v ↦
      ⟨![0, 0, 0, v / k], by
        rw [su2WavePhase_apply]; change k * (v / k) - ω * 0 = v
        rw [mul_zero, sub_zero, mul_div_cancel₀ _ hk]⟩
    have hlock : ∀ v, su2WaveK k c3 v = -(ω / k) * su2WaveOmega ω c0 v := fun v ↦ by
      obtain ⟨x, hx⟩ := hphase v
      have h0 := hsol x 0
      have h3 := hsol x 3
      rw [ymCurrent_su2WaveAnsatz_0 ω k hc0d hc0' hc1d hc2d hc3d hc3' x, hx,
        su2Gen2_smul_eq_zero_iff v, neg_eq_zero] at h0
      rw [ymCurrent_su2WaveAnsatz_3 ω k hc0d hc0' hc1d hc2d hc3d hc3' x, hx,
        su2Gen2_smul_eq_zero_iff v, neg_eq_zero] at h3
      exact su2Wave_kinematic_locking hk (hamp v) h0 h3
    refine ⟨hlock, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨x, hx⟩ := hphase v
      have h0 := hsol x 0
      rw [ymCurrent_su2WaveAnsatz_0 ω k hc0d hc0' hc1d hc2d hc3d hc3' x, hx,
        su2Gen2_smul_eq_zero_iff v, neg_eq_zero] at h0
      have hO : Differentiable ℝ (su2WaveOmega ω c0) := by
        rw [su2WaveOmega_def]; exact hc0d.add_const ω
      have hKeq : su2WaveK k c3 = fun t ↦ -(ω / k) * su2WaveOmega ω c0 t := funext hlock
      have hK' : deriv (su2WaveK k c3) = fun t ↦ -(ω / k) * deriv (su2WaveOmega ω c0) t :=
        funext fun t ↦ by rw [hKeq, deriv_const_mul _ (hO t)]
      have hK'' : deriv (deriv (su2WaveK k c3)) v =
          -(ω / k) * deriv (deriv (su2WaveOmega ω c0)) v := by
        rw [hK', deriv_const_mul]; rw [deriv_su2WaveOmega]; exact hc0' v
      rw [hK''] at h0
      have hlin : k * (ω * (-(ω / k) * deriv (deriv (su2WaveOmega ω c0)) v) +
          k * deriv (deriv (su2WaveOmega ω c0)) v) =
          -((ω ^ 2 - k ^ 2) * deriv (deriv (su2WaveOmega ω c0)) v) := by
        field_simp [hk]; ring
      rw [hlin] at h0
      linarith
    · intro v
      obtain ⟨x, hx⟩ := hphase v
      have h1 := hsol x 1
      rw [ymCurrent_su2WaveAnsatz_1 ω k hc0d hc1d hc1' hc3d x, hx,
        gamma_mul_sq_eq hk (hlock v), su2Rot_pair_eq_zero_iff] at h1
      exact neg_eq_zero.mp h1.1
    · intro v
      obtain ⟨x, hx⟩ := hphase v
      have h2 := hsol x 2
      rw [ymCurrent_su2WaveAnsatz_2 ω k hc0d hc2d hc2' hc3d x, hx,
        gamma_mul_sq_eq hk (hlock v), su2Rot_pair_eq_zero_iff] at h2
      exact neg_eq_zero.mp h2.2
  · rintro ⟨hlock, hOmega, hc1Ode, hc2Ode⟩
    exact isYangMillsSolution_su2WaveAnsatz_of_odes hk hc0d hc0' hc1d hc1' hc2d hc2' hc3d hc3'
      hlock hOmega hc1Ode hc2Ode

/-! ### Elliptic ring bifurcation and global 4D `jacobiCn` solutions -/

private lemma exists_complex_sq (z : ℂ) : ∃ y : ℂ, y ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_nat_mul]; push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), Complex.exp_log hz]

/-- Real scalar faithfulness of `f³` in `EllipticRing lam E0` for all `lam, E0 : ℝ`. -/
theorem smul_ellipticF_pow_three_eq_zero_iff (lam E0 r : ℝ) :
    r • ellipticF lam E0 ^ 3 = 0 ↔ r = 0 := by
  constructor
  · intro hr
    rw [Algebra.smul_def, ellipticF_def] at hr
    have hmk : algebraMap ℝ (EllipticRing lam E0) r =
        Ideal.Quotient.mk (ellipticIdeal lam E0) (MvPolynomial.C r) := rfl
    rw [hmk, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ellipticIdeal_def,
      Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, hq⟩
    obtain ⟨y, hy⟩ := exists_complex_sq ((E0 : ℂ) - ((lam / 2 : ℝ) : ℂ))
    let ev : MvPolynomial (Fin 2) ℝ →+* ℂ := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) ![1, y]
    have hev := congrArg ev hq
    have hrel : ev (ellipticRelPoly lam E0) = 0 := by
      rw [ellipticRelPoly_def]
      simp only [ev, map_sub, map_add, map_pow, map_mul, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.algebraMap_toAlgebra, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_pow, mul_one]
      linear_combination hy
    have hlhs : ev (MvPolynomial.C r * MvPolynomial.X 0 ^ 3) = (r : ℂ) := by simp [ev]
    rw [hlhs, map_mul, hrel, zero_mul] at hev
    exact Complex.ofReal_eq_zero.mp hev
  · rintro rfl; simp

/-- Evaluation of `c₁ = f`, `c₂ = κ f`, `Ω = α f` in `EllipticRing lam E0` reduces equivalently
to the three scalar cubic-matching equations. -/
theorem su2Wave_ellipticRing_eq_iff (ω k lam E0 κ α : ℝ) :
    ((ω ^ 2 - k ^ 2) • ellipticDeriv lam E0 (ellipticDeriv lam E0 (α • ellipticF lam E0)) +
        (α • ellipticF lam E0) * (ellipticF lam E0 ^ 2 + (κ • ellipticF lam E0) ^ 2) = 0 ∧
      (ω ^ 2 - k ^ 2) • ellipticDeriv lam E0 (ellipticDeriv lam E0 (ellipticF lam E0)) +
        ellipticF lam E0 * ((κ • ellipticF lam E0) ^ 2 +
          su2WaveGamma ω k • (α • ellipticF lam E0) ^ 2) = 0 ∧
      (ω ^ 2 - k ^ 2) • ellipticDeriv lam E0 (ellipticDeriv lam E0 (κ • ellipticF lam E0)) +
        (κ • ellipticF lam E0) * (ellipticF lam E0 ^ 2 +
          su2WaveGamma ω k • (α • ellipticF lam E0) ^ 2) = 0) ↔
      (α * (1 + κ ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0 ∧
        (κ ^ 2 + su2WaveGamma ω k * α ^ 2) - (ω ^ 2 - k ^ 2) * lam = 0 ∧
        κ * (1 + su2WaveGamma ω k * α ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0) := by
  have h1 : (ω ^ 2 - k ^ 2) •
        ellipticDeriv lam E0 (ellipticDeriv lam E0 (α • ellipticF lam E0)) +
        (α • ellipticF lam E0) * (ellipticF lam E0 ^ 2 + (κ • ellipticF lam E0) ^ 2) =
      (α * (1 + κ ^ 2 - (ω ^ 2 - k ^ 2) * lam)) • ellipticF lam E0 ^ 3 := by
    rw [Derivation.map_smul, Derivation.map_smul, ellipticDeriv_sq_F]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_one]; ring
  have h2 : (ω ^ 2 - k ^ 2) • ellipticDeriv lam E0 (ellipticDeriv lam E0 (ellipticF lam E0)) +
        ellipticF lam E0 * ((κ • ellipticF lam E0) ^ 2 +
          su2WaveGamma ω k • (α • ellipticF lam E0) ^ 2) =
      ((κ ^ 2 + su2WaveGamma ω k * α ^ 2) - (ω ^ 2 - k ^ 2) * lam) • ellipticF lam E0 ^ 3 := by
    rw [ellipticDeriv_sq_F]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow]; ring
  have h3 : (ω ^ 2 - k ^ 2) •
        ellipticDeriv lam E0 (ellipticDeriv lam E0 (κ • ellipticF lam E0)) +
        (κ • ellipticF lam E0) * (ellipticF lam E0 ^ 2 +
          su2WaveGamma ω k • (α • ellipticF lam E0) ^ 2) =
      (κ * (1 + su2WaveGamma ω k * α ^ 2 - (ω ^ 2 - k ^ 2) * lam)) • ellipticF lam E0 ^ 3 := by
    rw [Derivation.map_smul, Derivation.map_smul, ellipticDeriv_sq_F]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_one]; ring
  rw [h1, h2, h3, smul_ellipticF_pow_three_eq_zero_iff,
    smul_ellipticF_pow_three_eq_zero_iff, smul_ellipticF_pow_three_eq_zero_iff]

/-- Full algebraic classification of the scalar cubic-matching equations (including the
degenerate Abelian `λ = α = κ = 0` ray). -/
theorem su2Wave_scalar_bifurcation_all_iff {ω k lam κ α : ℝ} (hk : k ≠ 0) (hwk : ω ^ 2 ≠ k ^ 2) :
    (α * (1 + κ ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0 ∧
      (κ ^ 2 + su2WaveGamma ω k * α ^ 2) - (ω ^ 2 - k ^ 2) * lam = 0 ∧
      κ * (1 + su2WaveGamma ω k * α ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0) ↔
      (α = 0 ∧ (κ = 1 ∨ κ = -1) ∧ lam = 1 / (ω ^ 2 - k ^ 2)) ∨
      (α ≠ 0 ∧ (κ = 1 ∨ κ = -1) ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧
        lam = 2 / (ω ^ 2 - k ^ 2)) ∨
      (κ = 0 ∧ α ≠ 0 ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧ lam = 1 / (ω ^ 2 - k ^ 2)) ∨
      (α = 0 ∧ κ = 0 ∧ lam = 0) := by
  have hwk' : ω ^ 2 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hwk
  have hgam : su2WaveGamma ω k = (ω ^ 2 - k ^ 2) / k ^ 2 := su2WaveGamma_def ω k
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hα : α = 0
    · subst hα
      by_cases hκ : κ = 0
      · subst hκ; right; right; right
        simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_sub, neg_eq_zero,
          mul_eq_zero, hwk', false_or] at h2
        exact ⟨rfl, rfl, h2⟩
      · left
        have h3' : 1 - (ω ^ 2 - k ^ 2) * lam = 0 := by
          simpa using (mul_eq_zero.mp h3).resolve_left hκ
        have hlam : lam = 1 / (ω ^ 2 - k ^ 2) := by field_simp [hwk']; linarith
        have hκsq : κ ^ 2 = 1 := by
          rw [hlam] at h2
          have h2' : κ ^ 2 - (ω ^ 2 - k ^ 2) * (1 / (ω ^ 2 - k ^ 2)) = 0 := by simpa using h2
          rw [mul_one_div_cancel hwk'] at h2'; linarith
        exact ⟨rfl, sq_eq_one_iff.mp hκsq, hlam⟩
    · have hlam1 : (ω ^ 2 - k ^ 2) * lam = 1 + κ ^ 2 := by
        have := (mul_eq_zero.mp h1).resolve_left hα; linarith
      have hga : su2WaveGamma ω k * α ^ 2 = 1 := by linarith
      have hαsq : α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) := by
        rw [hgam] at hga; field_simp [hk, hwk'] at hga ⊢; linarith
      by_cases hκ : κ = 0
      · right; right; left
        exact ⟨hκ, hα, hαsq, by rw [hκ] at hlam1; field_simp [hwk']; linarith⟩
      · right; left
        have h3' := (mul_eq_zero.mp h3).resolve_left hκ
        have hκsq : κ ^ 2 = 1 := by linarith
        exact ⟨hα, sq_eq_one_iff.mp hκsq, hαsq,
          by rw [hκsq] at hlam1; field_simp [hwk']; linarith⟩
  · rintro (⟨rfl, hκ, rfl⟩ | ⟨hα, hκ, hαsq, rfl⟩ | ⟨rfl, hα, hαsq, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · have hκsq : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
      exact ⟨by simp, by rw [hκsq]; field_simp [hwk']; ring, by rw [hgam]; field_simp [hwk']; ring⟩
    · have hκsq : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
      have hga : su2WaveGamma ω k * α ^ 2 = 1 := by rw [hgam, hαsq]; field_simp [hk, hwk']
      exact ⟨by rw [hκsq]; field_simp [hwk']; ring,
        by rw [hκsq, hga]; field_simp [hwk']; ring, by rw [hga]; field_simp [hwk']; ring⟩
    · have hga : su2WaveGamma ω k * α ^ 2 = 1 := by rw [hgam, hαsq]; field_simp [hk, hwk']
      exact ⟨by field_simp [hwk']; ring, by rw [hga]; field_simp [hwk']; ring, by simp⟩
    · simp

/-- Exact scalar cubic-matching equivalence for non-linear elliptic ring parameters (`λ ≠ 0`). -/
theorem su2Wave_scalar_bifurcation_iff {ω k lam κ α : ℝ} (hk : k ≠ 0) (hwk : ω ^ 2 ≠ k ^ 2)
    (hlam : lam ≠ 0) :
    (α * (1 + κ ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0 ∧
      (κ ^ 2 + su2WaveGamma ω k * α ^ 2) - (ω ^ 2 - k ^ 2) * lam = 0 ∧
      κ * (1 + su2WaveGamma ω k * α ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0) ↔
      (α = 0 ∧ (κ = 1 ∨ κ = -1) ∧ lam = 1 / (ω ^ 2 - k ^ 2)) ∨
      (α ≠ 0 ∧ (κ = 1 ∨ κ = -1) ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧
        lam = 2 / (ω ^ 2 - k ^ 2)) ∨
      (κ = 0 ∧ α ≠ 0 ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧ lam = 1 / (ω ^ 2 - k ^ 2)) := by
  rw [su2Wave_scalar_bifurcation_all_iff hk hwk]
  exact ⟨fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl) fun h ↦
      h.elim (Or.inr ∘ Or.inr) fun ⟨_, _, h0⟩ ↦ (hlam h0).elim,
    fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)⟩

/-- Exact elliptic ring bifurcation theorem in `EllipticRing lam E0`: for `k ≠ 0`, `ω² ≠ k²`,
and `λ ≠ 0`, the proportional-ray equations in `EllipticRing lam E0` hold iff `(α, κ, λ)`
lies on Branch A, Branch B, or Branch C. -/
theorem su2Wave_elliptic_bifurcation_iff {ω k lam E0 κ α : ℝ} (hk : k ≠ 0)
    (hwk : ω ^ 2 ≠ k ^ 2) (hlam : lam ≠ 0) :
    ((ω ^ 2 - k ^ 2) • ellipticDeriv lam E0 (ellipticDeriv lam E0 (α • ellipticF lam E0)) +
        (α • ellipticF lam E0) * (ellipticF lam E0 ^ 2 + (κ • ellipticF lam E0) ^ 2) = 0 ∧
      (ω ^ 2 - k ^ 2) • ellipticDeriv lam E0 (ellipticDeriv lam E0 (ellipticF lam E0)) +
        ellipticF lam E0 * ((κ • ellipticF lam E0) ^ 2 +
          su2WaveGamma ω k • (α • ellipticF lam E0) ^ 2) = 0 ∧
      (ω ^ 2 - k ^ 2) • ellipticDeriv lam E0 (ellipticDeriv lam E0 (κ • ellipticF lam E0)) +
        (κ • ellipticF lam E0) * (ellipticF lam E0 ^ 2 +
          su2WaveGamma ω k • (α • ellipticF lam E0) ^ 2) = 0) ↔
      (α = 0 ∧ (κ = 1 ∨ κ = -1) ∧ lam = 1 / (ω ^ 2 - k ^ 2)) ∨
      (α ≠ 0 ∧ (κ = 1 ∨ κ = -1) ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧
        lam = 2 / (ω ^ 2 - k ^ 2)) ∨
      (κ = 0 ∧ α ≠ 0 ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧ lam = 1 / (ω ^ 2 - k ^ 2)) :=
  (su2Wave_ellipticRing_eq_iff ω k lam E0 κ α).trans
    (su2Wave_scalar_bifurcation_iff hk hwk hlam)

/-- Mass-gap timelike dispersion (`ω² > k²`): any positive-`λ` real branch requires `k² < ω²`. -/
theorem timelike_dispersion_of_ellipticBifurcation {ω k lam κ α : ℝ} (hlam : 0 < lam)
    (hbif : (α = 0 ∧ (κ = 1 ∨ κ = -1) ∧ lam = 1 / (ω ^ 2 - k ^ 2)) ∨
      (α ≠ 0 ∧ (κ = 1 ∨ κ = -1) ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧
        lam = 2 / (ω ^ 2 - k ^ 2)) ∨
      (κ = 0 ∧ α ≠ 0 ∧ α ^ 2 = k ^ 2 / (ω ^ 2 - k ^ 2) ∧ lam = 1 / (ω ^ 2 - k ^ 2))) :
    k ^ 2 < ω ^ 2 := by
  rcases hbif with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · linarith [one_div_pos.mp hlam]
  · linarith [(div_pos_iff_of_pos_left (by norm_num)).mp hlam]
  · linarith [one_div_pos.mp hlam]

/-- Proportional-ray `jacobiCn` color-wave ansatz `c₁ = f`, `c₂ = κ f`, `Ω = α f`, and
`K = -(ω / k) Ω` with `f = ellipticWaveProfile lam A`. -/
noncomputable def su2WaveEllipticRayAnsatz (ω k lam κ α A : ℝ) :
    Fin 4 → (Fin 4 → ℝ) → su (Fin 2) :=
  su2WaveAnsatz ω k (fun v ↦ α * ellipticWaveProfile lam A v - ω) (ellipticWaveProfile lam A)
    (fun v ↦ κ * ellipticWaveProfile lam A v)
    (fun v ↦ -(ω / k) * (α * ellipticWaveProfile lam A v) + k)
theorem su2WaveEllipticRayAnsatz_def (ω k lam κ α A : ℝ) :
    su2WaveEllipticRayAnsatz ω k lam κ α A =
      su2WaveAnsatz ω k (fun v ↦ α * ellipticWaveProfile lam A v - ω) (ellipticWaveProfile lam A)
        (fun v ↦ κ * ellipticWaveProfile lam A v)
        (fun v ↦ -(ω / k) * (α * ellipticWaveProfile lam A v) + k) := by
  unfold su2WaveEllipticRayAnsatz; rfl
@[simp] theorem su2WaveEllipticRayAnsatz_apply (ω k lam κ α A : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    su2WaveEllipticRayAnsatz ω k lam κ α A μ x =
      su2WaveAnsatz ω k (fun v ↦ α * ellipticWaveProfile lam A v - ω) (ellipticWaveProfile lam A)
        (fun v ↦ κ * ellipticWaveProfile lam A v)
        (fun v ↦ -(ω / k) * (α * ellipticWaveProfile lam A v) + k) μ x := by
  rw [su2WaveEllipticRayAnsatz_def]

/-- Branch A (Decoupled transverse `jacobiCn` wave): `α = 0`, `κ = 1`, `λ = 1 / (ω² - k²)`. -/
noncomputable def su2WaveBranchAAnsatz (ω k A : ℝ) : Fin 4 → (Fin 4 → ℝ) → su (Fin 2) :=
  su2WaveEllipticRayAnsatz ω k (1 / (ω ^ 2 - k ^ 2)) 1 0 A
theorem su2WaveBranchAAnsatz_def (ω k A : ℝ) :
    su2WaveBranchAAnsatz ω k A = su2WaveEllipticRayAnsatz ω k (1 / (ω ^ 2 - k ^ 2)) 1 0 A := by
  unfold su2WaveBranchAAnsatz; rfl
@[simp] theorem su2WaveBranchAAnsatz_apply (ω k A : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    su2WaveBranchAAnsatz ω k A μ x =
      su2WaveEllipticRayAnsatz ω k (1 / (ω ^ 2 - k ^ 2)) 1 0 A μ x := by
  rw [su2WaveBranchAAnsatz_def]

/-- Branch B (Isotropic Cartan-coupled `jacobiCn` wave): `α = k / √(ω² - k²)`, `κ = 1`,
`λ = 2 / (ω² - k²)`. -/
noncomputable def su2WaveBranchBAnsatz (ω k A : ℝ) : Fin 4 → (Fin 4 → ℝ) → su (Fin 2) :=
  su2WaveEllipticRayAnsatz ω k (2 / (ω ^ 2 - k ^ 2)) 1 (k / Real.sqrt (ω ^ 2 - k ^ 2)) A
theorem su2WaveBranchBAnsatz_def (ω k A : ℝ) :
    su2WaveBranchBAnsatz ω k A =
      su2WaveEllipticRayAnsatz ω k (2 / (ω ^ 2 - k ^ 2)) 1 (k / Real.sqrt (ω ^ 2 - k ^ 2)) A := by
  unfold su2WaveBranchBAnsatz; rfl
@[simp] theorem su2WaveBranchBAnsatz_apply (ω k A : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    su2WaveBranchBAnsatz ω k A μ x =
      su2WaveEllipticRayAnsatz ω k (2 / (ω ^ 2 - k ^ 2)) 1
        (k / Real.sqrt (ω ^ 2 - k ^ 2)) A μ x := by rw [su2WaveBranchBAnsatz_def]

/-- Branch C (Linearly polarized Cartan-induced `jacobiCn` wave): `α = k / √(ω² - k²)`, `κ = 0`,
`λ = 1 / (ω² - k²)`. -/
noncomputable def su2WaveBranchCAnsatz (ω k A : ℝ) : Fin 4 → (Fin 4 → ℝ) → su (Fin 2) :=
  su2WaveEllipticRayAnsatz ω k (1 / (ω ^ 2 - k ^ 2)) 0 (k / Real.sqrt (ω ^ 2 - k ^ 2)) A
theorem su2WaveBranchCAnsatz_def (ω k A : ℝ) :
    su2WaveBranchCAnsatz ω k A =
      su2WaveEllipticRayAnsatz ω k (1 / (ω ^ 2 - k ^ 2)) 0 (k / Real.sqrt (ω ^ 2 - k ^ 2)) A := by
  unfold su2WaveBranchCAnsatz; rfl
@[simp] theorem su2WaveBranchCAnsatz_apply (ω k A : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    su2WaveBranchCAnsatz ω k A μ x =
      su2WaveEllipticRayAnsatz ω k (1 / (ω ^ 2 - k ^ 2)) 0
        (k / Real.sqrt (ω ^ 2 - k ^ 2)) A μ x := by rw [su2WaveBranchCAnsatz_def]

/-- Global 4D Yang-Mills solution theorem for any `0 ≤ λ` proportional-ray `jacobiCn` ansatz
whose parameters `(α, κ, λ)` satisfy the cubic-matching equations. -/
theorem isYangMillsSolution_su2WaveEllipticRayAnsatz {ω k lam κ α A : ℝ}
    (hk : k ≠ 0) (hlam : 0 ≤ lam)
    (heq1 : α * (1 + κ ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0)
    (heq2 : (κ ^ 2 + su2WaveGamma ω k * α ^ 2) - (ω ^ 2 - k ^ 2) * lam = 0)
    (heq3 : κ * (1 + su2WaveGamma ω k * α ^ 2 - (ω ^ 2 - k ^ 2) * lam) = 0) :
    IsYangMillsSolution (su2WaveEllipticRayAnsatz ω k lam κ α A) := by
  rw [su2WaveEllipticRayAnsatz_def]
  set f := ellipticWaveProfile lam A
  have hf : Differentiable ℝ f := differentiable_ellipticWaveProfile lam A
  have hf' : Differentiable ℝ (deriv f) := differentiable_deriv_ellipticWaveProfile hlam A
  have hc0 : Differentiable ℝ (fun v ↦ α * f v - ω) := (hf.const_mul α).sub_const ω
  have hc0' : Differentiable ℝ (deriv (fun v ↦ α * f v - ω)) := by
    rw [show deriv (fun v ↦ α * f v - ω) = fun v ↦ α * deriv f v from
      funext fun v ↦ by rw [deriv_sub_const, deriv_const_mul _ (hf v)]]
    exact hf'.const_mul α
  have hc2 : Differentiable ℝ (fun v ↦ κ * f v) := hf.const_mul κ
  have hc2' : Differentiable ℝ (deriv (fun v ↦ κ * f v)) := by
    rw [show deriv (fun v ↦ κ * f v) = fun v ↦ κ * deriv f v from
      funext fun v ↦ deriv_const_mul _ (hf v)]
    exact hf'.const_mul κ
  have hc3 : Differentiable ℝ (fun v ↦ -(ω / k) * (α * f v) + k) :=
    ((hf.const_mul α).const_mul (-(ω / k))).add_const k
  have hc3' : Differentiable ℝ (deriv (fun v ↦ -(ω / k) * (α * f v) + k)) := by
    rw [show deriv (fun v ↦ -(ω / k) * (α * f v) + k) = fun v ↦ -(ω / k) * (α * deriv f v) from
      funext fun v ↦ by
        rw [deriv_add_const, deriv_const_mul _ ((hf.const_mul α) v), deriv_const_mul _ (hf v)]]
    exact (hf'.const_mul α).const_mul (-(ω / k))
  refine isYangMillsSolution_su2WaveAnsatz_of_odes hk hc0 hc0' hf hf' hc2 hc2' hc3 hc3'
    (fun v ↦ by simp [su2WaveK_apply, su2WaveOmega_apply]) (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · have hOeq : su2WaveOmega ω (fun v ↦ α * f v - ω) = fun v ↦ α * f v :=
      funext fun t ↦ by simp [su2WaveOmega_apply]
    rw [hOeq, show deriv (fun v ↦ α * f v) = fun v ↦ α * deriv f v from
        funext fun t ↦ deriv_const_mul _ (hf t),
      deriv_const_mul _ (hf' v), deriv_deriv_ellipticWaveProfile_eq hlam A v]
    linear_combination f v ^ 3 * heq1
  · rw [deriv_deriv_ellipticWaveProfile_eq hlam A v,
      show su2WaveOmega ω (fun v ↦ α * f v - ω) v = α * f v by simp [su2WaveOmega_apply]]
    linear_combination f v ^ 3 * heq2
  · rw [show deriv (fun v ↦ κ * f v) = fun v ↦ κ * deriv f v from
        funext fun t ↦ deriv_const_mul _ (hf t),
      deriv_const_mul _ (hf' v), deriv_deriv_ellipticWaveProfile_eq hlam A v,
      show su2WaveOmega ω (fun v ↦ α * f v - ω) v = α * f v by simp [su2WaveOmega_apply]]
    linear_combination f v ^ 3 * heq3

private lemma gamma_mul_branch_alpha_sq {ω k : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2) :
    su2WaveGamma ω k * (k / Real.sqrt (ω ^ 2 - k ^ 2)) ^ 2 = 1 := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  rw [su2WaveGamma_def, div_pow, Real.sq_sqrt hpos.le]; field_simp [hk, ne_of_gt hpos]

/-- Global 4D Yang-Mills solution theorem for Branch A (`jacobiCn` pure transverse wave). -/
theorem isYangMillsSolution_su2WaveBranchA {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2) :
    IsYangMillsSolution (su2WaveBranchAAnsatz ω k A) := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  have hne : ω ^ 2 - k ^ 2 ≠ 0 := ne_of_gt hpos
  rw [su2WaveBranchAAnsatz_def]
  refine isYangMillsSolution_su2WaveEllipticRayAnsatz hk (one_div_nonneg.mpr hpos.le)
    (by simp) (by field_simp [hne]; ring) (by rw [su2WaveGamma_def]; field_simp [hne]; ring)

/-- Global 4D Yang-Mills solution theorem for Branch B (`jacobiCn` isotropic coupled wave). -/
theorem isYangMillsSolution_su2WaveBranchB {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2) :
    IsYangMillsSolution (su2WaveBranchBAnsatz ω k A) := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  have hne : ω ^ 2 - k ^ 2 ≠ 0 := ne_of_gt hpos
  have hga := gamma_mul_branch_alpha_sq hk hwk
  rw [su2WaveBranchBAnsatz_def]
  refine isYangMillsSolution_su2WaveEllipticRayAnsatz hk (div_nonneg (by norm_num) hpos.le)
    (by field_simp [hne]; ring) (by rw [hga]; field_simp [hne]; ring)
    (by rw [hga]; field_simp [hne]; ring)

/-- Global 4D Yang-Mills solution theorem for Branch C (`jacobiCn` linearly polarized wave). -/
theorem isYangMillsSolution_su2WaveBranchC {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2) :
    IsYangMillsSolution (su2WaveBranchCAnsatz ω k A) := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  have hne : ω ^ 2 - k ^ 2 ≠ 0 := ne_of_gt hpos
  have hga := gamma_mul_branch_alpha_sq hk hwk
  rw [su2WaveBranchCAnsatz_def]
  refine isYangMillsSolution_su2WaveEllipticRayAnsatz hk (one_div_nonneg.mpr hpos.le)
    (by field_simp [hne]; ring) (by rw [hga]; field_simp [hne]; ring) (by simp)

/-- Non-triviality (non-pure-gauge field strength) of Branch A at `x = 0` when `A ≠ 0`. -/
theorem ymFieldStrength_su2WaveBranchA_ne_zero {ω k A : ℝ} (hA : A ≠ 0) :
    ymFieldStrength (su2WaveBranchAAnsatz ω k A) 1 2 0 ≠ 0 := by
  rw [su2WaveBranchAAnsatz_def, su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_12,
    show su2WavePhase ω k 0 = 0 by simp [su2WavePhase_apply], ellipticWaveProfile_zero, one_mul,
    ne_eq, su2Gen2_smul_eq_zero_iff 0]
  exact mul_ne_zero hA hA

/-- Non-triviality (non-pure-gauge field strength) of Branch B at `x = 0` when `A ≠ 0`. -/
theorem ymFieldStrength_su2WaveBranchB_ne_zero {ω k A : ℝ} (hA : A ≠ 0) :
    ymFieldStrength (su2WaveBranchBAnsatz ω k A) 1 2 0 ≠ 0 := by
  rw [su2WaveBranchBAnsatz_def, su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_12,
    show su2WavePhase ω k 0 = 0 by simp [su2WavePhase_apply], ellipticWaveProfile_zero, one_mul,
    ne_eq, su2Gen2_smul_eq_zero_iff 0]
  exact mul_ne_zero hA hA

/-- Non-triviality (non-pure-gauge field strength) of Branch C at `x = 0` when `k ≠ 0`,
`k² < ω²`, and `A ≠ 0`. -/
theorem ymFieldStrength_su2WaveBranchC_ne_zero {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2)
    (hA : A ≠ 0) :
    ymFieldStrength (su2WaveBranchCAnsatz ω k A) 0 1 0 ≠ 0 := by
  rw [su2WaveBranchCAnsatz_def, su2WaveEllipticRayAnsatz_def,
    ymFieldStrength_su2WaveAnsatz_01 _ _ _ _ _ _ _ ((differentiable_ellipticWaveProfile _ _) _),
    show su2WavePhase ω k 0 = 0 by simp [su2WavePhase_apply], deriv_ellipticWaveProfile_eq,
    su2WaveOmega_apply, ellipticWaveProfile_zero, mul_zero, TauCeti.Real.jacobiSn_zero,
    mul_zero, zero_mul, mul_zero, zero_smul, zero_add, sub_add_cancel, ne_eq,
    su2RotT2_smul_eq_zero_iff]
  have hsq : Real.sqrt (ω ^ 2 - k ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hwk))
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hk hsq) hA) hA

/-! ### Energy density, Poynting flux, and the energy-momentum sum rule -/

private lemma traceBilinForm_su2Rot_combo (θ a1 a2 a3 b1 b2 b3 : ℝ) :
    traceBilinForm (Fin 2)
      ((a1 • su2RotT1 θ + a2 • su2RotT2 θ + a3 • su2Gen 2 : su (Fin 2)) :
        Matrix (Fin 2) (Fin 2) ℂ)
      ((b1 • su2RotT1 θ + b2 • su2RotT2 θ + b3 • su2Gen 2 : su (Fin 2)) :
        Matrix (Fin 2) (Fin 2) ℂ) = (1 / 2) * (a1 * b1 + a2 * b2 + a3 * b3) := by
  rw [traceBilinForm_apply,
    conjTranspose_eq_neg_of_mem_su (a1 • su2RotT1 θ + a2 • su2RotT2 θ + a3 • su2Gen 2).2,
    Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, trace_su2Rot_combo_re]
  ring

private lemma ellipticRay_fields {ω k lam κ α A : ℝ} (hk : k ≠ 0) (x : Fin 4 → ℝ) :
    let f := ellipticWaveProfile lam A
    let v := su2WavePhase ω k x
    ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 0 1 x =
      (-ω * deriv f v) • su2RotT1 v + (α * f v ^ 2) • su2RotT2 v + (0 : ℝ) • su2Gen 2 ∧
    ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 0 2 x =
      (-(α * κ * f v ^ 2)) • su2RotT1 v + (-ω * κ * deriv f v) • su2RotT2 v +
        (0 : ℝ) • su2Gen 2 ∧
    ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 0 3 x =
      (0 : ℝ) • su2RotT1 v + (0 : ℝ) • su2RotT2 v +
        ((ω ^ 2 - k ^ 2) / k * α * deriv f v) • su2Gen 2 ∧
    ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 1 2 x =
      (0 : ℝ) • su2RotT1 v + (0 : ℝ) • su2RotT2 v + (κ * f v ^ 2) • su2Gen 2 ∧
    ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 3 1 x =
      (k * deriv f v) • su2RotT1 v + (-(ω / k) * α * f v ^ 2) • su2RotT2 v +
        (0 : ℝ) • su2Gen 2 ∧
    ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 2 3 x =
      (-(ω / k) * α * κ * f v ^ 2) • su2RotT1 v + (-k * κ * deriv f v) • su2RotT2 v +
        (0 : ℝ) • su2Gen 2 := by
  set f := ellipticWaveProfile lam A
  set v := su2WavePhase ω k x
  have hf : Differentiable ℝ f := differentiable_ellipticWaveProfile lam A
  have hc0 : DifferentiableAt ℝ (fun t ↦ α * f t - ω) v := ((hf v).const_mul α).sub_const ω
  have hc2 : DifferentiableAt ℝ (fun t ↦ κ * f t) v := (hf v).const_mul κ
  have hc3 : DifferentiableAt ℝ (fun t ↦ -(ω / k) * (α * f t) + k) v :=
    (((hf v).const_mul α).const_mul (-(ω / k))).add_const k
  have hd2 : deriv (fun t ↦ κ * f t) v = κ * deriv f v := deriv_const_mul _ (hf v)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_01 _ _ _ _ _ _ _ (hf v),
      su2WaveOmega_apply, sub_add_cancel, zero_smul, add_zero, sq]; module
  · rw [su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_02 _ _ _ _ _ _ _ hc2, hd2,
      su2WaveOmega_apply, sub_add_cancel, zero_smul, add_zero, sq]; module
  · rw [su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_03 _ _ _ _ _ _ _ hc0 hc3,
      deriv_su2WaveK, deriv_su2WaveOmega,
      show deriv (fun t ↦ α * f t - ω) v = α * deriv f v by
        rw [deriv_sub_const, deriv_const_mul _ (hf v)],
      show deriv (fun t ↦ -(ω / k) * (α * f t) + k) v = -(ω / k) * (α * deriv f v) by
        rw [deriv_add_const, deriv_const_mul _ ((hf v).const_mul α), deriv_const_mul _ (hf v)]]
    simp only [zero_smul, zero_add]; congr 1; field_simp [hk]; ring
  · rw [su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_12, sq]; module
  · rw [su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_31 _ _ _ _ _ _ _ (hf v),
      su2WaveK_apply, add_sub_cancel_right, zero_smul, add_zero, sq]; module
  · rw [su2WaveEllipticRayAnsatz_def, ymFieldStrength_su2WaveAnsatz_23 _ _ _ _ _ _ _ hc2, hd2,
      su2WaveK_apply, add_sub_cancel_right, zero_smul, add_zero, sq]; module

/-- General energy density `T₀₀` for `su2WaveEllipticRayAnsatz` at shared first integral
`E₀ = (λ / 2) A⁴`. -/
theorem ymEnergyMomentum_00_su2WaveEllipticRayAnsatz {ω k lam κ α A : ℝ}
    (hk : k ≠ 0) (hlam : 0 ≤ lam) (x : Fin 4 → ℝ) :
    ymEnergyMomentum (su2WaveEllipticRayAnsatz ω k lam κ α A) 0 0 x =
      (1 / 2) * ((((ω ^ 2 + k ^ 2) * (1 + κ ^ 2) +
          α ^ 2 * (ω ^ 2 - k ^ 2) ^ 2 / k ^ 2) *
            ((lam / 2) * A ^ 4 -
              (lam / 2) * ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4)) +
        (α ^ 2 * (ω ^ 2 + k ^ 2) / k ^ 2 * (1 + κ ^ 2) + κ ^ 2) *
          ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4) := by
  obtain ⟨h01, h02, h03, h12, h31, h23⟩ := ellipticRay_fields (lam := lam) (κ := κ) (α := α)
    (A := A) hk x
  set f := ellipticWaveProfile lam A
  set v := su2WavePhase ω k x
  have h13 : ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 1 3 x =
      (-k * deriv f v) • su2RotT1 v + ((ω / k) * α * f v ^ 2) • su2RotT2 v +
        (0 : ℝ) • su2Gen 2 := by
    rw [ymFieldStrength_swap _ 3 1, h31]; module
  rw [ymEnergyMomentum_00_eq, h01, h02, h03, h12, h13, h23,
    traceBilinForm_su2Rot_combo, traceBilinForm_su2Rot_combo, traceBilinForm_su2Rot_combo,
    traceBilinForm_su2Rot_combo, traceBilinForm_su2Rot_combo, traceBilinForm_su2Rot_combo]
  have hfi : deriv f v ^ 2 = (lam / 2) * A ^ 4 - (lam / 2) * f v ^ 4 := by
    linarith [deriv_sq_ellipticWaveProfile_eq hlam A v]
  trans (1 / 2) * (((ω ^ 2 + k ^ 2) * (1 + κ ^ 2) +
      α ^ 2 * (ω ^ 2 - k ^ 2) ^ 2 / k ^ 2) * deriv f v ^ 2 +
    (α ^ 2 * (ω ^ 2 + k ^ 2) / k ^ 2 * (1 + κ ^ 2) + κ ^ 2) * f v ^ 4)
  · field_simp [hk]; ring
  · rw [hfi]

/-- General Poynting flux `S_z = T^{03}` for `su2WaveEllipticRayAnsatz` at shared first
integral `E₀ = (λ / 2) A⁴`. -/
theorem ymPoyntingZ_su2WaveEllipticRayAnsatz {ω k lam κ α A : ℝ}
    (hk : k ≠ 0) (hlam : 0 ≤ lam) (x : Fin 4 → ℝ) :
    ymPoyntingZ (su2WaveEllipticRayAnsatz ω k lam κ α A) x =
      ω * k * (1 + κ ^ 2) *
          ((lam / 2) * A ^ 4 -
            (lam / 2) * ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4) +
        (ω / k) * α ^ 2 * (1 + κ ^ 2) *
          ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4 := by
  obtain ⟨h01, h02, _, _, h31, h23⟩ := ellipticRay_fields (lam := lam) (κ := κ) (α := α)
    (A := A) hk x
  set f := ellipticWaveProfile lam A
  set v := su2WavePhase ω k x
  have h32 : ymFieldStrength (su2WaveEllipticRayAnsatz ω k lam κ α A) 3 2 x =
      ((ω / k) * α * κ * f v ^ 2) • su2RotT1 v + (k * κ * deriv f v) • su2RotT2 v +
        (0 : ℝ) • su2Gen 2 := by
    rw [ymFieldStrength_swap _ 2 3, h23]; module
  rw [ymPoyntingZ_eq, h01, h31, h02, h32, traceBilinForm_su2Rot_combo, traceBilinForm_su2Rot_combo]
  have hfi : deriv f v ^ 2 = (lam / 2) * A ^ 4 - (lam / 2) * f v ^ 4 := by
    linarith [deriv_sq_ellipticWaveProfile_eq hlam A v]
  trans ω * k * (1 + κ ^ 2) * deriv f v ^ 2 + (ω / k) * α ^ 2 * (1 + κ ^ 2) * f v ^ 4
  · ring
  · rw [hfi]

/-- Branch A energy density `ρ_A(x) = (ω² + k²) E₀ - k² / (ω² - k²) f(v(x))⁴`. -/
theorem ymEnergyMomentum_00_branchA {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2)
    (x : Fin 4 → ℝ) :
    let lam := 1 / (ω ^ 2 - k ^ 2)
    let E0 := (lam / 2) * A ^ 4
    ymEnergyMomentum (su2WaveBranchAAnsatz ω k A) 0 0 x =
      (ω ^ 2 + k ^ 2) * E0 -
        k ^ 2 / (ω ^ 2 - k ^ 2) * ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4 := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  rw [su2WaveBranchAAnsatz_def,
    ymEnergyMomentum_00_su2WaveEllipticRayAnsatz hk (one_div_nonneg.mpr hpos.le) x]
  field_simp [ne_of_gt hpos]; ring

/-- Branch A Poynting flux `S_{z,A}(x) = 2 ω k E₀ - ω k / (ω² - k²) f(v(x))⁴`. -/
theorem ymPoyntingZ_branchA {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2) (x : Fin 4 → ℝ) :
    let lam := 1 / (ω ^ 2 - k ^ 2)
    let E0 := (lam / 2) * A ^ 4
    ymPoyntingZ (su2WaveBranchAAnsatz ω k A) x =
      2 * ω * k * E0 -
        ω * k / (ω ^ 2 - k ^ 2) * ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4 := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  rw [su2WaveBranchAAnsatz_def,
    ymPoyntingZ_su2WaveEllipticRayAnsatz hk (one_div_nonneg.mpr hpos.le) x]
  field_simp [ne_of_gt hpos]; ring

/-- Branch B energy density `ρ_B(x) = (1 / 2) (3 ω² + k²) E₀` (exact `f⁴` cancellation). -/
theorem ymEnergyMomentum_00_branchB {ω k A_B : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2)
    (x : Fin 4 → ℝ) :
    let lamB := 2 / (ω ^ 2 - k ^ 2)
    let E0 := (lamB / 2) * A_B ^ 4
    ymEnergyMomentum (su2WaveBranchBAnsatz ω k A_B) 0 0 x =
      (1 / 2) * (3 * ω ^ 2 + k ^ 2) * E0 := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  rw [su2WaveBranchBAnsatz_def,
    ymEnergyMomentum_00_su2WaveEllipticRayAnsatz hk (div_nonneg (by norm_num) hpos.le) x,
    div_pow, Real.sq_sqrt hpos.le]
  field_simp [hk, ne_of_gt hpos]; ring

/-- Branch B Poynting flux `S_{z,B}(x) = 2 ω k E₀` (exact `f⁴` cancellation). -/
theorem ymPoyntingZ_branchB {ω k A_B : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2) (x : Fin 4 → ℝ) :
    let lamB := 2 / (ω ^ 2 - k ^ 2)
    let E0 := (lamB / 2) * A_B ^ 4
    ymPoyntingZ (su2WaveBranchBAnsatz ω k A_B) x = 2 * ω * k * E0 := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  rw [su2WaveBranchBAnsatz_def,
    ymPoyntingZ_su2WaveEllipticRayAnsatz hk (div_nonneg (by norm_num) hpos.le) x,
    div_pow, Real.sq_sqrt hpos.le]
  field_simp [hk, ne_of_gt hpos]; ring

/-- Spacetime constancy of Branch B energy density and Poynting flux. -/
theorem ymEnergyMomentum_branchB_const {ω k A_B : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2)
    (x y : Fin 4 → ℝ) :
    ymEnergyMomentum (su2WaveBranchBAnsatz ω k A_B) 0 0 x =
        ymEnergyMomentum (su2WaveBranchBAnsatz ω k A_B) 0 0 y ∧
      ymPoyntingZ (su2WaveBranchBAnsatz ω k A_B) x =
        ymPoyntingZ (su2WaveBranchBAnsatz ω k A_B) y :=
  ⟨by rw [ymEnergyMomentum_00_branchB hk hwk x, ymEnergyMomentum_00_branchB hk hwk y],
    by rw [ymPoyntingZ_branchB hk hwk x, ymPoyntingZ_branchB hk hwk y]⟩

/-- Branch C energy density `ρ_C(x) = ω² E₀ + k² / (2 (ω² - k²)) f(v(x))⁴`. -/
theorem ymEnergyMomentum_00_branchC {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2)
    (x : Fin 4 → ℝ) :
    let lam := 1 / (ω ^ 2 - k ^ 2)
    let E0 := (lam / 2) * A ^ 4
    ymEnergyMomentum (su2WaveBranchCAnsatz ω k A) 0 0 x =
      ω ^ 2 * E0 +
        k ^ 2 / (2 * (ω ^ 2 - k ^ 2)) * ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4 := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  rw [su2WaveBranchCAnsatz_def,
    ymEnergyMomentum_00_su2WaveEllipticRayAnsatz hk (one_div_nonneg.mpr hpos.le) x,
    div_pow, Real.sq_sqrt hpos.le]
  field_simp [hk, ne_of_gt hpos]; ring

/-- Branch C Poynting flux `S_{z,C}(x) = ω k E₀ + ω k / (2 (ω² - k²)) f(v(x))⁴`. -/
theorem ymPoyntingZ_branchC {ω k A : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2) (x : Fin 4 → ℝ) :
    let lam := 1 / (ω ^ 2 - k ^ 2)
    let E0 := (lam / 2) * A ^ 4
    ymPoyntingZ (su2WaveBranchCAnsatz ω k A) x =
      ω * k * E0 +
        ω * k / (2 * (ω ^ 2 - k ^ 2)) * ellipticWaveProfile lam A (su2WavePhase ω k x) ^ 4 := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  rw [su2WaveBranchCAnsatz_def,
    ymPoyntingZ_su2WaveEllipticRayAnsatz hk (one_div_nonneg.mpr hpos.le) x,
    div_pow, Real.sq_sqrt hpos.le]
  field_simp [hk, ne_of_gt hpos]; ring

private lemma ellipticWaveProfile_pow_four_le (lam A v : ℝ) :
    ellipticWaveProfile lam A v ^ 4 ≤ A ^ 4 := by
  rw [ellipticWaveProfile_def, mul_pow]
  have hcn2 : TauCeti.Real.jacobiCn lemniscateModulus (Real.sqrt lam * A * v) ^ 2 ≤ 1 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq lemniscateModulus (Real.sqrt lam * A * v),
      sq_nonneg (TauCeti.Real.jacobiSn lemniscateModulus (Real.sqrt lam * A * v))]
  have hcn4 : TauCeti.Real.jacobiCn lemniscateModulus (Real.sqrt lam * A * v) ^ 4 ≤ 1 := by
    nlinarith [sq_nonneg (TauCeti.Real.jacobiCn lemniscateModulus (Real.sqrt lam * A * v))]
  exact mul_le_of_le_one_right (by positivity) hcn4

/-- Uniform positive energy-density mass-gap lower bounds for Branches A, B, and C when `A ≠ 0`
(and `A_B ≠ 0`), proving non-zero energy-density baselines globally on 4D spacetime. -/
theorem branch_energyDensity_pos {ω k A A_B : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2)
    (hA : A ≠ 0) (hAB : A_B ≠ 0) (x : Fin 4 → ℝ) :
    0 < ymEnergyMomentum (su2WaveBranchAAnsatz ω k A) 0 0 x ∧
      0 < ymEnergyMomentum (su2WaveBranchBAnsatz ω k A_B) 0 0 x ∧
      0 < ymEnergyMomentum (su2WaveBranchCAnsatz ω k A) 0 0 x := by
  have hpos : 0 < ω ^ 2 - k ^ 2 := sub_pos.mpr hwk
  have hA4 : 0 < A ^ 4 := by positivity
  have hAB4 : 0 < A_B ^ 4 := by positivity
  have hw2 : 0 < ω ^ 2 := lt_of_le_of_lt (sq_nonneg k) hwk
  have hf4_le := ellipticWaveProfile_pow_four_le (1 / (ω ^ 2 - k ^ 2)) A (su2WavePhase ω k x)
  refine ⟨?_, ?_, ?_⟩
  · rw [ymEnergyMomentum_00_branchA hk hwk x]
    have hlow : (ω ^ 2 + k ^ 2) * (1 / (ω ^ 2 - k ^ 2) / 2 * A ^ 4) -
        k ^ 2 / (ω ^ 2 - k ^ 2) * A ^ 4 = (1 / 2) * A ^ 4 := by
      field_simp [ne_of_gt hpos]; ring
    linarith [mul_le_mul_of_nonneg_left hf4_le (div_nonneg (sq_nonneg k) hpos.le)]
  · rw [ymEnergyMomentum_00_branchB hk hwk x]; positivity
  · rw [ymEnergyMomentum_00_branchC hk hwk x]
    have h2 : 0 ≤ k ^ 2 / (2 * (ω ^ 2 - k ^ 2)) *
        ellipticWaveProfile (1 / (ω ^ 2 - k ^ 2)) A (su2WavePhase ω k x) ^ 4 := by positivity
    linarith [show 0 < ω ^ 2 * (1 / (ω ^ 2 - k ^ 2) / 2 * A ^ 4) by positivity]

/-- Exact energy-momentum sum rule: at shared first integral
`E₀ = (1 / (2 (ω² - k²))) A⁴ = (1 / (ω² - k²)) A_B⁴` (equivalently `A_B⁴ = (1 / 2) A⁴`),
`(1 / 2) ρ_A(x) + ρ_C(x) = ρ_B(x)` and `(1 / 2) S_{z,A}(x) + S_{z,C}(x) = S_{z,B}(x)` hold
globally for all `x : Fin 4 → ℝ`. -/
theorem energyMomentum_sumRule {ω k A A_B : ℝ} (hk : k ≠ 0) (hwk : k ^ 2 < ω ^ 2)
    (hAB : A_B ^ 4 = (1 / 2) * A ^ 4) (x : Fin 4 → ℝ) :
    (1 / 2) * ymEnergyMomentum (su2WaveBranchAAnsatz ω k A) 0 0 x +
        ymEnergyMomentum (su2WaveBranchCAnsatz ω k A) 0 0 x =
      ymEnergyMomentum (su2WaveBranchBAnsatz ω k A_B) 0 0 x ∧
    (1 / 2) * ymPoyntingZ (su2WaveBranchAAnsatz ω k A) x +
        ymPoyntingZ (su2WaveBranchCAnsatz ω k A) x =
      ymPoyntingZ (su2WaveBranchBAnsatz ω k A_B) x := by
  have hne : ω ^ 2 - k ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hwk)
  refine ⟨?_, ?_⟩
  · rw [ymEnergyMomentum_00_branchA hk hwk x, ymEnergyMomentum_00_branchC hk hwk x,
      ymEnergyMomentum_00_branchB hk hwk x, hAB]
    field_simp [hne]; ring
  · rw [ymPoyntingZ_branchA hk hwk x, ymPoyntingZ_branchC hk hwk x,
      ymPoyntingZ_branchB hk hwk x, hAB]
    field_simp [hne]; ring

end Papers.arxiv_2605_06379
