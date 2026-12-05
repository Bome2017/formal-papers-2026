module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "Systematic
   Extraction of Exact Yang-Mills Solutions via Algebraic Tensor Ring Decomposition",
   arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_06379.LieSu2
public import Papers.arxiv_2605_06379.TensorRingAlgebra
public import Papers.arxiv_2605_06379.YangMillsDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dynamical Helical Flux Tubes, Differential Ideals, and Four-Branch Bifurcation

Formalization of Section IV (`\label{sec:static_flux_tubes}`) of `arXiv:2605.06379v1` and
Section II (`\label{sec:sm_flux_tubes}`) of its Supplemental Material under standard Lean axioms:

1. **Helical skeleton & ansatz** on 4D cylindrical spacetime `(t, r, φ, z)` (`0 < r = x 1`):
   phase `θ = n φ + k z - ω t`, pure-gauge skeleton `U = exp(θ T₃)` with Maurer-Cartan forms
   `(-ω T₃, 0, n T₃, k T₃)`, longitudinal deformations `Ω = K + ω`, `Φ̃ = Φ - n`, `W̃ = W - k`,
   and the helical ansatz `helicalFluxAnsatz`.
2. **Cylindrical field strengths & Yang-Mills currents**: exact components `F_{μν}` (`F_{01} =
   -Ω' T₃`) and cylindrical currents `cylYmCurrent A ν x` (`ν = 0, 1, 2, 3`), extracting the
   primary Gauss ideal `I_Gauss : Ω (Φ̃ c₁ + r W̃ c₂) = 0` and secondary radial ideal `I_Radial`.
3. **Exhaustive bifurcation** (`helical_ideal_bifurcation`) into:
   - **Branch A** (`c₁ = c₂ = 0`): decoupled Laplace/Coulomb equations and explicit logarithmic
     solution `IsCylYangMillsSolution`.
   - **Branch B** (`c₁ ≠ 0, c₂ ≠ 0, Ω ≠ 0`): repaired Gauss locking `Γ = Φ̃/(r c₂) = -W̃/c₁` and
     radial constraint `2 r² c₂² Γ (c₁/c₂)' = 0`, giving proportional transverse regimes
     `c₁ = α c₂` (subsuming isotropic `B1`, `c₁ = ± c₂`), plus counterexamples to the swapped
     `c₁ ↔ c₂` formulas in Eqs. 257 and 263.
   - **Branch C** (`c₂ = 0, Ω ≠ 0`): repaired symmetric Meissner ODEs, core regularity
     (`c₁ = β r`) and sharp quartic Taylor profile `Ω(r) = Ω₀ + (1/16) β² Ω₀ r⁴`, Artinian
     asymptotic truncation, and exact Bessel `K₁(M r)` solution with exponential decay
     (`M² = W̃_∞² - Ω_∞² > 0`).
   - **Branch D** (`Ω = 0`): pure magnetic vortex ODEs and asymptotic Bessel `K₁(|W̃_∞| r)` tail.
-/

public section

namespace Papers.arxiv_2605_06379

open Complex Matrix LieAlgebra.Unitary Filter Set Topology
open scoped Matrix.Norms.Elementwise Papers.arxiv_2605_06379

/-! ### Helical phase, pure-gauge skeleton, deformations, and ansatz -/

/-- Helical phase `θ(t, r, φ, z) = n φ + k z - ω t` on 4D cylindrical spacetime `Fin 4 → ℝ`. -/
def helicalPhase (n k ω : ℝ) (x : Fin 4 → ℝ) : ℝ := n * x 2 + k * x 3 - ω * x 0

/-- Definitional formula for `helicalPhase`. -/
theorem helicalPhase_def (n k ω : ℝ) :
    helicalPhase n k ω = fun x ↦ n * x 2 + k * x 3 - ω * x 0 := by unfold helicalPhase; rfl

/-- Pointwise evaluation of `helicalPhase`. -/
@[simp] theorem helicalPhase_apply (n k ω : ℝ) (x : Fin 4 → ℝ) :
    helicalPhase n k ω x = n * x 2 + k * x 3 - ω * x 0 := by unfold helicalPhase; rfl

private lemma helicalPhase_eq_sum (n k ω : ℝ) (x : Fin 4 → ℝ) :
    helicalPhase n k ω x = ∑ i : Fin 4, (![-ω, 0, n, k] : Fin 4 → ℝ) i * x i := by
  simp only [helicalPhase_apply, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Pure-gauge helical `SU(2)` skeleton `U(x) = exp((n φ + k z - ω t) T₃)`. -/
noncomputable def helicalVacGauge (n k ω : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Exp (helicalPhase n k ω x)

/-- Definitional formula for `helicalVacGauge`. -/
theorem helicalVacGauge_def (n k ω : ℝ) :
    helicalVacGauge n k ω = fun x ↦ su2Exp (helicalPhase n k ω x) := by
  unfold helicalVacGauge; rfl

/-- Pointwise evaluation of `helicalVacGauge`. -/
@[simp] theorem helicalVacGauge_apply (n k ω : ℝ) (x : Fin 4 → ℝ) :
    helicalVacGauge n k ω x = su2Exp (n * x 2 + k * x 3 - ω * x 0) := by
  unfold helicalVacGauge helicalPhase; rfl

/-- The pure-gauge helical transformation lies in `SU(2)` everywhere. -/
theorem helicalVacGauge_mem_specialUnitaryGroup (n k ω : ℝ) (x : Fin 4 → ℝ) :
    helicalVacGauge n k ω x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  su2Exp_mem_specialUnitaryGroup (helicalPhase n k ω x)

private lemma partialDeriv_comp_helicalPhase {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n k ω : ℝ) (μ : Fin 4) {g : ℝ → E} {x : Fin 4 → ℝ}
    (hg : Differentiable ℝ g) :
    partialDeriv μ (fun y ↦ g (helicalPhase n k ω y)) x =
      (![-ω, 0, n, k] : Fin 4 → ℝ) μ • deriv g (helicalPhase n k ω x) := by
  have hθ : (fun y ↦ g (helicalPhase n k ω y)) =
      fun y ↦ g (∑ i : Fin 4, (![-ω, 0, n, k] : Fin 4 → ℝ) i * y i) :=
    funext fun y ↦ by rw [helicalPhase_eq_sum]
  have hcomp := partialDeriv_comp_affine (μ := μ) (c := ![-ω, 0, n, k]) (g := g) (x := x) (hg _)
  rwa [← hθ, ← helicalPhase_eq_sum] at hcomp

/-- Maurer-Cartan pure-gauge vacuum connection `U⁻¹ ∂_μ U` of `helicalVacGauge`:
`(-ω T₃, 0, n T₃, k T₃)`. -/
theorem maurerCartanConn_helicalVacGauge (n k ω : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    maurerCartanConn (helicalVacGauge n k ω) μ x =
      (![-ω, 0, n, k] : Fin 4 → ℝ) μ • (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [maurerCartanConn_def, helicalVacGauge_def,
    partialDeriv_comp_helicalPhase n k ω μ (fun _ ↦ (hasDerivAt_su2Exp _).differentiableAt),
    (hasDerivAt_su2Exp (helicalPhase n k ω x)).deriv, mul_smul_comm]
  dsimp only
  rw [su2Exp_conjTranspose, ← Matrix.mul_assoc, su2Exp_neg_mul_su2Exp, Matrix.one_mul]

/-- Temporal gauge deformation `Ω(r) = K(r) + ω`. -/
def helicalOmega (ω : ℝ) (K : ℝ → ℝ) (r : ℝ) : ℝ := K r + ω
theorem helicalOmega_def (ω : ℝ) (K : ℝ → ℝ) :
    helicalOmega ω K = fun r ↦ K r + ω := by unfold helicalOmega; rfl
@[simp] theorem helicalOmega_apply (ω : ℝ) (K : ℝ → ℝ) (r : ℝ) :
    helicalOmega ω K r = K r + ω := by unfold helicalOmega; rfl

/-- Azimuthal gauge deformation `Φ̃(r) = Φ(r) - n`. -/
def helicalPhiTilde (n : ℝ) (Φ : ℝ → ℝ) (r : ℝ) : ℝ := Φ r - n
theorem helicalPhiTilde_def (n : ℝ) (Φ : ℝ → ℝ) :
    helicalPhiTilde n Φ = fun r ↦ Φ r - n := by unfold helicalPhiTilde; rfl
@[simp] theorem helicalPhiTilde_apply (n : ℝ) (Φ : ℝ → ℝ) (r : ℝ) :
    helicalPhiTilde n Φ r = Φ r - n := by unfold helicalPhiTilde; rfl

/-- Longitudinal gauge deformation `W̃(r) = W(r) - k`. -/
def helicalWTilde (k : ℝ) (W : ℝ → ℝ) (r : ℝ) : ℝ := W r - k
theorem helicalWTilde_def (k : ℝ) (W : ℝ → ℝ) :
    helicalWTilde k W = fun r ↦ W r - k := by unfold helicalWTilde; rfl
@[simp] theorem helicalWTilde_apply (k : ℝ) (W : ℝ → ℝ) (r : ℝ) :
    helicalWTilde k W r = W r - k := by unfold helicalWTilde; rfl

private lemma deriv_helicalOmega (ω : ℝ) (K : ℝ → ℝ) (r : ℝ) :
    deriv (helicalOmega ω K) r = deriv K r := by rw [helicalOmega_def]; simp
private lemma deriv_helicalPhiTilde (n : ℝ) (Φ : ℝ → ℝ) (r : ℝ) :
    deriv (helicalPhiTilde n Φ) r = deriv Φ r := by rw [helicalPhiTilde_def]; simp
private lemma deriv_helicalWTilde (k : ℝ) (W : ℝ → ℝ) (r : ℝ) :
    deriv (helicalWTilde k W) r = deriv W r := by rw [helicalWTilde_def]; simp
private lemma differentiableAt_helicalPhiTilde {n : ℝ} {Φ : ℝ → ℝ} {r : ℝ}
    (hΦ : DifferentiableAt ℝ Φ r) : DifferentiableAt ℝ (helicalPhiTilde n Φ) r := by
  rw [helicalPhiTilde_def]; exact hΦ.sub_const n
private lemma differentiableAt_helicalWTilde {k : ℝ} {W : ℝ → ℝ} {r : ℝ}
    (hW : DifferentiableAt ℝ W r) : DifferentiableAt ℝ (helicalWTilde k W) r := by
  rw [helicalWTilde_def]; exact hW.sub_const k

/-- Dynamical helical flux tube ansatz in cylindrical coordinates `(t, r, φ, z)`:
`A_t = K(r) T₃`, `A_r = 0`, `A_φ = Φ(r) T₃ + r c₁(r) T₁(θ)`, `A_z = W(r) T₃ + c₂(r) T₁(θ)`. -/
noncomputable def helicalFluxAnsatz (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) :
    Fin 4 → (Fin 4 → ℝ) → su (Fin 2)
  | 0, x => K (x 1) • su2Gen 2
  | 1, _ => 0
  | 2, x => Φ (x 1) • su2Gen 2 + (x 1 * c1 (x 1)) • su2RotT1 (helicalPhase n k ω x)
  | 3, x => W (x 1) • su2Gen 2 + c2 (x 1) • su2RotT1 (helicalPhase n k ω x)

/-- Definitional formula for `helicalFluxAnsatz`. -/
theorem helicalFluxAnsatz_def (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    helicalFluxAnsatz n k ω K Φ W c1 c2 μ x =
      match μ with
      | 0 => K (x 1) • su2Gen 2
      | 1 => 0
      | 2 => Φ (x 1) • su2Gen 2 + (x 1 * c1 (x 1)) • su2RotT1 (helicalPhase n k ω x)
      | 3 => W (x 1) • su2Gen 2 + c2 (x 1) • su2RotT1 (helicalPhase n k ω x) := by
  unfold helicalFluxAnsatz; fin_cases μ <;> rfl

/-- Coordinatewise evaluation of `helicalFluxAnsatz`. -/
@[simp] theorem helicalFluxAnsatz_apply (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    helicalFluxAnsatz n k ω K Φ W c1 c2 μ x =
      if μ = 0 then K (x 1) • su2Gen 2
      else if μ = 1 then 0
      else if μ = 2 then
        Φ (x 1) • su2Gen 2 + (x 1 * c1 (x 1)) • su2RotT1 (n * x 2 + k * x 3 - ω * x 0)
      else W (x 1) • su2Gen 2 + c2 (x 1) • su2RotT1 (n * x 2 + k * x 3 - ω * x 0) := by
  fin_cases μ <;> simp [helicalFluxAnsatz_def]

theorem helicalFluxAnsatz_zero (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    helicalFluxAnsatz n k ω K Φ W c1 c2 0 x = K (x 1) • su2Gen 2 := by rw [helicalFluxAnsatz_def]
theorem helicalFluxAnsatz_one (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    helicalFluxAnsatz n k ω K Φ W c1 c2 1 x = 0 := by rw [helicalFluxAnsatz_def]
theorem helicalFluxAnsatz_two (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    helicalFluxAnsatz n k ω K Φ W c1 c2 2 x =
      Φ (x 1) • su2Gen 2 + (x 1 * c1 (x 1)) • su2RotT1 (helicalPhase n k ω x) := by
  rw [helicalFluxAnsatz_def]
theorem helicalFluxAnsatz_three (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    helicalFluxAnsatz n k ω K Φ W c1 c2 3 x =
      W (x 1) • su2Gen 2 + c2 (x 1) • su2RotT1 (helicalPhase n k ω x) := by
  rw [helicalFluxAnsatz_def]

/-! ### Partial derivatives along the rotated `su(2)` frame -/

private noncomputable def helicalPhaseCLM (n k ω : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := helicalPhase n k ω
      map_add' := fun x y ↦ by simp [helicalPhase_apply]; ring
      map_smul' := fun r x ↦ by simp [helicalPhase_apply]; ring }
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma differentiableAt_su2RotT1_helicalPhase (n k ω : ℝ) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y ↦ su2RotT1 (helicalPhase n k ω y)) x :=
  (hasDerivAt_su2RotT1 (helicalPhase n k ω x)).differentiableAt.comp x
    ((helicalPhaseCLM n k ω).differentiable x)

private lemma differentiableAt_coord1 (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x := differentiableAt_pi.mp differentiableAt_id 1

/-- Partial derivatives of the rotated basis `T₁(n φ + k z - ω t)`:
`∂_t T₁ = ω T₂`, `∂_r T₁ = 0`, `∂_φ T₁ = -n T₂`, `∂_z T₁ = -k T₂`. -/
theorem partialDeriv_su2RotT1_helicalPhase (n k ω : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ su2RotT1 (helicalPhase n k ω y)) x =
      (![ω, 0, -n, -k] : Fin 4 → ℝ) μ • su2RotT2 (helicalPhase n k ω x) := by
  rw [partialDeriv_comp_helicalPhase n k ω μ (fun _ ↦ (hasDerivAt_su2RotT1 _).differentiableAt),
    (hasDerivAt_su2RotT1 (helicalPhase n k ω x)).deriv]
  fin_cases μ <;> simp [smul_neg, neg_smul]

/-- Partial derivatives of the rotated basis `T₂(n φ + k z - ω t)`:
`∂_t T₂ = -ω T₁`, `∂_r T₂ = 0`, `∂_φ T₂ = n T₁`, `∂_z T₂ = k T₁`. -/
theorem partialDeriv_su2RotT2_helicalPhase (n k ω : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ su2RotT2 (helicalPhase n k ω y)) x =
      (![-ω, 0, n, k] : Fin 4 → ℝ) μ • su2RotT1 (helicalPhase n k ω x) := by
  rw [partialDeriv_comp_helicalPhase n k ω μ (fun _ ↦ (hasDerivAt_su2RotT2 _).differentiableAt),
    (hasDerivAt_su2RotT2 (helicalPhase n k ω x)).deriv]

private lemma partialDeriv_radial_smul_nonradial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Fin 4} (hμ : μ ≠ 1) (g : ℝ → ℝ) (v : (Fin 4 → ℝ) → E)
    (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ g (y 1) • v y) x = g (x 1) • partialDeriv μ v x := by
  rw [partialDeriv_def, partialDeriv_def,
    show (fun s : ℝ ↦ g (Function.update x μ s 1) • v (Function.update x μ s)) =
      fun s ↦ g (x 1) • v (Function.update x μ s) from funext fun s ↦ by
        rw [Function.update_of_ne hμ.symm], deriv_fun_const_smul_field]

private lemma partialDeriv_radial_line_su2RotT1 {n k ω : ℝ} {g : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x 1)) :
    partialDeriv 1 (fun y ↦ g (y 1) • su2RotT1 (helicalPhase n k ω y)) x =
      deriv g (x 1) • su2RotT1 (helicalPhase n k ω x) := by
  rw [partialDeriv_def,
    show (fun s : ℝ ↦ g (Function.update x 1 s 1) •
      su2RotT1 (helicalPhase n k ω (Function.update x 1 s))) =
      fun s ↦ g s • su2RotT1 (helicalPhase n k ω x) from funext fun s ↦ by
        simp [helicalPhase_apply], deriv_smul_const hg]

private noncomputable def su2Coord2MatCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ 2 * traceBilinForm (Fin 2) (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ) A
      map_add' := fun A B ↦ by simp [mul_add]
      map_smul' := fun r A ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma partialDeriv_radial_su2Gen2 (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 1 (fun y ↦ g (y 1) • su2Gen 2) x = deriv g (x 1) • su2Gen 2 := by
  rw [partialDeriv_comp_coord_self 1 (fun s ↦ g s • su2Gen 2) x]
  by_cases hg : DifferentiableAt ℝ g (x 1)
  · exact deriv_smul_const hg (su2Gen 2)
  · rw [deriv_zero_of_not_differentiableAt hg, zero_smul]
    refine deriv_zero_of_not_differentiableAt fun h ↦ hg ?_
    have hev : (fun s ↦ su2Coord2MatCLM (suValCLM (Fin 2) (g s • su2Gen 2))) = g :=
      funext fun s ↦ by
        change 2 * traceBilinForm (Fin 2) (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ)
          (suValCLM (Fin 2) (g s • su2Gen 2)) = g s
        rw [suValCLM_apply, SetLike.val_smul, map_smul, smul_eq_mul, traceBilinForm_su2Gen]
        simp only [↓reduceIte]; ring
    rw [← hev]; exact (su2Coord2MatCLM.comp (suValCLM (Fin 2))).differentiableAt.comp (x 1) h

private lemma partialDeriv_radial_gen2_rotT1 {n k ω : ℝ} {g h : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x 1)) (hh : DifferentiableAt ℝ h (x 1)) :
    partialDeriv 1 (fun y ↦ g (y 1) • su2Gen 2 +
        h (y 1) • su2RotT1 (helicalPhase n k ω y)) x =
      deriv g (x 1) • su2Gen 2 + deriv h (x 1) • su2RotT1 (helicalPhase n k ω x) := by
  have hg' : DifferentiableAt ℝ (fun y ↦ g (y 1)) x := hg.comp x (differentiableAt_coord1 x)
  have hh' : DifferentiableAt ℝ (fun y ↦ h (y 1)) x := hh.comp x (differentiableAt_coord1 x)
  rw [partialDeriv_add (hg'.smul_const (su2Gen 2))
      (hh'.fun_smul (differentiableAt_su2RotT1_helicalPhase n k ω x)),
    partialDeriv_radial_su2Gen2, partialDeriv_radial_line_su2RotT1 hh]

/-! ### Cylindrical field strength components `F_{μν}` -/

private lemma partialDeriv_nonradial_gen2_add_rotT1 {n k ω : ℝ} {μ : Fin 4} (hμ : μ ≠ 1)
    (a b : ℝ → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ a (y 1) • su2Gen 2 +
        b (y 1) • su2RotT1 (helicalPhase n k ω y)) x =
      (b (x 1) * (![ω, 0, -n, -k] : Fin 4 → ℝ) μ) • su2RotT2 (helicalPhase n k ω x) := by
  rw [partialDeriv_def]
  have heq : (fun s : ℝ ↦ a (Function.update x μ s 1) • su2Gen 2 +
        b (Function.update x μ s 1) • su2RotT1 (helicalPhase n k ω (Function.update x μ s))) =
      fun s ↦ a (x 1) • su2Gen 2 +
        b (x 1) • su2RotT1 (helicalPhase n k ω (Function.update x μ s)) :=
    funext fun s ↦ by rw [Function.update_of_ne hμ.symm]
  have h2 : HasDerivAt (fun s : ℝ ↦ a (x 1) • su2Gen 2 +
        b (x 1) • su2RotT1 (helicalPhase n k ω (Function.update x μ s)))
      (b (x 1) • partialDeriv μ (fun y ↦ su2RotT1 (helicalPhase n k ω y)) x) (x μ) :=
    ((hasDerivAt_partialLine (μ := μ)
      (differentiableAt_su2RotT1_helicalPhase n k ω x)).const_smul (b (x 1))).const_add
      (a (x 1) • su2Gen 2)
  rw [heq, h2.deriv, partialDeriv_su2RotT1_helicalPhase, smul_smul]

/-- Cylindrical field strength `F_{01} = -Ω'(r) T₃` (with the exact negative sign). -/
theorem cylFieldStrength_helicalFluxAnsatz_01 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    cylFieldStrength (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 1 x =
      -deriv (helicalOmega ω K) (x 1) • su2Gen 2 := by
  rw [cylFieldStrength_def, funext (helicalFluxAnsatz_one n k ω K Φ W c1 c2),
    funext (helicalFluxAnsatz_zero n k ω K Φ W c1 c2), partialDeriv_const,
    partialDeriv_radial_su2Gen2, deriv_helicalOmega]; simp

/-- Cylindrical field strength `F_{02} = Ω(r) r c₁(r) T₂(θ)`. -/
theorem cylFieldStrength_helicalFluxAnsatz_02 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    cylFieldStrength (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 2 x =
      (helicalOmega ω K (x 1) * x 1 * c1 (x 1)) • su2RotT2 (helicalPhase n k ω x) := by
  rw [cylFieldStrength_def, funext (helicalFluxAnsatz_two n k ω K Φ W c1 c2),
    partialDeriv_nonradial_gen2_add_rotT1 (by decide : (0 : Fin 4) ≠ 1) Φ (fun r ↦ r * c1 r) x,
    funext (helicalFluxAnsatz_zero n k ω K Φ W c1 c2),
    partialDeriv_comp_coord_ne (by decide : (2 : Fin 4) ≠ 1) (fun s ↦ K s • su2Gen 2) x,
    sub_zero]
  simp only [lie_add, lie_smul, smul_lie, lie_self, smul_zero, zero_add,
    su2Gen2_bracket_su2RotT1, helicalOmega_apply, Matrix.cons_val_zero]; module

/-- Cylindrical field strength `F_{03} = Ω(r) c₂(r) T₂(θ)`. -/
theorem cylFieldStrength_helicalFluxAnsatz_03 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    cylFieldStrength (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 3 x =
      (helicalOmega ω K (x 1) * c2 (x 1)) • su2RotT2 (helicalPhase n k ω x) := by
  rw [cylFieldStrength_def, funext (helicalFluxAnsatz_three n k ω K Φ W c1 c2),
    partialDeriv_nonradial_gen2_add_rotT1 (by decide : (0 : Fin 4) ≠ 1) W c2 x,
    funext (helicalFluxAnsatz_zero n k ω K Φ W c1 c2),
    partialDeriv_comp_coord_ne (by decide : (3 : Fin 4) ≠ 1) (fun s ↦ K s • su2Gen 2) x,
    sub_zero]
  simp only [lie_add, lie_smul, smul_lie, lie_self, smul_zero, zero_add,
    su2Gen2_bracket_su2RotT1, helicalOmega_apply, Matrix.cons_val_zero]; module

/-- Cylindrical field strength `F_{12} = Φ̃'(r) T₃ + (r c₁)'(r) T₁(θ)`. -/
theorem cylFieldStrength_helicalFluxAnsatz_12 (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hΦ : DifferentiableAt ℝ Φ (x 1)) (hc1 : DifferentiableAt ℝ c1 (x 1)) :
    cylFieldStrength (helicalFluxAnsatz n k ω K Φ W c1 c2) 1 2 x =
      deriv (helicalPhiTilde n Φ) (x 1) • su2Gen 2 +
        deriv (fun s ↦ s * c1 s) (x 1) • su2RotT1 (helicalPhase n k ω x) := by
  rw [cylFieldStrength_def, funext (helicalFluxAnsatz_two n k ω K Φ W c1 c2),
    funext (helicalFluxAnsatz_one n k ω K Φ W c1 c2),
    partialDeriv_radial_gen2_rotT1 (h := fun s ↦ s * c1 s) hΦ
      (differentiableAt_fun_id.fun_mul hc1), partialDeriv_const, deriv_helicalPhiTilde]; simp

/-- Cylindrical field strength `F_{13} = W̃'(r) T₃ + c₂'(r) T₁(θ)`. -/
theorem cylFieldStrength_helicalFluxAnsatz_13 (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hW : DifferentiableAt ℝ W (x 1)) (hc2 : DifferentiableAt ℝ c2 (x 1)) :
    cylFieldStrength (helicalFluxAnsatz n k ω K Φ W c1 c2) 1 3 x =
      deriv (helicalWTilde k W) (x 1) • su2Gen 2 +
        deriv c2 (x 1) • su2RotT1 (helicalPhase n k ω x) := by
  rw [cylFieldStrength_def, funext (helicalFluxAnsatz_three n k ω K Φ W c1 c2),
    funext (helicalFluxAnsatz_one n k ω K Φ W c1 c2),
    partialDeriv_radial_gen2_rotT1 hW hc2, partialDeriv_const, deriv_helicalWTilde]; simp

/-- Cylindrical field strength `F_{23} = (Φ̃(r) c₂(r) - r c₁(r) W̃(r)) T₂(θ)`. -/
theorem cylFieldStrength_helicalFluxAnsatz_23 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    cylFieldStrength (helicalFluxAnsatz n k ω K Φ W c1 c2) 2 3 x =
      (helicalPhiTilde n Φ (x 1) * c2 (x 1) - x 1 * c1 (x 1) * helicalWTilde k W (x 1)) •
        su2RotT2 (helicalPhase n k ω x) := by
  rw [cylFieldStrength_def, funext (helicalFluxAnsatz_three n k ω K Φ W c1 c2),
    funext (helicalFluxAnsatz_two n k ω K Φ W c1 c2),
    partialDeriv_nonradial_gen2_add_rotT1 (by decide : (2 : Fin 4) ≠ 1) W c2 x,
    partialDeriv_nonradial_gen2_add_rotT1 (by decide : (3 : Fin 4) ≠ 1) Φ (fun r ↦ r * c1 r) x]
  simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, zero_add, add_zero,
    su2Gen2_bracket_su2RotT1, su2RotT1_bracket_su2Gen2, smul_neg, helicalPhiTilde_apply,
    helicalWTilde_apply, Fin.isValue, Matrix.cons_val]; module

/-! ### Cylindrical Yang-Mills currents `cylYmCurrent` and differential ideals -/

private lemma cylContravariantField_10 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (y : Fin 4 → ℝ) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 1 0 y =
      -deriv (helicalOmega ω K) (y 1) • su2Gen 2 := by
  rw [cylContravariantField_eq, cylFieldStrength_swap, cylFieldStrength_helicalFluxAnsatz_01]
  simp [cylInvMetric_one_one, cylInvMetric_zero_zero]

private lemma cylContravariantField_20 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) {y : Fin 4 → ℝ}
    (hy : 0 < y 1) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 2 0 y =
      (helicalOmega ω K (y 1) * c1 (y 1) / y 1) • su2RotT2 (helicalPhase n k ω y) := by
  rw [cylContravariantField_eq, cylFieldStrength_swap, cylFieldStrength_helicalFluxAnsatz_02]
  simp [cylInvMetric_two_two, cylInvMetric_zero_zero, smul_smul]; congr 1; field_simp [hy.ne']

private lemma cylContravariantField_30 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (y : Fin 4 → ℝ) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 3 0 y =
      (helicalOmega ω K (y 1) * c2 (y 1)) • su2RotT2 (helicalPhase n k ω y) := by
  rw [cylContravariantField_eq, cylFieldStrength_swap, cylFieldStrength_helicalFluxAnsatz_03]
  simp [cylInvMetric_three_three, cylInvMetric_zero_zero]

private lemma cylYmCurrent_expand (A : Fin 4 → (Fin 4 → ℝ) → su (Fin 2)) (ν : Fin 4)
    {x : Fin 4 → ℝ} (hx : 0 < x 1) :
    cylYmCurrent A ν x =
      (x 1)⁻¹ • partialDeriv 1 (fun y ↦ y 1 • cylContravariantField A 1 ν y) x +
        (partialDeriv 0 (cylContravariantField A 0 ν) x +
          (partialDeriv 2 (cylContravariantField A 2 ν) x +
            partialDeriv 3 (cylContravariantField A 3 ν) x)) +
        (⁅A 0 x, cylContravariantField A 0 ν x⁆ + ⁅A 1 x, cylContravariantField A 1 ν x⁆ +
          (⁅A 2 x, cylContravariantField A 2 ν x⁆ + ⁅A 3 x, cylContravariantField A 3 ν x⁆)) := by
  rw [cylYmCurrent_eq A ν hx, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Fin.sum_univ_four]; abel

private lemma partialDeriv_cylContravariantField_self
    (A : Fin 4 → (Fin 4 → ℝ) → su (Fin 2)) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (cylContravariantField A μ μ) x = 0 := by
  rw [show cylContravariantField A μ μ = 0 from funext (cylContravariantField_self A μ),
    partialDeriv_zero]

private lemma partialDeriv_nhds_radial_su2RotT2 (n k ω : ℝ) {μ : Fin 4} (hμ : μ ≠ 1)
    {f : (Fin 4 → ℝ) → su (Fin 2)} (g : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, f y = g (y 1) • su2RotT2 (helicalPhase n k ω y)) :
    partialDeriv μ f x =
      (g (x 1) * (![-ω, 0, n, k] : Fin 4 → ℝ) μ) • su2RotT1 (helicalPhase n k ω x) := by
  rw [partialDeriv_congr_nhds hf, partialDeriv_radial_smul_nonradial hμ g _ x,
    partialDeriv_su2RotT2_helicalPhase, smul_smul]

private lemma partialDeriv_nhds_radial_gen2_rotT1 {n k ω : ℝ} {f : (Fin 4 → ℝ) → su (Fin 2)}
    {g h : ℝ → ℝ} {x : Fin 4 → ℝ} (hg : DifferentiableAt ℝ g (x 1))
    (hh : DifferentiableAt ℝ h (x 1))
    (hf : ∀ᶠ y in 𝓝 x, f y = g (y 1) • su2Gen 2 + h (y 1) • su2RotT1 (helicalPhase n k ω y)) :
    partialDeriv 1 f x =
      deriv g (x 1) • su2Gen 2 + deriv h (x 1) • su2RotT1 (helicalPhase n k ω x) := by
  rw [partialDeriv_congr_nhds hf, partialDeriv_radial_gen2_rotT1 hg hh]

private lemma deriv_mul_id_eq {f : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    deriv (fun t ↦ t * f t) s = f s + s * deriv f s := by
  simpa [one_mul] using ((hasDerivAt_id s).fun_mul hf.hasDerivAt).deriv

private lemma deriv_inv_mul_eq {f : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0) (hf : DifferentiableAt ℝ f s) :
    deriv (fun t ↦ t⁻¹ * f t) s = s⁻¹ * deriv f s - (s ^ 2)⁻¹ * f s :=
  ((hasDerivAt_inv hs).fun_mul hf.hasDerivAt).deriv.trans (by field_simp [hs]; ring)

private lemma deriv_const_sub_smul_su2RotT1 {n k ω : ℝ} (μ : Fin 4) (v : su (Fin 2)) (c : ℝ)
    (x : Fin 4 → ℝ) :
    deriv (fun s ↦ v - c • su2RotT1 (helicalPhase n k ω (Function.update x μ s))) (x μ) =
      -(c * (![ω, 0, -n, -k] : Fin 4 → ℝ) μ) • su2RotT2 (helicalPhase n k ω x) := by
  have hd : deriv (fun s ↦ v - c • su2RotT1 (helicalPhase n k ω (Function.update x μ s))) (x μ) =
      -(c • partialDeriv μ (fun y ↦ su2RotT1 (helicalPhase n k ω y)) x) :=
    (((hasDerivAt_partialLine (μ := μ)
      (differentiableAt_su2RotT1_helicalPhase n k ω x)).const_smul c).const_sub v).deriv
  rw [hd, partialDeriv_su2RotT1_helicalPhase, neg_smul, smul_smul]

/-- Temporal cylindrical Yang-Mills current `cylYmCurrent ... 0 x` (`ν = t`, Gauss law) for
`0 < r = x 1`: `-(Ω'' + r⁻¹ Ω' - Ω (c₁² + c₂²)) T₃ + (-(Ω/r)(Φ̃ c₁ + r W̃ c₂)) T₁(θ)`.
Notice the exact `-Ω(c₁² + c₂²)` sign. -/
theorem cylYmCurrent_helicalFluxAnsatz_zero (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hx : 0 < x 1) (hK2 : DifferentiableAt ℝ (deriv K) (x 1)) :
    cylYmCurrent (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 x =
      -(deriv (deriv (helicalOmega ω K)) (x 1) + (x 1)⁻¹ * deriv (helicalOmega ω K) (x 1) -
          helicalOmega ω K (x 1) * (c1 (x 1) ^ 2 + c2 (x 1) ^ 2)) • su2Gen 2 +
        (-(helicalOmega ω K (x 1) / x 1) *
          (helicalPhiTilde n Φ (x 1) * c1 (x 1) + x 1 * helicalWTilde k W (x 1) * c2 (x 1))) •
          su2RotT1 (helicalPhase n k ω x) := by
  let A := helicalFluxAnsatz n k ω K Φ W c1 c2
  have hne : ∀ᶠ y in 𝓝 x, 0 < y 1 := isOpen_Ioi.preimage (continuous_apply 1) |>.mem_nhds hx
  have h10 : partialDeriv 1 (fun y ↦ y 1 • cylContravariantField A 1 0 y) x =
      -(deriv (helicalOmega ω K) (x 1) + x 1 * deriv (deriv (helicalOmega ω K)) (x 1)) •
        su2Gen 2 := by
    rw [show (fun y ↦ y 1 • cylContravariantField A 1 0 y) =
        fun y ↦ -(y 1 * deriv (helicalOmega ω K) (y 1)) • su2Gen 2 from funext fun y ↦ by
      dsimp [A]; rw [cylContravariantField_10]; module,
      partialDeriv_comp_coord_self 1 (fun s ↦ -(s * deriv (helicalOmega ω K) s) • su2Gen 2) x]
    have hΩ2 : DifferentiableAt ℝ (deriv (helicalOmega ω K)) (x 1) := by
      rwa [show deriv (helicalOmega ω K) = deriv K from funext (deriv_helicalOmega ω K)]
    exact ((((hasDerivAt_id (x 1)).fun_mul hΩ2.hasDerivAt).fun_neg).congr_deriv
      (by dsimp; ring)).smul_const (su2Gen 2) |>.deriv
  rw [cylYmCurrent_expand A 0 hx, h10,
    partialDeriv_nhds_radial_su2RotT2 n k ω (by decide : (2 : Fin 4) ≠ 1)
      (fun r ↦ helicalOmega ω K r * c1 r / r)
      (hne.mono fun _ hy ↦ cylContravariantField_20 n k ω K Φ W c1 c2 hy),
    partialDeriv_nhds_radial_su2RotT2 n k ω (by decide : (3 : Fin 4) ≠ 1)
      (fun r ↦ helicalOmega ω K r * c2 r)
      (Eventually.of_forall (cylContravariantField_30 n k ω K Φ W c1 c2)),
    partialDeriv_cylContravariantField_self A 0 x, cylContravariantField_self,
    cylContravariantField_10, cylContravariantField_20 n k ω K Φ W c1 c2 hx,
    cylContravariantField_30]
  simp only [A, helicalFluxAnsatz_one, helicalFluxAnsatz_two, helicalFluxAnsatz_three, zero_lie,
    lie_zero, add_lie, lie_smul, smul_lie, smul_zero, zero_add, add_zero, Fin.isValue,
    Matrix.cons_val, su2Gen2_bracket_su2RotT2, su2RotT1_bracket_su2RotT2, smul_neg,
    helicalOmega_apply, helicalPhiTilde_apply, helicalWTilde_apply, smul_smul, deriv_helicalOmega]
  have hr : x 1 ≠ 0 := hx.ne'
  have hc1 : -((x 1)⁻¹ * (deriv K (x 1) + x 1 * deriv (deriv (helicalOmega ω K)) (x 1))) +
      x 1 * c1 (x 1) * ((K (x 1) + ω) * c1 (x 1) / x 1) +
      c2 (x 1) * ((K (x 1) + ω) * c2 (x 1)) =
      -(deriv (deriv (helicalOmega ω K)) (x 1) + (x 1)⁻¹ * deriv K (x 1) -
        (K (x 1) + ω) * (c1 (x 1) ^ 2 + c2 (x 1) ^ 2)) := by field_simp [hr]; ring
  have hc2 : (K (x 1) + ω) * c1 (x 1) / x 1 * n + (K (x 1) + ω) * c2 (x 1) * k -
      Φ (x 1) * ((K (x 1) + ω) * c1 (x 1) / x 1) - W (x 1) * ((K (x 1) + ω) * c2 (x 1)) =
      -((K (x 1) + ω) / x 1) * ((Φ (x 1) - n) * c1 (x 1) + x 1 * (W (x 1) - k) * c2 (x 1)) := by
    field_simp [hr]; ring
  rw [← hc1, ← hc2]; module

/-- Primary algebraic Gauss law ideal `I_Gauss : Ω (Φ̃ c₁ + r W̃ c₂) = 0`. -/
def helicalGaussIdeal (ω n k : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (r : ℝ) : Prop :=
  helicalOmega ω K r * (helicalPhiTilde n Φ r * c1 r + r * helicalWTilde k W r * c2 r) = 0

theorem helicalGaussIdeal_def (ω n k : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (r : ℝ) :
    helicalGaussIdeal ω n k K Φ W c1 c2 r ↔ helicalOmega ω K r *
      (helicalPhiTilde n Φ r * c1 r + r * helicalWTilde k W r * c2 r) = 0 := by
  unfold helicalGaussIdeal; rfl

@[simp] theorem helicalGaussIdeal_apply (ω n k : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (r : ℝ) :
    helicalGaussIdeal ω n k K Φ W c1 c2 r ↔
      (K r + ω) * ((Φ r - n) * c1 r + r * (W r - k) * c2 r) = 0 := by simp [helicalGaussIdeal_def]

/-- Vanishing of `cylYmCurrent ... 0 x` (`0 < x 1`) is equivalent to the repaired longitudinal `Ω`
ODE together with `helicalGaussIdeal`. -/
theorem cylYmCurrent_zero_eq_zero_iff (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : 0 < x 1) (hK2 : DifferentiableAt ℝ (deriv K) (x 1)) :
    cylYmCurrent (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 x = 0 ↔
      (deriv (deriv (helicalOmega ω K)) (x 1) + (x 1)⁻¹ * deriv (helicalOmega ω K) (x 1) -
          helicalOmega ω K (x 1) * (c1 (x 1) ^ 2 + c2 (x 1) ^ 2) = 0 ∧
        helicalGaussIdeal ω n k K Φ W c1 c2 (x 1)) := by
  rw [cylYmCurrent_helicalFluxAnsatz_zero n k ω hx hK2]
  have hlin := su2Rot_combo_eq_zero_iff (helicalPhase n k ω x)
    (-(helicalOmega ω K (x 1) / x 1) *
      (helicalPhiTilde n Φ (x 1) * c1 (x 1) + x 1 * helicalWTilde k W (x 1) * c2 (x 1))) 0
    (-(deriv (deriv (helicalOmega ω K)) (x 1) + (x 1)⁻¹ * deriv (helicalOmega ω K) (x 1) -
      helicalOmega ω K (x 1) * (c1 (x 1) ^ 2 + c2 (x 1) ^ 2)))
  rw [zero_smul, add_zero, add_comm] at hlin
  rw [hlin, helicalGaussIdeal_def]
  constructor
  · rintro ⟨hgauss, _, homega⟩
    refine ⟨neg_eq_zero.mp homega, ?_⟩
    have hm := congr_arg (· * (-x 1)) hgauss
    rw [zero_mul] at hm; convert hm using 1; field_simp [hx.ne']
  · rintro ⟨homega, hgauss⟩
    refine ⟨?_, rfl, neg_eq_zero.mpr homega⟩
    rw [show -(helicalOmega ω K (x 1) / x 1) * (helicalPhiTilde n Φ (x 1) * c1 (x 1) +
        x 1 * helicalWTilde k W (x 1) * c2 (x 1)) = -(x 1)⁻¹ * (helicalOmega ω K (x 1) *
        (helicalPhiTilde n Φ (x 1) * c1 (x 1) + x 1 * helicalWTilde k W (x 1) * c2 (x 1))) by
      ring, hgauss, mul_zero]

private lemma cylContravariantField_01 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (y : Fin 4 → ℝ) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 1 y =
      deriv (helicalOmega ω K) (y 1) • su2Gen 2 := by
  rw [cylContravariantField_eq, cylFieldStrength_helicalFluxAnsatz_01]
  simp [cylInvMetric_zero_zero, cylInvMetric_one_one]

private lemma cylContravariantField_21 (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {y : Fin 4 → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (y 1)) (hc1 : DifferentiableAt ℝ c1 (y 1)) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 2 1 y =
      -((y 1 ^ 2)⁻¹ * deriv (helicalPhiTilde n Φ) (y 1)) • su2Gen 2 -
        ((y 1 ^ 2)⁻¹ * deriv (fun s ↦ s * c1 s) (y 1)) • su2RotT1 (helicalPhase n k ω y) := by
  rw [cylContravariantField_eq, cylFieldStrength_swap,
    cylFieldStrength_helicalFluxAnsatz_12 n k ω hΦ hc1]
  simp only [cylInvMetric_two_two, cylInvMetric_one_one, mul_neg, mul_one, neg_neg, smul_neg,
    smul_add, smul_smul]; module

private lemma cylContravariantField_31 (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {y : Fin 4 → ℝ}
    (hW : DifferentiableAt ℝ W (y 1)) (hc2 : DifferentiableAt ℝ c2 (y 1)) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 3 1 y =
      -deriv (helicalWTilde k W) (y 1) • su2Gen 2 -
        deriv c2 (y 1) • su2RotT1 (helicalPhase n k ω y) := by
  rw [cylContravariantField_eq, cylFieldStrength_swap,
    cylFieldStrength_helicalFluxAnsatz_13 n k ω hW hc2]
  simp [cylInvMetric_three_three, cylInvMetric_one_one]; module

/-- Radial cylindrical Yang-Mills current `cylYmCurrent ... 1 x` (`ν = r`) for `0 < r = x 1`:
`((c₁/r) Φ̃' - (Φ̃/r²) (r c₁)' + c₂ W̃' - W̃ c₂') T₂(θ)`. -/
theorem cylYmCurrent_helicalFluxAnsatz_one (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : 0 < x 1) (hΦ : DifferentiableAt ℝ Φ (x 1)) (hW : DifferentiableAt ℝ W (x 1))
    (hc1 : DifferentiableAt ℝ c1 (x 1)) (hc2 : DifferentiableAt ℝ c2 (x 1)) :
    cylYmCurrent (helicalFluxAnsatz n k ω K Φ W c1 c2) 1 x =
      ((c1 (x 1) / x 1) * deriv (helicalPhiTilde n Φ) (x 1) -
          (helicalPhiTilde n Φ (x 1) / x 1 ^ 2) * deriv (fun s ↦ s * c1 s) (x 1) +
          (c2 (x 1) * deriv (helicalWTilde k W) (x 1) -
            helicalWTilde k W (x 1) * deriv c2 (x 1))) •
        su2RotT2 (helicalPhase n k ω x) := by
  let A := helicalFluxAnsatz n k ω K Φ W c1 c2
  have h21_pd : partialDeriv 2 (cylContravariantField A 2 1) x =
      (n * (x 1 ^ 2)⁻¹ * deriv (fun t ↦ t * c1 t) (x 1)) • su2RotT2 (helicalPhase n k ω x) := by
    rw [partialDeriv_def, show (fun s : ℝ ↦ cylContravariantField A 2 1 (Function.update x 2 s)) =
        fun s ↦ -((x 1 ^ 2)⁻¹ * deriv (helicalPhiTilde n Φ) (x 1)) • su2Gen 2 -
          ((x 1 ^ 2)⁻¹ * deriv (fun t ↦ t * c1 t) (x 1)) •
            su2RotT1 (helicalPhase n k ω (Function.update x 2 s)) from funext fun s ↦ by
      have h1 : (Function.update x 2 s) 1 = x 1 := Function.update_of_ne (by decide) s x
      dsimp [A]; rw [cylContravariantField_21 n k ω (by rwa [h1]) (by rwa [h1]), h1]]
    refine (deriv_const_sub_smul_su2RotT1 2 _ _ x).trans ?_
    simp only [Fin.isValue, Matrix.cons_val]; congr 1; ring
  have h31_pd : partialDeriv 3 (cylContravariantField A 3 1) x =
      (k * deriv c2 (x 1)) • su2RotT2 (helicalPhase n k ω x) := by
    rw [partialDeriv_def, show (fun s : ℝ ↦ cylContravariantField A 3 1 (Function.update x 3 s)) =
        fun s ↦ -deriv (helicalWTilde k W) (x 1) • su2Gen 2 -
          deriv c2 (x 1) • su2RotT1 (helicalPhase n k ω (Function.update x 3 s)) from
      funext fun s ↦ by
        have h1 : (Function.update x 3 s) 1 = x 1 := Function.update_of_ne (by decide) s x
        dsimp [A]; rw [cylContravariantField_31 n k ω (by rwa [h1]) (by rwa [h1]), h1]]
    refine (deriv_const_sub_smul_su2RotT1 3 _ _ x).trans ?_
    simp only [Fin.isValue, Matrix.cons_val]; congr 1; ring
  have h01_pd : partialDeriv 0 (cylContravariantField A 0 1) x = 0 := by
    rw [show cylContravariantField A 0 1 = fun y ↦ deriv (helicalOmega ω K) (y 1) • su2Gen 2
      from funext (cylContravariantField_01 n k ω K Φ W c1 c2)]
    exact partialDeriv_comp_coord_ne (by decide : (0 : Fin 4) ≠ 1)
      (fun s ↦ deriv (helicalOmega ω K) s • su2Gen 2) x
  have h11_pd : partialDeriv 1 (fun y ↦ y 1 • cylContravariantField A 1 1 y) x = 0 := by
    simp only [cylContravariantField_self, smul_zero, partialDeriv_const]
  rw [cylYmCurrent_expand A 1 hx, h11_pd, h01_pd, h21_pd, h31_pd, cylContravariantField_self,
    cylContravariantField_01, cylContravariantField_21 n k ω hΦ hc1,
    cylContravariantField_31 n k ω hW hc2]
  simp only [A, helicalFluxAnsatz_zero, helicalFluxAnsatz_one, helicalFluxAnsatz_two,
    helicalFluxAnsatz_three, smul_zero, lie_sub, add_lie, lie_smul, smul_lie, lie_self, zero_add,
    add_zero, su2Gen2_bracket_su2RotT1, su2RotT1_bracket_su2Gen2, smul_neg, helicalPhiTilde_apply,
    helicalWTilde_apply, smul_smul]
  have hr : x 1 ≠ 0 := hx.ne'
  have hcoef : n * (x 1 ^ 2)⁻¹ * deriv (fun t ↦ t * c1 t) (x 1) + k * deriv c2 (x 1) -
      Φ (x 1) * ((x 1 ^ 2)⁻¹ * deriv (fun t ↦ t * c1 t) (x 1)) +
      x 1 * c1 (x 1) * ((x 1 ^ 2)⁻¹ * deriv (helicalPhiTilde n Φ) (x 1)) -
      W (x 1) * deriv c2 (x 1) + c2 (x 1) * deriv (helicalWTilde k W) (x 1) =
      (c1 (x 1) / x 1) * deriv (helicalPhiTilde n Φ) (x 1) -
        ((Φ (x 1) - n) / x 1 ^ 2) * deriv (fun s ↦ s * c1 s) (x 1) +
        (c2 (x 1) * deriv (helicalWTilde k W) (x 1) - (W (x 1) - k) * deriv c2 (x 1)) := by
    field_simp [hr]; ring
  rw [← hcoef]; module

/-- Polynomial form of the secondary radial Ampère ideal:
`r c₁ Φ̃' - Φ̃ (r c₁)' + r² (c₂ W̃' - W̃ c₂') = 0`. -/
def helicalRadialIdealPoly (n k : ℝ) (Φ W c1 c2 : ℝ → ℝ) (r : ℝ) : Prop :=
  r * c1 r * deriv (helicalPhiTilde n Φ) r -
    helicalPhiTilde n Φ r * deriv (fun s ↦ s * c1 s) r +
    r ^ 2 * (c2 r * deriv (helicalWTilde k W) r - helicalWTilde k W r * deriv c2 r) = 0

theorem helicalRadialIdealPoly_def (n k : ℝ) (Φ W c1 c2 : ℝ → ℝ) (r : ℝ) :
    helicalRadialIdealPoly n k Φ W c1 c2 r ↔
      r * c1 r * deriv (helicalPhiTilde n Φ) r -
        helicalPhiTilde n Φ r * deriv (fun s ↦ s * c1 s) r +
        r ^ 2 * (c2 r * deriv (helicalWTilde k W) r - helicalWTilde k W r * deriv c2 r) = 0 := by
  unfold helicalRadialIdealPoly; rfl

@[simp] theorem helicalRadialIdealPoly_apply (n k : ℝ) (Φ W c1 c2 : ℝ → ℝ) (r : ℝ) :
    helicalRadialIdealPoly n k Φ W c1 c2 r ↔
      r * c1 r * deriv (helicalPhiTilde n Φ) r - (Φ r - n) * deriv (fun s ↦ s * c1 s) r +
        r ^ 2 * (c2 r * deriv (helicalWTilde k W) r - (W r - k) * deriv c2 r) = 0 := by
  simp [helicalRadialIdealPoly_def]

/-- Vanishing of `cylYmCurrent ... 1 x` (`0 < x 1`) is equivalent to `helicalRadialIdealPoly`. -/
theorem cylYmCurrent_one_eq_zero_iff (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : 0 < x 1) (hΦ : DifferentiableAt ℝ Φ (x 1)) (hW : DifferentiableAt ℝ W (x 1))
    (hc1 : DifferentiableAt ℝ c1 (x 1)) (hc2 : DifferentiableAt ℝ c2 (x 1)) :
    cylYmCurrent (helicalFluxAnsatz n k ω K Φ W c1 c2) 1 x = 0 ↔
      helicalRadialIdealPoly n k Φ W c1 c2 (x 1) := by
  rw [cylYmCurrent_helicalFluxAnsatz_one n k ω hx hΦ hW hc1 hc2]
  have hlin := su2Rot_combo_eq_zero_iff (helicalPhase n k ω x) 0
    ((c1 (x 1) / x 1) * deriv (helicalPhiTilde n Φ) (x 1) -
      (helicalPhiTilde n Φ (x 1) / x 1 ^ 2) * deriv (fun s ↦ s * c1 s) (x 1) +
      (c2 (x 1) * deriv (helicalWTilde k W) (x 1) - helicalWTilde k W (x 1) * deriv c2 (x 1))) 0
  simp only [zero_smul, zero_add, add_zero] at hlin
  rw [hlin, helicalRadialIdealPoly_def]
  have hr : x 1 ≠ 0 := hx.ne'
  simp only [true_and, and_true]
  constructor <;> intro h
  · have hm := congr_arg (· * x 1 ^ 2) h; rw [zero_mul] at hm; convert hm using 1; field_simp [hr]
  · have hm := congr_arg (· / x 1 ^ 2) h; rw [zero_div] at hm; convert hm using 1; field_simp [hr]

/-- Quotient-derivative identity for the secondary radial ideal `I_Radial`. -/
theorem helicalRadialIdealPoly_eq_quotient (n k : ℝ) {Φ W c1 c2 : ℝ → ℝ} {r : ℝ}
    (hr : r ≠ 0) (hc1_ne : c1 r ≠ 0) (hc2_ne : c2 r ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ r) (hW : DifferentiableAt ℝ W r)
    (hc1 : DifferentiableAt ℝ c1 r) (hc2 : DifferentiableAt ℝ c2 r) :
    (r * c1 r) ^ 2 * deriv (fun s ↦ helicalPhiTilde n Φ s / (s * c1 s)) r +
        r ^ 2 * c2 r ^ 2 * deriv (fun s ↦ helicalWTilde k W s / c2 s) r =
      r * c1 r * deriv (helicalPhiTilde n Φ) r -
        helicalPhiTilde n Φ r * deriv (fun s ↦ s * c1 s) r +
        r ^ 2 * (c2 r * deriv (helicalWTilde k W) r - helicalWTilde k W r * deriv c2 r) := by
  have hrc1_ne : r * c1 r ≠ 0 := mul_ne_zero hr hc1_ne
  rw [deriv_fun_div (differentiableAt_helicalPhiTilde (n := n) hΦ)
      (differentiableAt_fun_id.fun_mul hc1) hrc1_ne,
    deriv_fun_div (differentiableAt_helicalWTilde (k := k) hW) hc2 hc2_ne]
  field_simp [hrc1_ne, hc2_ne]

/-- Quotient-form equivalence for `helicalRadialIdealPoly` when `r, c₁(r), c₂(r) ≠ 0`. -/
theorem helicalRadialIdealPoly_iff_quotient (n k : ℝ) {Φ W c1 c2 : ℝ → ℝ} {r : ℝ}
    (hr : r ≠ 0) (hc1_ne : c1 r ≠ 0) (hc2_ne : c2 r ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ r) (hW : DifferentiableAt ℝ W r)
    (hc1 : DifferentiableAt ℝ c1 r) (hc2 : DifferentiableAt ℝ c2 r) :
    (r * c1 r) ^ 2 * deriv (fun s ↦ helicalPhiTilde n Φ s / (s * c1 s)) r +
        r ^ 2 * c2 r ^ 2 * deriv (fun s ↦ helicalWTilde k W s / c2 s) r = 0 ↔
      helicalRadialIdealPoly n k Φ W c1 c2 r := by
  rw [helicalRadialIdealPoly_eq_quotient n k hr hc1_ne hc2_ne hΦ hW hc1 hc2,
    helicalRadialIdealPoly_def]

/-! ### Azimuthal (`ν = 2`) and longitudinal (`ν = 3`) cylindrical currents -/

private lemma cylContravariantField_02 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) {y : Fin 4 → ℝ}
    (hy : 0 < y 1) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 2 y =
      -(helicalOmega ω K (y 1) * c1 (y 1) / y 1) • su2RotT2 (helicalPhase n k ω y) := by
  rw [cylContravariantField_swap, cylContravariantField_20 n k ω K Φ W c1 c2 hy, neg_smul]

private lemma cylContravariantField_12 (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {y : Fin 4 → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (y 1)) (hc1 : DifferentiableAt ℝ c1 (y 1)) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 1 2 y =
      ((y 1 ^ 2)⁻¹ * deriv (helicalPhiTilde n Φ) (y 1)) • su2Gen 2 +
        ((y 1 ^ 2)⁻¹ * deriv (fun s ↦ s * c1 s) (y 1)) • su2RotT1 (helicalPhase n k ω y) := by
  rw [cylContravariantField_swap, cylContravariantField_21 n k ω hΦ hc1]; module

private lemma cylContravariantField_32 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (y : Fin 4 → ℝ) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 3 2 y =
      -((y 1 ^ 2)⁻¹ *
          (helicalPhiTilde n Φ (y 1) * c2 (y 1) - y 1 * c1 (y 1) * helicalWTilde k W (y 1))) •
        su2RotT2 (helicalPhase n k ω y) := by
  rw [cylContravariantField_eq, cylFieldStrength_swap, cylFieldStrength_helicalFluxAnsatz_23]
  simp [cylInvMetric_three_three, cylInvMetric_two_two, smul_smul, neg_smul]

/-- Azimuthal cylindrical Yang-Mills current `cylYmCurrent ... 2 x` (`ν = φ`)
for `0 < r = x 1`. -/
theorem cylYmCurrent_helicalFluxAnsatz_two (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : 0 < x 1)
    (hΦ : ∀ s, 0 < s → DifferentiableAt ℝ Φ s) (hΦ2 : DifferentiableAt ℝ (deriv Φ) (x 1))
    (hc1 : ∀ s, 0 < s → DifferentiableAt ℝ c1 s) (hc1_2 : DifferentiableAt ℝ (deriv c1) (x 1)) :
    cylYmCurrent (helicalFluxAnsatz n k ω K Φ W c1 c2) 2 x =
      ((x 1 ^ 2)⁻¹ * (deriv (deriv (helicalPhiTilde n Φ)) (x 1) -
            (x 1)⁻¹ * deriv (helicalPhiTilde n Φ) (x 1)) -
          (x 1 ^ 2)⁻¹ * c2 (x 1) *
            (helicalPhiTilde n Φ (x 1) * c2 (x 1) - x 1 * c1 (x 1) * helicalWTilde k W (x 1))) •
          su2Gen 2 +
        ((x 1)⁻¹ * (deriv (deriv c1) (x 1) + (x 1)⁻¹ * deriv c1 (x 1) -
              (x 1 ^ 2)⁻¹ * c1 (x 1) +
              (helicalOmega ω K (x 1) ^ 2 - helicalWTilde k W (x 1) ^ 2) * c1 (x 1)) +
            (x 1 ^ 2)⁻¹ * helicalWTilde k W (x 1) * helicalPhiTilde n Φ (x 1) * c2 (x 1)) •
          su2RotT1 (helicalPhase n k ω x) := by
  let A := helicalFluxAnsatz n k ω K Φ W c1 c2
  have hne : ∀ᶠ y in 𝓝 x, 0 < y 1 := isOpen_Ioi.preimage (continuous_apply 1) |>.mem_nhds hx
  have h12 : partialDeriv 1 (fun y ↦ y 1 • cylContravariantField A 1 2 y) x =
      ((x 1)⁻¹ * deriv (deriv (helicalPhiTilde n Φ)) (x 1) -
          (x 1 ^ 2)⁻¹ * deriv (helicalPhiTilde n Φ) (x 1)) • su2Gen 2 +
        (deriv (deriv c1) (x 1) + (x 1)⁻¹ * deriv c1 (x 1) - (x 1 ^ 2)⁻¹ * c1 (x 1)) •
          su2RotT1 (helicalPhase n k ω x) := by
    have hderiv2 : DifferentiableAt ℝ (deriv (helicalPhiTilde n Φ)) (x 1) := by
      rwa [show deriv (helicalPhiTilde n Φ) = deriv Φ from funext (deriv_helicalPhiTilde n Φ)]
    rw [partialDeriv_nhds_radial_gen2_rotT1 ((differentiableAt_inv hx.ne').fun_mul hderiv2)
        (((differentiableAt_inv hx.ne').fun_mul (hc1 (x 1) hx)).fun_add hc1_2)
        (hne.mono fun y (hy : 0 < y 1) ↦ by
          dsimp [A]
          rw [cylContravariantField_12 n k ω (hΦ (y 1) hy) (hc1 (y 1) hy),
            deriv_mul_id_eq (hc1 (y 1) hy), smul_add, smul_smul, smul_smul]
          congr 2 <;> field_simp [hy.ne']),
      deriv_inv_mul_eq hx.ne' hderiv2,
      deriv_fun_add ((differentiableAt_inv hx.ne').fun_mul (hc1 (x 1) hx)) hc1_2,
      deriv_inv_mul_eq hx.ne' (hc1 (x 1) hx)]
    congr 2; ring
  rw [cylYmCurrent_expand A 2 hx, h12,
    partialDeriv_nhds_radial_su2RotT2 n k ω (by decide : (0 : Fin 4) ≠ 1)
      (fun r ↦ -(helicalOmega ω K r * c1 r / r))
      (hne.mono fun _ hy ↦ cylContravariantField_02 n k ω K Φ W c1 c2 hy),
    partialDeriv_nhds_radial_su2RotT2 n k ω (by decide : (3 : Fin 4) ≠ 1)
      (fun r ↦ -((r ^ 2)⁻¹ * (helicalPhiTilde n Φ r * c2 r - r * c1 r * helicalWTilde k W r)))
      (Eventually.of_forall (cylContravariantField_32 n k ω K Φ W c1 c2)),
    partialDeriv_cylContravariantField_self A 2 x, cylContravariantField_self,
    cylContravariantField_02 n k ω K Φ W c1 c2 hx,
    cylContravariantField_12 n k ω (hΦ (x 1) hx) (hc1 (x 1) hx),
    cylContravariantField_32 n k ω K Φ W c1 c2]
  simp only [A, helicalFluxAnsatz_zero, helicalFluxAnsatz_one, helicalFluxAnsatz_three,
    zero_lie, lie_zero, add_zero, zero_add, lie_add, add_lie, lie_smul, smul_lie, smul_zero,
    Fin.isValue, Matrix.cons_val, su2Gen2_bracket_su2RotT2, su2RotT1_bracket_su2RotT2, smul_neg,
    helicalOmega_apply, helicalPhiTilde_apply, helicalWTilde_apply, smul_add, smul_smul]
  have hr : x 1 ≠ 0 := hx.ne'
  have hg1 : (x 1)⁻¹ * ((x 1)⁻¹ * deriv (deriv (helicalPhiTilde n Φ)) (x 1) -
        (x 1 ^ 2)⁻¹ * deriv (helicalPhiTilde n Φ) (x 1)) -
      c2 (x 1) * ((x 1 ^ 2)⁻¹ * ((Φ (x 1) - n) * c2 (x 1) - x 1 * c1 (x 1) * (W (x 1) - k))) =
      (x 1 ^ 2)⁻¹ * (deriv (deriv (helicalPhiTilde n Φ)) (x 1) -
          (x 1)⁻¹ * deriv (helicalPhiTilde n Φ) (x 1)) -
        (x 1 ^ 2)⁻¹ * c2 (x 1) * ((Φ (x 1) - n) * c2 (x 1) - x 1 * c1 (x 1) * (W (x 1) - k)) := by
    field_simp [hr]
  have hg2 : (x 1)⁻¹ * (deriv (deriv c1) (x 1) + (x 1)⁻¹ * deriv c1 (x 1) -
          (x 1 ^ 2)⁻¹ * c1 (x 1)) +
        -((K (x 1) + ω) * c1 (x 1) / x 1) * -ω +
        -((x 1 ^ 2)⁻¹ * ((Φ (x 1) - n) * c2 (x 1) - x 1 * c1 (x 1) * (W (x 1) - k))) * k +
        K (x 1) * ((K (x 1) + ω) * c1 (x 1) / x 1) +
        W (x 1) * ((x 1 ^ 2)⁻¹ * ((Φ (x 1) - n) * c2 (x 1) - x 1 * c1 (x 1) * (W (x 1) - k))) =
      (x 1)⁻¹ * (deriv (deriv c1) (x 1) + (x 1)⁻¹ * deriv c1 (x 1) - (x 1 ^ 2)⁻¹ * c1 (x 1) +
          ((K (x 1) + ω) ^ 2 - (W (x 1) - k) ^ 2) * c1 (x 1)) +
        (x 1 ^ 2)⁻¹ * (W (x 1) - k) * (Φ (x 1) - n) * c2 (x 1) := by field_simp [hr]; ring
  rw [← hg1, ← hg2]; module

private lemma cylContravariantField_03 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (y : Fin 4 → ℝ) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 3 y =
      -(helicalOmega ω K (y 1) * c2 (y 1)) • su2RotT2 (helicalPhase n k ω y) := by
  rw [cylContravariantField_swap, cylContravariantField_30 n k ω K Φ W c1 c2 y, neg_smul]

private lemma cylContravariantField_13 (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {y : Fin 4 → ℝ}
    (hW : DifferentiableAt ℝ W (y 1)) (hc2 : DifferentiableAt ℝ c2 (y 1)) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 1 3 y =
      deriv (helicalWTilde k W) (y 1) • su2Gen 2 +
        deriv c2 (y 1) • su2RotT1 (helicalPhase n k ω y) := by
  rw [cylContravariantField_swap, cylContravariantField_31 n k ω hW hc2]; module

private lemma cylContravariantField_23 (n k ω : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (y : Fin 4 → ℝ) :
    cylContravariantField (helicalFluxAnsatz n k ω K Φ W c1 c2) 2 3 y =
      ((y 1 ^ 2)⁻¹ *
          (helicalPhiTilde n Φ (y 1) * c2 (y 1) - y 1 * c1 (y 1) * helicalWTilde k W (y 1))) •
        su2RotT2 (helicalPhase n k ω y) := by
  rw [cylContravariantField_eq, cylFieldStrength_helicalFluxAnsatz_23]
  simp only [cylInvMetric_two_two, cylInvMetric_three_three, mul_neg, neg_neg, mul_one, smul_smul]

/-- Longitudinal cylindrical Yang-Mills current `cylYmCurrent ... 3 x` (`ν = z`)
for `0 < r = x 1`. -/
theorem cylYmCurrent_helicalFluxAnsatz_three (n k ω : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : 0 < x 1)
    (hW : ∀ s, 0 < s → DifferentiableAt ℝ W s) (hW2 : DifferentiableAt ℝ (deriv W) (x 1))
    (hc2 : ∀ s, 0 < s → DifferentiableAt ℝ c2 s) (hc2_2 : DifferentiableAt ℝ (deriv c2) (x 1)) :
    cylYmCurrent (helicalFluxAnsatz n k ω K Φ W c1 c2) 3 x =
      (deriv (deriv (helicalWTilde k W)) (x 1) + (x 1)⁻¹ * deriv (helicalWTilde k W) (x 1) +
          (x 1)⁻¹ * helicalPhiTilde n Φ (x 1) * c1 (x 1) * c2 (x 1) -
          c1 (x 1) ^ 2 * helicalWTilde k W (x 1)) • su2Gen 2 +
        (deriv (deriv c2) (x 1) + (x 1)⁻¹ * deriv c2 (x 1) +
            helicalOmega ω K (x 1) ^ 2 * c2 (x 1) -
            (x 1 ^ 2)⁻¹ * helicalPhiTilde n Φ (x 1) *
              (helicalPhiTilde n Φ (x 1) * c2 (x 1) - x 1 * c1 (x 1) * helicalWTilde k W (x 1))) •
          su2RotT1 (helicalPhase n k ω x) := by
  let A := helicalFluxAnsatz n k ω K Φ W c1 c2
  have hne : ∀ᶠ y in 𝓝 x, 0 < y 1 := isOpen_Ioi.preimage (continuous_apply 1) |>.mem_nhds hx
  have h13 : partialDeriv 1 (fun y ↦ y 1 • cylContravariantField A 1 3 y) x =
      (deriv (helicalWTilde k W) (x 1) + x 1 * deriv (deriv (helicalWTilde k W)) (x 1)) •
          su2Gen 2 +
        (deriv c2 (x 1) + x 1 * deriv (deriv c2) (x 1)) • su2RotT1 (helicalPhase n k ω x) := by
    have hderiv2 : DifferentiableAt ℝ (deriv (helicalWTilde k W)) (x 1) := by
      rwa [show deriv (helicalWTilde k W) = deriv W from funext (deriv_helicalWTilde k W)]
    rw [partialDeriv_nhds_radial_gen2_rotT1 (differentiableAt_fun_id.fun_mul hderiv2)
      (differentiableAt_fun_id.fun_mul hc2_2) (hne.mono fun y (hy : 0 < y 1) ↦ by
        dsimp [A]
        rw [cylContravariantField_13 n k ω (hW (y 1) hy) (hc2 (y 1) hy), smul_add, smul_smul,
          smul_smul]), deriv_mul_id_eq hderiv2, deriv_mul_id_eq hc2_2]
  rw [cylYmCurrent_expand A 3 hx, h13,
    partialDeriv_nhds_radial_su2RotT2 n k ω (by decide : (0 : Fin 4) ≠ 1)
      (fun r ↦ -(helicalOmega ω K r * c2 r))
      (Eventually.of_forall (cylContravariantField_03 n k ω K Φ W c1 c2)),
    partialDeriv_nhds_radial_su2RotT2 n k ω (by decide : (2 : Fin 4) ≠ 1)
      (fun r ↦ (r ^ 2)⁻¹ * (helicalPhiTilde n Φ r * c2 r - r * c1 r * helicalWTilde k W r))
      (Eventually.of_forall (cylContravariantField_23 n k ω K Φ W c1 c2)),
    partialDeriv_cylContravariantField_self A 3 x, cylContravariantField_self,
    cylContravariantField_03, cylContravariantField_13 n k ω (hW (x 1) hx) (hc2 (x 1) hx),
    cylContravariantField_23]
  simp only [A, helicalFluxAnsatz_zero, helicalFluxAnsatz_one, helicalFluxAnsatz_two, zero_lie,
    lie_zero, add_zero, lie_add, add_lie, lie_smul, smul_lie, smul_zero, Fin.isValue,
    Matrix.cons_val, su2Gen2_bracket_su2RotT2, su2RotT1_bracket_su2RotT2, smul_neg,
    helicalOmega_apply, helicalPhiTilde_apply, helicalWTilde_apply, smul_add, smul_smul]
  have hr : x 1 ≠ 0 := hx.ne'
  have hg1 : (x 1)⁻¹ * (deriv (helicalWTilde k W) (x 1) +
          x 1 * deriv (deriv (helicalWTilde k W)) (x 1)) +
        x 1 * c1 (x 1) * ((x 1 ^ 2)⁻¹ * ((Φ (x 1) - n) * c2 (x 1) -
          x 1 * c1 (x 1) * (W (x 1) - k))) =
      deriv (deriv (helicalWTilde k W)) (x 1) + (x 1)⁻¹ * deriv (helicalWTilde k W) (x 1) +
        (x 1)⁻¹ * (Φ (x 1) - n) * c1 (x 1) * c2 (x 1) - c1 (x 1) ^ 2 * (W (x 1) - k) := by
    field_simp [hr]; ring
  have hg2 : (x 1)⁻¹ * (deriv c2 (x 1) + x 1 * deriv (deriv c2) (x 1)) +
        -((K (x 1) + ω) * c2 (x 1)) * -ω +
        (x 1 ^ 2)⁻¹ * ((Φ (x 1) - n) * c2 (x 1) - x 1 * c1 (x 1) * (W (x 1) - k)) * n +
        K (x 1) * ((K (x 1) + ω) * c2 (x 1)) -
        Φ (x 1) * ((x 1 ^ 2)⁻¹ * ((Φ (x 1) - n) * c2 (x 1) - x 1 * c1 (x 1) * (W (x 1) - k))) =
      deriv (deriv c2) (x 1) + (x 1)⁻¹ * deriv c2 (x 1) + (K (x 1) + ω) ^ 2 * c2 (x 1) -
        (x 1 ^ 2)⁻¹ * (Φ (x 1) - n) * ((Φ (x 1) - n) * c2 (x 1) -
          x 1 * c1 (x 1) * (W (x 1) - k)) := by field_simp [hr]; ring
  rw [← hg1, ← hg2]; module

/-! ### Exhaustive four-branch bifurcation of `I_Gauss` -/

/-- Exhaustive pointwise bifurcation of the primary Gauss ideal `I_Gauss` at any `r > 0`:
either Branch A (`c₁ = c₂ = 0`), Branch B (`c₁ ≠ 0, c₂ ≠ 0, Ω ≠ 0, Φ̃/(r c₂) = -W̃/c₁`),
Branch C (`c₂ = 0, Ω ≠ 0, Φ̃ = 0`), the symmetric `c₁ = 0` dual (`c₁ = 0, c₂ ≠ 0, Ω ≠ 0, W̃ = 0`),
or Branch D (`Ω = 0`). -/
theorem helical_ideal_bifurcation (ω n k : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hgauss : helicalGaussIdeal ω n k K Φ W c1 c2 r) :
    (c1 r = 0 ∧ c2 r = 0) ∨
      (c1 r ≠ 0 ∧ c2 r ≠ 0 ∧ helicalOmega ω K r ≠ 0 ∧
        helicalPhiTilde n Φ r / (r * c2 r) = -(helicalWTilde k W r / c1 r)) ∨
      (c1 r ≠ 0 ∧ c2 r = 0 ∧ helicalOmega ω K r ≠ 0 ∧ helicalPhiTilde n Φ r = 0) ∨
      (c1 r = 0 ∧ c2 r ≠ 0 ∧ helicalOmega ω K r ≠ 0 ∧ helicalWTilde k W r = 0) ∨
      helicalOmega ω K r = 0 := by
  rw [helicalGaussIdeal_def] at hgauss
  by_cases hΩ : helicalOmega ω K r = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr hΩ)))
  · have hlin : helicalPhiTilde n Φ r * c1 r + r * helicalWTilde k W r * c2 r = 0 :=
      (mul_eq_zero.mp hgauss).resolve_left hΩ
    by_cases hc1 : c1 r = 0 <;> by_cases hc2 : c2 r = 0
    · exact Or.inl ⟨hc1, hc2⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hΩ, ?_⟩)))
      rw [hc1, mul_zero, zero_add] at hlin
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hc2)).resolve_left hr.ne'
    · refine Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hΩ, ?_⟩))
      rw [hc2, mul_zero, add_zero] at hlin; exact (mul_eq_zero.mp hlin).resolve_right hc1
    · refine Or.inr (Or.inl ⟨hc1, hc2, hΩ, ?_⟩); field_simp [hr.ne', hc1, hc2]; linarith

/-- In Branch C (`c₂ = 0`, `Ω ≠ 0`), `I_Gauss` forces `Φ̃ = 0` (`Φ = n`). -/
theorem helicalPhiTilde_eq_zero_of_branchC (ω n k : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {r : ℝ}
    (hc1 : c1 r ≠ 0) (hc2 : c2 r = 0) (hΩ : helicalOmega ω K r ≠ 0)
    (hgauss : helicalGaussIdeal ω n k K Φ W c1 c2 r) :
    helicalPhiTilde n Φ r = 0 := by
  rw [helicalGaussIdeal_def] at hgauss
  have hlin := (mul_eq_zero.mp hgauss).resolve_left hΩ
  rw [hc2, mul_zero, add_zero] at hlin; exact (mul_eq_zero.mp hlin).resolve_right hc1

/-! ### Branch A: Decoupled Coulomb phase (`c₁ = c₂ = 0`) -/

/-- Under `c₁ = c₂ = 0`, `IsCylYangMillsSolution` is equivalent to decoupled cylindrical Laplace
equations for `Ω`, `Φ̃`, and `W̃` on `r > 0`. -/
theorem isCylYangMillsSolution_branchA_iff (n k ω : ℝ) {K Φ W : ℝ → ℝ}
    (hK2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv K) s)
    (hΦ1 : ∀ s, 0 < s → DifferentiableAt ℝ Φ s)
    (hΦ2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv Φ) s)
    (hW1 : ∀ s, 0 < s → DifferentiableAt ℝ W s)
    (hW2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv W) s) :
    IsCylYangMillsSolution (helicalFluxAnsatz n k ω K Φ W 0 0) ↔
      ∀ r > 0,
        deriv (deriv (helicalOmega ω K)) r + r⁻¹ * deriv (helicalOmega ω K) r = 0 ∧
        deriv (deriv (helicalPhiTilde n Φ)) r - r⁻¹ * deriv (helicalPhiTilde n Φ) r = 0 ∧
        deriv (deriv (helicalWTilde k W)) r + r⁻¹ * deriv (helicalWTilde k W) r = 0 := by
  rw [isCylYangMillsSolution_iff]
  constructor
  · intro hsol r hr
    let x : Fin 4 → ℝ := ![0, r, 0, 0]
    have hx : 0 < x 1 := hr
    have hx1 : x 1 = r := rfl
    have h0 := (cylYmCurrent_zero_eq_zero_iff n k ω hx (hK2 r hr)).mp (hsol x hx 0)
    have h2 := hsol x hx 2
    rw [cylYmCurrent_helicalFluxAnsatz_two n k ω (c1 := 0) (c2 := 0) hx hΦ1 (hΦ2 r hr)
      (fun _ _ ↦ differentiableAt_const 0) (by simp)] at h2
    have h3 := hsol x hx 3
    rw [cylYmCurrent_helicalFluxAnsatz_three n k ω (c1 := 0) (c2 := 0) hx hW1 (hW2 r hr)
      (fun _ _ ↦ differentiableAt_const 0) (by simp)] at h3
    rw [hx1] at h0 h2 h3
    simp only [Pi.zero_apply, deriv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, mul_zero, sub_zero, zero_mul, zero_smul] at h0 h2 h3
    have h2' := (su2Rot_combo_eq_zero_iff (helicalPhase n k ω x) 0 0 _).mp
      (by simpa only [zero_smul, zero_add] using h2)
    have h3' := (su2Rot_combo_eq_zero_iff (helicalPhase n k ω x) 0 0 _).mp
      (by simpa only [zero_smul, zero_add] using h3)
    exact ⟨h0.1,
      (mul_eq_zero.mp h2'.2.2).resolve_left (inv_ne_zero (pow_ne_zero 2 hr.ne')), h3'.2.2⟩
  · intro hode x hx ν
    rcases hode (x 1) hx with ⟨hO, hP, hW⟩
    fin_cases ν <;> dsimp
    · rw [cylYmCurrent_zero_eq_zero_iff n k ω hx (hK2 (x 1) hx)]
      exact ⟨by simpa using hO, by simp⟩
    · rw [cylYmCurrent_one_eq_zero_iff n k ω (c1 := 0) (c2 := 0) hx (hΦ1 (x 1) hx) (hW1 (x 1) hx)
        (differentiableAt_const 0) (differentiableAt_const 0)]; simp
    · rw [cylYmCurrent_helicalFluxAnsatz_two n k ω (c1 := 0) (c2 := 0) hx hΦ1 (hΦ2 (x 1) hx)
        (fun _ _ ↦ differentiableAt_const 0) (by simp)]; simp [hP]
    · rw [cylYmCurrent_helicalFluxAnsatz_three n k ω (c1 := 0) (c2 := 0) hx hW1 (hW2 (x 1) hx)
        (fun _ _ ↦ differentiableAt_const 0) (by simp)]; simp [hW]

/-- Explicit logarithmic Coulomb potential `K(r) = a log r + b - ω` for Branch A. -/
noncomputable def branchACoulombK (ω a b r : ℝ) : ℝ := a * Real.log r + b - ω
theorem branchACoulombK_def (ω a b : ℝ) :
    branchACoulombK ω a b = fun r ↦ a * Real.log r + b - ω := by unfold branchACoulombK; rfl
@[simp] theorem branchACoulombK_apply (ω a b r : ℝ) :
    branchACoulombK ω a b r = a * Real.log r + b - ω := by unfold branchACoulombK; rfl

/-- Explicit azimuthal potential `Φ(r) = n + α r² + β` for Branch A. -/
def branchACoulombPhi (n α β r : ℝ) : ℝ := n + α * r ^ 2 + β
theorem branchACoulombPhi_def (n α β : ℝ) :
    branchACoulombPhi n α β = fun r ↦ n + α * r ^ 2 + β := by unfold branchACoulombPhi; rfl
@[simp] theorem branchACoulombPhi_apply (n α β r : ℝ) :
    branchACoulombPhi n α β r = n + α * r ^ 2 + β := by unfold branchACoulombPhi; rfl

/-- Explicit longitudinal potential `W(r) = k + c log r + d` for Branch A. -/
noncomputable def branchACoulombW (k c d r : ℝ) : ℝ := k + c * Real.log r + d
theorem branchACoulombW_def (k c d : ℝ) :
    branchACoulombW k c d = fun r ↦ k + c * Real.log r + d := by unfold branchACoulombW; rfl
@[simp] theorem branchACoulombW_apply (k c d r : ℝ) :
    branchACoulombW k c d r = k + c * Real.log r + d := by unfold branchACoulombW; rfl

private lemma log_linear_hasDerivAt {a b s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun r ↦ a * Real.log r + b) (a * s⁻¹) s := by
  simpa using ((Real.hasDerivAt_log hs).const_mul a).add_const b

private lemma log_linear_ode (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun s ↦ a * Real.log s + b) r ∧
      DifferentiableAt ℝ (deriv (fun s ↦ a * Real.log s + b)) r ∧
      deriv (deriv (fun s ↦ a * Real.log s + b)) r +
        r⁻¹ * deriv (fun s ↦ a * Real.log s + b) r = 0 := by
  have hev : deriv (fun s ↦ a * Real.log s + b) =ᶠ[𝓝 r] fun s ↦ a * s⁻¹ :=
    (eventually_gt_nhds hr).mono fun s hs ↦ (log_linear_hasDerivAt hs.ne').deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ a * s⁻¹) (-a * (r ^ 2)⁻¹) r :=
    ((hasDerivAt_inv hr.ne').const_mul a).congr_deriv (by ring)
  refine ⟨(log_linear_hasDerivAt hr.ne').differentiableAt,
    hd2.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [(hd2.congr_of_eventuallyEq hev).deriv, (log_linear_hasDerivAt hr.ne').deriv]
  field_simp [hr.ne']; ring

/-- Exact non-vacuity witness for Branch A: the decoupled logarithmic Coulomb / quadratic profile
is a genuine cylindrical Yang-Mills solution on `0 < r`. -/
theorem isCylYangMillsSolution_branchACoulomb (n k ω a b α β c d : ℝ) :
    IsCylYangMillsSolution (helicalFluxAnsatz n k ω (branchACoulombK ω a b)
      (branchACoulombPhi n α β) (branchACoulombW k c d) 0 0) := by
  have hKeq : branchACoulombK ω a b = fun r ↦ a * Real.log r + (b - ω) := by ext r; simp; ring
  have hWeq : branchACoulombW k c d = fun r ↦ c * Real.log r + (k + d) := by ext r; simp; ring
  have hdΦ : deriv (branchACoulombPhi n α β) = fun r ↦ 2 * α * r := funext fun r ↦ by
    rw [branchACoulombPhi_def]
    exact (((hasDerivAt_const r n).add ((hasDerivAt_pow 2 r).const_mul α)).add_const
      β).deriv.trans (by ring)
  rw [isCylYangMillsSolution_branchA_iff n k ω
    (fun s hs ↦ by rw [hKeq]; exact (log_linear_ode a (b - ω) hs).2.1)
    (fun s _ ↦ by rw [branchACoulombPhi_def]; exact
      ((differentiableAt_const n).add ((differentiableAt_id.pow 2).const_mul α)).add_const β)
    (fun s _ ↦ by rw [hdΦ]; exact differentiableAt_id.const_mul (2 * α))
    (fun s hs ↦ by rw [hWeq]; exact (log_linear_ode c (k + d) hs).1)
    (fun s hs ↦ by rw [hWeq]; exact (log_linear_ode c (k + d) hs).2.1)]
  intro r hr
  rw [show helicalOmega ω (branchACoulombK ω a b) = fun s ↦ a * Real.log s + b from
      funext fun s ↦ by simp,
    show helicalPhiTilde n (branchACoulombPhi n α β) = fun s ↦ α * s ^ 2 + β from
      funext fun s ↦ by simp; ring,
    show helicalWTilde k (branchACoulombW k c d) = fun s ↦ c * Real.log s + d from
      funext fun s ↦ by simp; ring]
  refine ⟨(log_linear_ode a b hr).2.2, ?_, (log_linear_ode c d hr).2.2⟩
  have hP1 : deriv (fun t : ℝ ↦ α * t ^ 2 + β) = fun s ↦ 2 * α * s := funext fun s ↦
    (((hasDerivAt_pow 2 s).const_mul α).add_const β).deriv.trans (by ring)
  have hP2 : deriv (fun s : ℝ ↦ 2 * α * s) r = 2 * α := by simp
  rw [hP1, hP2]; field_simp [hr.ne']; ring

/-! ### Branch B: Helical dyonic phase (`c₁ ≠ 0, c₂ ≠ 0, Ω ≠ 0`) -/

/-- Branch B radial locking constraint: on an open set `I ⊆ Ioi 0` where `c₁, c₂, Ω ≠ 0`,
`I_Gauss` forces `Γ(r) := Φ̃(r)/(r c₂(r)) = -W̃(r)/c₁(r)` and `I_Radial` yields
`2 r² c₂² Γ(r) (c₁/c₂)'(r) = 0`. -/
theorem helical_branchB_radial_eq (ω n k : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_pos : I ⊆ Set.Ioi 0)
    (hactive : ∀ s ∈ I, c1 s ≠ 0 ∧ c2 s ≠ 0 ∧ helicalOmega ω K s ≠ 0)
    (hgauss : ∀ s ∈ I, helicalGaussIdeal ω n k K Φ W c1 c2 s)
    {r : ℝ} (hrI : r ∈ I) (hΦ : DifferentiableAt ℝ Φ r)
    (hc1 : DifferentiableAt ℝ c1 r) (hc2 : DifferentiableAt ℝ c2 r)
    (hrad : helicalRadialIdealPoly n k Φ W c1 c2 r) :
    let Γ : ℝ → ℝ := fun s ↦ helicalPhiTilde n Φ s / (s * c2 s)
    Γ r = -(helicalWTilde k W r / c1 r) ∧
      2 * r ^ 2 * c2 r ^ 2 * Γ r * deriv (fun s ↦ c1 s / c2 s) r = 0 := by
  intro Γ
  have hr : 0 < r := hI_pos hrI
  rcases hactive r hrI with ⟨hc1r, hc2r, _⟩
  have hlock : ∀ s ∈ I, helicalPhiTilde n Φ s = s * c2 s * Γ s ∧
      helicalWTilde k W s = -(c1 s * Γ s) := fun s hs ↦ by
    have hspos : 0 < s := hI_pos hs
    rcases hactive s hs with ⟨hc1s, hc2s, hΩs⟩
    have hg := hgauss s hs; rw [helicalGaussIdeal_def] at hg
    have hlin := (mul_eq_zero.mp hg).resolve_left hΩs
    dsimp only [Γ]; refine ⟨by field_simp [hspos.ne', hc2s], ?_⟩
    field_simp [hspos.ne', hc1s, hc2s]; linarith
  have hΓ_diff : DifferentiableAt ℝ Γ r :=
    (differentiableAt_helicalPhiTilde (n := n) hΦ).div (differentiableAt_id.mul hc2)
      (mul_ne_zero hr.ne' hc2r)
  have hdΦ : deriv (helicalPhiTilde n Φ) r =
      (c2 r + r * deriv c2 r) * Γ r + r * c2 r * deriv Γ r := by
    rw [Filter.EventuallyEq.deriv_eq
      (eventually_of_mem (hI_open.mem_nhds hrI) fun s hs ↦ (hlock s hs).1)]
    simpa [one_mul] using ((hasDerivAt_id r).fun_mul hc2.hasDerivAt).fun_mul hΓ_diff.hasDerivAt
      |>.deriv
  have hdW : deriv (helicalWTilde k W) r = -(deriv c1 r * Γ r + c1 r * deriv Γ r) := by
    rw [Filter.EventuallyEq.deriv_eq
      (eventually_of_mem (hI_open.mem_nhds hrI) fun s hs ↦ (hlock s hs).2)]
    exact (hc1.hasDerivAt.fun_mul hΓ_diff.hasDerivAt).neg.deriv
  rw [helicalRadialIdealPoly_def] at hrad
  rw [(hlock r hrI).1, (hlock r hrI).2, hdΦ, hdW, deriv_mul_id_eq hc1] at hrad
  refine ⟨by have hW0 := (hlock r hrI).2; field_simp [hc1r]; linarith, ?_⟩
  rw [deriv_fun_div hc1 hc2 hc2r]
  have hsim : 2 * r ^ 2 * c2 r ^ 2 * Γ r * ((deriv c1 r * c2 r - c1 r * deriv c2 r) / c2 r ^ 2) =
      -(r * c1 r * ((c2 r + r * deriv c2 r) * Γ r + r * c2 r * deriv Γ r) -
        r * c2 r * Γ r * (c1 r + r * deriv c1 r) +
        r ^ 2 * (c2 r * -(deriv c1 r * Γ r + c1 r * deriv Γ r) -
          -(c1 r * Γ r) * deriv c2 r)) := by field_simp [hc2r]; ring
  rw [hsim, hrad, neg_zero]

/-- Repaired Branch B sub-branch bifurcation at `r ∈ I`: under `I_Gauss` and `I_Radial` on
`I ⊆ Ioi 0` (`c₁, c₂, Ω ≠ 0`), either `Φ̃(r) = W̃(r) = 0`, or the transverse condensates have
critical ratio `(c₁ / c₂)'(r) = 0` (which subsumes the isotropic sub-branch `c₁ = ± c₂`). -/
theorem helical_branchB_bifurcation (ω n k : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_pos : I ⊆ Set.Ioi 0)
    (hactive : ∀ s ∈ I, c1 s ≠ 0 ∧ c2 s ≠ 0 ∧ helicalOmega ω K s ≠ 0)
    (hgauss : ∀ s ∈ I, helicalGaussIdeal ω n k K Φ W c1 c2 s)
    {r : ℝ} (hrI : r ∈ I) (hΦ : DifferentiableAt ℝ Φ r)
    (hc1 : DifferentiableAt ℝ c1 r) (hc2 : DifferentiableAt ℝ c2 r)
    (hrad : helicalRadialIdealPoly n k Φ W c1 c2 r) :
    (helicalPhiTilde n Φ r = 0 ∧ helicalWTilde k W r = 0) ∨
      deriv (fun s ↦ c1 s / c2 s) r = 0 := by
  have hr : 0 < r := hI_pos hrI
  rcases hactive r hrI with ⟨hc1r, hc2r, _⟩
  rcases helical_branchB_radial_eq ω n k hI_open hI_pos hactive hgauss hrI hΦ hc1 hc2 hrad with
    ⟨hΓ, heq⟩
  rcases mul_eq_zero.mp heq with hpre | hd
  · left
    have hΓ0 : helicalPhiTilde n Φ r / (r * c2 r) = 0 := (mul_eq_zero.mp hpre).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr.ne')) (pow_ne_zero 2 hc2r))
    have hΦ0 : helicalPhiTilde n Φ r = 0 :=
      (div_eq_zero_iff.mp hΓ0).resolve_right (mul_ne_zero hr.ne' hc2r)
    dsimp only at hΓ; rw [hΦ0, zero_div] at hΓ
    exact ⟨hΦ0, (div_eq_zero_iff.mp (neg_eq_zero.mp hΓ.symm)).resolve_right hc1r⟩
  · exact Or.inr hd

private lemma is_const_of_deriv_eq_zero_on {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hdiff : DifferentiableOn ℝ f I)
    (hconst : ∀ t ∈ I, deriv f t = 0) {s s0 : ℝ} (hs : s ∈ I) (hs0 : s0 ∈ I) :
    f s = f s0 := by
  refine hI_conv.is_const_of_fderivWithin_eq_zero hdiff (fun t ht ↦ ?_) hs hs0
  rw [fderivWithin_of_isOpen hI_open ht]
  exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv]; exact hconst t ht)

/-- Proportional transverse regime in Branch B: if `(c₁ / c₂)' = 0` on a convex open interval `I`,
then `c₁ = α c₂` for a constant `α ≠ 0`, and `I_Gauss` yields `Φ̃(r) = -(r W̃(r)) / α`. In the
isotropic sub-branch `α = ± 1` (`c₁ = ± c₂`), this gives `Φ̃(r) = ∓ r W̃(r)`. -/
theorem helical_branchB_proportional_transverse (ω n k : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hactive : ∀ s ∈ I, c1 s ≠ 0 ∧ c2 s ≠ 0 ∧ helicalOmega ω K s ≠ 0)
    (hgauss : ∀ s ∈ I, helicalGaussIdeal ω n k K Φ W c1 c2 s)
    (hc1 : ∀ s ∈ I, DifferentiableAt ℝ c1 s) (hc2 : ∀ s ∈ I, DifferentiableAt ℝ c2 s)
    (hconst : ∀ s ∈ I, deriv (fun t ↦ c1 t / c2 t) s = 0) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ s ∈ I,
      c1 s = α * c2 s ∧ helicalPhiTilde n Φ s = -(s * helicalWTilde k W s) / α := by
  let R : ℝ → ℝ := fun t ↦ c1 t / c2 t
  rcases I.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · exact ⟨1, one_ne_zero, fun s hs ↦ hs.elim⟩
  · have hα : R s0 ≠ 0 := div_ne_zero (hactive s0 hs0).1 (hactive s0 hs0).2.1
    refine ⟨R s0, hα, fun s hs ↦ ?_⟩
    have heq : R s = R s0 := is_const_of_deriv_eq_zero_on hI_open hI_conv
      (fun t ht ↦ ((hc1 t ht).div (hc2 t ht) (hactive t ht).2.1).differentiableWithinAt)
      hconst hs hs0
    rcases hactive s hs with ⟨_, hc2s, hΩs⟩
    have hc : c1 s = R s0 * c2 s := (div_eq_iff hc2s).mp heq
    have hg := hgauss s hs; rw [helicalGaussIdeal_def] at hg
    have hlin := (mul_eq_zero.mp hg).resolve_left hΩs
    rw [hc] at hlin
    have hlin2 := (mul_eq_zero.mp (by linarith :
      c2 s * (helicalPhiTilde n Φ s * R s0 + s * helicalWTilde k W s) = 0)).resolve_left hc2s
    exact ⟨hc, by field_simp [hα]; linarith⟩

/-- Isotropic Sub-branch B1 (`c₁ = ± c₂`): when `c₁ = c₂` (or `c₁ = -c₂`) and `(W̃ / c₂)' = 0` on
a convex open interval `I`, `Λ := -W̃ / c₂` is constant `λ`, `W̃ = -λ c₂`, `Φ̃ = λ r c₁`, and
`Φ̃ = ∓ r W̃`. -/
theorem helical_branchB1_const (ω n k : ℝ) {K Φ W c1 c2 : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hactive : ∀ s ∈ I, c2 s ≠ 0 ∧ helicalOmega ω K s ≠ 0)
    (hgauss : ∀ s ∈ I, helicalGaussIdeal ω n k K Φ W c1 c2 s)
    (hiso : (∀ s ∈ I, c1 s = c2 s) ∨ (∀ s ∈ I, c1 s = -c2 s))
    (hW : ∀ s ∈ I, DifferentiableAt ℝ W s) (hc2 : ∀ s ∈ I, DifferentiableAt ℝ c2 s)
    (hconst : ∀ s ∈ I, deriv (fun t ↦ -(helicalWTilde k W t / c2 t)) s = 0) :
    ∃ lam : ℝ, ∀ s ∈ I,
      helicalWTilde k W s = -(lam * c2 s) ∧
        helicalPhiTilde n Φ s = lam * s * c1 s ∧
        ((∀ t ∈ I, c1 t = c2 t) → helicalPhiTilde n Φ s = -(s * helicalWTilde k W s)) ∧
        ((∀ t ∈ I, c1 t = -c2 t) → helicalPhiTilde n Φ s = s * helicalWTilde k W s) := by
  let Λ : ℝ → ℝ := fun t ↦ -(helicalWTilde k W t / c2 t)
  rcases I.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · exact ⟨0, fun s hs ↦ hs.elim⟩
  · refine ⟨Λ s0, fun s hs ↦ ?_⟩
    have heq : Λ s = Λ s0 := is_const_of_deriv_eq_zero_on hI_open hI_conv
      (fun t ht ↦ (((differentiableAt_helicalWTilde (k := k) (hW t ht)).div
        (hc2 t ht) (hactive t ht).1).neg).differentiableWithinAt) hconst hs hs0
    rcases hactive s hs with ⟨hc2s, hΩs⟩
    have hWs : helicalWTilde k W s = -(Λ s0 * c2 s) := by
      dsimp only [Λ] at heq ⊢; field_simp [hc2s] at heq ⊢; linarith
    have hg := hgauss s hs; rw [helicalGaussIdeal_def] at hg
    have hlin := (mul_eq_zero.mp hg).resolve_left hΩs
    have hlam : helicalPhiTilde n Φ s = Λ s0 * s * c1 s := by
      rcases hiso with hp | hn
      · rw [hp s hs, hWs] at hlin
        have hsub := (mul_eq_zero.mp (by linarith :
          c2 s * (helicalPhiTilde n Φ s - Λ s0 * s * c2 s) = 0)).resolve_left hc2s
        rw [hp s hs]; linarith
      · rw [hn s hs, hWs] at hlin
        have hsub := (mul_eq_zero.mp (by linarith :
          c2 s * (helicalPhiTilde n Φ s + Λ s0 * s * c2 s) = 0)).resolve_left hc2s
        rw [hn s hs]; linarith
    refine ⟨hWs, hlam, fun hp ↦ ?_, fun hn ↦ ?_⟩
    · rw [hlam, hp s hs, hWs]; ring
    · rw [hlam, hn s hs, hWs]; ring

/-- Exact equivalence for isotropic Sub-branch B1 (`c₁ = ε c₂`, `ε ∈ {1, -1}`): whenever
`c₂ ≠ 0, Ω ≠ 0` on an open set `I`, `I_Gauss` and `I_Radial` hold jointly on `I` iff
`Φ̃(r) = -ε r W̃(r)` everywhere on `I` (requiring no further constraint on `W̃`). -/
theorem helical_branchB1_isotropic_iff (ω n k ε : ℝ) (hε : ε ^ 2 = 1) {K Φ W c2 : ℝ → ℝ}
    {I : Set ℝ} (hI_open : IsOpen I)
    (hactive : ∀ s ∈ I, c2 s ≠ 0 ∧ helicalOmega ω K s ≠ 0)
    (hW : ∀ s ∈ I, DifferentiableAt ℝ W s) (hc2 : ∀ s ∈ I, DifferentiableAt ℝ c2 s) :
    (∀ r ∈ I, helicalGaussIdeal ω n k K Φ W (fun s ↦ ε * c2 s) c2 r ∧
        helicalRadialIdealPoly n k Φ W (fun s ↦ ε * c2 s) c2 r) ↔
      ∀ r ∈ I, helicalPhiTilde n Φ r = -(ε * r * helicalWTilde k W r) := by
  constructor
  · intro h r hr
    have hg := (h r hr).1; rw [helicalGaussIdeal_def] at hg
    have hlin := (mul_eq_zero.mp hg).resolve_left (hactive r hr).2
    have hfac := (mul_eq_zero.mp (by linarith :
      c2 r * (ε * helicalPhiTilde n Φ r + r * helicalWTilde k W r) = 0)).resolve_left
        (hactive r hr).1
    have hmul := congr_arg (· * ε) hfac; rw [zero_mul] at hmul
    linear_combination hmul - (helicalPhiTilde n Φ r) * hε
  · intro hΦ r hr
    refine ⟨?_, ?_⟩
    · rw [helicalGaussIdeal_def, hΦ r hr]
      linear_combination -(helicalOmega ω K r * r * helicalWTilde k W r * c2 r) * hε
    · rw [helicalRadialIdealPoly_def]
      have hdΦ : deriv (helicalPhiTilde n Φ) r =
          -(ε * (helicalWTilde k W r + r * deriv (helicalWTilde k W) r)) := by
        rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (hI_open.mem_nhds hr) hΦ)]
        have hWt := (differentiableAt_helicalWTilde (k := k) (hW r hr)).hasDerivAt
        exact ((((hasDerivAt_id r).fun_mul hWt).const_mul ε).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply, id_eq]; ring)).deriv.trans
          (by dsimp; ring)
      have hdc1 : deriv (fun s ↦ s * (ε * c2 s)) r = ε * (c2 r + r * deriv c2 r) :=
        ((hasDerivAt_id r).fun_mul ((hc2 r hr).hasDerivAt.const_mul ε)).deriv.trans
          (by dsimp; ring)
      rw [hΦ r hr, hdΦ, hdc1]
      linear_combination -(r ^ 2 * (c2 r * deriv (helicalWTilde k W) r -
        helicalWTilde k W r * deriv c2 r)) * hε

/-- Counterexample showing `I_Gauss` in Branch B (`c₁, c₂, Ω ≠ 0`) enforces
`Φ̃/(r c₂) = -W̃/c₁` rather than the swapped identity `Φ̃/(r c₁) = -W̃/c₂`. -/
theorem exists_helicalGaussIdeal_not_swappedRatio :
    ∃ (ω n k : ℝ) (K Φ W c1 c2 : ℝ → ℝ) (r : ℝ),
      0 < r ∧ c1 r ≠ 0 ∧ c2 r ≠ 0 ∧ helicalOmega ω K r ≠ 0 ∧
        helicalGaussIdeal ω n k K Φ W c1 c2 r ∧
        helicalPhiTilde n Φ r / (r * c1 r) ≠ -(helicalWTilde k W r / c2 r) := by
  refine ⟨0, 0, 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -2, fun _ ↦ 2, fun _ ↦ 1, 1,
    one_pos, two_ne_zero, one_ne_zero, by simp, by simp, ?_⟩
  simp; norm_num

/-- Counterexample showing the swapped Sub-branch B2 formula `Φ̃ = λ r c₁`, `W̃ = -λ c₂` fails
`I_Gauss` (and the temporal Yang-Mills current `ν = 0`) whenever `λ ≠ 0` and `c₁² ≠ c₂²`. -/
theorem exists_helicalBranchB2_printed_not_ymSolution :
    let ω : ℝ := 0; let n : ℝ := 0; let k : ℝ := 0
    let K : ℝ → ℝ := fun _ ↦ 1; let c1 : ℝ → ℝ := fun _ ↦ 2; let c2 : ℝ → ℝ := fun _ ↦ 1
    let Φ : ℝ → ℝ := fun r ↦ r * c1 r; let W : ℝ → ℝ := fun r ↦ -(1 * c2 r)
    let x : Fin 4 → ℝ := ![0, 1, 0, 0]
    helicalRadialIdealPoly n k Φ W c1 c2 1 ∧
      ¬ helicalGaussIdeal ω n k K Φ W c1 c2 1 ∧
      cylYmCurrent (helicalFluxAnsatz n k ω K Φ W c1 c2) 0 x ≠ 0 := by
  dsimp only
  have hrad : helicalRadialIdealPoly 0 0 (fun r ↦ r * 2) (fun _ ↦ -(1 * 1))
      (fun _ ↦ 2) (fun _ ↦ 1) 1 := by
    rw [helicalRadialIdealPoly_def]
    have hd1 : deriv (helicalPhiTilde 0 (fun r ↦ r * 2)) 1 = 2 := by
      rw [helicalPhiTilde_def]
      exact (((hasDerivAt_id (1 : ℝ)).mul_const 2).sub_const 0).deriv.trans (by ring)
    have hd2 : deriv (fun s : ℝ ↦ s * 2) 1 = 2 :=
      ((hasDerivAt_id (1 : ℝ)).mul_const 2).deriv.trans (by ring)
    have hd3 : deriv (helicalWTilde 0 (fun _ ↦ -(1 * 1 : ℝ))) 1 = 0 := by
      rw [helicalWTilde_def]; simp
    rw [hd1, hd2, hd3, deriv_const']; simp
  have hnotg : ¬ helicalGaussIdeal 0 0 0 (fun _ ↦ 1) (fun r ↦ r * 2) (fun _ ↦ -(1 * 1))
      (fun _ ↦ 2) (fun _ ↦ 1) 1 := by simp; norm_num
  refine ⟨hrad, hnotg, fun hcur ↦ ?_⟩
  have hx : (0 : ℝ) < (![0, 1, 0, 0] : Fin 4 → ℝ) 1 := one_pos
  exact hnotg (by simpa using ((cylYmCurrent_zero_eq_zero_iff 0 0 0 hx (by simp)).mp hcur).2)

/-! ### Branch C: Symmetric Meissner branch (`c₂ = 0, Φ = n`), core, Artinian & Bessel `K₁` -/

/-- Under `c₂ = 0` and `Φ = fun _ ↦ n`, `IsCylYangMillsSolution` is equivalent to the repaired
symmetric Meissner coupled ODEs on `0 < r`:
`Ω'' + r⁻¹ Ω' - c₁² Ω = 0`, `W̃'' + r⁻¹ W̃' - c₁² W̃ = 0`,
`c₁'' + r⁻¹ c₁' - r⁻² c₁ + (Ω² - W̃²) c₁ = 0`. -/
theorem isCylYangMillsSolution_branchC_iff (n k ω : ℝ) {K W c1 : ℝ → ℝ}
    (hK2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv K) s)
    (hW1 : ∀ s, 0 < s → DifferentiableAt ℝ W s)
    (hW2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv W) s)
    (hc1_1 : ∀ s, 0 < s → DifferentiableAt ℝ c1 s)
    (hc1_2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv c1) s) :
    IsCylYangMillsSolution (helicalFluxAnsatz n k ω K (fun _ ↦ n) W c1 0) ↔
      ∀ r > 0,
        (deriv (deriv (helicalOmega ω K)) r + r⁻¹ * deriv (helicalOmega ω K) r -
            c1 r ^ 2 * helicalOmega ω K r = 0) ∧
        (deriv (deriv (helicalWTilde k W)) r + r⁻¹ * deriv (helicalWTilde k W) r -
            c1 r ^ 2 * helicalWTilde k W r = 0) ∧
        (deriv (deriv c1) r + r⁻¹ * deriv c1 r - (r ^ 2)⁻¹ * c1 r +
            (helicalOmega ω K r ^ 2 - helicalWTilde k W r ^ 2) * c1 r = 0) := by
  have hΦ0 : helicalPhiTilde n (fun _ ↦ n) = fun _ ↦ 0 := funext fun _ ↦ by simp
  rw [isCylYangMillsSolution_iff]
  constructor
  · intro hsol r hr
    let x : Fin 4 → ℝ := ![0, r, 0, 0]
    have hx : 0 < x 1 := hr
    have hx1 : x 1 = r := rfl
    have h0 := (cylYmCurrent_zero_eq_zero_iff n k ω hx (hK2 r hr)).mp (hsol x hx 0)
    have h2 := hsol x hx 2
    rw [cylYmCurrent_helicalFluxAnsatz_two n k ω (c2 := 0) hx
      (fun _ _ ↦ differentiableAt_const n) (by simp) hc1_1 (hc1_2 r hr), hΦ0] at h2
    have h3 := hsol x hx 3
    rw [cylYmCurrent_helicalFluxAnsatz_three n k ω (c2 := 0) hx hW1 (hW2 r hr)
      (fun _ _ ↦ differentiableAt_const 0) (by simp), hΦ0] at h3
    rw [hx1] at h0 h2 h3
    simp only [Pi.zero_apply, deriv_zero, deriv_const', ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_zero, sub_zero, zero_mul, zero_smul] at h0 h2 h3
    have h2' := (su2Rot_combo_eq_zero_iff (helicalPhase n k ω x) _ 0 0).mp
      (by simpa only [zero_add, zero_smul, add_zero] using h2)
    have h3' := (su2Rot_combo_eq_zero_iff (helicalPhase n k ω x) 0 0 _).mp
      (by simpa only [zero_smul, zero_add] using h3)
    exact ⟨by simpa [mul_comm] using h0.1, h3'.2.2,
      (mul_eq_zero.mp h2'.1).resolve_left (inv_ne_zero hr.ne')⟩
  · intro hode x hx ν
    rcases hode (x 1) hx with ⟨hO, hW, hc⟩
    fin_cases ν <;> dsimp
    · rw [cylYmCurrent_zero_eq_zero_iff n k ω hx (hK2 (x 1) hx)]
      exact ⟨by simpa [mul_comm] using hO, by simp⟩
    · rw [cylYmCurrent_one_eq_zero_iff n k ω (c2 := 0) hx (differentiableAt_const n)
        (hW1 (x 1) hx) (hc1_1 (x 1) hx) (differentiableAt_const 0), helicalRadialIdealPoly_def,
        hΦ0]; simp
    · rw [cylYmCurrent_helicalFluxAnsatz_two n k ω (c2 := 0) hx
        (fun _ _ ↦ differentiableAt_const n) (by simp) hc1_1 (hc1_2 (x 1) hx), hΦ0]
      simp only [helicalOmega_apply, helicalWTilde_apply] at hc; simp [hc]
    · rw [cylYmCurrent_helicalFluxAnsatz_three n k ω (c2 := 0) hx hW1 (hW2 (x 1) hx)
        (fun _ _ ↦ differentiableAt_const 0) (by simp), hΦ0]
      simp only [helicalWTilde_apply] at hW; simp [hW]

/-- Core centrifugal cancellation for `c₁(r) = β r`: `c₁'' + r⁻¹ c₁' - r⁻² c₁ = 0`. -/
theorem branchCCore_centrifugal_eq (β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s : ℝ ↦ β * s)) r + r⁻¹ * deriv (fun s : ℝ ↦ β * s) r -
      (r ^ 2)⁻¹ * (β * r) = 0 := by
  rw [show deriv (fun s : ℝ ↦ β * s) = fun _ ↦ β from funext fun s ↦ by simp, deriv_const']
  field_simp [hr]; ring

/-- Sharp quartic Taylor profile `Ω(r) = Ω₀ + (1/16) β² Ω₀ r⁴` in the core of Branch C. -/
noncomputable def branchCOmegaTaylor (Ω0 β r : ℝ) : ℝ :=
  Ω0 + (1 / 16 : ℝ) * β ^ 2 * Ω0 * r ^ 4

theorem branchCOmegaTaylor_def (Ω0 β : ℝ) :
    branchCOmegaTaylor Ω0 β = fun r ↦ Ω0 + (1 / 16 : ℝ) * β ^ 2 * Ω0 * r ^ 4 := by
  unfold branchCOmegaTaylor; rfl

@[simp] theorem branchCOmegaTaylor_apply (Ω0 β r : ℝ) :
    branchCOmegaTaylor Ω0 β r = Ω0 + (1 / 16 : ℝ) * β ^ 2 * Ω0 * r ^ 4 := by
  unfold branchCOmegaTaylor; rfl

/-- Exact residual of the quartic core profile `Ω(r) = Ω₀ + (1/16) β² Ω₀ r⁴` with `c₁(r) = β r`:
`Ω'' + r⁻¹ Ω' - (β r)² Ω = -(1/16) β⁴ Ω₀ r⁶`. -/
theorem branchCOmegaTaylor_eq (Ω0 β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (branchCOmegaTaylor Ω0 β)) r + r⁻¹ * deriv (branchCOmegaTaylor Ω0 β) r -
      (β * r) ^ 2 * branchCOmegaTaylor Ω0 β r = -(1 / 16 : ℝ) * β ^ 4 * Ω0 * r ^ 6 := by
  have hd1 : deriv (branchCOmegaTaylor Ω0 β) = fun s ↦ (1 / 4 : ℝ) * β ^ 2 * Ω0 * s ^ 3 := by
    ext s; rw [branchCOmegaTaylor_def]
    exact ((hasDerivAt_const s Ω0).add
      ((hasDerivAt_pow 4 s).const_mul ((1 / 16 : ℝ) * β ^ 2 * Ω0))).deriv.trans (by ring)
  have hd2 : deriv (fun s : ℝ ↦ (1 / 4 : ℝ) * β ^ 2 * Ω0 * s ^ 3) r =
      (3 / 4 : ℝ) * β ^ 2 * Ω0 * r ^ 2 :=
    ((hasDerivAt_pow 3 r).const_mul ((1 / 4 : ℝ) * β ^ 2 * Ω0)).deriv.trans (by ring)
  rw [hd1, hd2, branchCOmegaTaylor_apply]; field_simp [hr]; ring

/-- Artinian asymptotic truncation of the repaired Branch C longitudinal operators: replacing `c₁`
by `c₁ * ε` in `ArtinianTruncRing` reduces both longitudinal equations to Laplace equations. -/
theorem branchC_artinianTrunc (ω k : ℝ) (K W c1 : ℝ → ℝ) (r : ℝ) :
    let lapOmega : ArtinianTruncRing := algebraMap ℝ ArtinianTruncRing
      (deriv (deriv (helicalOmega ω K)) r + r⁻¹ * deriv (helicalOmega ω K) r)
    let lapW : ArtinianTruncRing := algebraMap ℝ ArtinianTruncRing
      (deriv (deriv (helicalWTilde k W)) r + r⁻¹ * deriv (helicalWTilde k W) r)
    let Om : ArtinianTruncRing := algebraMap ℝ ArtinianTruncRing (helicalOmega ω K r)
    let Wt : ArtinianTruncRing := algebraMap ℝ ArtinianTruncRing (helicalWTilde k W r)
    let c1A : ArtinianTruncRing := algebraMap ℝ ArtinianTruncRing (c1 r)
    (lapOmega - (c1A * artinianEps) ^ 2 * Om = 0 ∧
      lapW - (c1A * artinianEps) ^ 2 * Wt = 0) ↔ (lapOmega = 0 ∧ lapW = 0) :=
  artinianTrunc_repairedBranchC_eq _ _ _ _ _

/-- Asymptotic Macdonald Bessel profile `c₁(r) = C K₁(M r)` for `0 < M`, `0 < r`. -/
noncomputable def branchCBesselC1 (C M r : ℝ) : ℝ := C * Real.besselK 1 (M * r)
theorem branchCBesselC1_def (C M : ℝ) :
    branchCBesselC1 C M = fun r ↦ C * Real.besselK 1 (M * r) := by unfold branchCBesselC1; rfl
@[simp] theorem branchCBesselC1_apply (C M r : ℝ) :
    branchCBesselC1 C M r = C * Real.besselK 1 (M * r) := by unfold branchCBesselC1; rfl

private lemma differentiableAt_deriv_besselK {ν x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (Real.besselK ν)) x :=
  ((((Real.hasDerivAt_besselK (ν - 1) hx).differentiableAt.add
    (Real.hasDerivAt_besselK (ν + 1) hx).differentiableAt).neg).div_const 2).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun _ hy ↦ Real.deriv_besselK_eq_neg_add_div ν hy)

/-- First derivative of `branchCBesselC1 C M` at `0 < r` (`0 < M`). -/
theorem deriv_branchCBesselC1 {C M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    deriv (branchCBesselC1 C M) r = C * M * deriv (Real.besselK 1) (M * r) := by
  rw [branchCBesselC1_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ M * s) M r := by simpa using (hasDerivAt_id r).const_mul M
  exact (((Real.hasDerivAt_besselK 1 (mul_pos hM hr)).differentiableAt.hasDerivAt.comp r
    hlin).const_mul C).deriv.trans (by ring)

/-- Second derivative of `branchCBesselC1 C M` at `0 < r` (`0 < M`). -/
theorem deriv_deriv_branchCBesselC1 {C M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    deriv (deriv (branchCBesselC1 C M)) r =
      C * M ^ 2 * deriv (deriv (Real.besselK 1)) (M * r) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ M * s) M r := by simpa using (hasDerivAt_id r).const_mul M
  exact ((((differentiableAt_deriv_besselK (ν := 1) (mul_pos hM hr)).hasDerivAt.comp r
    hlin).const_mul (C * M)).congr_of_eventuallyEq
      ((eventually_gt_nhds hr).mono fun _ hs ↦ deriv_branchCBesselC1 hM hs)).deriv.trans
      (by ring)

/-- Exact modified Bessel ODE satisfied by `c₁(r) = C K₁(M r)` for all `0 < M`, `0 < r`:
`c₁'' + r⁻¹ c₁' - (M² + r⁻²) c₁ = 0`. -/
theorem branchCBesselC1_ode (C : ℝ) {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    deriv (deriv (branchCBesselC1 C M)) r + r⁻¹ * deriv (branchCBesselC1 C M) r -
      (M ^ 2 + (r ^ 2)⁻¹) * branchCBesselC1 C M r = 0 := by
  rw [deriv_deriv_branchCBesselC1 hM hr, deriv_branchCBesselC1 hM hr, branchCBesselC1_apply]
  have hode := Real.sq_mul_deriv_deriv_besselK_sub 1 (mul_pos hM hr)
  rw [one_pow] at hode
  have hmul := congr_arg (· * (C * (r ^ 2)⁻¹)) hode
  rw [zero_mul] at hmul; convert hmul using 1; field_simp [hr.ne']

/-- Under the repaired spatial dominance condition `0 < M` (`M² = W̃_∞² - Ω_∞²`),
`c₁(r) = C K₁(M r)` solves the exact asymptotic Branch C condensate ODE:
`c₁'' + r⁻¹ c₁' - r⁻² c₁ + (Ω_∞² - W̃_∞²) c₁ = 0`. -/
theorem branchCBesselC1_asymptotic_branchC_ode (C Ω_inf W_inf : ℝ) {M r : ℝ}
    (hM : 0 < M) (hM_sq : M ^ 2 = W_inf ^ 2 - Ω_inf ^ 2) (hr : 0 < r) :
    deriv (deriv (branchCBesselC1 C M)) r + r⁻¹ * deriv (branchCBesselC1 C M) r -
      (r ^ 2)⁻¹ * branchCBesselC1 C M r +
      (Ω_inf ^ 2 - W_inf ^ 2) * branchCBesselC1 C M r = 0 := by
  have h := branchCBesselC1_ode C hM hr; rw [show Ω_inf ^ 2 - W_inf ^ 2 = -(M ^ 2) by linarith]
  linarith

/-- Exponential screening of the Branch C asymptotic condensate `c₁(r) = C K₁(M r)` for `0 < M`:
`exp (M r / 2) * c₁(r) → 0` as `r → ∞`. -/
theorem tendsto_exp_mul_branchCBesselC1_atTop (C : ℝ) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r ↦ Real.exp (M * r / 2) * branchCBesselC1 C M r) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun r : ℝ ↦ |C| * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2) *
      Real.exp (-(M * r / 2))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_id.const_mul_atTop hM).atTop_div_const (by norm_num : (0 : ℝ) < 2)))).const_mul
        (|C| * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 / M)] with r hr
  have hx : 1 ≤ M * r := (div_le_iff₀' hM).mp hr
  have hx0 : 0 < M * r := zero_lt_one.trans_le hx
  have hdiv : (1 : ℝ) ^ 2 / (2 * (M * r)) ≤ 1 / 2 := by
    rw [one_pow]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  rw [branchCBesselC1_apply, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.besselK_pos 1 hx0)]
  calc Real.exp (M * r / 2) * (|C| * Real.besselK 1 (M * r))
      ≤ Real.exp (M * r / 2) *
          (|C| * (Real.sqrt (2 * Real.pi) * Real.exp (-(M * r) + 1 / 2))) := by
        gcongr
        exact (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hx0).trans
          (mul_le_mul (Real.sqrt_le_sqrt (div_le_self (by positivity) hx))
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
    _ = |C| * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2) * Real.exp (-(M * r / 2)) := by
        rw [show -(M * r) + 1 / 2 = 1 / 2 - M * r by ring, Real.exp_sub,
          show Real.exp (-(M * r / 2)) = Real.exp (M * r / 2) / Real.exp (M * r) from by
            rw [← Real.exp_sub]; congr 1; ring]; ring

/-- Vanishing at infinity of `branchCBesselC1 C M` for `0 < M`. -/
theorem tendsto_branchCBesselC1_atTop (C : ℝ) {M : ℝ} (hM : 0 < M) :
    Tendsto (branchCBesselC1 C M) atTop (𝓝 0) := by
  have h1 := tendsto_exp_mul_branchCBesselC1_atTop C hM
  rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))

/-! ### Branch D: Pure magnetic phase (`Ω = 0`) -/

/-- In Branch D (`Ω = 0`, i.e. `K = fun _ ↦ -ω`), the primary Gauss ideal `I_Gauss` holds
identically for arbitrary `Φ, W, c₁, c₂`. -/
theorem helicalGaussIdeal_branchD (ω n k : ℝ) (Φ W c1 c2 : ℝ → ℝ) (r : ℝ) :
    helicalGaussIdeal ω n k (fun _ ↦ -ω) Φ W c1 c2 r := by simp

/-- Under `Ω = 0` (`K = fun _ ↦ -ω`) and symmetric spatial conditions `c₂ = 0`, `Φ = fun _ ↦ n`,
`IsCylYangMillsSolution` is equivalent to the repaired pure magnetic vortex ODEs on `0 < r`:
`W̃'' + r⁻¹ W̃' - c₁² W̃ = 0`, `c₁'' + r⁻¹ c₁' - r⁻² c₁ - W̃² c₁ = 0`. -/
theorem isCylYangMillsSolution_branchD_iff (n k ω : ℝ) {W c1 : ℝ → ℝ}
    (hW1 : ∀ s, 0 < s → DifferentiableAt ℝ W s)
    (hW2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv W) s)
    (hc1_1 : ∀ s, 0 < s → DifferentiableAt ℝ c1 s)
    (hc1_2 : ∀ s, 0 < s → DifferentiableAt ℝ (deriv c1) s) :
    IsCylYangMillsSolution (helicalFluxAnsatz n k ω (fun _ ↦ -ω) (fun _ ↦ n) W c1 0) ↔
      ∀ r > 0,
        (deriv (deriv (helicalWTilde k W)) r + r⁻¹ * deriv (helicalWTilde k W) r -
            c1 r ^ 2 * helicalWTilde k W r = 0) ∧
        (deriv (deriv c1) r + r⁻¹ * deriv c1 r - (r ^ 2)⁻¹ * c1 r -
            helicalWTilde k W r ^ 2 * c1 r = 0) := by
  rw [isCylYangMillsSolution_branchC_iff n k ω (by simp) hW1 hW2 hc1_1 hc1_2]
  have hΩ : helicalOmega ω (fun _ ↦ -ω) = fun _ ↦ 0 := funext fun r ↦ by simp
  simp [hΩ, sub_eq_add_neg, mul_comm]

/-- Exact asymptotic Bessel `K₁(|W̃_∞| r)` solution and exponential screening for Branch D when
`W̃_∞ ≠ 0`. -/
theorem branchDBesselC1_asymptotic_ode (C W_inf : ℝ) (hW : W_inf ≠ 0) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (branchCBesselC1 C |W_inf|)) r + r⁻¹ * deriv (branchCBesselC1 C |W_inf|) r -
      (r ^ 2)⁻¹ * branchCBesselC1 C |W_inf| r - W_inf ^ 2 * branchCBesselC1 C |W_inf| r = 0 := by
  have h := branchCBesselC1_asymptotic_branchC_ode C 0 W_inf (abs_pos.mpr hW)
    (by rw [sq_abs, zero_pow two_ne_zero, sub_zero]) hr
  linarith

/-- Exponential screening of the Branch D asymptotic condensate `c₁(r) = C K₁(|W̃_∞| r)` when
`W̃_∞ ≠ 0`. -/
theorem tendsto_exp_mul_branchDBesselC1_atTop (C W_inf : ℝ) (hW : W_inf ≠ 0) :
    Tendsto (fun r ↦ Real.exp (|W_inf| * r / 2) * branchCBesselC1 C |W_inf| r) atTop (𝓝 0) :=
  tendsto_exp_mul_branchCBesselC1_atTop C (abs_pos.mpr hW)

end Papers.arxiv_2605_06379
