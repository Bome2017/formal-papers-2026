module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Trede, Charlotte Ricarda Doll, Elias
   Weber, Daniel Durstewitz, "Topological Out-of-Domain Generalization in Dynamical Systems
   Reconstruction", arXiv:2606.22969 (v1), https://arxiv.org/abs/2606.22969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_22969.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Benchmark Physical Systems and Parametric Feature Extrapolation Families

This module formalizes Appendix E, the supercritical
pitchfork normal form from Section 4.2 (Fig. 1B), and the parametric feature-extrapolation families
in Appendix F of `arXiv:2606.22969v1`:

1. **Lorenz-63 system**: `lorenz63Field`, baseline Jacobian `lorenz63J0`,
   sparse rank-one parameter-coupling Jacobian `lorenz63J1 = E_{1,0}`, exact spatial Fréchet
   derivative (`hasFDerivAt_lorenz63Field`), equilibrium verification, and nilpotency `J₁² = 0`
   (`lorenz63_equilibrium_and_sparse_J1`).
2. **Planar Selkov glycolysis oscillator**: `selkovField`, equilibrium
   `selkovEq`, exact spatial Fréchet derivative (`hasFDerivAt_selkovField`) witnessing zero
   parameter-coupling Jacobian `J₁ = 0` (`\label{sec:problem-1}` line 179), and decoupled
   asymptotic scaling `‖x*(b)‖_2 = Θ(b¹)` vs. `‖J(x*(b))‖_2 = Θ(b²)` (`m = 1 ≠ 2 = n`,
   `selkov_equilibrium_and_decoupled_scaling`).
3. **Supercritical pitchfork normal form**: `pitchforkField`, positive branch `pitchforkPosEq`,
   exact spatial Fréchet derivative (`hasFDerivAt_pitchforkField`), and decoupled scaling
   `‖x*(p)‖_2 = Θ(p^(1/2))` vs. `‖J(x*(p), p)‖_2 = Θ(p¹)` (`m = 1/2 ≠ 1 = n`,
   `pitchfork_equilibrium_and_decoupled_scaling`).
4. **Candidate feature extrapolation models**: `powerLawFeature`,
   `signedPowerLawFeature`, and `parabolaFeature`, verifying that the margin condition
   `b < p_min - η (p_max - p_min)` guarantees strict positivity `p - b > 0`, injectivity on
   `[p_min, ∞)`, and algebraic `Θ(p^d)` scaling (`powerLawFeature_margin_and_scaling`).

## Main declarations

* `Papers.arxiv_2606_22969.lorenz63Field`, `Papers.arxiv_2606_22969.lorenz63J0`,
  `Papers.arxiv_2606_22969.lorenz63J1`, `Papers.arxiv_2606_22969.hasFDerivAt_lorenz63Field`,
  `Papers.arxiv_2606_22969.lorenz63_equilibrium_and_sparse_J1`
* `Papers.arxiv_2606_22969.selkovField`, `Papers.arxiv_2606_22969.selkovEq`,
  `Papers.arxiv_2606_22969.selkovJacobian`, `Papers.arxiv_2606_22969.hasFDerivAt_selkovField`,
  `Papers.arxiv_2606_22969.selkov_equilibrium_and_decoupled_scaling`
* `Papers.arxiv_2606_22969.pitchforkField`, `Papers.arxiv_2606_22969.pitchforkPosEq`,
  `Papers.arxiv_2606_22969.pitchforkJacobian`,
  `Papers.arxiv_2606_22969.hasFDerivAt_pitchforkField`,
  `Papers.arxiv_2606_22969.pitchfork_equilibrium_and_decoupled_scaling`
* `Papers.arxiv_2606_22969.powerLawFeature`, `Papers.arxiv_2606_22969.signedPowerLawFeature`,
  `Papers.arxiv_2606_22969.parabolaFeature`,
  `Papers.arxiv_2606_22969.powerLawFeature_margin_and_scaling`

## Source correspondence

* `main.tex` (`arXiv:2606.22969v1`):
  * `\label{appx:lorenz}` (lines 474–487): `lorenz63Field`, `hasFDerivAt_lorenz63Field`,
    `lorenz63_equilibrium_and_sparse_J1`.
  * `\label{appx:selkov}` (lines 489–499) and `\label{sec:problem-1}` (line 179): `selkovField`,
    `hasFDerivAt_selkovField`, `selkov_equilibrium_and_decoupled_scaling`, `pitchforkField`,
    `hasFDerivAt_pitchforkField`, `pitchfork_equilibrium_and_decoupled_scaling`.
  * `\label{appx:feature_extrap}` (lines 511–519): `powerLawFeature`, `signedPowerLawFeature`,
    `parabolaFeature`, `powerLawFeature_margin_and_scaling`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_22969

open Asymptotics Filter Function Matrix Set Topology WithLp
open scoped Matrix

/-! ### 1. Lorenz-63 System -/

section Lorenz63

/-- Baseline (`ρ = 0`) vector field of the Lorenz-63 system. -/
def lorenz63F0 (σ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![σ * (x.ofLp 1 - x.ofLp 0), -x.ofLp 0 * x.ofLp 2 - x.ofLp 1,
    x.ofLp 0 * x.ofLp 1 - β * x.ofLp 2]

/-- Rayleigh-parameter coupling direction `(0, x₀, 0)` of Lorenz-63. -/
def lorenz63F1 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![0, x.ofLp 0, 0]

/-- Lorenz-63 ODE vector field in `affineParamField` form with control parameter `ρ`
(`\label{appx:lorenz}`, lines 477–481). -/
def lorenz63Field (σ β ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  affineParamField (lorenz63F0 σ β) lorenz63F1 ρ x

theorem lorenz63Field_def (σ β ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field σ β ρ x = affineParamField (lorenz63F0 σ β) lorenz63F1 ρ x := by
  rfl

/-- Baseline (`ρ = 0`) spatial Jacobian matrix `J₀(x)` of Lorenz-63. -/
def lorenz63J0 (σ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -σ
    | 0, 1 => σ
    | 0, 2 => 0
    | 1, 0 => -x.ofLp 2
    | 1, 1 => -1
    | 1, 2 => -x.ofLp 0
    | 2, 0 => x.ofLp 1
    | 2, 1 => x.ofLp 0
    | 2, 2 => -β

/-- Constant sparse rank-one parameter-coupling Jacobian `J₁ = E_{1,0}` of Lorenz-63. -/
def lorenz63J1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.single (1 : Fin 3) (0 : Fin 3) 1

theorem lorenz63J1_def :
    lorenz63J1 = Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℝ) := by
  rfl

/-- `lorenz63F1` has constant spatial Fréchet derivative `lorenz63J1`. -/
theorem hasFDerivAt_lorenz63F1 (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt lorenz63F1 (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) lorenz63J1) x := by
  have heq : lorenz63F1 = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) lorenz63J1 := by
    ext y i
    fin_cases i <;>
      simp [lorenz63F1, lorenz63J1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [heq]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) lorenz63J1).hasFDerivAt

/-- Exact spatial Fréchet derivative of `lorenz63Field σ β ρ` at `x` equals
`affineParamJacobian (lorenz63J0 σ β) (fun _ ↦ lorenz63J1) ρ x`. -/
theorem hasFDerivAt_lorenz63Field (σ β ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenz63Field σ β ρ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)
        (affineParamJacobian (lorenz63J0 σ β) (fun _ ↦ lorenz63J1) ρ x)) x := by
  have hf0 : HasFDerivAt (lorenz63F0 σ β)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (lorenz63J0 σ β x)) x := by
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap
    let d0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := σ • (p1 - p0)
    let d1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (-p0 x) • p2 + p2 x • (-p0) - p1
    let d2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := p0 x • p1 + p1 x • p0 - β • p2
    have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ σ * (p1 y - p0 y)) d0 x :=
      (p1.hasFDerivAt.sub p0.hasFDerivAt).const_smul σ
    have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -p0 y * p2 y - p1 y) d1 x :=
      ((p0.hasFDerivAt.neg).mul p2.hasFDerivAt).sub p1.hasFDerivAt
    have hc2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ p0 y * p1 y - β * p2 y) d2 x :=
      (p0.hasFDerivAt.mul p1.hasFDerivAt).sub (p2.hasFDerivAt.const_smul β)
    have hpi : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ![σ * (y.ofLp 1 - y.ofLp 0), -y.ofLp 0 * y.ofLp 2 - y.ofLp 1,
            y.ofLp 0 * y.ofLp 1 - β * y.ofLp 2])
        (ContinuousLinearMap.pi fun i : Fin 3 ↦ ![d0, d1, d2] i) x := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hcomp := HasFDerivAt.comp x e.hasFDerivAt hpi
    refine hcomp.congr_fderiv ?_
    ext v i
    fin_cases i <;>
      simp [e, d0, d1, d2, p0, p1, p2, lorenz63J0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;>
      ring
  exact hasFDerivAt_affineParamField ρ hf0 (hasFDerivAt_lorenz63F1 x)

/-- Positive non-origin equilibrium `(√(β(ρ-1)), √(β(ρ-1)), ρ - 1)` of Lorenz-63 for `ρ ≥ 1`
and `β ≥ 0`. -/
def lorenz63PosEq (β ρ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![Real.sqrt (β * (ρ - 1)), Real.sqrt (β * (ρ - 1)), ρ - 1]

/-- Verification that `lorenz63PosEq β ρ` is an equilibrium of `lorenz63Field σ β ρ` when
`0 ≤ β` and `1 ≤ ρ`, and that `lorenz63J1` is nilpotent of index `2` (`J₁² = 0`) with single
nonzero entry `(1, 0)`. -/
theorem lorenz63_equilibrium_and_sparse_J1 {σ β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) :
    lorenz63Field σ β ρ (lorenz63PosEq β ρ) = 0 ∧
      lorenz63J1 (1 : Fin 3) (0 : Fin 3) = 1 ∧
      (∀ i j : Fin 3, (i, j) ≠ ((1 : Fin 3), (0 : Fin 3)) → lorenz63J1 i j = 0) ∧
      lorenz63J1 ^ 2 = 0 := by
  have hsq : Real.sqrt (β * (ρ - 1)) * Real.sqrt (β * (ρ - 1)) = β * (ρ - 1) :=
    Real.mul_self_sqrt (mul_nonneg hβ (sub_nonneg.mpr hρ))
  refine ⟨?_, by simp [lorenz63J1_def], ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [lorenz63Field_def, lorenz63F0, lorenz63F1, lorenz63PosEq]
    · simp [lorenz63Field_def, lorenz63F0, lorenz63F1, lorenz63PosEq]; ring
    · change (lorenz63Field σ β ρ (lorenz63PosEq β ρ)).ofLp 2 = 0
      simp [lorenz63Field_def, lorenz63F0, lorenz63F1, lorenz63PosEq, hsq]
  · intro i j hij
    rw [lorenz63J1_def, Matrix.single_apply]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro hi hj
    exact hij (Prod.ext hi.symm hj.symm)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, lorenz63J1_def, Matrix.mul_apply, Fin.sum_univ_three]

end Lorenz63

/-! ### 2. Planar Selkov Glycolysis Oscillator -/

section Selkov

/-- Baseline (`b = 0`) vector field of the planar Selkov glycolysis oscillator
(`\label{appx:selkov}`, lines 492–495). -/
def selkovF0 (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![-x.ofLp 0 + a * x.ofLp 1 + x.ofLp 0 ^ 2 * x.ofLp 1,
    -a * x.ofLp 1 - x.ofLp 0 ^ 2 * x.ofLp 1]

/-- Constant inflow parameter direction `(0, 1)` of the Selkov model. -/
def selkovF1 (_x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![0, 1]

/-- Selkov vector field in `affineParamField` form with control parameter `b`
(`\label{appx:selkov}`, lines 492–495). -/
def selkovField (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  affineParamField (selkovF0 a) selkovF1 b x

theorem selkovField_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    selkovField a b x = affineParamField (selkovF0 a) selkovF1 b x := by
  rfl

/-- Unique equilibrium `(b, b / (a + b²))` of the Selkov oscillator for `a > 0`. -/
def selkovEq (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![b, b / (a + b ^ 2)]

/-- Jacobian matrix of `selkovField a b` at state `x`; note `∂J/∂b = 0` (`J₁ = 0`,
`\label{sec:problem-1}` line 179). -/
def selkovJacobian (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1 + 2 * x.ofLp 0 * x.ofLp 1
    | 0, 1 => a + x.ofLp 0 ^ 2
    | 1, 0 => -2 * x.ofLp 0 * x.ofLp 1
    | 1, 1 => -(a + x.ofLp 0 ^ 2)

/-- Exact spatial Fréchet derivative of `selkovField a b` at `x`, witnessing that the inflow
parameter `b` enters with identically zero parameter-coupling Jacobian `J₁ = 0`
(`\label{sec:problem-1}`, line 179). -/
theorem hasFDerivAt_selkovField (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (selkovField a b)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (affineParamJacobian (selkovJacobian a) (fun _ ↦ 0) b x)) x := by
  have hf0 : HasFDerivAt (selkovF0 a)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (selkovJacobian a x)) x := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap
    have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y ^ 2)
        ((2 • p0 x ^ (2 - 1)) • p0) x :=
      p0.hasFDerivAt.pow 2
    have hprod := hsq0.mul p1.hasFDerivAt
    have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -p0 y + a * p1 y + p0 y ^ 2 * p1 y)
        (-p0 + a • p1 + ((p0 x ^ 2) • p1 + p1 x • ((2 • p0 x ^ (2 - 1)) • p0))) x :=
      ((p0.hasFDerivAt.neg).add (p1.hasFDerivAt.const_smul a)).add hprod
    have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -a * p1 y - p0 y ^ 2 * p1 y)
        ((-a) • p1 - ((p0 x ^ 2) • p1 + p1 x • ((2 • p0 x ^ (2 - 1)) • p0))) x :=
      (p1.hasFDerivAt.const_smul (-a)).sub hprod
    have hpi : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ![-y.ofLp 0 + a * y.ofLp 1 + y.ofLp 0 ^ 2 * y.ofLp 1,
            -a * y.ofLp 1 - y.ofLp 0 ^ 2 * y.ofLp 1])
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          ![-p0 + a • p1 + ((p0 x ^ 2) • p1 + p1 x • ((2 • p0 x ^ (2 - 1)) • p0)),
            (-a) • p1 - ((p0 x ^ 2) • p1 + p1 x • ((2 • p0 x ^ (2 - 1)) • p0))] i) x := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact hc0
      · exact hc1
    have hcomp := HasFDerivAt.comp x e.hasFDerivAt hpi
    refine hcomp.congr_fderiv ?_
    ext v i
    fin_cases i <;>
      simp [e, p0, p1, selkovJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hf1 : HasFDerivAt selkovF1
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ)) x := by
    have hc : HasFDerivAt selkovF1
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x :=
      hasFDerivAt_const (toLp 2 ![0, (1 : ℝ)]) x
    exact hc.congr_fderiv (map_zero (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2))).symm
  exact hasFDerivAt_affineParamField b hf0 hf1

open scoped Matrix.Norms.Frobenius in
private lemma l2_opNorm_fin2_le_two_mul_of_abs_le (M : Matrix (Fin 2) (Fin 2) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j : Fin 2, |M i j| ≤ B) :
    @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M ≤ 2 * B := by
  have hfrob : ‖M‖ ≤ 2 * B := by
    refine (sq_le_sq₀ (norm_nonneg M) (by positivity)).mp ?_
    have hsq : ‖M‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    rw [hsq]
    calc
      ∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2
          ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, B ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using hM i j)
      _ = (2 * B) ^ 2 := by simp; ring
  exact (Matrix.l2_opNorm_le_frobeniusNorm M).trans hfrob

open scoped Matrix.Norms.L2Operator in
/-- Equilibrium verification and decoupled scaling `‖x*(b)‖_2 = Θ(b¹)` vs.
`‖J(x*(b))‖_2 = Θ(b²)` (`m = 1 ≠ 2 = n`) for the Selkov system. -/
theorem selkov_equilibrium_and_decoupled_scaling {a : ℝ} (ha : 0 < a) :
    (∀ b : ℝ, selkovField a b (selkovEq a b) = 0) ∧
      (fun b : ℝ ↦ ‖selkovEq a b‖) =Θ[atTop] (fun b : ℝ ↦ b ^ (1 : ℝ)) ∧
      (fun b : ℝ ↦ ‖selkovJacobian a (selkovEq a b)‖) =Θ[atTop] (fun b : ℝ ↦ b ^ (2 : ℝ)) := by
  refine ⟨fun b ↦ ?_, ⟨isBigO_iff.mpr ⟨Real.sqrt 2, ?_⟩, isBigO_iff.mpr ⟨1, ?_⟩⟩,
    ⟨isBigO_iff.mpr ⟨2 * (a + 3), ?_⟩, isBigO_iff.mpr ⟨1, ?_⟩⟩⟩
  · have hpos : 0 < a + b ^ 2 := add_pos_of_pos_of_nonneg ha (sq_nonneg b)
    ext i
    fin_cases i
    · change (selkovField a b (selkovEq a b)).ofLp 0 = 0
      simp only [selkovField_def, affineParamField_apply, selkovF0, selkovF1, selkovEq,
        PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp [hpos.ne']
      ring
    · change (selkovField a b (selkovEq a b)).ofLp 1 = 0
      simp only [selkovField_def, affineParamField_apply, selkovF0, selkovF1, selkovEq,
        PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp [hpos.ne']
      ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    have hb0 : 0 ≤ b := zero_le_one.trans hb
    have hpos : 0 < a + b ^ 2 := add_pos_of_pos_of_nonneg ha (sq_nonneg b)
    rw [norm_norm, Real.rpow_one, Real.norm_of_nonneg hb0]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb0)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt zero_le_two]
    simp only [selkovEq, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have hfrac : (b / (a + b ^ 2)) ^ 2 ≤ b ^ 2 := by
      have h1 : 1 ≤ a + b ^ 2 := by nlinarith
      have hle : b / (a + b ^ 2) ≤ b := div_le_self hb0 h1
      exact (sq_le_sq₀ (div_nonneg hb0 hpos.le) hb0).mpr hle
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    have hb0 : 0 ≤ b := zero_le_one.trans hb
    rw [Real.rpow_one, Real.norm_of_nonneg hb0, norm_norm, one_mul]
    have h0 := PiLp.norm_apply_le (selkovEq a b) 0
    simpa [selkovEq, abs_of_nonneg hb0] using h0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    have hpos : 0 < a + b ^ 2 := add_pos_of_pos_of_nonneg ha (sq_nonneg b)
    have hc_nonneg : 0 ≤ (a + 3) * b ^ 2 := by positivity
    rw [norm_norm, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg b)]
    set J := selkovJacobian a (selkovEq a b)
    have hentry : ∀ i j : Fin 2, |J i j| ≤ (a + 3) * b ^ 2 := by
      have hxy : 0 ≤ 2 * b * (b / (a + b ^ 2)) ∧ 2 * b * (b / (a + b ^ 2)) ≤ 2 := by
        refine ⟨by positivity, ?_⟩
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
      intro i j
      fin_cases i <;> fin_cases j
      · change |-1 + 2 * b * (b / (a + b ^ 2))| ≤ (a + 3) * b ^ 2
        rw [abs_le]; constructor <;> nlinarith
      · change |a + b ^ 2| ≤ (a + 3) * b ^ 2
        have hb2 : 1 ≤ b ^ 2 := by nlinarith
        rw [abs_of_nonneg hpos.le]; nlinarith
      · change |-2 * b * (b / (a + b ^ 2))| ≤ (a + 3) * b ^ 2
        rw [abs_le]; constructor <;> nlinarith
      · change |-(a + b ^ 2)| ≤ (a + 3) * b ^ 2
        have hb2 : 1 ≤ b ^ 2 := by nlinarith
        rw [abs_neg, abs_of_nonneg hpos.le]; nlinarith
    simpa only [mul_assoc] using l2_opNorm_fin2_le_two_mul_of_abs_le J hc_nonneg hentry
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b _
    have hpos : 0 ≤ a + b ^ 2 := add_nonneg ha.le (sq_nonneg b)
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg b), norm_norm, one_mul]
    have h01 := Matrix.norm_apply_le_l2_opNorm (selkovJacobian a (selkovEq a b)) 0 1
    have hval : (selkovJacobian a (selkovEq a b)) 0 1 = a + b ^ 2 := by
      simp [selkovJacobian, selkovEq]
    rw [hval, Real.norm_eq_abs, abs_of_nonneg hpos] at h01
    linarith

end Selkov

/-! ### 3. Supercritical Pitchfork Normal Form -/

section Pitchfork

/-- 1D supercritical pitchfork normal form `ẋ = -x³ + p x` (`f₀(x) = -x³`, `f₁(x) = x`)
exhibiting decoupled scaling `‖x*(p)‖ = √p = Θ(p^(1/2))` and `‖J(x*(p), p)‖ = 2p = Θ(p¹)`
(`m = 1/2 ≠ 1 = n`, Fig. 1B). -/
def pitchforkField (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  affineParamField (fun z ↦ toLp 2 fun _ ↦ -(z.ofLp 0) ^ 3) (fun z ↦ z) p x

/-- Positive equilibrium `x*(p) = √p` of `pitchforkField p` for `p ≥ 0`. -/
def pitchforkPosEq (p : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  toLp 2 fun _ ↦ Real.sqrt p

/-- Local Jacobian matrix `[-3 x₀² + p]` of `pitchforkField p` at `x`. -/
def pitchforkJacobian (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -3 * (x.ofLp 0) ^ 2 + p

/-- Exact spatial Fréchet derivative of `pitchforkField p` at `x`. -/
theorem hasFDerivAt_pitchforkField (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (pitchforkField p)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (pitchforkJacobian p x)) x := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toContinuousLinearMap
  have hcube : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(p0 y ^ 3))
      (-((3 • p0 x ^ (3 - 1)) • p0)) x :=
    (p0.hasFDerivAt.pow 3).neg
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ -(y.ofLp 0) ^ 3)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ -((3 • p0 x ^ (3 - 1)) • p0)) x :=
    hasFDerivAt_pi.mpr fun _ ↦ hcube
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ toLp 2 fun _ ↦ -(y.ofLp 0) ^ 3)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (Matrix.of fun _ _ ↦ -3 * (x.ofLp 0) ^ 2)) x :=
    (HasFDerivAt.comp x e.hasFDerivAt hpi).congr_fderiv (by
      ext v i
      fin_cases i
      simp [e, p0, Matrix.mulVec, dotProduct])
  have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)) x :=
    (hasFDerivAt_id x).congr_fderiv (map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1))).symm
  have hmat :
      affineParamJacobian (fun z : EuclideanSpace ℝ (Fin 1) ↦
          Matrix.of fun _ _ : Fin 1 ↦ -3 * (z.ofLp 0) ^ 2)
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) p x =
        pitchforkJacobian p x := by
    ext i j
    fin_cases i; fin_cases j
    simp [pitchforkJacobian]
  rw [← hmat]
  exact hasFDerivAt_affineParamField p hf0 hf1

open scoped Matrix.Norms.L2Operator in
/-- Equilibrium verification and decoupled scaling `‖x*(p)‖_2 = Θ(p^(1/2))` vs.
`‖J(x*(p), p)‖_2 = Θ(p¹)` (`m = 1/2 ≠ 1 = n`) for `pitchforkField`. -/
theorem pitchfork_equilibrium_and_decoupled_scaling :
    (∀ p : ℝ, 0 ≤ p → pitchforkField p (pitchforkPosEq p) = 0) ∧
      (fun p : ℝ ↦ ‖pitchforkPosEq p‖) =Θ[atTop] (fun p : ℝ ↦ p ^ (1 / 2 : ℝ)) ∧
      (fun p : ℝ ↦ ‖pitchforkJacobian p (pitchforkPosEq p)‖) =Θ[atTop]
        (fun p : ℝ ↦ p ^ (1 : ℝ)) := by
  have hnorm_eq : ∀ p : ℝ, 0 ≤ p → ‖pitchforkPosEq p‖ = p ^ (1 / 2 : ℝ) := by
    intro p hp
    have hsq : ‖pitchforkPosEq p‖ ^ 2 = (Real.sqrt p) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [pitchforkPosEq]
    have heq : ‖pitchforkPosEq p‖ = Real.sqrt p :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg p)).mp hsq
    rw [heq, Real.sqrt_eq_rpow]
  have hJ_eq : ∀ p : ℝ, 0 ≤ p → ‖pitchforkJacobian p (pitchforkPosEq p)‖ = 2 * p := by
    intro p hp
    have hmat :
        pitchforkJacobian p (pitchforkPosEq p) = (-2 * p) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [pitchforkJacobian, pitchforkPosEq, Real.sq_sqrt hp]
      ring
    rw [hmat, Matrix.l2_opNorm_smul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    simp only [pitchforkField, affineParamField_apply, pitchforkPosEq, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have h3 : (Real.sqrt p) ^ 3 = p * Real.sqrt p := by
      rw [pow_succ', Real.sq_sqrt hp, mul_comm]
    linarith
  · refine Filter.EventuallyEq.isTheta ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
    exact hnorm_eq p hp
  · refine ⟨isBigO_iff.mpr ⟨2, ?_⟩, isBigO_iff.mpr ⟨1, ?_⟩⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      rw [norm_norm, Real.rpow_one, Real.norm_of_nonneg hp, hJ_eq p hp]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      rw [Real.rpow_one, Real.norm_of_nonneg hp, norm_norm, hJ_eq p hp]
      linarith

end Pitchfork

/-! ### 4. Candidate Parametric Feature Extrapolation Models -/

section FeatureExtrapolationModels

/-- Power-law feature extrapolation model `l_PL(p) = a * (p - b)^d + c`
(`\label{appx:feature_extrap}`, line 514). -/
def powerLawFeature (a b c d p : ℝ) : ℝ :=
  a * (p - b) ^ d + c

/-- Signed power-law feature extrapolation model `l_SPL(p) = a * sign(p - b) * |p - b|^d + c`
(`\label{appx:feature_extrap}`, line 515). -/
def signedPowerLawFeature (a b c d p : ℝ) : ℝ :=
  a * (SignType.sign (p - b) : ℝ) * |p - b| ^ d + c

/-- Parabolic feature extrapolation model `l_Parab(p) = a * (p - b)^2 + c`
(`\label{appx:feature_extrap}`, line 516). -/
def parabolaFeature (a b c p : ℝ) : ℝ :=
  a * (p - b) ^ 2 + c

/-- Under the margin condition `b < p_min - η * (p_max - p_min)` with `p_min < p_max`, `η > 0`,
`a ≠ 0`, and `d > 0` (`\label{appx:feature_extrap}`, lines 514–519):
1. Every point `p ≥ p_min` satisfies `p - b > 0` (avoiding the branch point `p = b`).
2. `powerLawFeature a b c d` is injective on `[p_min, ∞)` and agrees with
   `signedPowerLawFeature a b c d` on `[p_min, ∞)`.
3. `|powerLawFeature a b c d p| = Θ(p^d)` as `p → ∞`. -/
theorem powerLawFeature_margin_and_scaling {a b c d pMin pMax η : ℝ} (ha : a ≠ 0) (hd : 0 < d)
    (hp : pMin < pMax) (hη : 0 < η) (hmargin : b < pMin - η * (pMax - pMin)) :
    (∀ p ≥ pMin, 0 < p - b) ∧
      InjOn (powerLawFeature a b c d) (Ici pMin) ∧
      EqOn (powerLawFeature a b c d) (signedPowerLawFeature a b c d) (Ici pMin) ∧
      (fun p : ℝ ↦ |powerLawFeature a b c d p|) =Θ[atTop] (fun p : ℝ ↦ p ^ d) := by
  have hpos_domain : ∀ p ≥ pMin, 0 < p - b := by
    intro p hp_ge
    have hgap : 0 < η * (pMax - pMin) := mul_pos hη (sub_pos.mpr hp)
    linarith
  refine ⟨hpos_domain, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hpos_domain p₁ hp₁
    have h2 := hpos_domain p₂ hp₂
    have hpow_eq : (p₁ - b) ^ d = (p₂ - b) ^ d :=
      mul_left_cancel₀ ha (add_right_cancel heq)
    have hsub_eq : p₁ - b = p₂ - b := by
      rw [← Real.rpow_rpow_inv h1.le hd.ne', hpow_eq, Real.rpow_rpow_inv h2.le hd.ne']
    linarith
  · intro p hp_ge
    have hpos := hpos_domain p hp_ge
    simp [powerLawFeature, signedPowerLawFeature, sign_pos hpos, abs_of_pos hpos]
  · have hlim_ratio : Tendsto (fun p : ℝ ↦ (p - b) / p) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun p : ℝ ↦ 1 - b / p) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp0
      rw [sub_div, div_self hp0.ne']
    have hlim_pow : Tendsto (fun p : ℝ ↦ ((p - b) / p) ^ d) atTop (𝓝 1) := by
      have hcomp :=
        (Real.continuousAt_rpow_const 1 d (Or.inl one_ne_zero)).tendsto.comp hlim_ratio
      simpa [Function.comp_def] using hcomp
    have hlim_c : Tendsto (fun p : ℝ ↦ c / p ^ d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hd)
    have hlim_total :
        Tendsto (fun p : ℝ ↦ |powerLawFeature a b c d p| / p ^ d) atTop (𝓝 |a|) := by
      have hcomb :
          Tendsto (fun p : ℝ ↦ |a * ((p - b) / p) ^ d + c / p ^ d|) atTop (𝓝 |a * 1 + 0|) :=
        continuous_abs.continuousAt.tendsto.comp
          ((hlim_pow.const_mul a).add hlim_c)
      rw [mul_one, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (max pMin 1)] with p hp_gt
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hp_gt.le)
      have hpb : 0 < p - b := hpos_domain p (le_of_max_le_left hp_gt.le)
      have hpd : 0 < p ^ d := Real.rpow_pos_of_pos hp0 d
      rw [Real.div_rpow hpb.le hp0.le, powerLawFeature]
      have hinner : a * ((p - b) ^ d / p ^ d) + c / p ^ d = (a * (p - b) ^ d + c) / p ^ d := by
        ring
      rw [hinner, abs_div, abs_of_pos hpd]
    refine ⟨isBigO_iff.mpr ⟨|a| + 1, ?_⟩, isBigO_iff.mpr ⟨2 / |a|, ?_⟩⟩
    · have hev := (tendsto_order.mp hlim_total).2 (|a| + 1) (by linarith [abs_nonneg a])
      filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with p hlt hp0
      have hpd : 0 < p ^ d := Real.rpow_pos_of_pos hp0 d
      rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg hpd.le]
      exact ((div_lt_iff₀ hpd).mp hlt).le
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      have hev := (tendsto_order.mp hlim_total).1 (|a| / 2) (half_lt_self ha_pos)
      filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with p hgt hp0
      have hpd : 0 < p ^ d := Real.rpow_pos_of_pos hp0 d
      rw [Real.norm_of_nonneg hpd.le, Real.norm_eq_abs, abs_abs]
      have hle : |a| / 2 * p ^ d ≤ |powerLawFeature a b c d p| :=
        ((lt_div_iff₀ hpd).mp hgt).le
      calc
        p ^ d = (2 / |a|) * (|a| / 2 * p ^ d) := by field_simp [ha_pos.ne']
        _ ≤ (2 / |a|) * |powerLawFeature a b c d p| :=
          mul_le_mul_of_nonneg_left hle (by positivity)

end FeatureExtrapolationModels

end Papers.arxiv_2606_22969
