module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Hernández, "Completeness of the
   Klein-Gordon oscillator eigenfunctions via Hermite and Laguerre polynomials",
   arXiv:2605.21791 (v1), https://arxiv.org/abs/2605.21791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2605_21791.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2605_21791.OneDim
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Formalization Notes: Witnesses and Sharp Repaired Statements

Formalizes the sign/operator-ordering and energy-spectrum discrepancies between the factored
eigenproblems/quantization conditions and the expanded equations/spectra reported in
`iopjournal-template.tex` (`arXiv:2605.21791v1`), together with
genuine-carrier counterexamples and sharp repaired statements under standard Lean axioms.

## Main declarations

* **1D operator ordering**: `mom1DOp`, `kgoLeftFactor1D`, `kgoRightFactor1D`, `kgoFactoredOp1D`,
  `kgoReversedFactoredOp1D`, `kgoFactoredOp1D_eq`, `kgoReversedFactoredOp1D_eq`,
  `kgoFactoredOp1D_ne_paperExpanded_groundState`.
* **1D energy spectrum**: `harmonicForm1D_iff_energySq1D`, `paperEnergySq1D_sub_energySq1D`,
  `paperEnergySq1D_ne_energySq1D`, `paperEnergySq1D_fails_harmonicForm1D`,
  `introEnergySq1D_ne_energySq1D`, `kgoEigenfun1D_solves_repaired_not_paperEnergy`,
  `kgoEigenfun1D_groundState_not_paperEnergy_at_zero`.
* **3D operator ordering**: `mom3DOp`, `kgoLeftFactor3D`, `kgoRightFactor3D`, `kgoFactoredOp3D`,
  `kgoReversedFactoredOp3D`, `kgoFactoredOp3D_eq`, `kgoReversedFactoredOp3D_eq`,
  `laplacian_kgoEigenfun3D_groundState`, `kgoFactoredOp3D_ne_paperExpanded_gaussian`,
  `kgoFactoredOp3D_ne_paperExpanded_groundState`.
* **3D energy spectrum**: `quantization3D_iff_energySq3D`, `paperEnergySq3D_sub_energySq3D`,
  `paperEnergySq3D_ne_energySq3D`, `paperEnergySq3D_quantization_val`,
  `paperEnergySq3D_fails_quantization3D`.
-/

public section

noncomputable section

open MeasureTheory Metric Polynomial
open scoped Real Topology InnerProductSpace Laplacian

namespace Papers.arxiv_2605_21791

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. 1D Operator-Ordering Discrepancy -/

/-- One-dimensional momentum operator `p_x = -i d/dx` acting on `ψ : ℝ → ℂ`. -/
def mom1DOp (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -Complex.I * deriv ψ x

/-- Definitional unfolding of `mom1DOp`. -/
theorem mom1DOp_def (ψ : ℝ → ℂ) (x : ℝ) :
    mom1DOp ψ x = -Complex.I * deriv ψ x := by
  unfold mom1DOp
  rfl

/-- Left 1D KGO minimal-coupling factor `(p_x - i m ω x) ψ`. -/
def kgoLeftFactor1D (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  mom1DOp ψ x - Complex.I * ((m * ω : ℝ) : ℂ) * (x : ℂ) * ψ x

/-- Definitional unfolding of `kgoLeftFactor1D`. -/
theorem kgoLeftFactor1D_def (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    kgoLeftFactor1D m ω ψ x =
      mom1DOp ψ x - Complex.I * ((m * ω : ℝ) : ℂ) * (x : ℂ) * ψ x := by
  unfold kgoLeftFactor1D
  rfl

/-- Right 1D KGO minimal-coupling factor `(p_x + i m ω x) ψ`. -/
def kgoRightFactor1D (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  mom1DOp ψ x + Complex.I * ((m * ω : ℝ) : ℂ) * (x : ℂ) * ψ x

/-- Definitional unfolding of `kgoRightFactor1D`. -/
theorem kgoRightFactor1D_def (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    kgoRightFactor1D m ω ψ x =
      mom1DOp ψ x + Complex.I * ((m * ω : ℝ) : ℂ) * (x : ℂ) * ψ x := by
  unfold kgoRightFactor1D
  rfl

/-- Paper-stated 1D factored KGO operator `[(p_x - i m ω x)(p_x + i m ω x) + m^2] ψ`. -/
def kgoFactoredOp1D (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  kgoLeftFactor1D m ω (kgoRightFactor1D m ω ψ) x + ((m ^ 2 : ℝ) : ℂ) * ψ x

/-- Definitional unfolding of `kgoFactoredOp1D`. -/
theorem kgoFactoredOp1D_def (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    kgoFactoredOp1D m ω ψ x =
      kgoLeftFactor1D m ω (kgoRightFactor1D m ω ψ) x + ((m ^ 2 : ℝ) : ℂ) * ψ x := by
  unfold kgoFactoredOp1D
  rfl

/-- Reverse-ordered 1D factored KGO operator `[(p_x + i m ω x)(p_x - i m ω x) + m^2] ψ`. -/
def kgoReversedFactoredOp1D (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  kgoRightFactor1D m ω (kgoLeftFactor1D m ω ψ) x + ((m ^ 2 : ℝ) : ℂ) * ψ x

/-- Definitional unfolding of `kgoReversedFactoredOp1D`. -/
theorem kgoReversedFactoredOp1D_def (m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    kgoReversedFactoredOp1D m ω ψ x =
      kgoRightFactor1D m ω (kgoLeftFactor1D m ω ψ) x + ((m ^ 2 : ℝ) : ℂ) * ψ x := by
  unfold kgoReversedFactoredOp1D
  rfl

private lemma factored1D_expansion_aux (a : ℝ) {ψ : ℝ → ℂ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    let R : ℝ → ℂ := fun y ↦
      -Complex.I * deriv ψ y + Complex.I * (a : ℂ) * (y : ℂ) * ψ y;
    -Complex.I * deriv R x - Complex.I * (a : ℂ) * (x : ℂ) * R x =
      -deriv (deriv ψ) x + ((a ^ 2 * x ^ 2 + a : ℝ) : ℂ) * ψ x := by
  intro R
  have hψd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y :=
    (hψ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hψ' : DifferentiableAt ℝ (deriv ψ) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hderivR : deriv R x =
      -Complex.I * deriv (deriv ψ) x + Complex.I * (a : ℂ) * ψ x +
        Complex.I * (a : ℂ) * (x : ℂ) * deriv ψ x := by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
      Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ψ y)
        (1 * ψ x + (x : ℂ) * deriv ψ x) x :=
      hid.mul hψd.self_of_nhds.hasDerivAt
    have hterm1 : HasDerivAt (fun y : ℝ ↦ -Complex.I * deriv ψ y)
        (-Complex.I * deriv (deriv ψ) x) x :=
      hψ'.hasDerivAt.const_mul (-Complex.I)
    have hterm2 : HasDerivAt (fun y : ℝ ↦ Complex.I * (a : ℂ) * ((y : ℂ) * ψ y))
        (Complex.I * (a : ℂ) * (1 * ψ x + (x : ℂ) * deriv ψ x)) x :=
      hmul.const_mul (Complex.I * (a : ℂ))
    have hsum : HasDerivAt R
        (-Complex.I * deriv (deriv ψ) x +
          Complex.I * (a : ℂ) * (1 * ψ x + (x : ℂ) * deriv ψ x)) x := by
      refine (hterm1.add hterm2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [R, Pi.add_apply]
      ring
    rw [hsum.deriv]
    ring
  dsimp only [R]
  rw [hderivR]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (deriv (deriv ψ) x -
      ((a : ℂ) ^ 2 * (x : ℂ) ^ 2 + (a : ℂ)) * ψ x) * hI2

/-- Expanding the paper's 1D factored operator `[(p_x - i m ω x)(p_x + i m ω x) + m^2]` on any
`C²` function yields `-d^2/dx^2 + m^2 ω^2 x^2 + m ω` (with `+ m ω`, not `- m ω`). -/
theorem kgoFactoredOp1D_eq {m ω : ℝ} {ψ : ℝ → ℂ} {x : ℝ} (hψ : ContDiffAt ℝ 2 ψ x) :
    kgoFactoredOp1D m ω ψ x - ((m ^ 2 : ℝ) : ℂ) * ψ x =
      -deriv (deriv ψ) x + ((m ^ 2 * ω ^ 2 * x ^ 2 + m * ω : ℝ) : ℂ) * ψ x := by
  rw [kgoFactoredOp1D_def, kgoLeftFactor1D_def, mom1DOp_def]
  have hR : kgoRightFactor1D m ω ψ =
      fun y ↦ -Complex.I * deriv ψ y + Complex.I * ((m * ω : ℝ) : ℂ) * (y : ℂ) * ψ y := by
    funext y
    rw [kgoRightFactor1D_def, mom1DOp_def]
  rw [hR, factored1D_expansion_aux (m * ω) hψ]
  ring_nf

/-- Expanding the reverse-ordered 1D factored operator `[(p_x + i m ω x)(p_x - i m ω x) + m^2]`
on any `C²` function yields `-d^2/dx^2 + m^2 ω^2 x^2 - m ω`. -/
theorem kgoReversedFactoredOp1D_eq {m ω : ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    kgoReversedFactoredOp1D m ω ψ x - ((m ^ 2 : ℝ) : ℂ) * ψ x =
      -deriv (deriv ψ) x + ((m ^ 2 * ω ^ 2 * x ^ 2 - m * ω : ℝ) : ℂ) * ψ x := by
  rw [kgoReversedFactoredOp1D_def, add_sub_cancel_right]
  have hL : kgoLeftFactor1D m ω ψ =
      fun y ↦ -Complex.I * deriv ψ y + Complex.I * ((-(m * ω) : ℝ) : ℂ) * (y : ℂ) * ψ y := by
    funext y
    rw [kgoLeftFactor1D_def, mom1DOp_def]
    push_cast
    ring
  have hsub : kgoRightFactor1D m ω (kgoLeftFactor1D m ω ψ) x =
      -Complex.I * deriv (fun y ↦ -Complex.I * deriv ψ y +
          Complex.I * ((-(m * ω) : ℝ) : ℂ) * (y : ℂ) * ψ y) x -
        Complex.I * ((-(m * ω) : ℝ) : ℂ) * (x : ℂ) *
          (-Complex.I * deriv ψ x + Complex.I * ((-(m * ω) : ℝ) : ℂ) * (x : ℂ) * ψ x) := by
    rw [kgoRightFactor1D_def, mom1DOp_def, hL]
    push_cast
    ring
  rw [hsub, factored1D_expansion_aux (-(m * ω)) hψ]
  push_cast
  ring

/-- Every complexified 1D eigenfunction `x ↦ (kgoEigenfun1D m ω n x : ℂ)` is smooth. -/
theorem contDiff_kgoEigenfun1D_complex (m ω : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ (kgoEigenfun1D m ω n x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_kgoEigenfun1D m ω n)

/-- Every 1D eigenfunction `kgoEigenfun1D m ω n` is nonvanishing at some point of `ℝ`. -/
theorem exists_kgoEigenfun1D_ne_zero {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    ∃ x : ℝ, kgoEigenfun1D m ω n x ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hint := integral_kgoEigenfun1D_mul hm hω n n
  simp [hzero] at hint

/-- Strict positivity of the 1D ground state at the origin: `0 < kgoEigenfun1D m ω 0 0`. -/
theorem kgoEigenfun1D_zero_pos {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    0 < kgoEigenfun1D m ω 0 0 := by
  rw [kgoEigenfun1D_eq_sqrt_mul_hermiteFunction, mul_zero, TauCeti.hermiteFunction_zero]
  have hlam : 0 < lambda m ω := lambda_pos hm hω
  positivity

/-- Concrete 1D operator-ordering counterexample on the smooth `L²` ground state
`\psi_0(x) = kgoEigenfun1D m ω 0 x` at `x = 0`: `[(p_x - i m ω x)(p_x + i m ω x) + m^2] \psi_0`
differs from `[-d^2/dx^2 + m^2 ω^2 x^2 - m ω + m^2] \psi_0` at `x = 0`. -/
theorem kgoFactoredOp1D_ne_paperExpanded_groundState {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    let ψ : ℝ → ℂ := fun x ↦ (kgoEigenfun1D m ω 0 x : ℂ)
    ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧ ψ 0 ≠ 0 ∧
      kgoFactoredOp1D m ω ψ 0 - ((m ^ 2 : ℝ) : ℂ) * ψ 0 ≠
        -deriv (deriv ψ) 0 + ((m ^ 2 * ω ^ 2 * 0 ^ 2 - m * ω : ℝ) : ℂ) * ψ 0 := by
  intro ψ
  have hcd : ContDiff ℝ 2 ψ := (contDiff_kgoEigenfun1D_complex m ω 0).of_le (by norm_num)
  have hmem : MemLp ψ 2 volume := by
    simpa [ψ] using memLp_kgoEigenfun1D ℂ hm hω 0
  have h0 : ψ 0 ≠ 0 := by
    simp [ψ, (kgoEigenfun1D_zero_pos hm hω).ne']
  refine ⟨hcd, hmem, h0, ?_⟩
  rw [kgoFactoredOp1D_eq hcd.contDiffAt]
  intro heq
  have hdiff : ((2 * m * ω : ℝ) : ℂ) * ψ 0 = 0 := by
    have hsub := congrArg (fun z : ℂ ↦
      z - (-deriv (deriv ψ) 0 + ((m ^ 2 * ω ^ 2 * 0 ^ 2 - m * ω : ℝ) : ℂ) * ψ 0)) heq
    simp only [sub_self] at hsub
    convert hsub using 1
    push_cast
    ring
  rcases mul_eq_zero.mp hdiff with hcoeff | hpsi
  · have hmω : (2 * m * ω : ℝ) = 0 := by exact_mod_cast hcoeff
    linarith [mul_pos (mul_pos zero_lt_two hm) hω]
  · exact h0 hpsi

/-! ### 2. 1D Energy-Spectrum Discrepancy -/

/-- Exact equivalence between the dimensionless harmonic-oscillator condition
`\eqref{eq:harmonic-form}` and `energySq1D m ω n`. -/
theorem harmonicForm1D_iff_energySq1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (E_sq : ℝ) :
    (E_sq - m ^ 2) / (m * ω) = 2 * (n : ℝ) ↔ E_sq = energySq1D m ω n := by
  have hmω : m * ω ≠ 0 := (mul_pos hm hω).ne'
  rw [energySq1D_def, div_eq_iff hmω]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-- Exact shift between `paperEnergySq1D` and `energySq1D`: `m * ω`. -/
theorem paperEnergySq1D_sub_energySq1D (m ω : ℝ) (n : ℕ) :
    paperEnergySq1D m ω n - energySq1D m ω n = m * ω := by
  rw [paperEnergySq1D_def, energySq1D_def]
  ring

/-- `paperEnergySq1D` never equals `energySq1D` when `0 < m` and `0 < ω`. -/
theorem paperEnergySq1D_ne_energySq1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    paperEnergySq1D m ω n ≠ energySq1D m ω n := by
  intro h
  have hsub := paperEnergySq1D_sub_energySq1D m ω n
  rw [h, sub_self] at hsub
  exact (mul_pos hm hω).ne hsub

/-- `paperEnergySq1D` fails the harmonic-oscillator quantization condition
`\eqref{eq:harmonic-form}`. -/
theorem paperEnergySq1D_fails_harmonicForm1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    (paperEnergySq1D m ω n - m ^ 2) / (m * ω) ≠ 2 * (n : ℝ) := by
  rw [ne_eq, harmonicForm1D_iff_energySq1D hm hω]
  exact paperEnergySq1D_ne_energySq1D hm hω n

/-- The introduction energy formula `m^2 + 2 m ω (2n + 1)` differs from both `energySq1D` and
`paperEnergySq1D` when `0 < m` and `0 < ω`. -/
theorem introEnergySq1D_ne_energySq1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    m ^ 2 + 2 * m * ω * (2 * (n : ℝ) + 1) ≠ energySq1D m ω n ∧
      m ^ 2 + 2 * m * ω * (2 * (n : ℝ) + 1) ≠ paperEnergySq1D m ω n := by
  have hmω : 0 < m * ω := mul_pos hm hω
  rw [energySq1D_def, paperEnergySq1D_def]
  constructor <;> intro h <;> nlinarith

/-- For every `n : ℕ` (`0 < m`, `0 < ω`), `kgoEigenfun1D m ω n` solves the expanded 1D equation
with `energySq1D m ω n` at every `x : ℝ`, and fails to solve it with `paperEnergySq1D m ω n` at
some point `x : ℝ` (since `∫ ψ^2 = 1`). -/
theorem kgoEigenfun1D_solves_repaired_not_paperEnergy {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (n : ℕ) :
    (∀ x : ℝ,
      -deriv (deriv (kgoEigenfun1D m ω n)) x +
          m ^ 2 * ω ^ 2 * x ^ 2 * kgoEigenfun1D m ω n x - m * ω * kgoEigenfun1D m ω n x =
        (energySq1D m ω n - m ^ 2) * kgoEigenfun1D m ω n x) ∧
    ∃ x : ℝ,
      -deriv (deriv (kgoEigenfun1D m ω n)) x +
          m ^ 2 * ω ^ 2 * x ^ 2 * kgoEigenfun1D m ω n x - m * ω * kgoEigenfun1D m ω n x ≠
        (paperEnergySq1D m ω n - m ^ 2) * kgoEigenfun1D m ω n x := by
  refine ⟨kgoEigenfun1D_ode hm.le hω.le n, ?_⟩
  obtain ⟨x, hx⟩ := exists_kgoEigenfun1D_ne_zero hm hω n
  refine ⟨x, ?_⟩
  rw [kgoEigenfun1D_ode hm.le hω.le n x]
  intro heq
  have hcoeff : energySq1D m ω n - m ^ 2 = paperEnergySq1D m ω n - m ^ 2 :=
    mul_right_cancel₀ hx heq
  exact paperEnergySq1D_ne_energySq1D hm hω n (by linarith)

/-- Explicit ground-state witness at `n = 0, x = 0`: `kgoEigenfun1D m ω 0` fails the expanded
1D equation with `paperEnergySq1D m ω 0` at `x = 0`. -/
theorem kgoEigenfun1D_groundState_not_paperEnergy_at_zero {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    kgoEigenfun1D m ω 0 0 ≠ 0 ∧
      -deriv (deriv (kgoEigenfun1D m ω 0)) 0 +
          m ^ 2 * ω ^ 2 * 0 ^ 2 * kgoEigenfun1D m ω 0 0 - m * ω * kgoEigenfun1D m ω 0 0 ≠
        (paperEnergySq1D m ω 0 - m ^ 2) * kgoEigenfun1D m ω 0 0 := by
  have h0 : kgoEigenfun1D m ω 0 0 ≠ 0 := (kgoEigenfun1D_zero_pos hm hω).ne'
  refine ⟨h0, ?_⟩
  rw [kgoEigenfun1D_ode hm.le hω.le 0 0]
  intro heq
  have hcoeff : energySq1D m ω 0 - m ^ 2 = paperEnergySq1D m ω 0 - m ^ 2 :=
    mul_right_cancel₀ h0 heq
  exact paperEnergySq1D_ne_energySq1D hm hω 0 (by linarith)

/-! ### 3. 3D Operator-Ordering Discrepancy -/

/-- The `j`-th momentum component operator `p_j = -i ∂_j` on `EuclideanSpace ℝ (Fin 3) → ℂ`. -/
def mom3DOp (j : Fin 3) (Ψ : E3 → ℂ) (x : E3) : ℂ :=
  -Complex.I * fderiv ℝ Ψ x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `mom3DOp`. -/
theorem mom3DOp_def (j : Fin 3) (Ψ : E3 → ℂ) (x : E3) :
    mom3DOp j Ψ x = -Complex.I * fderiv ℝ Ψ x (EuclideanSpace.single j 1) := by
  unfold mom3DOp
  rfl

/-- Left `j`-th 3D KGO minimal-coupling factor `(p_j - i m ω x_j) Ψ`. -/
def kgoLeftFactor3D (m ω : ℝ) (j : Fin 3) (Ψ : E3 → ℂ) (x : E3) : ℂ :=
  mom3DOp j Ψ x - Complex.I * ((m * ω : ℝ) : ℂ) * ((x j : ℝ) : ℂ) * Ψ x

/-- Definitional unfolding of `kgoLeftFactor3D`. -/
theorem kgoLeftFactor3D_def (m ω : ℝ) (j : Fin 3) (Ψ : E3 → ℂ) (x : E3) :
    kgoLeftFactor3D m ω j Ψ x =
      mom3DOp j Ψ x - Complex.I * ((m * ω : ℝ) : ℂ) * ((x j : ℝ) : ℂ) * Ψ x := by
  unfold kgoLeftFactor3D
  rfl

/-- Right `j`-th 3D KGO minimal-coupling factor `(p_j + i m ω x_j) Ψ`. -/
def kgoRightFactor3D (m ω : ℝ) (j : Fin 3) (Ψ : E3 → ℂ) (x : E3) : ℂ :=
  mom3DOp j Ψ x + Complex.I * ((m * ω : ℝ) : ℂ) * ((x j : ℝ) : ℂ) * Ψ x

/-- Definitional unfolding of `kgoRightFactor3D`. -/
theorem kgoRightFactor3D_def (m ω : ℝ) (j : Fin 3) (Ψ : E3 → ℂ) (x : E3) :
    kgoRightFactor3D m ω j Ψ x =
      mom3DOp j Ψ x + Complex.I * ((m * ω : ℝ) : ℂ) * ((x j : ℝ) : ℂ) * Ψ x := by
  unfold kgoRightFactor3D
  rfl

/-- Paper-stated 3D factored KGO operator `[(p - i m ω r) · (p + i m ω r) + m^2] Ψ`. -/
def kgoFactoredOp3D (m ω : ℝ) (Ψ : E3 → ℂ) (x : E3) : ℂ :=
  (∑ j : Fin 3, kgoLeftFactor3D m ω j (kgoRightFactor3D m ω j Ψ) x) +
    ((m ^ 2 : ℝ) : ℂ) * Ψ x

/-- Definitional unfolding of `kgoFactoredOp3D`. -/
theorem kgoFactoredOp3D_def (m ω : ℝ) (Ψ : E3 → ℂ) (x : E3) :
    kgoFactoredOp3D m ω Ψ x =
      (∑ j : Fin 3, kgoLeftFactor3D m ω j (kgoRightFactor3D m ω j Ψ) x) +
        ((m ^ 2 : ℝ) : ℂ) * Ψ x := by
  unfold kgoFactoredOp3D
  rfl

/-- Reverse-ordered 3D factored KGO operator `[(p + i m ω r) · (p - i m ω r) + m^2] Ψ`. -/
def kgoReversedFactoredOp3D (m ω : ℝ) (Ψ : E3 → ℂ) (x : E3) : ℂ :=
  (∑ j : Fin 3, kgoRightFactor3D m ω j (kgoLeftFactor3D m ω j Ψ) x) +
    ((m ^ 2 : ℝ) : ℂ) * Ψ x

/-- Definitional unfolding of `kgoReversedFactoredOp3D`. -/
theorem kgoReversedFactoredOp3D_def (m ω : ℝ) (Ψ : E3 → ℂ) (x : E3) :
    kgoReversedFactoredOp3D m ω Ψ x =
      (∑ j : Fin 3, kgoRightFactor3D m ω j (kgoLeftFactor3D m ω j Ψ) x) +
        ((m ^ 2 : ℝ) : ℂ) * Ψ x := by
  unfold kgoReversedFactoredOp3D
  rfl

private lemma factored3D_component_aux (a : ℝ) (j : Fin 3) {Ψ : E3 → ℂ} {x : E3}
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    let e : E3 := EuclideanSpace.single j 1;
    let R : E3 → ℂ := fun y ↦
      -Complex.I * fderiv ℝ Ψ y e + Complex.I * (a : ℂ) * ((y j : ℝ) : ℂ) * Ψ y;
    -Complex.I * fderiv ℝ R x e - Complex.I * (a : ℂ) * ((x j : ℝ) : ℂ) * R x =
      -fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e) x e +
        ((a ^ 2 * x j ^ 2 + a : ℝ) : ℂ) * Ψ x := by
  intro e R
  have hΨd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Ψ y :=
    (hΨ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hΨ' : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΨe : DifferentiableAt ℝ (fun y ↦ fderiv ℝ Ψ y e) x :=
    hΨ'.clm_apply (differentiableAt_const e)
  let L : E3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hcoord : HasFDerivAt (fun y : E3 ↦ ((y j : ℝ) : ℂ)) L x :=
    L.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [L])
  have hcoord_eval : L e = (1 : ℂ) := by
    simp [L, e]
  have hmul : HasFDerivAt (fun y : E3 ↦ ((y j : ℝ) : ℂ) * Ψ y)
      (((x j : ℝ) : ℂ) • fderiv ℝ Ψ x + Ψ x • L) x :=
    hcoord.mul hΨd.self_of_nhds.hasFDerivAt
  have hterm1 : HasFDerivAt (fun y : E3 ↦ -Complex.I * fderiv ℝ Ψ y e)
      ((-Complex.I) • fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e) x) x :=
    hΨe.hasFDerivAt.const_smul (-Complex.I)
  have hterm2 : HasFDerivAt (fun y : E3 ↦ Complex.I * (a : ℂ) * (((y j : ℝ) : ℂ) * Ψ y))
      ((Complex.I * (a : ℂ)) • (((x j : ℝ) : ℂ) • fderiv ℝ Ψ x + Ψ x • L)) x :=
    hmul.const_smul (Complex.I * (a : ℂ))
  have hRder : fderiv ℝ R x e =
      -Complex.I * fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e) x e +
        Complex.I * (a : ℂ) * Ψ x +
        Complex.I * (a : ℂ) * ((x j : ℝ) : ℂ) * fderiv ℝ Ψ x e := by
    have hsum : HasFDerivAt R
        ((-Complex.I) • fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e) x +
          (Complex.I * (a : ℂ)) • (((x j : ℝ) : ℂ) • fderiv ℝ Ψ x + Ψ x • L)) x := by
      refine (hterm1.add hterm2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [R, Pi.add_apply]
      ring
    rw [hsum.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hcoord_eval]
    ring
  dsimp only [R]
  rw [hRder]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e) x e -
      ((a : ℂ) ^ 2 * ((x j : ℝ) : ℂ) ^ 2 + (a : ℂ)) * Ψ x) * hI2

private lemma sum_fderiv_basis_eq_laplacian {Ψ : E3 → ℂ} {x : E3}
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    (∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ Ψ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1)) = Δ Ψ x := by
  have hΨ' : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hΨ']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.basisFun_apply]

/-- Expanding the paper's 3D factored operator `[(p - i m ω r) · (p + i m ω r) + m^2]` on any
`C²` function yields `-Δ Ψ x + (m^2 ω^2 ‖x‖^2 + 3 m ω) Ψ x` (with `+ 3 m ω`, not `- 3 m ω`). -/
theorem kgoFactoredOp3D_eq {m ω : ℝ} {Ψ : E3 → ℂ} {x : E3} (hΨ : ContDiffAt ℝ 2 Ψ x) :
    kgoFactoredOp3D m ω Ψ x - ((m ^ 2 : ℝ) : ℂ) * Ψ x =
      -Δ Ψ x + ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 + 3 * m * ω : ℝ) : ℂ) * Ψ x := by
  rw [kgoFactoredOp3D_def, add_sub_cancel_right]
  have hterm : ∀ j : Fin 3,
      kgoLeftFactor3D m ω j (kgoRightFactor3D m ω j Ψ) x =
        -fderiv ℝ (fun y ↦ fderiv ℝ Ψ y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1) +
          (((m * ω) ^ 2 * x j ^ 2 + m * ω : ℝ) : ℂ) * Ψ x := by
    intro j
    rw [kgoLeftFactor3D_def, mom3DOp_def]
    have hR : kgoRightFactor3D m ω j Ψ =
        fun y ↦ -Complex.I * fderiv ℝ Ψ y (EuclideanSpace.single j 1) +
          Complex.I * ((m * ω : ℝ) : ℂ) * ((y j : ℝ) : ℂ) * Ψ y := by
      funext y
      rw [kgoRightFactor3D_def, mom3DOp_def]
    rw [hR]
    exact factored3D_component_aux (m * ω) j hΨ
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_fderiv_basis_eq_laplacian hΨ, ← Finset.sum_mul]
  congr 1
  have hnorm : ‖x‖ ^ 2 = ∑ j : Fin 3, x j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum : (∑ j : Fin 3, (((m * ω) ^ 2 * x j ^ 2 + m * ω : ℝ) : ℂ)) =
      ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 + 3 * m * ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hnorm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]

/-- Expanding the reverse-ordered 3D factored operator `[(p + i m ω r) · (p - i m ω r) + m^2]`
on any `C²` function yields `-Δ Ψ x + (m^2 ω^2 ‖x‖^2 - 3 m ω) Ψ x`. -/
theorem kgoReversedFactoredOp3D_eq {m ω : ℝ} {Ψ : E3 → ℂ} {x : E3}
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    kgoReversedFactoredOp3D m ω Ψ x - ((m ^ 2 : ℝ) : ℂ) * Ψ x =
      -Δ Ψ x + ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ x := by
  rw [kgoReversedFactoredOp3D_def, add_sub_cancel_right]
  have hterm : ∀ j : Fin 3,
      kgoRightFactor3D m ω j (kgoLeftFactor3D m ω j Ψ) x =
        -fderiv ℝ (fun y ↦ fderiv ℝ Ψ y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1) +
          (((m * ω) ^ 2 * x j ^ 2 - m * ω : ℝ) : ℂ) * Ψ x := by
    intro j
    have hL : kgoLeftFactor3D m ω j Ψ =
        fun y ↦ -Complex.I * fderiv ℝ Ψ y (EuclideanSpace.single j 1) +
          Complex.I * ((-(m * ω) : ℝ) : ℂ) * ((y j : ℝ) : ℂ) * Ψ y := by
      funext y
      rw [kgoLeftFactor3D_def, mom3DOp_def]
      push_cast
      ring
    have hsub : kgoRightFactor3D m ω j (kgoLeftFactor3D m ω j Ψ) x =
        -Complex.I * fderiv ℝ (fun y ↦ -Complex.I * fderiv ℝ Ψ y (EuclideanSpace.single j 1) +
            Complex.I * ((-(m * ω) : ℝ) : ℂ) * ((y j : ℝ) : ℂ) * Ψ y) x
            (EuclideanSpace.single j 1) -
          Complex.I * ((-(m * ω) : ℝ) : ℂ) * ((x j : ℝ) : ℂ) *
            (-Complex.I * fderiv ℝ Ψ x (EuclideanSpace.single j 1) +
              Complex.I * ((-(m * ω) : ℝ) : ℂ) * ((x j : ℝ) : ℂ) * Ψ x) := by
      rw [kgoRightFactor3D_def, mom3DOp_def, hL]
      push_cast
      ring
    rw [hsub, factored3D_component_aux (-(m * ω)) j hΨ]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_fderiv_basis_eq_laplacian hΨ, ← Finset.sum_mul]
  congr 1
  have hnorm : ‖x‖ ^ 2 = ∑ j : Fin 3, x j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum : (∑ j : Fin 3, (((m * ω) ^ 2 * x j ^ 2 - m * ω : ℝ) : ℂ)) =
      ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnorm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]

/-- Evaluation of the lowest spherical harmonic `Y_0^0` anywhere on `S²`. -/
theorem sphereHarmonic3D_zero_zero (u : S2) :
    SphericalHarmonic.sphereHarmonic3D 0 0 u = ((Real.sqrt (1 / (4 * π)) : ℝ) : ℂ) := by
  obtain ⟨theta, htheta, phi, -, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq u
  rw [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint 0 0 htheta phi,
    SphericalHarmonic.sphericalHarmonic_zero_right]
  simp [Polynomial.legendre_zero]

/-- Explicit Gaussian form of the 3D ground state `kgoEigenfun3D m ω 0 0 0` away from `0`. -/
theorem kgoEigenfun3D_groundState_eq (m ω : ℝ) {x : E3} (hx : x ≠ 0) :
    kgoEigenfun3D m ω 0 0 0 x =
      ((Real.sqrt (2 * lambda m ω ^ 3 / Real.Gamma (3 / 2)) *
          Real.sqrt (1 / (4 * π)) : ℝ) : ℂ) *
        ((Real.exp (-(lambda m ω) ^ 2 * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hrad : ‖x‖⁻¹ * kgoRadialEigenfun m ω 0 0 ‖x‖ =
      Real.sqrt (2 * lambda m ω ^ 3 / Real.Gamma (3 / 2)) *
        Real.exp (-(lambda m ω) ^ 2 * ‖x‖ ^ 2 / 2) := by
    rw [kgoRadialEigenfun_def]
    simp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.cast_zero, pow_one, Polynomial.genLaguerre_zero, Polynomial.eval_one]
    calc
      ‖x‖⁻¹ * (Real.sqrt (2 * lambda m ω ^ 3 / Real.Gamma (3 / 2)) * ‖x‖ *
          Real.exp (-(lambda m ω) ^ 2 * ‖x‖ ^ 2 / 2))
        = (‖x‖⁻¹ * ‖x‖) * (Real.sqrt (2 * lambda m ω ^ 3 / Real.Gamma (3 / 2)) *
            Real.exp (-(lambda m ω) ^ 2 * ‖x‖ ^ 2 / 2)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hnorm, one_mul]
  rw [kgoEigenfun3D_of_ne_zero m ω 0 0 0 hx, hrad, sphereHarmonic3D_zero_zero]
  simp only [Complex.ofReal_mul]
  ring

private def groundGaussian3DRadial (m ω s : ℝ) : ℝ :=
  Real.exp (-(lambda m ω) ^ 2 * s / 2)

private lemma contDiff_groundGaussian3DRadial (m ω : ℝ) :
    ContDiff ℝ 2 (groundGaussian3DRadial m ω) :=
  Real.contDiff_exp.comp (((contDiff_const.mul contDiff_id).div_const 2).of_le le_top)

private lemma hasDerivAt_groundGaussian3DRadial (m ω s : ℝ) :
    HasDerivAt (groundGaussian3DRadial m ω)
      (-(lambda m ω) ^ 2 / 2 * groundGaussian3DRadial m ω s) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(lambda m ω) ^ 2 * t / 2) (-(lambda m ω) ^ 2 / 2) s := by
    have h := ((hasDerivAt_id' s).const_mul (-(lambda m ω) ^ 2)).div_const 2
    simpa [one_mul] using h
  unfold groundGaussian3DRadial
  rw [mul_comm (-(lambda m ω) ^ 2 / 2)]
  exact hlin.exp

private lemma deriv_groundGaussian3DRadial (m ω s : ℝ) :
    deriv (groundGaussian3DRadial m ω) s =
      -(lambda m ω) ^ 2 / 2 * groundGaussian3DRadial m ω s :=
  (hasDerivAt_groundGaussian3DRadial m ω s).deriv

private lemma deriv_deriv_groundGaussian3DRadial (m ω s : ℝ) :
    deriv (deriv (groundGaussian3DRadial m ω)) s =
      (lambda m ω) ^ 4 / 4 * groundGaussian3DRadial m ω s := by
  have hfun : deriv (groundGaussian3DRadial m ω) =
      fun t ↦ -(lambda m ω) ^ 2 / 2 * groundGaussian3DRadial m ω t :=
    funext (deriv_groundGaussian3DRadial m ω)
  rw [hfun, deriv_const_mul_field']
  dsimp only
  rw [deriv_groundGaussian3DRadial]
  ring

private lemma contDiff_groundGaussian3D (m ω : ℝ) :
    ContDiff ℝ 2 (fun y : E3 ↦
      ((Real.sqrt (2 * lambda m ω ^ 3 / Real.Gamma (3 / 2)) *
          Real.sqrt (1 / (4 * π)) : ℝ) : ℂ) *
        ((groundGaussian3DRadial m ω (‖y‖ ^ 2) : ℝ) : ℂ)) := by
  have hnorm : ContDiff ℝ 2 (fun y : E3 ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).of_le le_top
  have hrad : ContDiff ℝ 2 (fun y : E3 ↦ groundGaussian3DRadial m ω (‖y‖ ^ 2)) :=
    (contDiff_groundGaussian3DRadial m ω).comp hnorm
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hrad)

/-- The 3D ground state `kgoEigenfun3D m ω 0 0 0` is `C²` away from the origin. -/
theorem contDiffOn_kgoEigenfun3D_groundState (m ω : ℝ) :
    ContDiffOn ℝ 2 (kgoEigenfun3D m ω 0 0 0) ({0}ᶜ) := by
  refine (contDiff_groundGaussian3D m ω).contDiffOn.congr fun x hx ↦ ?_
  exact kgoEigenfun3D_groundState_eq m ω hx

/-- Exact Laplacian of `kgoEigenfun3D m ω 0 0 0` away from `0`, computed via
`ContDiff.laplacian_comp_norm_sq` and `InnerProductSpace.laplacian_congr_nhds`. -/
theorem laplacian_kgoEigenfun3D_groundState {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) {x : E3}
    (hx : x ≠ 0) :
    Δ (kgoEigenfun3D m ω 0 0 0) x =
      ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * kgoEigenfun3D m ω 0 0 0 x := by
  let c : ℂ := ((Real.sqrt (2 * lambda m ω ^ 3 / Real.Gamma (3 / 2)) *
      Real.sqrt (1 / (4 * π)) : ℝ) : ℂ)
  let G : E3 → ℂ := fun y ↦ c * ((groundGaussian3DRadial m ω (‖y‖ ^ 2) : ℝ) : ℂ)
  have hnhds : kgoEigenfun3D m ω 0 0 0 =ᶠ[𝓝 x] G := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact kgoEigenfun3D_groundState_eq m ω hy
  have hcongr : Δ (kgoEigenfun3D m ω 0 0 0) x = Δ G x :=
    (InnerProductSpace.laplacian_congr_nhds hnhds).eq_of_nhds
  have hrad_cd : ContDiff ℝ 2 (fun y : E3 ↦ groundGaussian3DRadial m ω (‖y‖ ^ 2)) :=
    (contDiff_groundGaussian3DRadial m ω).comp ((contDiff_norm_sq ℝ).of_le le_top)
  have hrad_c_cd : ContDiffAt ℝ 2
      (Complex.ofRealCLM ∘ fun y : E3 ↦ groundGaussian3DRadial m ω (‖y‖ ^ 2)) x :=
    (Complex.ofRealCLM.contDiff.comp hrad_cd).contDiffAt
  have hsmul : Δ G x = c * Δ (Complex.ofRealCLM ∘ fun y : E3 ↦
      groundGaussian3DRadial m ω (‖y‖ ^ 2)) x := by
    have hG : G = c • (Complex.ofRealCLM ∘ fun y : E3 ↦
        groundGaussian3DRadial m ω (‖y‖ ^ 2)) := by
      funext y
      simp [G, smul_eq_mul]
    rw [hG, InnerProductSpace.laplacian_smul c hrad_c_cd, smul_eq_mul]
  have hcomp : Δ (Complex.ofRealCLM ∘ fun y : E3 ↦ groundGaussian3DRadial m ω (‖y‖ ^ 2)) x =
      ((Δ (fun y : E3 ↦ groundGaussian3DRadial m ω (‖y‖ ^ 2)) x : ℝ) : ℂ) := by
    rw [hrad_cd.contDiffAt.laplacian_CLM_comp_left]
    simp [Complex.ofRealCLM_apply]
  have hlap_rad : Δ (fun y : E3 ↦ groundGaussian3DRadial m ω (‖y‖ ^ 2)) x =
      (m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω) * groundGaussian3DRadial m ω (‖x‖ ^ 2) := by
    rw [(contDiff_groundGaussian3DRadial m ω).laplacian_comp_norm_sq x,
      deriv_deriv_groundGaussian3DRadial, deriv_groundGaussian3DRadial,
      finrank_euclideanSpace_fin]
    have hsq : lambda m ω ^ 2 = m * ω := sq_lambda hm.le hω.le
    have h4 : lambda m ω ^ 4 = (m * ω) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    rw [hsq, h4]
    push_cast
    ring
  rw [hcongr, hsmul, hcomp, hlap_rad, kgoEigenfun3D_groundState_eq m ω hx]
  simp only [c, groundGaussian3DRadial]
  push_cast
  ring

/-- Concrete 3D operator-ordering counterexample on the globally smooth Gaussian ground state
`\Psi_0(x) = \exp(-\lambda^2 \|x\|^2 / 2)` at `x = 0`: `\Psi_0` is `C²` on all of `\mathbb{R}^3`,
nonvanishing at `0`, and witnesses the `+3m\omega` vs `-3m\omega` discrepancy. -/
theorem kgoFactoredOp3D_ne_paperExpanded_gaussian {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    let Ψ₀ : E3 → ℂ := fun y ↦ ((Real.exp (-(lambda m ω) ^ 2 * ‖y‖ ^ 2 / 2) : ℝ) : ℂ)
    ContDiff ℝ 2 Ψ₀ ∧ Ψ₀ 0 ≠ 0 ∧
      kgoFactoredOp3D m ω Ψ₀ 0 - ((m ^ 2 : ℝ) : ℂ) * Ψ₀ 0 ≠
        -Δ Ψ₀ 0 + ((m ^ 2 * ω ^ 2 * ‖(0 : E3)‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ₀ 0 := by
  intro Ψ₀
  have hrad : ContDiff ℝ 2 (fun y : E3 ↦ groundGaussian3DRadial m ω (‖y‖ ^ 2)) :=
    (contDiff_groundGaussian3DRadial m ω).comp ((contDiff_norm_sq ℝ).of_le le_top)
  have hcd : ContDiff ℝ 2 Ψ₀ := Complex.ofRealCLM.contDiff.comp hrad
  have h0 : Ψ₀ 0 ≠ 0 := by
    simp [Ψ₀]
  refine ⟨hcd, h0, ?_⟩
  rw [kgoFactoredOp3D_eq hcd.contDiffAt]
  intro heq
  have hdiff : ((6 * m * ω : ℝ) : ℂ) * Ψ₀ 0 = 0 := by
    have hsub := congrArg (fun z : ℂ ↦
      z - (-Δ Ψ₀ 0 +
        ((m ^ 2 * ω ^ 2 * ‖(0 : E3)‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ₀ 0)) heq
    simp only [sub_self] at hsub
    convert hsub using 1
    push_cast
    ring
  rcases mul_eq_zero.mp hdiff with hcoeff | hpsi
  · have hmω : (6 * m * ω : ℝ) = 0 := by exact_mod_cast hcoeff
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) hm) hω]
  · exact h0 hpsi

/-- Concrete 3D ground-state counterexample directly on `kgoEigenfun3D m ω 0 0 0` at
`x = EuclideanSpace.single 0 1`: `kgoEigenfun3D m ω 0 0 0` is `C²` and nonzero at `x`, solves
the repaired 3D PDE with `energySq3D m ω 0`, fails `paperEnergySq3D m ω 0`, and witnesses the
discrepancy between `kgoFactoredOp3D` and the paper's expanded 3D operator. -/
theorem kgoFactoredOp3D_ne_paperExpanded_groundState {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    let Ψ : E3 → ℂ := kgoEigenfun3D m ω 0 0 0
    let x : E3 := EuclideanSpace.single 0 1
    ContDiffAt ℝ 2 Ψ x ∧ Ψ x ≠ 0 ∧
      -Δ Ψ x + ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ x =
        ((energySq3D m ω (principalQuantumNumber 0 0) - m ^ 2 : ℝ) : ℂ) * Ψ x ∧
      -Δ Ψ x + ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ x ≠
        ((paperEnergySq3D m ω (principalQuantumNumber 0 0) - m ^ 2 : ℝ) : ℂ) * Ψ x ∧
      kgoFactoredOp3D m ω Ψ x - ((m ^ 2 : ℝ) : ℂ) * Ψ x ≠
        -Δ Ψ x + ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ x := by
  intro Ψ x
  have hx : x ≠ 0 := by
    intro h0
    have := congrArg (fun v : E3 ↦ v 0) h0
    simp [x] at this
  have hcd : ContDiffAt ℝ 2 Ψ x :=
    (contDiffOn_kgoEigenfun3D_groundState m ω).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have hne : Ψ x ≠ 0 := by
    dsimp only [Ψ]
    rw [kgoEigenfun3D_groundState_eq m ω hx]
    have hlam : 0 < lambda m ω := lambda_pos hm hω
    have hγ : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hcpos : 0 < Real.sqrt (2 * lambda m ω ^ 3 / Real.Gamma (3 / 2)) *
        Real.sqrt (1 / (4 * π)) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcpos.ne')
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hlap : Δ Ψ x = ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ x :=
    laplacian_kgoEigenfun3D_groundState hm hω hx
  have hrepaired : -Δ Ψ x + ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ x =
      ((energySq3D m ω (principalQuantumNumber 0 0) - m ^ 2 : ℝ) : ℂ) * Ψ x := by
    rw [hlap, energySq3D_def, principalQuantumNumber_def]
    simp
  refine ⟨hcd, hne, hrepaired, ?_, ?_⟩
  · rw [hrepaired]
    intro heq
    have hcoeff : ((energySq3D m ω (principalQuantumNumber 0 0) - m ^ 2 : ℝ) : ℂ) =
        ((paperEnergySq3D m ω (principalQuantumNumber 0 0) - m ^ 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ hne heq
    have hreal : energySq3D m ω (principalQuantumNumber 0 0) - m ^ 2 =
        paperEnergySq3D m ω (principalQuantumNumber 0 0) - m ^ 2 := by
      exact_mod_cast hcoeff
    rw [energySq3D_def, paperEnergySq3D_def, principalQuantumNumber_def] at hreal
    linarith [mul_pos hm hω]
  · rw [kgoFactoredOp3D_eq hcd]
    intro heq
    have hdiff : ((6 * m * ω : ℝ) : ℂ) * Ψ x = 0 := by
      have hsub := congrArg (fun z : ℂ ↦
        z - (-Δ Ψ x + ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) * Ψ x)) heq
      simp only [sub_self] at hsub
      convert hsub using 1
      push_cast
      ring
    rcases mul_eq_zero.mp hdiff with hcoeff | hpsi
    · have hmω : (6 * m * ω : ℝ) = 0 := by exact_mod_cast hcoeff
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) hm) hω]
    · exact hne hpsi

/-! ### 4. 3D Energy-Spectrum Discrepancy -/

/-- Exact equivalence between the 3D quantization condition `\eqref{eq:quantization-3D}` and
`energySq3D m ω (principalQuantumNumber n_r ℓ)`. -/
theorem quantization3D_iff_energySq3D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ)
    (E_sq : ℝ) :
    (E_sq - m ^ 2 + 3 * m * ω) / (2 * m * ω) = 2 * (n_r : ℝ) + (ℓ : ℝ) + 3 / 2 ↔
      E_sq = energySq3D m ω (principalQuantumNumber n_r ℓ) := by
  have hmω : 2 * m * ω ≠ 0 := (mul_pos (mul_pos zero_lt_two hm) hω).ne'
  rw [energySq3D_def, principalQuantumNumber_def, div_eq_iff hmω]
  push_cast
  constructor <;> intro h <;> linarith

/-- Exact shift between `paperEnergySq3D` and `energySq3D`: `3 * m * ω`. -/
theorem paperEnergySq3D_sub_energySq3D (m ω : ℝ) (N : ℕ) :
    paperEnergySq3D m ω N - energySq3D m ω N = 3 * m * ω := by
  rw [paperEnergySq3D_def, energySq3D_def]
  ring

/-- `paperEnergySq3D` never equals `energySq3D` when `0 < m` and `0 < ω`. -/
theorem paperEnergySq3D_ne_energySq3D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (N : ℕ) :
    paperEnergySq3D m ω N ≠ energySq3D m ω N := by
  intro h
  have hsub := paperEnergySq3D_sub_energySq3D m ω N
  rw [h, sub_self] at hsub
  linarith [mul_pos hm hω]

/-- Value of the left-hand side of `\eqref{eq:quantization-3D}` at `paperEnergySq3D`:
it equals `2 n_r + ℓ + 3`, overshooting `2 n_r + ℓ + 3 / 2` by `3 / 2`. -/
theorem paperEnergySq3D_quantization_val {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) :
    (paperEnergySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2 + 3 * m * ω) / (2 * m * ω) =
      2 * (n_r : ℝ) + (ℓ : ℝ) + 3 := by
  have hmω : 2 * m * ω ≠ 0 := (mul_pos (mul_pos zero_lt_two hm) hω).ne'
  rw [paperEnergySq3D_def, principalQuantumNumber_def, div_eq_iff hmω]
  push_cast
  ring

/-- `paperEnergySq3D` fails the 3D quantization condition `\eqref{eq:quantization-3D}` when
`0 < m` and `0 < ω`. -/
theorem paperEnergySq3D_fails_quantization3D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) :
    (paperEnergySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2 + 3 * m * ω) / (2 * m * ω) ≠
      2 * (n_r : ℝ) + (ℓ : ℝ) + 3 / 2 := by
  rw [ne_eq, quantization3D_iff_energySq3D hm hω]
  exact paperEnergySq3D_ne_energySq3D hm hω _

end Papers.arxiv_2605_21791
