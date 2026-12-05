module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.PencilJordanChain
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE
public import TauCeti.Analysis.ODE.Periodic

import PaperLib.Analysis.ODE.Floquet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floquet Operator Pencil, Periodic ODE Fredholm Alternative, and Jordan Chains (Section 3.1)

Formalizes Section 3.1 of arXiv:2602.05680:
1. The space `SmoothPeriodic` of `C^∞`, `2π`-periodic functions with differentiation,
   multiplication, and the symmetric positive-definite periodic inner product `periodicBilinForm`.
2. The fourth-order nonlinear-in-parameter operator pencil `floquetPencilOp` (`(3.9)`), its
   Taylor coefficients `floquetPencilCoeff`, alternating symmetry/skew-symmetry wrt
   `periodicBilinForm`, and the translation kernel mode `ξ₁ = û_z` (`(3.10)`).
3. A constructive proof of the Fredholm alternative for the fourth-order periodic operator
   `L(0)` via `TauCeti.finrank_ker_twistedLinearOperator_eq_finrank_quotient_range` and the
   explicit adjoint functional `ψ`.
4. Propositions 3.2 and 3.3 (`(3.11)`–`(3.14)`): automatic algebraic multiplicity two with
   witness `ξ₂ = û_k + C û_z`, multiplicity three iff `A_k = 0`, automatic multiplicity four,
   and the termination dispersion coefficient `𝒦` (`(3.16)`) with gauge invariance.

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter Matrix MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

/-! ### 1. Space `SmoothPeriodic` of `C^∞`, `2π`-Periodic Functions -/

section SmoothPeriodicSpace

/-- Submodule of `C^∞`, `2π`-periodic real functions on `ℝ`. -/
def smoothPeriodicSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi)}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun z ↦ by
    change f (z + 2 * Real.pi) + g (z + 2 * Real.pi) = f z + g z; rw [hf.2 z, hg.2 z]⟩
  zero_mem' := ⟨contDiff_const, fun _ ↦ rfl⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun z ↦ by
    change c * f (z + 2 * Real.pi) = c * f z; rw [hf.2 z]⟩

/-- The real vector space of `C^∞`, `2π`-periodic functions `ℝ → ℝ`. -/
abbrev SmoothPeriodic : Type := smoothPeriodicSubmodule

/-- Membership characterization for `smoothPeriodicSubmodule`. -/
@[simp] theorem mem_smoothPeriodic {f : ℝ → ℝ} :
    f ∈ smoothPeriodicSubmodule ↔ ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi) :=
  Iff.rfl

/-- Every `f : SmoothPeriodic` is `C^∞`. -/
theorem smoothPeriodic_contDiff (f : SmoothPeriodic) : ContDiff ℝ ∞ f.1 :=
  (mem_smoothPeriodic.mp f.2).1

/-- Every `f : SmoothPeriodic` is `C^n` for every `n : ℕ`. -/
theorem smoothPeriodic_contDiff_nat (f : SmoothPeriodic) (n : ℕ) : ContDiff ℝ n f.1 :=
  (smoothPeriodic_contDiff f).of_le (by simp)

/-- Every `f : SmoothPeriodic` is `2π`-periodic. -/
theorem smoothPeriodic_periodic (f : SmoothPeriodic) : Function.Periodic f.1 (2 * Real.pi) :=
  (mem_smoothPeriodic.mp f.2).2

/-- First-order differentiation operator `∂_z` on `SmoothPeriodic`. -/
noncomputable def periodicDerivOp : SmoothPeriodic →ₗ[ℝ] SmoothPeriodic where
  toFun f := ⟨deriv f.1, mem_smoothPeriodic.mpr
    ⟨contDiff_infty.2 fun n ↦ by
        simpa [iteratedDeriv_one] using
          contDiff_iteratedDeriv_of_le (k := 1) (m := n) (smoothPeriodic_contDiff_nat f (n + 1)),
      by simpa [iteratedDeriv_one] using periodic_iteratedDeriv (smoothPeriodic_periodic f) 1⟩⟩
  map_add' f g := by
    ext z
    exact deriv_add ((smoothPeriodic_contDiff_nat f 1).differentiable one_ne_zero z)
      ((smoothPeriodic_contDiff_nat g 1).differentiable one_ne_zero z)
  map_smul' c f := by
    ext z
    exact deriv_const_smul c ((smoothPeriodic_contDiff_nat f 1).differentiable one_ne_zero z)

@[simp] theorem periodicDerivOp_apply (f : SmoothPeriodic) (z : ℝ) :
    (periodicDerivOp f).1 z = deriv f.1 z := by rfl

/-- `m`-th iterated derivative operator `∂_z^m` on `SmoothPeriodic`. -/
noncomputable def periodicIteratedDerivOp (m : ℕ) : SmoothPeriodic →ₗ[ℝ] SmoothPeriodic where
  toFun f := ⟨iteratedDeriv m f.1, mem_smoothPeriodic.mpr
    ⟨contDiff_infty.2 fun n ↦
        contDiff_iteratedDeriv_of_le (k := m) (m := n) (smoothPeriodic_contDiff_nat f (n + m)),
      periodic_iteratedDeriv (smoothPeriodic_periodic f) m⟩⟩
  map_add' f g := by
    ext z
    exact iteratedDeriv_add (smoothPeriodic_contDiff_nat f m).contDiffAt
      (smoothPeriodic_contDiff_nat g m).contDiffAt
  map_smul' c f := by
    ext z
    exact iteratedDeriv_const_smul_field (f := f.1) (n := m) c

@[simp] theorem periodicIteratedDerivOp_apply (m : ℕ) (f : SmoothPeriodic) (z : ℝ) :
    (periodicIteratedDerivOp m f).1 z = iteratedDeriv m f.1 z := by rfl

theorem periodicIteratedDerivOp_zero : periodicIteratedDerivOp 0 = LinearMap.id := by
  ext f z; simp

theorem periodicIteratedDerivOp_one : periodicIteratedDerivOp 1 = periodicDerivOp := by
  ext f z; simp [iteratedDeriv_one]

theorem periodicIteratedDerivOp_succ (m : ℕ) :
    periodicIteratedDerivOp (m + 1) = periodicDerivOp.comp (periodicIteratedDerivOp m) := by
  ext f z
  change iteratedDeriv (m + 1) f.1 z = deriv (iteratedDeriv m f.1) z
  rw [iteratedDeriv_succ]

/-- `periodicIteratedDerivOp m` equals the `m`-th power of `periodicDerivOp` in `End`. -/
theorem periodicIteratedDerivOp_eq_pow :
    ∀ m : ℕ, periodicIteratedDerivOp m = periodicDerivOp ^ m
  | 0 => periodicIteratedDerivOp_zero
  | m + 1 => by rw [periodicIteratedDerivOp_succ, periodicIteratedDerivOp_eq_pow m, pow_succ']; rfl

/-- Pointwise multiplication operator `f ↦ g * f` on `SmoothPeriodic`. -/
def periodicMulOp (g : SmoothPeriodic) : SmoothPeriodic →ₗ[ℝ] SmoothPeriodic where
  toFun f := ⟨fun z ↦ g.1 z * f.1 z, mem_smoothPeriodic.mpr
    ⟨(smoothPeriodic_contDiff g).mul (smoothPeriodic_contDiff f),
      fun z ↦ by dsimp only; rw [smoothPeriodic_periodic g z, smoothPeriodic_periodic f z]⟩⟩
  map_add' f₁ f₂ := by ext z; exact mul_add (g.1 z) (f₁.1 z) (f₂.1 z)
  map_smul' c f := by ext z; change g.1 z * (c * f.1 z) = c * (g.1 z * f.1 z); ring

@[simp] theorem periodicMulOp_apply (g f : SmoothPeriodic) (z : ℝ) :
    (periodicMulOp g f).1 z = g.1 z * f.1 z := by rfl

/-- The product of two `SmoothPeriodic` functions is interval-integrable on `[0, 2π]`. -/
theorem smoothPeriodic_mul_intervalIntegrable (a b : SmoothPeriodic) :
    IntervalIntegrable (fun z ↦ a.1 z * b.1 z) volume 0 (2 * Real.pi) :=
  ((smoothPeriodic_contDiff_nat a 0).continuous.mul
    (smoothPeriodic_contDiff_nat b 0).continuous).intervalIntegrable _ _

/-- The normalized `L²` periodic inner product `(3.11)` as a `BilinForm` on `SmoothPeriodic`. -/
noncomputable def periodicBilinForm : LinearMap.BilinForm ℝ SmoothPeriodic :=
  LinearMap.mk₂ ℝ (fun a b : SmoothPeriodic ↦ periodicInnerProd a.1 b.1)
    (fun a₁ a₂ b ↦ periodicInnerProd_add_left (smoothPeriodic_mul_intervalIntegrable a₁ b)
      (smoothPeriodic_mul_intervalIntegrable a₂ b))
    (fun c a b ↦ periodicInnerProd_smul_left c a.1 b.1)
    (fun a b₁ b₂ ↦ periodicInnerProd_add_right (smoothPeriodic_mul_intervalIntegrable a b₁)
      (smoothPeriodic_mul_intervalIntegrable a b₂))
    (fun c a b ↦ periodicInnerProd_smul_right c a.1 b.1)

theorem periodicBilinForm_def :
    periodicBilinForm = LinearMap.mk₂ ℝ (fun a b : SmoothPeriodic ↦ periodicInnerProd a.1 b.1)
      (fun a₁ a₂ b ↦ periodicInnerProd_add_left (smoothPeriodic_mul_intervalIntegrable a₁ b)
        (smoothPeriodic_mul_intervalIntegrable a₂ b))
      (fun c a b ↦ periodicInnerProd_smul_left c a.1 b.1)
      (fun a b₁ b₂ ↦ periodicInnerProd_add_right (smoothPeriodic_mul_intervalIntegrable a b₁)
        (smoothPeriodic_mul_intervalIntegrable a b₂))
      (fun c a b ↦ periodicInnerProd_smul_right c a.1 b.1) := by rfl

@[simp] theorem periodicBilinForm_apply (a b : SmoothPeriodic) :
    periodicBilinForm a b = periodicInnerProd a.1 b.1 := by rfl

/-- `periodicBilinForm` is symmetric. -/
theorem periodicBilinForm_isSymm : periodicBilinForm.IsSymm :=
  ⟨fun a b ↦ periodicInnerProd_comm a.1 b.1⟩

/-- `periodicBilinForm a a` is nonnegative. -/
theorem periodicBilinForm_self_nonneg (a : SmoothPeriodic) : 0 ≤ periodicBilinForm a a :=
  periodicInnerProd_self_nonneg a.1

/-- `periodicBilinForm a a` is strictly positive for nonzero `a : SmoothPeriodic`. -/
theorem periodicBilinForm_self_pos {a : SmoothPeriodic} (ha : a ≠ 0) :
    0 < periodicBilinForm a a := by
  refine lt_of_le_of_ne (periodicBilinForm_self_nonneg a) (Ne.symm fun h0 ↦ ha ?_)
  exact Subtype.ext ((periodicInnerProd_self_eq_zero_iff
    (smoothPeriodic_contDiff_nat a 0).continuous (smoothPeriodic_periodic a)).mp h0)

theorem periodicBilinForm_deriv_left (a b : SmoothPeriodic) :
    periodicBilinForm (periodicDerivOp a) b = -periodicBilinForm a (periodicDerivOp b) :=
  periodicInnerProd_deriv_left (smoothPeriodic_periodic a) (smoothPeriodic_periodic b)
    (smoothPeriodic_contDiff_nat a 1) (smoothPeriodic_contDiff_nat b 1)

theorem periodicBilinForm_iteratedDeriv2_left (a b : SmoothPeriodic) :
    periodicBilinForm (periodicIteratedDerivOp 2 a) b =
      periodicBilinForm a (periodicIteratedDerivOp 2 b) :=
  periodicInnerProd_iteratedDeriv2_left (smoothPeriodic_periodic a) (smoothPeriodic_periodic b)
    (smoothPeriodic_contDiff_nat a 2) (smoothPeriodic_contDiff_nat b 2)

theorem periodicBilinForm_iteratedDeriv3_left (a b : SmoothPeriodic) :
    periodicBilinForm (periodicIteratedDerivOp 3 a) b =
      -periodicBilinForm a (periodicIteratedDerivOp 3 b) :=
  periodicInnerProd_iteratedDeriv3_left (smoothPeriodic_periodic a) (smoothPeriodic_periodic b)
    (smoothPeriodic_contDiff_nat a 3) (smoothPeriodic_contDiff_nat b 3)

theorem periodicBilinForm_iteratedDeriv4_left (a b : SmoothPeriodic) :
    periodicBilinForm (periodicIteratedDerivOp 4 a) b =
      periodicBilinForm a (periodicIteratedDerivOp 4 b) :=
  periodicInnerProd_iteratedDeriv4_left (smoothPeriodic_periodic a) (smoothPeriodic_periodic b)
    (smoothPeriodic_contDiff_nat a 4) (smoothPeriodic_contDiff_nat b 4)

theorem periodicBilinForm_mul_left (g a b : SmoothPeriodic) :
    periodicBilinForm (periodicMulOp g a) b = periodicBilinForm a (periodicMulOp g b) := by
  simp only [periodicBilinForm_apply, periodicInnerProd_apply, periodicMulOp_apply]
  exact congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)

end SmoothPeriodicSpace

/-! ### 2. Operator Pencil `L(λ)` (`(3.9)`–`(3.11)`) -/

section FloquetOperatorPencil

/-- Formal Taylor-coefficient operator pencil `M_j = (1 / j!) L^(j)(0)` for
`L(λ) = (λ + k ∂_z)^4 + σ (λ + k ∂_z)^2 + Vpp` (`(3.9)`, `(3.12)`). -/
noncomputable def floquetPencilCoeff (σ k : ℝ) (Vpp : SmoothPeriodic) :
    ℕ → SmoothPeriodic →ₗ[ℝ] SmoothPeriodic
  | 0 => k ^ 4 • periodicIteratedDerivOp 4 + (σ * k ^ 2) • periodicIteratedDerivOp 2 +
      periodicMulOp Vpp
  | 1 => (4 * k ^ 3) • periodicIteratedDerivOp 3 + (2 * σ * k) • periodicDerivOp
  | 2 => (6 * k ^ 2) • periodicIteratedDerivOp 2 + σ • LinearMap.id
  | 3 => (4 * k) • periodicDerivOp
  | 4 => LinearMap.id
  | _ + 5 => 0

theorem floquetPencilCoeff_zero (σ k : ℝ) (Vpp : SmoothPeriodic) :
    floquetPencilCoeff σ k Vpp 0 =
      k ^ 4 • periodicIteratedDerivOp 4 + (σ * k ^ 2) • periodicIteratedDerivOp 2 +
        periodicMulOp Vpp := by rfl

theorem floquetPencilCoeff_one (σ k : ℝ) (Vpp : SmoothPeriodic) :
    floquetPencilCoeff σ k Vpp 1 =
      (4 * k ^ 3) • periodicIteratedDerivOp 3 + (2 * σ * k) • periodicDerivOp := by rfl

theorem floquetPencilCoeff_two (σ k : ℝ) (Vpp : SmoothPeriodic) :
    floquetPencilCoeff σ k Vpp 2 =
      (6 * k ^ 2) • periodicIteratedDerivOp 2 + σ • LinearMap.id := by rfl

theorem floquetPencilCoeff_three (σ k : ℝ) (Vpp : SmoothPeriodic) :
    floquetPencilCoeff σ k Vpp 3 = (4 * k) • periodicDerivOp := by rfl

theorem floquetPencilCoeff_four (σ k : ℝ) (Vpp : SmoothPeriodic) :
    floquetPencilCoeff σ k Vpp 4 = LinearMap.id := by rfl

@[simp] theorem floquetPencilCoeff_zero_apply (σ k : ℝ) (Vpp v : SmoothPeriodic) (z : ℝ) :
    (floquetPencilCoeff σ k Vpp 0 v).1 z =
      k ^ 4 * iteratedDeriv 4 v.1 z + σ * k ^ 2 * iteratedDeriv 2 v.1 z + Vpp.1 z * v.1 z := by
  rfl

@[simp] theorem floquetPencilCoeff_one_apply (σ k : ℝ) (Vpp v : SmoothPeriodic) (z : ℝ) :
    (floquetPencilCoeff σ k Vpp 1 v).1 z =
      4 * k ^ 3 * iteratedDeriv 3 v.1 z + 2 * σ * k * deriv v.1 z := by rfl

@[simp] theorem floquetPencilCoeff_two_apply (σ k : ℝ) (Vpp v : SmoothPeriodic) (z : ℝ) :
    (floquetPencilCoeff σ k Vpp 2 v).1 z =
      6 * k ^ 2 * iteratedDeriv 2 v.1 z + σ * v.1 z := by rfl

@[simp] theorem floquetPencilCoeff_three_apply (σ k : ℝ) (Vpp v : SmoothPeriodic) (z : ℝ) :
    (floquetPencilCoeff σ k Vpp 3 v).1 z = 4 * k * deriv v.1 z := by rfl

@[simp] theorem floquetPencilCoeff_four_apply (σ k : ℝ) (Vpp v : SmoothPeriodic) (z : ℝ) :
    (floquetPencilCoeff σ k Vpp 4 v).1 z = v.1 z := by rfl

/-- Nonlinear-in-parameter Floquet operator pencil `(3.9)`:
`L(λ) = (λ + k ∂_z)^4 + σ (λ + k ∂_z)^2 + Vpp`. -/
noncomputable def floquetPencilOp (σ k : ℝ) (Vpp : SmoothPeriodic) (lam : ℝ) :
    SmoothPeriodic →ₗ[ℝ] SmoothPeriodic :=
  let A : Module.End ℝ SmoothPeriodic := lam • LinearMap.id + k • periodicDerivOp
  A ^ 4 + σ • A ^ 2 + periodicMulOp Vpp

theorem floquetPencilOp_def (σ k : ℝ) (Vpp : SmoothPeriodic) :
    floquetPencilOp σ k Vpp = fun lam ↦
      let A : Module.End ℝ SmoothPeriodic := lam • LinearMap.id + k • periodicDerivOp
      A ^ 4 + σ • A ^ 2 + periodicMulOp Vpp := by rfl

/-- Polynomial expansion of `floquetPencilOp` in powers of `λ` in terms of `floquetPencilCoeff`. -/
theorem floquetPencilOp_eq_poly (σ k : ℝ) (Vpp : SmoothPeriodic) (lam : ℝ) :
    floquetPencilOp σ k Vpp lam =
      floquetPencilCoeff σ k Vpp 0 + lam • floquetPencilCoeff σ k Vpp 1 +
      lam ^ 2 • floquetPencilCoeff σ k Vpp 2 + lam ^ 3 • floquetPencilCoeff σ k Vpp 3 +
      lam ^ 4 • floquetPencilCoeff σ k Vpp 4 := by
  let D : Module.End ℝ SmoothPeriodic := periodicDerivOp
  let A : Module.End ℝ SmoothPeriodic := lam • (1 : Module.End ℝ SmoothPeriodic) + k • D
  have hA2 : A ^ 2 = lam ^ 2 • (1 : Module.End ℝ SmoothPeriodic) +
      (2 * lam * k) • D + k ^ 2 • D ^ 2 := by
    have hmul : A ^ 2 = A * A := sq A
    rw [hmul]; dsimp only [A]
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq D,
      smul_smul, smul_smul, smul_smul, smul_smul]
    ext v z; simp [D, ← periodicIteratedDerivOp_eq_pow]; ring
  have hA4 : A ^ 4 = lam ^ 4 • (1 : Module.End ℝ SmoothPeriodic) +
      (4 * lam ^ 3 * k) • D + (6 * lam ^ 2 * k ^ 2) • D ^ 2 +
      (4 * lam * k ^ 3) • D ^ 3 + k ^ 4 • D ^ 4 := by
    have hmul : A ^ 4 = A ^ 2 * A ^ 2 := by rw [← pow_add]
    rw [hmul, hA2]
    have hd2 : D * D = D ^ 2 := (sq D).symm
    have hd3l : D * D ^ 2 = D ^ 3 := by rw [← pow_succ']
    have hd3r : D ^ 2 * D = D ^ 3 := by rw [← pow_succ]
    have hd4 : D ^ 2 * D ^ 2 = D ^ 4 := (pow_add D 2 2).symm
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hd2, hd3l, hd3r, hd4]
    ext v z; simp [D, ← periodicIteratedDerivOp_eq_pow]; ring
  rw [floquetPencilOp_def]
  change A ^ 4 + σ • A ^ 2 + periodicMulOp Vpp = _
  rw [hA4, hA2, ← periodicIteratedDerivOp_eq_pow 2, ← periodicIteratedDerivOp_eq_pow 3,
    ← periodicIteratedDerivOp_eq_pow 4]
  ext v z
  simp [D, floquetPencilCoeff_zero, floquetPencilCoeff_one, floquetPencilCoeff_two,
    floquetPencilCoeff_three, floquetPencilCoeff_four]
  ring

/-- `L(0)` is symmetric wrt `periodicBilinForm`. -/
theorem floquetPencilCoeff_zero_symm (σ k : ℝ) (Vpp x y : SmoothPeriodic) :
    periodicBilinForm (floquetPencilCoeff σ k Vpp 0 x) y =
      periodicBilinForm x (floquetPencilCoeff σ k Vpp 0 y) := by
  simp only [floquetPencilCoeff_zero, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [periodicBilinForm_iteratedDeriv4_left, periodicBilinForm_iteratedDeriv2_left,
    periodicBilinForm_mul_left]

/-- `M₁ = L'(0)` is skew-symmetric wrt `periodicBilinForm`. -/
theorem floquetPencilCoeff_one_skew (σ k : ℝ) (Vpp x y : SmoothPeriodic) :
    periodicBilinForm (floquetPencilCoeff σ k Vpp 1 x) y =
      -periodicBilinForm x (floquetPencilCoeff σ k Vpp 1 y) := by
  simp only [floquetPencilCoeff_one, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [periodicBilinForm_iteratedDeriv3_left, periodicBilinForm_deriv_left]; ring

/-- `M₂ = (1/2) L''(0)` is symmetric wrt `periodicBilinForm`. -/
theorem floquetPencilCoeff_two_symm (σ k : ℝ) (Vpp x y : SmoothPeriodic) :
    periodicBilinForm (floquetPencilCoeff σ k Vpp 2 x) y =
      periodicBilinForm x (floquetPencilCoeff σ k Vpp 2 y) := by
  simp only [floquetPencilCoeff_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul]
  rw [periodicBilinForm_iteratedDeriv2_left]

/-- `M₃ = (1/6) L'''(0)` is skew-symmetric wrt `periodicBilinForm`. -/
theorem floquetPencilCoeff_three_skew (σ k : ℝ) (Vpp x y : SmoothPeriodic) :
    periodicBilinForm (floquetPencilCoeff σ k Vpp 3 x) y =
      -periodicBilinForm x (floquetPencilCoeff σ k Vpp 3 y) := by
  simp only [floquetPencilCoeff_three, LinearMap.smul_apply, map_smul]
  rw [periodicBilinForm_deriv_left]; ring

/-- Translation mode `(3.10)`: differentiating `rescaledFourthOrderResidual σ V' k û = 0` in `z`
places `ξ₁ = periodicDerivOp û` in the kernel of `L(0)`. -/
theorem floquetPencilCoeff_zero_deriv_eq_zero {σ k : ℝ} {V' V'' : ℝ → ℝ}
    {û Vpp : SmoothPeriodic} (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hVpp : ∀ z, Vpp.1 z = V'' (û.1 z))
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k û.1 z = 0) :
    floquetPencilCoeff σ k Vpp 0 (periodicDerivOp û) = 0 := by
  ext z
  have h5 := smoothPeriodic_contDiff_nat û 5
  have hd0 : HasDerivAt û.1 (deriv û.1 z) z := (h5.differentiable (by norm_num) z).hasDerivAt
  have hd2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 5) (h5.contDiffAt (x := z)) (by omega)
  have hd4 := hasDerivAt_iteratedDeriv_of_lt (k := 4) (n := 5) (h5.contDiffAt (x := z)) (by omega)
  have hdres : HasDerivAt (rescaledFourthOrderResidual σ V' k û.1)
      (k ^ 4 * iteratedDeriv 5 û.1 z + σ * k ^ 2 * iteratedDeriv 3 û.1 z +
        V'' (û.1 z) * deriv û.1 z) z := by
    have h1 := ((hd4.const_mul (k ^ 4)).add (hd2.const_mul (σ * k ^ 2))).add
      ((hV' (û.1 z)).comp z hd0)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [rescaledFourthOrderResidual_apply]; rfl
  have hzero : deriv (rescaledFourthOrderResidual σ V' k û.1) z = 0 := by
    rw [show rescaledFourthOrderResidual σ V' k û.1 = fun _ ↦ (0 : ℝ) from funext hres, deriv_const]
  have heq := hdres.deriv.symm.trans hzero
  have hcoe : (periodicDerivOp û).1 = deriv û.1 := rfl
  simp only [floquetPencilCoeff_zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  rw [hcoe, show iteratedDeriv 4 (deriv û.1) z = iteratedDeriv 5 û.1 z from
      congrFun (iteratedDeriv_succ' (n := 4) (f := û.1)).symm z,
    show iteratedDeriv 2 (deriv û.1) z = iteratedDeriv 3 û.1 z from
      congrFun (iteratedDeriv_succ' (n := 2) (f := û.1)).symm z, hVpp z]
  exact heq

end FloquetOperatorPencil

/-! ### 3. Constructive 4th-Order Periodic ODE Fredholm Alternative -/

section PeriodicODEFredholm

private noncomputable def companionConstCLM (σ k : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ![w 1, w 2, w 3, -(σ / k ^ 2) * w 2]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c w ↦ by
        ext i; fin_cases i <;> simp [mul_left_comm] }

private noncomputable def companionPotentialCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ![0, 0, 0, w 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c w ↦ by ext i; fin_cases i <;> simp }

private noncomputable def companionOp (σ k : ℝ) (Vpp : SmoothPeriodic) (z : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  companionConstCLM σ k + (-(Vpp.1 z / k ^ 4)) • companionPotentialCLM

private lemma companionOp_apply (σ k : ℝ) (Vpp : SmoothPeriodic) (z : ℝ) (w : Fin 4 → ℝ) :
    companionOp σ k Vpp z w =
      ![w 1, w 2, w 3, -(Vpp.1 z / k ^ 4) * w 0 - (σ / k ^ 2) * w 2] := by
  ext i
  fin_cases i
  · simp [companionOp, companionConstCLM, companionPotentialCLM]
  · simp [companionOp, companionConstCLM, companionPotentialCLM]
  · simp [companionOp, companionConstCLM, companionPotentialCLM]
  · simp [companionOp, companionConstCLM, companionPotentialCLM]; ring

private lemma continuous_companionOp (σ k : ℝ) (Vpp : SmoothPeriodic) :
    Continuous (companionOp σ k Vpp) :=
  continuous_const.add
    ((((smoothPeriodic_contDiff_nat Vpp 0).continuous.div_const _).neg).smul continuous_const)

private lemma periodic_companionOp (σ k : ℝ) (Vpp : SmoothPeriodic) :
    Function.Periodic (companionOp σ k Vpp) (2 * Real.pi) := fun z ↦ by
  simp only [companionOp, smoothPeriodic_periodic Vpp z]

private lemma contDiff_succ_of_hasDerivAt {m : ℕ} {f g : ℝ → ℝ}
    (hfg : ∀ z, HasDerivAt f (g z) z) (hg : ContDiff ℝ m g) : ContDiff ℝ (m + 1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨fun z ↦ (hfg z).differentiableAt, by simpa [funext fun z ↦ (hfg z).deriv] using hg⟩

private lemma companion_bootstrap {σ k : ℝ} (hk : k ≠ 0) {Vpp y : SmoothPeriodic}
    {w : twistedContDiff (Fin 4 → ℝ) (2 * Real.pi) 1}
    (hw : ∀ z, HasDerivAt (w : ℝ → Fin 4 → ℝ)
      (companionOp σ k Vpp z ((w : ℝ → Fin 4 → ℝ) z) + ![0, 0, 0, y.1 z / k ^ 4]) z) :
    let v : ℝ → ℝ := fun z ↦ (w : ℝ → Fin 4 → ℝ) z 0
    ∃ hv : v ∈ smoothPeriodicSubmodule,
      floquetPencilCoeff σ k Vpp 0 ⟨v, hv⟩ = y ∧
      (∀ z, deriv v z = (w : ℝ → Fin 4 → ℝ) z 1) ∧
      (∀ z, iteratedDeriv 2 v z = (w : ℝ → Fin 4 → ℝ) z 2) ∧
      (∀ z, iteratedDeriv 3 v z = (w : ℝ → Fin 4 → ℝ) z 3) := by
  intro v
  have hw1 : ContDiff ℝ 1 (w : ℝ → Fin 4 → ℝ) := (mem_twistedContDiff.mp w.2).1
  have hwper : ∀ z, (w : ℝ → Fin 4 → ℝ) (z + 2 * Real.pi) = (1 : ℝ) • (w : ℝ → Fin 4 → ℝ) z :=
    (mem_twistedContDiff.mp w.2).2
  let w0 : ℝ → ℝ := fun z ↦ (w : ℝ → Fin 4 → ℝ) z 0
  let w1 : ℝ → ℝ := fun z ↦ (w : ℝ → Fin 4 → ℝ) z 1
  let w2 : ℝ → ℝ := fun z ↦ (w : ℝ → Fin 4 → ℝ) z 2
  let w3 : ℝ → ℝ := fun z ↦ (w : ℝ → Fin 4 → ℝ) z 3
  have h0 : ∀ z, HasDerivAt w0 (w1 z) z := fun z ↦ by
    simpa [w0, w1, companionOp_apply] using hasDerivAt_pi.mp (hw z) 0
  have h1 : ∀ z, HasDerivAt w1 (w2 z) z := fun z ↦ by
    simpa [w1, w2, companionOp_apply] using hasDerivAt_pi.mp (hw z) 1
  have h2 : ∀ z, HasDerivAt w2 (w3 z) z := fun z ↦ by
    simpa [w2, w3, companionOp_apply] using hasDerivAt_pi.mp (hw z) 2
  have h3 : ∀ z, HasDerivAt w3
      (-(Vpp.1 z / k ^ 4) * w0 z - (σ / k ^ 2) * w2 z + y.1 z / k ^ 4) z := fun z ↦ by
    simpa [w0, w2, w3, companionOp_apply] using hasDerivAt_pi.mp (hw z) 3
  have hboot : ∀ n : ℕ, ContDiff ℝ (n + 1 : ℕ) w0 ∧ ContDiff ℝ (n + 1 : ℕ) w1 ∧
      ContDiff ℝ (n + 1 : ℕ) w2 ∧ ContDiff ℝ (n + 1 : ℕ) w3 := by
    intro n
    induction n with
    | zero =>
      have hp : ∀ i : Fin 4, ContDiff ℝ 1 (fun z ↦ (w : ℝ → Fin 4 → ℝ) z i) := fun i ↦
        contDiff_pi.mp hw1 i
      exact ⟨hp 0, hp 1, hp 2, hp 3⟩
    | succ n ih =>
      rcases ih with ⟨c0, c1, c2, c3⟩
      refine ⟨contDiff_succ_of_hasDerivAt h0 c1, contDiff_succ_of_hasDerivAt h1 c2,
        contDiff_succ_of_hasDerivAt h2 c3, contDiff_succ_of_hasDerivAt h3 ?_⟩
      exact (((((smoothPeriodic_contDiff_nat Vpp (n + 1)).div_const _).neg).mul c0).sub
        (contDiff_const.mul c2)).add ((smoothPeriodic_contDiff_nat y (n + 1)).div_const _)
  have hv_smooth : ContDiff ℝ ∞ v :=
    contDiff_infty.2 fun n ↦ (hboot n).1.of_le (by exact_mod_cast Nat.le_succ n)
  have hv_per : Function.Periodic v (2 * Real.pi) := fun z ↦ by
    simpa [v] using congrFun (hwper z) 0
  have hd1 : ∀ z, deriv v z = w1 z := fun z ↦ (h0 z).deriv
  have hd2 : ∀ z, iteratedDeriv 2 v z = w2 z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv v = w1 from funext hd1]
    exact (h1 z).deriv
  have hd3 : ∀ z, iteratedDeriv 3 v z = w3 z := fun z ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 v = w2 from funext hd2]; exact (h2 z).deriv
  have hd4 : ∀ z, iteratedDeriv 4 v z =
      -(Vpp.1 z / k ^ 4) * v z - (σ / k ^ 2) * w2 z + y.1 z / k ^ 4 := fun z ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 3 v = w3 from funext hd3]; exact (h3 z).deriv
  refine ⟨mem_smoothPeriodic.mpr ⟨hv_smooth, hv_per⟩, ?_, hd1, hd2, hd3⟩
  ext z
  simp only [floquetPencilCoeff_zero_apply]
  rw [hd4 z, hd2 z]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 hk
  field_simp [hk2, hk4]
  ring

private lemma ker_companion_hasDerivAt_zero {σ k : ℝ} {Vpp : SmoothPeriodic}
    (w : LinearMap.ker (twistedLinearOperator (continuous_companionOp σ k Vpp)
      (periodic_companionOp σ k Vpp) 1)) (z : ℝ) :
    HasDerivAt (w.1 : ℝ → Fin 4 → ℝ)
      (companionOp σ k Vpp z ((w.1 : ℝ → Fin 4 → ℝ) z) +
        ![0, 0, 0, (0 : SmoothPeriodic).1 z / k ^ 4]) z := by
  have h := (mem_ker_twistedLinearOperator_iff (continuous_companionOp σ k Vpp)
    (periodic_companionOp σ k Vpp) w.1).1 w.2 z
  have hz : (![0, 0, 0, (0 : SmoothPeriodic).1 z / k ^ 4] : Fin 4 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp
  rwa [hz, add_zero]

private noncomputable def kerFourthOrderFwd {σ k : ℝ} (hk : k ≠ 0) (Vpp : SmoothPeriodic) :
    LinearMap.ker (floquetPencilCoeff σ k Vpp 0) →ₗ[ℝ]
      LinearMap.ker (twistedLinearOperator (continuous_companionOp σ k Vpp)
        (periodic_companionOp σ k Vpp) 1) where
  toFun v :=
    ⟨⟨fun z ↦ ![v.1.1 z, deriv v.1.1 z, iteratedDeriv 2 v.1.1 z, iteratedDeriv 3 v.1.1 z],
      mem_twistedContDiff.mpr
        ⟨contDiff_pi.2 fun i ↦ by
            fin_cases i
            · exact smoothPeriodic_contDiff_nat v.1 1
            · simpa [iteratedDeriv_one] using
                contDiff_iteratedDeriv_of_le (k := 1) (m := 1) (smoothPeriodic_contDiff_nat v.1 2)
            · exact contDiff_iteratedDeriv_of_le (k := 2) (m := 1)
                (smoothPeriodic_contDiff_nat v.1 3)
            · exact contDiff_iteratedDeriv_of_le (k := 3) (m := 1)
                (smoothPeriodic_contDiff_nat v.1 4),
          fun z ↦ by
            have p := smoothPeriodic_periodic v.1
            have p1 : deriv v.1.1 (z + 2 * Real.pi) = deriv v.1.1 z := by
              simpa [iteratedDeriv_one] using periodic_iteratedDeriv p 1 z
            ext i; fin_cases i
            · simp [p z]
            · simp [p1]
            · simp [periodic_iteratedDeriv p 2 z]
            · simp [periodic_iteratedDeriv p 3 z]⟩⟩,
      (mem_ker_twistedLinearOperator_iff (continuous_companionOp σ k Vpp)
        (periodic_companionOp σ k Vpp) _).2 fun z ↦ by
        have hv4 := smoothPeriodic_contDiff_nat v.1 4
        have hM0 : k ^ 4 * iteratedDeriv 4 v.1.1 z + σ * k ^ 2 * iteratedDeriv 2 v.1.1 z +
            Vpp.1 z * v.1.1 z = 0 := by
          have h := congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 v.2)) z
          rw [floquetPencilCoeff_zero_apply] at h; exact h
        have h4 : iteratedDeriv 4 v.1.1 z =
            -(Vpp.1 z / k ^ 4) * v.1.1 z - (σ / k ^ 2) * iteratedDeriv 2 v.1.1 z := by
          have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
          have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 hk
          field_simp [hk2, hk4]; linarith
        refine hasDerivAt_pi.2 fun i ↦ ?_
        fin_cases i
        · simpa [companionOp_apply] using (hv4.differentiable (by norm_num) z).hasDerivAt
        · simpa [companionOp_apply, iteratedDeriv_one] using
            hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 4) (hv4.contDiffAt (x := z)) (by omega)
        · simpa [companionOp_apply] using
            hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 4) (hv4.contDiffAt (x := z)) (by omega)
        · refine (hasDerivAt_iteratedDeriv_of_lt (k := 3) (n := 4) (hv4.contDiffAt (x := z))
            (by omega)).congr_deriv ?_
          simp [companionOp_apply, h4] ⟩
  map_add' u v := by
    apply Subtype.ext; apply Subtype.ext; ext z i
    fin_cases i
    · simp
    · simp [deriv_add ((smoothPeriodic_contDiff_nat u.1 1).differentiable one_ne_zero z)
        ((smoothPeriodic_contDiff_nat v.1 1).differentiable one_ne_zero z)]
    · simp [iteratedDeriv_add (smoothPeriodic_contDiff_nat u.1 2).contDiffAt
        (smoothPeriodic_contDiff_nat v.1 2).contDiffAt]
    · simp [iteratedDeriv_add (smoothPeriodic_contDiff_nat u.1 3).contDiffAt
        (smoothPeriodic_contDiff_nat v.1 3).contDiffAt]
  map_smul' c v := by
    apply Subtype.ext; apply Subtype.ext; ext z i
    fin_cases i
    · simp
    · simp [deriv_const_smul c ((smoothPeriodic_contDiff_nat v.1 1).differentiable one_ne_zero z)]
    · simp [iteratedDeriv_const_smul_field (f := v.1.1) (n := 2) c]
    · simp [iteratedDeriv_const_smul_field (f := v.1.1) (n := 3) c]

private noncomputable def kerFourthOrderInv {σ k : ℝ} (hk : k ≠ 0) (Vpp : SmoothPeriodic) :
    LinearMap.ker (twistedLinearOperator (continuous_companionOp σ k Vpp)
      (periodic_companionOp σ k Vpp) 1) →ₗ[ℝ]
      LinearMap.ker (floquetPencilCoeff σ k Vpp 0) where
  toFun w :=
    have hboot := companion_bootstrap hk (ker_companion_hasDerivAt_zero w)
    ⟨⟨fun z ↦ (w.1 : ℝ → Fin 4 → ℝ) z 0, hboot.choose⟩, LinearMap.mem_ker.2 hboot.choose_spec.1⟩
  map_add' w₁ w₂ := by apply Subtype.ext; apply Subtype.ext; ext z; rfl
  map_smul' c w := by apply Subtype.ext; apply Subtype.ext; ext z; rfl

private noncomputable def kerFourthOrderEquiv {σ k : ℝ} (hk : k ≠ 0) (Vpp : SmoothPeriodic) :
    LinearMap.ker (floquetPencilCoeff σ k Vpp 0) ≃ₗ[ℝ]
      LinearMap.ker (twistedLinearOperator (continuous_companionOp σ k Vpp)
        (periodic_companionOp σ k Vpp) 1) :=
  LinearEquiv.ofLinearMap (kerFourthOrderFwd hk Vpp) (kerFourthOrderInv hk Vpp)
    (by
      ext w z i
      obtain ⟨_, _, hd1, hd2, hd3⟩ := companion_bootstrap hk (ker_companion_hasDerivAt_zero w)
      fin_cases i
      · rfl
      · exact hd1 z
      · exact hd2 z
      · exact hd3 z)
    (by ext v z; rfl)

private noncomputable def adjointVec (σ k : ℝ) (ξ₁ : SmoothPeriodic) (z : ℝ) : Fin 4 → ℝ :=
  ![k ^ 4 * iteratedDeriv 3 ξ₁.1 z + σ * k ^ 2 * deriv ξ₁.1 z,
    -(k ^ 4 * iteratedDeriv 2 ξ₁.1 z + σ * k ^ 2 * ξ₁.1 z),
    k ^ 4 * deriv ξ₁.1 z, -k ^ 4 * ξ₁.1 z]

private lemma continuous_adjointVec (σ k : ℝ) (ξ₁ : SmoothPeriodic) :
    Continuous (adjointVec σ k ξ₁) := by
  have h4 := smoothPeriodic_contDiff_nat ξ₁ 4
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (continuous_const.mul (h4.continuous_iteratedDeriv 3 (by norm_num))).add
      (continuous_const.mul (h4.continuous_deriv (by norm_num)))
  · exact ((continuous_const.mul (h4.continuous_iteratedDeriv 2 (by norm_num))).add
      (continuous_const.mul h4.continuous)).neg
  · exact continuous_const.mul (h4.continuous_deriv (by norm_num))
  · exact continuous_const.mul h4.continuous

private lemma periodic_adjointVec (σ k : ℝ) (ξ₁ : SmoothPeriodic) :
    Function.Periodic (adjointVec σ k ξ₁) (2 * Real.pi) := fun z ↦ by
  have p := smoothPeriodic_periodic ξ₁
  have p1 : deriv ξ₁.1 (z + 2 * Real.pi) = deriv ξ₁.1 z := by
    simpa [iteratedDeriv_one] using periodic_iteratedDeriv p 1 z
  ext i
  fin_cases i
  · dsimp [adjointVec]; rw [p1, periodic_iteratedDeriv p 3 z]
  · dsimp [adjointVec]; rw [p z, periodic_iteratedDeriv p 2 z]
  · dsimp [adjointVec]; rw [p1]
  · dsimp [adjointVec]; rw [p z]

private lemma continuous_dotProduct_fin4 {f g : ℝ → Fin 4 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z ↦ f z ⬝ᵥ g z := by
  simp_rw [dotProduct, Fin.sum_univ_four]
  have h : ∀ i : Fin 4, Continuous fun z ↦ f z i * g z i := fun i ↦
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

private noncomputable def adjointFunctional (σ k : ℝ) (ξ₁ : SmoothPeriodic) :
    twistedContinuous (Fin 4 → ℝ) (2 * Real.pi) 1 →ₗ[ℝ] ℝ where
  toFun f := (1 / (2 * Real.pi)) *
    ∫ z in (0 : ℝ)..(2 * Real.pi), adjointVec σ k ξ₁ z ⬝ᵥ (f : ℝ → Fin 4 → ℝ) z
  map_add' f g := by
    have hf := continuous_dotProduct_fin4 (continuous_adjointVec σ k ξ₁)
      (mem_twistedContinuous.mp f.2).1
    have hg := continuous_dotProduct_fin4 (continuous_adjointVec σ k ξ₁)
      (mem_twistedContinuous.mp g.2).1
    have hadd : (fun z ↦ adjointVec σ k ξ₁ z ⬝ᵥ
        ((f + g : twistedContinuous _ _ _) : ℝ → Fin 4 → ℝ) z) =
        fun z ↦ adjointVec σ k ξ₁ z ⬝ᵥ (f : ℝ → Fin 4 → ℝ) z +
          adjointVec σ k ξ₁ z ⬝ᵥ (g : ℝ → Fin 4 → ℝ) z :=
      funext fun z ↦ dotProduct_add _ _ _
    rw [hadd, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), mul_add]
  map_smul' c f := by
    have hsmul : (fun z ↦ adjointVec σ k ξ₁ z ⬝ᵥ
        ((c • f : twistedContinuous _ _ _) : ℝ → Fin 4 → ℝ) z) =
        fun z ↦ c * (adjointVec σ k ξ₁ z ⬝ᵥ (f : ℝ → Fin 4 → ℝ) z) :=
      funext fun z ↦ by simp [dotProduct_smul]
    rw [hsmul, intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring

private lemma range_le_ker_adjointFunctional {σ k : ℝ} (hk : k ≠ 0) {Vpp ξ₁ : SmoothPeriodic}
    (hξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0) :
    LinearMap.range (twistedLinearOperator (continuous_companionOp σ k Vpp)
      (periodic_companionOp σ k Vpp) 1) ≤ LinearMap.ker (adjointFunctional σ k ξ₁) := by
  rintro f ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  have hval : adjointFunctional σ k ξ₁ (twistedLinearOperator (continuous_companionOp σ k Vpp)
      (periodic_companionOp σ k Vpp) 1 w) = (1 / (2 * Real.pi)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi),
        adjointVec σ k ξ₁ z ⬝ᵥ (deriv (w : ℝ → Fin 4 → ℝ) z - companionOp σ k Vpp z (w.1 z)) := by
    change (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), _ = _
    refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
    exact congrArg (adjointVec σ k ξ₁ z ⬝ᵥ ·)
      (twistedLinearOperator_apply (continuous_companionOp σ k Vpp)
        (periodic_companionOp σ k Vpp) w z)
  rw [hval]
  have hw1 := (mem_twistedContDiff.mp w.2).1
  have h4 := smoothPeriodic_contDiff_nat ξ₁ 4
  have hdot : ∀ z, HasDerivAt (fun s ↦ adjointVec σ k ξ₁ s ⬝ᵥ w.1 s)
      (adjointVec σ k ξ₁ z ⬝ᵥ (deriv (w : ℝ → Fin 4 → ℝ) z - companionOp σ k Vpp z (w.1 z))) z := by
    intro z
    have hwi := hasDerivAt_pi.mp (hw1.differentiable one_ne_zero z).hasDerivAt
    have hd0 : HasDerivAt ξ₁.1 (deriv ξ₁.1 z) z := (h4.differentiable (by norm_num) z).hasDerivAt
    have hd1 : HasDerivAt (deriv ξ₁.1) (iteratedDeriv 2 ξ₁.1 z) z := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 4) h4.contDiffAt (by omega)
    have hd2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 4) (h4.contDiffAt (x := z)) (by omega)
    have hd3 := hasDerivAt_iteratedDeriv_of_lt (k := 3) (n := 4) (h4.contDiffAt (x := z)) (by omega)
    have hψ0 : HasDerivAt (fun s ↦ adjointVec σ k ξ₁ s 0)
        (k ^ 4 * iteratedDeriv 4 ξ₁.1 z + σ * k ^ 2 * iteratedDeriv 2 ξ₁.1 z) z := by
      simpa [adjointVec] using (hd3.const_mul (k ^ 4)).fun_add (hd1.const_mul (σ * k ^ 2))
    have hψ1 : HasDerivAt (fun s ↦ adjointVec σ k ξ₁ s 1)
        (-(k ^ 4 * iteratedDeriv 3 ξ₁.1 z + σ * k ^ 2 * deriv ξ₁.1 z)) z := by
      simpa [adjointVec] using ((hd2.const_mul (k ^ 4)).fun_add (hd0.const_mul (σ * k ^ 2))).fun_neg
    have hψ2 : HasDerivAt (fun s ↦ adjointVec σ k ξ₁ s 2) (k ^ 4 * iteratedDeriv 2 ξ₁.1 z) z := by
      simpa [adjointVec] using hd1.const_mul (k ^ 4)
    have hψ3 : HasDerivAt (fun s ↦ adjointVec σ k ξ₁ s 3) (-k ^ 4 * deriv ξ₁.1 z) z := by
      simpa [adjointVec] using hd0.const_mul (-k ^ 4)
    have hsum := (((hψ0.fun_mul (hwi 0)).fun_add (hψ1.fun_mul (hwi 1))).fun_add
      (hψ2.fun_mul (hwi 2))).fun_add (hψ3.fun_mul (hwi 3))
    have hkerz : k ^ 4 * iteratedDeriv 4 ξ₁.1 z + σ * k ^ 2 * iteratedDeriv 2 ξ₁.1 z +
        Vpp.1 z * ξ₁.1 z = 0 := by
      have h := congrFun (congrArg Subtype.val hξ₁) z
      rw [floquetPencilCoeff_zero_apply] at h; exact h
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp only [dotProduct, Fin.sum_univ_four])).congr_deriv ?_
    simp [dotProduct, Fin.sum_univ_four, companionOp_apply, adjointVec]
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
    have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 hk
    field_simp [hk2, hk4]
    linear_combination w.1 z 0 * hkerz
  have hper : Function.Periodic (fun s ↦ adjointVec σ k ξ₁ s ⬝ᵥ w.1 s) (2 * Real.pi) := fun s ↦ by
    have hwp : w.1 (s + 2 * Real.pi) = w.1 s := by simpa using (mem_twistedContDiff.mp w.2).2 s
    dsimp only; rw [periodic_adjointVec σ k ξ₁ s, hwp]
  have hcont : Continuous fun z ↦
      adjointVec σ k ξ₁ z ⬝ᵥ (deriv (w : ℝ → Fin 4 → ℝ) z - companionOp σ k Vpp z (w.1 z)) := by
    have hc := continuous_dotProduct_fin4 (continuous_adjointVec σ k ξ₁)
      (mem_twistedContinuous.mp (twistedLinearOperator (continuous_companionOp σ k Vpp)
        (periodic_companionOp σ k Vpp) 1 w).2).1
    exact hc.congr fun z ↦ congrArg (adjointVec σ k ξ₁ z ⬝ᵥ ·)
      (twistedLinearOperator_apply (continuous_companionOp σ k Vpp)
        (periodic_companionOp σ k Vpp) w z)
  have hint : ∫ z in (0 : ℝ)..(2 * Real.pi),
      adjointVec σ k ξ₁ z ⬝ᵥ (deriv (w : ℝ → Fin 4 → ℝ) z - companionOp σ k Vpp z (w.1 z)) = 0 := by
    rw [show (fun z ↦ adjointVec σ k ξ₁ z ⬝ᵥ
        (deriv (w : ℝ → Fin 4 → ℝ) z - companionOp σ k Vpp z (w.1 z))) =
      deriv (fun s ↦ adjointVec σ k ξ₁ s ⬝ᵥ w.1 s) from funext fun z ↦ (hdot z).deriv.symm]
    exact integral_deriv_periodic_eq_zero hper (fun z _ ↦ (hdot z).differentiableAt)
      (by
        rw [show deriv (fun s ↦ adjointVec σ k ξ₁ s ⬝ᵥ w.1 s) =
          fun z ↦ adjointVec σ k ξ₁ z ⬝ᵥ
            (deriv (w : ℝ → Fin 4 → ℝ) z - companionOp σ k Vpp z (w.1 z)) from
              funext fun z ↦ (hdot z).deriv]
        exact hcont.intervalIntegrable _ _)
  rw [hint, mul_zero]

private noncomputable def embedForcing (k : ℝ) (y : SmoothPeriodic) :
    twistedContinuous (Fin 4 → ℝ) (2 * Real.pi) 1 :=
  ⟨fun z ↦ ![0, 0, 0, y.1 z / k ^ 4],
    mem_twistedContinuous.mpr
      ⟨continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
          · exact (smoothPeriodic_contDiff_nat y 0).continuous.div_const _,
        fun z ↦ by ext i; fin_cases i <;> simp [smoothPeriodic_periodic y z]⟩⟩

private lemma adjointFunctional_embedForcing {σ k : ℝ} (hk : k ≠ 0) (ξ₁ y : SmoothPeriodic) :
    adjointFunctional σ k ξ₁ (embedForcing k y) = -periodicBilinForm ξ₁ y := by
  change (1 / (2 * Real.pi)) *
    ∫ z in (0 : ℝ)..(2 * Real.pi), adjointVec σ k ξ₁ z ⬝ᵥ ![0, 0, 0, y.1 z / k ^ 4] =
      -periodicInnerProd ξ₁.1 y.1
  have hdot : ∀ z, adjointVec σ k ξ₁ z ⬝ᵥ ![0, 0, 0, y.1 z / k ^ 4] = -(ξ₁.1 z * y.1 z) :=
    fun z ↦ by
      simp [dotProduct, Fin.sum_univ_four, adjointVec]
      have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 hk
      field_simp [hk4]
  simp_rw [hdot, intervalIntegral.integral_neg]
  rw [periodicInnerProd_def]; ring

/-- **Constructive 4th-Order Periodic ODE Fredholm Alternative**: for `k ≠ 0`, if `L(0)` has
one-dimensional kernel `ℝ ∙ ξ₁` (`ξ₁ ≠ 0`), then `y ∈ range (L(0))` iff `⟪ξ₁, y⟫ = 0`. -/
theorem fredholm_alternative_fourthOrderPeriodic {σ k : ℝ} (hk : k ≠ 0)
    {Vpp ξ₁ : SmoothPeriodic} (hξ₁ : ξ₁ ≠ 0)
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) = Submodule.span ℝ {ξ₁}) :
    ∀ y : SmoothPeriodic,
      y ∈ LinearMap.range (floquetPencilCoeff σ k Vpp 0) ↔ periodicBilinForm ξ₁ y = 0 := by
  have hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0 :=
    LinearMap.mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self ξ₁)
  let hMc := continuous_companionOp σ k Vpp
  let hMp := periodic_companionOp σ k Vpp
  let T := twistedLinearOperator hMc hMp 1
  let Φ := adjointFunctional σ k ξ₁
  have hle : LinearMap.range T ≤ LinearMap.ker Φ := range_le_ker_adjointFunctional hk hM0_ξ₁
  have hfin_ker_T : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    rw [← (kerFourthOrderEquiv hk Vpp).finrank_eq, hker, finrank_span_singleton hξ₁]
  have : FiniteDimensional ℝ (twistedContinuous (Fin 4 → ℝ) (2 * Real.pi) 1 ⧸ LinearMap.range T) :=
    finiteDimensional_quotient_range_twistedLinearOperator hMc hMp Real.two_pi_pos one_ne_zero
  have hfin_quot :
      Module.finrank ℝ (twistedContinuous (Fin 4 → ℝ) (2 * Real.pi) 1 ⧸ LinearMap.range T) = 1 := by
    rw [← finrank_ker_twistedLinearOperator_eq_finrank_quotient_range hMc hMp Real.two_pi_pos
      one_ne_zero, hfin_ker_T]
  let Φbar : (twistedContinuous (Fin 4 → ℝ) (2 * Real.pi) 1 ⧸ LinearMap.range T) →ₗ[ℝ] ℝ :=
    Submodule.liftQ (LinearMap.range T) Φ hle
  have hΦ_ne : Φ (embedForcing k ξ₁) ≠ 0 := by
    rw [adjointFunctional_embedForcing hk ξ₁ ξ₁, neg_ne_zero]
    exact (periodicBilinForm_self_pos hξ₁).ne'
  have hΦbar_surj : Function.Surjective Φbar := fun r ↦ by
    refine ⟨(r / Φ (embedForcing k ξ₁)) •
      Submodule.Quotient.mk (p := LinearMap.range T) (embedForcing k ξ₁), ?_⟩
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ r hΦ_ne
  have hΦbar_inj : Function.Injective Φbar :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_quot.trans (Module.finrank_self ℝ).symm)).mpr hΦbar_surj
  intro y
  constructor
  · rintro ⟨v, rfl⟩
    rw [← floquetPencilCoeff_zero_symm σ k Vpp ξ₁ v, hM0_ξ₁, map_zero, LinearMap.zero_apply]
  · intro horth
    have hΦy : Φ (embedForcing k y) = 0 := by
      rw [adjointFunctional_embedForcing hk ξ₁ y, horth, neg_zero]
    have hmk : Submodule.Quotient.mk (p := LinearMap.range T) (embedForcing k y) = 0 :=
      hΦbar_inj (by simpa [Φbar] using hΦy)
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range T)).mp hmk
    have hode : ∀ z, HasDerivAt (w : ℝ → Fin 4 → ℝ)
        (companionOp σ k Vpp z (w.1 z) + ![0, 0, 0, y.1 z / k ^ 4]) z := fun z ↦
      (twistedLinearOperator_eq_iff hMc hMp w (embedForcing k y)).mp hw z
    obtain ⟨hv, hM0v, _, _, _⟩ := companion_bootstrap hk hode
    exact ⟨⟨fun z ↦ w.1 z 0, hv⟩, hM0v⟩

end PeriodicODEFredholm

/-! ### 4. Propositions 3.2 and 3.3, and Dispersion Coefficient `𝒦` (`(3.11)`–`(3.16)`) -/

section FloquetJordanChains

/-- Packs four `SmoothPeriodic` modes into `ℕ → SmoothPeriodic`. -/
def floquetFourChain (ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) : ℕ → SmoothPeriodic
  | 0 => ξ₁ | 1 => ξ₂ | 2 => ξ₃ | 3 => ξ₄ | _ => 0

/-- Packs two `SmoothPeriodic` modes into `ℕ → SmoothPeriodic`. -/
def floquetTwoChain (ξ₁ ξ₂ : SmoothPeriodic) : ℕ → SmoothPeriodic
  | 0 => ξ₁ | 1 => ξ₂ | _ => 0

@[simp] theorem floquetFourChain_zero (ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) :
    floquetFourChain ξ₁ ξ₂ ξ₃ ξ₄ 0 = ξ₁ := by rfl
@[simp] theorem floquetFourChain_one (ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) :
    floquetFourChain ξ₁ ξ₂ ξ₃ ξ₄ 1 = ξ₂ := by rfl
@[simp] theorem floquetFourChain_two (ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) :
    floquetFourChain ξ₁ ξ₂ ξ₃ ξ₄ 2 = ξ₃ := by rfl
@[simp] theorem floquetFourChain_three (ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) :
    floquetFourChain ξ₁ ξ₂ ξ₃ ξ₄ 3 = ξ₄ := by rfl
@[simp] theorem floquetTwoChain_zero (ξ₁ ξ₂ : SmoothPeriodic) :
    floquetTwoChain ξ₁ ξ₂ 0 = ξ₁ := by rfl
@[simp] theorem floquetTwoChain_one (ξ₁ ξ₂ : SmoothPeriodic) :
    floquetTwoChain ξ₁ ξ₂ 1 = ξ₂ := by rfl

/-- **Proposition 3.2 (`(3.11)`–`(3.12)`)**: characterization of a length-4 Jordan chain for
`floquetPencilCoeff σ k Vpp`. -/
theorem floquet_isPencilJordanChain_four_iff (σ k : ℝ) (Vpp : SmoothPeriodic)
    (ξ : ℕ → SmoothPeriodic) :
    LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 4 ξ ↔
      floquetPencilCoeff σ k Vpp 0 (ξ 0) = 0 ∧
      floquetPencilCoeff σ k Vpp 0 (ξ 1) = -floquetPencilCoeff σ k Vpp 1 (ξ 0) ∧
      floquetPencilCoeff σ k Vpp 0 (ξ 2) =
        -floquetPencilCoeff σ k Vpp 1 (ξ 1) - floquetPencilCoeff σ k Vpp 2 (ξ 0) ∧
      floquetPencilCoeff σ k Vpp 0 (ξ 3) =
        -floquetPencilCoeff σ k Vpp 1 (ξ 2) - floquetPencilCoeff σ k Vpp 2 (ξ 1) -
          floquetPencilCoeff σ k Vpp 3 (ξ 0) :=
  LinearMap.isPencilJordanChain_four_iff (floquetPencilCoeff σ k Vpp) ξ

/-- **Proposition 3.2 (termination)**: under `k ≠ 0` and simple kernel
`ker L(0) = ℝ ∙ ξ₁` (`ξ₁ ≠ 0`), a length-4 Jordan chain terminates at 4 iff the obstruction
pairing with `ξ₁` is nonzero. -/
theorem floquet_isMaximalJordanChain_four_iff {σ k : ℝ} (hk : k ≠ 0)
    {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic} (hξ₁ : ξ₁ ≠ 0)
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) = Submodule.span ℝ {ξ₁})
    (h2 : floquetPencilCoeff σ k Vpp 0 ξ₂ = -floquetPencilCoeff σ k Vpp 1 ξ₁)
    (h3 : floquetPencilCoeff σ k Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k Vpp 1 ξ₂ - floquetPencilCoeff σ k Vpp 2 ξ₁)
    (h4 : floquetPencilCoeff σ k Vpp 0 ξ₄ =
      -floquetPencilCoeff σ k Vpp 1 ξ₃ - floquetPencilCoeff σ k Vpp 2 ξ₂ -
        floquetPencilCoeff σ k Vpp 3 ξ₁) :
    (¬ ∃ ξ : ℕ → SmoothPeriodic,
        ξ 0 = ξ₁ ∧ LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 5 ξ) ↔
      periodicBilinForm ξ₁
        (-floquetPencilCoeff σ k Vpp 1 ξ₄ - floquetPencilCoeff σ k Vpp 2 ξ₃ -
          floquetPencilCoeff σ k Vpp 3 ξ₂ - floquetPencilCoeff σ k Vpp 4 ξ₁) ≠ 0 :=
  LinearMap.isMaximalJordanChain_four_iff periodicBilinForm_isSymm
    (floquetPencilCoeff_zero_symm σ k Vpp) hker
    (fredholm_alternative_fourthOrderPeriodic hk hξ₁ hker) h2 h3 h4

/-- Skew-symmetry of `M₁` forces `⟪ξ₁, -M₁ ξ₁⟫ = 0` identically (automatic multiplicity 2). -/
theorem floquet_obstruction_one_pairing_zero (σ k : ℝ) (Vpp ξ₁ : SmoothPeriodic) :
    periodicBilinForm ξ₁ (-floquetPencilCoeff σ k Vpp 1 ξ₁) = 0 := by
  have hskew := floquetPencilCoeff_one_skew σ k Vpp ξ₁ ξ₁
  have hsymm := periodicBilinForm_isSymm.eq (floquetPencilCoeff σ k Vpp 1 ξ₁) ξ₁
  rw [map_neg]; linarith

/-- **Proposition 3.3 (automatic multiplicity 2)**: under `k ≠ 0` and simple kernel
`ker L(0) = ℝ ∙ ξ₁` (`ξ₁ ≠ 0`), there exists `ξ₂` extending `ξ₁` to a length-2 Jordan chain. -/
theorem floquet_exists_jordanChain_two {σ k : ℝ} (hk : k ≠ 0) {Vpp ξ₁ : SmoothPeriodic}
    (hξ₁ : ξ₁ ≠ 0) (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) = Submodule.span ℝ {ξ₁}) :
    ∃ ξ₂ : SmoothPeriodic,
      LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 2 (floquetTwoChain ξ₁ ξ₂) := by
  have hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0 :=
    LinearMap.mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self ξ₁)
  obtain ⟨ξ₂, hξ₂⟩ := (fredholm_alternative_fourthOrderPeriodic hk hξ₁ hker
    (-floquetPencilCoeff σ k Vpp 1 ξ₁)).mpr (floquet_obstruction_one_pairing_zero σ k Vpp ξ₁)
  refine ⟨ξ₂, ?_⟩
  rw [LinearMap.isPencilJordanChain_succ_iff, LinearMap.isPencilJordanChain_one_iff]
  exact ⟨hM0_ξ₁, by simp [LinearMap.pencilJordanObstruction_apply, hξ₂]⟩

/-- Extracts the `z`-slice `û k` as a `SmoothPeriodic` element from a smooth `2π`-periodic
family `û : ℝ → ℝ → ℝ` on `I ×ˢ univ`. -/
def smoothPeriodicSlice {I : Set ℝ} {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) : SmoothPeriodic :=
  ⟨û k, mem_smoothPeriodic.mpr ⟨contDiff_slice_fst hk hu, hper k hk⟩⟩

/-- Extracts the wavenumber derivative `z ↦ ∂_k û(k, z)` as a `SmoothPeriodic` element from a
smooth `2π`-periodic family `û : ℝ → ℝ → ℝ` on `I ×ˢ univ`. -/
noncomputable def smoothPeriodicParamDeriv {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) : SmoothPeriodic :=
  ⟨fun z ↦ partialFst (Function.uncurry û) (k, z), mem_smoothPeriodic.mpr
    ⟨contDiff_infty.2 fun n ↦
        contDiff_slice_fst hk (contDiffOn_partialFst_iterate (n := n) (m := n + 1) 1
          (hI.prod isOpen_univ) (hu.of_le (by simp)) le_rfl),
      partialFst_periodic_of_periodic hI hk hper⟩⟩

@[simp] theorem smoothPeriodicSlice_apply {I : Set ℝ} {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) (z : ℝ) :
    (smoothPeriodicSlice hk hu hper).1 z = û k z := by rfl

@[simp] theorem smoothPeriodicParamDeriv_apply {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) (z : ℝ) :
    (smoothPeriodicParamDeriv hI hk hu hper).1 z = partialFst (Function.uncurry û) (k, z) := by
  rfl

/-- **Explicit witness `(3.13)`**: differentiating `rescaledFourthOrderResidual σ V' k' (û k') = 0`
wrt `k'` shows that `û_k` solves `L(0) û_k = -M₁ û_z`. -/
theorem floquet_paramDeriv_solves_xi2 {σ : ℝ} {V' V'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z)) :
    floquetPencilCoeff σ k Vpp 0 (smoothPeriodicParamDeriv hI hk hu hper) =
      -floquetPencilCoeff σ k Vpp 1 (periodicDerivOp (smoothPeriodicSlice hk hu hper)) := by
  let Ω := I ×ˢ (Set.univ : Set ℝ)
  have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry û
  have hF5 : ContDiffOn ℝ 5 F Ω := hu.of_le (by simp)
  have hS2 := contDiffOn_partialSnd_iterate (n := 3) (m := 5) 2 hΩ hF5 (by norm_num)
  have hS4 := contDiffOn_partialSnd_iterate (n := 1) (m := 5) 4 hΩ hF5 (by norm_num)
  ext z
  have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
  have hd0 := (contDiffOn_differentiableAt_fst (hF5.of_le (m := 1) (by norm_num)) hΩ le_rfl
    hkz).hasDerivAt
  have hd2 := (contDiffOn_differentiableAt_fst hS2 hΩ (by norm_num) hkz).hasDerivAt
  have hd4 := (contDiffOn_differentiableAt_fst hS4 hΩ le_rfl hkz).hasDerivAt
  have hG : HasDerivAt
      (fun k' ↦ k' ^ 4 * partialSnd^[4] F (k', z) + σ * k' ^ 2 * partialSnd^[2] F (k', z) +
        V' (F (k', z)))
      (4 * k ^ 3 * partialSnd^[4] F (k, z) + k ^ 4 * partialFst (partialSnd^[4] F) (k, z) +
        2 * σ * k * partialSnd^[2] F (k, z) + σ * k ^ 2 * partialFst (partialSnd^[2] F) (k, z) +
        V'' (F (k, z)) * partialFst F (k, z)) k := by
    have h1 := ((hasDerivAt_id k).fun_pow 4).fun_mul hd4
    have h2 := (((hasDerivAt_id k).fun_pow 2).const_mul σ).fun_mul hd2
    have h3 := (hV' (F (k, z))).comp k hd0
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    simp only [partialFst_def, id_eq]; ring
  have hev : (fun k' ↦ k' ^ 4 * partialSnd^[4] F (k', z) + σ * k' ^ 2 * partialSnd^[2] F (k', z) +
      V' (F (k', z))) =ᶠ[𝓝 k] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    have h := hres k' hk' z; rw [rescaledFourthOrderResidual_def] at h
    rw [partialSnd_iterate_uncurry û 4 k' z, partialSnd_iterate_uncurry û 2 k' z]; exact h
  have hzero : 4 * k ^ 3 * partialSnd^[4] F (k, z) + k ^ 4 * partialFst (partialSnd^[4] F) (k, z) +
      2 * σ * k * partialSnd^[2] F (k, z) + σ * k ^ 2 * partialFst (partialSnd^[2] F) (k, z) +
      V'' (F (k, z)) * partialFst F (k, z) = 0 := by
    simpa [deriv_const] using (hG.congr_of_eventuallyEq hev.symm).deriv.symm
  have c2 := partialFst_partialSnd_iterate_eq hI 2 (hF5.of_le (by norm_num)) hk (z := z)
  have c4 := partialFst_partialSnd_iterate_eq hI 4 hF5 hk (z := z)
  have hcoe_uk : (smoothPeriodicParamDeriv hI hk hu hper).1 =
      fun w ↦ partialFst (Function.uncurry û) (k, w) := rfl
  have hcoe_uz : (periodicDerivOp (smoothPeriodicSlice hk hu hper)).1 = deriv (û k) := rfl
  rw [floquetPencilCoeff_zero_apply, Submodule.coe_neg, Pi.neg_apply, floquetPencilCoeff_one_apply,
    hcoe_uk, hcoe_uz, hVpp z,
    show iteratedDeriv 3 (deriv (û k)) z = iteratedDeriv 4 (û k) z from
      congrFun (iteratedDeriv_succ' (n := 3) (f := û k)).symm z,
    show deriv (deriv (û k)) z = iteratedDeriv 2 (û k) z from by
      rw [← iteratedDeriv_one (f := û k), ← iteratedDeriv_succ],
    ← c4, ← c2, ← partialSnd_iterate_uncurry û 4 k z, ← partialSnd_iterate_uncurry û 2 k z]
  simp only [F, Function.uncurry_apply_pair] at hzero
  linarith

/-- Adding any scalar multiple `C • û_z` to `û_k` preserves the `ξ₂` equation (`(3.13)`). -/
theorem floquet_paramDeriv_add_smul_solves_xi2 {σ : ℝ} {V' V'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z)) (C : ℝ) :
    floquetPencilCoeff σ k Vpp 0
        (smoothPeriodicParamDeriv hI hk hu hper +
          C • periodicDerivOp (smoothPeriodicSlice hk hu hper)) =
      -floquetPencilCoeff σ k Vpp 1 (periodicDerivOp (smoothPeriodicSlice hk hu hper)) := by
  have h1 := floquetPencilCoeff_zero_deriv_eq_zero (û := smoothPeriodicSlice hk hu hper)
    hV' hVpp (hres k hk)
  rw [map_add, map_smul, h1, smul_zero, add_zero,
    floquet_paramDeriv_solves_xi2 hI hk hu hV' hper hres hVpp]

private lemma hasDerivAt_periodicAction_formula {σ : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) :
    HasDerivAt (fun k' ↦ periodicAction σ k' (û k'))
      (σ * periodicBilinForm (periodicDerivOp (smoothPeriodicSlice hk hu hper))
          (periodicDerivOp (smoothPeriodicSlice hk hu hper)) +
        2 * σ * k * periodicBilinForm (periodicDerivOp (smoothPeriodicSlice hk hu hper))
          (periodicDerivOp (smoothPeriodicParamDeriv hI hk hu hper)) -
        6 * k ^ 2 * periodicBilinForm (periodicIteratedDerivOp 2 (smoothPeriodicSlice hk hu hper))
          (periodicIteratedDerivOp 2 (smoothPeriodicSlice hk hu hper)) -
        4 * k ^ 3 * periodicBilinForm (periodicIteratedDerivOp 2 (smoothPeriodicSlice hk hu hper))
          (periodicIteratedDerivOp 2 (smoothPeriodicParamDeriv hI hk hu hper))) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry û; have hF3 : ContDiffOn ℝ 3 F Ω := hu.of_le (by simp)
  have huz : ContDiffOn ℝ 2 (partialSnd F) Ω := by
    simpa [Function.iterate_one] using
      contDiffOn_partialSnd_iterate (n := 2) (m := 3) 1 hΩ hF3 (by norm_num)
  have huzz := contDiffOn_partialSnd_iterate (n := 1) (m := 3) 2 hΩ hF3 (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦ σ * p.1 * partialSnd F p ^ 2 - 2 * p.1 ^ 3 * partialSnd^[2] F p ^ 2
  have hG : ContDiffOn ℝ 1 G Ω :=
    (((contDiffOn_const.mul contDiffOn_fst).mul ((huz.of_le (by norm_num)).pow 2)).sub
      ((contDiffOn_const.mul (contDiffOn_fst.pow 3)).mul (huzz.pow 2)))
  have hGeq : (fun k' ↦ periodicAction σ k' (û k')) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) :=
    funext fun k' ↦ by
      rw [periodicAction_def]
      refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
      have e1 := partialSnd_iterate_uncurry û 1 k' z
      simp only [Function.iterate_one, iteratedDeriv_one] at e1
      rw [← e1, ← partialSnd_iterate_uncurry û 2 k' z]
  rw [hGeq]
  refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  let us := smoothPeriodicSlice hk hu hper
  let uk := smoothPeriodicParamDeriv hI hk hu hper
  have hpf : ∀ z, partialFst G (k, z) =
      σ * (deriv us.1 z * deriv us.1 z) + 2 * σ * k * (deriv us.1 z * deriv uk.1 z) -
      6 * k ^ 2 * (iteratedDeriv 2 us.1 z * iteratedDeriv 2 us.1 z) -
      4 * k ^ 3 * (iteratedDeriv 2 us.1 z * iteratedDeriv 2 uk.1 z) := fun z ↦ by
    have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
    have hdf1 := (contDiffOn_differentiableAt_fst huz hΩ (by norm_num) hkz).hasDerivAt
    have hdf2 := (contDiffOn_differentiableAt_fst huzz hΩ le_rfl hkz).hasDerivAt
    have hd : HasDerivAt (fun x ↦ G (x, z))
        (σ * partialSnd F (k, z) ^ 2 +
          2 * σ * k * partialSnd F (k, z) * partialFst (partialSnd F) (k, z) -
          6 * k ^ 2 * partialSnd^[2] F (k, z) ^ 2 -
          4 * k ^ 3 * partialSnd^[2] F (k, z) * partialFst (partialSnd^[2] F) (k, z)) k := by
      have h1 := ((hasDerivAt_id k).const_mul σ).fun_mul (hdf1.fun_pow 2)
      have h2 := (((hasDerivAt_id k).fun_pow 3).const_mul (2 : ℝ)).fun_mul (hdf2.fun_pow 2)
      refine (h1.fun_sub h2).congr_deriv ?_; simp only [partialFst_def, id_eq]; ring
    have e1 := partialSnd_iterate_uncurry û 1 k z
    simp only [Function.iterate_one, iteratedDeriv_one] at e1
    have c1 := partialFst_partialSnd_iterate_eq hI 1 (hF3.of_le (by norm_num)) hk (z := z)
    simp only [Function.iterate_one, iteratedDeriv_one] at c1
    have c2 := partialFst_partialSnd_iterate_eq hI 2 hF3 hk (z := z)
    change partialFst G (k, z) = _
    rw [partialFst_def G (k, z), hd.deriv, e1, partialSnd_iterate_uncurry û 2 k z, c1, c2]
    have hus : us.1 = û k := rfl
    have huk : uk.1 = fun z' ↦ partialFst F (k, z') := rfl
    rw [hus, huk]; ring
  simp_rw [hpf]
  have c_us1 := (smoothPeriodic_contDiff_nat us 2).continuous_deriv (by norm_num)
  have c_uk1 := (smoothPeriodic_contDiff_nat uk 2).continuous_deriv (by norm_num)
  have c_us2 := (smoothPeriodic_contDiff_nat us 2).continuous_iteratedDeriv 2 le_rfl
  have c_uk2 := (smoothPeriodic_contDiff_nat uk 2).continuous_iteratedDeriv 2 le_rfl
  have i1 := ((c_us1.mul c_us1).const_mul σ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have i2 :=
    ((c_us1.mul c_uk1).const_mul (2 * σ * k)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have i3 :=
    ((c_us2.mul c_us2).const_mul (6 * k ^ 2)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have i4 :=
    ((c_us2.mul c_uk2).const_mul (4 * k ^ 3)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  dsimp only [Pi.mul_apply] at i1 i2 i3 i4
  rw [intervalIntegral.integral_sub ((i1.add i2).sub i3) i4,
    intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [periodicBilinForm_apply, periodicInnerProd_def, periodicDerivOp_apply,
    periodicIteratedDerivOp_apply]
  ring

/-- **Proposition 3.3 (multiplicity-3 pairing = `-A_k`, `(3.14)`)**: the length-3 obstruction
pairing with `ξ₁ = û_z` using `ξ₂ = û_k` equals `-d/dk A(k)`. -/
theorem floquet_obstruction_two_pairing_eq_neg_deriv_action {σ : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) (Vpp : SmoothPeriodic) :
    let us := smoothPeriodicSlice hk hu hper
    let uk := smoothPeriodicParamDeriv hI hk hu hper
    periodicBilinForm (periodicDerivOp us)
      (-floquetPencilCoeff σ k Vpp 1 uk - floquetPencilCoeff σ k Vpp 2 (periodicDerivOp us)) =
      -deriv (fun k' ↦ periodicAction σ k' (û k')) k := by
  intro us uk
  rw [(hasDerivAt_periodicAction_formula hI hk hu hper).deriv]
  have hD2 : periodicDerivOp (periodicDerivOp us) = periodicIteratedDerivOp 2 us := by
    rw [periodicIteratedDerivOp_succ 1, LinearMap.comp_apply, periodicIteratedDerivOp_one]
  have hD3_uk : periodicIteratedDerivOp 3 uk = periodicDerivOp (periodicIteratedDerivOp 2 uk) := by
    rw [periodicIteratedDerivOp_succ]; rfl
  have hD2_us : periodicIteratedDerivOp 2 (periodicDerivOp us) =
      periodicDerivOp (periodicIteratedDerivOp 2 us) := by
    ext z
    change iteratedDeriv 2 (deriv us.1) z = deriv (iteratedDeriv 2 us.1) z
    rw [← iteratedDeriv_succ' (n := 2) (f := us.1), iteratedDeriv_succ]
  have ibp1 : periodicBilinForm (periodicDerivOp us) (periodicIteratedDerivOp 3 uk) =
      -periodicBilinForm (periodicIteratedDerivOp 2 us) (periodicIteratedDerivOp 2 uk) := by
    rw [hD3_uk, ← neg_neg (periodicBilinForm (periodicDerivOp us) _),
      ← periodicBilinForm_deriv_left, hD2]
  have ibp2 : periodicBilinForm (periodicDerivOp us)
      (periodicIteratedDerivOp 2 (periodicDerivOp us)) =
      -periodicBilinForm (periodicIteratedDerivOp 2 us) (periodicIteratedDerivOp 2 us) := by
    rw [hD2_us, ← neg_neg (periodicBilinForm (periodicDerivOp us) _),
      ← periodicBilinForm_deriv_left, hD2]
  simp only [floquetPencilCoeff_one, floquetPencilCoeff_two, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_neg, map_add, map_smul, smul_eq_mul]
  rw [ibp1, ibp2]; ring

/-- **Proposition 3.3 (multiplicity 3 ↔ `A_k = 0`)**: under `k ≠ 0`, `ξ₁ = û_z ≠ 0`, and simple
kernel `ker L(0) = ℝ ∙ ξ₁`, a length-3 Jordan chain starting at `ξ₁` exists iff `A_k = 0`. -/
theorem floquet_exists_jordanChain_three_iff_deriv_action_eq_zero {σ : ℝ} {V' V'' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z))
    (hξ₁ : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk hu hper)}) :
    (∃ ξ : ℕ → SmoothPeriodic,
      ξ 0 = periodicDerivOp (smoothPeriodicSlice hk hu hper) ∧
      LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 3 ξ) ↔
      deriv (fun k' ↦ periodicAction σ k' (û k')) k = 0 := by
  let us := smoothPeriodicSlice hk hu hper
  let uk := smoothPeriodicParamDeriv hI hk hu hper
  let ξ₁ := periodicDerivOp us
  let M := floquetPencilCoeff σ k Vpp
  have h1 : M 0 ξ₁ = 0 := LinearMap.mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self ξ₁)
  have h2 : M 0 uk = -M 1 ξ₁ := floquet_paramDeriv_solves_xi2 hI hk hu hV' hper hres hVpp
  have hchain2 : LinearMap.IsPencilJordanChain M 2 (floquetTwoChain ξ₁ uk) := by
    rw [LinearMap.isPencilJordanChain_succ_iff, LinearMap.isPencilJordanChain_one_iff]
    exact ⟨h1, by simp [LinearMap.pencilJordanObstruction_apply, h2]⟩
  have hobs2 : LinearMap.pencilJordanObstruction M 2 (floquetTwoChain ξ₁ uk) =
      -M 1 uk - M 2 ξ₁ := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [LinearMap.pencilJordanObstruction_apply, hIcc]; simp [sub_eq_add_neg]; abel
  have hmax := LinearMap.isMaximalJordanChain_iff_pairing_ne_zero periodicBilinForm_isSymm
    (floquetPencilCoeff_zero_symm σ k Vpp) hker
    (fredholm_alternative_fourthOrderPeriodic hk0 hξ₁ hker) hchain2 rfl
  rw [hobs2, floquet_obstruction_two_pairing_eq_neg_deriv_action hI hk hu hper Vpp,
    neg_ne_zero] at hmax
  exact not_iff_not.mp hmax

/-- **Algebraic IBP cancellation (automatic multiplicity 4)**: for any length-3 chain
`(ξ₁, ξ₂, ξ₃)`, the length-4 obstruction pairing `⟪ξ₁, -M₁ ξ₃ - M₂ ξ₂ - M₃ ξ₁⟫` vanishes
identically by alternating symmetry/skew-symmetry of `M₀, M₁, M₂, M₃`. -/
theorem floquet_obstruction_three_pairing_zero {σ k : ℝ} {Vpp ξ₁ ξ₂ ξ₃ : SmoothPeriodic}
    (h2 : floquetPencilCoeff σ k Vpp 0 ξ₂ = -floquetPencilCoeff σ k Vpp 1 ξ₁)
    (h3 : floquetPencilCoeff σ k Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k Vpp 1 ξ₂ - floquetPencilCoeff σ k Vpp 2 ξ₁) :
    periodicBilinForm ξ₁
      (-floquetPencilCoeff σ k Vpp 1 ξ₃ - floquetPencilCoeff σ k Vpp 2 ξ₂ -
        floquetPencilCoeff σ k Vpp 3 ξ₁) = 0 := by
  let M := floquetPencilCoeff σ k Vpp
  have hM1_self : periodicBilinForm ξ₂ (M 1 ξ₂) = 0 := by
    linarith [floquetPencilCoeff_one_skew σ k Vpp ξ₂ ξ₂,
      periodicBilinForm_isSymm.eq (M 1 ξ₂) ξ₂]
  have hM3_self : periodicBilinForm ξ₁ (M 3 ξ₁) = 0 := by
    linarith [floquetPencilCoeff_three_skew σ k Vpp ξ₁ ξ₁,
      periodicBilinForm_isSymm.eq (M 3 ξ₁) ξ₁]
  have hterm1 : periodicBilinForm ξ₁ (M 1 ξ₃) = -periodicBilinForm ξ₁ (M 2 ξ₂) := by
    calc
      periodicBilinForm ξ₁ (M 1 ξ₃)
          = -periodicBilinForm (M 1 ξ₁) ξ₃ := by
            linarith [floquetPencilCoeff_one_skew σ k Vpp ξ₁ ξ₃]
      _ = periodicBilinForm (M 0 ξ₂) ξ₃ := by
            rw [h2, map_neg, LinearMap.neg_apply]
      _ = periodicBilinForm ξ₂ (M 0 ξ₃) := floquetPencilCoeff_zero_symm σ k Vpp ξ₂ ξ₃
      _ = periodicBilinForm ξ₂ (-M 1 ξ₂ - M 2 ξ₁) := by rw [h3]
      _ = -periodicBilinForm ξ₂ (M 1 ξ₂) - periodicBilinForm ξ₂ (M 2 ξ₁) := by
            simp only [map_sub, map_neg]
      _ = -periodicBilinForm (M 2 ξ₂) ξ₁ := by
            rw [hM1_self, neg_zero, zero_sub, floquetPencilCoeff_two_symm σ k Vpp ξ₂ ξ₁]
      _ = -periodicBilinForm ξ₁ (M 2 ξ₂) := by rw [periodicBilinForm_isSymm.eq (M 2 ξ₂) ξ₁]
  simp only [map_sub, map_neg]
  change -periodicBilinForm ξ₁ (M 1 ξ₃) - periodicBilinForm ξ₁ (M 2 ξ₂) -
    periodicBilinForm ξ₁ (M 3 ξ₁) = 0
  rw [hterm1, hM3_self]; ring

/-- **Proposition 3.3 (automatic multiplicity 4)**: under `k ≠ 0` and simple kernel
`ker L(0) = ℝ ∙ ξ₁` (`ξ₁ ≠ 0`), any length-3 Jordan chain extends automatically to length 4. -/
theorem floquet_exists_jordanChain_four_of_three {σ k : ℝ} (hk : k ≠ 0)
    {Vpp ξ₁ ξ₂ ξ₃ : SmoothPeriodic} (hξ₁ : ξ₁ ≠ 0)
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) = Submodule.span ℝ {ξ₁})
    (h2 : floquetPencilCoeff σ k Vpp 0 ξ₂ = -floquetPencilCoeff σ k Vpp 1 ξ₁)
    (h3 : floquetPencilCoeff σ k Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k Vpp 1 ξ₂ - floquetPencilCoeff σ k Vpp 2 ξ₁) :
    ∃ ξ₄ : SmoothPeriodic,
      LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 4
        (floquetFourChain ξ₁ ξ₂ ξ₃ ξ₄) := by
  have h1 : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0 :=
    LinearMap.mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self ξ₁)
  obtain ⟨ξ₄, hξ₄⟩ := (fredholm_alternative_fourthOrderPeriodic hk hξ₁ hker
    (-floquetPencilCoeff σ k Vpp 1 ξ₃ - floquetPencilCoeff σ k Vpp 2 ξ₂ -
      floquetPencilCoeff σ k Vpp 3 ξ₁)).mpr (floquet_obstruction_three_pairing_zero h2 h3)
  exact ⟨ξ₄, (floquet_isPencilJordanChain_four_iff σ k Vpp _).mpr ⟨h1, h2, h3, hξ₄⟩⟩

/-- **Proposition 3.3 (`(3.13)`–`(3.14)`)**: combined summary for a smooth periodic family solving
`(3.2)` with simple kernel `ker L(0) = ℝ ∙ û_z`. -/
theorem proposition_3_3 {σ : ℝ} {V' V'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hk0 : k ≠ 0) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z))
    (hξ₁ : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk hu hper)}) :
    (∃ ξ : ℕ → SmoothPeriodic,
        ξ 0 = periodicDerivOp (smoothPeriodicSlice hk hu hper) ∧
        LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 2 ξ) ∧
    ((∃ ξ : ℕ → SmoothPeriodic,
        ξ 0 = periodicDerivOp (smoothPeriodicSlice hk hu hper) ∧
        LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 3 ξ) ↔
      deriv (fun k' ↦ periodicAction σ k' (û k')) k = 0) ∧
    (∀ ξ : ℕ → SmoothPeriodic,
      ξ 0 = periodicDerivOp (smoothPeriodicSlice hk hu hper) →
      LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 3 ξ →
      ∃ ξ' : ℕ → SmoothPeriodic,
        ξ' 0 = periodicDerivOp (smoothPeriodicSlice hk hu hper) ∧
        LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 4 ξ') := by
  refine ⟨?_, floquet_exists_jordanChain_three_iff_deriv_action_eq_zero hI hk hk0 hu hV' hper hres
    hVpp hξ₁ hker, ?_⟩
  · obtain ⟨ξ₂, hξ₂⟩ := floquet_exists_jordanChain_two hk0 hξ₁ hker
    exact ⟨floquetTwoChain (periodicDerivOp (smoothPeriodicSlice hk hu hper)) ξ₂, rfl, hξ₂⟩
  · intro ξ h0 h3
    have h2' : floquetPencilCoeff σ k Vpp 0 (ξ 1) =
        -floquetPencilCoeff σ k Vpp 1 (periodicDerivOp (smoothPeriodicSlice hk hu hper)) := by
      have hm := (LinearMap.isPencilJordanChain_succ_iff _ 1 ξ).mp (h3.mono (by omega)) |>.2
      simpa [LinearMap.pencilJordanObstruction_apply, h0] using hm
    have h3' : floquetPencilCoeff σ k Vpp 0 (ξ 2) =
        -floquetPencilCoeff σ k Vpp 1 (ξ 1) -
          floquetPencilCoeff σ k Vpp 2 (periodicDerivOp (smoothPeriodicSlice hk hu hper)) := by
      have hm := (LinearMap.isPencilJordanChain_succ_iff _ 2 ξ).mp h3 |>.2
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [LinearMap.pencilJordanObstruction_apply, hIcc] at hm
      simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
        Finset.sum_singleton, show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, h0] at hm
      rw [hm]; abel
    obtain ⟨ξ₄, hξ₄⟩ := floquet_exists_jordanChain_four_of_three hk0 hξ₁ hker h2' h3'
    exact ⟨floquetFourChain (periodicDerivOp (smoothPeriodicSlice hk hu hper)) (ξ 1) (ξ 2) ξ₄,
      rfl, hξ₄⟩

/-- Dispersion / termination coefficient `𝒦` (`(3.15)`–`(3.16)`), defined as
`⟪ξ₁, M₁ ξ₄ + M₂ ξ₃ + M₃ ξ₂ + M₄ ξ₁⟫ = -⟪ξ₁, obs₄(M, ξ)⟫`. -/
noncomputable def floquetTerminationCoeff (σ k : ℝ) (ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) : ℝ :=
  periodicBilinForm ξ₁
    (floquetPencilCoeff σ k 0 1 ξ₄ + floquetPencilCoeff σ k 0 2 ξ₃ +
      floquetPencilCoeff σ k 0 3 ξ₂ + floquetPencilCoeff σ k 0 4 ξ₁)

theorem floquetTerminationCoeff_def (σ k : ℝ) :
    floquetTerminationCoeff σ k = fun ξ₁ ξ₂ ξ₃ ξ₄ ↦
      periodicBilinForm ξ₁
        (floquetPencilCoeff σ k 0 1 ξ₄ + floquetPencilCoeff σ k 0 2 ξ₃ +
          floquetPencilCoeff σ k 0 3 ξ₂ + floquetPencilCoeff σ k 0 4 ξ₁) := by rfl

@[simp] theorem floquetTerminationCoeff_apply (σ k : ℝ) (ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) :
    floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ =
      periodicBilinForm ξ₁
        (floquetPencilCoeff σ k 0 1 ξ₄ + floquetPencilCoeff σ k 0 2 ξ₃ +
          floquetPencilCoeff σ k 0 3 ξ₂ + floquetPencilCoeff σ k 0 4 ξ₁) := by rfl

theorem floquetTerminationCoeff_eq_neg_obstruction (σ k : ℝ) (Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic) :
    floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ =
      -periodicBilinForm ξ₁
        (LinearMap.pencilJordanObstruction (floquetPencilCoeff σ k Vpp) 4
          (floquetFourChain ξ₁ ξ₂ ξ₃ ξ₄)) := by
  rw [floquetTerminationCoeff_apply, LinearMap.pencilJordanObstruction_four]
  simp only [floquetFourChain_zero, floquetFourChain_one, floquetFourChain_two,
    floquetFourChain_three]
  rw [← (periodicBilinForm ξ₁).map_neg]
  have h1 : floquetPencilCoeff σ k Vpp 1 = floquetPencilCoeff σ k 0 1 := rfl
  have h2 : floquetPencilCoeff σ k Vpp 2 = floquetPencilCoeff σ k 0 2 := rfl
  have h3 : floquetPencilCoeff σ k Vpp 3 = floquetPencilCoeff σ k 0 3 := rfl
  have h4 : floquetPencilCoeff σ k Vpp 4 = floquetPencilCoeff σ k 0 4 := rfl
  rw [h1, h2, h3, h4]
  congr 1
  abel

/-- **Integration-by-parts formula `(3.16)`** for `𝒦` when `ξ₁ = û_z`. -/
theorem floquetTerminationCoeff_eq_ibp (σ k : ℝ) (û ξ₂ ξ₃ ξ₄ : SmoothPeriodic) :
    floquetTerminationCoeff σ k (periodicDerivOp û) ξ₂ ξ₃ ξ₄ =
      -4 * k ^ 3 * periodicInnerProd (iteratedDeriv 4 û.1) ξ₄.1 -
      2 * σ * k * periodicInnerProd (iteratedDeriv 2 û.1) ξ₄.1 +
      6 * k ^ 2 * periodicInnerProd (iteratedDeriv 3 û.1) ξ₃.1 +
      σ * periodicInnerProd (deriv û.1) ξ₃.1 -
      4 * k * periodicInnerProd (iteratedDeriv 2 û.1) ξ₂.1 +
      periodicInnerProd (deriv û.1) (deriv û.1) := by
  rw [floquetTerminationCoeff_apply]
  simp only [floquetPencilCoeff_one, floquetPencilCoeff_two, floquetPencilCoeff_three,
    floquetPencilCoeff_four, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, smul_eq_mul]
  have hcoe : (periodicDerivOp û).1 = deriv û.1 := rfl
  have h3 : periodicBilinForm (periodicDerivOp û) (periodicIteratedDerivOp 3 ξ₄) =
      -periodicInnerProd (iteratedDeriv 4 û.1) ξ₄.1 := by
    rw [← neg_neg (periodicBilinForm (periodicDerivOp û) _),
      ← periodicBilinForm_iteratedDeriv3_left, periodicBilinForm_apply]
    change -periodicInnerProd (iteratedDeriv 3 (periodicDerivOp û).1) ξ₄.1 = _
    rw [hcoe, ← iteratedDeriv_succ' (n := 3) (f := û.1)]
  have h1 : ∀ f : SmoothPeriodic, periodicBilinForm (periodicDerivOp û) (periodicDerivOp f) =
      -periodicInnerProd (iteratedDeriv 2 û.1) f.1 := fun f ↦ by
    rw [← neg_neg (periodicBilinForm (periodicDerivOp û) _),
      ← periodicBilinForm_deriv_left, periodicBilinForm_apply]
    change -periodicInnerProd (deriv (periodicDerivOp û).1) f.1 = _
    rw [hcoe, ← iteratedDeriv_one (f := û.1), ← iteratedDeriv_succ]
  have h2 : periodicBilinForm (periodicDerivOp û) (periodicIteratedDerivOp 2 ξ₃) =
      periodicInnerProd (iteratedDeriv 3 û.1) ξ₃.1 := by
    rw [← periodicBilinForm_iteratedDeriv2_left, periodicBilinForm_apply]
    change periodicInnerProd (iteratedDeriv 2 (periodicDerivOp û).1) ξ₃.1 = _
    rw [hcoe, ← iteratedDeriv_succ' (n := 2) (f := û.1)]
  rw [h3, h1 ξ₄, h2, h1 ξ₂, periodicBilinForm_apply, periodicBilinForm_apply, hcoe]; ring

/-- **Gauge invariance of `𝒦`**: under `ker L(0) = ℝ ∙ ξ₁`, `floquetTerminationCoeff` takes the
same value for every length-4 Jordan chain `(ξ₁, ξ₂', ξ₃', ξ₄')` starting at `ξ₁`. -/
theorem floquetTerminationCoeff_gauge_invariant {σ k : ℝ}
    {Vpp ξ₁ ξ₂ ξ₃ ξ₄ ξ₂' ξ₃' ξ₄' : SmoothPeriodic}
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) = Submodule.span ℝ {ξ₁})
    (h2 : floquetPencilCoeff σ k Vpp 0 ξ₂ = -floquetPencilCoeff σ k Vpp 1 ξ₁)
    (h3 : floquetPencilCoeff σ k Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k Vpp 1 ξ₂ - floquetPencilCoeff σ k Vpp 2 ξ₁)
    (h4 : floquetPencilCoeff σ k Vpp 0 ξ₄ =
      -floquetPencilCoeff σ k Vpp 1 ξ₃ - floquetPencilCoeff σ k Vpp 2 ξ₂ -
        floquetPencilCoeff σ k Vpp 3 ξ₁)
    (h2' : floquetPencilCoeff σ k Vpp 0 ξ₂' = -floquetPencilCoeff σ k Vpp 1 ξ₁)
    (h3' : floquetPencilCoeff σ k Vpp 0 ξ₃' =
      -floquetPencilCoeff σ k Vpp 1 ξ₂' - floquetPencilCoeff σ k Vpp 2 ξ₁)
    (h4' : floquetPencilCoeff σ k Vpp 0 ξ₄' =
      -floquetPencilCoeff σ k Vpp 1 ξ₃' - floquetPencilCoeff σ k Vpp 2 ξ₂' -
        floquetPencilCoeff σ k Vpp 3 ξ₁) :
    floquetTerminationCoeff σ k ξ₁ ξ₂' ξ₃' ξ₄' =
      floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ := by
  have hinv := LinearMap.pencilJordanObstruction_four_pairing_eq periodicBilinForm_isSymm
    (floquetPencilCoeff_zero_symm σ k Vpp) hker h2 h3 h4 h2' h3' h4'
  rw [floquetTerminationCoeff_eq_neg_obstruction σ k Vpp,
    floquetTerminationCoeff_eq_neg_obstruction σ k Vpp,
    LinearMap.pencilJordanObstruction_four, LinearMap.pencilJordanObstruction_four]
  simpa only [floquetFourChain_zero, floquetFourChain_one, floquetFourChain_two,
    floquetFourChain_three, neg_inj] using hinv

/-- **Termination at length 4 iff `𝒦 ≠ 0`** (`(3.15)`–`(3.16)`). -/
theorem floquet_maximalJordanChain_four_iff_terminationCoeff_ne_zero {σ k : ℝ} (hk : k ≠ 0)
    {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic} (hξ₁ : ξ₁ ≠ 0)
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) = Submodule.span ℝ {ξ₁})
    (h2 : floquetPencilCoeff σ k Vpp 0 ξ₂ = -floquetPencilCoeff σ k Vpp 1 ξ₁)
    (h3 : floquetPencilCoeff σ k Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k Vpp 1 ξ₂ - floquetPencilCoeff σ k Vpp 2 ξ₁)
    (h4 : floquetPencilCoeff σ k Vpp 0 ξ₄ =
      -floquetPencilCoeff σ k Vpp 1 ξ₃ - floquetPencilCoeff σ k Vpp 2 ξ₂ -
        floquetPencilCoeff σ k Vpp 3 ξ₁) :
    (¬ ∃ ξ : ℕ → SmoothPeriodic,
        ξ 0 = ξ₁ ∧ LinearMap.IsPencilJordanChain (floquetPencilCoeff σ k Vpp) 5 ξ) ↔
      floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ ≠ 0 := by
  rw [floquet_isMaximalJordanChain_four_iff hk hξ₁ hker h2 h3 h4,
    floquetTerminationCoeff_eq_neg_obstruction σ k Vpp, LinearMap.pencilJordanObstruction_four,
    neg_ne_zero]
  simp only [floquetFourChain_zero, floquetFourChain_one, floquetFourChain_two,
    floquetFourChain_three]

/-- Concrete `SmoothPeriodic` non-vacuity witness on `û(z) = cos z` for `σ = 1, k = 1, Vpp = 0`. -/
theorem cos_smoothPeriodic_witness :
    let cosP : SmoothPeriodic :=
      ⟨Real.cos, mem_smoothPeriodic.mpr ⟨Real.contDiff_cos, Real.cos_periodic⟩⟩
    (∀ z, rescaledFourthOrderResidual 1 (fun _ ↦ 0) 1 cosP.1 z = 0) ∧
    floquetPencilCoeff 1 1 0 0 (periodicDerivOp cosP) = 0 ∧
    periodicDerivOp cosP ≠ 0 ∧
    floquetTerminationCoeff 1 1 (periodicDerivOp cosP) 0 0 0 = 1 / 2 := by
  intro cosP
  have hdcos : deriv Real.cos = fun z ↦ -Real.sin z := funext fun _ ↦ Real.deriv_cos
  have hc2 : iteratedDeriv 2 Real.cos = fun z ↦ -Real.cos z := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdcos]; exact (Real.hasDerivAt_sin z).neg.deriv
  have hc4 : iteratedDeriv 4 Real.cos = Real.cos := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hc2]
    have h1 : deriv (fun w ↦ -Real.cos w) = Real.sin := funext fun w ↦ by simp
    rw [h1, Real.deriv_sin]
  have hres : ∀ z, rescaledFourthOrderResidual 1 (fun _ ↦ 0) 1 cosP.1 z = 0 := fun z ↦ by
    simp only [rescaledFourthOrderResidual_apply, cosP, hc4, hc2]; ring
  have hker : floquetPencilCoeff 1 1 0 0 (periodicDerivOp cosP) = 0 :=
    floquetPencilCoeff_zero_deriv_eq_zero (V' := fun _ ↦ 0) (V'' := fun _ ↦ 0)
      (fun y ↦ hasDerivAt_const y 0) (fun _ ↦ rfl) hres
  have hne : periodicDerivOp cosP ≠ 0 := fun h ↦ by
    have hval := congrFun (congrArg Subtype.val h) (Real.pi / 2)
    simp [cosP, Real.deriv_cos, Real.sin_pi_div_two] at hval
  have hK : floquetTerminationCoeff 1 1 (periodicDerivOp cosP) 0 0 0 = 1 / 2 := by
    rw [floquetTerminationCoeff_eq_ibp]
    have hzero : ∀ f : ℝ → ℝ, periodicInnerProd f (0 : SmoothPeriodic).1 = 0 := fun f ↦ by
      simp [periodicInnerProd_apply]
    simp_rw [hzero]
    simp only [mul_zero, sub_zero, add_zero, periodicInnerProd_apply]
    have hsin : ∀ z, deriv cosP.1 z * deriv cosP.1 z = Real.sin z ^ 2 := fun z ↦ by
      simp [cosP, Real.deriv_cos, sq]
    simp_rw [hsin]
    rw [integral_sin_sq, Real.sin_zero, Real.sin_two_pi]
    field_simp [Real.pi_ne_zero]
    ring
  exact ⟨hres, hker, hne, hK⟩

end FloquetJordanChains

end Papers.arxiv_2602_05680
