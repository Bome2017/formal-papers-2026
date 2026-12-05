module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_13234.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient

/-!
# Generators, Formal Adjoints, Linearity, and Slice Smoothness

Continuous-time infinitesimal generators (`B`, `R`, `E`, `S`, `A`), formal $L^2$ adjoints
(`B^*`, `R^*`, `E^*`, `S^*`, `A^*`), operator commutators, third-order BCH splitting defect
operators (`opS_cal`, `opSStar_cal`), slicewise `ContDiff` preservation, compact-support
preservation, and pointwise linearity for A. Sharma, *Switching Hamiltonian Monte Carlo for
sampling from mixture distributions* (`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.opB`, `opR`, `opE`, `opS`, `opA`, `commOp`, `opS_cal` and formal
  $L^2$ adjoints `opBStar`, `opRStar`, `opEStar`, `opSStar`, `opAStar`, `opSStar_cal`.
* `Papers.arxiv_2606_13234.contDiff_opB`, `contDiff_opBStar`, `contDiff_opS`,
  `contDiff_opSStar`, `contDiff_opR`, `contDiff_opE`.
* `Papers.arxiv_2606_13234.hasCompactSupport_opB`, `hasCompactSupport_opBStar`,
  `hasCompactSupport_opS`, `hasCompactSupport_opSStar`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 2 (lines 170–210) & Section 4 (lines 522–546): `opB`, `opR`, `opE`, `opS`, `opA`,
  `opBStar`, `opRStar`, `opEStar`, `opSStar`, `opAStar`, `commOp`.
* Section 4 (line 605) & Section 5 (lines 1264, 1307): `opS_cal` and `opSStar_cal`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace MatrixOrder ContDiff Gradient ENNReal
namespace Papers.arxiv_2606_13234

/-! ### 1. Operators, Formal Adjoints, Linearity, and Slice Smoothness -/

section Operators
variable {d m : ℕ}

/-- Kinetic/force generator `(B f)((x, v), i) = -⟪∇ U_i(x), ∇_v f((x, v), i)⟫`. -/
def opB (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (f : RegimeState d m → ℝ)
    (z : RegimeState d m) : ℝ :=
  -⟪gradient (U z.2) z.1.1, gradient (fun w ↦ f ((z.1.1, w), z.2)) z.1.2⟫_ℝ
/-- Definitional unfolding of `opB`. -/
theorem opB_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (f : RegimeState d m → ℝ)
    (z : RegimeState d m) : opB U f z =
    -⟪gradient (U z.2) z.1.1, gradient (fun w ↦ f ((z.1.1, w), z.2)) z.1.2⟫_ℝ := rfl
/-- Pointwise evaluation of `opB`. -/
@[simp, grind =] theorem opB_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opB U f (p, i) = -⟪gradient (U i) p.1, gradient (fun w ↦ f ((p.1, w), i)) p.2⟫_ℝ := rfl

/-- Velocity refreshment operator `(R f)((x, v), i) = ∫ f((x, cos φ • v + sin φ • z), i) dγ(z)`. -/
def opR (φ : ℝ) (f : RegimeState d m → ℝ) (z : RegimeState d m) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d), f ((z.1.1, Real.cos φ • z.1.2 + Real.sin φ • w), z.2)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
/-- Definitional unfolding of `opR`. -/
theorem opR_def (φ : ℝ) (f : RegimeState d m → ℝ) (z : RegimeState d m) : opR φ f z =
    ∫ w : EuclideanSpace ℝ (Fin d), f ((z.1.1, Real.cos φ • z.1.2 + Real.sin φ • w), z.2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := rfl
/-- Pointwise evaluation of `opR`. -/
@[simp, grind =] theorem opR_apply (φ : ℝ) (f : RegimeState d m → ℝ) (p : PhaseSpace d)
    (i : Fin m) : opR φ f (p, i) = ∫ w : EuclideanSpace ℝ (Fin d),
    f ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := rfl

/-- Free-transport and randomized-velocity generator `E`. -/
def opE (φ lam : ℝ) (f : RegimeState d m → ℝ) (z : RegimeState d m) : ℝ :=
  ⟪z.1.2, gradient (fun y ↦ f ((y, z.1.2), z.2)) z.1.1⟫_ℝ + lam * (opR φ f z - f z)
/-- Definitional unfolding of `opE`. -/
theorem opE_def (φ lam : ℝ) (f : RegimeState d m → ℝ) (z : RegimeState d m) : opE φ lam f z =
    ⟪z.1.2, gradient (fun y ↦ f ((y, z.1.2), z.2)) z.1.1⟫_ℝ + lam * (opR φ f z - f z) := rfl
/-- Pointwise evaluation of `opE`. -/
@[simp, grind =] theorem opE_apply (φ lam : ℝ) (f : RegimeState d m → ℝ) (p : PhaseSpace d)
    (i : Fin m) : opE φ lam f (p, i) =
    ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ + lam * (opR φ f (p, i) - f (p, i)) := rfl

/-- Regime-switching Markov generator `(S f)((x, v), i) = ∑ j, Q(x)_{ij} f((x, v), j)`. -/
def opS (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (f : RegimeState d m → ℝ)
    (z : RegimeState d m) : ℝ := ∑ j : Fin m, Q z.1.1 z.2 j * f (z.1, j)
/-- Definitional unfolding of `opS`. -/
theorem opS_def (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f : RegimeState d m → ℝ) (z : RegimeState d m) :
    opS Q f z = ∑ j : Fin m, Q z.1.1 z.2 j * f (z.1, j) := rfl
/-- Pointwise evaluation of `opS`. -/
@[simp, grind =] theorem opS_apply (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opS Q f (p, i) = ∑ j : Fin m, Q p.1 i j * f (p, j) := rfl
/-- Departure-rate expansion of `opS` for a Markov switching rate matrix `Q`. -/
theorem opS_eq_sub_departure {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsMarkovSwitchingMatrix Q) (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opS Q f (p, i) = -Matrix.departureRate (Q p.1) i * f (p, i) +
      ∑ j ∈ Finset.univ.erase i, Q p.1 i j * f (p, j) := by
  classical
  rw [opS_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    (hQ p.1).diag_eq_neg_departureRate i, neg_mul]

/-- Full switching HMC infinitesimal generator `A = B + E + S`. -/
def opA (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d) →
    Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ) (f : RegimeState d m → ℝ) (z : RegimeState d m) : ℝ :=
  opB U f z + opE φ lam f z + opS Q f z
/-- Definitional unfolding of `opA`. -/
theorem opA_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d) →
    Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ) (f : RegimeState d m → ℝ) (z : RegimeState d m) :
    opA U Q φ lam f z = opB U f z + opE φ lam f z + opS Q f z := rfl
/-- Pointwise evaluation of `opA`. -/
@[simp, grind =] theorem opA_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opA U Q φ lam f (p, i) = opB U f (p, i) + opE φ lam f (p, i) + opS Q f (p, i) := rfl

/-- Operator commutator `[T₁, T₂] f = T₁ (T₂ f) - T₂ (T₁ f)`. -/
def commOp {X : Type*} (T₁ T₂ : (X → ℝ) → (X → ℝ)) (f : X → ℝ) : X → ℝ := T₁ (T₂ f) - T₂ (T₁ f)
/-- Definitional unfolding of `commOp`. -/
theorem commOp_def {X : Type*} (T₁ T₂ : (X → ℝ) → (X → ℝ)) (f : X → ℝ) :
    commOp T₁ T₂ f = T₁ (T₂ f) - T₂ (T₁ f) := rfl
/-- Pointwise evaluation of `commOp`. -/
@[simp, grind =] theorem commOp_apply {X : Type*} (T₁ T₂ : (X → ℝ) → (X → ℝ))
    (f : X → ℝ) (x : X) : commOp T₁ T₂ f x = T₁ (T₂ f) x - T₂ (T₁ f) x := rfl

/-- Third-order BCH splitting defect operator for the symmetric splitting `(S, E, B)`. -/
def opS_cal (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (f : RegimeState d m → ℝ) : RegimeState d m → ℝ :=
  (1 / 12 : ℝ) • commOp (opB U) (commOp (opB U) (opE φ lam)) f -
  (1 / 24 : ℝ) • commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f +
  (1 / 12 : ℝ) • commOp (fun h ↦ opB U h + opE φ lam h) (commOp (fun h ↦ opB U h + opE φ lam h)
    (opS Q)) f - (1 / 24 : ℝ) • commOp (opS Q) (commOp (opS Q)
      (fun h ↦ opB U h + opE φ lam h)) f
/-- Definitional unfolding of `opS_cal`. -/
theorem opS_cal_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d) →
    Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ) (f : RegimeState d m → ℝ) : opS_cal U Q φ lam f =
    (1 / 12 : ℝ) • commOp (opB U) (commOp (opB U) (opE φ lam)) f -
    (1 / 24 : ℝ) • commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f +
    (1 / 12 : ℝ) • commOp (fun h ↦ opB U h + opE φ lam h) (commOp (fun h ↦ opB U h + opE φ lam h)
      (opS Q)) f - (1 / 24 : ℝ) • commOp (opS Q) (commOp (opS Q)
        (fun h ↦ opB U h + opE φ lam h)) f := rfl
/-- Pointwise evaluation of `opS_cal`. -/
@[simp, grind =] theorem opS_cal_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (f : RegimeState d m → ℝ) (z : RegimeState d m) : opS_cal U Q φ lam f z =
    (1 / 12 : ℝ) * commOp (opB U) (commOp (opB U) (opE φ lam)) f z -
    (1 / 24 : ℝ) * commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f z +
    (1 / 12 : ℝ) * commOp (fun h ↦ opB U h + opE φ lam h) (commOp (fun h ↦ opB U h + opE φ lam h)
      (opS Q)) f z - (1 / 24 : ℝ) * commOp (opS Q) (commOp (opS Q)
        (fun h ↦ opB U h + opE φ lam h)) f z := rfl

/-- Formal $L^2$ adjoint of `opB`: `(B^* g)((x, v), i) = ⟪∇ U_i(x), ∇_v g((x, v), i)⟫`. -/
def opBStar (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (g : RegimeState d m → ℝ)
    (z : RegimeState d m) : ℝ :=
  ⟪gradient (U z.2) z.1.1, gradient (fun w ↦ g ((z.1.1, w), z.2)) z.1.2⟫_ℝ
/-- Definitional unfolding of `opBStar`. -/
theorem opBStar_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (g : RegimeState d m → ℝ)
    (z : RegimeState d m) : opBStar U g z =
    ⟪gradient (U z.2) z.1.1, gradient (fun w ↦ g ((z.1.1, w), z.2)) z.1.2⟫_ℝ := rfl
/-- Pointwise evaluation of `opBStar`. -/
@[simp, grind =] theorem opBStar_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opBStar U g (p, i) = ⟪gradient (U i) p.1, gradient (fun w ↦ g ((p.1, w), i)) p.2⟫_ℝ := rfl
/-- Skew-symmetry identity `opBStar U g z = -opB U g z`. -/
theorem opBStar_eq_neg_opB (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (g : RegimeState d m → ℝ)
    (z : RegimeState d m) : opBStar U g z = -opB U g z := by simp [opBStar_def, opB_def]

/-- Formal $L^2$ adjoint of `opR` on velocity space. -/
def opRStar (φ : ℝ) (g : RegimeState d m → ℝ) (z : RegimeState d m) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sin φ) ^ (-(d : ℝ)) * ∫ w : EuclideanSpace ℝ (Fin d),
    g ((z.1.1, w), z.2) * Real.exp (-‖z.1.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))
/-- Definitional unfolding of `opRStar`. -/
theorem opRStar_def (φ : ℝ) (g : RegimeState d m → ℝ) (z : RegimeState d m) : opRStar φ g z =
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sin φ) ^ (-(d : ℝ)) * ∫ w : EuclideanSpace ℝ (Fin d),
      g ((z.1.1, w), z.2) * Real.exp (-‖z.1.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2)) := rfl
/-- Pointwise evaluation of `opRStar`. -/
@[simp, grind =] theorem opRStar_apply (φ : ℝ) (g : RegimeState d m → ℝ) (p : PhaseSpace d)
    (i : Fin m) : opRStar φ g (p, i) = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sin φ) ^ (-(d : ℝ))
    * ∫ w : EuclideanSpace ℝ (Fin d),
      g ((p.1, w), i) * Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2)) := rfl

/-- Formal $L^2$ adjoint of `opE`. -/
def opEStar (φ lam : ℝ) (g : RegimeState d m → ℝ) (z : RegimeState d m) : ℝ :=
  -⟪z.1.2, gradient (fun y ↦ g ((y, z.1.2), z.2)) z.1.1⟫_ℝ + lam * (opRStar φ g z - g z)
/-- Definitional unfolding of `opEStar`. -/
theorem opEStar_def (φ lam : ℝ) (g : RegimeState d m → ℝ) (z : RegimeState d m) :
    opEStar φ lam g z =
    -⟪z.1.2, gradient (fun y ↦ g ((y, z.1.2), z.2)) z.1.1⟫_ℝ + lam * (opRStar φ g z - g z) := rfl
/-- Pointwise evaluation of `opEStar`. -/
@[simp, grind =] theorem opEStar_apply (φ lam : ℝ) (g : RegimeState d m → ℝ) (p : PhaseSpace d)
    (i : Fin m) : opEStar φ lam g (p, i) =
    -⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ + lam * (opRStar φ g (p, i) - g (p, i)) := rfl

/-- Formal $L^2$ adjoint of `opS`: `(S^* g)((x, v), i) = ∑ j, Q(x)_{ji} g((x, v), j)`. -/
def opSStar (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (g : RegimeState d m → ℝ)
    (z : RegimeState d m) : ℝ := ∑ j : Fin m, Q z.1.1 j z.2 * g (z.1, j)
/-- Definitional unfolding of `opSStar`. -/
theorem opSStar_def (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g : RegimeState d m → ℝ) (z : RegimeState d m) :
    opSStar Q g z = ∑ j : Fin m, Q z.1.1 j z.2 * g (z.1, j) := rfl
/-- Pointwise evaluation of `opSStar`. -/
@[simp, grind =] theorem opSStar_apply (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opSStar Q g (p, i) = ∑ j : Fin m, Q p.1 j i * g (p, j) := rfl
/-- Departure-rate expansion of `opSStar` for a Markov switching rate matrix `Q`. -/
theorem opSStar_eq_sub_departure {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsMarkovSwitchingMatrix Q) (g : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opSStar Q g (p, i) = -Matrix.departureRate (Q p.1) i * g (p, i) +
      ∑ j ∈ Finset.univ.erase i, Q p.1 j i * g (p, j) := by
  classical
  rw [opSStar_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    (hQ p.1).diag_eq_neg_departureRate i, neg_mul]

/-- Formal $L^2$ adjoint of the full switching HMC generator: `A^* = B^* + E^* + S^*`. -/
def opAStar (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d) →
    Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ) (g : RegimeState d m → ℝ) (z : RegimeState d m) : ℝ :=
  opBStar U g z + opEStar φ lam g z + opSStar Q g z
/-- Definitional unfolding of `opAStar`. -/
theorem opAStar_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d) →
    Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ) (g : RegimeState d m → ℝ) (z : RegimeState d m) :
    opAStar U Q φ lam g z = opBStar U g z + opEStar φ lam g z + opSStar Q g z := rfl
/-- Pointwise evaluation of `opAStar`. -/
@[simp, grind =] theorem opAStar_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (g : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) : opAStar U Q φ lam g (p, i) =
    opBStar U g (p, i) + opEStar φ lam g (p, i) + opSStar Q g (p, i) := rfl

/-- Formal $L^2$ adjoint of the third-order splitting defect operator `opS_cal`. -/
def opSStar_cal (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (g : RegimeState d m → ℝ) : RegimeState d m → ℝ :=
  (1 / 12 : ℝ) • commOp (opBStar U) (commOp (opBStar U) (opEStar φ lam)) g -
  (1 / 24 : ℝ) • commOp (opEStar φ lam) (commOp (opEStar φ lam) (opBStar U)) g +
  (1 / 12 : ℝ) • commOp (fun h ↦ opBStar U h + opEStar φ lam h)
    (commOp (fun h ↦ opBStar U h + opEStar φ lam h) (opSStar Q)) g -
  (1 / 24 : ℝ) • commOp (opSStar Q) (commOp (opSStar Q) (fun h ↦ opBStar U h + opEStar φ lam h)) g
/-- Definitional unfolding of `opSStar_cal`. -/
theorem opSStar_cal_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d) →
    Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ) (g : RegimeState d m → ℝ) : opSStar_cal U Q φ lam g =
    (1 / 12 : ℝ) • commOp (opBStar U) (commOp (opBStar U) (opEStar φ lam)) g -
    (1 / 24 : ℝ) • commOp (opEStar φ lam) (commOp (opEStar φ lam) (opBStar U)) g +
    (1 / 12 : ℝ) • commOp (fun h ↦ opBStar U h + opEStar φ lam h)
      (commOp (fun h ↦ opBStar U h + opEStar φ lam h) (opSStar Q)) g - (1 / 24 : ℝ) • commOp
        (opSStar Q) (commOp (opSStar Q) (fun h ↦ opBStar U h + opEStar φ lam h)) g := rfl
/-- Pointwise evaluation of `opSStar_cal`. -/
@[simp, grind =] theorem opSStar_cal_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (g : RegimeState d m → ℝ) (z : RegimeState d m) : opSStar_cal U Q φ lam g z =
    (1 / 12 : ℝ) * commOp (opBStar U) (commOp (opBStar U) (opEStar φ lam)) g z -
    (1 / 24 : ℝ) * commOp (opEStar φ lam) (commOp (opEStar φ lam) (opBStar U)) g z +
    (1 / 12 : ℝ) * commOp (fun h ↦ opBStar U h + opEStar φ lam h)
      (commOp (fun h ↦ opBStar U h + opEStar φ lam h) (opSStar Q)) g z - (1 / 24 : ℝ) * commOp
        (opSStar Q) (commOp (opSStar Q) (fun h ↦ opBStar U h + opEStar φ lam h)) g z := rfl

section LinearityAndSmoothness

private lemma gradient_fst_slice_eq {F : PhaseSpace d → ℝ} {p : PhaseSpace d}
    (hF : DifferentiableAt ℝ F p) : gradient (fun y ↦ F (y, p.2)) p.1 =
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ _ _)) := by
  rw [gradient]; congr 1
  exact (hF.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv

private lemma gradient_snd_slice_eq {F : PhaseSpace d → ℝ} {p : PhaseSpace d}
    (hF : DifferentiableAt ℝ F p) : gradient (fun w ↦ F (p.1, w)) p.2 =
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ _ _)) := by
  rw [gradient]; congr 1
  exact (hF.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

/-- `⟪b, ∇_x f((x, v), i)⟫` equals the directional derivative of `f(·, i)` along `(b, 0)`. -/
theorem inner_gradient_fst_slice_eq_fderiv {f : RegimeState d m → ℝ} {p : PhaseSpace d}
    {i : Fin m} (hf : DifferentiableAt ℝ (fun q ↦ f (q, i)) p) (b : EuclideanSpace ℝ (Fin d)) :
    ⟪b, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ = fderiv ℝ (fun q ↦ f (q, i)) p (b, 0) := by
  rw [gradient_fst_slice_eq hf, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

/-- `⟪a, ∇_v f((x, v), i)⟫` equals the directional derivative of `f(·, i)` along `(0, a)`. -/
theorem inner_gradient_snd_slice_eq_fderiv {f : RegimeState d m → ℝ} {p : PhaseSpace d}
    {i : Fin m} (hf : DifferentiableAt ℝ (fun q ↦ f (q, i)) p) (a : EuclideanSpace ℝ (Fin d)) :
    ⟪a, gradient (fun w ↦ f ((p.1, w), i)) p.2⟫_ℝ = fderiv ℝ (fun q ↦ f (q, i)) p (0, a) := by
  rw [gradient_snd_slice_eq hf, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

private lemma contDiff_dual_comp_fderiv {n : WithTop ℕ∞} {F : PhaseSpace d → ℝ}
    (hF : ContDiff ℝ (n + 1) F) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] PhaseSpace d) :
    ContDiff ℝ n fun p : PhaseSpace d ↦ (InnerProductSpace.toDual ℝ _).symm
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (PhaseSpace d) ℝ).flip L)
        (fderiv ℝ F p)) :=
  ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp (((ContinuousLinearMap.compL ℝ
    (EuclideanSpace ℝ (Fin d)) (PhaseSpace d) ℝ).flip L).contDiff)).comp (hF.fderiv_right le_rfl)

/-- `opB` preserves `ContDiff` regularity of order `n` under `ContDiff ℝ (n + 1)` on `U` and `f`. -/
theorem contDiff_opB {n : WithTop ℕ∞} {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : RegimeState d m → ℝ} (hU : ∀ i, ContDiff ℝ (n + 1) (U i))
    (hf : ∀ i, ContDiff ℝ (n + 1) (fun p ↦ f (p, i))) (i : Fin m) :
    ContDiff ℝ n (fun p : PhaseSpace d ↦ opB U f (p, i)) := by
  rw [show (fun p : PhaseSpace d ↦ opB U f (p, i)) = fun p ↦ -⟪gradient (U i) p.1,
      (InnerProductSpace.toDual ℝ _).symm (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (PhaseSpace d) ℝ).flip (ContinuousLinearMap.inr ℝ _ _)) (fderiv ℝ (fun q ↦ f (q, i)) p))⟫_ℝ
      from funext fun p ↦ by
        rw [opB_apply, gradient_snd_slice_eq ((hf i).differentiable (by simp) p)]; rfl]
  exact (((((hU i).gradient_right le_rfl).comp contDiff_fst).inner ℝ
    (contDiff_dual_comp_fderiv (hf i) (ContinuousLinearMap.inr ℝ _ _))).neg)

/-- `opBStar` preserves `ContDiff` regularity of order `n`. -/
theorem contDiff_opBStar {n : WithTop ℕ∞} {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : RegimeState d m → ℝ} (hU : ∀ i, ContDiff ℝ (n + 1) (U i))
    (hg : ∀ i, ContDiff ℝ (n + 1) (fun p ↦ g (p, i))) (i : Fin m) :
    ContDiff ℝ n (fun p : PhaseSpace d ↦ opBStar U g (p, i)) := by
  simpa only [opBStar_eq_neg_opB] using (contDiff_opB hU hg i).neg

/-- Smoothness of the velocity-gradient slice `p ↦ ⟪p.2, ∇_x f((p.1, p.2), i)⟫`. -/
theorem contDiff_inner_gradient_fst_slice {n : WithTop ℕ∞} {f : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ (n + 1) (fun p ↦ f (p, i))) (i : Fin m) :
    ContDiff ℝ n (fun p : PhaseSpace d ↦ ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ) := by
  rw [show (fun p : PhaseSpace d ↦ ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ) =
      fun p ↦ ⟪p.2, (InnerProductSpace.toDual ℝ _).symm (((ContinuousLinearMap.compL ℝ
        (EuclideanSpace ℝ (Fin d)) (PhaseSpace d) ℝ).flip (ContinuousLinearMap.inl ℝ _ _))
        (fderiv ℝ (fun q ↦ f (q, i)) p))⟫_ℝ from
      funext fun p ↦ by rw [gradient_fst_slice_eq ((hf i).differentiable (by simp) p)]; rfl]
  exact contDiff_snd.inner ℝ (contDiff_dual_comp_fderiv (hf i) (ContinuousLinearMap.inl ℝ _ _))

/-- `opS` preserves `ContDiff` regularity of order `n`. -/
theorem contDiff_opS {n : WithTop ℕ∞}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {f : RegimeState d m → ℝ}
    (hQ : ∀ i j, ContDiff ℝ n (fun x ↦ Q x i j)) (hf : ∀ j, ContDiff ℝ n (fun p ↦ f (p, j)))
    (i : Fin m) : ContDiff ℝ n (fun p : PhaseSpace d ↦ opS Q f (p, i)) := by
  simp only [opS_apply]; exact ContDiff.sum fun j _ ↦
    ((hQ i j).comp (contDiff_fst : ContDiff ℝ n (Prod.fst : PhaseSpace d → _))).mul (hf j)

/-- `opSStar` preserves `ContDiff` regularity of order `n`. -/
theorem contDiff_opSStar {n : WithTop ℕ∞}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {g : RegimeState d m → ℝ}
    (hQ : ∀ i j, ContDiff ℝ n (fun x ↦ Q x i j)) (hg : ∀ j, ContDiff ℝ n (fun p ↦ g (p, j)))
    (i : Fin m) : ContDiff ℝ n (fun p : PhaseSpace d ↦ opSStar Q g (p, i)) := by
  simp only [opSStar_apply]; exact ContDiff.sum fun j _ ↦
    ((hQ j i).comp (contDiff_fst : ContDiff ℝ n (Prod.fst : PhaseSpace d → _))).mul (hg j)

private def refreshMap (φ : ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).prod
    ((Real.cos φ) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)))

private lemma contDiff_integral_refreshMap_nat (φ : ℝ) (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : PhaseSpace d → G), ContDiff ℝ n F → HasCompactSupport F →
      ContDiff ℝ n (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        F (refreshMap φ p + (0, Real.sin φ • w)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hwc : ∀ p, Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      refreshMap φ p + (0, Real.sin φ • w) :=
    fun _ ↦ continuous_const.add (continuous_const.prodMk (continuous_const_smul (Real.sin φ)))
  induction n with
  | zero =>
      intro G _ _ _ F hF hsupp; rw [Nat.cast_zero, contDiff_zero]
      obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hF.continuous
      exact continuous_of_dominated (fun p ↦ (hF.continuous.comp (hwc p)).aestronglyMeasurable)
        (fun _ ↦ ae_of_all _ fun _ ↦ hC _) (integrable_const C)
        (ae_of_all _ fun _ ↦ hF.continuous.comp ((refreshMap φ).continuous.add continuous_const))
  | succ n ih =>
      intro G _ _ _ F hF hsupp
      have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.le_add_left 1 n)
      obtain ⟨C, hC⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous
        (hF1.continuous_fderiv one_ne_zero)
      obtain ⟨C0, hC0⟩ := hsupp.exists_bound_of_continuous hF1.continuous
      let preL := (ContinuousLinearMap.compL ℝ (PhaseSpace d) (PhaseSpace d) G).flip (refreshMap φ)
      let DF := fun q ↦ preL (fderiv ℝ F q)
      have hderiv : ∀ p, HasFDerivAt (fun p' ↦ ∫ w, F (refreshMap φ p' + (0, Real.sin φ • w)) ∂μ)
          (∫ w, DF (refreshMap φ p + (0, Real.sin φ • w)) ∂μ) p := fun p ↦
        hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F' := fun p' w ↦ DF (refreshMap φ p' + (0, Real.sin φ • w))) univ_mem
          (Eventually.of_forall fun p' ↦ (hF1.continuous.comp (hwc p')).aestronglyMeasurable)
          ((integrable_const C0).mono' (hF1.continuous.comp (hwc p)).aestronglyMeasurable
            (ae_of_all _ fun _ ↦ hC0 _))
          ((preL.continuous.comp (hF1.continuous_fderiv one_ne_zero)).comp
            (hwc p)).aestronglyMeasurable
          (ae_of_all _ fun _ _ _ ↦ ((fderiv ℝ F _).opNorm_comp_le (refreshMap φ)).trans
            (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
          (integrable_const (C * ‖refreshMap φ‖))
          (ae_of_all _ fun w p' _ ↦ (hF1.differentiable one_ne_zero _).hasFDerivAt.comp p'
            ((refreshMap φ).hasFDerivAt.add_const (0, Real.sin φ • w)))
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      exact ⟨fun p ↦ (hderiv p).differentiableAt, fun h ↦ absurd h (by simp),
        (funext fun p ↦ (hderiv p).fderiv) ▸ ih DF (preL.contDiff.comp (hF.fderiv_right
          (by norm_cast))) ((hsupp.fderiv ℝ).comp_left (map_zero preL))⟩

/-- `opR` preserves `ContDiff` regularity of order `n : ℕ∞` for compactly supported `C^n` `f`. -/
theorem contDiff_opR {n : ℕ∞} (φ : ℝ) {f : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ n (fun p ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p ↦ f (p, i))) (i : Fin m) :
    ContDiff ℝ n (fun p : PhaseSpace d ↦ opR φ f (p, i)) := by
  have heq : (fun p : PhaseSpace d ↦ opR φ f (p, i)) = fun p ↦ ∫ w,
      f (refreshMap φ p + (0, Real.sin φ • w), i) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    funext fun p ↦ by simp only [opR_apply]; exact integral_congr_ae (ae_of_all _ fun w ↦
      congrArg (fun q : PhaseSpace d ↦ f (q, i)) (by ext <;> simp [refreshMap]))
  rw [heq, contDiff_iff_forall_nat_le]
  exact fun k hk ↦ contDiff_integral_refreshMap_nat φ k (fun p ↦ f (p, i))
    ((hf i).of_le (by exact_mod_cast hk)) (hsupp i)

/-- `opE` preserves `ContDiff` regularity of order `n : ℕ` for compactly supported `C^(n+1)` `f`. -/
theorem contDiff_opE {n : ℕ} (φ lam : ℝ) {f : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ (n + 1 : ℕ) (fun p ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p ↦ f (p, i))) (i : Fin m) :
    ContDiff ℝ n (fun p : PhaseSpace d ↦ opE φ lam f (p, i)) := by
  simpa only [opE_apply] using (contDiff_inner_gradient_fst_slice (n := n)
    (fun j ↦ (hf j).of_le (by norm_cast)) i).add (contDiff_const.mul ((contDiff_opR (n := n) φ
      (fun j ↦ (hf j).of_le (by exact_mod_cast Nat.le_succ n)) hsupp i).sub
        ((hf i).of_le (by exact_mod_cast Nat.le_succ n))))

private lemma gradient_comp_eq_zero_of_notMem_tsupport {g : PhaseSpace d → ℝ}
    {s : EuclideanSpace ℝ (Fin d) → PhaseSpace d} (hs : Continuous s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : s x ∉ tsupport g) :
    gradient (fun t ↦ g (s t)) x = 0 := by
  have hf : (fun t ↦ g (s t)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport g).isOpen_compl.mem_nhds hx)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  rw [hf.gradient_eq, show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 from rfl,
    gradient_fun_const']

/-- `opB U f (·, i)` has compact support whenever `f (·, i)` has compact support. -/
theorem hasCompactSupport_opB (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    {f : RegimeState d m → ℝ} {i : Fin m}
    (hsupp : HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i))) :
    HasCompactSupport (fun p : PhaseSpace d ↦ opB U f (p, i)) :=
  hsupp.mono' fun p hp ↦ by
    by_contra hp_not
    rw [Function.mem_support, opB_apply] at hp
    have hgrad : gradient (fun w ↦ f ((p.1, w), i)) p.2 = 0 :=
      gradient_comp_eq_zero_of_notMem_tsupport (s := fun w ↦ (p.1, w))
        (continuous_const.prodMk continuous_id) hp_not
    rw [hgrad, inner_zero_right, neg_zero] at hp
    exact hp rfl

/-- `opBStar U g (·, i)` has compact support whenever `g (·, i)` has compact support. -/
theorem hasCompactSupport_opBStar (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    {g : RegimeState d m → ℝ} {i : Fin m}
    (hsupp : HasCompactSupport (fun p : PhaseSpace d ↦ g (p, i))) :
    HasCompactSupport (fun p : PhaseSpace d ↦ opBStar U g (p, i)) :=
  (hasCompactSupport_opB U hsupp).mono fun _ hp ↦ by simpa [opBStar_eq_neg_opB] using hp

/-- `p ↦ ⟪p.2, ∇_x f((p.1, p.2), i)⟫` has compact support whenever `f (·, i)` does. -/
theorem hasCompactSupport_inner_gradient_fst_slice {f : RegimeState d m → ℝ} {i : Fin m}
    (hsupp : HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i))) :
    HasCompactSupport (fun p : PhaseSpace d ↦ ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ) :=
  hsupp.mono' fun p hp ↦ by
    by_contra hp_not
    rw [Function.mem_support] at hp
    have hgrad : gradient (fun y ↦ f ((y, p.2), i)) p.1 = 0 :=
      gradient_comp_eq_zero_of_notMem_tsupport (s := fun y ↦ (y, p.2))
        (continuous_id.prodMk continuous_const) hp_not
    rw [hgrad, inner_zero_right] at hp
    exact hp rfl

private lemma hasCompactSupport_finset_sum_aux {α ι : Type*} [TopologicalSpace α] [T2Space α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
  | insert a s ha ih =>
      exact (show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun x ↦ Finset.sum_insert ha) ▸ (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `opS Q f (·, i)` has compact support whenever every regime component `f (·, j)` does. -/
theorem hasCompactSupport_opS (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    {f : RegimeState d m → ℝ} (hsupp : ∀ j, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, j)))
    (i : Fin m) : HasCompactSupport (fun p : PhaseSpace d ↦ opS Q f (p, i)) := by
  simpa only [opS_apply] using hasCompactSupport_finset_sum_aux Finset.univ fun j _ ↦
    show HasCompactSupport (fun p : PhaseSpace d ↦ Q p.1 i j * f (p, j)) from (hsupp j).mul_left

/-- `opSStar Q g (·, i)` has compact support whenever every regime component `g (·, j)` does. -/
theorem hasCompactSupport_opSStar (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    {g : RegimeState d m → ℝ} (hsupp : ∀ j, HasCompactSupport (fun p : PhaseSpace d ↦ g (p, j)))
    (i : Fin m) : HasCompactSupport (fun p : PhaseSpace d ↦ opSStar Q g (p, i)) := by
  simpa only [opSStar_apply] using hasCompactSupport_finset_sum_aux Finset.univ fun j _ ↦
    show HasCompactSupport (fun p : PhaseSpace d ↦ Q p.1 j i * g (p, j)) from (hsupp j).mul_left

/-- Pointwise additivity of `opS`. -/
theorem opS_add (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (f₁ f₂ :
    RegimeState d m → ℝ) (z : RegimeState d m) :
    opS Q (f₁ + f₂) z = opS Q f₁ z + opS Q f₂ z := by
  simp [opS_def, mul_add, Finset.sum_add_distrib]
/-- Pointwise homogeneity of `opS`. -/
theorem opS_smul (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (f : RegimeState d m → ℝ) (z : RegimeState d m) : opS Q (c • f) z = c * opS Q f z := by
  simp only [opS_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pointwise additivity of `opSStar`. -/
theorem opSStar_add (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g₁ g₂ : RegimeState d m → ℝ) (z : RegimeState d m) :
    opSStar Q (g₁ + g₂) z = opSStar Q g₁ z + opSStar Q g₂ z := by
  simp [opSStar_def, mul_add, Finset.sum_add_distrib]
/-- Pointwise homogeneity of `opSStar`. -/
theorem opSStar_smul (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (g : RegimeState d m → ℝ) (z : RegimeState d m) : opSStar Q (c • g) z = c * opSStar Q g z := by
  simp only [opSStar_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pointwise additivity of `opB` under velocity-slice differentiability. -/
theorem opB_add (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {f₁ f₂ : RegimeState d m → ℝ}
    {p : PhaseSpace d} {i : Fin m} (hf₁ : DifferentiableAt ℝ (fun w ↦ f₁ ((p.1, w), i)) p.2)
    (hf₂ : DifferentiableAt ℝ (fun w ↦ f₂ ((p.1, w), i)) p.2) :
    opB U (f₁ + f₂) (p, i) = opB U f₁ (p, i) + opB U f₂ (p, i) := by
  simp only [opB_apply, Pi.add_apply]; rw [show (fun w ↦ f₁ ((p.1, w), i) + f₂ ((p.1, w), i)) =
    (fun w ↦ f₁ ((p.1, w), i)) + (fun w ↦ f₂ ((p.1, w), i)) from rfl,
    TauCeti.gradient_add hf₁ hf₂, inner_add_right]; ring
/-- Pointwise homogeneity of `opB`. -/
theorem opB_smul (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (f : RegimeState d m → ℝ)
    (p : PhaseSpace d) (i : Fin m) : opB U (c • f) (p, i) = c * opB U f (p, i) := by
  simp only [opB_apply, Pi.smul_apply, smul_eq_mul]; rw [show (fun w ↦ c * f ((p.1, w), i)) =
    c • (fun w ↦ f ((p.1, w), i)) from rfl, TauCeti.gradient_const_smul, RCLike.conj_to_real,
    inner_smul_right]; ring
/-- Pointwise additivity of `opBStar` under velocity-slice differentiability. -/
theorem opBStar_add (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {g₁ g₂ : RegimeState d m → ℝ}
    {p : PhaseSpace d} {i : Fin m} (hg₁ : DifferentiableAt ℝ (fun w ↦ g₁ ((p.1, w), i)) p.2)
    (hg₂ : DifferentiableAt ℝ (fun w ↦ g₂ ((p.1, w), i)) p.2) :
    opBStar U (g₁ + g₂) (p, i) = opBStar U g₁ (p, i) + opBStar U g₂ (p, i) := by
  simp only [opBStar_eq_neg_opB, opB_add U hg₁ hg₂]; ring
/-- Pointwise homogeneity of `opBStar`. -/
theorem opBStar_smul (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (g : RegimeState d m → ℝ)
    (p : PhaseSpace d) (i : Fin m) : opBStar U (c • g) (p, i) = c * opBStar U g (p, i) := by
  simp only [opBStar_eq_neg_opB, opB_smul]; ring
/-- Pointwise additivity of `opR` under Gaussian integrability. -/
theorem opR_add (φ : ℝ) {f₁ f₂ : RegimeState d m → ℝ} {p : PhaseSpace d} {i : Fin m}
    (hf₁ : Integrable (fun w ↦ f₁ ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i))
      (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hf₂ : Integrable (fun w ↦ f₂ ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    opR φ (f₁ + f₂) (p, i) = opR φ f₁ (p, i) + opR φ f₂ (p, i) := by
  simpa only [opR_apply, Pi.add_apply] using integral_add hf₁ hf₂
/-- Pointwise homogeneity of `opR`. -/
theorem opR_smul (φ c : ℝ) (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opR φ (c • f) (p, i) = c * opR φ f (p, i) := by
  simpa only [opR_apply, Pi.smul_apply, smul_eq_mul] using
    integral_const_mul c (fun w ↦ f ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i))
/-- Pointwise additivity of `opRStar` under Lebesgue integrability against the Gaussian kernel. -/
theorem opRStar_add (φ : ℝ) {g₁ g₂ : RegimeState d m → ℝ} {p : PhaseSpace d} {i : Fin m}
    (hg₁ : Integrable (fun w ↦
      g₁ ((p.1, w), i) * Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) volume)
    (hg₂ : Integrable (fun w ↦
      g₂ ((p.1, w), i) * Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) volume) :
    opRStar φ (g₁ + g₂) (p, i) = opRStar φ g₁ (p, i) + opRStar φ g₂ (p, i) := by
  simp only [opRStar_apply, Pi.add_apply, add_mul, integral_add hg₁ hg₂, mul_add]
/-- Pointwise homogeneity of `opRStar`. -/
theorem opRStar_smul (φ c : ℝ) (g : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opRStar φ (c • g) (p, i) = c * opRStar φ g (p, i) := by
  simp only [opRStar_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
/-- Pointwise additivity of `opE`. -/
theorem opE_add (φ lam : ℝ) {f₁ f₂ : RegimeState d m → ℝ} {p : PhaseSpace d} {i : Fin m}
    (hx₁ : DifferentiableAt ℝ (fun y ↦ f₁ ((y, p.2), i)) p.1)
    (hx₂ : DifferentiableAt ℝ (fun y ↦ f₂ ((y, p.2), i)) p.1)
    (hr₁ : Integrable (fun w ↦ f₁ ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i))
      (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hr₂ : Integrable (fun w ↦ f₂ ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    opE φ lam (f₁ + f₂) (p, i) = opE φ lam f₁ (p, i) + opE φ lam f₂ (p, i) := by
  simp only [opE_apply, Pi.add_apply]; rw [show (fun y ↦ f₁ ((y, p.2), i) + f₂ ((y, p.2), i)) =
    (fun y ↦ f₁ ((y, p.2), i)) + (fun y ↦ f₂ ((y, p.2), i)) from rfl,
    TauCeti.gradient_add hx₁ hx₂, inner_add_right, opR_add φ hr₁ hr₂]; ring
/-- Pointwise homogeneity of `opE`. -/
theorem opE_smul (φ lam c : ℝ) (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opE φ lam (c • f) (p, i) = c * opE φ lam f (p, i) := by
  simp only [opE_apply, Pi.smul_apply, smul_eq_mul]; rw [show (fun y ↦ c * f ((y, p.2), i)) =
    c • (fun y ↦ f ((y, p.2), i)) from rfl, TauCeti.gradient_const_smul, RCLike.conj_to_real,
    inner_smul_right, opR_smul]; ring
/-- Pointwise additivity of `opEStar`. -/
theorem opEStar_add (φ lam : ℝ) {g₁ g₂ : RegimeState d m → ℝ} {p : PhaseSpace d} {i : Fin m}
    (hx₁ : DifferentiableAt ℝ (fun y ↦ g₁ ((y, p.2), i)) p.1)
    (hx₂ : DifferentiableAt ℝ (fun y ↦ g₂ ((y, p.2), i)) p.1)
    (hr₁ : Integrable (fun w ↦
      g₁ ((p.1, w), i) * Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) volume)
    (hr₂ : Integrable (fun w ↦
      g₂ ((p.1, w), i) * Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) volume) :
    opEStar φ lam (g₁ + g₂) (p, i) = opEStar φ lam g₁ (p, i) + opEStar φ lam g₂ (p, i) := by
  simp only [opEStar_apply, Pi.add_apply]; rw [show (fun y ↦ g₁ ((y, p.2), i) + g₂ ((y, p.2), i)) =
    (fun y ↦ g₁ ((y, p.2), i)) + (fun y ↦ g₂ ((y, p.2), i)) from rfl,
    TauCeti.gradient_add hx₁ hx₂, inner_add_right, opRStar_add φ hr₁ hr₂]; ring
/-- Pointwise homogeneity of `opEStar`. -/
theorem opEStar_smul (φ lam c : ℝ) (g : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opEStar φ lam (c • g) (p, i) = c * opEStar φ lam g (p, i) := by
  simp only [opEStar_apply, Pi.smul_apply, smul_eq_mul]; rw [show (fun y ↦ c * g ((y, p.2), i)) =
    c • (fun y ↦ g ((y, p.2), i)) from rfl, TauCeti.gradient_const_smul, RCLike.conj_to_real,
    inner_smul_right, opRStar_smul]; ring

end LinearityAndSmoothness
end Operators
end Papers.arxiv_2606_13234
