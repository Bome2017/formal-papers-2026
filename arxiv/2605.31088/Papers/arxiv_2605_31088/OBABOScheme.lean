module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2605_31088.DiffeoBounds
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# The OBABO Splitting Scheme and Coalescence Total Variation Bounds

Formalization of Section 3.1 and the general coalescence map framework of Section 3.2 of
`arXiv:2605.31088` (*On couplings for kinetic Langevin diffusions* by Nawaf Bou-Rabee,
Sonja Cox, and Roy Schieven) under standard Lean axioms.

## Main declarations

* `ouFlow`, `potentialFlow`, `kineticFlow`, `verletFlow`: elementary Ornstein--Uhlenbeck,
  potential, kinetic, and velocity Verlet splitting flows.
* `obaboA`, `obaboL`, `obaboLInv`, `obaboL_mul_obaboLInv`, `obaboLInv_mul_obaboL`,
  `isUnit_det_obaboA`, `isUnit_det_obaboL`: OBABO transition and noise matrices and their
  invertibility properties.
* `obaboStep`, `obaboStep_posPart`, `obaboStep_velPart`, `obaboStep_eq_linear_add_grad`,
  `obaboStep_diffeo`: single-step OBABO map, explicit component formulas, linear-plus-gradient
  representation, and $C^1$ diffeomorphism property (Lemma 3.1).
* `obaboMultiStep`, `obaboLaw`, `obaboKernel`, `obaboMeasureLaw`,
  `obaboMeasureLaw_eq_markovChainLaw`: multi-step OBABO evolution, Markov transition kernel,
  and equivalence with the canonical `TauCeti.Probability.markovChainLaw` marginal.
* `IsCoalescenceMap`, `dTV_obaboLaw_le_of_isCoalescenceMap`,
  `dTV_obaboLaw_le_of_diffeo_coalescenceMap`: general coalescence maps and Pinsker/Stein total
  variation bounds (Definition 3.6, Lemmas 3.7--3.8).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_31088

/-! ### 1. Elementary Flows and OBABO Matrices -/

section FlowsAndMatrices

/-- Exact-in-law time-$h$ Ornstein--Uhlenbeck velocity update $O_h(a)(x, v)$. -/
@[expose] def ouFlow {d : ℕ} (γ h : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (z : PhaseSpace d) : PhaseSpace d :=
  mkPhase (posPart z) (Real.exp (-γ * h) • velPart z + √(1 - Real.exp (-2 * γ * h)) • a)

theorem ouFlow_def {d : ℕ} (γ h : ℝ) (a : EuclideanSpace ℝ (Fin d)) (z : PhaseSpace d) :
    ouFlow γ h a z =
      mkPhase (posPart z)
        (Real.exp (-γ * h) • velPart z + √(1 - Real.exp (-2 * γ * h)) • a) := rfl

/-- Exact time-$h$ potential momentum kick $\theta_h^{(\mathrm{B})}(x, v)$. -/
@[expose] def potentialFlow {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  mkPhase (posPart z) (velPart z - h • gradU (posPart z))

theorem potentialFlow_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) :
    potentialFlow gradU h z = mkPhase (posPart z) (velPart z - h • gradU (posPart z)) := rfl

/-- Exact time-$h$ free kinetic drift $\theta_h^{(\mathrm{A})}(x, v)$. -/
@[expose] def kineticFlow {d : ℕ} (h : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  mkPhase (posPart z + h • velPart z) (velPart z)

theorem kineticFlow_def {d : ℕ} (h : ℝ) (z : PhaseSpace d) :
    kineticFlow h z = mkPhase (posPart z + h • velPart z) (velPart z) := rfl

/-- Symmetric velocity Verlet step $\theta_h := \theta_{h/2}^{(\mathrm{B})} \circ
\theta_h^{(\mathrm{A})} \circ \theta_{h/2}^{(\mathrm{B})}$. -/
@[expose] def verletFlow {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  potentialFlow gradU (h / 2) (kineticFlow h (potentialFlow gradU (h / 2) z))

theorem verletFlow_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) :
    verletFlow gradU h z =
      potentialFlow gradU (h / 2) (kineticFlow h (potentialFlow gradU (h / 2) z)) := rfl

@[simp] theorem ouFlow_posPart {d : ℕ} (γ h : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (z : PhaseSpace d) : posPart (ouFlow γ h a z) = posPart z := posPart_mkPhase _ _

@[simp] theorem ouFlow_velPart {d : ℕ} (γ h : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (z : PhaseSpace d) :
    velPart (ouFlow γ h a z) =
      Real.exp (-γ * h) • velPart z + √(1 - Real.exp (-2 * γ * h)) • a :=
  velPart_mkPhase _ _

@[simp] theorem potentialFlow_posPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) : posPart (potentialFlow gradU h z) = posPart z :=
  posPart_mkPhase _ _

@[simp] theorem potentialFlow_velPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) :
    velPart (potentialFlow gradU h z) = velPart z - h • gradU (posPart z) :=
  velPart_mkPhase _ _

@[simp] theorem kineticFlow_posPart {d : ℕ} (h : ℝ) (z : PhaseSpace d) :
    posPart (kineticFlow h z) = posPart z + h • velPart z := posPart_mkPhase _ _

@[simp] theorem kineticFlow_velPart {d : ℕ} (h : ℝ) (z : PhaseSpace d) :
    velPart (kineticFlow h z) = velPart z := velPart_mkPhase _ _

@[simp] theorem verletFlow_posPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) :
    posPart (verletFlow gradU h z) =
      posPart z + h • velPart z - (h ^ 2 / 2) • gradU (posPart z) := by
  simp only [verletFlow_def, potentialFlow_posPart, kineticFlow_posPart, potentialFlow_velPart]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp] theorem verletFlow_velPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (z : PhaseSpace d) :
    velPart (verletFlow gradU h z) =
      velPart z - (h / 2) • (gradU (posPart z) + gradU (posPart (verletFlow gradU h z))) := by
  have hpos :
      posPart (kineticFlow h (potentialFlow gradU (h / 2) z)) =
        posPart (verletFlow gradU h z) := by
    rw [verletFlow_def, potentialFlow_posPart]
  conv_lhs =>
    rw [verletFlow_def, potentialFlow_velPart, hpos, kineticFlow_velPart, potentialFlow_velPart]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Deterministic OBABO step transition matrix
$$A_h = \begin{pmatrix} I_d & h e^{-\gamma h/2} I_d \\ 0 & e^{-\gamma h} I_d \end{pmatrix}.$$ -/
def obaboA (d : ℕ) (γ h : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  blockMatrix (1 : Matrix (Fin d) (Fin d) ℝ) ((h * Real.exp (-γ * h / 2)) • 1)
    0 (Real.exp (-γ * h) • 1)

theorem obaboA_def (d : ℕ) (γ h : ℝ) :
    obaboA d γ h =
      blockMatrix (1 : Matrix (Fin d) (Fin d) ℝ) ((h * Real.exp (-γ * h / 2)) • 1)
        0 (Real.exp (-γ * h) • 1) := by rfl

/-- OBABO Gaussian noise coupling matrix
$$L_h = (1 - e^{-\gamma h})^{1/2} \begin{pmatrix} h I_d & 0 \\
e^{-\gamma h/2} I_d & I_d \end{pmatrix}.$$ -/
def obaboL (d : ℕ) (γ h : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  blockMatrix ((√(1 - Real.exp (-γ * h)) * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0
    ((√(1 - Real.exp (-γ * h)) * Real.exp (-γ * h / 2)) • 1)
    (√(1 - Real.exp (-γ * h)) • 1)

theorem obaboL_def (d : ℕ) (γ h : ℝ) :
    obaboL d γ h =
      blockMatrix ((√(1 - Real.exp (-γ * h)) * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0
        ((√(1 - Real.exp (-γ * h)) * Real.exp (-γ * h / 2)) • 1)
        (√(1 - Real.exp (-γ * h)) • 1) := by rfl

/-- Explicit inverse $L_h^{-1}$ of the OBABO noise coupling matrix `obaboL`. -/
def obaboLInv (d : ℕ) (γ h : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  blockMatrix (((√(1 - Real.exp (-γ * h)) * h)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0
    ((-(√(1 - Real.exp (-γ * h)))⁻¹ * h⁻¹ * Real.exp (-γ * h / 2)) • 1)
    ((√(1 - Real.exp (-γ * h)))⁻¹ • 1)

theorem obaboLInv_def (d : ℕ) (γ h : ℝ) :
    obaboLInv d γ h =
      blockMatrix (((√(1 - Real.exp (-γ * h)) * h)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0
        ((-(√(1 - Real.exp (-γ * h)))⁻¹ * h⁻¹ * Real.exp (-γ * h / 2)) • 1)
        ((√(1 - Real.exp (-γ * h)))⁻¹ • 1) := by rfl

private lemma sqrt_one_sub_exp_pos {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    0 < √(1 - Real.exp (-γ * h)) :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))

private lemma scalar_one_mul {d : ℕ} (a b : ℝ) :
    (a • (1 : Matrix (Fin d) (Fin d) ℝ)) * (b • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (a * b) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [smul_mul_smul, mul_one]

private lemma scalar_one_toEuclideanLin {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x = c • x := by
  ext i
  change ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x.ofLp) i = c * x i
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

private lemma one_toEuclideanLin {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  have h := scalar_one_toEuclideanLin (1 : ℝ) x; rwa [one_smul, one_smul] at h

private lemma zero_toEuclideanLin {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = 0 := by
  have h := scalar_one_toEuclideanLin (0 : ℝ) x; rwa [zero_smul, zero_smul] at h

/-- Right inverse identity $L_h L_h^{-1} = I_{2d}$ for $\gamma > 0$ and $h > 0$. -/
theorem obaboL_mul_obaboLInv {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    obaboL d γ h * obaboLInv d γ h = 1 := by
  rw [obaboL_def, obaboLInv_def, blockMatrix_mul]
  have hs : √(1 - Real.exp (-γ * h)) ≠ 0 := (sqrt_one_sub_exp_pos hγ hh).ne'
  have hh_ne : h ≠ 0 := hh.ne'
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, scalar_one_mul]
  rw [← add_smul,
    show (√(1 - Real.exp (-γ * h)) * h) * (√(1 - Real.exp (-γ * h)) * h)⁻¹ = 1 from
      mul_inv_cancel₀ (mul_ne_zero hs hh_ne),
    show √(1 - Real.exp (-γ * h)) * Real.exp (-γ * h / 2) *
        (√(1 - Real.exp (-γ * h)) * h)⁻¹ +
        √(1 - Real.exp (-γ * h)) *
          (-(√(1 - Real.exp (-γ * h)))⁻¹ * h⁻¹ * Real.exp (-γ * h / 2)) = 0 by
      field_simp; ring,
    show √(1 - Real.exp (-γ * h)) * (√(1 - Real.exp (-γ * h)))⁻¹ = 1 from mul_inv_cancel₀ hs,
    one_smul, zero_smul, blockMatrix_one]

/-- Left inverse identity $L_h^{-1} L_h = I_{2d}$ for $\gamma > 0$ and $h > 0$. -/
theorem obaboLInv_mul_obaboL {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    obaboLInv d γ h * obaboL d γ h = 1 := by
  rw [obaboLInv_def, obaboL_def, blockMatrix_mul]
  have hs : √(1 - Real.exp (-γ * h)) ≠ 0 := (sqrt_one_sub_exp_pos hγ hh).ne'
  have hh_ne : h ≠ 0 := hh.ne'
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, scalar_one_mul]
  rw [← add_smul,
    show (√(1 - Real.exp (-γ * h)) * h)⁻¹ * (√(1 - Real.exp (-γ * h)) * h) = 1 from
      inv_mul_cancel₀ (mul_ne_zero hs hh_ne),
    show (-(√(1 - Real.exp (-γ * h)))⁻¹ * h⁻¹ * Real.exp (-γ * h / 2)) *
        (√(1 - Real.exp (-γ * h)) * h) +
        (√(1 - Real.exp (-γ * h)))⁻¹ *
          (√(1 - Real.exp (-γ * h)) * Real.exp (-γ * h / 2)) = 0 by
      field_simp; ring,
    show (√(1 - Real.exp (-γ * h)))⁻¹ * √(1 - Real.exp (-γ * h)) = 1 from inv_mul_cancel₀ hs,
    one_smul, zero_smul, blockMatrix_one]

/-- The OBABO transition matrix `obaboA` has invertible determinant. -/
theorem isUnit_det_obaboA {d : ℕ} (γ h : ℝ) : IsUnit (obaboA d γ h).det := by
  let Ainv : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    blockMatrix (1 : Matrix (Fin d) (Fin d) ℝ) ((-h * Real.exp (γ * h / 2)) • 1)
      0 (Real.exp (γ * h) • 1)
  have hmul : obaboA d γ h * Ainv = 1 := by
    rw [obaboA_def, blockMatrix_mul]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      scalar_one_mul]
    have h12 : (-h * Real.exp (γ * h / 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ((h * Real.exp (-γ * h / 2)) * Real.exp (γ * h)) • 1 = 0 := by
      have hexp : h * Real.exp (-γ * h / 2) * Real.exp (γ * h) = h * Real.exp (γ * h / 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      rw [hexp, ← add_smul]; simp
    have h22 : (Real.exp (-γ * h) * Real.exp (γ * h)) • (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      rw [← Real.exp_add, show -γ * h + γ * h = 0 by ring, Real.exp_zero, one_smul]
    rw [h12, h22, blockMatrix_one]
  exact IsUnit.of_mul_eq_one Ainv.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

/-- The OBABO noise matrix `obaboL` has invertible determinant for $\gamma > 0$ and $h > 0$. -/
theorem isUnit_det_obaboL {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    IsUnit (obaboL d γ h).det :=
  IsUnit.of_mul_eq_one (obaboLInv d γ h).det
    (by rw [← Matrix.det_mul, obaboL_mul_obaboLInv hγ hh, Matrix.det_one])

/-- Matrix inverse of `obaboL` equals `obaboLInv` for $\gamma > 0$ and $h > 0$. -/
theorem obaboLInv_eq_inv {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    (obaboL d γ h)⁻¹ = obaboLInv d γ h :=
  Matrix.inv_eq_right_inv (obaboL_mul_obaboLInv hγ hh)

/-- Action of `obaboL` followed by `obaboLInv` on `PhaseSpace d` is the identity. -/
theorem obaboL_toEuclideanLin_obaboLInv {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (w : PhaseSpace d) :
    (obaboL d γ h).toEuclideanLin ((obaboLInv d γ h).toEuclideanLin w) = w := by
  ext s
  change ((obaboL d γ h).mulVec ((obaboLInv d γ h).mulVec w.ofLp)) s = w.ofLp s
  rw [Matrix.mulVec_mulVec, obaboL_mul_obaboLInv hγ hh, Matrix.one_mulVec]

/-- Action of `obaboLInv` followed by `obaboL` on `PhaseSpace d` is the identity. -/
theorem obaboLInv_toEuclideanLin_obaboL {d : ℕ} {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (w : PhaseSpace d) :
    (obaboLInv d γ h).toEuclideanLin ((obaboL d γ h).toEuclideanLin w) = w := by
  ext s
  change ((obaboLInv d γ h).mulVec ((obaboL d γ h).mulVec w.ofLp)) s = w.ofLp s
  rw [Matrix.mulVec_mulVec, obaboLInv_mul_obaboL hγ hh, Matrix.one_mulVec]

/-- Explicit action of `obaboA` on a phase-space vector. -/
theorem obaboA_toEuclideanLin {d : ℕ} (γ h : ℝ) (z : PhaseSpace d) :
    (obaboA d γ h).toEuclideanLin z =
      mkPhase (posPart z + (h * Real.exp (-γ * h / 2)) • velPart z)
        (Real.exp (-γ * h) • velPart z) := by
  conv_lhs => rw [← mkPhase_posPart_velPart z]
  rw [obaboA_def, blockMatrix_toEuclideanLin_mkPhase, one_toEuclideanLin,
    scalar_one_toEuclideanLin, zero_toEuclideanLin, scalar_one_toEuclideanLin, zero_add]

/-- Explicit action of `obaboL` on a phase-space noise vector. -/
theorem obaboL_toEuclideanLin {d : ℕ} (γ h : ℝ) (ξ : PhaseSpace d) :
    (obaboL d γ h).toEuclideanLin ξ =
      mkPhase ((√(1 - Real.exp (-γ * h)) * h) • posPart ξ)
        ((√(1 - Real.exp (-γ * h)) * Real.exp (-γ * h / 2)) • posPart ξ +
          √(1 - Real.exp (-γ * h)) • velPart ξ) := by
  conv_lhs => rw [← mkPhase_posPart_velPart ξ]
  rw [obaboL_def, blockMatrix_toEuclideanLin_mkPhase, scalar_one_toEuclideanLin,
    zero_toEuclideanLin, scalar_one_toEuclideanLin, scalar_one_toEuclideanLin, add_zero]

/-- Explicit action of `obaboLInv` on a phase-space vector. -/
theorem obaboLInv_toEuclideanLin {d : ℕ} (γ h : ℝ) (w : PhaseSpace d) :
    (obaboLInv d γ h).toEuclideanLin w =
      mkPhase (((√(1 - Real.exp (-γ * h)) * h)⁻¹) • posPart w)
        ((-(√(1 - Real.exp (-γ * h)))⁻¹ * h⁻¹ * Real.exp (-γ * h / 2)) • posPart w +
          (√(1 - Real.exp (-γ * h)))⁻¹ • velPart w) := by
  conv_lhs => rw [← mkPhase_posPart_velPart w]
  rw [obaboLInv_def, blockMatrix_toEuclideanLin_mkPhase, scalar_one_toEuclideanLin,
    zero_toEuclideanLin, scalar_one_toEuclideanLin, scalar_one_toEuclideanLin, add_zero]

end FlowsAndMatrices

/-! ### 2. Single-Step OBABO Map and Diffeomorphism Property -/

section SingleStepOBABO

/-- Single-step OBABO Strang splitting map
$$\Psi_z(\xi) = O_{h/2}(\xi^{(2)}) \circ \theta_h \circ O_{h/2}(\xi^{(1)})(z).$$ -/
def obaboStep {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z ξ : PhaseSpace d) : PhaseSpace d :=
  ouFlow γ (h / 2) (velPart ξ) (verletFlow gradU h (ouFlow γ (h / 2) (posPart ξ) z))

theorem obaboStep_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z ξ : PhaseSpace d) :
    obaboStep gradU γ h z ξ =
      ouFlow γ (h / 2) (velPart ξ) (verletFlow gradU h (ouFlow γ (h / 2) (posPart ξ) z)) := by
  rfl

/-- Explicit position component of `obaboStep`. -/
theorem obaboStep_posPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z ξ : PhaseSpace d) :
    posPart (obaboStep gradU γ h z ξ) =
      posPart z + (h * Real.exp (-γ * h / 2)) • velPart z +
        (h * √(1 - Real.exp (-γ * h))) • posPart ξ - (h ^ 2 / 2) • gradU (posPart z) := by
  rw [obaboStep_def, ouFlow_posPart, verletFlow_posPart, ouFlow_posPart, ouFlow_velPart,
    show -γ * (h / 2) = -γ * h / 2 by ring, show -2 * γ * (h / 2) = -γ * h by ring]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Explicit velocity component of `obaboStep`. -/
theorem obaboStep_velPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z ξ : PhaseSpace d) :
    velPart (obaboStep gradU γ h z ξ) =
      Real.exp (-γ * h) • velPart z +
        √(1 - Real.exp (-γ * h)) • (Real.exp (-γ * h / 2) • posPart ξ + velPart ξ) -
        (h / 2 * Real.exp (-γ * h / 2)) •
          (gradU (posPart z) + gradU (posPart (obaboStep gradU γ h z ξ))) := by
  have hpos_verlet :
      posPart (verletFlow gradU h (ouFlow γ (h / 2) (posPart ξ) z)) =
        posPart (obaboStep gradU γ h z ξ) := by
    rw [obaboStep_def, ouFlow_posPart]
  have hexp : Real.exp (-γ * h / 2) * Real.exp (-γ * h / 2) = Real.exp (-γ * h) := by
    rw [← Real.exp_add]; ring_nf
  conv_lhs =>
    rw [obaboStep_def, ouFlow_velPart, verletFlow_velPart, hpos_verlet, ouFlow_posPart,
      ouFlow_velPart, show -γ * (h / 2) = -γ * h / 2 by ring,
      show -2 * γ * (h / 2) = -γ * h by ring]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (velPart z i) * hexp

/-- Linear-plus-gradient representation of `obaboStep`. -/
theorem obaboStep_eq_linear_add_grad {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z ξ : PhaseSpace d) :
    obaboStep gradU γ h z ξ =
      (obaboA d γ h).toEuclideanLin z + (obaboL d γ h).toEuclideanLin ξ -
        (h / 2) • mkPhase (h • gradU (posPart z))
          (Real.exp (-γ * h / 2) •
            (gradU (posPart z) + gradU (posPart (obaboStep gradU γ h z ξ)))) := by
  apply phaseSpace_ext
  · simp only [posPart_sub, posPart_add, posPart_smul, obaboA_toEuclideanLin,
      obaboL_toEuclideanLin, posPart_mkPhase, obaboStep_posPart]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [velPart_sub, velPart_add, velPart_smul, obaboA_toEuclideanLin,
      obaboL_toEuclideanLin, velPart_mkPhase, obaboStep_velPart]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Explicit inverse of `obaboStep gradU γ h z` with respect to the noise argument. -/
def obaboStepInv {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z w : PhaseSpace d) : PhaseSpace d :=
  (obaboLInv d γ h).toEuclideanLin
    (w - (obaboA d γ h).toEuclideanLin z +
      (h / 2) • mkPhase (h • gradU (posPart z))
        (Real.exp (-γ * h / 2) • (gradU (posPart z) + gradU (posPart w))))

theorem obaboStepInv_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z w : PhaseSpace d) :
    obaboStepInv gradU γ h z w =
      (obaboLInv d γ h).toEuclideanLin
        (w - (obaboA d γ h).toEuclideanLin z +
          (h / 2) • mkPhase (h • gradU (posPart z))
            (Real.exp (-γ * h / 2) • (gradU (posPart z) + gradU (posPart w)))) := by rfl

/-- Left inverse identity for `obaboStepInv` and `obaboStep`. -/
theorem obaboStepInv_leftInverse {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z ξ : PhaseSpace d) :
    obaboStepInv gradU γ h z (obaboStep gradU γ h z ξ) = ξ := by
  rw [obaboStepInv_def]
  have hlin := obaboStep_eq_linear_add_grad gradU γ h z ξ
  have hdiff :
      obaboStep gradU γ h z ξ - (obaboA d γ h).toEuclideanLin z +
        (h / 2) • mkPhase (h • gradU (posPart z))
          (Real.exp (-γ * h / 2) •
            (gradU (posPart z) + gradU (posPart (obaboStep gradU γ h z ξ)))) =
        (obaboL d γ h).toEuclideanLin ξ := by nth_rw 1 [hlin]; abel
  rw [hdiff, obaboLInv_toEuclideanLin_obaboL hγ hh]

/-- Right inverse identity for `obaboStep` and `obaboStepInv`. -/
theorem obaboStepInv_rightInverse {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z w : PhaseSpace d) :
    obaboStep gradU γ h z (obaboStepInv gradU γ h z w) = w := by
  have hs : √(1 - Real.exp (-γ * h)) ≠ 0 := (sqrt_one_sub_exp_pos hγ hh).ne'
  set ξ := obaboStepInv gradU γ h z w
  have hpos_ξ : posPart ξ =
      ((√(1 - Real.exp (-γ * h)) * h)⁻¹) •
        (posPart w - posPart z - (h * Real.exp (-γ * h / 2)) • velPart z +
          (h ^ 2 / 2) • gradU (posPart z)) := by
    simp only [ξ, obaboStepInv_def, obaboLInv_toEuclideanLin, posPart_mkPhase, posPart_add,
      posPart_sub, posPart_smul, obaboA_toEuclideanLin]
    congr 1
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpos_step : posPart (obaboStep gradU γ h z ξ) = posPart w := by
    rw [obaboStep_posPart, hpos_ξ, smul_smul, mul_comm h √(1 - Real.exp (-γ * h)),
      mul_inv_cancel₀ (mul_ne_zero hs hh.ne'), one_smul]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hlin := obaboStep_eq_linear_add_grad gradU γ h z ξ
  have hLξ : (obaboL d γ h).toEuclideanLin ξ =
      w - (obaboA d γ h).toEuclideanLin z +
        (h / 2) • mkPhase (h • gradU (posPart z))
          (Real.exp (-γ * h / 2) • (gradU (posPart z) + gradU (posPart w))) :=
    obaboL_toEuclideanLin_obaboLInv hγ hh _
  rw [hlin, hLξ, hpos_step]; abel

/-- For any gradient map `gradU` and positive $\gamma, h > 0$, `obaboStep gradU γ h z` is
bijective. -/
theorem obaboStep_bijective {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z : PhaseSpace d) :
    Function.Bijective (obaboStep gradU γ h z) :=
  ⟨fun _ _ heq ↦ by
      have h1 := congrArg (obaboStepInv gradU γ h z) heq
      rwa [obaboStepInv_leftInverse gradU hγ hh z, obaboStepInv_leftInverse gradU hγ hh z] at h1,
   fun w ↦ ⟨obaboStepInv gradU γ h z w, obaboStepInv_rightInverse gradU hγ hh z w⟩⟩

/-- If $U \in C^2(\mathbb{R}^d)$, then $\nabla U \in C^1(\mathbb{R}^d, \mathbb{R}^d)$. -/
theorem contDiff_gradient_of_contDiff_two {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (gradient U) :=
  (ContinuousLinearMap.contDiff
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap).comp
    (hU.fderiv_right (by norm_num))

/-- Composition $C^1$ regularity for `obaboStep` when `gradU` and both arguments are $C^1$. -/
theorem contDiff_obaboStep_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ContDiff ℝ 1 gradU) (γ h : ℝ)
    {fz fξ : E → PhaseSpace d} (hfz : ContDiff ℝ 1 fz) (hfξ : ContDiff ℝ 1 fξ) :
    ContDiff ℝ 1 (fun x : E ↦ obaboStep gradU γ h (fz x) (fξ x)) := by
  have hou : ∀ (g : E → EuclideanSpace ℝ (Fin d)) (w : E → PhaseSpace d) (γ' h' : ℝ),
      ContDiff ℝ 1 g → ContDiff ℝ 1 w → ContDiff ℝ 1 (fun x : E ↦ ouFlow γ' h' (g x) (w x)) :=
    fun g w _ _ hg hw ↦ ContDiff.mkPhase (contDiff_posPart.comp hw)
      (((contDiff_velPart.comp hw).const_smul _).add (hg.const_smul _))
  have hkin : ∀ (w : E → PhaseSpace d) (h' : ℝ), ContDiff ℝ 1 w →
      ContDiff ℝ 1 (fun x : E ↦ kineticFlow h' (w x)) :=
    fun w _ hw ↦ ContDiff.mkPhase
      ((contDiff_posPart.comp hw).add ((contDiff_velPart.comp hw).const_smul _))
      (contDiff_velPart.comp hw)
  have hpot : ∀ (w : E → PhaseSpace d) (h' : ℝ), ContDiff ℝ 1 w →
      ContDiff ℝ 1 (fun x : E ↦ potentialFlow gradU h' (w x)) :=
    fun w _ hw ↦ ContDiff.mkPhase (contDiff_posPart.comp hw)
      ((contDiff_velPart.comp hw).sub ((hgrad.comp (contDiff_posPart.comp hw)).const_smul _))
  have hver : ∀ (w : E → PhaseSpace d) (h' : ℝ), ContDiff ℝ 1 w →
      ContDiff ℝ 1 (fun x : E ↦ verletFlow gradU h' (w x)) :=
    fun w h' hw ↦ hpot _ (h' / 2) (hkin _ h' (hpot w (h' / 2) hw))
  have heq : (fun x : E ↦ obaboStep gradU γ h (fz x) (fξ x)) =
      fun x ↦ ouFlow γ (h / 2) (velPart (fξ x))
        (verletFlow gradU h (ouFlow γ (h / 2) (posPart (fξ x)) (fz x))) :=
    funext fun x ↦ obaboStep_def _ _ _ _ _
  rw [heq]
  exact hou (fun x ↦ velPart (fξ x)) _ γ (h / 2) (contDiff_velPart.comp hfξ)
    (hver _ h (hou (fun x ↦ posPart (fξ x)) fz γ (h / 2) (contDiff_posPart.comp hfξ) hfz))

/-- Jointly $C^1$ regularity of `(z, ξ) ↦ obaboStep (gradient U) γ h z ξ` for $U \in C^2$. -/
theorem contDiff_obaboStep_uncurry_gradient {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U) (γ h : ℝ) :
    ContDiff ℝ 1
      (fun p : PhaseSpace d × PhaseSpace d ↦ obaboStep (gradient U) γ h p.1 p.2) :=
  contDiff_obaboStep_comp (contDiff_gradient_of_contDiff_two hU) γ h contDiff_fst contDiff_snd

/-- For $U \in C^2$ and $\gamma, h > 0$, the single-step OBABO map $\Psi_z$ is a $C^1$
diffeomorphism: forward and inverse maps are $C^1$, $\Psi_z$ is bijective, and its Fréchet
derivative has invertible determinant everywhere. -/
theorem obaboStep_diffeo {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z : PhaseSpace d) :
    ContDiff ℝ 1 (obaboStep (gradient U) γ h z) ∧
      Function.Bijective (obaboStep (gradient U) γ h z) ∧
      ContDiff ℝ 1 (obaboStepInv (gradient U) γ h z) ∧
      ∀ ξ : PhaseSpace d, IsUnit (fderiv ℝ (obaboStep (gradient U) γ h z) ξ).det := by
  have hgrad : ContDiff ℝ 1 (gradient U) := contDiff_gradient_of_contDiff_two hU
  have hfwd : ContDiff ℝ 1 (obaboStep (gradient U) γ h z) :=
    contDiff_obaboStep_comp hgrad γ h contDiff_const contDiff_id
  have hbij : Function.Bijective (obaboStep (gradient U) γ h z) :=
    obaboStep_bijective (gradient U) hγ hh z
  have hLInv : ContDiff ℝ 1 ((obaboLInv d γ h).toEuclideanLin.toContinuousLinearMap) :=
    ContinuousLinearMap.contDiff _
  have hgp2 : ContDiff ℝ 1 (fun w : PhaseSpace d ↦ gradient U (posPart w)) :=
    hgrad.comp contDiff_posPart
  have hcorr : ContDiff ℝ 1 (fun w : PhaseSpace d ↦
      (h / 2) • mkPhase (h • gradient U (posPart z))
        (Real.exp (-γ * h / 2) • (gradient U (posPart z) + gradient U (posPart w)))) :=
    (ContDiff.mkPhase contDiff_const
      ((contDiff_const.add hgp2).const_smul (Real.exp (-γ * h / 2)))).const_smul (h / 2)
  have hinv : ContDiff ℝ 1 (obaboStepInv (gradient U) γ h z) := by
    have heq : obaboStepInv (gradient U) γ h z = fun w ↦
        (obaboLInv d γ h).toEuclideanLin.toContinuousLinearMap
          (w - (obaboA d γ h).toEuclideanLin z +
            (h / 2) • mkPhase (h • gradient U (posPart z))
              (Real.exp (-γ * h / 2) • (gradient U (posPart z) + gradient U (posPart w)))) :=
      funext (obaboStepInv_def _ _ _ z)
    rw [heq]
    exact hLInv.comp ((contDiff_id.sub contDiff_const).add hcorr)
  refine ⟨hfwd, hbij, hinv, fun ξ ↦ ?_⟩
  have hleft :
      (fun x : PhaseSpace d ↦
        obaboStepInv (gradient U) γ h z (obaboStep (gradient U) γ h z x)) = fun x ↦ x :=
    funext (obaboStepInv_leftInverse (gradient U) hγ hh z)
  have hchain :
      HasFDerivAt
        (fun x : PhaseSpace d ↦
          obaboStepInv (gradient U) γ h z (obaboStep (gradient U) γ h z x))
        ((fderiv ℝ (obaboStepInv (gradient U) γ h z) (obaboStep (gradient U) γ h z ξ)).comp
          (fderiv ℝ (obaboStep (gradient U) γ h z) ξ)) ξ :=
    ((hinv.differentiable one_ne_zero (obaboStep (gradient U) γ h z ξ)).hasFDerivAt).comp
      ξ ((hfwd.differentiable one_ne_zero ξ).hasFDerivAt)
  rw [hleft] at hchain
  have hcomp :
      (fderiv ℝ (obaboStepInv (gradient U) γ h z) (obaboStep (gradient U) γ h z ξ)).comp
        (fderiv ℝ (obaboStep (gradient U) γ h z) ξ) =
        ContinuousLinearMap.id ℝ (PhaseSpace d) := hchain.unique (hasFDerivAt_id ξ)
  have hdet :
      (fderiv ℝ (obaboStepInv (gradient U) γ h z) (obaboStep (gradient U) γ h z ξ)).det *
        (fderiv ℝ (obaboStep (gradient U) γ h z) ξ).det = 1 := by
    change LinearMap.det _ * LinearMap.det _ = 1
    rw [← LinearMap.det_comp]
    have hcomp_det := congrArg ContinuousLinearMap.det hcomp
    change _ = LinearMap.det LinearMap.id at hcomp_det
    rwa [LinearMap.det_id] at hcomp_det
  exact IsUnit.of_mul_eq_one
    (fderiv ℝ (obaboStepInv (gradient U) γ h z) (obaboStep (gradient U) γ h z ξ)).det
    (by rw [mul_comm]; exact hdet)

end SingleStepOBABO

/-! ### 3. Multi-Step OBABO Map, Markov Chain Bridge, and Coalescence Bounds -/

section MultiStepAndCoalescence

/-- Restrict a $2dn$-dimensional noise trajectory to its first $k \le n$ steps. -/
@[expose] def noisePrefix {d n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ξ : NoiseSpace d n) : NoiseSpace d k :=
  ofNoiseSteps fun j : Fin k ↦ noiseStep ξ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩

theorem noisePrefix_def {d n : ℕ} (k : ℕ) (hk : k ≤ n) (ξ : NoiseSpace d n) :
    noisePrefix k hk ξ =
      ofNoiseSteps fun j : Fin k ↦ noiseStep ξ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := rfl

@[simp] theorem noiseStep_noisePrefix {d n : ℕ} {k : ℕ} (hk : k ≤ n)
    (ξ : NoiseSpace d n) (j : Fin k) :
    noiseStep (noisePrefix k hk ξ) j = noiseStep ξ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ :=
  noiseStep_ofNoiseSteps _ j

@[simp] theorem noisePrefix_self {d n : ℕ} (hn : n ≤ n) (ξ : NoiseSpace d n) :
    noisePrefix n hn ξ = ξ := by
  apply noiseSpace_ext; intro j; simp [noisePrefix_def]

@[simp] theorem noisePrefix_noisePrefix {d n k m : ℕ} (hk : k ≤ m) (hm : m ≤ n)
    (ξ : NoiseSpace d n) :
    noisePrefix k hk (noisePrefix m hm ξ) = noisePrefix k (Nat.le_trans hk hm) ξ := by
  apply noiseSpace_ext; intro j; simp [noisePrefix_def]

/-- Two noise trajectories with identical first $k$ steps have equal $k$-step prefixes. -/
theorem noisePrefix_eq_of_eq_lt {d n k : ℕ} (hk : k ≤ n) {ξ₁ ξ₂ : NoiseSpace d n}
    (h : ∀ j : Fin k, noiseStep ξ₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ =
      noiseStep ξ₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) :
    noisePrefix k hk ξ₁ = noisePrefix k hk ξ₂ := by
  apply noiseSpace_ext; intro j; simp [noisePrefix_def, h j]

/-- Continuous linear assembly map `(Fin n → PhaseSpace d) →L[ℝ] NoiseSpace d n`. -/
def ofNoiseStepsCLM (d n : ℕ) : (Fin n → PhaseSpace d) →L[ℝ] NoiseSpace d n :=
  LinearMap.toContinuousLinearMap
    ⟨⟨ofNoiseSteps, fun _ _ ↦ by ext ⟨_, _⟩; rfl⟩, fun _ _ ↦ by ext ⟨_, _⟩; rfl⟩

@[simp] theorem ofNoiseStepsCLM_apply {d n : ℕ} (f : Fin n → PhaseSpace d) :
    ofNoiseStepsCLM d n f = ofNoiseSteps f := by rfl

@[fun_prop] theorem continuous_ofNoiseSteps {d n : ℕ} : Continuous (@ofNoiseSteps d n) :=
  (ofNoiseStepsCLM d n).continuous

@[fun_prop] theorem measurable_ofNoiseSteps {d n : ℕ} : Measurable (@ofNoiseSteps d n) :=
  continuous_ofNoiseSteps.measurable

theorem contDiff_ofNoiseSteps {d n : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (@ofNoiseSteps d n) :=
  (ofNoiseStepsCLM d n).contDiff

/-- $n$-step OBABO iteration $\Psi^n_z(\xi)$ driven by $\xi \in \mathbb{R}^{2dn}$. -/
def obaboMultiStep {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) (ξ : NoiseSpace d n) : PhaseSpace d :=
  match n with
  | 0 => z
  | m + 1 =>
    obaboStep gradU γ h
      (obaboMultiStep gradU γ h m z (noisePrefix m (Nat.le_succ m) ξ))
      (noiseStep ξ ⟨m, Nat.lt_succ_self m⟩)

@[simp] theorem obaboMultiStep_zero {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z : PhaseSpace d) (ξ : NoiseSpace d 0) :
    obaboMultiStep gradU γ h 0 z ξ = z := by rfl

@[simp] theorem obaboMultiStep_succ {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (m : ℕ) (z : PhaseSpace d) (ξ : NoiseSpace d (m + 1)) :
    obaboMultiStep gradU γ h (m + 1) z ξ =
      obaboStep gradU γ h
        (obaboMultiStep gradU γ h m z (noisePrefix m (Nat.le_succ m) ξ))
        (noiseStep ξ ⟨m, Nat.lt_succ_self m⟩) := by rfl

/-- Stepwise recursion for `obaboMultiStep` restricted to an $(m + 1)$-step prefix of an
$n$-step noise trajectory. -/
theorem obaboMultiStep_prefix_succ {d n : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) {m : ℕ} (hm : m < n) (z : PhaseSpace d) (ξ : NoiseSpace d n) :
    obaboMultiStep gradU γ h (m + 1) z (noisePrefix (m + 1) hm ξ) =
      obaboStep gradU γ h
        (obaboMultiStep gradU γ h m z (noisePrefix m (Nat.le_of_lt hm) ξ))
        (noiseStep ξ ⟨m, hm⟩) := by
  rw [obaboMultiStep_succ, noisePrefix_noisePrefix (Nat.le_succ m) hm ξ,
    noiseStep_noisePrefix hm ξ ⟨m, Nat.lt_succ_self m⟩]

/-- $C^1$ regularity of the $k$-step OBABO state viewed on `NoiseSpace d n`. -/
theorem contDiff_obaboMultiStep_prefix {d n : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ContDiff ℝ 1 gradU) (γ h : ℝ) (z : PhaseSpace d)
    (k : ℕ) (hk : k ≤ n) :
    ContDiff ℝ 1 (fun ξ : NoiseSpace d n ↦
      obaboMultiStep gradU γ h k z (noisePrefix k hk ξ)) := by
  induction k with
  | zero =>
    have heq : (fun ξ : NoiseSpace d n ↦ obaboMultiStep gradU γ h 0 z (noisePrefix 0 hk ξ)) =
        fun _ ↦ z := funext fun ξ ↦ obaboMultiStep_zero gradU γ h z (noisePrefix 0 hk ξ)
    rw [heq]; exact contDiff_const
  | succ k ih =>
    have hk_lt : k < n := hk
    have hk_le : k ≤ n := Nat.le_of_lt hk_lt
    have heq :
        (fun ξ : NoiseSpace d n ↦ obaboMultiStep gradU γ h (k + 1) z (noisePrefix (k + 1) hk ξ)) =
          fun ξ ↦ obaboStep gradU γ h
            (obaboMultiStep gradU γ h k z (noisePrefix k hk_le ξ))
            (noiseStep ξ ⟨k, hk_lt⟩) :=
      funext (obaboMultiStep_prefix_succ gradU γ h hk z)
    rw [heq]
    exact contDiff_obaboStep_comp hgrad γ h (ih hk_le) (contDiff_noiseStep ⟨k, hk_lt⟩)

/-- Joint measurability of `(z, ξ) ↦ obaboStep gradU γ h z ξ` for measurable `gradU`. -/
theorem measurable_obaboStep_uncurry {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) :
    Measurable (fun p : PhaseSpace d × PhaseSpace d ↦ obaboStep gradU γ h p.1 p.2) := by
  have hou : ∀ γ' h' : ℝ,
      Measurable (fun q : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ ouFlow γ' h' q.1 q.2) :=
    fun _ _ ↦ Measurable.mkPhase (by fun_prop) (by fun_prop)
  have hkin : ∀ h' : ℝ, Measurable (fun z : PhaseSpace d ↦ kineticFlow h' z) :=
    fun _ ↦ Measurable.mkPhase (by fun_prop) (by fun_prop)
  have hpot : ∀ h' : ℝ, Measurable (fun z : PhaseSpace d ↦ potentialFlow gradU h' z) :=
    fun _ ↦ Measurable.mkPhase (by fun_prop) (by fun_prop)
  have hver : ∀ h' : ℝ, Measurable (fun z : PhaseSpace d ↦ verletFlow gradU h' z) := fun h' ↦
    (hpot (h' / 2)).comp ((hkin h').comp (hpot (h' / 2)))
  have heq : (fun p : PhaseSpace d × PhaseSpace d ↦ obaboStep gradU γ h p.1 p.2) =
      fun p ↦ ouFlow γ (h / 2) (velPart p.2)
        (verletFlow gradU h (ouFlow γ (h / 2) (posPart p.2) p.1)) :=
    funext fun p ↦ obaboStep_def _ _ _ _ _
  rw [heq]
  exact (hou γ (h / 2)).comp ((measurable_velPart.comp measurable_snd).prodMk
    ((hver h).comp ((hou γ (h / 2)).comp
      ((measurable_posPart.comp measurable_snd).prodMk measurable_fst))))

/-- Joint measurability of `(z, ξ) ↦ obaboMultiStep gradU γ h n z ξ` for measurable `gradU`. -/
theorem measurable_obaboMultiStep_uncurry {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) :
    Measurable (fun p : PhaseSpace d × NoiseSpace d n ↦
      obaboMultiStep gradU γ h n p.1 p.2) := by
  induction n with
  | zero =>
    have heq : (fun p : PhaseSpace d × NoiseSpace d 0 ↦ obaboMultiStep gradU γ h 0 p.1 p.2) =
        Prod.fst := funext fun p ↦ obaboMultiStep_zero _ _ _ _ _
    rw [heq]; exact measurable_fst
  | succ m ih =>
    have hpref : Measurable (fun ξ : NoiseSpace d (m + 1) ↦ noisePrefix m (Nat.le_succ m) ξ) :=
      measurable_ofNoiseSteps.comp (measurable_pi_iff.mpr fun j : Fin m ↦
        measurable_noiseStep ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_succ m)⟩)
    have hprev : Measurable (fun p : PhaseSpace d × NoiseSpace d (m + 1) ↦
        obaboMultiStep gradU γ h m p.1 (noisePrefix m (Nat.le_succ m) p.2)) :=
      ih.comp (measurable_fst.prodMk (hpref.comp measurable_snd))
    have hlast : Measurable (fun p : PhaseSpace d × NoiseSpace d (m + 1) ↦
        noiseStep p.2 ⟨m, Nat.lt_succ_self m⟩) :=
      (measurable_noiseStep ⟨m, Nat.lt_succ_self m⟩).comp measurable_snd
    have heq : (fun p : PhaseSpace d × NoiseSpace d (m + 1) ↦
        obaboMultiStep gradU γ h (m + 1) p.1 p.2) =
        (fun q : PhaseSpace d × PhaseSpace d ↦ obaboStep gradU γ h q.1 q.2) ∘
          fun p : PhaseSpace d × NoiseSpace d (m + 1) ↦
            (obaboMultiStep gradU γ h m p.1 (noisePrefix m (Nat.le_succ m) p.2),
              noiseStep p.2 ⟨m, Nat.lt_succ_self m⟩) :=
      funext fun p ↦ obaboMultiStep_succ _ _ _ _ _ _
    rw [heq]
    exact (measurable_obaboStep_uncurry hgrad γ h).comp (hprev.prodMk hlast)

/-- Measurability of `obaboMultiStep gradU γ h n z` in the noise vector `ξ`. -/
theorem measurable_obaboMultiStep {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) :
    Measurable (obaboMultiStep gradU γ h n z) :=
  (measurable_obaboMultiStep_uncurry hgrad γ h n).of_uncurry_left

/-- $n$-step OBABO transition distribution $\pi_n(\delta_z)$ starting from
$z \in \mathbb{R}^{2d}$. -/
def obaboLaw {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) : Measure (PhaseSpace d) :=
  (stdGaussian (NoiseSpace d n)).map (obaboMultiStep gradU γ h n z)

theorem obaboLaw_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) :
    obaboLaw gradU γ h n z =
      (stdGaussian (NoiseSpace d n)).map (obaboMultiStep gradU γ h n z) := by rfl

@[simp] theorem obaboLaw_zero {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z : PhaseSpace d) :
    obaboLaw gradU γ h 0 z = Measure.dirac z := by
  rw [obaboLaw_def]
  have heq : obaboMultiStep gradU γ h 0 z = fun _ : NoiseSpace d 0 ↦ z :=
    funext (obaboMultiStep_zero gradU γ h z)
  rw [heq, Measure.map_const, measure_univ, one_smul]

/-- For measurable `gradU`, `obaboLaw gradU γ h n z` is a probability measure. -/
theorem isProbabilityMeasure_obaboLaw {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) :
    IsProbabilityMeasure (obaboLaw gradU γ h n z) := by
  rw [obaboLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_obaboMultiStep hgrad γ h n z).aemeasurable).mpr inferInstance

/-- One-step OBABO Markov transition kernel on $\mathbb{R}^{2d}$. -/
def obaboKernel {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (hgrad : Measurable gradU) :
    ProbabilityTheory.Kernel (PhaseSpace d) (PhaseSpace d) where
  toFun z := (stdGaussian (PhaseSpace d)).map (obaboStep gradU γ h z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun :
        (fun z : PhaseSpace d ↦ (stdGaussian (PhaseSpace d)).map (obaboStep gradU γ h z) s) =
          fun z ↦ (stdGaussian (PhaseSpace d))
            (Prod.mk z ⁻¹'
              ((fun p : PhaseSpace d × PhaseSpace d ↦ obaboStep gradU γ h p.1 p.2) ⁻¹' s)) := by
      funext z
      have hmz : Measurable (obaboStep gradU γ h z) :=
        (measurable_obaboStep_uncurry hgrad γ h).of_uncurry_left
      rw [Measure.map_apply hmz hs]; rfl
    rw [hfun]
    exact measurable_measure_prodMk_left ((measurable_obaboStep_uncurry hgrad γ h) hs)

@[simp] theorem obaboKernel_apply {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (hgrad : Measurable gradU) (z : PhaseSpace d) :
    obaboKernel gradU γ h hgrad z =
      (stdGaussian (PhaseSpace d)).map (obaboStep gradU γ h z) := by rfl

instance isMarkovKernel_obaboKernel {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (hgrad : Measurable gradU) :
    IsMarkovKernel (obaboKernel gradU γ h hgrad) :=
  ⟨fun z ↦ by
    rw [obaboKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_obaboStep_uncurry hgrad γ h).of_uncurry_left).aemeasurable).mpr inferInstance⟩

/-- $n$-step OBABO distribution $\pi_n(\nu)$ starting from an initial measure $\nu$. -/
def obaboMeasureLaw {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (ν : Measure (PhaseSpace d)) : Measure (PhaseSpace d) :=
  ν.bind (obaboLaw gradU γ h n)

theorem obaboMeasureLaw_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (ν : Measure (PhaseSpace d)) :
    obaboMeasureLaw gradU γ h n ν = ν.bind (obaboLaw gradU γ h n) := by rfl

/-- Measurability of `z ↦ obaboLaw gradU γ h n z` for measurable `gradU`. -/
theorem measurable_obaboLaw {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) :
    Measurable (obaboLaw gradU γ h n) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfun :
      (fun z : PhaseSpace d ↦ obaboLaw gradU γ h n z s) =
        fun z ↦ (stdGaussian (NoiseSpace d n))
          (Prod.mk z ⁻¹'
            ((fun p : PhaseSpace d × NoiseSpace d n ↦
              obaboMultiStep gradU γ h n p.1 p.2) ⁻¹' s)) := by
    funext z
    rw [obaboLaw_def, Measure.map_apply (measurable_obaboMultiStep hgrad γ h n z) hs]; rfl
  rw [hfun]
  exact measurable_measure_prodMk_left ((measurable_obaboMultiStep_uncurry hgrad γ h n) hs)

/-- Starting from a Dirac mass $\delta_z$, `obaboMeasureLaw` recovers `obaboLaw`. -/
theorem obaboMeasureLaw_dirac {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) :
    obaboMeasureLaw gradU γ h n (Measure.dirac z) = obaboLaw gradU γ h n z := by
  rw [obaboMeasureLaw_def, Measure.dirac_bind (measurable_obaboLaw hgrad γ h n)]

private def noiseSplitIdxEquiv (d m : ℕ) :
    (Fin m × (Fin d ⊕ Fin d)) ⊕ (Fin d ⊕ Fin d) ≃ Fin (m + 1) × (Fin d ⊕ Fin d) where
  toFun
    | Sum.inl (j, s) => (j.castSucc, s)
    | Sum.inr s => (Fin.last m, s)
  invFun p :=
    if hp : p.1.1 < m then Sum.inl (⟨p.1.1, hp⟩, p.2) else Sum.inr p.2
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, s⟩ | s
    · simp [hj]
    · simp [Fin.last]
  right_inv := fun ⟨⟨k, hk⟩, s⟩ ↦ by
    by_cases hkm : k < m
    · simp [hkm]
    · have hkeq : k = m := by omega
      subst hkeq; simp [Fin.last]

private lemma map_noiseSplit_stdGaussian (d m : ℕ) :
    (stdGaussian (NoiseSpace d (m + 1))).map
        (fun ξ : NoiseSpace d (m + 1) ↦
          (noisePrefix m (Nat.le_succ m) ξ, noiseStep ξ ⟨m, Nat.lt_succ_self m⟩)) =
      (stdGaussian (NoiseSpace d m)).prod (stdGaussian (PhaseSpace d)) := by
  let α := Fin m × (Fin d ⊕ Fin d)
  let β := Fin d ⊕ Fin d
  let γIdx := Fin (m + 1) × (Fin d ⊕ Fin d)
  let e₁ := (MeasurableEquiv.toLp 2 (γIdx → ℝ)).symm
  let e₂ := (MeasurableEquiv.piCongrLeft (fun _ : γIdx ↦ ℝ) (noiseSplitIdxEquiv d m)).symm
  let e₃ := MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β ↦ ℝ)
  let e₄ := (MeasurableEquiv.toLp 2 (α → ℝ)).prodCongr (MeasurableEquiv.toLp 2 (β → ℝ))
  let e := ((e₁.trans e₂).trans e₃).trans e₄
  have hmp₁ : MeasurePreserving e₁ (stdGaussian (NoiseSpace d (m + 1)))
      (Measure.pi fun _ : γIdx ↦ gaussianReal 0 1) :=
    (⟨(MeasurableEquiv.toLp 2 (γIdx → ℝ)).measurable,
      ProbabilityTheory.map_pi_eq_stdGaussian⟩ :
        MeasurePreserving (MeasurableEquiv.toLp 2 (γIdx → ℝ)) _ _).symm
  have hmp₂ : MeasurePreserving e₂
      (Measure.pi fun _ : γIdx ↦ gaussianReal 0 1)
      (Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1) :=
    (measurePreserving_piCongrLeft (fun _ : γIdx ↦ gaussianReal 0 1)
      (noiseSplitIdxEquiv d m)).symm
  have hmp₃ : MeasurePreserving e₃
      (Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1)
      ((Measure.pi fun _ : α ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : β ↦ gaussianReal 0 1)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β ↦ gaussianReal 0 1)
  have hmp₄ : MeasurePreserving e₄
      ((Measure.pi fun _ : α ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : β ↦ gaussianReal 0 1))
      ((stdGaussian (NoiseSpace d m)).prod (stdGaussian (PhaseSpace d))) :=
    MeasurePreserving.prod
      ⟨(MeasurableEquiv.toLp 2 (α → ℝ)).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
      ⟨(MeasurableEquiv.toLp 2 (β → ℝ)).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hmp : MeasurePreserving e (stdGaussian (NoiseSpace d (m + 1)))
      ((stdGaussian (NoiseSpace d m)).prod (stdGaussian (PhaseSpace d))) :=
    hmp₄.comp (hmp₃.comp (hmp₂.comp hmp₁))
  have he_eq : (e : NoiseSpace d (m + 1) → NoiseSpace d m × PhaseSpace d) =
      fun ξ ↦ (noisePrefix m (Nat.le_succ m) ξ, noiseStep ξ ⟨m, Nat.lt_succ_self m⟩) := by
    funext ξ
    refine Prod.ext ?_ ?_
    · ext ⟨j, s⟩
      change (Equiv.piCongrLeft (fun _ : γIdx ↦ ℝ) (noiseSplitIdxEquiv d m)).symm (e₁ ξ)
        (Sum.inl (j, s)) = _
      rw [Equiv.piCongrLeft_symm_apply]
      rfl
    · ext s
      change (Equiv.piCongrLeft (fun _ : γIdx ↦ ℝ) (noiseSplitIdxEquiv d m)).symm (e₁ ξ)
        (Sum.inr s) = _
      rw [Equiv.piCongrLeft_symm_apply]
      rfl
  rw [← he_eq]
  exact hmp.map_eq

/-- The $n$-step OBABO transition law starting from $z$ equals the $n$-th iterate of the Markov
kernel `obaboKernel` evaluated at $z$. -/
theorem obaboLaw_eq_obaboKernel_pow {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) (z : PhaseSpace d) :
    obaboLaw gradU γ h n z = ((obaboKernel gradU γ h hgrad) ^ n) z := by
  induction n with
  | zero =>
    rw [obaboLaw_zero, pow_zero]
    exact (ProbabilityTheory.Kernel.id_apply z).symm
  | succ m ih =>
    let κ := obaboKernel gradU γ h hgrad
    let split : NoiseSpace d (m + 1) → NoiseSpace d m × PhaseSpace d :=
      fun ξ ↦ (noisePrefix m (Nat.le_succ m) ξ, noiseStep ξ ⟨m, Nat.lt_succ_self m⟩)
    let stepFn : PhaseSpace d × PhaseSpace d → PhaseSpace d :=
      fun p ↦ obaboStep gradU γ h p.1 p.2
    have hsplit_m : Measurable split :=
      (measurable_ofNoiseSteps.comp (measurable_pi_iff.mpr fun j : Fin m ↦
        measurable_noiseStep ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_succ m)⟩)).prodMk
        (measurable_noiseStep ⟨m, Nat.lt_succ_self m⟩)
    have hstep_m : Measurable stepFn := measurable_obaboStep_uncurry hgrad γ h
    have hfm_m : Measurable (obaboMultiStep gradU γ h m z) :=
      measurable_obaboMultiStep hgrad γ h m z
    have hcomp_multi :
        obaboMultiStep gradU γ h (m + 1) z =
          (stepFn ∘ Prod.map (obaboMultiStep gradU γ h m z) id) ∘ split :=
      funext (obaboMultiStep_succ gradU γ h m z)
    have hprod_map :
        obaboLaw gradU γ h (m + 1) z =
          ((obaboLaw gradU γ h m z).prod (stdGaussian (PhaseSpace d))).map stepFn := by
      rw [obaboLaw_def, hcomp_multi,
        ← Measure.map_map (hstep_m.comp (hfm_m.prodMap measurable_id)) hsplit_m,
        map_noiseSplit_stdGaussian d m,
        ← Measure.map_map hstep_m (hfm_m.prodMap measurable_id),
        ← Measure.map_prod_map _ _ hfm_m measurable_id, Measure.map_id, ← obaboLaw_def]
    have hprob_m : IsProbabilityMeasure (obaboLaw gradU γ h m z) :=
      isProbabilityMeasure_obaboLaw hgrad γ h m z
    have hbind :
        ((obaboLaw gradU γ h m z).prod (stdGaussian (PhaseSpace d))).map stepFn =
          (obaboLaw gradU γ h m z).bind κ := by
      ext s hs
      rw [Measure.map_apply hstep_m hs, Measure.prod_apply (hstep_m hs),
        Measure.bind_apply hs κ.measurable.aemeasurable]
      refine lintegral_congr fun w ↦ ?_
      have hmw : Measurable (obaboStep gradU γ h w) := hstep_m.of_uncurry_left
      rw [show κ w = (stdGaussian (PhaseSpace d)).map (obaboStep gradU γ h w) from
        obaboKernel_apply gradU γ h hgrad w, Measure.map_apply hmw hs]; rfl
    rw [hprod_map, hbind, ih, add_comm m 1, ProbabilityTheory.Kernel.pow_add, pow_one,
      ProbabilityTheory.Kernel.comp_apply]

/-- The $n$-step OBABO distribution `obaboMeasureLaw` equals the $n$-fold kernel composition
`((obaboKernel gradU γ h hgrad) ^ n) ∘ₘ ν`. -/
theorem obaboMeasureLaw_eq_obaboKernel_pow_comp {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) (ν : Measure (PhaseSpace d)) :
    obaboMeasureLaw gradU γ h n ν = ((obaboKernel gradU γ h hgrad) ^ n) ∘ₘ ν := by
  rw [obaboMeasureLaw_def]
  congr 1
  funext z
  exact obaboLaw_eq_obaboKernel_pow hgrad γ h n z

/-- Bridge theorem connecting `obaboMeasureLaw` to `TauCeti.Probability.markovChainLaw`:
`obaboMeasureLaw` equals both the $n$-step kernel pushforward `((obaboKernel ...) ^ n) ∘ₘ ν` and
the time-$n$ marginal of `TauCeti.Probability.markovChainLaw ν (obaboKernel ...)`. -/
theorem obaboMeasureLaw_eq_markovChainLaw {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ) (ν : Measure (PhaseSpace d)) :
    obaboMeasureLaw gradU γ h n ν = ((obaboKernel gradU γ h hgrad) ^ n) ∘ₘ ν ∧
      obaboMeasureLaw gradU γ h n ν =
        (TauCeti.Probability.markovChainLaw ν (obaboKernel gradU γ h hgrad)).map (fun ω ↦ ω n) := by
  have h1 := obaboMeasureLaw_eq_obaboKernel_pow_comp hgrad γ h n ν
  exact ⟨h1, h1.trans (Measure.markovChainLaw_map_eval ν (obaboKernel gradU γ h hgrad) n).symm⟩

/-- Coalescence map predicate: $\Phi \colon \mathbb{R}^{2dn} \to \mathbb{R}^{2dn}$ satisfies
$\Psi^n_{\tilde z}(\Phi(\xi)) = \Psi^n_z(\xi)$ for all $\xi \in \mathbb{R}^{2dn}$ with $n > 0$. -/
def IsCoalescenceMap {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d)
    (Φ : NoiseSpace d n → NoiseSpace d n) : Prop :=
  0 < n ∧
    ∀ ξ : NoiseSpace d n,
      obaboMultiStep gradU γ h n zTilde (Φ ξ) = obaboMultiStep gradU γ h n z ξ

theorem isCoalescenceMap_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d)
    (Φ : NoiseSpace d n → NoiseSpace d n) :
    IsCoalescenceMap gradU γ h n z zTilde Φ ↔
      0 < n ∧
        ∀ ξ : NoiseSpace d n,
          obaboMultiStep gradU γ h n zTilde (Φ ξ) = obaboMultiStep gradU γ h n z ξ := by
  rfl

@[simp] theorem isCoalescenceMap_iff {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d)
    (Φ : NoiseSpace d n → NoiseSpace d n) :
    IsCoalescenceMap gradU γ h n z zTilde Φ ↔
      0 < n ∧
        ∀ ξ : NoiseSpace d n,
          obaboMultiStep gradU γ h n zTilde (Φ ξ) = obaboMultiStep gradU γ h n z ξ := by
  rfl

theorem isCoalescenceMap_apply {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {γ h : ℝ} {n : ℕ} {z zTilde : PhaseSpace d}
    {Φ : NoiseSpace d n → NoiseSpace d n}
    (hΦ : IsCoalescenceMap gradU γ h n z zTilde Φ) (ξ : NoiseSpace d n) :
    obaboMultiStep gradU γ h n zTilde (Φ ξ) = obaboMultiStep gradU γ h n z ξ :=
  hΦ.2 ξ

/-- Every measurable coalescence map bounds
$d_{\mathrm{TV}}(\pi_n(\delta_z), \pi_n(\delta_{\tilde z}))$ by
$d_{\mathrm{TV}}(\mathcal{N}(0, I_{2dn}), \Phi_*\mathcal{N}(0, I_{2dn}))$. -/
theorem dTV_obaboLaw_le_of_isCoalescenceMap {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) {γ h : ℝ} {n : ℕ} {z zTilde : PhaseSpace d}
    {Φ : NoiseSpace d n → NoiseSpace d n} (hΦ_meas : Measurable Φ)
    (hΦ : IsCoalescenceMap gradU γ h n z zTilde Φ) :
    dTV (obaboLaw gradU γ h n z) (obaboLaw gradU γ h n zTilde) ≤
      dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) := by
  let μ₀ := stdGaussian (NoiseSpace d n)
  let psiZTilde := obaboMultiStep gradU γ h n zTilde
  have hpsi_meas : Measurable psiZTilde := measurable_obaboMultiStep hgrad γ h n zTilde
  have hcomp : psiZTilde ∘ Φ = obaboMultiStep gradU γ h n z := funext hΦ.2
  have hlaw_z : obaboLaw gradU γ h n z = (μ₀.map Φ).map psiZTilde := by
    rw [obaboLaw_def, Measure.map_map hpsi_meas hΦ_meas, hcomp]
  have hμΦ_prob : IsProbabilityMeasure (μ₀.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  rw [hlaw_z, obaboLaw_def, dTV_symm μ₀ (μ₀.map Φ)]
  exact dTV_map_le (μ₀.map Φ) μ₀ hpsi_meas

/-- Pinsker/Stein total variation bound for a $C^1$ diffeomorphic coalescence map $\Phi$:
$$d_{\mathrm{TV}}\bigl(\pi_n(\delta_z), \pi_n(\delta_{\tilde z})\bigr) \le \frac{1}{2}
\Bigl(\mathbb{E}\bigl[|\Phi(\xi) - \xi|^2 + 2\mathrm{tr}(D\Phi(\xi) - I_{2dn}) -
2\log|\det D\Phi(\xi)|\bigr]\Bigr)^{1/2}.$$ -/
theorem dTV_obaboLaw_le_of_diffeo_coalescenceMap {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) {γ h : ℝ} {n : ℕ} {z zTilde : PhaseSpace d}
    {Φ : NoiseSpace d n → NoiseSpace d n}
    (hΦ : IsCoalescenceMap gradU γ h n z zTilde Φ)
    (hΦ_diff : ContDiff ℝ 1 Φ) (hΦ_bij : Function.Bijective Φ)
    (hΦ_det : ∀ ξ, (fderiv ℝ Φ ξ).det ≠ 0)
    (hΦ_sq : Integrable (fun ξ ↦ ‖Φ ξ - ξ‖ ^ 2) (stdGaussian (NoiseSpace d n)))
    (hΦ_diag : ∀ i : Fin n × (Fin d ⊕ Fin d), Integrable
      (fun ξ ↦ ⟪EuclideanSpace.single i 1,
        (fderiv ℝ Φ ξ - ContinuousLinearMap.id ℝ (NoiseSpace d n))
          (EuclideanSpace.single i 1)⟫)
      (stdGaussian (NoiseSpace d n)))
    (hΦ_log : Integrable (fun ξ ↦ Real.log |(fderiv ℝ Φ ξ).det|)
      (stdGaussian (NoiseSpace d n))) :
    dTV (obaboLaw gradU γ h n z) (obaboLaw gradU γ h n zTilde) ≤
      (1 / 2 : ℝ) * √(∫ ξ, (‖Φ ξ - ξ‖ ^ 2 +
        2 * LinearMap.trace ℝ (NoiseSpace d n)
          ((fderiv ℝ Φ ξ).toLinearMap - LinearMap.id) -
        2 * Real.log |(fderiv ℝ Φ ξ).det|)
        ∂(stdGaussian (NoiseSpace d n))) :=
  (dTV_obaboLaw_le_of_isCoalescenceMap hgrad hΦ_diff.continuous.measurable hΦ).trans
    (dTV_stdGaussian_map_diffeo_le hΦ_diff hΦ_bij hΦ_det hΦ_sq hΦ_diag hΦ_log)

end MultiStepAndCoalescence

end Papers.arxiv_2605_31088
