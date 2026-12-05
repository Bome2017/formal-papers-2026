module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.PoissonDisk2D
public import PaperLib.NumericalAnalysis.FiniteElement.BiquadraticQ2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic

/-!
# Explicit Half-Disk Vertical-Edge Acoustic Stencils, $Q_2$ Consistency, and Semi-Discrete Symbols

This module formalizes the explicit two-dimensional vertical-face midpoint acoustic point update
(Appendix B, `main.tex` L2160–2390) and the semi-discrete Active Flux
vertical-edge Fourier generator and third-order Runge–Kutta polynomial (Section 6, `main.tex`
L1977–2002) of Duraisamy (arXiv:2605.12915v1):

1. **Frobenius Contractions and Explicit $3 \times 3$ Half-Disk Nodal Stencils**:
   Real and complex $3 \times 3$ nodal contractions `stencilPair` and `stencilPairComplex`, all six
   right-cell polynomial stencil matrices (`stencilARuu`, `stencilARuv`, `stencilARup`,
   `stencilARvv`, `stencilARvp`, `stencilARpp`), all six left-cell polynomial stencil matrices
   (`stencilALuu`, `stencilALuv`, `stencilALup`, `stencilALvv`, `stencilALvp`, `stencilALpp`),
   half-plane contributions (`vertEdgeUR`, `vertEdgeVR`, `vertEdgePR`, `vertEdgeUL`, `vertEdgeVL`,
   `vertEdgePL`), full vertical-edge updates (`vertEdgeAcousticU`, `vertEdgeAcousticV`,
   `vertEdgeAcousticP`), and the frozen-invariant density update `vertEdgeAcousticRho`.
2. **Reflection Symmetries, Conservation Sums, and 1D Planar Riemann Jump Law**:
   Exact left-right $x$-reflection (`Fin.rev i`) and top-bottom $y$-reflection (`Fin.rev j`)
   symmetries across all twelve stencils, exact partition-of-unity and zero-mean weight sums for
   every $\nu \in \mathbb{R}$, uniform-state preservation, and the exact 1D acoustic Riemann jump
   law on piecewise-constant left/right cell states.
3. **Exact 2D Classical Poisson PDE Consistency and Half-Disk Integral Derivation on $Q_2$ Data**:
   Physical right/left cell nodal coordinates relative to the vertical face midpoint $P = (0, 0)$,
   equivalence between `vertEdgeAcousticU`, `vertEdgeAcousticV`, `vertEdgeAcousticP` and the
   classical 2D Poisson wave operators `poissonAcousticU`, `poissonAcousticV`, `poissonAcousticPi`
   on arbitrary smooth global biquadratic (`q2Eval`) initial data, and the exact single-half-disk
   Poisson wave integral decomposition of `vertEdgePR` (isolating the Chebyshev interface
   normal-velocity trace jump and proving exact agreement on zero-normal-trace $Q_2$ fields).
4. **RK3 Time-Integration Polynomial and Semi-Discrete Vertical-Edge Generator**:
   Algebraic third-order Runge–Kutta stability polynomial `rk3Poly`, universal
   $\mathcal{O}(\|z\|^4)$ matching to `NormedSpace.exp` in any complete normed
   $\mathbb{R}$-algebra, quantitative complex error bound and cubic Taylor jet at $0$, exact 1D
   $Q_2$ Lagrange derivative provenance of `sdDxLeftSymbol`, `sdDxRightSymbol`, and
   `sdDyEdgeSymbol` at the vertical edge, and the $4 \times 4$ vertical-edge semi-discrete
   generator `vertEdgeSemiDiscreteGen`.

## Main declarations

* `Papers.arxiv_2605_12915.stencilPair`, `Papers.arxiv_2605_12915.stencilPairComplex`
* `Papers.arxiv_2605_12915.stencilARuu`, `Papers.arxiv_2605_12915.stencilARuv`,
  `Papers.arxiv_2605_12915.stencilARup`, `Papers.arxiv_2605_12915.stencilARvv`,
  `Papers.arxiv_2605_12915.stencilARvp`, `Papers.arxiv_2605_12915.stencilARpp`
* `Papers.arxiv_2605_12915.stencilALuu`, `Papers.arxiv_2605_12915.stencilALuv`,
  `Papers.arxiv_2605_12915.stencilALup`, `Papers.arxiv_2605_12915.stencilALvv`,
  `Papers.arxiv_2605_12915.stencilALvp`, `Papers.arxiv_2605_12915.stencilALpp`
* `Papers.arxiv_2605_12915.vertEdgeAcousticU`, `Papers.arxiv_2605_12915.vertEdgeAcousticV`,
  `Papers.arxiv_2605_12915.vertEdgeAcousticP`, `Papers.arxiv_2605_12915.vertEdgeAcousticRho`
* `Papers.arxiv_2605_12915.vertEdgeAcoustic_riemann_jump`,
  `Papers.arxiv_2605_12915.vertEdgeAcoustic_uniform_state`
* `Papers.arxiv_2605_12915.vertEdgeAcoustic_q2Eval_eq_poisson`,
  `Papers.arxiv_2605_12915.vertEdgePR_q2Eval`,
  `Papers.arxiv_2605_12915.vertEdgePR_q2Eval_zero_normal_trace`
* `Papers.arxiv_2605_12915.rk3Poly`, `Papers.arxiv_2605_12915.rk3Poly_sub_exp_isBigO`,
  `Papers.arxiv_2605_12915.rk3Poly_complex_taylor_jet`
* `Papers.arxiv_2605_12915.sdDxLeftSymbol`, `Papers.arxiv_2605_12915.sdDxRightSymbol`,
  `Papers.arxiv_2605_12915.sdDyEdgeSymbol`, `Papers.arxiv_2605_12915.vertEdgeSemiDiscreteGen`

## Source correspondence

* `main.tex` (arXiv:2605.12915v1):
  - Appendix B (`\label{sec:acoustic_update}`, L2160–2390): explicit right-cell and left-cell $3
    \times 3$ vertical-edge nodal stencils (L2191–2266, L2295–2371), half-plane contractions
    (L2172–2184, L2276–2288), full acoustic point values (L2378–2380), and frozen-invariant density
    update (L2385–2388).
  - Section 6 (`\label{eq:scalar-acoustic-pressure-gain}`, L1850–1860;
    `\label{eq:vertical-edge-sd-generator}`, L1977–2002): complex Fourier stencil contraction,
    semi-discrete vertical-edge generator $M_{\mathrm{SD}}^{E_v}(\mathbf{k})$, one-sided $Q_2$ edge
    normal derivative symbols $D_{x,L}^{E_v}, D_{x,R}^{E_v}$, tangential edge-centered difference
    $D_y^{E_v}$, and SSPRK3 stability polynomial $\Phi_3(Z) = I + Z + \frac{1}{2} Z^2 +
    \frac{1}{6} Z^3$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12915

open AcousticWave FiniteElement
open scoped Topology Asymptotics

/-! ### 1. Frobenius Contractions and Explicit $3 \times 3$ Half-Disk Nodal Stencils -/

/-- Real $3 \times 3$ Frobenius nodal contraction $\langle A, U \rangle = \sum_{i,j=0}^2 A_{ij}
U_{ij}$ (`main.tex` L2172–2184). -/
def stencilPair (A U : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * U i j

/-- Definitional equation for `stencilPair`. -/
theorem stencilPair_def (A U : Fin 3 → Fin 3 → ℝ) :
    stencilPair A U = ∑ i : Fin 3, ∑ j : Fin 3, A i j * U i j := by rfl

/-- Explicit nine-term expansion of `stencilPair`. -/
theorem stencilPair_eq_nine (A U : Fin 3 → Fin 3 → ℝ) :
    stencilPair A U =
      (A 0 0 * U 0 0 + A 0 1 * U 0 1 + A 0 2 * U 0 2) +
      (A 1 0 * U 1 0 + A 1 1 * U 1 1 + A 1 2 * U 1 2) +
      (A 2 0 * U 2 0 + A 2 1 * U 2 1 + A 2 2 * U 2 2) := by
  simp only [stencilPair, Fin.sum_univ_three]

/-- `stencilPair` vanishes when the left array is zero. -/
@[simp] theorem stencilPair_zero_left (U : Fin 3 → Fin 3 → ℝ) :
    stencilPair (fun _ _ ↦ 0) U = 0 := by simp [stencilPair]

/-- `stencilPair` vanishes when the right array is zero. -/
@[simp] theorem stencilPair_zero_right (A : Fin 3 → Fin 3 → ℝ) :
    stencilPair A (fun _ _ ↦ 0) = 0 := by simp [stencilPair]

/-- Left additivity of `stencilPair`. -/
theorem stencilPair_add_left (A B U : Fin 3 → Fin 3 → ℝ) :
    stencilPair (fun i j ↦ A i j + B i j) U = stencilPair A U + stencilPair B U := by
  simp only [stencilPair, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `stencilPair`. -/
theorem stencilPair_add_right (A U V : Fin 3 → Fin 3 → ℝ) :
    stencilPair A (fun i j ↦ U i j + V i j) = stencilPair A U + stencilPair A V := by
  simp only [stencilPair, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `stencilPair`. -/
theorem stencilPair_smul_left (c : ℝ) (A U : Fin 3 → Fin 3 → ℝ) :
    stencilPair (fun i j ↦ c * A i j) U = c * stencilPair A U := by
  simp only [stencilPair, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `stencilPair`. -/
theorem stencilPair_smul_right (c : ℝ) (A U : Fin 3 → Fin 3 → ℝ) :
    stencilPair A (fun i j ↦ c * U i j) = c * stencilPair A U := by
  simp only [stencilPair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left negation of `stencilPair`. -/
theorem stencilPair_neg_left (A U : Fin 3 → Fin 3 → ℝ) :
    stencilPair (fun i j ↦ -A i j) U = -stencilPair A U := by
  simpa using stencilPair_smul_left (-1) A U

/-- Right negation of `stencilPair`. -/
theorem stencilPair_neg_right (A U : Fin 3 → Fin 3 → ℝ) :
    stencilPair A (fun i j ↦ -U i j) = -stencilPair A U := by
  simpa using stencilPair_smul_right (-1) A U

/-- Symmetry of `stencilPair`. -/
theorem stencilPair_comm (A U : Fin 3 → Fin 3 → ℝ) : stencilPair A U = stencilPair U A := by
  simp only [stencilPair, mul_comm]

/-- Contracting `A` against a constant nodal array `(i, j) ↦ c` scales the weight sum by `c`. -/
theorem stencilPair_const_right (A : Fin 3 → Fin 3 → ℝ) (c : ℝ) :
    stencilPair A (fun _ _ ↦ c) = (∑ i : Fin 3, ∑ j : Fin 3, A i j) * c := by
  simp only [stencilPair, Finset.sum_mul]

/-- Complex $3 \times 3$ Frobenius nodal contraction $\langle A, \Phi \rangle = \sum_{i,j=0}^2
A_{ij} \Phi_{ij}$ for Fourier phase arrays $\Phi : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3 \to
\mathbb{C}$ (`main.tex` `\label{eq:scalar-acoustic-pressure-gain}`, L1840–1860). -/
def stencilPairComplex (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j : ℂ) * Φ i j

/-- Definitional equation for `stencilPairComplex`. -/
theorem stencilPairComplex_def (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex A Φ = ∑ i : Fin 3, ∑ j : Fin 3, (A i j : ℂ) * Φ i j := by rfl

/-- Explicit nine-term expansion of `stencilPairComplex` for symbolic Fourier analysis without
`unfold`. -/
theorem stencilPairComplex_eq_nine (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex A Φ =
      ((A 0 0 : ℂ) * Φ 0 0 + (A 0 1 : ℂ) * Φ 0 1 + (A 0 2 : ℂ) * Φ 0 2) +
      ((A 1 0 : ℂ) * Φ 1 0 + (A 1 1 : ℂ) * Φ 1 1 + (A 1 2 : ℂ) * Φ 1 2) +
      ((A 2 0 : ℂ) * Φ 2 0 + (A 2 1 : ℂ) * Φ 2 1 + (A 2 2 : ℂ) * Φ 2 2) := by
  simp only [stencilPairComplex, Fin.sum_univ_three]

/-- `stencilPairComplex` vanishes when the stencil array is zero. -/
@[simp] theorem stencilPairComplex_zero_left (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex (fun _ _ ↦ 0) Φ = 0 := by simp [stencilPairComplex]

/-- `stencilPairComplex` vanishes when the complex phase array is zero. -/
@[simp] theorem stencilPairComplex_zero_right (A : Fin 3 → Fin 3 → ℝ) :
    stencilPairComplex A (fun _ _ ↦ 0) = 0 := by simp [stencilPairComplex]

/-- Left additivity of `stencilPairComplex` in the real stencil. -/
theorem stencilPairComplex_add_left (A B : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex (fun i j ↦ A i j + B i j) Φ =
      stencilPairComplex A Φ + stencilPairComplex B Φ := by
  simp only [stencilPairComplex, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `stencilPairComplex` in the complex phase array. -/
theorem stencilPairComplex_add_right (A : Fin 3 → Fin 3 → ℝ) (Φ Ψ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex A (fun i j ↦ Φ i j + Ψ i j) =
      stencilPairComplex A Φ + stencilPairComplex A Ψ := by
  simp only [stencilPairComplex, mul_add, Finset.sum_add_distrib]

/-- Left real-scalar homogeneity of `stencilPairComplex`. -/
theorem stencilPairComplex_smul_left (c : ℝ) (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex (fun i j ↦ c * A i j) Φ = (c : ℂ) * stencilPairComplex A Φ := by
  simp only [stencilPairComplex, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]

/-- Right complex-scalar homogeneity of `stencilPairComplex`. -/
theorem stencilPairComplex_smul_right (z : ℂ) (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex A (fun i j ↦ z * Φ i j) = z * stencilPairComplex A Φ := by
  simp only [stencilPairComplex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left negation of `stencilPairComplex`. -/
theorem stencilPairComplex_neg_left (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex (fun i j ↦ -A i j) Φ = -stencilPairComplex A Φ := by
  simpa using stencilPairComplex_smul_left (-1) A Φ

/-- Right negation of `stencilPairComplex`. -/
theorem stencilPairComplex_neg_right (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex A (fun i j ↦ -Φ i j) = -stencilPairComplex A Φ := by
  simpa using stencilPairComplex_smul_right (-1) A Φ

/-- Contracting `A` against a constant complex value `z` scales the real weight sum by `z`. -/
theorem stencilPairComplex_const_right (A : Fin 3 → Fin 3 → ℝ) (z : ℂ) :
    stencilPairComplex A (fun _ _ ↦ z) = ((∑ i : Fin 3, ∑ j : Fin 3, A i j : ℝ) : ℂ) * z := by
  simp only [stencilPairComplex, Complex.ofReal_sum, Finset.sum_mul]

/-- Compatibility of `stencilPairComplex` with real arrays coerced to `ℂ`. -/
theorem stencilPairComplex_ofReal (A U : Fin 3 → Fin 3 → ℝ) :
    stencilPairComplex A (fun i j ↦ (U i j : ℂ)) = (stencilPair A U : ℂ) := by
  simp only [stencilPairComplex, stencilPair, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Row-reversal duality (`Fin.rev`) for `stencilPairComplex`. -/
theorem stencilPairComplex_rev_rows (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 3 → Fin 3 → ℂ) :
    stencilPairComplex (fun i j ↦ A (Fin.rev i) j) Φ =
      stencilPairComplex A (fun i j ↦ Φ (Fin.rev i) j) := by
  simp only [stencilPairComplex_eq_nine]; dsimp; ring

/-- Right-cell $u$-$u$ nodal stencil $A^R_{uu}(\nu)$ (`main.tex` L2191–2202). -/
def stencilARuu (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 3 * (2 * ν - 3) / 6 | 0, 2 => ν ^ 3 * (2 * ν - 3) / 6
  | 0, 1 => -(4 * ν ^ 4 - 6 * ν ^ 3 - 6 * ν ^ 2 + 9 * ν - 3) / 6
  | 1, 0 => -(2 * ν ^ 3 * (ν - 1)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 1)) / 3
  | 1, 1 => 2 * ν * (ν - 1) * (2 * ν ^ 2 - 3) / 3
  | 2, 0 => ν ^ 3 * (2 * ν - 1) / 6 | 2, 2 => ν ^ 3 * (2 * ν - 1) / 6
  | 2, 1 => -(ν * (2 * ν - 1) * (2 * ν ^ 2 - 3)) / 6

/-- Definitional equation for `stencilARuu`. -/
theorem stencilARuu_def (ν : ℝ) (i j : Fin 3) :
    stencilARuu ν i j = match i, j with
      | 0, 0 => ν ^ 3 * (2 * ν - 3) / 6 | 0, 2 => ν ^ 3 * (2 * ν - 3) / 6
      | 0, 1 => -(4 * ν ^ 4 - 6 * ν ^ 3 - 6 * ν ^ 2 + 9 * ν - 3) / 6
      | 1, 0 => -(2 * ν ^ 3 * (ν - 1)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 1)) / 3
      | 1, 1 => 2 * ν * (ν - 1) * (2 * ν ^ 2 - 3) / 3
      | 2, 0 => ν ^ 3 * (2 * ν - 1) / 6 | 2, 2 => ν ^ 3 * (2 * ν - 1) / 6
      | 2, 1 => -(ν * (2 * ν - 1) * (2 * ν ^ 2 - 3)) / 6 := by rfl

/-- Right-cell $u$-$v$ nodal stencil $A^R_{uv}(\nu)$ (`main.tex` L2205–2213). -/
def stencilARuv (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12 | 0, 1 => 0
  | 0, 2 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12
  | 1, 0 => ν ^ 2 * (2 * ν - 3) / 3 | 1, 1 => 0 | 1, 2 => -(ν ^ 2 * (2 * ν - 3)) / 3
  | 2, 0 => -(ν ^ 2 * (4 * ν - 3)) / 12 | 2, 1 => 0 | 2, 2 => ν ^ 2 * (4 * ν - 3) / 12

/-- Definitional equation for `stencilARuv`. -/
theorem stencilARuv_def (ν : ℝ) (i j : Fin 3) :
    stencilARuv ν i j = match i, j with
      | 0, 0 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12 | 0, 1 => 0
      | 0, 2 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12
      | 1, 0 => ν ^ 2 * (2 * ν - 3) / 3 | 1, 1 => 0 | 1, 2 => -(ν ^ 2 * (2 * ν - 3)) / 3
      | 2, 0 => -(ν ^ 2 * (4 * ν - 3)) / 12 | 2, 1 => 0
      | 2, 2 => ν ^ 2 * (4 * ν - 3) / 12 := by rfl

/-- Right-cell $u$-$p$ nodal stencil $A^R_{up}(\nu)$ (`main.tex` L2216–2227). -/
def stencilARup (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => -(ν ^ 2 * (ν - 1) ^ 2) / 2 | 0, 2 => -(ν ^ 2 * (ν - 1) ^ 2) / 2
  | 0, 1 => (ν - 1) * (2 * ν ^ 3 - 2 * ν ^ 2 - 2 * ν + 1) / 2
  | 1, 0 => ν ^ 3 * (3 * ν - 4) / 3 | 1, 2 => ν ^ 3 * (3 * ν - 4) / 3
  | 1, 1 => -(2 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3)) / 3
  | 2, 0 => -(ν ^ 3 * (3 * ν - 2)) / 6 | 2, 2 => -(ν ^ 3 * (3 * ν - 2)) / 6
  | 2, 1 => ν * (6 * ν ^ 3 - 4 * ν ^ 2 - 6 * ν + 3) / 6

/-- Definitional equation for `stencilARup`. -/
theorem stencilARup_def (ν : ℝ) (i j : Fin 3) :
    stencilARup ν i j = match i, j with
      | 0, 0 => -(ν ^ 2 * (ν - 1) ^ 2) / 2 | 0, 2 => -(ν ^ 2 * (ν - 1) ^ 2) / 2
      | 0, 1 => (ν - 1) * (2 * ν ^ 3 - 2 * ν ^ 2 - 2 * ν + 1) / 2
      | 1, 0 => ν ^ 3 * (3 * ν - 4) / 3 | 1, 2 => ν ^ 3 * (3 * ν - 4) / 3
      | 1, 1 => -(2 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3)) / 3
      | 2, 0 => -(ν ^ 3 * (3 * ν - 2)) / 6 | 2, 2 => -(ν ^ 3 * (3 * ν - 2)) / 6
      | 2, 1 => ν * (6 * ν ^ 3 - 4 * ν ^ 2 - 6 * ν + 3) / 6 := by rfl

/-- Right-cell $v$-$v$ nodal stencil $A^R_{vv}(\nu)$ (`main.tex` L2230–2241). -/
def stencilARvv (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3 | 0, 2 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3
  | 0, 1 => -(4 * ν ^ 4 - 12 * ν ^ 3 + 12 * ν ^ 2 - 3) / 6
  | 1, 0 => -(2 * ν ^ 3 * (ν - 2)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 2)) / 3
  | 1, 1 => 4 * ν ^ 3 * (ν - 2) / 3
  | 2, 0 => ν ^ 3 * (ν - 1) / 3 | 2, 2 => ν ^ 3 * (ν - 1) / 3
  | 2, 1 => -(2 * ν ^ 3 * (ν - 1)) / 3

/-- Definitional equation for `stencilARvv`. -/
theorem stencilARvv_def (ν : ℝ) (i j : Fin 3) :
    stencilARvv ν i j = match i, j with
      | 0, 0 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3 | 0, 2 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3
      | 0, 1 => -(4 * ν ^ 4 - 12 * ν ^ 3 + 12 * ν ^ 2 - 3) / 6
      | 1, 0 => -(2 * ν ^ 3 * (ν - 2)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 2)) / 3
      | 1, 1 => 4 * ν ^ 3 * (ν - 2) / 3
      | 2, 0 => ν ^ 3 * (ν - 1) / 3 | 2, 2 => ν ^ 3 * (ν - 1) / 3
      | 2, 1 => -(2 * ν ^ 3 * (ν - 1)) / 3 := by rfl

/-- Right-cell $v$-$p$ nodal stencil $A^R_{vp}(\nu)$ (`main.tex` L2244–2252). -/
def stencilARvp (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 | 0, 1 => 0
  | 0, 2 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12
  | 1, 0 => -(ν ^ 2 * (2 * ν - 3)) / 3 | 1, 1 => 0 | 1, 2 => ν ^ 2 * (2 * ν - 3) / 3
  | 2, 0 => ν ^ 2 * (4 * ν - 3) / 12 | 2, 1 => 0 | 2, 2 => -(ν ^ 2 * (4 * ν - 3)) / 12

/-- Definitional equation for `stencilARvp`. -/
theorem stencilARvp_def (ν : ℝ) (i j : Fin 3) :
    stencilARvp ν i j = match i, j with
      | 0, 0 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 | 0, 1 => 0
      | 0, 2 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12
      | 1, 0 => -(ν ^ 2 * (2 * ν - 3)) / 3 | 1, 1 => 0 | 1, 2 => ν ^ 2 * (2 * ν - 3) / 3
      | 2, 0 => ν ^ 2 * (4 * ν - 3) / 12 | 2, 1 => 0
      | 2, 2 => -(ν ^ 2 * (4 * ν - 3)) / 12 := by rfl

/-- Right-cell $p$-$p$ nodal stencil $A^R_{pp}(\nu)$ (`main.tex` L2255–2266). -/
def stencilARpp (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6 | 0, 2 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6
  | 0, 1 => -(8 * ν ^ 4 - 18 * ν ^ 3 + 6 * ν ^ 2 + 9 * ν - 3) / 6
  | 1, 0 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3 | 1, 2 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3
  | 1, 1 => 2 * ν * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3) / 3
  | 2, 0 => ν ^ 3 * (4 * ν - 3) / 6 | 2, 2 => ν ^ 3 * (4 * ν - 3) / 6
  | 2, 1 => -(ν * (8 * ν ^ 3 - 6 * ν ^ 2 - 6 * ν + 3)) / 6

/-- Definitional equation for `stencilARpp`. -/
theorem stencilARpp_def (ν : ℝ) (i j : Fin 3) :
    stencilARpp ν i j = match i, j with
      | 0, 0 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6 | 0, 2 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6
      | 0, 1 => -(8 * ν ^ 4 - 18 * ν ^ 3 + 6 * ν ^ 2 + 9 * ν - 3) / 6
      | 1, 0 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3 | 1, 2 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3
      | 1, 1 => 2 * ν * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3) / 3
      | 2, 0 => ν ^ 3 * (4 * ν - 3) / 6 | 2, 2 => ν ^ 3 * (4 * ν - 3) / 6
      | 2, 1 => -(ν * (8 * ν ^ 3 - 6 * ν ^ 2 - 6 * ν + 3)) / 6 := by rfl

/-- Left-cell $u$-$u$ nodal stencil $A^L_{uu}(\nu)$ (`main.tex` L2295–2306). -/
def stencilALuu (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 3 * (2 * ν - 1) / 6 | 0, 2 => ν ^ 3 * (2 * ν - 1) / 6
  | 0, 1 => -(ν * (2 * ν - 1) * (2 * ν ^ 2 - 3)) / 6
  | 1, 0 => -(2 * ν ^ 3 * (ν - 1)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 1)) / 3
  | 1, 1 => 2 * ν * (ν - 1) * (2 * ν ^ 2 - 3) / 3
  | 2, 0 => ν ^ 3 * (2 * ν - 3) / 6 | 2, 2 => ν ^ 3 * (2 * ν - 3) / 6
  | 2, 1 => -(4 * ν ^ 4 - 6 * ν ^ 3 - 6 * ν ^ 2 + 9 * ν - 3) / 6

/-- Definitional equation for `stencilALuu`. -/
theorem stencilALuu_def (ν : ℝ) (i j : Fin 3) :
    stencilALuu ν i j = match i, j with
      | 0, 0 => ν ^ 3 * (2 * ν - 1) / 6 | 0, 2 => ν ^ 3 * (2 * ν - 1) / 6
      | 0, 1 => -(ν * (2 * ν - 1) * (2 * ν ^ 2 - 3)) / 6
      | 1, 0 => -(2 * ν ^ 3 * (ν - 1)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 1)) / 3
      | 1, 1 => 2 * ν * (ν - 1) * (2 * ν ^ 2 - 3) / 3
      | 2, 0 => ν ^ 3 * (2 * ν - 3) / 6 | 2, 2 => ν ^ 3 * (2 * ν - 3) / 6
      | 2, 1 => -(4 * ν ^ 4 - 6 * ν ^ 3 - 6 * ν ^ 2 + 9 * ν - 3) / 6 := by rfl

/-- Left-cell $u$-$v$ nodal stencil $A^L_{uv}(\nu)$ (`main.tex` L2309–2317). -/
def stencilALuv (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 2 * (4 * ν - 3) / 12 | 0, 1 => 0 | 0, 2 => -(ν ^ 2 * (4 * ν - 3)) / 12
  | 1, 0 => -(ν ^ 2 * (2 * ν - 3)) / 3 | 1, 1 => 0 | 1, 2 => ν ^ 2 * (2 * ν - 3) / 3
  | 2, 0 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 | 2, 1 => 0
  | 2, 2 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12

/-- Definitional equation for `stencilALuv`. -/
theorem stencilALuv_def (ν : ℝ) (i j : Fin 3) :
    stencilALuv ν i j = match i, j with
      | 0, 0 => ν ^ 2 * (4 * ν - 3) / 12 | 0, 1 => 0 | 0, 2 => -(ν ^ 2 * (4 * ν - 3)) / 12
      | 1, 0 => -(ν ^ 2 * (2 * ν - 3)) / 3 | 1, 1 => 0 | 1, 2 => ν ^ 2 * (2 * ν - 3) / 3
      | 2, 0 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 | 2, 1 => 0
      | 2, 2 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12 := by rfl

/-- Left-cell $u$-$p$ nodal stencil $A^L_{up}(\nu)$ (`main.tex` L2320–2331). -/
def stencilALup (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 3 * (3 * ν - 2) / 6 | 0, 2 => ν ^ 3 * (3 * ν - 2) / 6
  | 0, 1 => -(ν * (6 * ν ^ 3 - 4 * ν ^ 2 - 6 * ν + 3)) / 6
  | 1, 0 => -(ν ^ 3 * (3 * ν - 4)) / 3 | 1, 2 => -(ν ^ 3 * (3 * ν - 4)) / 3
  | 1, 1 => 2 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3) / 3
  | 2, 0 => ν ^ 2 * (ν - 1) ^ 2 / 2 | 2, 2 => ν ^ 2 * (ν - 1) ^ 2 / 2
  | 2, 1 => -((ν - 1) * (2 * ν ^ 3 - 2 * ν ^ 2 - 2 * ν + 1)) / 2

/-- Definitional equation for `stencilALup`. -/
theorem stencilALup_def (ν : ℝ) (i j : Fin 3) :
    stencilALup ν i j = match i, j with
      | 0, 0 => ν ^ 3 * (3 * ν - 2) / 6 | 0, 2 => ν ^ 3 * (3 * ν - 2) / 6
      | 0, 1 => -(ν * (6 * ν ^ 3 - 4 * ν ^ 2 - 6 * ν + 3)) / 6
      | 1, 0 => -(ν ^ 3 * (3 * ν - 4)) / 3 | 1, 2 => -(ν ^ 3 * (3 * ν - 4)) / 3
      | 1, 1 => 2 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3) / 3
      | 2, 0 => ν ^ 2 * (ν - 1) ^ 2 / 2 | 2, 2 => ν ^ 2 * (ν - 1) ^ 2 / 2
      | 2, 1 => -((ν - 1) * (2 * ν ^ 3 - 2 * ν ^ 2 - 2 * ν + 1)) / 2 := by rfl

/-- Left-cell $v$-$v$ nodal stencil $A^L_{vv}(\nu)$ (`main.tex` L2334–2345). -/
def stencilALvv (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 3 * (ν - 1) / 3 | 0, 2 => ν ^ 3 * (ν - 1) / 3
  | 0, 1 => -(2 * ν ^ 3 * (ν - 1)) / 3
  | 1, 0 => -(2 * ν ^ 3 * (ν - 2)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 2)) / 3
  | 1, 1 => 4 * ν ^ 3 * (ν - 2) / 3
  | 2, 0 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3 | 2, 2 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3
  | 2, 1 => -(4 * ν ^ 4 - 12 * ν ^ 3 + 12 * ν ^ 2 - 3) / 6

/-- Definitional equation for `stencilALvv`. -/
theorem stencilALvv_def (ν : ℝ) (i j : Fin 3) :
    stencilALvv ν i j = match i, j with
      | 0, 0 => ν ^ 3 * (ν - 1) / 3 | 0, 2 => ν ^ 3 * (ν - 1) / 3
      | 0, 1 => -(2 * ν ^ 3 * (ν - 1)) / 3
      | 1, 0 => -(2 * ν ^ 3 * (ν - 2)) / 3 | 1, 2 => -(2 * ν ^ 3 * (ν - 2)) / 3
      | 1, 1 => 4 * ν ^ 3 * (ν - 2) / 3
      | 2, 0 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3 | 2, 2 => ν ^ 2 * (ν ^ 2 - 3 * ν + 3) / 3
      | 2, 1 => -(4 * ν ^ 4 - 12 * ν ^ 3 + 12 * ν ^ 2 - 3) / 6 := by rfl

/-- Left-cell $v$-$p$ nodal stencil $A^L_{vp}(\nu)$ (`main.tex` L2348–2356). -/
def stencilALvp (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 2 * (4 * ν - 3) / 12 | 0, 1 => 0 | 0, 2 => -(ν ^ 2 * (4 * ν - 3)) / 12
  | 1, 0 => -(ν ^ 2 * (2 * ν - 3)) / 3 | 1, 1 => 0 | 1, 2 => ν ^ 2 * (2 * ν - 3) / 3
  | 2, 0 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 | 2, 1 => 0
  | 2, 2 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12

/-- Definitional equation for `stencilALvp`. -/
theorem stencilALvp_def (ν : ℝ) (i j : Fin 3) :
    stencilALvp ν i j = match i, j with
      | 0, 0 => ν ^ 2 * (4 * ν - 3) / 12 | 0, 1 => 0 | 0, 2 => -(ν ^ 2 * (4 * ν - 3)) / 12
      | 1, 0 => -(ν ^ 2 * (2 * ν - 3)) / 3 | 1, 1 => 0 | 1, 2 => ν ^ 2 * (2 * ν - 3) / 3
      | 2, 0 => ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 | 2, 1 => 0
      | 2, 2 => -(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12 := by rfl

/-- Left-cell $p$-$p$ nodal stencil $A^L_{pp}(\nu)$ (`main.tex` L2359–2371). -/
def stencilALpp (ν : ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => ν ^ 3 * (4 * ν - 3) / 6 | 0, 2 => ν ^ 3 * (4 * ν - 3) / 6
  | 0, 1 => -(ν * (8 * ν ^ 3 - 6 * ν ^ 2 - 6 * ν + 3)) / 6
  | 1, 0 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3 | 1, 2 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3
  | 1, 1 => 2 * ν * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3) / 3
  | 2, 0 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6 | 2, 2 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6
  | 2, 1 => -(8 * ν ^ 4 - 18 * ν ^ 3 + 6 * ν ^ 2 + 9 * ν - 3) / 6

/-- Definitional equation for `stencilALpp`. -/
theorem stencilALpp_def (ν : ℝ) (i j : Fin 3) :
    stencilALpp ν i j = match i, j with
      | 0, 0 => ν ^ 3 * (4 * ν - 3) / 6 | 0, 2 => ν ^ 3 * (4 * ν - 3) / 6
      | 0, 1 => -(ν * (8 * ν ^ 3 - 6 * ν ^ 2 - 6 * ν + 3)) / 6
      | 1, 0 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3 | 1, 2 => -(2 * ν ^ 3 * (2 * ν - 3)) / 3
      | 1, 1 => 2 * ν * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3) / 3
      | 2, 0 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6 | 2, 2 => ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6
      | 2, 1 => -(8 * ν ^ 4 - 18 * ν ^ 3 + 6 * ν ^ 2 + 9 * ν - 3) / 6 := by rfl

/-- Right half-plane normal-velocity contribution $U_R$ (`main.tex` L2172–2175). -/
def vertEdgeUR (ν Zstar : ℝ) (UR VR PR : Fin 3 → Fin 3 → ℝ) : ℝ :=
  stencilPair (stencilARuu ν) UR + stencilPair (stencilARuv ν) VR +
    (1 / Zstar) * stencilPair (stencilARup ν) PR

/-- Definitional equation for `vertEdgeUR`. -/
theorem vertEdgeUR_def (ν Zstar : ℝ) (UR VR PR : Fin 3 → Fin 3 → ℝ) :
    vertEdgeUR ν Zstar UR VR PR =
      stencilPair (stencilARuu ν) UR + stencilPair (stencilARuv ν) VR +
        (1 / Zstar) * stencilPair (stencilARup ν) PR := by rfl

/-- Right half-plane tangential-velocity contribution $V_R$ (`main.tex` L2176–2179). -/
def vertEdgeVR (ν Zstar : ℝ) (UR VR PR : Fin 3 → Fin 3 → ℝ) : ℝ :=
  stencilPair (stencilARuv ν) UR + stencilPair (stencilARvv ν) VR +
    (1 / Zstar) * stencilPair (stencilARvp ν) PR

/-- Definitional equation for `vertEdgeVR`. -/
theorem vertEdgeVR_def (ν Zstar : ℝ) (UR VR PR : Fin 3 → Fin 3 → ℝ) :
    vertEdgeVR ν Zstar UR VR PR =
      stencilPair (stencilARuv ν) UR + stencilPair (stencilARvv ν) VR +
        (1 / Zstar) * stencilPair (stencilARvp ν) PR := by rfl

/-- Right half-plane pressure contribution $P_R$ (`main.tex` L2180–2184). -/
def vertEdgePR (ν Zstar : ℝ) (UR VR PR : Fin 3 → Fin 3 → ℝ) : ℝ :=
  Zstar * stencilPair (stencilARup ν) UR + Zstar * stencilPair (stencilARvp ν) VR +
    stencilPair (stencilARpp ν) PR

/-- Definitional equation for `vertEdgePR`. -/
theorem vertEdgePR_def (ν Zstar : ℝ) (UR VR PR : Fin 3 → Fin 3 → ℝ) :
    vertEdgePR ν Zstar UR VR PR =
      Zstar * stencilPair (stencilARup ν) UR + Zstar * stencilPair (stencilARvp ν) VR +
        stencilPair (stencilARpp ν) PR := by rfl

/-- Left half-plane normal-velocity contribution $U_L$ (`main.tex` L2276–2279). -/
def vertEdgeUL (ν Zstar : ℝ) (UL VL PL : Fin 3 → Fin 3 → ℝ) : ℝ :=
  stencilPair (stencilALuu ν) UL + stencilPair (stencilALuv ν) VL +
    (1 / Zstar) * stencilPair (stencilALup ν) PL

/-- Definitional equation for `vertEdgeUL`. -/
theorem vertEdgeUL_def (ν Zstar : ℝ) (UL VL PL : Fin 3 → Fin 3 → ℝ) :
    vertEdgeUL ν Zstar UL VL PL =
      stencilPair (stencilALuu ν) UL + stencilPair (stencilALuv ν) VL +
        (1 / Zstar) * stencilPair (stencilALup ν) PL := by rfl

/-- Left half-plane tangential-velocity contribution $V_L$ (`main.tex` L2280–2283). -/
def vertEdgeVL (ν Zstar : ℝ) (UL VL PL : Fin 3 → Fin 3 → ℝ) : ℝ :=
  stencilPair (stencilALuv ν) UL + stencilPair (stencilALvv ν) VL +
    (1 / Zstar) * stencilPair (stencilALvp ν) PL

/-- Definitional equation for `vertEdgeVL`. -/
theorem vertEdgeVL_def (ν Zstar : ℝ) (UL VL PL : Fin 3 → Fin 3 → ℝ) :
    vertEdgeVL ν Zstar UL VL PL =
      stencilPair (stencilALuv ν) UL + stencilPair (stencilALvv ν) VL +
        (1 / Zstar) * stencilPair (stencilALvp ν) PL := by rfl

/-- Left half-plane pressure contribution $P_L$ (`main.tex` L2284–2288). -/
def vertEdgePL (ν Zstar : ℝ) (UL VL PL : Fin 3 → Fin 3 → ℝ) : ℝ :=
  Zstar * stencilPair (stencilALup ν) UL + Zstar * stencilPair (stencilALvp ν) VL +
    stencilPair (stencilALpp ν) PL

/-- Definitional equation for `vertEdgePL`. -/
theorem vertEdgePL_def (ν Zstar : ℝ) (UL VL PL : Fin 3 → Fin 3 → ℝ) :
    vertEdgePL ν Zstar UL VL PL =
      Zstar * stencilPair (stencilALup ν) UL + Zstar * stencilPair (stencilALvp ν) VL +
        stencilPair (stencilALpp ν) PL := by rfl

/-- Full vertical-face midpoint acoustic normal velocity $u_{\mathrm{ac}}^{n+1}(P) = U_R + U_L$
(`main.tex` L2378). -/
def vertEdgeAcousticU (ν Zstar : ℝ) (UR VR PR UL VL PL : Fin 3 → Fin 3 → ℝ) : ℝ :=
  vertEdgeUR ν Zstar UR VR PR + vertEdgeUL ν Zstar UL VL PL

/-- Definitional equation for `vertEdgeAcousticU`. -/
theorem vertEdgeAcousticU_def (ν Zstar : ℝ) (UR VR PR UL VL PL : Fin 3 → Fin 3 → ℝ) :
    vertEdgeAcousticU ν Zstar UR VR PR UL VL PL =
      vertEdgeUR ν Zstar UR VR PR + vertEdgeUL ν Zstar UL VL PL := by rfl

/-- Full vertical-face midpoint acoustic tangential velocity $v_{\mathrm{ac}}^{n+1}(P) = V_R + V_L$
(`main.tex` L2379). -/
def vertEdgeAcousticV (ν Zstar : ℝ) (UR VR PR UL VL PL : Fin 3 → Fin 3 → ℝ) : ℝ :=
  vertEdgeVR ν Zstar UR VR PR + vertEdgeVL ν Zstar UL VL PL

/-- Definitional equation for `vertEdgeAcousticV`. -/
theorem vertEdgeAcousticV_def (ν Zstar : ℝ) (UR VR PR UL VL PL : Fin 3 → Fin 3 → ℝ) :
    vertEdgeAcousticV ν Zstar UR VR PR UL VL PL =
      vertEdgeVR ν Zstar UR VR PR + vertEdgeVL ν Zstar UL VL PL := by rfl

/-- Full vertical-face midpoint acoustic pressure $p_{\mathrm{ac}}^{n+1}(P) = P_R + P_L$
(`main.tex` L2380). -/
def vertEdgeAcousticP (ν Zstar : ℝ) (UR VR PR UL VL PL : Fin 3 → Fin 3 → ℝ) : ℝ :=
  vertEdgePR ν Zstar UR VR PR + vertEdgePL ν Zstar UL VL PL

/-- Definitional equation for `vertEdgeAcousticP`. -/
theorem vertEdgeAcousticP_def (ν Zstar : ℝ) (UR VR PR UL VL PL : Fin 3 → Fin 3 → ℝ) :
    vertEdgeAcousticP ν Zstar UR VR PR UL VL PL =
      vertEdgePR ν Zstar UR VR PR + vertEdgePL ν Zstar UL VL PL := by rfl

/-- Frozen-invariant vertical-face density update $\rho_{\mathrm{ac}}^{n+1}(P) = \rho_* +
(p_{\mathrm{ac}}^{n+1}(P) - p_*) / c_*^2$ (`main.tex` L2385–2388). -/
def vertEdgeAcousticRho (ρStar pStar cStar pAc : ℝ) : ℝ :=
  ρStar + (pAc - pStar) / cStar ^ 2

/-- Definitional equation for `vertEdgeAcousticRho`. -/
theorem vertEdgeAcousticRho_def (ρStar pStar cStar pAc : ℝ) :
    vertEdgeAcousticRho ρStar pStar cStar pAc = ρStar + (pAc - pStar) / cStar ^ 2 := by rfl

/-! ### 2. Reflection Symmetries, Conservation Sums, and 1D Planar Riemann Jump Law -/

/-- Exact anti-equality $A^R_{vp}(\nu)_{ij} = -A^R_{uv}(\nu)_{ij}$. -/
theorem stencilARvp_eq_neg_stencilARuv (ν : ℝ) (i j : Fin 3) :
    stencilARvp ν i j = -stencilARuv ν i j := by
  fin_cases i <;> fin_cases j <;> dsimp [stencilARvp, stencilARuv] <;> ring

/-- Exact equality $A^L_{vp}(\nu)_{ij} = A^L_{uv}(\nu)_{ij}$. -/
theorem stencilALvp_eq_stencilALuv (ν : ℝ) (i j : Fin 3) :
    stencilALvp ν i j = stencilALuv ν i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Left-right $x$-reflection symmetry $A^L_{uu}(\nu)_{ij} = A^R_{uu}(\nu)_{2-i, j}$. -/
theorem stencilALuu_eq_rev (ν : ℝ) (i j : Fin 3) :
    stencilALuu ν i j = stencilARuu ν (Fin.rev i) j := by fin_cases i <;> fin_cases j <;> rfl

/-- Left-right $x$-reflection symmetry $A^L_{vv}(\nu)_{ij} = A^R_{vv}(\nu)_{2-i, j}$. -/
theorem stencilALvv_eq_rev (ν : ℝ) (i j : Fin 3) :
    stencilALvv ν i j = stencilARvv ν (Fin.rev i) j := by fin_cases i <;> fin_cases j <;> rfl

/-- Left-right $x$-reflection symmetry $A^L_{pp}(\nu)_{ij} = A^R_{pp}(\nu)_{2-i, j}$. -/
theorem stencilALpp_eq_rev (ν : ℝ) (i j : Fin 3) :
    stencilALpp ν i j = stencilARpp ν (Fin.rev i) j := by fin_cases i <;> fin_cases j <;> rfl

/-- Left-right $x$-reflection symmetry $A^L_{vp}(\nu)_{ij} = A^R_{vp}(\nu)_{2-i, j}$. -/
theorem stencilALvp_eq_rev (ν : ℝ) (i j : Fin 3) :
    stencilALvp ν i j = stencilARvp ν (Fin.rev i) j := by fin_cases i <;> fin_cases j <;> rfl

/-- Left-right $x$-reflection antisymmetry $A^L_{uv}(\nu)_{ij} = -A^R_{uv}(\nu)_{2-i, j}$. -/
theorem stencilALuv_eq_neg_rev (ν : ℝ) (i j : Fin 3) :
    stencilALuv ν i j = -stencilARuv ν (Fin.rev i) j := by
  fin_cases i <;> fin_cases j <;> dsimp [stencilALuv, stencilARuv] <;> ring

/-- Left-right $x$-reflection antisymmetry $A^L_{up}(\nu)_{ij} = -A^R_{up}(\nu)_{2-i, j}$. -/
theorem stencilALup_eq_neg_rev (ν : ℝ) (i j : Fin 3) :
    stencilALup ν i j = -stencilARup ν (Fin.rev i) j := by
  fin_cases i <;> fin_cases j <;> dsimp [stencilALup, stencilARup] <;> ring

/-- Top-bottom $y$-reflection symmetry $A^R_{uu}(\nu)_{i, 2-j} = A^R_{uu}(\nu)_{ij}$. -/
theorem stencilARuu_rev_col (ν : ℝ) (i j : Fin 3) :
    stencilARuu ν i (Fin.rev j) = stencilARuu ν i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Top-bottom $y$-reflection symmetry $A^R_{up}(\nu)_{i, 2-j} = A^R_{up}(\nu)_{ij}$. -/
theorem stencilARup_rev_col (ν : ℝ) (i j : Fin 3) :
    stencilARup ν i (Fin.rev j) = stencilARup ν i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Top-bottom $y$-reflection symmetry $A^R_{vv}(\nu)_{i, 2-j} = A^R_{vv}(\nu)_{ij}$. -/
theorem stencilARvv_rev_col (ν : ℝ) (i j : Fin 3) :
    stencilARvv ν i (Fin.rev j) = stencilARvv ν i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Top-bottom $y$-reflection symmetry $A^R_{pp}(\nu)_{i, 2-j} = A^R_{pp}(\nu)_{ij}$. -/
theorem stencilARpp_rev_col (ν : ℝ) (i j : Fin 3) :
    stencilARpp ν i (Fin.rev j) = stencilARpp ν i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Top-bottom $y$-reflection antisymmetry $A^R_{uv}(\nu)_{i, 2-j} = -A^R_{uv}(\nu)_{ij}$. -/
theorem stencilARuv_rev_col (ν : ℝ) (i j : Fin 3) :
    stencilARuv ν i (Fin.rev j) = -stencilARuv ν i j := by
  fin_cases i <;> fin_cases j <;> dsimp [stencilARuv] <;> ring

/-- Top-bottom $y$-reflection antisymmetry $A^R_{vp}(\nu)_{i, 2-j} = -A^R_{vp}(\nu)_{ij}$. -/
theorem stencilARvp_rev_col (ν : ℝ) (i j : Fin 3) :
    stencilARvp ν i (Fin.rev j) = -stencilARvp ν i j := by
  fin_cases i <;> fin_cases j <;> dsimp [stencilARvp] <;> ring

/-- Half-plane partition-of-unity sum $\sum_{i,j} A^R_{uu}(\nu)_{ij} = 1/2$ for all $\nu$. -/
@[simp] theorem sum_stencilARuu (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilARuu ν i j = 1 / 2 := by
  simp only [Fin.sum_univ_three, stencilARuu]; ring

/-- Half-plane partition-of-unity sum $\sum_{i,j} A^L_{uu}(\nu)_{ij} = 1/2$ for all $\nu$. -/
@[simp] theorem sum_stencilALuu (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilALuu ν i j = 1 / 2 := by
  simp only [Fin.sum_univ_three, stencilALuu]; ring

/-- Half-plane partition-of-unity sum $\sum_{i,j} A^R_{vv}(\nu)_{ij} = 1/2$ for all $\nu$. -/
@[simp] theorem sum_stencilARvv (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilARvv ν i j = 1 / 2 := by
  simp only [Fin.sum_univ_three, stencilARvv]; ring

/-- Half-plane partition-of-unity sum $\sum_{i,j} A^L_{vv}(\nu)_{ij} = 1/2$ for all $\nu$. -/
@[simp] theorem sum_stencilALvv (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilALvv ν i j = 1 / 2 := by
  simp only [Fin.sum_univ_three, stencilALvv]; ring

/-- Half-plane partition-of-unity sum $\sum_{i,j} A^R_{pp}(\nu)_{ij} = 1/2$ for all $\nu$. -/
@[simp] theorem sum_stencilARpp (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilARpp ν i j = 1 / 2 := by
  simp only [Fin.sum_univ_three, stencilARpp]; ring

/-- Half-plane partition-of-unity sum $\sum_{i,j} A^L_{pp}(\nu)_{ij} = 1/2$ for all $\nu$. -/
@[simp] theorem sum_stencilALpp (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilALpp ν i j = 1 / 2 := by
  simp only [Fin.sum_univ_three, stencilALpp]; ring

/-- Right-cell normal acoustic jump weight sum $\sum_{i,j} A^R_{up}(\nu)_{ij} = -1/2$. -/
@[simp] theorem sum_stencilARup (ν : ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, stencilARup ν i j = -(1 / 2) := by
  simp only [Fin.sum_univ_three, stencilARup]; ring

/-- Left-cell normal acoustic jump weight sum $\sum_{i,j} A^L_{up}(\nu)_{ij} = 1/2$. -/
@[simp] theorem sum_stencilALup (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilALup ν i j = 1 / 2 := by
  simp only [Fin.sum_univ_three, stencilALup]; ring

/-- Zero weight sum $\sum_{i,j} A^R_{uv}(\nu)_{ij} = 0$ for all $\nu$. -/
@[simp] theorem sum_stencilARuv (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilARuv ν i j = 0 := by
  simp only [Fin.sum_univ_three, stencilARuv]; ring

/-- Zero weight sum $\sum_{i,j} A^L_{uv}(\nu)_{ij} = 0$ for all $\nu$. -/
@[simp] theorem sum_stencilALuv (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilALuv ν i j = 0 := by
  simp only [Fin.sum_univ_three, stencilALuv]; ring

/-- Zero weight sum $\sum_{i,j} A^R_{vp}(\nu)_{ij} = 0$ for all $\nu$. -/
@[simp] theorem sum_stencilARvp (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilARvp ν i j = 0 := by
  simp only [Fin.sum_univ_three, stencilARvp]; ring

/-- Zero weight sum $\sum_{i,j} A^L_{vp}(\nu)_{ij} = 0$ for all $\nu$. -/
@[simp] theorem sum_stencilALvp (ν : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, stencilALvp ν i j = 0 := by
  simp only [Fin.sum_univ_three, stencilALvp]; ring

/-- Exact 1D normal-velocity acoustic Riemann jump formula on piecewise-constant cell states for all
$\nu \in \mathbb{R}$. -/
theorem vertEdgeAcousticU_piecewise_const (ν Zstar uL vL pL uR vR pR : ℝ) :
    vertEdgeAcousticU ν Zstar
      (fun _ _ ↦ uR) (fun _ _ ↦ vR) (fun _ _ ↦ pR)
      (fun _ _ ↦ uL) (fun _ _ ↦ vL) (fun _ _ ↦ pL) =
      (uL + uR) / 2 - (pR - pL) / (2 * Zstar) := by
  simp only [vertEdgeAcousticU, vertEdgeUR, vertEdgeUL, stencilPair_const_right,
    sum_stencilARuu, sum_stencilALuu, sum_stencilARuv, sum_stencilALuv,
    sum_stencilARup, sum_stencilALup]
  rw [show (pR - pL) / (2 * Zstar) = (1 / Zstar) * ((pR - pL) / 2) by
    rw [one_div_mul_eq_div, div_div, mul_comm 2 Zstar]]
  ring

/-- Exact 1D tangential-velocity average on piecewise-constant cell states for all $\nu \in
\mathbb{R}$. -/
theorem vertEdgeAcousticV_piecewise_const (ν Zstar uL vL pL uR vR pR : ℝ) :
    vertEdgeAcousticV ν Zstar
      (fun _ _ ↦ uR) (fun _ _ ↦ vR) (fun _ _ ↦ pR)
      (fun _ _ ↦ uL) (fun _ _ ↦ vL) (fun _ _ ↦ pL) = (vL + vR) / 2 := by
  simp only [vertEdgeAcousticV, vertEdgeVR, vertEdgeVL, stencilPair_const_right,
    sum_stencilARuv, sum_stencilALuv, sum_stencilARvv, sum_stencilALvv,
    sum_stencilARvp, sum_stencilALvp]; ring

/-- Exact 1D pressure acoustic Riemann jump formula on piecewise-constant cell states for all $\nu
\in \mathbb{R}$. -/
theorem vertEdgeAcousticP_piecewise_const (ν Zstar uL vL pL uR vR pR : ℝ) :
    vertEdgeAcousticP ν Zstar
      (fun _ _ ↦ uR) (fun _ _ ↦ vR) (fun _ _ ↦ pR)
      (fun _ _ ↦ uL) (fun _ _ ↦ vL) (fun _ _ ↦ pL) =
      (pL + pR) / 2 - Zstar * (uR - uL) / 2 := by
  simp only [vertEdgeAcousticP, vertEdgePR, vertEdgePL, stencilPair_const_right,
    sum_stencilARup, sum_stencilALup, sum_stencilARvp, sum_stencilALvp,
    sum_stencilARpp, sum_stencilALpp]; ring

/-- **1D Planar Acoustic Riemann Jump Law**: on piecewise-constant left and right states
$(u_L, v_L, p_L)$ and $(u_R, v_R, p_R)$, the vertical-face 2D half-disk stencils reproduce the exact
1D linear acoustic Godunov/Riemann interface state independently of the CFL number $\nu$. -/
theorem vertEdgeAcoustic_riemann_jump (ν Zstar uL vL pL uR vR pR : ℝ) :
    vertEdgeAcousticU ν Zstar
        (fun _ _ ↦ uR) (fun _ _ ↦ vR) (fun _ _ ↦ pR)
        (fun _ _ ↦ uL) (fun _ _ ↦ vL) (fun _ _ ↦ pL) =
      (uL + uR) / 2 - (pR - pL) / (2 * Zstar) ∧
    vertEdgeAcousticV ν Zstar
        (fun _ _ ↦ uR) (fun _ _ ↦ vR) (fun _ _ ↦ pR)
        (fun _ _ ↦ uL) (fun _ _ ↦ vL) (fun _ _ ↦ pL) =
      (vL + vR) / 2 ∧
    vertEdgeAcousticP ν Zstar
        (fun _ _ ↦ uR) (fun _ _ ↦ vR) (fun _ _ ↦ pR)
        (fun _ _ ↦ uL) (fun _ _ ↦ vL) (fun _ _ ↦ pL) =
      (pL + pR) / 2 - Zstar * (uR - uL) / 2 :=
  ⟨vertEdgeAcousticU_piecewise_const ν Zstar uL vL pL uR vR pR,
   vertEdgeAcousticV_piecewise_const ν Zstar uL vL pL uR vR pR,
   vertEdgeAcousticP_piecewise_const ν Zstar uL vL pL uR vR pR⟩

/-- Uniform-state preservation for `vertEdgeAcousticU`. -/
@[simp] theorem vertEdgeAcousticU_const (ν Zstar u₀ v₀ p₀ : ℝ) :
    vertEdgeAcousticU ν Zstar
      (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) (fun _ _ ↦ p₀)
      (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) (fun _ _ ↦ p₀) = u₀ := by
  rw [vertEdgeAcousticU_piecewise_const, sub_self, zero_div, sub_zero]; ring

/-- Uniform-state preservation for `vertEdgeAcousticV`. -/
@[simp] theorem vertEdgeAcousticV_const (ν Zstar u₀ v₀ p₀ : ℝ) :
    vertEdgeAcousticV ν Zstar
      (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) (fun _ _ ↦ p₀)
      (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) (fun _ _ ↦ p₀) = v₀ := by
  rw [vertEdgeAcousticV_piecewise_const]; ring

/-- Uniform-state preservation for `vertEdgeAcousticP`. -/
@[simp] theorem vertEdgeAcousticP_const (ν Zstar u₀ v₀ p₀ : ℝ) :
    vertEdgeAcousticP ν Zstar
      (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) (fun _ _ ↦ p₀)
      (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) (fun _ _ ↦ p₀) = p₀ := by
  rw [vertEdgeAcousticP_piecewise_const]; ring

/-- Uniform-state preservation for `vertEdgeAcousticRho` when $p_{\mathrm{ac}} = p_*$. -/
@[simp] theorem vertEdgeAcousticRho_const (ρStar pStar cStar : ℝ) :
    vertEdgeAcousticRho ρStar pStar cStar pStar = ρStar := by
  rw [vertEdgeAcousticRho_def, sub_self, zero_div, add_zero]

/-- Combined uniform-state preservation for `(u, v, p, ρ)` across all $\nu$, $Z_*$, and $c_*$. -/
theorem vertEdgeAcoustic_uniform_state (ν Zstar ρStar cStar u₀ v₀ p₀ : ℝ) :
    let U := fun _ _ : Fin 3 ↦ u₀
    let V := fun _ _ : Fin 3 ↦ v₀
    let P := fun _ _ : Fin 3 ↦ p₀
    vertEdgeAcousticU ν Zstar U V P U V P = u₀ ∧
    vertEdgeAcousticV ν Zstar U V P U V P = v₀ ∧
    vertEdgeAcousticP ν Zstar U V P U V P = p₀ ∧
    vertEdgeAcousticRho ρStar p₀ cStar (vertEdgeAcousticP ν Zstar U V P U V P) = ρStar := by simp

/-! ### 3. Exact 2D Classical Poisson Consistency and Half-Disk Derivation on $Q_2$ Polynomials -/

/-- Physical $x$-coordinates $(0, h/2, h)$ of the right-cell $Q_2$ nodes relative to $(0, 0)$. -/
def rightCellNodeX (h : ℝ) (i : Fin 3) : ℝ := (i : ℝ) * (h / 2)

/-- Definitional equation for `rightCellNodeX`. -/
theorem rightCellNodeX_def (h : ℝ) (i : Fin 3) : rightCellNodeX h i = (i : ℝ) * (h / 2) := by rfl

/-- Physical $x$-coordinates $(-h, -h/2, 0)$ of the left-cell $Q_2$ nodes relative to $(0, 0)$. -/
def leftCellNodeX (h : ℝ) (i : Fin 3) : ℝ := ((i : ℝ) - 2) * (h / 2)

/-- Definitional equation for `leftCellNodeX`. -/
theorem leftCellNodeX_def (h : ℝ) (i : Fin 3) :
    leftCellNodeX h i = ((i : ℝ) - 2) * (h / 2) := by rfl

/-- Shared physical $y$-coordinates $(-h/2, 0, h/2)$ of the vertical-edge cell $Q_2$ nodes. -/
def edgeCellNodeY (h : ℝ) (j : Fin 3) : ℝ := ((j : ℝ) - 1) * (h / 2)

/-- Definitional equation for `edgeCellNodeY`. -/
theorem edgeCellNodeY_def (h : ℝ) (j : Fin 3) :
    edgeCellNodeY h j = ((j : ℝ) - 1) * (h / 2) := by rfl

/-- Affine bridge between `rightCellNodeX` and `FiniteElement.nodeRef` on $[0, h]$. -/
theorem rightCellNodeX_eq_nodeRef (h : ℝ) (i : Fin 3) :
    rightCellNodeX h i = h / 2 + nodeRef i * (h / 2) := by
  fin_cases i <;> simp [rightCellNodeX]; ring

/-- Affine bridge between `leftCellNodeX` and `FiniteElement.nodeRef` on $[-h, 0]$. -/
theorem leftCellNodeX_eq_nodeRef (h : ℝ) (i : Fin 3) :
    leftCellNodeX h i = -(h / 2) + nodeRef i * (h / 2) := by
  fin_cases i <;> simp [leftCellNodeX] <;> ring

/-- Affine bridge between `edgeCellNodeY` and `FiniteElement.nodeRef` on $[-h/2, h/2]$. -/
theorem edgeCellNodeY_eq_nodeRef (h : ℝ) (j : Fin 3) :
    edgeCellNodeY h j = nodeRef j * (h / 2) := by
  fin_cases j <;> simp [edgeCellNodeY]; ring

/-- Mirror reflection `leftCellNodeX h i = -rightCellNodeX h (Fin.rev i)` across $x = 0$. -/
theorem leftCellNodeX_eq_neg_rightCellNodeX_rev (h : ℝ) (i : Fin 3) :
    leftCellNodeX h i = -rightCellNodeX h (Fin.rev i) := by
  fin_cases i <;> dsimp [leftCellNodeX, rightCellNodeX] <;> ring

/-- Sample a planar scalar field `f : ℝ → ℝ → ℝ` on the right-cell $3 \times 3$ nodal grid
`(rightCellNodeX h i, edgeCellNodeY h j)`. -/
def rightCellGrid (h : ℝ) (f : ℝ → ℝ → ℝ) (i j : Fin 3) : ℝ :=
  f (rightCellNodeX h i) (edgeCellNodeY h j)

/-- Definitional equation for `rightCellGrid`. -/
theorem rightCellGrid_def (h : ℝ) (f : ℝ → ℝ → ℝ) (i j : Fin 3) :
    rightCellGrid h f i j = f (rightCellNodeX h i) (edgeCellNodeY h j) := by rfl

/-- Sample a planar scalar field `f : ℝ → ℝ → ℝ` on the left-cell $3 \times 3$ nodal grid
`(leftCellNodeX h i, edgeCellNodeY h j)`. -/
def leftCellGrid (h : ℝ) (f : ℝ → ℝ → ℝ) (i j : Fin 3) : ℝ :=
  f (leftCellNodeX h i) (edgeCellNodeY h j)

/-- Definitional equation for `leftCellGrid`. -/
theorem leftCellGrid_def (h : ℝ) (f : ℝ → ℝ → ℝ) (i j : Fin 3) :
    leftCellGrid h f i j = f (leftCellNodeX h i) (edgeCellNodeY h j) := by rfl

/-- `FiniteElement.q2Reconstruct` on the right-cell nodal samples of `q2Eval c` reproduces
`q2Eval c` everywhere on $\mathbb{R}^2$ for $h \neq 0$. -/
theorem q2Reconstruct_rightCell_q2Eval (c : Fin 3 → Fin 3 → ℝ) {h : ℝ} (hh : h ≠ 0) (x y : ℝ) :
    q2Reconstruct (rightCellGrid h (q2Eval c)) (2 * x / h - 1) (2 * y / h) = q2Eval c x y := by
  simp only [q2Reconstruct_def, rightCellGrid, q2Eval_def, smul_eq_mul, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, lagrangeQuadBasis_zero, lagrangeQuadBasis_one,
    lagrangeQuadBasis_two, rightCellNodeX, edgeCellNodeY, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp [hh]; ring

private lemma stencilPair_uu_q2Eval (c : Fin 3 → Fin 3 → ℝ) (ν h : ℝ) :
    stencilPair (stencilARuu ν) (rightCellGrid h (q2Eval c)) +
      stencilPair (stencilALuu ν) (leftCellGrid h (q2Eval c)) =
      c 0 0 + c 2 0 * (ν * h) ^ 2 + (1 / 6) * c 2 2 * (ν * h) ^ 4 := by
  simp only [stencilPair, rightCellGrid, leftCellGrid, q2Eval_def, rightCellNodeX, leftCellNodeX,
    edgeCellNodeY, stencilARuu, stencilALuu, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma stencilPair_uv_q2Eval (c : Fin 3 → Fin 3 → ℝ) (ν h : ℝ) :
    stencilPair (stencilARuv ν) (rightCellGrid h (q2Eval c)) +
      stencilPair (stencilALuv ν) (leftCellGrid h (q2Eval c)) =
      (1 / 2) * c 1 1 * (ν * h) ^ 2 := by
  simp only [stencilPair, rightCellGrid, leftCellGrid, q2Eval_def, rightCellNodeX, leftCellNodeX,
    edgeCellNodeY, stencilARuv, stencilALuv, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma stencilPair_up_q2Eval (c : Fin 3 → Fin 3 → ℝ) (ν h : ℝ) :
    stencilPair (stencilARup ν) (rightCellGrid h (q2Eval c)) +
      stencilPair (stencilALup ν) (leftCellGrid h (q2Eval c)) =
      -(c 1 0 * (ν * h) + (1 / 3) * c 1 2 * (ν * h) ^ 3) := by
  simp only [stencilPair, rightCellGrid, leftCellGrid, q2Eval_def, rightCellNodeX, leftCellNodeX,
    edgeCellNodeY, stencilARup, stencilALup, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma stencilPair_vv_q2Eval (c : Fin 3 → Fin 3 → ℝ) (ν h : ℝ) :
    stencilPair (stencilARvv ν) (rightCellGrid h (q2Eval c)) +
      stencilPair (stencilALvv ν) (leftCellGrid h (q2Eval c)) =
      c 0 0 + c 0 2 * (ν * h) ^ 2 + (1 / 6) * c 2 2 * (ν * h) ^ 4 := by
  simp only [stencilPair, rightCellGrid, leftCellGrid, q2Eval_def, rightCellNodeX, leftCellNodeX,
    edgeCellNodeY, stencilARvv, stencilALvv, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma stencilPair_vp_q2Eval (c : Fin 3 → Fin 3 → ℝ) (ν h : ℝ) :
    stencilPair (stencilARvp ν) (rightCellGrid h (q2Eval c)) +
      stencilPair (stencilALvp ν) (leftCellGrid h (q2Eval c)) =
      -(c 0 1 * (ν * h) + (1 / 3) * c 2 1 * (ν * h) ^ 3) := by
  simp only [stencilPair, rightCellGrid, leftCellGrid, q2Eval_def, rightCellNodeX, leftCellNodeX,
    edgeCellNodeY, stencilARvp, stencilALvp, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma stencilPair_pp_q2Eval (c : Fin 3 → Fin 3 → ℝ) (ν h : ℝ) :
    stencilPair (stencilARpp ν) (rightCellGrid h (q2Eval c)) +
      stencilPair (stencilALpp ν) (leftCellGrid h (q2Eval c)) =
      c 0 0 + (c 2 0 + c 0 2) * (ν * h) ^ 2 + (1 / 3) * c 2 2 * (ν * h) ^ 4 := by
  simp only [stencilPair, rightCellGrid, leftCellGrid, q2Eval_def, rightCellNodeX, leftCellNodeX,
    edgeCellNodeY, stencilARpp, stencilALpp, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma q2Eval_origin (d : Fin 3 → Fin 3 → ℝ) : q2Eval d 0 0 = d 0 0 := by
  simp only [q2Eval_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private lemma q2Eval_div_Zstar (cp : Fin 3 → Fin 3 → ℝ) (Zstar : ℝ) :
    (fun x y ↦ q2Eval cp x y / Zstar) = q2Eval (fun a b ↦ Zstar⁻¹ * cp a b) := by
  ext x y; rw [q2Eval_smul, div_eq_inv_mul]

/-- Exact 2D classical Poisson wave consistency for `vertEdgeAcousticU` on smooth global $Q_2$
polynomial data at the vertical face midpoint $P = (0, 0)$. -/
theorem vertEdgeAcousticU_q2Eval (cu cv cp : Fin 3 → Fin 3 → ℝ) {h : ℝ} (hh : h ≠ 0)
    (Zstar cstar dt : ℝ) :
    vertEdgeAcousticU (cstar * dt / h) Zstar
      (rightCellGrid h (q2Eval cu)) (rightCellGrid h (q2Eval cv)) (rightCellGrid h (q2Eval cp))
      (leftCellGrid h (q2Eval cu)) (leftCellGrid h (q2Eval cv)) (leftCellGrid h (q2Eval cp)) =
      poissonAcousticU (q2Eval cu) (q2Eval cv) (fun x y ↦ q2Eval cp x y / Zstar) cstar 0 0 dt := by
  set ν := cstar * dt / h
  simp only [vertEdgeAcousticU, vertEdgeUR, vertEdgeUL,
    eq_sub_of_add_eq (stencilPair_uu_q2Eval cu ν h),
    eq_sub_of_add_eq (stencilPair_uv_q2Eval cv ν h),
    eq_sub_of_add_eq (stencilPair_up_q2Eval cp ν h),
    q2Eval_div_Zstar, poissonAcousticU_q2Eval, q2Eval_origin, q2Lap_def, q2Dx_def, q2Dy_def]
  rw [show ν * h = cstar * dt from div_mul_cancel₀ _ hh]; ring

/-- Exact 2D classical Poisson wave consistency for `vertEdgeAcousticV` on smooth global $Q_2$
polynomial data at the vertical face midpoint $P = (0, 0)$. -/
theorem vertEdgeAcousticV_q2Eval (cu cv cp : Fin 3 → Fin 3 → ℝ) {h : ℝ} (hh : h ≠ 0)
    (Zstar cstar dt : ℝ) :
    vertEdgeAcousticV (cstar * dt / h) Zstar
      (rightCellGrid h (q2Eval cu)) (rightCellGrid h (q2Eval cv)) (rightCellGrid h (q2Eval cp))
      (leftCellGrid h (q2Eval cu)) (leftCellGrid h (q2Eval cv)) (leftCellGrid h (q2Eval cp)) =
      poissonAcousticV (q2Eval cu) (q2Eval cv) (fun x y ↦ q2Eval cp x y / Zstar) cstar 0 0 dt := by
  set ν := cstar * dt / h
  simp only [vertEdgeAcousticV, vertEdgeVR, vertEdgeVL,
    eq_sub_of_add_eq (stencilPair_uv_q2Eval cu ν h),
    eq_sub_of_add_eq (stencilPair_vv_q2Eval cv ν h),
    eq_sub_of_add_eq (stencilPair_vp_q2Eval cp ν h),
    q2Eval_div_Zstar, poissonAcousticV_q2Eval, q2Eval_origin, q2Lap_def, q2Dx_def, q2Dy_def]
  rw [show ν * h = cstar * dt from div_mul_cancel₀ _ hh]; ring

/-- Exact 2D classical Poisson wave consistency for `vertEdgeAcousticP` on smooth global $Q_2$
polynomial data at the vertical face midpoint $P = (0, 0)$. -/
theorem vertEdgeAcousticP_q2Eval (cu cv cp : Fin 3 → Fin 3 → ℝ) {h Zstar : ℝ}
    (hh : h ≠ 0) (hZ : Zstar ≠ 0) (cstar dt : ℝ) :
    vertEdgeAcousticP (cstar * dt / h) Zstar
      (rightCellGrid h (q2Eval cu)) (rightCellGrid h (q2Eval cv)) (rightCellGrid h (q2Eval cp))
      (leftCellGrid h (q2Eval cu)) (leftCellGrid h (q2Eval cv)) (leftCellGrid h (q2Eval cp)) =
      Zstar * poissonAcousticPi (q2Eval cu) (q2Eval cv)
        (fun x y ↦ q2Eval cp x y / Zstar) cstar 0 0 dt := by
  set ν := cstar * dt / h
  simp only [vertEdgeAcousticP, vertEdgePR, vertEdgePL,
    eq_sub_of_add_eq (stencilPair_up_q2Eval cu ν h),
    eq_sub_of_add_eq (stencilPair_vp_q2Eval cv ν h),
    eq_sub_of_add_eq (stencilPair_pp_q2Eval cp ν h),
    q2Eval_div_Zstar, poissonAcousticPi_q2Eval, q2Eval_origin, q2Lap_def, q2Dx_def, q2Dy_def]
  rw [show ν * h = cstar * dt from div_mul_cancel₀ _ hh]; field_simp [hZ]; ring

/-- **Exact 2D Classical Poisson Acoustic PDE Consistency on Global $Q_2$ Polynomials**:
for any smooth global biquadratic polynomial fields $(u_0, v_0, p_0) = (\mathtt{q2Eval}\;c_u,
\mathtt{q2Eval}\;c_v, \mathtt{q2Eval}\;c_p)$, mesh size $h \neq 0$, acoustic impedance $Z_* \neq
0$, sound speed $c_* \in \mathbb{R}$, and time step $\Delta t \in \mathbb{R}$ with $\nu = c_* \Delta
t / h$, the explicit twelve-matrix vertical-edge update at $P = (0, 0)$ equals the exact 2D
Poisson wave solution (`poissonAcousticU`, `poissonAcousticV`, `Zstar * poissonAcousticPi`). -/
theorem vertEdgeAcoustic_q2Eval_eq_poisson (cu cv cp : Fin 3 → Fin 3 → ℝ) {h Zstar : ℝ}
    (hh : h ≠ 0) (hZ : Zstar ≠ 0) (cstar dt : ℝ) :
    let u₀ := q2Eval cu; let v₀ := q2Eval cv; let p₀ := q2Eval cp; let ν := cstar * dt / h
    vertEdgeAcousticU ν Zstar (rightCellGrid h u₀) (rightCellGrid h v₀) (rightCellGrid h p₀)
        (leftCellGrid h u₀) (leftCellGrid h v₀) (leftCellGrid h p₀) =
      poissonAcousticU u₀ v₀ (fun x y ↦ p₀ x y / Zstar) cstar 0 0 dt ∧
    vertEdgeAcousticV ν Zstar (rightCellGrid h u₀) (rightCellGrid h v₀) (rightCellGrid h p₀)
        (leftCellGrid h u₀) (leftCellGrid h v₀) (leftCellGrid h p₀) =
      poissonAcousticV u₀ v₀ (fun x y ↦ p₀ x y / Zstar) cstar 0 0 dt ∧
    vertEdgeAcousticP ν Zstar (rightCellGrid h u₀) (rightCellGrid h v₀) (rightCellGrid h p₀)
        (leftCellGrid h u₀) (leftCellGrid h v₀) (leftCellGrid h p₀) =
      Zstar * poissonAcousticPi u₀ v₀ (fun x y ↦ p₀ x y / Zstar) cstar 0 0 dt :=
  ⟨vertEdgeAcousticU_q2Eval cu cv cp hh Zstar cstar dt,
   vertEdgeAcousticV_q2Eval cu cv cp hh Zstar cstar dt,
   vertEdgeAcousticP_q2Eval cu cv cp hh hZ cstar dt⟩

/-- Closed-form `poissonRightHalfMean` on an arbitrary biquadratic polynomial `q2Eval c`. -/
theorem poissonRightHalfMean_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    poissonRightHalfMean (q2Eval c) R =
      c 0 0 * (R / 2) + c 1 0 * (R ^ 2 / 4) + (c 2 0 + c 0 2) * (R ^ 3 / 6) +
        c 1 2 * (R ^ 4 / 16) + c 2 2 * (R ^ 5 / 30) := by
  have hm : ∀ a b : Fin 3,
      poissonRightHalfMean (fun x y ↦ c a b * x ^ (a : ℕ) * y ^ (b : ℕ)) R =
        c a b * poissonRightHalfMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R := fun a b ↦ by
    simpa only [mul_assoc] using
      poissonRightHalfMean_smul (c a b) (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R
  have hrow : ∀ a : Fin 3,
      poissonRightHalfMean (fun x y ↦ ∑ b : Fin 3, c a b * x ^ (a : ℕ) * y ^ (b : ℕ)) R =
        ∑ b : Fin 3, c a b *
          poissonRightHalfMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R := fun a ↦ by
    simp_rw [Fin.sum_univ_three]
    rw [poissonRightHalfMean_add (by fun_prop) (by fun_prop),
      poissonRightHalfMean_add (by fun_prop) (by fun_prop), hm, hm, hm]
  have hq : q2Eval c = fun x y ↦
      (∑ b : Fin 3, c 0 b * x ^ ((0 : Fin 3) : ℕ) * y ^ (b : ℕ)) +
      (∑ b : Fin 3, c 1 b * x ^ ((1 : Fin 3) : ℕ) * y ^ (b : ℕ)) +
      (∑ b : Fin 3, c 2 b * x ^ ((2 : Fin 3) : ℕ) * y ^ (b : ℕ)) := by
    ext x y; simp only [q2Eval_def, Fin.sum_univ_three]
  rw [hq, poissonRightHalfMean_add (by fun_prop) (by fun_prop),
    poissonRightHalfMean_add (by fun_prop) (by fun_prop), hrow 0, hrow 1, hrow 2]
  simp only [Fin.sum_univ_three, poissonRightHalfMean_monomial_fin3]; ring

/-- **Right Half-Disk Poisson Integral Decomposition of `vertEdgePR`**: on any right-cell $Q_2$
polynomial field $(u_R, v_R, p_R) = (\mathtt{q2Eval}\;c_u, \mathtt{q2Eval}\;c_v,
\mathtt{q2Eval}\;c_p)$, `vertEdgePR` equals the right-half-disk Poisson wave integral minus the
exact Chebyshev normal-velocity interface jump along $x = 0$. -/
theorem vertEdgePR_q2Eval (cu cv cp : Fin 3 → Fin 3 → ℝ) {h Zstar : ℝ}
    (hh : h ≠ 0) (hZ : Zstar ≠ 0) (cstar dt : ℝ) :
    let uR := q2Eval cu; let vR := q2Eval cv; let pR := q2Eval cp
    vertEdgePR (cstar * dt / h) Zstar
      (rightCellGrid h uR) (rightCellGrid h vR) (rightCellGrid h pR) =
      Zstar * (deriv (fun R ↦ poissonRightHalfMean (fun x y ↦ pR x y / Zstar) R) (cstar * dt) -
        poissonRightHalfMean (fun x y ↦ deriv (fun s ↦ uR s y) x + deriv (fun s ↦ vR x s) y)
          (cstar * dt)) -
      Zstar * ((1 / 2) * cu 0 0 + (1 / 4) * cu 0 2 * (cstar * dt) ^ 2) := by
  intro uR vR pR
  set ν := cstar * dt / h
  have hcdt : cstar * dt = ν * h := (div_mul_cancel₀ (cstar * dt) hh).symm
  have hp_fn : (fun R ↦ poissonRightHalfMean (fun x y ↦ pR x y / Zstar) R) = fun R ↦
      Zstar⁻¹ * (cp 0 0 * (R / 2) + cp 1 0 * (R ^ 2 / 4) + (cp 2 0 + cp 0 2) * (R ^ 3 / 6) +
        cp 1 2 * (R ^ 4 / 16) + cp 2 2 * (R ^ 5 / 30)) := by
    ext R; dsimp only [pR]
    simp_rw [div_eq_inv_mul (q2Eval cp _ _) Zstar]
    rw [poissonRightHalfMean_smul, poissonRightHalfMean_q2Eval]
  have hp_deriv :
      HasDerivAt (fun R ↦ Zstar⁻¹ * (cp 0 0 * (R / 2) + cp 1 0 * (R ^ 2 / 4) +
          (cp 2 0 + cp 0 2) * (R ^ 3 / 6) + cp 1 2 * (R ^ 4 / 16) + cp 2 2 * (R ^ 5 / 30)))
        (Zstar⁻¹ * ((1 / 2) * cp 0 0 + (1 / 2) * cp 1 0 * (cstar * dt) +
          (1 / 2) * (cp 2 0 + cp 0 2) * (cstar * dt) ^ 2 +
          (1 / 4) * cp 1 2 * (cstar * dt) ^ 3 + (1 / 6) * cp 2 2 * (cstar * dt) ^ 4))
        (cstar * dt) := by
    have hid := hasDerivAt_id (cstar * dt)
    exact (((((((hid.div_const 2).const_mul (cp 0 0)).add
      (((hasDerivAt_pow 2 (cstar * dt)).div_const 4).const_mul (cp 1 0))).add
      (((hasDerivAt_pow 3 (cstar * dt)).div_const 6).const_mul (cp 2 0 + cp 0 2))).add
      (((hasDerivAt_pow 4 (cstar * dt)).div_const 16).const_mul (cp 1 2))).add
      (((hasDerivAt_pow 5 (cstar * dt)).div_const 30).const_mul (cp 2 2))).const_mul
      Zstar⁻¹).congr_deriv (by ring)
  have hdiv : (fun x y ↦ deriv (fun s ↦ uR s y) x + deriv (fun s ↦ vR x s) y) =
      q2Eval (fun a b ↦ q2Dx cu a b + q2Dy cv a b) := by
    ext x y; simp only [uR, vR, deriv_q2Eval_x, deriv_q2Eval_y, q2Eval_add]
  have hup : stencilPair (stencilARup ν) (rightCellGrid h uR) =
      -((1 / 2) * cu 0 0 + (1 / 2) * cu 1 0 * (ν * h) +
        ((1 / 2) * cu 2 0 + (1 / 4) * cu 0 2) * (ν * h) ^ 2 +
        (1 / 6) * cu 1 2 * (ν * h) ^ 3 + (1 / 8) * cu 2 2 * (ν * h) ^ 4) := by
    simp only [uR, rightCellGrid, stencilPair, q2Eval_def, rightCellNodeX, edgeCellNodeY,
      stencilARup, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  have hvp : stencilPair (stencilARvp ν) (rightCellGrid h vR) =
      -((1 / 2) * cv 0 1 * (ν * h) + (1 / 4) * cv 1 1 * (ν * h) ^ 2 +
        (1 / 6) * cv 2 1 * (ν * h) ^ 3) := by
    simp only [vR, rightCellGrid, stencilPair, q2Eval_def, rightCellNodeX, edgeCellNodeY,
      stencilARvp, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  have hpp : stencilPair (stencilARpp ν) (rightCellGrid h pR) =
      (1 / 2) * cp 0 0 + (1 / 2) * cp 1 0 * (ν * h) +
        (1 / 2) * (cp 2 0 + cp 0 2) * (ν * h) ^ 2 +
        (1 / 4) * cp 1 2 * (ν * h) ^ 3 + (1 / 6) * cp 2 2 * (ν * h) ^ 4 := by
    simp only [pR, rightCellGrid, stencilPair, q2Eval_def, rightCellNodeX, edgeCellNodeY,
      stencilARpp, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  rw [vertEdgePR_def, hup, hvp, hpp, hp_fn, hp_deriv.deriv, hdiv, poissonRightHalfMean_q2Eval, hcdt]
  simp only [q2Dx_def, q2Dy_def]
  field_simp [hZ]; ring

/-- **Right Half-Disk Poisson Integral Derivation on Zero-Normal-Trace Right-Cell $Q_2$ Data**:
when the right-cell normal velocity $u_R = \mathtt{q2Eval}\;c_u$ vanishes along the vertical
interface $x = 0$ ($c_u(0, b) = 0$ for all $b$, including full zero-trace right-cell $Q_2$ data),
no Dirac jump occurs across $x = 0$ and `vertEdgePR` equals the exact right-half-disk Poisson wave
integral formula. -/
theorem vertEdgePR_q2Eval_zero_normal_trace (cu cv cp : Fin 3 → Fin 3 → ℝ)
    (hcu : ∀ b : Fin 3, cu 0 b = 0) {h Zstar : ℝ} (hh : h ≠ 0) (hZ : Zstar ≠ 0) (cstar dt : ℝ) :
    let uR := q2Eval cu; let vR := q2Eval cv; let pR := q2Eval cp
    vertEdgePR (cstar * dt / h) Zstar
      (rightCellGrid h uR) (rightCellGrid h vR) (rightCellGrid h pR) =
      Zstar * (deriv (fun R ↦ poissonRightHalfMean (fun x y ↦ pR x y / Zstar) R) (cstar * dt) -
        poissonRightHalfMean (fun x y ↦ deriv (fun s ↦ uR s y) x + deriv (fun s ↦ vR x s) y)
          (cstar * dt)) := by
  dsimp only
  rw [vertEdgePR_q2Eval cu cv cp hh hZ cstar dt, hcu 0, hcu 2]; ring

/-! ### 4. RK3 Time-Integration Polynomial and Semi-Discrete Vertical-Edge Generator -/

/-- Third-order Strong-Stability-Preserving Runge–Kutta linear stability polynomial
$\Phi_3(z) = 1 + z + \frac{1}{2} z^2 + \frac{1}{6} z^3$ in an arbitrary $\mathbb{R}$-algebra
(`main.tex` L1998–2002). -/
def rk3Poly {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (z : 𝒜) : 𝒜 :=
  1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3

/-- Definitional equation for `rk3Poly`. -/
theorem rk3Poly_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (z : 𝒜) :
    rk3Poly z = 1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3 := by rfl

/-- `rk3Poly` evaluates to `1` at `0`. -/
@[simp] theorem rk3Poly_zero {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] : rk3Poly (0 : 𝒜) = 1 := by
  simp [rk3Poly]

/-- Complex scalar specialization $\Phi_3(z) = 1 + z + z^2 / 2 + z^3 / 6$. -/
theorem rk3Poly_complex (z : ℂ) : rk3Poly z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  rw [rk3Poly_def, Complex.real_smul, Complex.real_smul]; push_cast; ring

/-- `rk3Poly z` coincides with the fourth partial sum (`n < 4`, degree $\le 3$) of
`NormedSpace.expSeries ℝ 𝒜`. -/
theorem rk3Poly_eq_expSeries_partialSum {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (z : 𝒜) :
    rk3Poly z = (NormedSpace.expSeries ℝ 𝒜).partialSum 4 z := by
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, NormedSpace.expSeries_apply_eq, Nat.factorial, Nat.cast_one,
    inv_one, pow_zero, pow_one, one_smul]
  norm_num [rk3Poly_def, add_assoc]

/-- **Universal Third-Order Exponential Matching**: in any complete normed $\mathbb{R}$-algebra
$\mathcal{A}$ (including $\mathbb{R}$, $\mathbb{C}$, and $4 \times 4$ complex matrices),
$\Phi_3(z) - \exp(z) = \mathcal{O}(\|z\|^4)$ as $z \to 0$. -/
theorem rk3Poly_sub_exp_isBigO {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] :
    (fun z : 𝒜 ↦ rk3Poly z - NormedSpace.exp z) =O[𝓝 0] fun z ↦ ‖z‖ ^ 4 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := 𝒜)).isBigO_sub_partialSum_pow 4
  have heq : (fun z : 𝒜 ↦ rk3Poly z - NormedSpace.exp z) =
      fun z ↦ -(NormedSpace.exp (0 + z) - (NormedSpace.expSeries ℝ 𝒜).partialSum 4 z) := by
    ext z; rw [zero_add, ← rk3Poly_eq_expSeries_partialSum, neg_sub]
  rw [heq]; exact h.neg_left

/-- Quantitative fourth-order complex exponential error bound: for $\|z\| \le 1$,
$\|\Phi_3(z) - e^z\| \le \frac{5}{96} \|z\|^4$. -/
theorem norm_rk3Poly_sub_complex_exp_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖rk3Poly z - Complex.exp z‖ ≤ (5 / 96 : ℝ) * ‖z‖ ^ 4 := by
  have hb := Complex.exp_bound hz (n := 4) (by decide)
  have hsum : (∑ m ∈ Finset.range 4, z ^ m / (m.factorial : ℂ)) = rk3Poly z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one]
    rw [rk3Poly_complex]; push_cast; ring
  rw [hsum, norm_sub_rev] at hb
  refine hb.trans_eq ?_; norm_num [Nat.factorial]; ring

/-- Asymptotic fourth-order matching `rk3Poly z - Complex.exp z = O(‖z‖ ^ 4)` on `ℂ`. -/
theorem rk3Poly_sub_complex_exp_isBigO :
    (fun z : ℂ ↦ rk3Poly z - Complex.exp z) =O[𝓝 0] fun z ↦ ‖z‖ ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (5 / 96 : ℝ) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using norm_rk3Poly_sub_complex_exp_le hz.le

/-- **Exact Cubic Taylor Jet and Fourth-Order Sharpness of `rk3Poly` on `ℂ`**:
`rk3Poly` matches `Complex.exp` in value and first three complex derivatives at `0`, while
differing at fourth order (`deriv^[4] rk3Poly 0 = 0` vs. `deriv^[4] Complex.exp 0 = 1`). -/
theorem rk3Poly_complex_taylor_jet :
    rk3Poly (0 : ℂ) = Complex.exp 0 ∧
    deriv (rk3Poly : ℂ → ℂ) 0 = deriv Complex.exp 0 ∧
    deriv^[2] (rk3Poly : ℂ → ℂ) 0 = deriv^[2] Complex.exp 0 ∧
    deriv^[3] (rk3Poly : ℂ → ℂ) 0 = deriv^[3] Complex.exp 0 ∧
    deriv^[4] (rk3Poly : ℂ → ℂ) 0 = 0 ∧
    deriv^[4] Complex.exp 0 = 1 := by
  have hd1 : deriv (rk3Poly : ℂ → ℂ) = fun z : ℂ ↦ 1 + z + z ^ 2 / 2 := by
    ext z; rw [show (rk3Poly : ℂ → ℂ) = fun w ↦ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 from
      funext rk3Poly_complex]
    exact (((((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)).add
      ((hasDerivAt_pow 2 z).div_const 2)).add
      ((hasDerivAt_pow 3 z).div_const 6)).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun z : ℂ ↦ 1 + z + z ^ 2 / 2) = fun z : ℂ ↦ 1 + z := funext fun z ↦
    ((((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)).add
      ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring)).deriv
  have hd3 : deriv (fun z : ℂ ↦ (1 : ℂ) + z) = fun _ : ℂ ↦ (1 : ℂ) := funext fun z ↦
    (((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)).congr_deriv (zero_add 1)).deriv
  have hd4 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ : ℂ ↦ (0 : ℂ) := funext fun z ↦
    deriv_const z (1 : ℂ)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    Complex.deriv_exp, Complex.exp_zero, rk3Poly_zero, hd1, hd2, hd3, hd4]; norm_num

/-- Semi-discrete left-cell $Q_2$ normal derivative Fourier symbol $D_{x,L}^{E_v}(\mathbf{k})$ at
the vertical edge $x = 0$ on $[-h, 0]$ (reference weights $(\frac{1}{2}, -2, \frac{3}{2})$ divided
by half-cell nodal spacing $h / 2$, `main.tex` L1989–1990). -/
def sdDxLeftSymbol (h ξ : ℝ) : ℂ :=
  ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ξ) -
    2 * Complex.exp (-Complex.I * (ξ / 2)) + (3 / 2 : ℂ)) / (h / 2)

/-- Definitional equation for `sdDxLeftSymbol`. -/
theorem sdDxLeftSymbol_def (h ξ : ℝ) :
    sdDxLeftSymbol h ξ =
      ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ξ) -
        2 * Complex.exp (-Complex.I * (ξ / 2)) + (3 / 2 : ℂ)) / (h / 2) := by rfl

/-- Integer-coefficient form $(e^{-i\xi} - 4 e^{-i\xi/2} + 3) / h$ of `sdDxLeftSymbol`. -/
theorem sdDxLeftSymbol_eq_div_h (h ξ : ℝ) :
    sdDxLeftSymbol h ξ =
      (Complex.exp (-Complex.I * ξ) - 4 * Complex.exp (-Complex.I * (ξ / 2)) + 3) / h := by
  rw [sdDxLeftSymbol_def]
  by_cases hh : (h : ℂ) = 0
  · simp [hh]
  · field_simp [hh]; ring

/-- Semi-discrete right-cell $Q_2$ normal derivative Fourier symbol $D_{x,R}^{E_v}(\mathbf{k})$ at
the vertical edge $x = 0$ on $[0, h]$ (reference weights $(-\frac{3}{2}, 2, -\frac{1}{2})$ divided
by half-cell nodal spacing $h / 2$, `main.tex` L1990–1991). -/
def sdDxRightSymbol (h ξ : ℝ) : ℂ :=
  (-(3 / 2 : ℂ) + 2 * Complex.exp (Complex.I * (ξ / 2)) -
    (1 / 2 : ℂ) * Complex.exp (Complex.I * ξ)) / (h / 2)

/-- Definitional equation for `sdDxRightSymbol`. -/
theorem sdDxRightSymbol_def (h ξ : ℝ) :
    sdDxRightSymbol h ξ =
      (-(3 / 2 : ℂ) + 2 * Complex.exp (Complex.I * (ξ / 2)) -
        (1 / 2 : ℂ) * Complex.exp (Complex.I * ξ)) / (h / 2) := by rfl

/-- Integer-coefficient form $(-3 + 4 e^{i\xi/2} - e^{i\xi}) / h$ of `sdDxRightSymbol`. -/
theorem sdDxRightSymbol_eq_div_h (h ξ : ℝ) :
    sdDxRightSymbol h ξ =
      (-3 + 4 * Complex.exp (Complex.I * (ξ / 2)) - Complex.exp (Complex.I * ξ)) / h := by
  rw [sdDxRightSymbol_def]
  by_cases hh : (h : ℂ) = 0
  · simp [hh]
  · field_simp [hh]; ring

/-- Upwind reflection symmetry $D_{x,R}^{E_v}(h, -\xi) = -D_{x,L}^{E_v}(h, \xi)$. -/
theorem sdDxRightSymbol_neg (h ξ : ℝ) :
    sdDxRightSymbol h (-ξ) = -sdDxLeftSymbol h ξ := by
  rw [sdDxRightSymbol_def, sdDxLeftSymbol_def, Complex.ofReal_neg,
    show Complex.I * (-(ξ : ℂ) / 2) = -Complex.I * ((ξ : ℂ) / 2) by ring,
    show Complex.I * -(ξ : ℂ) = -Complex.I * (ξ : ℂ) by ring]; ring

/-- Semi-discrete tangential edge-centered difference Fourier symbol $D_y^{E_v}(\mathbf{k}) =
(e^{i\eta/2} - e^{-i\eta/2}) / h$ (`main.tex` L1994–1997). -/
def sdDyEdgeSymbol (h η : ℝ) : ℂ :=
  (Complex.exp (Complex.I * (η / 2)) - Complex.exp (-Complex.I * (η / 2))) / h

/-- Definitional equation for `sdDyEdgeSymbol`. -/
theorem sdDyEdgeSymbol_def (h η : ℝ) :
    sdDyEdgeSymbol h η =
      (Complex.exp (Complex.I * (η / 2)) - Complex.exp (-Complex.I * (η / 2))) / h := by rfl

/-- Purely imaginary trigonometric form $D_y^{E_v}(h, \eta) = \frac{2i}{h} \sin(\eta / 2)$. -/
theorem sdDyEdgeSymbol_eq_sin (h η : ℝ) :
    sdDyEdgeSymbol h η = (2 * Complex.I / h) * Complex.sin (η / 2) := by
  rw [sdDyEdgeSymbol_def, Complex.sin, show -(↑η / 2) * Complex.I = -Complex.I * (↑η / 2) by ring,
    show (↑η / 2) * Complex.I = Complex.I * (↑η / 2) by ring, div_mul_eq_mul_div,
    show 2 * Complex.I *
        ((Complex.exp (-Complex.I * (↑η / 2)) - Complex.exp (Complex.I * (↑η / 2))) *
          Complex.I / 2) =
      (Complex.exp (-Complex.I * (↑η / 2)) - Complex.exp (Complex.I * (↑η / 2))) *
        (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring

/-- One-dimensional quadratic Lagrange interpolant on physical left-cell nodes $(-h, -h/2, 0)$. -/
def lagrangeInterpLeft1D (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h + 1) : ℂ) * f (leftCellNodeX h a)

/-- Definitional equation for `lagrangeInterpLeft1D`. -/
theorem lagrangeInterpLeft1D_def (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lagrangeInterpLeft1D h f x =
      ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h + 1) : ℂ) * f (leftCellNodeX h a) := by rfl

/-- Exact nodal interpolation of `lagrangeInterpLeft1D` at `leftCellNodeX h b` for $h \neq 0$. -/
theorem lagrangeInterpLeft1D_node {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℂ) (b : Fin 3) :
    lagrangeInterpLeft1D h f (leftCellNodeX h b) = f (leftCellNodeX h b) := by
  have href : 2 * leftCellNodeX h b / h + 1 = nodeRef b := by
    fin_cases b <;> dsimp [leftCellNodeX] <;> field_simp [hh] <;> norm_num
  rw [lagrangeInterpLeft1D_def, href]
  simp [lagrangeQuadBasis_nodeRef, apply_ite Complex.ofReal]

/-- One-dimensional quadratic Lagrange interpolant on physical right-cell nodes $(0, h/2, h)$. -/
def lagrangeInterpRight1D (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h - 1) : ℂ) * f (rightCellNodeX h a)

/-- Definitional equation for `lagrangeInterpRight1D`. -/
theorem lagrangeInterpRight1D_def (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lagrangeInterpRight1D h f x =
      ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h - 1) : ℂ) * f (rightCellNodeX h a) := by rfl

/-- Exact nodal interpolation of `lagrangeInterpRight1D` at `rightCellNodeX h b` for $h \neq 0$. -/
theorem lagrangeInterpRight1D_node {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℂ) (b : Fin 3) :
    lagrangeInterpRight1D h f (rightCellNodeX h b) = f (rightCellNodeX h b) := by
  have href : 2 * rightCellNodeX h b / h - 1 = nodeRef b := by
    fin_cases b <;> dsimp [rightCellNodeX] <;> field_simp [hh] <;> norm_num
  rw [lagrangeInterpRight1D_def, href]
  simp [lagrangeQuadBasis_nodeRef, apply_ite Complex.ofReal]

/-- One-dimensional quadratic Lagrange interpolant on the vertical-edge nodes $(-h/2, 0, h/2)$. -/
def lagrangeInterpEdgeY1D (h : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑ b : Fin 3, (lagrangeQuadBasis b (2 * y / h) : ℂ) * f (edgeCellNodeY h b)

/-- Definitional equation for `lagrangeInterpEdgeY1D`. -/
theorem lagrangeInterpEdgeY1D_def (h : ℝ) (f : ℝ → ℂ) (y : ℝ) :
    lagrangeInterpEdgeY1D h f y =
      ∑ b : Fin 3, (lagrangeQuadBasis b (2 * y / h) : ℂ) * f (edgeCellNodeY h b) := by rfl

/-- Exact nodal interpolation of `lagrangeInterpEdgeY1D` at `edgeCellNodeY h b` for $h \neq 0$. -/
theorem lagrangeInterpEdgeY1D_node {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℂ) (b : Fin 3) :
    lagrangeInterpEdgeY1D h f (edgeCellNodeY h b) = f (edgeCellNodeY h b) := by
  have href : 2 * edgeCellNodeY h b / h = nodeRef b := by
    fin_cases b <;> dsimp [edgeCellNodeY] <;> field_simp [hh] <;> norm_num
  rw [lagrangeInterpEdgeY1D_def, href]
  simp [lagrangeQuadBasis_nodeRef, apply_ite Complex.ofReal]

private lemma hasDerivAt_lagrangeQuadBasis (a : Fin 3) (s : ℝ) :
    HasDerivAt (lagrangeQuadBasis a)
      (match a with | 0 => s - 1 / 2 | 1 => -2 * s | 2 => s + 1 / 2) s := by
  fin_cases a
  · simp only [Fin.zero_eta, show lagrangeQuadBasis 0 = fun t : ℝ ↦ (1 / 2 : ℝ) * t * (t - 1) from
      funext lagrangeQuadBasis_zero]
    exact (((hasDerivAt_id s).const_mul (1 / 2)).mul
      ((hasDerivAt_id s).sub_const 1)).congr_deriv (by dsimp; ring)
  · simp only [Fin.mk_one, show lagrangeQuadBasis 1 = fun t : ℝ ↦ 1 - t ^ 2 from
      funext lagrangeQuadBasis_one]
    exact ((hasDerivAt_const s 1).sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk,
      show lagrangeQuadBasis 2 = fun t : ℝ ↦ (1 / 2 : ℝ) * t * (t + 1) from
        funext lagrangeQuadBasis_two]
    exact (((hasDerivAt_id s).const_mul (1 / 2)).mul
      ((hasDerivAt_id s).add_const 1)).congr_deriv (by dsimp; ring)

private lemma hasDerivAt_ofReal_lagrange_affine (a : Fin 3) (h c : ℝ) (w : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (lagrangeQuadBasis a (2 * x / h + c) : ℂ) * w)
      ((((match a with | 0 => c - 1 / 2 | 1 => -2 * c | 2 => c + 1 / 2) * (2 / h) : ℝ) : ℂ) * w)
      0 := by
  have haff : HasDerivAt (fun x : ℝ ↦ 2 * x / h + c) (2 / h) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const h).add_const c).congr_deriv (by ring)
  have h0 : 2 * (0 : ℝ) / h + c = c := by ring
  have hbase : HasDerivAt (lagrangeQuadBasis a)
      (match a with | 0 => c - 1 / 2 | 1 => -2 * c | 2 => c + 1 / 2) (2 * 0 / h + c) := by
    rw [h0]; exact hasDerivAt_lagrangeQuadBasis a c
  exact ((hbase.comp 0 haff).ofReal_comp).mul_const w

private lemma deriv_lagrange3_zero (h c : ℝ) (w : Fin 3 → ℂ) :
    deriv (fun x : ℝ ↦ ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h + c) : ℂ) * w a) 0 =
      (((c - 1 / 2) * (2 / h) : ℝ) : ℂ) * w 0 + (((-2 * c) * (2 / h) : ℝ) : ℂ) * w 1 +
      (((c + 1 / 2) * (2 / h) : ℝ) : ℂ) * w 2 := by
  simp_rw [Fin.sum_univ_three]
  exact (((hasDerivAt_ofReal_lagrange_affine 0 h c (w 0)).fun_add
    (hasDerivAt_ofReal_lagrange_affine 1 h c (w 1))).fun_add
    (hasDerivAt_ofReal_lagrange_affine 2 h c (w 2))).deriv

/-- **Exact $Q_2$ Derivative Provenance of `sdDxLeftSymbol`**: for $h \neq 0$, the derivative at
$x = 0$ of the 1D quadratic Lagrange interpolant on $(-h, -h/2, 0)$ applied to $x \mapsto
e^{i k_x x}$ equals `sdDxLeftSymbol h (kx * h)`. -/
theorem deriv_lagrangeInterpLeft1D_fourier_zero {h : ℝ} (hh : h ≠ 0) (kx : ℝ) :
    deriv (lagrangeInterpLeft1D h (fun x : ℝ ↦ Complex.exp (Complex.I * kx * x))) 0 =
      sdDxLeftSymbol h (kx * h) := by
  change deriv (fun x : ℝ ↦ ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h + 1) : ℂ) *
    Complex.exp (Complex.I * kx * leftCellNodeX h a)) 0 = sdDxLeftSymbol h (kx * h)
  rw [deriv_lagrange3_zero, sdDxLeftSymbol_def]
  simp only [leftCellNodeX, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [show Complex.I * ↑kx * ↑(((0 : ℝ) - 2) * (h / 2)) = -Complex.I * ↑(kx * h) by push_cast; ring,
    show Complex.I * ↑kx * ↑(((1 : ℝ) - 2) * (h / 2)) = -Complex.I * (↑(kx * h) / 2) by
      push_cast; ring,
    show Complex.I * ↑kx * ↑(((2 : ℝ) - 2) * (h / 2)) = 0 by push_cast; ring, Complex.exp_zero]
  push_cast; field_simp [hhC]; ring

/-- **Exact $Q_2$ Derivative Provenance of `sdDxRightSymbol`**: for $h \neq 0$, the derivative at
$x = 0$ of the 1D quadratic Lagrange interpolant on $(0, h/2, h)$ applied to $x \mapsto
e^{i k_x x}$ equals `sdDxRightSymbol h (kx * h)`. -/
theorem deriv_lagrangeInterpRight1D_fourier_zero {h : ℝ} (hh : h ≠ 0) (kx : ℝ) :
    deriv (lagrangeInterpRight1D h (fun x : ℝ ↦ Complex.exp (Complex.I * kx * x))) 0 =
      sdDxRightSymbol h (kx * h) := by
  have hfn : lagrangeInterpRight1D h (fun x : ℝ ↦ Complex.exp (Complex.I * kx * x)) = fun x : ℝ ↦
      ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h + (-1)) : ℂ) *
        Complex.exp (Complex.I * kx * rightCellNodeX h a) := by
    ext x; simp only [lagrangeInterpRight1D, sub_eq_add_neg]
  rw [hfn, deriv_lagrange3_zero, sdDxRightSymbol_def]
  simp only [rightCellNodeX, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [show Complex.I * ↑kx * ↑((0 : ℝ) * (h / 2)) = 0 by push_cast; ring,
    show Complex.I * ↑kx * ↑((1 : ℝ) * (h / 2)) = Complex.I * (↑(kx * h) / 2) by push_cast; ring,
    show Complex.I * ↑kx * ↑((2 : ℝ) * (h / 2)) = Complex.I * ↑(kx * h) by push_cast; ring,
    Complex.exp_zero]
  push_cast; field_simp [hhC]; ring

/-- **Exact $Q_2$ Derivative Provenance of `sdDyEdgeSymbol`**: for $h \neq 0$, the derivative at
$y = 0$ of the 1D quadratic Lagrange interpolant on $(-h/2, 0, h/2)$ applied to $y \mapsto
e^{i k_y y}$ equals `sdDyEdgeSymbol h (ky * h)`. -/
theorem deriv_lagrangeInterpEdgeY1D_fourier_zero {h : ℝ} (hh : h ≠ 0) (ky : ℝ) :
    deriv (lagrangeInterpEdgeY1D h (fun y : ℝ ↦ Complex.exp (Complex.I * ky * y))) 0 =
      sdDyEdgeSymbol h (ky * h) := by
  have hfn : lagrangeInterpEdgeY1D h (fun y : ℝ ↦ Complex.exp (Complex.I * ky * y)) = fun y : ℝ ↦
      ∑ b : Fin 3, (lagrangeQuadBasis b (2 * y / h + 0) : ℂ) *
        Complex.exp (Complex.I * ky * edgeCellNodeY h b) := by
    ext y; simp only [lagrangeInterpEdgeY1D, add_zero]
  rw [hfn, deriv_lagrange3_zero, sdDyEdgeSymbol_def]
  simp only [edgeCellNodeY, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [show Complex.I * ↑ky * ↑(((0 : ℝ) - 1) * (h / 2)) = -Complex.I * (↑(ky * h) / 2) by
      push_cast; ring,
    show Complex.I * ↑ky * ↑(((1 : ℝ) - 1) * (h / 2)) = 0 by push_cast; ring,
    show Complex.I * ↑ky * ↑(((2 : ℝ) - 1) * (h / 2)) = Complex.I * (↑(ky * h) / 2) by
      push_cast; ring, Complex.exp_zero]
  push_cast; field_simp [hhC]; ring

/-- Normal $x$-derivative at the vertical-face midpoint $(0, 0)$ of an arbitrary 2D left-cell $Q_2$
reconstruction `q2Reconstruct W (2 * x / h + 1) 0` (covering Simpson-modified cell centers
$W_{1,1} = \mathcal{C}_L$). -/
theorem deriv_q2Reconstruct_leftCell_midpoint {h : ℝ} (hh : h ≠ 0) (W : Fin 3 → Fin 3 → ℂ) :
    deriv (fun x : ℝ ↦ q2Reconstruct W (2 * x / h + 1) 0) 0 =
      ((1 / 2 : ℂ) * W 0 1 - 2 * W 1 1 + (3 / 2 : ℂ) * W 2 1) / (h / 2) := by
  have hfn : (fun x : ℝ ↦ q2Reconstruct W (2 * x / h + 1) 0) = fun x : ℝ ↦
      ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h + 1) : ℂ) * W a 1 := by
    ext x; rw [← nodeRef_one, q2Reconstruct_eq_nested]
    simp only [lagrangeQuadBasis_nodeRef, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Complex.real_smul]
  rw [hfn, deriv_lagrange3_zero]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast; field_simp [hhC]; ring

/-- Normal $x$-derivative at the vertical-face midpoint $(0, 0)$ of an arbitrary 2D right-cell $Q_2$
reconstruction `q2Reconstruct W (2 * x / h - 1) 0` (covering Simpson-modified cell centers
$W_{1,1} = \mathcal{C}_R$). -/
theorem deriv_q2Reconstruct_rightCell_midpoint {h : ℝ} (hh : h ≠ 0) (W : Fin 3 → Fin 3 → ℂ) :
    deriv (fun x : ℝ ↦ q2Reconstruct W (2 * x / h - 1) 0) 0 =
      (-(3 / 2 : ℂ) * W 0 1 + 2 * W 1 1 - (1 / 2 : ℂ) * W 2 1) / (h / 2) := by
  have hfn : (fun x : ℝ ↦ q2Reconstruct W (2 * x / h - 1) 0) = fun x : ℝ ↦
      ∑ a : Fin 3, (lagrangeQuadBasis a (2 * x / h + (-1)) : ℂ) * W a 1 := by
    ext x; rw [← nodeRef_one, q2Reconstruct_eq_nested]
    simp only [lagrangeQuadBasis_nodeRef, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Complex.real_smul, sub_eq_add_neg]
  rw [hfn, deriv_lagrange3_zero]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast; field_simp [hhC]; ring

/-- Four-component vertical-edge semi-discrete Active Flux Fourier generator
$M_{\mathrm{SD}}^{E_v}(\mathbf{k}) = -\bigl[(A^x)^+ D_{x,L}^{E_v}(\mathbf{k}) + (A^x)^-
D_{x,R}^{E_v}(\mathbf{k}) + A^y D_y^{E_v}(\mathbf{k})\bigr]$ (`main.tex`
`\label{eq:vertical-edge-sd-generator}`, L1980–1987). -/
def vertEdgeSemiDiscreteGen (AxPos AxNeg Ay : Matrix (Fin 4) (Fin 4) ℂ) (h kx ky : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  -(sdDxLeftSymbol h (kx * h) • AxPos +
    sdDxRightSymbol h (kx * h) • AxNeg +
    sdDyEdgeSymbol h (ky * h) • Ay)

/-- Definitional equation for `vertEdgeSemiDiscreteGen`. -/
theorem vertEdgeSemiDiscreteGen_def (AxPos AxNeg Ay : Matrix (Fin 4) (Fin 4) ℂ) (h kx ky : ℝ) :
    vertEdgeSemiDiscreteGen AxPos AxNeg Ay h kx ky =
      -(sdDxLeftSymbol h (kx * h) • AxPos +
        sdDxRightSymbol h (kx * h) • AxNeg +
        sdDyEdgeSymbol h (ky * h) • Ay) := by rfl

/-- At zero wavenumber $(k_x, k_y) = (0, 0)$, the vertical-edge semi-discrete generator vanishes
identically (constant-state preservation). -/
@[simp] theorem vertEdgeSemiDiscreteGen_zero_wavenumber (AxPos AxNeg Ay : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ℝ) : vertEdgeSemiDiscreteGen AxPos AxNeg Ay h 0 0 = 0 := by
  have hl : sdDxLeftSymbol h 0 = 0 := by rw [sdDxLeftSymbol_def]; simp; norm_num
  have hr : sdDxRightSymbol h 0 = 0 := by rw [sdDxRightSymbol_def]; simp; norm_num
  have hy : sdDyEdgeSymbol h 0 = 0 := by rw [sdDyEdgeSymbol_def]; simp
  simp [vertEdgeSemiDiscreteGen_def, hl, hr, hy]

end Papers.arxiv_2605_12915

end
