module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitra C. Antonopoulou, Andreas
   Chatziafratis, Spyridon Kamvissis, "An elementary observation on the Robin problem for NLS",
   arXiv:2611.11230 (v1), https://arxiv.org/abs/2611.11230. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2611_11230/README.md.
-/

public import PaperLib.Analysis.PDE.DispersiveSolitaryModulation.VirialIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Definitions for the Focusing NLS Half-Line Robin Problem and Reflectionless $N$-Breathers

Core definitions for the focusing cubic nonlinear Schrödinger equation on the half-line with an
inhomogeneous Robin boundary condition, the Zakharov–Shabat reflectionless $N$-breather matrix
representation, the arbitrary-phase wall trace, and the half-line mass and Robin energy
functionals from `arXiv:2611.11230v1`.

## Main declarations

- `Papers.arxiv_2611_11230.IsFullLineFocusingNLSSolution`: classical full-line focusing cubic
  NLS solution predicate, directly bridged to `TauCeti.IsNLSSolution 2 id`.
- `Papers.arxiv_2611_11230.IsHalfLineRobinNLSSolution`: classical half-line ($x > 0, t > 0$)
  solution of the focusing NLS equation with Robin boundary condition $u_x(0,t) + q\,u(0,t) = h(t)$
  and initial data $u(x,0) = u_0(x)$.
- `Papers.arxiv_2611_11230.solitonPhase`, `Papers.arxiv_2611_11230.solitonVec1`,
  `Papers.arxiv_2611_11230.solitonVec2`, `Papers.arxiv_2611_11230.solitonMatrix`,
  `Papers.arxiv_2611_11230.nSoliton`: the reflectionless $N$-breather construction.
- `Papers.arxiv_2611_11230.phaseSolitonMatrix`, `Papers.arxiv_2611_11230.phaseTrace`,
  `Papers.arxiv_2611_11230.robinSolitonCoeff`: arbitrary-phase trace and half-line Robin
  amplitude coefficients.
- `Papers.arxiv_2611_11230.halfLineMass`, `Papers.arxiv_2611_11230.halfLineRobinEnergy`,
  `Papers.arxiv_2611_11230.robinOneSoliton`: mass, Robin energy, and Robin-compatible
  $1$-soliton profile.

## Source correspondence

- `\label{eq:nls}`: `IsHalfLineRobinNLSSolution`.
- `\label{sec:nsol}`, `\label{eq:nsol}`: `solitonPhase`, `solitonVec1`, `solitonVec2`,
  `solitonMatrix`, `nSoliton`.
- Section 1.2: `phaseSolitonMatrix`, `phaseTrace`, `robinSolitonCoeff`.
- `\label{sec:forced}`: `halfLineMass`, `halfLineRobinEnergy`, `robinOneSoliton`.

## Formalization Notes

None in definitions; see `GramPosDef.lean` and `README.md#formalization-notes` for the sign and
shift typo in the
explicit $N = 1$ formula of Section 1.1 (`ACKrobinaddress.tex:221`).
-/

namespace TauCeti
export PaperLib.PDE (IsNLSSolution)
end TauCeti

public section
noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2611_11230

/-! ### Focusing NLS on the full line and half-line -/

/-- Classical full-line focusing cubic NLS solution predicate for $u(x,t)$, requiring
$i\,\partial_t u + \partial_x^2 u + 2|u|^2 u = 0$ on $\mathbb{R} \times \mathbb{R}$, aligned with
`TauCeti.IsNLSSolution 2 id (fun t x ↦ u x t)`. -/
def IsFullLineFocusingNLSSolution (u : ℝ → ℝ → ℂ) : Prop :=
  TauCeti.IsNLSSolution 2 id (fun t x ↦ u x t)

/-- Definitional unfolding of `IsFullLineFocusingNLSSolution`. -/
lemma isFullLineFocusingNLSSolution_def (u : ℝ → ℝ → ℂ) :
    IsFullLineFocusingNLSSolution u = TauCeti.IsNLSSolution 2 id (fun t x ↦ u x t) := by rfl

/-- Characterization of `IsFullLineFocusingNLSSolution` in $(x, t)$ coordinates. -/
@[grind =]
lemma isFullLineFocusingNLSSolution_iff {u : ℝ → ℝ → ℂ} :
    IsFullLineFocusingNLSSolution u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ u x t)) ∧
        ∀ t x : ℝ, Complex.I * deriv (fun s ↦ u x s) t +
          iteratedDeriv 2 (fun y ↦ u y t) x +
          ((2 * ‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t = 0 := by
  rw [isFullLineFocusingNLSSolution_def, PaperLib.PDE.isNLSSolution_def]
  simp only [id_eq]

/-- Classical solution of the half-line focusing NLS initial-boundary value problem
$i u_t + u_{xx} + 2|u|^2 u = 0$ ($x > 0$, $t > 0$), with Robin boundary condition
$u_x(0, t) + q\,u(0, t) = h(t)$ ($t > 0$) and initial datum $u(x, 0) = u_0(x)$ ($x > 0$). -/
def IsHalfLineRobinNLSSolution (q : ℝ) (h : ℝ → ℂ) (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  (∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t ∈ Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun x ↦ u x t) (Ici 0)) ∧
    (∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun x ↦ u x t) 0) ∧
    (∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
      Complex.I * deriv (fun s ↦ u x s) t + iteratedDeriv 2 (fun y ↦ u y t) x +
        ((2 * ‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t = 0) ∧
    (∀ t ∈ Ioi (0 : ℝ), deriv (fun x ↦ u x t) 0 + (q : ℂ) * u 0 t = h t) ∧
    (∀ x ∈ Ioi (0 : ℝ), u x 0 = u₀ x)

/-- Definitional unfolding of `IsHalfLineRobinNLSSolution`. -/
lemma isHalfLineRobinNLSSolution_def (q : ℝ) (h : ℝ → ℂ) (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) :
    IsHalfLineRobinNLSSolution q h u₀ u =
      ((∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t ∈ Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun x ↦ u x t) (Ici 0)) ∧
        (∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun x ↦ u x t) 0) ∧
        (∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
          Complex.I * deriv (fun s ↦ u x s) t + iteratedDeriv 2 (fun y ↦ u y t) x +
            ((2 * ‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t = 0) ∧
        (∀ t ∈ Ioi (0 : ℝ), deriv (fun x ↦ u x t) 0 + (q : ℂ) * u 0 t = h t) ∧
        (∀ x ∈ Ioi (0 : ℝ), u x 0 = u₀ x)) := by rfl

/-- Characterization of `IsHalfLineRobinNLSSolution`. -/
lemma isHalfLineRobinNLSSolution_iff {q : ℝ} {h : ℝ → ℂ} {u₀ : ℝ → ℂ} {u : ℝ → ℝ → ℂ} :
    IsHalfLineRobinNLSSolution q h u₀ u ↔
      (∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t ∈ Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun x ↦ u x t) (Ici 0)) ∧
        (∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun x ↦ u x t) 0) ∧
        (∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
          Complex.I * deriv (fun s ↦ u x s) t + iteratedDeriv 2 (fun y ↦ u y t) x +
            ((2 * ‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t = 0) ∧
        (∀ t ∈ Ioi (0 : ℝ), deriv (fun x ↦ u x t) 0 + (q : ℂ) * u 0 t = h t) ∧
        (∀ x ∈ Ioi (0 : ℝ), u x 0 = u₀ x) := by rfl

/-! ### Reflectionless $N$-breather and Cauchy–Gram matrices -/

/-- Soliton phase exponent $\theta(\eta, x, t) = -i \zeta x - 2 i \zeta^2 t = \eta x + 2 i \eta^2 t$
for purely imaginary eigenvalue $\zeta = i \eta$. -/
def solitonPhase (η x t : ℝ) : ℂ :=
  -Complex.I * (Complex.I * η) * x - 2 * Complex.I * (Complex.I * η) ^ 2 * t

/-- Definitional unfolding of `solitonPhase`. -/
lemma solitonPhase_def (η x t : ℝ) :
    solitonPhase η x t =
      -Complex.I * (Complex.I * η) * x - 2 * Complex.I * (Complex.I * η) ^ 2 * t := by rfl

/-- Simplified expression $\theta(\eta, x, t) = \eta x + 2 i \eta^2 t$ for `solitonPhase`. -/
@[simp, grind =]
lemma solitonPhase_apply (η x t : ℝ) :
    solitonPhase η x t = (η * x : ℝ) + Complex.I * (2 * η ^ 2 * t : ℝ) := by
  rw [solitonPhase_def]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- First component $v_{j1}(x,t) = c_j e^{\theta_j(x,t)}$ of the $j$-th soliton vector. -/
def solitonVec1 {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) (j : Fin N) : ℂ :=
  (c j : ℂ) * Complex.exp (solitonPhase (η j) x t)

/-- Definitional unfolding of `solitonVec1`. -/
lemma solitonVec1_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    solitonVec1 η c x t = fun j ↦ (c j : ℂ) * Complex.exp (solitonPhase (η j) x t) := by rfl

/-- Entry evaluation for `solitonVec1`. -/
@[simp, grind =]
lemma solitonVec1_apply {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    solitonVec1 η c x t j = (c j : ℂ) * Complex.exp (solitonPhase (η j) x t) := by rfl

/-- Second component $v_{j2}(x,t) = e^{-\theta_j(x,t)}$ of the $j$-th soliton vector. -/
def solitonVec2 {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) (j : Fin N) : ℂ :=
  Complex.exp (-solitonPhase (η j) x t)

/-- Definitional unfolding of `solitonVec2`. -/
lemma solitonVec2_def {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) :
    solitonVec2 η x t = fun j ↦ Complex.exp (-solitonPhase (η j) x t) := by rfl

/-- Entry evaluation for `solitonVec2`. -/
@[simp, grind =]
lemma solitonVec2_apply {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    solitonVec2 η x t j = Complex.exp (-solitonPhase (η j) x t) := by rfl

/-- Soliton Gram-type matrix
$M_{jk}(x,t) = (\overline{v_{j1}} v_{k1} + \overline{v_{j2}} v_{k2}) /
(\zeta_k - \overline{\zeta_j})$ with $\zeta_j = i \eta_j$. -/
def solitonMatrix {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    (star (solitonVec1 η c x t j) * solitonVec1 η c x t k +
      star (solitonVec2 η x t j) * solitonVec2 η x t k) /
      (Complex.I * (η k : ℂ) - star (Complex.I * (η j : ℂ)))

/-- Definitional unfolding of `solitonMatrix`. -/
lemma solitonMatrix_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    solitonMatrix η c x t = Matrix.of fun j k ↦
      (star (solitonVec1 η c x t j) * solitonVec1 η c x t k +
        star (solitonVec2 η x t j) * solitonVec2 η x t k) /
        (Complex.I * (η k : ℂ) - star (Complex.I * (η j : ℂ))) := by rfl

/-- Entry evaluation for `solitonMatrix`. -/
@[simp, grind =]
lemma solitonMatrix_apply {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) (j k : Fin N) :
    solitonMatrix η c x t j k =
      (star (solitonVec1 η c x t j) * solitonVec1 η c x t k +
        star (solitonVec2 η x t j) * solitonVec2 η x t k) /
        (Complex.I * (η k : ℂ) - star (Complex.I * (η j : ℂ))) := by rfl

/-- Reflectionless $N$-breather solution
$U(x,t) = 2i \sum_{j,k=1}^N v_{j1}(x,t) (M(x,t)^{-1})_{jk} \overline{v_{k2}(x,t)}$. -/
def nSoliton {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : ℂ :=
  2 * Complex.I *
    ∑ j : Fin N, ∑ k : Fin N,
      solitonVec1 η c x t j * (solitonMatrix η c x t)⁻¹ j k * star (solitonVec2 η x t k)

/-- Definitional unfolding of `nSoliton`. -/
lemma nSoliton_def {N : ℕ} (η c : Fin N → ℝ) :
    nSoliton η c = fun x t ↦
      2 * Complex.I *
        ∑ j : Fin N, ∑ k : Fin N,
          solitonVec1 η c x t j * (solitonMatrix η c x t)⁻¹ j k *
            star (solitonVec2 η x t k) := by rfl

/-- Pointwise evaluation of `nSoliton`. -/
@[simp, grind =]
lemma nSoliton_apply {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    nSoliton η c x t =
      2 * Complex.I *
        ∑ j : Fin N, ∑ k : Fin N,
          solitonVec1 η c x t j * (solitonMatrix η c x t)⁻¹ j k *
            star (solitonVec2 η x t k) := by rfl

/-! ### Phase-parameterized wall trace and half-line Robin amplitude parameters -/

/-- Soliton matrix at $x = 0$ evaluated at arbitrary phases $z : \mathrm{Fin}\,N \to \mathbb{C}$,
replacing $e^{2 i \eta_j^2 t}$ with $z_j$. -/
def phaseSolitonMatrix {N : ℕ} (η c : Fin N → ℝ) (z : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    ((c j : ℂ) * star (z j) * ((c k : ℂ) * z k) + z j * star (z k)) /
      (Complex.I * ((η j + η k : ℝ) : ℂ))

/-- Definitional unfolding of `phaseSolitonMatrix`. -/
lemma phaseSolitonMatrix_def {N : ℕ} (η c : Fin N → ℝ) (z : Fin N → ℂ) :
    phaseSolitonMatrix η c z = Matrix.of fun j k ↦
      ((c j : ℂ) * star (z j) * ((c k : ℂ) * z k) + z j * star (z k)) /
        (Complex.I * ((η j + η k : ℝ) : ℂ)) := by rfl

/-- Entry evaluation for `phaseSolitonMatrix`. -/
@[simp, grind =]
lemma phaseSolitonMatrix_apply {N : ℕ} (η c : Fin N → ℝ) (z : Fin N → ℂ) (j k : Fin N) :
    phaseSolitonMatrix η c z j k =
      ((c j : ℂ) * star (z j) * ((c k : ℂ) * z k) + z j * star (z k)) /
        (Complex.I * ((η j + η k : ℝ) : ℂ)) := by rfl

/-- Arbitrary-phase trace function
$U_{\mathrm{trace}}(\eta, c, z) = 2i \sum_{j,k} (c_j z_j) (M_{\mathrm{phase}}^{-1})_{jk} z_k$
factoring the Dirichlet trace $U(0,t)$ through the $N$-torus $\mathbb{T}^N$. -/
def phaseTrace {N : ℕ} (η c : Fin N → ℝ) (z : Fin N → ℂ) : ℂ :=
  2 * Complex.I *
    ∑ j : Fin N, ∑ k : Fin N,
      ((c j : ℂ) * z j) * (phaseSolitonMatrix η c z)⁻¹ j k * z k

/-- Definitional unfolding of `phaseTrace`. -/
lemma phaseTrace_def {N : ℕ} (η c : Fin N → ℝ) :
    phaseTrace η c = fun z ↦
      2 * Complex.I *
        ∑ j : Fin N, ∑ k : Fin N,
          ((c j : ℂ) * z j) * (phaseSolitonMatrix η c z)⁻¹ j k * z k := by rfl

/-- Pointwise evaluation of `phaseTrace`. -/
@[simp, grind =]
lemma phaseTrace_apply {N : ℕ} (η c : Fin N → ℝ) (z : Fin N → ℂ) :
    phaseTrace η c z =
      2 * Complex.I *
        ∑ j : Fin N, ∑ k : Fin N,
          ((c j : ℂ) * z j) * (phaseSolitonMatrix η c z)⁻¹ j k * z k := by rfl

/-- Half-line Robin amplitude coefficient
$c_j = s_j \left(\frac{2\eta_j + q}{2\eta_j - q}\right)^{(-1)^{N+1}/2}$
for $q \in \mathbb{R}$ and $|q| < 2\eta_j$. -/
def robinSolitonCoeff (N : ℕ) (η q s : ℝ) : ℝ :=
  s * ((2 * η + q) / (2 * η - q)) ^ (((-1 : ℝ) ^ (N + 1)) / 2)

/-- Definitional unfolding of `robinSolitonCoeff`. -/
lemma robinSolitonCoeff_def (N : ℕ) (η q s : ℝ) :
    robinSolitonCoeff N η q s =
      s * ((2 * η + q) / (2 * η - q)) ^ (((-1 : ℝ) ^ (N + 1)) / 2) := by rfl

/-- Evaluation of `robinSolitonCoeff`. -/
@[simp, grind =]
lemma robinSolitonCoeff_apply (N : ℕ) (η q s : ℝ) :
    robinSolitonCoeff N η q s =
      s * ((2 * η + q) / (2 * η - q)) ^ (((-1 : ℝ) ^ (N + 1)) / 2) := by rfl

/-! ### Half-line mass, Robin energy, and Robin-compatible 1-soliton -/

/-- Half-line $L^2$ mass $\mathcal{N}(f) = \int_0^\infty |f(x)|^2\,dx$. -/
def halfLineMass (f : ℝ → ℂ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2

/-- Definitional unfolding of `halfLineMass`. -/
lemma halfLineMass_def (f : ℝ → ℂ) :
    halfLineMass f = ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 := by rfl

/-- Nonnegativity of `halfLineMass`. -/
lemma halfLineMass_nonneg (f : ℝ → ℂ) : 0 ≤ halfLineMass f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Half-line focusing NLS Robin energy
$\mathcal{E}_q(f) = \int_0^\infty (|f'(x)|^2 - |f(x)|^4)\,dx - q |f(0)|^2$. -/
def halfLineRobinEnergy (q : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ x in Ioi (0 : ℝ), (‖deriv f x‖ ^ 2 - ‖f x‖ ^ 4)) - q * ‖f 0‖ ^ 2

/-- Definitional unfolding of `halfLineRobinEnergy`. -/
lemma halfLineRobinEnergy_def (q : ℝ) (f : ℝ → ℂ) :
    halfLineRobinEnergy q f =
      (∫ x in Ioi (0 : ℝ), (‖deriv f x‖ ^ 2 - ‖f x‖ ^ 4)) - q * ‖f 0‖ ^ 2 := by rfl

/-- Robin-compatible $1$-soliton profile
$u(x,t) = s \cdot A\,\mathrm{sech}(Ax + c_0)\,e^{i A^2 t}$ with $s \in \{\pm 1\}$ and
$\tanh c_0 = q / A$ (equivalently $c_0 = \mathrm{artanh}(q / A)$ for $|q| < A$). -/
def robinOneSoliton (A c₀ s x t : ℝ) : ℂ :=
  (s * A * (Real.cosh (A * x + c₀))⁻¹ : ℝ) * Complex.exp (Complex.I * (A ^ 2 * t : ℝ))

/-- Definitional unfolding of `robinOneSoliton`. -/
lemma robinOneSoliton_def (A c₀ s : ℝ) :
    robinOneSoliton A c₀ s = fun x t ↦
      (s * A * (Real.cosh (A * x + c₀))⁻¹ : ℝ) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) := by rfl

/-- Pointwise evaluation of `robinOneSoliton`. -/
@[simp, grind =]
lemma robinOneSoliton_apply (A c₀ s x t : ℝ) :
    robinOneSoliton A c₀ s x t =
      (s * A * (Real.cosh (A * x + c₀))⁻¹ : ℝ) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) := by rfl

end Papers.arxiv_2611_11230
