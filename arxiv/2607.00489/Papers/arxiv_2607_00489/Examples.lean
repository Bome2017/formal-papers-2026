module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Nonstandard Finite Difference Scheme for a Nonlinear Parabolic Equation
   with p-Laplacian-Type Diffusion", arXiv:2607.00489 (v1), https://arxiv.org/abs/2607.00489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_00489.Consistency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Setup, Positivity-Loss Witness, and Local Truncation Error Counterexamples

This module formalizes the two-dimensional numerical benchmark setup from Section 4 of
Zinihi, Ehrhardt, and Sidi Ammi (`arXiv:2607.00489v1`), concrete non-vacuity witnesses on
positive grid data, an explicit finite-difference positivity-loss witness, and exact local
truncation error evaluations showing that $\tau_{ij}^m = \mathcal{O}(k + h^2)$ does not hold
unconditionally in Proposition 4:

1. **Section 4 benchmark problem**:
   the logistic reaction $f(s) = s(1 - s)$ (`logisticReaction`), the smooth positive initial
   data $u_0(x, y) = 0.5 + 0.4 \sin(\pi x) \sin(\pi y)$ (`benchmarkInit2D`,
   `benchmarkInitGrid2D`), validity of the exponential Mickens denominator function
   (`benchmark_isDenominatorFunction`), unconditional positivity across arbitrary time steps
   (`benchmark_nsfd_pos`), and exact preservation of the equilibrium $u^* = 1$
   (`benchmark_equilibrium_one_preserved`).
2. **Explicit FDM positivity-loss witness (Sections 1 and 4)**:
   a strictly positive $3 \times 3$ grid (`fdmLossInitGrid`) on which a single explicit FDM
   step (`fdmStep2D`) with $p = 2$, $\lambda = 0.1$, $h = 0.025$, $k = 0.10$ produces a strictly
   negative value $-62.36 < 0$, whereas the NSFD scheme (`nsfdStep2D`) remains strictly positive.
3. **Local truncation error counterexamples (Proposition 4)**:
   the local truncation error `truncationError2D` evaluated on a linear-in-time solution
   ($u(x, y, t) = t$, yielding $\tau_{1,1}^m = 4k/h^2 = 4$ along $k = h^2$) and a stationary
   positive quadratic solution ($u(x, y, t) = x^2 + 1$ for $p = 4$, yielding
   $\tau_{1,1}^m = 5/(2h^2) + 6 > 6$ for all $h, k > 0$).

## Main declarations

- `Papers.arxiv_2607_00489.logisticReaction`: logistic reaction term $f(s) = s(1 - s)$.
- `Papers.arxiv_2607_00489.benchmarkInit2D`, `Papers.arxiv_2607_00489.benchmarkInitGrid2D`:
  Section 4 continuous and discrete initial data.
- `Papers.arxiv_2607_00489.benchmark_nsfd_pos`: positivity of all NSFD iterates on the
  Section 4 benchmark problem.
- `Papers.arxiv_2607_00489.fdmStep2D_positivity_loss`: negativity of one explicit FDM step
  from strictly positive initial data.
- `Papers.arxiv_2607_00489.truncationError2D_temporalLinearSol_parabolic`,
  `Papers.arxiv_2607_00489.truncationError2D_quadraticStationarySol`: counterexamples to
  unconditional $\tau_{ij}^m = \mathcal{O}(k + h^2)$.

## Source correspondence

- Section 4: `logisticReaction`, `benchmarkInit2D`, `benchmarkInitGrid2D`,
  `benchmark_isDenominatorFunction`, `benchmark_nsfd_pos`,
  `benchmark_equilibrium_one_preserved`.
- Section 1, Equation (2): `fdmLossInitGrid`, `fdmStep2D_positivity_loss`,
  `nsfdStep2D_positivity_preserved_on_fdmLossInitGrid`.
- Proposition 4 (see `README.md#formalization-notes`): `temporalLinearSol`,
  `truncationError2D_temporalLinearSol`,
  `truncationError2D_temporalLinearSol_parabolic`, `quadraticStationarySol`,
  `truncationError2D_quadraticStationarySol`.
-/

@[expose] public section

namespace Papers.arxiv_2607_00489

/-! ### Local `rfl` Unfolding Equations for `Scheme.lean` Operators -/

private lemma partialX_eq (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX u x y = deriv (fun ξ ↦ u (ξ, y)) x := rfl

private lemma partialY_eq (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY u x y = deriv (fun η ↦ u (x, η)) y := rfl

private lemma spatialGradNorm_eq (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    spatialGradNorm u x y = Real.sqrt (partialX u x y ^ 2 + partialY u x y ^ 2) := rfl

private lemma pLaplacian2D_eq (p : ℝ) (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    pLaplacian2D p u x y =
      partialX (fun q ↦ phiP p (spatialGradNorm u q.1 q.2) * partialX u q.1 q.2) x y +
      partialY (fun q ↦ phiP p (spatialGradNorm u q.1 q.2) * partialY u q.1 q.2) x y := rfl

private lemma continuousPDEResidual2D_eq (p lam : ℝ) (f : ℝ → ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x y t : ℝ) :
    continuousPDEResidual2D p lam f u x y t =
      deriv (fun τ ↦ u (x, y, τ)) t -
        lam * pLaplacian2D p (fun q ↦ u (q.1, q.2, t)) x y - f (u (x, y, t)) := rfl

private lemma evalGhost2D_eq {Nx Ny : ℕ} (u : Grid2D Nx Ny) (mx my : ℤ) :
    evalGhost2D u mx my = u (reflectIdx Nx mx, reflectIdx Ny my) := rfl

private lemma diffX0_eq {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) :
    diffX0 h u mx my = (evalGhost2D u (mx + 1) my - evalGhost2D u (mx - 1) my) / (2 * h) := rfl

private lemma diffY0_eq {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) :
    diffY0 h u mx my = (evalGhost2D u mx (my + 1) - evalGhost2D u mx (my - 1)) / (2 * h) := rfl

private lemma gradNorm2D_eq {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) :
    gradNorm2D h u mx my = Real.sqrt (diffX0 h u mx my ^ 2 + diffY0 h u mx my ^ 2) := rfl

private lemma phiPNode_eq {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) :
    phiPNode p h u mx my = phiP p (gradNorm2D h u mx my) := rfl

private lemma fdmStep2D_eq {Nx Ny : ℕ} (p lam h k : ℝ) (f : ℝ → ℝ)
    (u : Grid2D Nx Ny) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    fdmStep2D p lam h k f u (i, j) =
      u (i, j) +
        lam * (k / h ^ 2) *
          ((evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j -
            u (i, j) * phiPNode p h u i j) -
           (u (i, j) * phiPNode p h u i j -
            evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j) +
           (evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) -
            u (i, j) * phiPNode p h u i j) -
           (u (i, j) * phiPNode p h u i j -
            evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1))) +
        k * f (u (i, j)) := rfl

private lemma skewPLaplacian2D_eq {Nx Ny : ℕ} (p h : ℝ)
    (u uNext : Grid2D Nx Ny) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    skewPLaplacian2D p h u uNext (i, j) =
      (evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
        evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) -
        4 * uNext (i, j) * phiPNode p h u i j +
        evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
        evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) / h ^ 2 := rfl

private lemma nsfdImplicitResidual2D_eq {Nx Ny : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u uNext : Grid2D Nx Ny) (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    nsfdImplicitResidual2D p lam h k φ f u uNext pt =
      (uNext pt - u pt) / φ k -
        (lam * skewPLaplacian2D p h u uNext pt + posPart f (u pt) -
          negPart f (u pt) * (uNext pt / u pt)) := rfl

/-! ### Section 4 Numerical Benchmark Setup (`\label{S4}`) -/

/-- Logistic reaction function $f(s) = s(1 - s)$ used in the numerical experiments. -/
def logisticReaction (s : ℝ) : ℝ := s * (1 - s)

@[simp]
lemma logisticReaction_apply (s : ℝ) : logisticReaction s = s * (1 - s) := rfl

/-- Zero is a steady state of the logistic reaction: $f(0) = 0$. -/
lemma logisticReaction_zero : logisticReaction 0 = 0 := by simp

/-- Unity is a steady state of the logistic reaction: $f(1) = 0$. -/
lemma logisticReaction_one : logisticReaction 1 = 0 := by simp

/-- One-sided linear bound $f(s) \le s$ for the logistic reaction on $\mathbb{R}$. -/
lemma logisticReaction_le_self (s : ℝ) : logisticReaction s ≤ 1 * s := by
  rw [logisticReaction_apply]
  nlinarith [sq_nonneg s]

/-- One-sided linear bound $f(s) \le L s$ for any $L \ge 1$ and $s \ge 0$. -/
lemma logisticReaction_le_mul {L s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s) :
    logisticReaction s ≤ L * s := by
  calc
    logisticReaction s ≤ 1 * s := logisticReaction_le_self s
    _ ≤ L * s := mul_le_mul_of_nonneg_right hL hs

/-- Smooth two-dimensional initial condition $u_0(x, y) = 0.5 + 0.4 \sin(\pi x) \sin(\pi y)$. -/
noncomputable def benchmarkInit2D (x y : ℝ) : ℝ :=
  0.5 + 0.4 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Pointwise bounds $0.1 \le u_0(x, y) \le 0.9$ on the Section 4 initial profile. -/
lemma benchmarkInit2D_bounds (x y : ℝ) :
    (0.1 : ℝ) ≤ benchmarkInit2D x y ∧ benchmarkInit2D x y ≤ 0.9 := by
  have hx : |Real.sin (Real.pi * x)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hy : |Real.sin (Real.pi * y)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hprod : |Real.sin (Real.pi * x) * Real.sin (Real.pi * y)| ≤ 1 := by
    rw [abs_mul]
    calc
      |Real.sin (Real.pi * x)| * |Real.sin (Real.pi * y)|
          ≤ 1 * |Real.sin (Real.pi * y)| :=
        mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = |Real.sin (Real.pi * y)| := one_mul _
      _ ≤ 1 := hy
  rcases abs_le.mp hprod with ⟨hlo, hhi⟩
  unfold benchmarkInit2D
  constructor <;> linarith

/-- Strict positivity $u_0(x, y) > 0$ everywhere on $\mathbb{R}^2$. -/
theorem benchmarkInit2D_pos (x y : ℝ) : 0 < benchmarkInit2D x y := by
  linarith [(benchmarkInit2D_bounds x y).1]

/-- Discrete initial grid obtained by sampling `benchmarkInit2D` at $(i h_x, j h_y)$. -/
noncomputable def benchmarkInitGrid2D (Nx Ny : ℕ) (hx hy : ℝ) : Grid2D Nx Ny :=
  fun ⟨i, j⟩ ↦ benchmarkInit2D ((i : ℝ) * hx) ((j : ℝ) * hy)

/-- Every node of the sampled benchmark initial grid is strictly positive. -/
theorem benchmarkInitGrid2D_pos (Nx Ny : ℕ) (hx hy : ℝ)
    (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    0 < benchmarkInitGrid2D Nx Ny hx hy pt :=
  benchmarkInit2D_pos _ _

/-- For any rate $L > 0$ (in particular $L \in (0, 1)$), the exponential Mickens denominator
function $\phi(k) = (e^{Lk} - 1)/L$ is valid. -/
theorem benchmark_isDenominatorFunction {L : ℝ} (hL : 0 < L) :
    IsDenominatorFunction (mickensDenom L) :=
  isDenominatorFunction_mickensDenom hL

/-- The exponential Mickens denominator function with $L = 1$ is valid. -/
theorem benchmark_isDenominatorFunction_one :
    IsDenominatorFunction (mickensDenom 1) :=
  isDenominatorFunction_mickensDenom zero_lt_one

private lemma nsfdStep2D_pos_of_pos {Nx Ny : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {u : Grid2D Nx Ny} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (hu : ∀ pt, 0 < u pt) (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    0 < nsfdStep2D p lam h k φ f u pt := by
  rcases pt with ⟨i, j⟩
  rw [nsfdStep2D_apply]
  have huij : 0 < u (i, j) := hu (i, j)
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have hghost : ∀ mx my : ℤ, 0 ≤ evalGhost2D u mx my :=
    fun mx my ↦ (hu (reflectIdx Nx mx, reflectIdx Ny my)).le
  have hphi : ∀ mx my : ℤ, 0 ≤ phiPNode p h u mx my :=
    fun mx my ↦ phiPNode_nonneg p h u mx my
  have hpos : 0 ≤ φ k * posPart f (u (i, j)) :=
    mul_nonneg hφ.le (posPart_nonneg f _)
  have hneg : 0 ≤ φ k * negPart f (u (i, j)) / u (i, j) :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) huij.le
  have hdiff_nonneg :
      0 ≤ lam * (φ k / h ^ 2) *
        (evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
         evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
         evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) +
         evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) := by
    have h1 := mul_nonneg (hghost ((i : ℤ) + 1) j) (hphi ((i : ℤ) + 1) j)
    have h2 := mul_nonneg (hghost ((i : ℤ) - 1) j) (hphi ((i : ℤ) - 1) j)
    have h3 := mul_nonneg (hghost i ((j : ℤ) + 1)) (hphi i ((j : ℤ) + 1))
    have h4 := mul_nonneg (hghost i ((j : ℤ) - 1)) (hphi i ((j : ℤ) - 1))
    positivity
  have hc0 : 0 ≤ 4 * lam * (φ k / h ^ 2) * phiPNode p h u i j := by
    have := hphi i j
    positivity
  exact div_pos (by linarith) (by linarith)

/-- Every time iterate $m \in \mathbb{N}$ of the 2D NSFD scheme on the Section 4 benchmark
problem remains strictly positive at every grid node, for all $p \in \mathbb{R}$, $h > 0$,
$k > 0$, and $L > 0$. -/
theorem benchmark_nsfd_pos (p hx hy h k L : ℝ) (hh : 0 < h) (hk : 0 < k) (hL : 0 < L)
    (Nx Ny m : ℕ) (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    0 < nsfdIterate2D p 0.1 h k (mickensDenom L) logisticReaction
      (benchmarkInitGrid2D Nx Ny hx hy) m pt := by
  induction m generalizing pt with
  | zero => exact benchmarkInitGrid2D_pos Nx Ny hx hy pt
  | succ m ih =>
    rw [nsfdIterate2D_succ]
    exact nsfdStep2D_pos_of_pos (by norm_num) hh (mickensDenom_pos hL hk) ih pt

private lemma nsfdStep2D_const_one {Nx Ny : ℕ} {p lam h k : ℝ} {φ : ℝ → ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) :
    nsfdStep2D (Nx := Nx) (Ny := Ny) p lam h k φ logisticReaction (fun _ ↦ 1) =
      fun _ ↦ 1 := by
  funext ⟨i, j⟩
  rw [nsfdStep2D_apply]
  have hghost : ∀ mx my : ℤ, evalGhost2D (Nx := Nx) (Ny := Ny) (fun _ ↦ 1) mx my = 1 :=
    fun _ _ ↦ rfl
  have hpos1 : posPart logisticReaction 1 = 0 := by
    rw [posPart_def, logisticReaction_one, max_self]
  have hneg1 : negPart logisticReaction 1 = 0 := by
    rw [negPart_def, logisticReaction_one, neg_zero, max_self]
  have hphi_const : ∀ mx my : ℤ,
      phiPNode (Nx := Nx) (Ny := Ny) p h (fun _ ↦ 1) mx my =
        phiPNode (Nx := Nx) (Ny := Ny) p h (fun _ ↦ 1) 0 0 := by
    intro mx my
    simp [phiPNode_eq, gradNorm2D_eq, diffX0_eq, diffY0_eq, hghost]
  have hc0 : 0 ≤ phiPNode (Nx := Nx) (Ny := Ny) p h (fun _ ↦ 1) 0 0 :=
    phiPNode_nonneg p h (fun _ ↦ 1) 0 0
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have hden : 0 < 1 + 4 * lam * (φ k / h ^ 2) *
      phiPNode (Nx := Nx) (Ny := Ny) p h (fun _ ↦ 1) 0 0 := by
    positivity
  simp only [hghost, hphi_const, one_mul, hpos1, hneg1, mul_zero, zero_div, add_zero]
  rw [div_eq_iff hden.ne']
  ring

/-- The spatially constant equilibrium $u^* \equiv 1$ of the logistic reaction-diffusion
problem is preserved across all time steps $m \in \mathbb{N}$ of the 2D NSFD scheme. -/
theorem benchmark_equilibrium_one_preserved (p h k L : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (Nx Ny m : ℕ) :
    nsfdIterate2D (Nx := Nx) (Ny := Ny) p 0.1 h k (mickensDenom L) logisticReaction
      (fun _ ↦ 1) m = fun _ ↦ 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [nsfdIterate2D_succ, ih]
    exact nsfdStep2D_const_one (by norm_num) hh (mickensDenom_pos hL hk)

/-! ### Explicit FDM Positivity-Loss Witness (`\label{S1}`, `\label{S4}`) -/

/-- Strictly positive $3 \times 3$ initial grid taking value $1$ at the center node $(1, 1)$
and $1/100$ at all surrounding boundary nodes. -/
noncomputable def fdmLossInitGrid : Grid2D 2 2 :=
  fun pt ↦ if pt = (1, 1) then 1 else 1 / 100

/-- Every entry of `fdmLossInitGrid` is strictly positive. -/
theorem fdmLossInitGrid_pos (pt : Fin 3 × Fin 3) : 0 < fdmLossInitGrid pt := by
  unfold fdmLossInitGrid
  split_ifs <;> norm_num

/-- One step of the standard explicit FDM (`\eqref{E1.2}`) from the strictly positive initial
grid `fdmLossInitGrid` with $p = 2$, $\lambda = 0.1$, $h = 0.025$, $k = 0.10$, and
$f(s) = s(1 - s)$ yields $-62.36 < 0$ at the center node $(1, 1)$. -/
theorem fdmStep2D_positivity_loss :
    fdmStep2D 2 0.1 0.025 0.10 logisticReaction fdmLossInitGrid (1, 1) < 0 := by
  have hr_zero : reflectIdx 2 0 = (0 : Fin 3) := by decide
  have hr_two : reflectIdx 2 2 = (2 : Fin 3) := by decide
  have h1z : ((1 : Fin 3) : ℤ) = 1 := rfl
  have hval :
      fdmStep2D 2 0.1 0.025 0.10 logisticReaction fdmLossInitGrid (1, 1) = -62.36 := by
    rw [fdmStep2D_eq]
    simp only [phiPNode_eq, phiP_two, evalGhost2D_eq, h1z]
    norm_num [hr_zero, hr_two, fdmLossInitGrid]
  linarith

/-- On the same strictly positive grid and parameters where the explicit FDM loses positivity,
the 2D NSFD scheme (`\eqref{E2.3}`) remains strictly positive at $(1, 1)$. -/
theorem nsfdStep2D_positivity_preserved_on_fdmLossInitGrid :
    0 < nsfdStep2D 2 0.1 0.025 0.10 (mickensDenom 0.5) logisticReaction
      fdmLossInitGrid (1, 1) :=
  nsfdStep2D_pos_of_pos (by norm_num) (by norm_num)
    (mickensDenom_pos (by norm_num) (by norm_num)) fdmLossInitGrid_pos (1, 1)

/-! ### Local Truncation Error and Consistency Counterexamples (`\label{P1}`) -/

/-- Spatially constant linear-in-time test function $u(x, y, t) = t$. -/
def temporalLinearSol (q : ℝ × ℝ × ℝ) : ℝ := q.2.2

/-- For $p = 2$, $\lambda = 1$, $f \equiv 0$, $\phi = \mathrm{id}$, and $u(x, y, t) = t$, the
skew two-level discrete Laplacian introduces an $\mathcal{O}(k/h^2)$ splitting error
$\tau_{1,1}^m = 4k / h^2$ for all $h \ne 0$ and $k \ne 0$. -/
theorem truncationError2D_temporalLinearSol {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    truncationError2D (Nx := 2) (Ny := 2) 2 1 h k id (fun _ ↦ 0)
      temporalLinearSol 0 0 1 1 1 = 4 * k / h ^ 2 := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hr_zero : reflectIdx 2 0 = (0 : Fin 3) := by decide
  have hr_two : reflectIdx 2 2 = (2 : Fin 3) := by decide
  have h1z : ((1 : Fin 3) : ℤ) = 1 := rfl
  have hdt : deriv (fun τ : ℝ ↦ temporalLinearSol (0 + ((1 : Fin 3) : ℝ) * h,
      0 + ((1 : Fin 3) : ℝ) * h, τ)) 1 = 1 := by
    simp [temporalLinearSol]
  have hlap : pLaplacian2D 2
      (fun q ↦ temporalLinearSol (q.1, q.2, 1))
      (0 + ((1 : Fin 3) : ℝ) * h) (0 + ((1 : Fin 3) : ℝ) * h) = 0 := by
    simp [pLaplacian2D_eq, partialX_eq, partialY_eq, temporalLinearSol]
  rw [truncationError2D_def, nsfdImplicitResidual2D_eq, skewPLaplacian2D_eq,
    continuousPDEResidual2D_eq, hdt, hlap]
  simp only [sampleGrid2D_apply, temporalLinearSol, phiPNode_eq, phiP_two, evalGhost2D_eq,
    posPart_def, negPart_def, id_eq, h1z]
  norm_num [hr_zero, hr_two]
  field_simp [hh2, hk]
  ring

/-- Along the parabolic scaling $k = h^2$ ($h \ne 0$), the local truncation error on
$u(x, y, t) = t$ equals $4 \ne 0$ and therefore does not vanish as $(h, k) \to (0, 0)$. -/
theorem truncationError2D_temporalLinearSol_parabolic {h : ℝ} (hh : h ≠ 0) :
    truncationError2D (Nx := 2) (Ny := 2) 2 1 h (h ^ 2) id (fun _ ↦ 0)
      temporalLinearSol 0 0 1 1 1 = 4 := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  rw [truncationError2D_temporalLinearSol hh hh2]
  field_simp [hh2]

/-- Stationary positive quadratic test function $u(x, y, t) = x^2 + 1$. -/
def quadraticStationarySol (q : ℝ × ℝ × ℝ) : ℝ := q.1 ^ 2 + 1

/-- The quadratic test function $u(x, y, t) = x^2 + 1$ is strictly positive everywhere. -/
theorem quadraticStationarySol_pos (q : ℝ × ℝ × ℝ) : 0 < quadraticStationarySol q := by
  unfold quadraticStationarySol
  positivity

/-- Exact $4$-Laplacian $\Delta_4(x^2 + 1) = \partial_x((2x)^2 \cdot 2x) = 24 x^2$. -/
theorem pLaplacian2D_quadraticStationarySol (x y : ℝ) :
    pLaplacian2D 4 (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) x y = 24 * x ^ 2 := by
  have hdx : ∀ ξ : ℝ, partialX (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) ξ y = 2 * ξ := by
    intro ξ
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * ξ) ξ := by
      simpa using (hasDerivAt_pow 2 ξ).add_const (1 : ℝ)
    simp [partialX_eq, quadraticStationarySol, h1.deriv]
  have hdy : ∀ η : ℝ, partialY (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) x η = 0 := by
    intro η
    simp [partialY_eq, quadraticStationarySol]
  have hfluxX : ∀ ξ : ℝ,
      phiP 4 (spatialGradNorm (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) ξ y) *
        partialX (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) ξ y = 8 * ξ ^ 3 := by
    intro ξ
    have hy0 : partialY (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) ξ y = 0 := by
      simp [partialY_eq, quadraticStationarySol]
    rw [spatialGradNorm_eq, hdx ξ, hy0]
    have hsqrt : Real.sqrt ((2 * ξ) ^ 2 + 0 ^ 2) = |2 * ξ| := by
      rw [sq, zero_pow (by norm_num), add_zero, Real.sqrt_mul_self_eq_abs]
    rw [hsqrt, phiP_def]
    have hexp : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_two, sq_abs]
    ring
  have hfluxY : ∀ η : ℝ,
      phiP 4 (spatialGradNorm (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) x η) *
        partialY (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) x η = 0 := by
    intro η
    rw [hdy η, mul_zero]
  have houterX :
      partialX (fun q ↦
        phiP 4 (spatialGradNorm (fun r ↦ quadraticStationarySol (r.1, r.2, 0)) q.1 q.2) *
          partialX (fun r ↦ quadraticStationarySol (r.1, r.2, 0)) q.1 q.2) x y =
        24 * x ^ 2 := by
    rw [partialX_eq]
    simp only [hfluxX]
    have h2 : HasDerivAt (fun s : ℝ ↦ 8 * s ^ 3) (8 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul (8 : ℝ)
    linarith [h2.deriv]
  have houterY :
      partialY (fun q ↦
        phiP 4 (spatialGradNorm (fun r ↦ quadraticStationarySol (r.1, r.2, 0)) q.1 q.2) *
          partialY (fun r ↦ quadraticStationarySol (r.1, r.2, 0)) q.1 q.2) x y = 0 := by
    rw [partialY_eq]
    simp only [hfluxY, deriv_const]
  rw [pLaplacian2D_eq, houterX, houterY, add_zero]

/-- At $(x, y) = (1/2, 1/2)$, $\Delta_4(x^2 + 1) = 6$. -/
theorem pLaplacian2D_quadraticStationarySol_half :
    pLaplacian2D 4 (fun q ↦ quadraticStationarySol (q.1, q.2, 0)) (1 / 2) (1 / 2) = 6 := by
  rw [pLaplacian2D_quadraticStationarySol]
  norm_num

/-- At $(1/2, 1/2, 0)$, the continuous PDE residual for $u(x, y, t) = x^2 + 1$ with $p = 4$,
$\lambda = 1$, and $f \equiv 0$ equals $-6$. -/
theorem continuousPDEResidual2D_quadraticStationarySol_half :
    continuousPDEResidual2D 4 1 (fun _ ↦ 0) quadraticStationarySol (1 / 2) (1 / 2) 0 = -6 := by
  rw [continuousPDEResidual2D_eq]
  have hdt : deriv (fun τ : ℝ ↦ quadraticStationarySol (1 / 2, 1 / 2, τ)) 0 = 0 := by
    simp [quadraticStationarySol]
  rw [hdt, pLaplacian2D_quadraticStationarySol_half]
  norm_num

/-- On the $3 \times 3$ grid centered at $(1/2, 1/2)$ with homogeneous Neumann ghost
reflection (`evalGhost2D`), the skew discrete $4$-Laplacian of $u(x, y, t) = x^2 + 1$ at
$(1, 1)$ equals $-5 / (2 h^2)$ for every $h \ne 0$. -/
theorem skewPLaplacian2D_quadraticStationarySol {h : ℝ} (hh : h ≠ 0) :
    skewPLaplacian2D (Nx := 2) (Ny := 2) 4 h
      (sampleGrid2D (1 / 2 - h) (1 / 2 - h) h 0 quadraticStationarySol)
      (sampleGrid2D (1 / 2 - h) (1 / 2 - h) h 0 quadraticStationarySol) (1, 1) =
      -5 / (2 * h ^ 2) := by
  set u₀ : Grid2D 2 2 := sampleGrid2D (1 / 2 - h) (1 / 2 - h) h 0 quadraticStationarySol
  have hr_neg : reflectIdx 2 (-1) = (1 : Fin 3) := by decide
  have hr_zero : reflectIdx 2 0 = (0 : Fin 3) := by decide
  have hr_one : reflectIdx 2 1 = (1 : Fin 3) := by decide
  have hr_two : reflectIdx 2 2 = (2 : Fin 3) := by decide
  have hr_three : reflectIdx 2 3 = (1 : Fin 3) := by decide
  have h1z : ((1 : Fin 3) : ℤ) = 1 := rfl
  have hu_const_j : ∀ (i : Fin 3) (j : Fin 3), u₀ (i, j) = u₀ (i, 0) := by
    intro i j
    simp [u₀, quadraticStationarySol]
  have hu0 : u₀ (0, 0) = (1 / 2 - h) ^ 2 + 1 := by
    simp [u₀, quadraticStationarySol]
  have hu1 : u₀ (1, 0) = 5 / 4 := by
    simp [u₀, quadraticStationarySol]
    norm_num
  have hu2 : u₀ (2, 0) = (1 / 2 + h) ^ 2 + 1 := by
    simp [u₀, quadraticStationarySol]
    ring
  have hdy : ∀ mx my : ℤ, diffY0 h u₀ mx my = 0 := by
    intro mx my
    simp [diffY0_eq, evalGhost2D_eq, hu_const_j]
  have hdx_mid : ∀ my : ℤ, diffX0 h u₀ 1 my = 1 := by
    intro my
    simp only [diffX0_eq, evalGhost2D_eq, show (1 : ℤ) + 1 = 2 by norm_num,
      show (1 : ℤ) - 1 = 0 by norm_num, hr_two, hr_zero]
    rw [hu_const_j 2 _, hu_const_j 0 _, hu2, hu0]
    have hnum : (1 / 2 + h) ^ 2 + 1 - ((1 / 2 - h) ^ 2 + 1) = 2 * h := by ring
    rw [hnum]
    field_simp [hh]
  have hdx_left : diffX0 h u₀ 0 1 = 0 := by
    simp [diffX0_eq, evalGhost2D_eq, hr_one, hr_neg]
  have hdx_right : diffX0 h u₀ 2 1 = 0 := by
    simp [diffX0_eq, evalGhost2D_eq, hr_three, hr_one]
  have hphi_mid : ∀ my : ℤ, phiPNode 4 h u₀ 1 my = 1 := by
    intro my
    simp [phiPNode_eq, gradNorm2D_eq, hdx_mid my, hdy 1 my, phiP_def]
  have hphi_left : phiPNode 4 h u₀ 0 1 = 0 := by
    have hexp : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
    simp [phiPNode_eq, gradNorm2D_eq, hdx_left, hdy 0 1, phiP_def, hexp]
  have hphi_right : phiPNode 4 h u₀ 2 1 = 0 := by
    have hexp : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
    simp [phiPNode_eq, gradNorm2D_eq, hdx_right, hdy 2 1, phiP_def, hexp]
  rw [skewPLaplacian2D_eq]
  simp only [h1z, show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num]
  rw [hphi_mid 1, hphi_right, hphi_left, hphi_mid 2, hphi_mid 0]
  simp only [evalGhost2D_eq, hr_one, hr_two, hr_zero]
  rw [hu_const_j 1 2, hu_const_j 1 1, hu_const_j 1 0, hu1]
  ring

/-- For $p = 4$ and the stationary positive smooth profile $u(x, y, t) = x^2 + 1$, the local
truncation error at the interior center node $(1, 1)$ of a $3 \times 3$ grid centered at
$(1/2, 1/2)$ equals $5/(2h^2) + 6$ for all $h \ne 0$ and $k \in \mathbb{R}$. -/
theorem truncationError2D_quadraticStationarySol {h k : ℝ} (hh : h ≠ 0) :
    truncationError2D (Nx := 2) (Ny := 2) 4 1 h k id (fun _ ↦ 0)
      quadraticStationarySol (1 / 2 - h) (1 / 2 - h) 0 1 1 = 5 / (2 * h ^ 2) + 6 := by
  have hsample :
      sampleGrid2D (Nx := 2) (Ny := 2) (1 / 2 - h) (1 / 2 - h) h (0 + k) quadraticStationarySol =
        sampleGrid2D (Nx := 2) (Ny := 2) (1 / 2 - h) (1 / 2 - h) h 0 quadraticStationarySol := by
    funext ⟨i, j⟩
    simp [quadraticStationarySol]
  have hx1 : (1 / 2 - h) + ((1 : Fin 3) : ℝ) * h = 1 / 2 := by
    simp
  rw [truncationError2D_def, hsample, hx1, continuousPDEResidual2D_quadraticStationarySol_half,
    nsfdImplicitResidual2D_eq, skewPLaplacian2D_quadraticStationarySol hh]
  simp [posPart_def, negPart_def]
  ring

/-- At $h = 1/2$, the local truncation error for $u(x, y, t) = x^2 + 1$ ($p = 4$) equals $16$. -/
theorem truncationError2D_quadraticStationarySol_half {k : ℝ} :
    truncationError2D (Nx := 2) (Ny := 2) 4 1 (1 / 2) k id (fun _ ↦ 0)
      quadraticStationarySol 0 0 0 1 1 = 16 := by
  have h0 : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
  have h := truncationError2D_quadraticStationarySol (h := 1 / 2) (k := k) (by norm_num)
  rw [h0] at h
  linarith

/-- For all $h > 0$ and $k \in \mathbb{R}$, the local truncation error at $(1/2, 1/2)$ for
$u(x, y, t) = x^2 + 1$ ($p = 4$) exceeds $6$, refuting unconditional
$\tau_{ij}^m = \mathcal{O}(k + h^2)$ as $(h, k) \to (0, 0)$. -/
theorem truncationError2D_quadraticStationarySol_gt_six {h k : ℝ} (hh : 0 < h) :
    6 < truncationError2D (Nx := 2) (Ny := 2) 4 1 h k id (fun _ ↦ 0)
      quadraticStationarySol (1 / 2 - h) (1 / 2 - h) 0 1 1 := by
  rw [truncationError2D_quadraticStationarySol hh.ne']
  have hpos : 0 < 5 / (2 * h ^ 2) := by positivity
  linarith

end Papers.arxiv_2607_00489
