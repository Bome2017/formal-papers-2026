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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous $p$-Laplacian Parabolic PDE and Nonstandard Finite Difference Scheme

This module formalizes the continuous model and discrete finite-difference operators from
Sections 1 and 2 of Zinihi, Ehrhardt, and Sidi Ammi (`arXiv:2607.00489v1`):

1. **Continuous $p$-Laplacian parabolic problem**:
   the diffusion weight $\Phi_p(y) = y^{p-2}$ (`phiP`), the two-dimensional $p$-Laplacian
   operator $\Delta_p u = \mathrm{div}(\Phi_p(|\nabla u|)\nabla u)$ (`pLaplacian2D`),
   and the continuous parabolic PDE residual (`continuousPDEResidual2D`).
2. **Reaction splitting and Mickens denominator functions**:
   the positive/negative decomposition $f = f^+ - f^-$ (`posPart`, `negPart`), the
   denominator predicate $\phi(k) > 0$ with $\phi(k) = k + \mathcal{O}(k^2)$
   (`IsDenominatorFunction`), and the exponential denominator $\phi(k) = (e^{Lk} - 1)/L$
   (`mickensDenom`).
3. **Uniform grids, Neumann ghost-node reflection, and FDM/NSFD schemes**:
   two-dimensional grid functions (`Grid2D`), discrete homogeneous Neumann boundary reflection
   (`reflectIdx`), centered and forward difference quotients (`diffX0`, `diffY0`, `diffXPlus`,
   `diffYPlus`), the standard explicit FDM (`fdmStep2D`), the skew nonstandard $p$-Laplacian
   operator $\mathcal{D}_h^{NS}$ (`skewPLaplacian2D`), the implicit-in-central-node NSFD
   residual (`nsfdImplicitResidual2D`), the explicit 2D NSFD scheme (`nsfdStep2D`), and the
   1D NSFD scheme (`nsfdStep1D`).

## Main declarations

- `Papers.arxiv_2607_00489.phiP`: diffusion coefficient weight $\Phi_p(y) = y^{p-2}$.
- `Papers.arxiv_2607_00489.pLaplacian2D`: two-dimensional $p$-Laplacian $\Delta_p u$.
- `Papers.arxiv_2607_00489.posPart`, `Papers.arxiv_2607_00489.negPart`: splitting
  $f = f^+ - f^-$.
- `Papers.arxiv_2607_00489.IsDenominatorFunction`, `Papers.arxiv_2607_00489.mickensDenom`:
  Mickens denominator functions and $\phi(k) = (e^{Lk}-1)/L$.
- `Papers.arxiv_2607_00489.Grid2D`, `Papers.arxiv_2607_00489.reflectIdx`: uniform grid and
  homogeneous Neumann boundary reflection.
- `Papers.arxiv_2607_00489.fdmStep2D`: standard explicit finite difference step.
- `Papers.arxiv_2607_00489.skewPLaplacian2D`, `Papers.arxiv_2607_00489.nsfdStep2D`,
  `Papers.arxiv_2607_00489.nsfdStep1D`: 2D and 1D nonstandard finite difference schemes.

## Source correspondence

- Equation (1): `phiP`, `pLaplacian2D`, `continuousPDEResidual2D`.
- Equation (2): `diffX0`, `diffY0`, `diffXPlus`, `diffYPlus`, `phiPNode`, `fdmStep2D`.
- Equation (3): `reflectIdx`, `evalGhost2D`.
- Section 2.1: `IsDenominatorFunction`, `mickensDenom`, `isDenominatorFunction_mickensDenom`.
- Section 2.2: `posPart`, `negPart`.
- Equations (4)–(5): `skewPLaplacian2D`, `nsfdImplicitResidual2D`.
- Equation (6): `nsfdStep2D`, `nsfdIterate2D`, `nsfdImplicitResidual2D_eq_zero_iff`.
- Remark 1, Equation (7): `Grid1D`, `nsfdStep1D`, `nsfdIterate1D`.
-/

@[expose] public section

namespace Papers.arxiv_2607_00489

open Filter Asymptotics

/-! ### Continuous $p$-Laplacian Weight and Operator (`\eqref{E1.1}`) -/

/-- Nonlinear diffusion weight $\Phi_p(y) = y^{p-2}$ for $p > 1$. -/
noncomputable def phiP (p y : ℝ) : ℝ := y ^ (p - 2)

lemma phiP_def (p y : ℝ) : phiP p y = y ^ (p - 2) := rfl

lemma phiP_nonneg (p : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ phiP p y :=
  Real.rpow_nonneg hy (p - 2)

lemma phiP_pos (p : ℝ) {y : ℝ} (hy : 0 < y) : 0 < phiP p y :=
  Real.rpow_pos_of_pos hy (p - 2)

@[simp]
lemma phiP_two (y : ℝ) : phiP 2 y = 1 := by
  simp [phiP]

lemma phiP_zero_of_ne_two {p : ℝ} (hp : p ≠ 2) : phiP p 0 = 0 := by
  rw [phiP, Real.zero_rpow (sub_ne_zero.mpr hp)]

/-- Partial derivative with respect to the first spatial coordinate $x$. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun ξ ↦ u (ξ, y)) x

/-- Partial derivative with respect to the second spatial coordinate $y$. -/
noncomputable def partialY (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun η ↦ u (x, η)) y

/-- Euclidean norm of the spatial gradient $|\nabla u(x, y)|$. -/
noncomputable def spatialGradNorm (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt (partialX u x y ^ 2 + partialY u x y ^ 2)

/-- Two-dimensional $p$-Laplacian operator
$\Delta_p u(x, y) = \partial_x(\Phi_p(|\nabla u|) \partial_x u)
+ \partial_y(\Phi_p(|\nabla u|) \partial_y u)$. -/
noncomputable def pLaplacian2D (p : ℝ) (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX (fun q ↦ phiP p (spatialGradNorm u q.1 q.2) * partialX u q.1 q.2) x y +
  partialY (fun q ↦ phiP p (spatialGradNorm u q.1 q.2) * partialY u q.1 q.2) x y

/-- Residual of the continuous parabolic $p$-Laplacian equation
$\partial_t u - \lambda \Delta_p u - f(u)$ at $(x, y, t)$. -/
noncomputable def continuousPDEResidual2D (p lam : ℝ) (f : ℝ → ℝ)
    (u : ℝ × ℝ × ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun τ ↦ u (x, y, τ)) t -
    lam * pLaplacian2D p (fun q ↦ u (q.1, q.2, t)) x y - f (u (x, y, t))

/-! ### Reaction Decomposition and Mickens Denominator Functions (`\label{S2.1}`, `\label{S2.2}`) -/

/-- Positive part $f^+(s) = \max(f(s), 0)$ of the reaction function. -/
def posPart (f : ℝ → ℝ) (s : ℝ) : ℝ := max (f s) 0

/-- Negative part $f^-(s) = \max(-f(s), 0)$ of the reaction function. -/
def negPart (f : ℝ → ℝ) (s : ℝ) : ℝ := max (-f s) 0

lemma posPart_def (f : ℝ → ℝ) (s : ℝ) : posPart f s = max (f s) 0 := rfl

lemma negPart_def (f : ℝ → ℝ) (s : ℝ) : negPart f s = max (-f s) 0 := rfl

lemma posPart_nonneg (f : ℝ → ℝ) (s : ℝ) : 0 ≤ posPart f s := le_max_right _ _

lemma negPart_nonneg (f : ℝ → ℝ) (s : ℝ) : 0 ≤ negPart f s := le_max_right _ _

@[simp]
lemma posPart_sub_negPart (f : ℝ → ℝ) (s : ℝ) : posPart f s - negPart f s = f s := by
  unfold posPart negPart
  rcases le_total 0 (f s) with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), sub_zero]
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), zero_sub, neg_neg]

lemma posPart_eq_negPart_of_eq_zero {f : ℝ → ℝ} {s : ℝ} (hs : f s = 0) :
    posPart f s = negPart f s := by
  have h := posPart_sub_negPart f s
  linarith

lemma posPart_le_mul_of_le {f : ℝ → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hf : f s ≤ L * s) : posPart f s ≤ L * s :=
  max_le hf (mul_nonneg hL hs)

lemma abs_negPart_sub_le (f : ℝ → ℝ) (a b : ℝ) :
    |negPart f a - negPart f b| ≤ |f a - f b| := by
  unfold negPart
  rcases le_total 0 (-f a) with ha | ha <;> rcases le_total 0 (-f b) with hb | hb
  · have hsub : -f a - -f b = -(f a - f b) := by ring
    rw [max_eq_left ha, max_eq_left hb, hsub, abs_neg]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- A Mickens denominator function $\phi : \mathbb{R} \to \mathbb{R}$ satisfies $\phi(k) > 0$
for all $k > 0$ and $\phi(k) = k + \mathcal{O}(k^2)$ as $k \to 0^+$. -/
def IsDenominatorFunction (φ : ℝ → ℝ) : Prop :=
  (∀ k : ℝ, 0 < k → 0 < φ k) ∧
  (fun k : ℝ ↦ φ k - k) =O[nhdsWithin 0 (Set.Ioi 0)] (fun k : ℝ ↦ k ^ 2)

@[simp]
lemma isDenominatorFunction_iff (φ : ℝ → ℝ) :
    IsDenominatorFunction φ ↔
      (∀ k : ℝ, 0 < k → 0 < φ k) ∧
      (fun k : ℝ ↦ φ k - k) =O[nhdsWithin 0 (Set.Ioi 0)] (fun k : ℝ ↦ k ^ 2) :=
  Iff.rfl

/-- Canonical exponential Mickens denominator function $\phi(k) = (e^{Lk} - 1)/L$ for $L > 0$. -/
noncomputable def mickensDenom (L k : ℝ) : ℝ :=
  (Real.exp (L * k) - 1) / L

lemma mickensDenom_def (L k : ℝ) : mickensDenom L k = (Real.exp (L * k) - 1) / L := rfl

lemma mickensDenom_pos {L k : ℝ} (hL : 0 < L) (hk : 0 < k) : 0 < mickensDenom L k := by
  rw [mickensDenom]
  apply div_pos _ hL
  have h1 : (1 : ℝ) < Real.exp (L * k) := Real.one_lt_exp_iff.mpr (mul_pos hL hk)
  linarith

lemma isDenominatorFunction_mickensDenom {L : ℝ} (hL : 0 < L) :
    IsDenominatorFunction (mickensDenom L) := by
  refine ⟨fun k hk ↦ mickensDenom_pos hL hk, ?_⟩
  rw [isBigO_iff]
  refine ⟨L, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / L by positivity)] with k hk
  rcases hk with ⟨hk0, hk1⟩
  have hLk0 : 0 ≤ L * k := by positivity
  have hLk1 : L * k ≤ 1 := by
    have := (lt_div_iff₀ hL).mp hk1
    linarith
  have hexp_lo : 1 + L * k ≤ Real.exp (L * k) := by
    linarith [Real.add_one_le_exp (L * k)]
  have hexp_hi : Real.exp (L * k) ≤ 1 + L * k + (L * k) ^ 2 := by
    have h := Real.exp_bound (x := L * k) (n := 2)
      (by rw [abs_of_nonneg hLk0]; exact hLk1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
    have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    simp only [h2, abs_of_nonneg hLk0, abs_le] at h
    have h34 : (Nat.succ 2 : ℝ) / (2 * 2) ≤ 1 := by norm_num
    nlinarith [h.2, sq_nonneg (L * k)]
  have hdiff_nonneg : 0 ≤ mickensDenom L k - k := by
    rw [mickensDenom, le_sub_iff_add_le, le_div_iff₀ hL]
    linarith
  have hdiff_upper : mickensDenom L k - k ≤ L * k ^ 2 := by
    rw [mickensDenom, sub_le_iff_le_add, div_le_iff₀ hL]
    nlinarith [sq_nonneg k]
  rw [Real.norm_of_nonneg hdiff_nonneg, Real.norm_of_nonneg (sq_nonneg k)]
  exact hdiff_upper

/-! ### Uniform Grids and Homogeneous Neumann Ghost Reflection (`\eqref{E1.3}`) -/

/-- Discrete scalar field on a uniform 2D grid $\{0, \dots, N_x\} \times \{0, \dots, N_y\}$. -/
abbrev Grid2D (Nx Ny : ℕ) := Fin (Nx + 1) × Fin (Ny + 1) → ℝ

/-- Discrete scalar field on a uniform 1D grid $\{0, \dots, N_x\}$. -/
abbrev Grid1D (Nx : ℕ) := Fin (Nx + 1) → ℝ

/-- Homogeneous Neumann ghost-node index reflection mapping $-1 \mapsto 1$ and
$N + 1 \mapsto N - 1$ for $N \ge 1$ (`\eqref{E1.3}`). -/
def reflectIdx (N : ℕ) (m : ℤ) : Fin (N + 1) :=
  if h1 : m < 0 then ⟨min 1 N, Nat.lt_succ_of_le (min_le_right 1 N)⟩
  else if h2 : (N : ℤ) < m then ⟨N - 1, Nat.lt_succ_of_le (Nat.sub_le N 1)⟩
  else ⟨m.toNat, Nat.lt_succ_of_le (by omega)⟩

lemma reflectIdx_interior {N : ℕ} (i : Fin (N + 1)) :
    reflectIdx N (i : ℤ) = i := by
  ext
  simp only [reflectIdx]
  split_ifs with h1 h2
  · omega
  · omega
  · simp

lemma reflectIdx_neg_one {N : ℕ} (hN : 1 ≤ N) :
    reflectIdx N (-1) = ⟨1, Nat.lt_succ_of_le hN⟩ := by
  ext
  simp [reflectIdx, min_eq_left hN]

lemma reflectIdx_succ {N : ℕ} (hN : 1 ≤ N) :
    reflectIdx N ((N : ℤ) + 1) = ⟨N - 1, Nat.lt_succ_of_le (Nat.sub_le N 1)⟩ := by
  ext
  simp only [reflectIdx]
  split_ifs with h1 h2
  · omega
  · rfl
  · omega

/-- Evaluate a 2D grid field at integer coordinates $(m_x, m_y)$ using homogeneous Neumann
ghost-node reflection (`\eqref{E1.3}`). -/
def evalGhost2D {Nx Ny : ℕ} (u : Grid2D Nx Ny) (mx my : ℤ) : ℝ :=
  u (reflectIdx Nx mx, reflectIdx Ny my)

@[simp]
lemma evalGhost2D_interior {Nx Ny : ℕ} (u : Grid2D Nx Ny)
    (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    evalGhost2D u (i : ℤ) (j : ℤ) = u (i, j) := by
  simp [evalGhost2D, reflectIdx_interior]

lemma evalGhost2D_boundary {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (u : Grid2D Nx Ny) :
    (evalGhost2D u (-1) (-1) = u (⟨1, by omega⟩, ⟨1, by omega⟩)) ∧
    (evalGhost2D u ((Nx : ℤ) + 1) (-1) = u (⟨Nx - 1, by omega⟩, ⟨1, by omega⟩)) ∧
    (evalGhost2D u (-1) ((Ny : ℤ) + 1) = u (⟨1, by omega⟩, ⟨Ny - 1, by omega⟩)) ∧
    (evalGhost2D u ((Nx : ℤ) + 1) ((Ny : ℤ) + 1) =
      u (⟨Nx - 1, by omega⟩, ⟨Ny - 1, by omega⟩)) ∧
    (∀ j : Fin (Ny + 1), evalGhost2D u (-1) (j : ℤ) = u (⟨1, by omega⟩, j)) ∧
    (∀ j : Fin (Ny + 1), evalGhost2D u ((Nx : ℤ) + 1) (j : ℤ) = u (⟨Nx - 1, by omega⟩, j)) ∧
    (∀ i : Fin (Nx + 1), evalGhost2D u (i : ℤ) (-1) = u (i, ⟨1, by omega⟩)) ∧
    (∀ i : Fin (Nx + 1), evalGhost2D u (i : ℤ) ((Ny : ℤ) + 1) = u (i, ⟨Ny - 1, by omega⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalGhost2D, reflectIdx_neg_one hNx, reflectIdx_neg_one hNy]
  · simp [evalGhost2D, reflectIdx_succ hNx, reflectIdx_neg_one hNy]
  · simp [evalGhost2D, reflectIdx_neg_one hNx, reflectIdx_succ hNy]
  · simp [evalGhost2D, reflectIdx_succ hNx, reflectIdx_succ hNy]
  · intro j; simp [evalGhost2D, reflectIdx_neg_one hNx, reflectIdx_interior]
  · intro j; simp [evalGhost2D, reflectIdx_succ hNx, reflectIdx_interior]
  · intro i; simp [evalGhost2D, reflectIdx_interior, reflectIdx_neg_one hNy]
  · intro i; simp [evalGhost2D, reflectIdx_interior, reflectIdx_succ hNy]

/-- Evaluate a 1D grid field at integer coordinate $m_x$ using homogeneous Neumann
ghost-node reflection. -/
def evalGhost1D {Nx : ℕ} (u : Grid1D Nx) (mx : ℤ) : ℝ :=
  u (reflectIdx Nx mx)

@[simp]
lemma evalGhost1D_interior {Nx : ℕ} (u : Grid1D Nx) (i : Fin (Nx + 1)) :
    evalGhost1D u (i : ℤ) = u i := by
  simp [evalGhost1D, reflectIdx_interior]

/-! ### Finite Difference Quotients and Schemes (`\eqref{E1.2}`, `\eqref{E2.1}`–`\eqref{E2.4}`) -/

/-- Centered difference quotient $D_{h,x}^0 u_{ij} = (u_{i+1,j} - u_{i-1,j}) / (2h)$. -/
noncomputable def diffX0 {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) : ℝ :=
  (evalGhost2D u (mx + 1) my - evalGhost2D u (mx - 1) my) / (2 * h)

/-- Centered difference quotient $D_{h,y}^0 u_{ij} = (u_{i,j+1} - u_{i,j-1}) / (2h)$. -/
noncomputable def diffY0 {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) : ℝ :=
  (evalGhost2D u mx (my + 1) - evalGhost2D u mx (my - 1)) / (2 * h)

/-- Forward difference quotient $D_{h,x}^+ u_{ij} = (u_{i+1,j} - u_{ij}) / h$. -/
noncomputable def diffXPlus {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) : ℝ :=
  (evalGhost2D u (mx + 1) my - evalGhost2D u mx my) / h

/-- Forward difference quotient $D_{h,y}^+ u_{ij} = (u_{i,j+1} - u_{ij}) / h$. -/
noncomputable def diffYPlus {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) : ℝ :=
  (evalGhost2D u mx (my + 1) - evalGhost2D u mx my) / h

/-- Discrete gradient magnitude $\sqrt{(D_{h,x}^0 u_{ij})^2 + (D_{h,y}^0 u_{ij})^2}$. -/
noncomputable def gradNorm2D {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) : ℝ :=
  Real.sqrt (diffX0 h u mx my ^ 2 + diffY0 h u mx my ^ 2)

/-- Nodal nonlinear diffusion weight
$\Phi_{p,,ij} = \Phi_p(\sqrt{(D_{h,x}^0 u_{ij})^2 + (D_{h,y}^0 u_{ij})^2})$. -/
noncomputable def phiPNode {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) : ℝ :=
  phiP p (gradNorm2D h u mx my)

lemma phiPNode_nonneg {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny) (mx my : ℤ) :
    0 ≤ phiPNode p h u mx my :=
  phiP_nonneg p (Real.sqrt_nonneg _)

/-- Standard explicit FDM time-step update (`\eqref{E1.2}`) with mesh ratio $r = k / h^2$. -/
noncomputable def fdmStep2D {Nx Ny : ℕ} (p lam h k : ℝ) (f : ℝ → ℝ)
    (u : Grid2D Nx Ny) : Grid2D Nx Ny := fun ⟨i, j⟩ ↦
  let mx : ℤ := i
  let my : ℤ := j
  let r := k / h ^ 2
  let c0 := phiPNode p h u mx my
  let cxp := phiPNode p h u (mx + 1) my
  let cxm := phiPNode p h u (mx - 1) my
  let cyp := phiPNode p h u mx (my + 1)
  let cym := phiPNode p h u mx (my - 1)
  u (i, j) +
    lam * r *
      ((evalGhost2D u (mx + 1) my * cxp - u (i, j) * c0) -
       (u (i, j) * c0 - evalGhost2D u (mx - 1) my * cxm) +
       (evalGhost2D u mx (my + 1) * cyp - u (i, j) * c0) -
       (u (i, j) * c0 - evalGhost2D u mx (my - 1) * cym)) +
    k * f (u (i, j))

/-- Skew two-level discrete $p$-Laplacian operator $\mathcal{D}_h^{NS}$ (`\eqref{E2.2}`)
evaluating the central node at the new time level $u^{m+1}$ and neighbors at $u^m$. -/
noncomputable def skewPLaplacian2D {Nx Ny : ℕ} (p h : ℝ)
    (u uNext : Grid2D Nx Ny) : Grid2D Nx Ny := fun ⟨i, j⟩ ↦
  let mx : ℤ := i
  let my : ℤ := j
  let c0 := phiPNode p h u mx my
  let cxp := phiPNode p h u (mx + 1) my
  let cxm := phiPNode p h u (mx - 1) my
  let cyp := phiPNode p h u mx (my + 1)
  let cym := phiPNode p h u mx (my - 1)
  (evalGhost2D u (mx + 1) my * cxp + evalGhost2D u mx (my + 1) * cyp -
    4 * uNext (i, j) * c0 +
    evalGhost2D u (mx - 1) my * cxm + evalGhost2D u mx (my - 1) * cym) / h ^ 2

/-- Implicit-in-central-node NSFD equation residual (`\eqref{E2.1}`). -/
noncomputable def nsfdImplicitResidual2D {Nx Ny : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u uNext : Grid2D Nx Ny) (pt : Fin (Nx + 1) × Fin (Ny + 1)) : ℝ :=
  (uNext pt - u pt) / φ k -
    (lam * skewPLaplacian2D p h u uNext pt + posPart f (u pt) -
      negPart f (u pt) * (uNext pt / u pt))

/-- Explicit 2D NSFD scheme update (`\eqref{E2.3}`) with $r_\phi = \phi(k) / h^2$ and
$q_{-,,ij}^m = \phi(k) f^-(u_{ij}^m) / u_{ij}^m$. -/
noncomputable def nsfdStep2D {Nx Ny : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u : Grid2D Nx Ny) : Grid2D Nx Ny := fun ⟨i, j⟩ ↦
  let mx : ℤ := i
  let my : ℤ := j
  let rPhi := φ k / h ^ 2
  let c0 := phiPNode p h u mx my
  let cxp := phiPNode p h u (mx + 1) my
  let cxm := phiPNode p h u (mx - 1) my
  let cyp := phiPNode p h u mx (my + 1)
  let cym := phiPNode p h u mx (my - 1)
  let qMinus := φ k * negPart f (u (i, j)) / u (i, j)
  let num := u (i, j) +
    lam * rPhi *
      (evalGhost2D u (mx + 1) my * cxp + evalGhost2D u (mx - 1) my * cxm +
       evalGhost2D u mx (my + 1) * cyp + evalGhost2D u mx (my - 1) * cym) +
    φ k * posPart f (u (i, j))
  let den := 1 + qMinus + 4 * lam * rPhi * c0
  num / den

lemma nsfdStep2D_apply {Nx Ny : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u : Grid2D Nx Ny) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    nsfdStep2D p lam h k φ f u (i, j) =
      (u (i, j) +
        lam * (φ k / h ^ 2) *
          (evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
           evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
           evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) +
           evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) +
        φ k * posPart f (u (i, j))) /
      (1 + φ k * negPart f (u (i, j)) / u (i, j) +
        4 * lam * (φ k / h ^ 2) * phiPNode p h u i j) := rfl

/-- Multi-step time iteration of the 2D NSFD scheme starting from initial grid state `u₀`. -/
noncomputable def nsfdIterate2D {Nx Ny : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u₀ : Grid2D Nx Ny) : ℕ → Grid2D Nx Ny
  | 0 => u₀
  | m + 1 => nsfdStep2D p lam h k φ f (nsfdIterate2D p lam h k φ f u₀ m)

@[simp]
lemma nsfdIterate2D_zero {Nx Ny : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u₀ : Grid2D Nx Ny) :
    nsfdIterate2D p lam h k φ f u₀ 0 = u₀ := rfl

@[simp]
lemma nsfdIterate2D_succ {Nx Ny : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u₀ : Grid2D Nx Ny) (m : ℕ) :
    nsfdIterate2D p lam h k φ f u₀ (m + 1) =
      nsfdStep2D p lam h k φ f (nsfdIterate2D p lam h k φ f u₀ m) := rfl

/-- Algebraic equivalence between the implicit-in-central-node NSFD equation (`\eqref{E2.1}`)
and the explicit 2D NSFD update formula (`\eqref{E2.3}`) whenever $u_{ij}^m > 0$,
$h > 0$, and $\phi(k) > 0$. -/
theorem nsfdImplicitResidual2D_eq_zero_iff {Nx Ny : ℕ} {p lam h k : ℝ}
    {φ f : ℝ → ℝ} {u uNext : Grid2D Nx Ny} (pt : Fin (Nx + 1) × Fin (Ny + 1))
    (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hu : 0 < u pt) :
    nsfdImplicitResidual2D p lam h k φ f u uNext pt = 0 ↔
      uNext pt = nsfdStep2D p lam h k φ f u pt := by
  rcases pt with ⟨i, j⟩
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hφ0 : φ k ≠ 0 := hφ.ne'
  have hu0 : u (i, j) ≠ 0 := hu.ne'
  have hq_nonneg : 0 ≤ φ k * negPart f (u (i, j)) / u (i, j) :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) hu.le
  have hc0_nonneg : 0 ≤ phiPNode p h u i j := phiPNode_nonneg p h u i j
  have hden_pos : 0 < 1 + φ k * negPart f (u (i, j)) / u (i, j) +
      4 * lam * (φ k / h ^ 2) * phiPNode p h u i j := by
    have : 0 ≤ 4 * lam * (φ k / h ^ 2) * phiPNode p h u i j := by positivity
    linarith
  have hden0 : 1 + φ k * negPart f (u (i, j)) / u (i, j) +
      4 * lam * (φ k / h ^ 2) * phiPNode p h u i j ≠ 0 := hden_pos.ne'
  simp only [nsfdImplicitResidual2D, skewPLaplacian2D, nsfdStep2D_apply]
  constructor
  · intro hres
    have hmul : φ k * h ^ 2 * u (i, j) * ((uNext (i, j) - u (i, j)) / φ k -
        (lam * ((evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
          evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) -
          4 * uNext (i, j) * phiPNode p h u i j +
          evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
          evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) / h ^ 2) +
          posPart f (u (i, j)) - negPart f (u (i, j)) * (uNext (i, j) / u (i, j)))) = 0 := by
      rw [hres, mul_zero]
    rw [eq_div_iff hden0]
    apply mul_left_cancel₀ (mul_ne_zero hh2 hu0)
    field_simp [hφ0, hh2, hu0] at hmul ⊢
    linarith
  · intro hstep
    have hmul := (eq_div_iff hden0).mp hstep
    apply mul_left_cancel₀ (mul_ne_zero hφ0 (mul_ne_zero hh2 hu0))
    field_simp [hφ0, hh2, hu0] at hmul ⊢
    linarith

/-! ### One-Dimensional NSFD Scheme (`\eqref{E2.4}`, Remark `\ref{R2}`) -/

/-- Centered 1D difference quotient $D_{h,x}^0 u_i = (u_{i+1} - u_{i-1}) / (2h)$. -/
noncomputable def diff1D0 {Nx : ℕ} (h : ℝ) (u : Grid1D Nx) (mx : ℤ) : ℝ :=
  (evalGhost1D u (mx + 1) - evalGhost1D u (mx - 1)) / (2 * h)

/-- Nodal 1D diffusion weight $\Phi_{p,,i} = \Phi_p(|D_{h,x}^0 u_i|)$. -/
noncomputable def phiPNode1D {Nx : ℕ} (p h : ℝ) (u : Grid1D Nx) (mx : ℤ) : ℝ :=
  phiP p |diff1D0 h u mx|

lemma phiPNode1D_nonneg {Nx : ℕ} (p h : ℝ) (u : Grid1D Nx) (mx : ℤ) :
    0 ≤ phiPNode1D p h u mx :=
  phiP_nonneg p (abs_nonneg _)

/-- Explicit 1D NSFD update (`\eqref{E2.4}`, Remark `\ref{R2}`). -/
noncomputable def nsfdStep1D {Nx : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u : Grid1D Nx) : Grid1D Nx := fun i ↦
  let mx : ℤ := i
  let rPhi := φ k / h ^ 2
  let c0 := phiPNode1D p h u mx
  let cxp := phiPNode1D p h u (mx + 1)
  let cxm := phiPNode1D p h u (mx - 1)
  let qMinus := φ k * negPart f (u i) / u i
  let num := u i +
    lam * rPhi * (evalGhost1D u (mx + 1) * cxp + evalGhost1D u (mx - 1) * cxm) +
    φ k * posPart f (u i)
  let den := 1 + qMinus + 2 * lam * rPhi * c0
  num / den

lemma nsfdStep1D_apply {Nx : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u : Grid1D Nx) (i : Fin (Nx + 1)) :
    nsfdStep1D p lam h k φ f u i =
      (u i +
        lam * (φ k / h ^ 2) *
          (evalGhost1D u ((i : ℤ) + 1) * phiPNode1D p h u ((i : ℤ) + 1) +
           evalGhost1D u ((i : ℤ) - 1) * phiPNode1D p h u ((i : ℤ) - 1)) +
        φ k * posPart f (u i)) /
      (1 + φ k * negPart f (u i) / u i +
        2 * lam * (φ k / h ^ 2) * phiPNode1D p h u i) := rfl

/-- Multi-step time iteration of the 1D NSFD scheme starting from initial grid state `u₀`. -/
noncomputable def nsfdIterate1D {Nx : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u₀ : Grid1D Nx) : ℕ → Grid1D Nx
  | 0 => u₀
  | m + 1 => nsfdStep1D p lam h k φ f (nsfdIterate1D p lam h k φ f u₀ m)

@[simp]
lemma nsfdIterate1D_zero {Nx : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u₀ : Grid1D Nx) :
    nsfdIterate1D p lam h k φ f u₀ 0 = u₀ := rfl

@[simp]
lemma nsfdIterate1D_succ {Nx : ℕ} (p lam h k : ℝ)
    (φ f : ℝ → ℝ) (u₀ : Grid1D Nx) (m : ℕ) :
    nsfdIterate1D p lam h k φ f u₀ (m + 1) =
      nsfdStep1D p lam h k φ f (nsfdIterate1D p lam h k φ f u₀ m) := rfl

end Papers.arxiv_2607_00489
