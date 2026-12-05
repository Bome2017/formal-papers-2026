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

public import Papers.arxiv_2607_00489.Scheme
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qualitative Properties of the NSFD Scheme: Positivity, Equilibria, and $\ell^\infty$ Bounds

This module formalizes the qualitative stability theorems from Section 3 of Zinihi, Ehrhardt,
and Sidi Ammi (`arXiv:2607.00489v1`):

1. **Unconditional Positivity Preservation**:
   if $u_{ij}^m > 0$ at every grid point, then $u_{ij}^{m+1} > 0$ at every grid point for
   arbitrary step sizes $h, k > 0$ (`nsfdStep2D_pos`, `nsfdIterate2D_pos`, and 1D counterparts
   `nsfdStep1D_pos`, `nsfdIterate1D_pos`).
2. **Exact Constant Equilibrium Preservation**:
   if $u^* > 0$ satisfies $f(u^*) = 0$ and $u_{ij}^m = u^*$ everywhere, then $u_{ij}^{m+1} = u^*$
   everywhere, including boundary and corner nodes under homogeneous Neumann reflection
   (`nsfdStep2D_const_eq`, `nsfdIterate2D_const_eq`, `nsfdStep1D_const_eq`).
3. **A Priori Discrete $\ell^\infty$ Boundedness**:
   under the one-sided growth condition $f(s) \le L s$ for $s \ge 0$ ($L > 0$), the discrete
   $\ell^\infty$ norm $U^m = \max_{i,j} u_{ij}^m$ satisfies the one-step recurrence
   $U^{m+1} \le C^m U^m$ with $C^m = 1 + 4\lambda r_\phi \Phi_{\max}^m + L\phi(k)$
   (`gridMax2D_nsfdStep2D_le`), the inductive product bound (`gridMax2D_nsfdIterate2D_le_prod`),
   and the uniform finite-horizon bound $U^m \le C^m U^0 \le C^{\lfloor T/k \rfloor} U^0$ on
   $[0, T]$ (`gridMax2D_nsfdIterate2D_le_pow`), together with a global geometric bound when $p = 2$
   and 1D boundedness (`gridMax1D_nsfdIterate1D_le_pow`).

## Main declarations

- `Papers.arxiv_2607_00489.nsfdStep2D_pos`, `Papers.arxiv_2607_00489.nsfdIterate2D_pos`:
  unconditional positivity preservation in 2D.
- `Papers.arxiv_2607_00489.nsfdStep2D_const_eq`,
  `Papers.arxiv_2607_00489.nsfdIterate2D_const_eq`: exact preservation of constant equilibria.
- `Papers.arxiv_2607_00489.gridMax2D`, `Papers.arxiv_2607_00489.phiPMax2D`: discrete
  $\ell^\infty$ grid maxima $U^m$ and $\Phi_{\max}^m$.
- `Papers.arxiv_2607_00489.gridMax2D_nsfdStep2D_le`,
  `Papers.arxiv_2607_00489.gridMax2D_nsfdIterate2D_le_prod`,
  `Papers.arxiv_2607_00489.gridMax2D_nsfdIterate2D_le_pow`: discrete $\ell^\infty$ bounds.

## Source correspondence

- Theorem 1: `nsfdStep2D_pos`, `nsfdIterate2D_pos`, `nsfdStep1D_pos`, `nsfdIterate1D_pos`.
- Theorem 2: `nsfdStep2D_const_eq`, `nsfdIterate2D_const_eq`, `nsfdStep1D_const_eq`,
  `nsfdIterate1D_const_eq`.
- Theorem 3, Equation (8), Remark 2: `gridMax2D`, `phiPMax2D`, `gridMax2D_nsfdStep2D_le`,
  `gridMax2D_nsfdIterate2D_le_prod`, `gridMax2D_nsfdIterate2D_le_pow`,
  `gridMax2D_nsfdIterate2D_le_pow_of_p_eq_two`, `gridMax1D_nsfdStep1D_le`,
  `gridMax1D_nsfdIterate1D_le_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2607_00489

/-! ### Theorem 1: Unconditional Positivity Preservation (`\label{T1}`) -/

private lemma evalGhost2D_pos {Nx Ny : ℕ} {u : Grid2D Nx Ny}
    (hu : ∀ pt, 0 < u pt) (mx my : ℤ) : 0 < evalGhost2D u mx my :=
  hu (reflectIdx Nx mx, reflectIdx Ny my)

private lemma evalGhost1D_pos {Nx : ℕ} {u : Grid1D Nx}
    (hu : ∀ i, 0 < u i) (mx : ℤ) : 0 < evalGhost1D u mx :=
  hu (reflectIdx Nx mx)

/-- **Theorem 1 (`\label{T1}`)**: Single-step unconditional positivity preservation for the 2D
NSFD scheme (`\eqref{E2.3}`). If $u_{ij}^m > 0$ at every grid point $(i,j)$, then
$u_{ij}^{m+1} > 0$ at every grid point $(i,j)$ for any $p$, $\lambda > 0$, $h > 0$, and $k > 0$
with $\phi(k) > 0$. -/
theorem nsfdStep2D_pos {Nx Ny : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {u : Grid2D Nx Ny} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (hu : ∀ pt, 0 < u pt) (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    0 < nsfdStep2D p lam h k φ f u pt := by
  rcases pt with ⟨i, j⟩
  rw [nsfdStep2D_apply]
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have huij : 0 < u (i, j) := hu (i, j)
  have hxp : 0 ≤ evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j :=
    mul_nonneg (evalGhost2D_pos hu _ _).le (phiPNode_nonneg _ _ _ _ _)
  have hxm : 0 ≤ evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j :=
    mul_nonneg (evalGhost2D_pos hu _ _).le (phiPNode_nonneg _ _ _ _ _)
  have hyp : 0 ≤ evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) :=
    mul_nonneg (evalGhost2D_pos hu _ _).le (phiPNode_nonneg _ _ _ _ _)
  have hym : 0 ≤ evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1) :=
    mul_nonneg (evalGhost2D_pos hu _ _).le (phiPNode_nonneg _ _ _ _ _)
  have hpos_f : 0 ≤ φ k * posPart f (u (i, j)) :=
    mul_nonneg hφ.le (posPart_nonneg f _)
  have hnum : 0 < u (i, j) +
      lam * (φ k / h ^ 2) *
        (evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
         evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
         evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) +
         evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) +
      φ k * posPart f (u (i, j)) := by
    have hdiff_nonneg : 0 ≤ lam * (φ k / h ^ 2) *
        (evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
         evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
         evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) +
         evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) := by
      positivity
    linarith
  have hq : 0 ≤ φ k * negPart f (u (i, j)) / u (i, j) :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) huij.le
  have hc0 : 0 ≤ 4 * lam * (φ k / h ^ 2) * phiPNode p h u i j := by
    have := phiPNode_nonneg p h u i j
    positivity
  have hden : 0 < 1 + φ k * negPart f (u (i, j)) / u (i, j) +
      4 * lam * (φ k / h ^ 2) * phiPNode p h u i j := by
    linarith
  exact div_pos hnum hden

/-- Multi-step positivity preservation (`\label{T1}`): if $u^0 > 0$ on the entire grid, then
$u^m > 0$ at every time level $m \in \mathbb{N}$. -/
theorem nsfdIterate2D_pos {Nx Ny : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {u₀ : Grid2D Nx Ny} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (hu₀ : ∀ pt, 0 < u₀ pt) (m : ℕ) (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    0 < nsfdIterate2D p lam h k φ f u₀ m pt := by
  induction m generalizing pt with
  | zero => exact hu₀ pt
  | succ m ih => exact nsfdStep2D_pos hlam hh hφ ih pt

/-- Single-step positivity preservation for the 1D NSFD scheme
(`\eqref{E2.4}`, Remark `\ref{R2}`). -/
theorem nsfdStep1D_pos {Nx : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {u : Grid1D Nx} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (hu : ∀ i, 0 < u i) (i : Fin (Nx + 1)) :
    0 < nsfdStep1D p lam h k φ f u i := by
  rw [nsfdStep1D_apply]
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have hui : 0 < u i := hu i
  have hxp : 0 ≤ evalGhost1D u ((i : ℤ) + 1) * phiPNode1D p h u ((i : ℤ) + 1) :=
    mul_nonneg (evalGhost1D_pos hu _).le (phiPNode1D_nonneg _ _ _ _)
  have hxm : 0 ≤ evalGhost1D u ((i : ℤ) - 1) * phiPNode1D p h u ((i : ℤ) - 1) :=
    mul_nonneg (evalGhost1D_pos hu _).le (phiPNode1D_nonneg _ _ _ _)
  have hpos_f : 0 ≤ φ k * posPart f (u i) := mul_nonneg hφ.le (posPart_nonneg f _)
  have hnum : 0 < u i +
      lam * (φ k / h ^ 2) *
        (evalGhost1D u ((i : ℤ) + 1) * phiPNode1D p h u ((i : ℤ) + 1) +
         evalGhost1D u ((i : ℤ) - 1) * phiPNode1D p h u ((i : ℤ) - 1)) +
      φ k * posPart f (u i) := by
    have : 0 ≤ lam * (φ k / h ^ 2) *
        (evalGhost1D u ((i : ℤ) + 1) * phiPNode1D p h u ((i : ℤ) + 1) +
         evalGhost1D u ((i : ℤ) - 1) * phiPNode1D p h u ((i : ℤ) - 1)) := by
      positivity
    linarith
  have hq : 0 ≤ φ k * negPart f (u i) / u i :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) hui.le
  have hc0 : 0 ≤ 2 * lam * (φ k / h ^ 2) * phiPNode1D p h u i := by
    have := phiPNode1D_nonneg p h u i
    positivity
  have hden : 0 < 1 + φ k * negPart f (u i) / u i +
      2 * lam * (φ k / h ^ 2) * phiPNode1D p h u i := by
    linarith
  exact div_pos hnum hden

/-- Multi-step positivity preservation for the 1D NSFD scheme (`\eqref{E2.4}`). -/
theorem nsfdIterate1D_pos {Nx : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {u₀ : Grid1D Nx} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (hu₀ : ∀ i, 0 < u₀ i) (m : ℕ) (i : Fin (Nx + 1)) :
    0 < nsfdIterate1D p lam h k φ f u₀ m i := by
  induction m generalizing i with
  | zero => exact hu₀ i
  | succ m ih => exact nsfdStep1D_pos hlam hh hφ ih i

/-! ### Theorem 2: Exact Constant Equilibrium Preservation (`\label{T2}`) -/

private lemma phiPNode_const {Nx Ny : ℕ} (p h uStar : ℝ) (mx my : ℤ) :
    phiPNode p h (fun _ : Fin (Nx + 1) × Fin (Ny + 1) ↦ uStar) mx my = phiP p 0 := by
  change phiP p (Real.sqrt (((uStar - uStar) / (2 * h)) ^ 2 +
    ((uStar - uStar) / (2 * h)) ^ 2)) = phiP p 0
  norm_num

private lemma phiPNode1D_const {Nx : ℕ} (p h uStar : ℝ) (mx : ℤ) :
    phiPNode1D p h (fun _ : Fin (Nx + 1) ↦ uStar) mx = phiP p 0 := by
  change phiP p |(uStar - uStar) / (2 * h)| = phiP p 0
  norm_num

/-- **Theorem 2 (`\label{T2}`)**: Exact preservation of constant equilibria by the 2D NSFD
scheme (`\eqref{E2.3}`). If $u^* > 0$ satisfies $f(u^*) = 0$ and $u_{ij}^m = u^*$ for all
$(i,j)$, then $u_{ij}^{m+1} = u^*$ for all $(i,j)$. -/
theorem nsfdStep2D_const_eq {Nx Ny : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {uStar : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (huStar : 0 < uStar) (heq : f uStar = 0)
    (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    nsfdStep2D p lam h k φ f (fun _ ↦ uStar) pt = uStar := by
  rcases pt with ⟨i, j⟩
  rw [nsfdStep2D_apply]
  have hghost : ∀ mx my : ℤ,
      evalGhost2D (fun _ : Fin (Nx + 1) × Fin (Ny + 1) ↦ uStar) mx my = uStar := fun _ _ ↦ rfl
  simp only [hghost, phiPNode_const]
  have hpos_neg : posPart f uStar = negPart f uStar := posPart_eq_negPart_of_eq_zero heq
  rw [hpos_neg]
  have hu0 : uStar ≠ 0 := huStar.ne'
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have hq : 0 ≤ φ k * negPart f uStar / uStar :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) huStar.le
  have hc0 : 0 ≤ 4 * lam * (φ k / h ^ 2) * phiP p 0 := by
    have := phiP_nonneg p le_rfl
    positivity
  have hden0 : 1 + φ k * negPart f uStar / uStar +
      4 * lam * (φ k / h ^ 2) * phiP p 0 ≠ 0 := by
    linarith
  rw [div_eq_iff hden0]
  field_simp [hu0, hh2]
  ring

/-- Multi-step invariance of a constant positive equilibrium $u^*$ (`\label{T2}`). -/
theorem nsfdIterate2D_const_eq {Nx Ny : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {uStar : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (huStar : 0 < uStar) (heq : f uStar = 0) (m : ℕ) :
    nsfdIterate2D p lam h k φ f (fun _ : Fin (Nx + 1) × Fin (Ny + 1) ↦ uStar) m =
      fun _ ↦ uStar := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext pt
    rw [nsfdIterate2D_succ, ih]
    exact nsfdStep2D_const_eq hlam hh hφ huStar heq pt

/-- Exact preservation of the zero equilibrium $u^* = 0$ (`\label{T2}`) when $f(0) = 0$. -/
theorem nsfdStep2D_zero_eq {Nx Ny : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    (heq : f 0 = 0) (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    nsfdStep2D p lam h k φ f (fun _ ↦ 0) pt = 0 := by
  rcases pt with ⟨i, j⟩
  rw [nsfdStep2D_apply]
  have hghost : ∀ mx my : ℤ,
      evalGhost2D (fun _ : Fin (Nx + 1) × Fin (Ny + 1) ↦ (0 : ℝ)) mx my = 0 := fun _ _ ↦ rfl
  have hpos0 : posPart f 0 = 0 := by rw [posPart_def, heq, max_self]
  have hneg0 : negPart f 0 = 0 := by rw [negPart_def, heq, neg_zero, max_self]
  simp only [hghost, hpos0, hneg0, mul_zero, zero_mul, add_zero, zero_div]

/-- Multi-step invariance of the zero equilibrium $u^* = 0$ (`\label{T2}`) when $f(0) = 0$. -/
theorem nsfdIterate2D_zero_eq {Nx Ny : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    (heq : f 0 = 0) (m : ℕ) :
    nsfdIterate2D p lam h k φ f (fun _ : Fin (Nx + 1) × Fin (Ny + 1) ↦ 0) m =
      fun _ ↦ 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext pt
    rw [nsfdIterate2D_succ, ih]
    exact nsfdStep2D_zero_eq heq pt

/-- Exact preservation of constant equilibria for the 1D NSFD scheme (`\eqref{E2.4}`). -/
theorem nsfdStep1D_const_eq {Nx : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {uStar : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (huStar : 0 < uStar) (heq : f uStar = 0) (i : Fin (Nx + 1)) :
    nsfdStep1D p lam h k φ f (fun _ ↦ uStar) i = uStar := by
  rw [nsfdStep1D_apply]
  have hghost : ∀ mx : ℤ, evalGhost1D (fun _ : Fin (Nx + 1) ↦ uStar) mx = uStar := fun _ ↦ rfl
  simp only [hghost, phiPNode1D_const]
  have hpos_neg : posPart f uStar = negPart f uStar := posPart_eq_negPart_of_eq_zero heq
  rw [hpos_neg]
  have hu0 : uStar ≠ 0 := huStar.ne'
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have hq : 0 ≤ φ k * negPart f uStar / uStar :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) huStar.le
  have hc0 : 0 ≤ 2 * lam * (φ k / h ^ 2) * phiP p 0 := by
    have := phiP_nonneg p le_rfl
    positivity
  have hden0 : 1 + φ k * negPart f uStar / uStar +
      2 * lam * (φ k / h ^ 2) * phiP p 0 ≠ 0 := by
    linarith
  rw [div_eq_iff hden0]
  field_simp [hu0, hh2]
  ring

/-- Multi-step invariance of a constant positive equilibrium for the 1D NSFD scheme. -/
theorem nsfdIterate1D_const_eq {Nx : ℕ} {p lam h k : ℝ} {φ f : ℝ → ℝ}
    {uStar : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k)
    (huStar : 0 < uStar) (heq : f uStar = 0) (m : ℕ) :
    nsfdIterate1D p lam h k φ f (fun _ : Fin (Nx + 1) ↦ uStar) m = fun _ ↦ uStar := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext i
    rw [nsfdIterate1D_succ, ih]
    exact nsfdStep1D_const_eq hlam hh hφ huStar heq i

/-! ### Theorem 3: Discrete $\ell^\infty$ Boundedness (`\label{T3}`, `\eqref{E3.1}`) -/

/-- Discrete maximum $U^m = \max_{i,j} u_{ij}^m$ on the finite 2D grid. -/
def gridMax2D {Nx Ny : ℕ} (u : Grid2D Nx Ny) : ℝ := Finset.univ.sup' Finset.univ_nonempty u

lemma le_gridMax2D {Nx Ny : ℕ} (u : Grid2D Nx Ny) (pt : Fin (Nx + 1) × Fin (Ny + 1)) :
    u pt ≤ gridMax2D u :=
  Finset.le_sup' u (Finset.mem_univ pt)

lemma gridMax2D_le {Nx Ny : ℕ} {u : Grid2D Nx Ny} {B : ℝ} (hB : ∀ pt, u pt ≤ B) : gridMax2D u ≤ B :=
  (Finset.sup'_le_iff Finset.univ_nonempty u).mpr fun pt _ ↦ hB pt

lemma gridMax2D_pos {Nx Ny : ℕ} {u : Grid2D Nx Ny} (hu : ∀ pt, 0 < u pt) : 0 < gridMax2D u :=
  lt_of_lt_of_le (hu (0, 0)) (le_gridMax2D u (0, 0))

lemma evalGhost2D_le_gridMax2D {Nx Ny : ℕ} (u : Grid2D Nx Ny) (mx my : ℤ) :
    evalGhost2D u mx my ≤ gridMax2D u :=
  le_gridMax2D u (reflectIdx Nx mx, reflectIdx Ny my)

/-- Stencil coordinate box $\{-1, \dots, N_x + 1\} \times \{-1, \dots, N_y + 1\}$ containing
all interior nodes and immediate ghost neighbors queried by `nsfdStep2D`. -/
def stencilBox2D (Nx Ny : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-1 : ℤ) (Nx + 1) ×ˢ Finset.Icc (-1 : ℤ) (Ny + 1)

lemma stencilBox2D_nonempty (Nx Ny : ℕ) : (stencilBox2D Nx Ny).Nonempty :=
  ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩

lemma mem_stencilBox2D {Nx Ny : ℕ} {q : ℤ × ℤ} :
    q ∈ stencilBox2D Nx Ny ↔
      (-1 ≤ q.1 ∧ q.1 ≤ (Nx : ℤ) + 1) ∧ (-1 ≤ q.2 ∧ q.2 ≤ (Ny : ℤ) + 1) := by
  simp [stencilBox2D, Finset.mem_product, Finset.mem_Icc]

/-- Discrete maximum $\Phi_{\max}^m = \max_{(m_x, m_y)} \Phi_{p,,m_x,m_y}^m$ over the 2D
stencil coordinate box. -/
noncomputable def phiPMax2D {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny) : ℝ :=
  (stencilBox2D Nx Ny).sup' (stencilBox2D_nonempty Nx Ny) (fun q ↦ phiPNode p h u q.1 q.2)

lemma phiPNode_le_phiPMax2D {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny)
    {mx my : ℤ} (hq : (mx, my) ∈ stencilBox2D Nx Ny) :
    phiPNode p h u mx my ≤ phiPMax2D p h u :=
  Finset.le_sup' (fun q : ℤ × ℤ ↦ phiPNode p h u q.1 q.2) hq

lemma phiPNode_interior_le_phiPMax2D {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny)
    (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    phiPNode p h u i j ≤ phiPMax2D p h u :=
  phiPNode_le_phiPMax2D p h u (mem_stencilBox2D.mpr ⟨by omega, by omega⟩)

lemma phiPMax2D_nonneg {Nx Ny : ℕ} (p h : ℝ) (u : Grid2D Nx Ny) :
    0 ≤ phiPMax2D p h u :=
  le_trans (phiPNode_nonneg p h u 0 0) (phiPNode_interior_le_phiPMax2D p h u 0 0)

lemma phiPMax2D_of_p_eq_two {Nx Ny : ℕ} (h : ℝ) (u : Grid2D Nx Ny) :
    phiPMax2D 2 h u = 1 := by
  have h1 : ∀ q : ℤ × ℤ, phiPNode 2 h u q.1 q.2 = 1 := fun _ ↦ phiP_two _
  apply le_antisymm
  · exact (Finset.sup'_le_iff (stencilBox2D_nonempty Nx Ny) _).mpr fun q _ ↦ (h1 q).le
  · exact (h1 (0, 0)).symm.trans_le (phiPNode_interior_le_phiPMax2D 2 h u 0 0)

private lemma four_neighbor_weighted_sum_le {Nx Ny : ℕ} {p h : ℝ} {u : Grid2D Nx Ny}
    (hu : ∀ pt, 0 < u pt) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
      evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
      evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) +
      evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1) ≤
    4 * gridMax2D u * phiPMax2D p h u := by
  have hterm : ∀ mx my : ℤ, (mx, my) ∈ stencilBox2D Nx Ny →
      evalGhost2D u mx my * phiPNode p h u mx my ≤ gridMax2D u * phiPMax2D p h u := by
    intro mx my hq
    exact mul_le_mul (evalGhost2D_le_gridMax2D u mx my) (phiPNode_le_phiPMax2D p h u hq)
      (phiPNode_nonneg p h u mx my) (gridMax2D_pos hu).le
  have h1 := hterm ((i : ℤ) + 1) j (mem_stencilBox2D.mpr ⟨by omega, by omega⟩)
  have h2 := hterm ((i : ℤ) - 1) j (mem_stencilBox2D.mpr ⟨by omega, by omega⟩)
  have h3 := hterm i ((j : ℤ) + 1) (mem_stencilBox2D.mpr ⟨by omega, by omega⟩)
  have h4 := hterm i ((j : ℤ) - 1) (mem_stencilBox2D.mpr ⟨by omega, by omega⟩)
  linarith

/-- One-step discrete $\ell^\infty$ recurrence (`\eqref{E3.1}`):
$U^{m+1} \le (1 + 4\lambda r_\phi \Phi_{\max}^m + L\phi(k))\, U^m$ under $f(s) \le L s$ for
$s \ge 0$ and $u^m > 0$. -/
theorem gridMax2D_nsfdStep2D_le {Nx Ny : ℕ} {p lam h k L : ℝ} {φ f : ℝ → ℝ}
    {u : Grid2D Nx Ny} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L)
    (hf : ∀ s : ℝ, 0 ≤ s → f s ≤ L * s) (hu : ∀ pt, 0 < u pt) :
    gridMax2D (nsfdStep2D p lam h k φ f u) ≤
      (1 + 4 * lam * (φ k / h ^ 2) * phiPMax2D p h u + L * φ k) * gridMax2D u := by
  apply gridMax2D_le
  rintro ⟨i, j⟩
  rw [nsfdStep2D_apply]
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have huij : 0 < u (i, j) := hu (i, j)
  have hq : 0 ≤ φ k * negPart f (u (i, j)) / u (i, j) :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) huij.le
  have hc0 : 0 ≤ 4 * lam * (φ k / h ^ 2) * phiPNode p h u i j := by
    have := phiPNode_nonneg p h u i j
    positivity
  have hden : 1 ≤ 1 + φ k * negPart f (u (i, j)) / u (i, j) +
      4 * lam * (φ k / h ^ 2) * phiPNode p h u i j := by
    linarith
  have h1 := mul_nonneg (evalGhost2D_pos hu ((i : ℤ) + 1) j).le
    (phiPNode_nonneg p h u ((i : ℤ) + 1) j)
  have h2 := mul_nonneg (evalGhost2D_pos hu ((i : ℤ) - 1) j).le
    (phiPNode_nonneg p h u ((i : ℤ) - 1) j)
  have h3 := mul_nonneg (evalGhost2D_pos hu i ((j : ℤ) + 1)).le
    (phiPNode_nonneg p h u i ((j : ℤ) + 1))
  have h4 := mul_nonneg (evalGhost2D_pos hu i ((j : ℤ) - 1)).le
    (phiPNode_nonneg p h u i ((j : ℤ) - 1))
  have hpos_f : 0 ≤ φ k * posPart f (u (i, j)) := mul_nonneg hφ.le (posPart_nonneg f _)
  have hnum_nonneg : 0 ≤ u (i, j) +
      lam * (φ k / h ^ 2) *
        (evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
         evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
         evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) +
         evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) +
      φ k * posPart f (u (i, j)) := by
    positivity
  have hstep1 := div_le_self hnum_nonneg hden
  have hnbr : lam * (φ k / h ^ 2) *
      (evalGhost2D u ((i : ℤ) + 1) j * phiPNode p h u ((i : ℤ) + 1) j +
       evalGhost2D u ((i : ℤ) - 1) j * phiPNode p h u ((i : ℤ) - 1) j +
       evalGhost2D u i ((j : ℤ) + 1) * phiPNode p h u i ((j : ℤ) + 1) +
       evalGhost2D u i ((j : ℤ) - 1) * phiPNode p h u i ((j : ℤ) - 1)) ≤
      lam * (φ k / h ^ 2) * (4 * gridMax2D u * phiPMax2D p h u) :=
    mul_le_mul_of_nonneg_left (four_neighbor_weighted_sum_le hu i j) (by positivity)
  have hf_bound : φ k * posPart f (u (i, j)) ≤ φ k * (L * gridMax2D u) :=
    mul_le_mul_of_nonneg_left
      ((posPart_le_mul_of_le hL.le huij.le (hf _ huij.le)).trans
        (mul_le_mul_of_nonneg_left (le_gridMax2D u (i, j)) hL.le)) hφ.le
  have hu_bound : u (i, j) ≤ gridMax2D u := le_gridMax2D u (i, j)
  linarith [show lam * (φ k / h ^ 2) * (4 * gridMax2D u * phiPMax2D p h u) +
      φ k * (L * gridMax2D u) + gridMax2D u =
      (1 + 4 * lam * (φ k / h ^ 2) * phiPMax2D p h u + L * φ k) * gridMax2D u by ring]

/-- Amplification factor $C^m = 1 + 4\lambda r_\phi \Phi_{\max}^m + L\phi(k)$ in `\eqref{E3.1}`. -/
noncomputable def stepFactor2D {Nx Ny : ℕ} (p lam h k L : ℝ) (φ : ℝ → ℝ)
    (u : Grid2D Nx Ny) : ℝ :=
  1 + 4 * lam * (φ k / h ^ 2) * phiPMax2D p h u + L * φ k

lemma one_le_stepFactor2D {Nx Ny : ℕ} {p lam h k L : ℝ} {φ : ℝ → ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L) (u : Grid2D Nx Ny) :
    1 ≤ stepFactor2D p lam h k L φ u := by
  unfold stepFactor2D
  have h1 : 0 ≤ 4 * lam * (φ k / h ^ 2) * phiPMax2D p h u := by
    have := phiPMax2D_nonneg p h u
    positivity
  have h2 : 0 ≤ L * φ k := by positivity
  linarith

lemma stepFactor2D_pos {Nx Ny : ℕ} {p lam h k L : ℝ} {φ : ℝ → ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L) (u : Grid2D Nx Ny) :
    0 < stepFactor2D p lam h k L φ u :=
  lt_of_lt_of_le zero_lt_one (one_le_stepFactor2D hlam hh hφ hL u)

/-- **Theorem 3 (`\label{T3}`), inductive product bound**:
$U^m \le \bigl(\prod_{\ell=0}^{m-1} C^\ell\bigr) U^0$. -/
theorem gridMax2D_nsfdIterate2D_le_prod {Nx Ny : ℕ} {p lam h k L : ℝ} {φ f : ℝ → ℝ}
    {u₀ : Grid2D Nx Ny} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L)
    (hf : ∀ s : ℝ, 0 ≤ s → f s ≤ L * s) (hu₀ : ∀ pt, 0 < u₀ pt) (m : ℕ) :
    gridMax2D (nsfdIterate2D p lam h k φ f u₀ m) ≤
      (∏ ℓ ∈ Finset.range m,
        stepFactor2D p lam h k L φ (nsfdIterate2D p lam h k φ f u₀ ℓ)) * gridMax2D u₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nsfdIterate2D_succ, Finset.prod_range_succ]
    have hm_pos := nsfdIterate2D_pos (p := p) (f := f) hlam hh hφ hu₀ m
    have hstep := gridMax2D_nsfdStep2D_le (p := p) hlam hh hφ hL hf hm_pos
    have hfac_nonneg := (stepFactor2D_pos (p := p) hlam hh hφ hL
      (nsfdIterate2D p lam h k φ f u₀ m)).le
    calc
      gridMax2D (nsfdStep2D p lam h k φ f (nsfdIterate2D p lam h k φ f u₀ m))
          ≤ stepFactor2D p lam h k L φ (nsfdIterate2D p lam h k φ f u₀ m) *
              gridMax2D (nsfdIterate2D p lam h k φ f u₀ m) := hstep
      _ ≤ stepFactor2D p lam h k L φ (nsfdIterate2D p lam h k φ f u₀ m) *
            ((∏ ℓ ∈ Finset.range m,
              stepFactor2D p lam h k L φ (nsfdIterate2D p lam h k φ f u₀ ℓ)) * gridMax2D u₀) :=
            mul_le_mul_of_nonneg_left ih hfac_nonneg
      _ = ((∏ ℓ ∈ Finset.range m,
            stepFactor2D p lam h k L φ (nsfdIterate2D p lam h k φ f u₀ ℓ)) *
            stepFactor2D p lam h k L φ (nsfdIterate2D p lam h k φ f u₀ m)) * gridMax2D u₀ := by
            ring

/-- Uniform maximum $\Phi_{\max} = \max_{0 \le \ell < M} \Phi_{\max}^\ell$ over a finite
horizon of $M$ time steps. -/
noncomputable def phiPMax2DHorizon {Nx Ny : ℕ} (p lam h k : ℝ) (φ f : ℝ → ℝ)
    (u₀ : Grid2D Nx Ny) (M : ℕ) : ℝ :=
  if hM : 0 < M then
    (Finset.range M).sup' ⟨0, Finset.mem_range.mpr hM⟩
      (fun ℓ ↦ phiPMax2D p h (nsfdIterate2D p lam h k φ f u₀ ℓ))
  else 0

lemma phiPMax2DHorizon_nonneg {Nx Ny : ℕ} (p lam h k : ℝ) (φ f : ℝ → ℝ)
    (u₀ : Grid2D Nx Ny) (M : ℕ) :
    0 ≤ phiPMax2DHorizon p lam h k φ f u₀ M := by
  unfold phiPMax2DHorizon
  split_ifs with hM
  · exact le_trans (phiPMax2D_nonneg p h u₀)
      (Finset.le_sup' (fun ℓ ↦ phiPMax2D p h (nsfdIterate2D p lam h k φ f u₀ ℓ))
        (Finset.mem_range.mpr hM))
  · exact le_rfl

lemma phiPMax2D_le_phiPMax2DHorizon {Nx Ny : ℕ} (p lam h k : ℝ) (φ f : ℝ → ℝ)
    (u₀ : Grid2D Nx Ny) {M ℓ : ℕ} (hℓ : ℓ < M) :
    phiPMax2D p h (nsfdIterate2D p lam h k φ f u₀ ℓ) ≤ phiPMax2DHorizon p lam h k φ f u₀ M := by
  unfold phiPMax2DHorizon
  split_ifs with hM
  · exact Finset.le_sup' (fun j ↦ phiPMax2D p h (nsfdIterate2D p lam h k φ f u₀ j))
      (Finset.mem_range.mpr hℓ)
  · omega

/-- **Theorem 3 (`\label{T3}`), finite-horizon $\ell^\infty$ bound**:
on any finite time horizon $m \le M$ (e.g., $M = \lfloor T/k \rfloor$),
$U^m \le C^m U^0 \le C^M U^0$ where $C = 1 + 4\lambda r_\phi \Phi_{\max} + L\phi(k)$. -/
theorem gridMax2D_nsfdIterate2D_le_pow {Nx Ny : ℕ} {p lam h k L : ℝ} {φ f : ℝ → ℝ}
    {u₀ : Grid2D Nx Ny} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L)
    (hf : ∀ s : ℝ, 0 ≤ s → f s ≤ L * s) (hu₀ : ∀ pt, 0 < u₀ pt)
    {M m : ℕ} (hm : m ≤ M) :
    let C := 1 + 4 * lam * (φ k / h ^ 2) * phiPMax2DHorizon p lam h k φ f u₀ M + L * φ k
    gridMax2D (nsfdIterate2D p lam h k φ f u₀ m) ≤ C ^ m * gridMax2D u₀ ∧
      C ^ m * gridMax2D u₀ ≤ C ^ M * gridMax2D u₀ := by
  dsimp only
  set C := 1 + 4 * lam * (φ k / h ^ 2) * phiPMax2DHorizon p lam h k φ f u₀ M + L * φ k
  have hU0 : 0 ≤ gridMax2D u₀ := (gridMax2D_pos hu₀).le
  have hC1 : 1 ≤ C := by
    have h1 : 0 ≤ 4 * lam * (φ k / h ^ 2) * phiPMax2DHorizon p lam h k φ f u₀ M := by
      have := phiPMax2DHorizon_nonneg p lam h k φ f u₀ M
      positivity
    have h2 : 0 ≤ L * φ k := by positivity
    dsimp [C]
    linarith
  have hiter : ∀ n ≤ M, gridMax2D (nsfdIterate2D p lam h k φ f u₀ n) ≤ C ^ n * gridMax2D u₀ := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [nsfdIterate2D_succ, pow_succ']
      have hnM : n < M := Nat.lt_of_succ_le hn
      have hmul := mul_le_mul_of_nonneg_left
        (phiPMax2D_le_phiPMax2DHorizon p lam h k φ f u₀ hnM)
        (show 0 ≤ 4 * lam * (φ k / h ^ 2) by positivity)
      have hfac_le : 1 + 4 * lam * (φ k / h ^ 2) *
          phiPMax2D p h (nsfdIterate2D p lam h k φ f u₀ n) + L * φ k ≤ C :=
        add_le_add_left (add_le_add_right hmul 1) (L * φ k)
      have hm_pos := nsfdIterate2D_pos (p := p) (f := f) hlam hh hφ hu₀ n
      have hstep := gridMax2D_nsfdStep2D_le (p := p) hlam hh hφ hL hf hm_pos
      calc
        gridMax2D (nsfdStep2D p lam h k φ f (nsfdIterate2D p lam h k φ f u₀ n))
            ≤ (1 + 4 * lam * (φ k / h ^ 2) *
                phiPMax2D p h (nsfdIterate2D p lam h k φ f u₀ n) + L * φ k) *
              gridMax2D (nsfdIterate2D p lam h k φ f u₀ n) := hstep
        _ ≤ C * (C ^ n * gridMax2D u₀) :=
              mul_le_mul hfac_le (ih hnM.le) (gridMax2D_pos hm_pos).le
                (le_trans zero_le_one hC1)
        _ = C * C ^ n * gridMax2D u₀ := (mul_assoc _ _ _).symm
  exact ⟨hiter m hm, mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hm) hU0⟩

/-- Global geometric $\ell^\infty$ bound in the linear diffusion case $p = 2$, where
$\Phi_2 \equiv 1$ (`\label{T3}`, Remark `\ref{R3}`). -/
theorem gridMax2D_nsfdIterate2D_le_pow_of_p_eq_two {Nx Ny : ℕ} {lam h k L : ℝ} {φ f : ℝ → ℝ}
    {u₀ : Grid2D Nx Ny} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L)
    (hf : ∀ s : ℝ, 0 ≤ s → f s ≤ L * s) (hu₀ : ∀ pt, 0 < u₀ pt) (m : ℕ) :
    gridMax2D (nsfdIterate2D 2 lam h k φ f u₀ m) ≤
      (1 + 4 * lam * (φ k / h ^ 2) + L * φ k) ^ m * gridMax2D u₀ := by
  have hbound := gridMax2D_nsfdIterate2D_le_prod (p := 2) hlam hh hφ hL hf hu₀ m
  have hfac : ∀ ℓ : ℕ, stepFactor2D 2 lam h k L φ (nsfdIterate2D 2 lam h k φ f u₀ ℓ) =
      1 + 4 * lam * (φ k / h ^ 2) + L * φ k := fun ℓ ↦ by
    simp [stepFactor2D, phiPMax2D_of_p_eq_two]
  simp only [hfac, Finset.prod_const, Finset.card_range] at hbound
  exact hbound

/-! ### One-Dimensional Discrete $\ell^\infty$ Boundedness (`\label{T3}`, Remark `\ref{R2}`) -/

/-- Discrete maximum $U^m = \max_i u_i^m$ on the finite 1D grid. -/
def gridMax1D {Nx : ℕ} (u : Grid1D Nx) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty u

lemma le_gridMax1D {Nx : ℕ} (u : Grid1D Nx) (i : Fin (Nx + 1)) : u i ≤ gridMax1D u :=
  Finset.le_sup' u (Finset.mem_univ i)

lemma gridMax1D_le {Nx : ℕ} {u : Grid1D Nx} {B : ℝ} (hB : ∀ i, u i ≤ B) : gridMax1D u ≤ B :=
  (Finset.sup'_le_iff Finset.univ_nonempty u).mpr fun i _ ↦ hB i

lemma gridMax1D_pos {Nx : ℕ} {u : Grid1D Nx} (hu : ∀ i, 0 < u i) : 0 < gridMax1D u :=
  lt_of_lt_of_le (hu 0) (le_gridMax1D u 0)

lemma evalGhost1D_le_gridMax1D {Nx : ℕ} (u : Grid1D Nx) (mx : ℤ) :
    evalGhost1D u mx ≤ gridMax1D u :=
  le_gridMax1D u (reflectIdx Nx mx)

/-- 1D stencil coordinate interval $\{-1, \dots, N_x + 1\}$. -/
def stencilBox1D (Nx : ℕ) : Finset ℤ := Finset.Icc (-1 : ℤ) (Nx + 1)

lemma stencilBox1D_nonempty (Nx : ℕ) : (stencilBox1D Nx).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Discrete maximum $\Phi_{\max}^m = \max_{m_x} \Phi_{p,,m_x}^m$ on the 1D stencil interval. -/
noncomputable def phiPMax1D {Nx : ℕ} (p h : ℝ) (u : Grid1D Nx) : ℝ :=
  (stencilBox1D Nx).sup' (stencilBox1D_nonempty Nx) (fun mx ↦ phiPNode1D p h u mx)

lemma phiPNode1D_le_phiPMax1D {Nx : ℕ} (p h : ℝ) (u : Grid1D Nx)
    {mx : ℤ} (hq : mx ∈ stencilBox1D Nx) : phiPNode1D p h u mx ≤ phiPMax1D p h u :=
  Finset.le_sup' (fun m : ℤ ↦ phiPNode1D p h u m) hq

lemma phiPMax1D_nonneg {Nx : ℕ} (p h : ℝ) (u : Grid1D Nx) : 0 ≤ phiPMax1D p h u :=
  le_trans (phiPNode1D_nonneg p h u 0)
    (phiPNode1D_le_phiPMax1D p h u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- One-step discrete $\ell^\infty$ recurrence for the 1D NSFD scheme (`\eqref{E2.4}`). -/
theorem gridMax1D_nsfdStep1D_le {Nx : ℕ} {p lam h k L : ℝ} {φ f : ℝ → ℝ}
    {u : Grid1D Nx} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L)
    (hf : ∀ s : ℝ, 0 ≤ s → f s ≤ L * s) (hu : ∀ i, 0 < u i) :
    gridMax1D (nsfdStep1D p lam h k φ f u) ≤
      (1 + 2 * lam * (φ k / h ^ 2) * phiPMax1D p h u + L * φ k) * gridMax1D u := by
  apply gridMax1D_le
  intro i
  rw [nsfdStep1D_apply]
  have hr : 0 < φ k / h ^ 2 := div_pos hφ (sq_pos_of_pos hh)
  have hui : 0 < u i := hu i
  have hU : 0 < gridMax1D u := gridMax1D_pos hu
  have hq : 0 ≤ φ k * negPart f (u i) / u i :=
    div_nonneg (mul_nonneg hφ.le (negPart_nonneg f _)) hui.le
  have hc0 : 0 ≤ 2 * lam * (φ k / h ^ 2) * phiPNode1D p h u i := by
    have := phiPNode1D_nonneg p h u i
    positivity
  have hden : 1 ≤ 1 + φ k * negPart f (u i) / u i +
      2 * lam * (φ k / h ^ 2) * phiPNode1D p h u i := by
    linarith
  have h1 := mul_nonneg (evalGhost1D_pos hu ((i : ℤ) + 1)).le
    (phiPNode1D_nonneg p h u ((i : ℤ) + 1))
  have h2 := mul_nonneg (evalGhost1D_pos hu ((i : ℤ) - 1)).le
    (phiPNode1D_nonneg p h u ((i : ℤ) - 1))
  have hpos_f : 0 ≤ φ k * posPart f (u i) := mul_nonneg hφ.le (posPart_nonneg f _)
  have hnum_nonneg : 0 ≤ u i +
      lam * (φ k / h ^ 2) *
        (evalGhost1D u ((i : ℤ) + 1) * phiPNode1D p h u ((i : ℤ) + 1) +
         evalGhost1D u ((i : ℤ) - 1) * phiPNode1D p h u ((i : ℤ) - 1)) +
      φ k * posPart f (u i) := by
    positivity
  have hstep1 := div_le_self hnum_nonneg hden
  have hxp := mul_le_mul (evalGhost1D_le_gridMax1D u ((i : ℤ) + 1))
    (phiPNode1D_le_phiPMax1D p h u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (phiPNode1D_nonneg p h u ((i : ℤ) + 1)) hU.le
  have hxm := mul_le_mul (evalGhost1D_le_gridMax1D u ((i : ℤ) - 1))
    (phiPNode1D_le_phiPMax1D p h u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (phiPNode1D_nonneg p h u ((i : ℤ) - 1)) hU.le
  have hnbr : lam * (φ k / h ^ 2) *
      (evalGhost1D u ((i : ℤ) + 1) * phiPNode1D p h u ((i : ℤ) + 1) +
       evalGhost1D u ((i : ℤ) - 1) * phiPNode1D p h u ((i : ℤ) - 1)) ≤
      lam * (φ k / h ^ 2) * (2 * gridMax1D u * phiPMax1D p h u) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hf_bound : φ k * posPart f (u i) ≤ φ k * (L * gridMax1D u) :=
    mul_le_mul_of_nonneg_left
      ((posPart_le_mul_of_le hL.le hui.le (hf _ hui.le)).trans
        (mul_le_mul_of_nonneg_left (le_gridMax1D u i) hL.le)) hφ.le
  have hu_bound : u i ≤ gridMax1D u := le_gridMax1D u i
  linarith [show lam * (φ k / h ^ 2) * (2 * gridMax1D u * phiPMax1D p h u) +
      φ k * (L * gridMax1D u) + gridMax1D u =
      (1 + 2 * lam * (φ k / h ^ 2) * phiPMax1D p h u + L * φ k) * gridMax1D u by ring]

/-- Uniform 1D maximum $\Phi_{\max} = \max_{0 \le \ell < M} \Phi_{\max}^\ell$ over $M$ steps. -/
noncomputable def phiPMax1DHorizon {Nx : ℕ} (p lam h k : ℝ) (φ f : ℝ → ℝ)
    (u₀ : Grid1D Nx) (M : ℕ) : ℝ :=
  if hM : 0 < M then
    (Finset.range M).sup' ⟨0, Finset.mem_range.mpr hM⟩
      (fun ℓ ↦ phiPMax1D p h (nsfdIterate1D p lam h k φ f u₀ ℓ))
  else 0

/-- Finite-horizon discrete $\ell^\infty$ boundedness for the 1D NSFD scheme (`\eqref{E2.4}`). -/
theorem gridMax1D_nsfdIterate1D_le_pow {Nx : ℕ} {p lam h k L : ℝ} {φ f : ℝ → ℝ}
    {u₀ : Grid1D Nx} (hlam : 0 < lam) (hh : 0 < h) (hφ : 0 < φ k) (hL : 0 < L)
    (hf : ∀ s : ℝ, 0 ≤ s → f s ≤ L * s) (hu₀ : ∀ i, 0 < u₀ i)
    {M m : ℕ} (hm : m ≤ M) :
    let C := 1 + 2 * lam * (φ k / h ^ 2) * phiPMax1DHorizon p lam h k φ f u₀ M + L * φ k
    gridMax1D (nsfdIterate1D p lam h k φ f u₀ m) ≤ C ^ m * gridMax1D u₀ ∧
      C ^ m * gridMax1D u₀ ≤ C ^ M * gridMax1D u₀ := by
  dsimp only
  set C := 1 + 2 * lam * (φ k / h ^ 2) * phiPMax1DHorizon p lam h k φ f u₀ M + L * φ k
  have hU0 : 0 ≤ gridMax1D u₀ := (gridMax1D_pos hu₀).le
  have hPhiM_nonneg : 0 ≤ phiPMax1DHorizon p lam h k φ f u₀ M := by
    unfold phiPMax1DHorizon
    split_ifs with hM
    · exact le_trans (phiPMax1D_nonneg p h u₀)
        (Finset.le_sup' (fun ℓ ↦ phiPMax1D p h (nsfdIterate1D p lam h k φ f u₀ ℓ))
          (Finset.mem_range.mpr hM))
    · exact le_rfl
  have hC1 : 1 ≤ C := by
    have h1 : 0 ≤ 2 * lam * (φ k / h ^ 2) * phiPMax1DHorizon p lam h k φ f u₀ M := by positivity
    have h2 : 0 ≤ L * φ k := by positivity
    dsimp [C]
    linarith
  have hiter : ∀ n ≤ M, gridMax1D (nsfdIterate1D p lam h k φ f u₀ n) ≤ C ^ n * gridMax1D u₀ := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [nsfdIterate1D_succ, pow_succ']
      have hnM : n < M := Nat.lt_of_succ_le hn
      have hphi_le : phiPMax1D p h (nsfdIterate1D p lam h k φ f u₀ n) ≤
          phiPMax1DHorizon p lam h k φ f u₀ M := by
        unfold phiPMax1DHorizon
        split_ifs with hM
        · exact Finset.le_sup' (fun ℓ ↦ phiPMax1D p h (nsfdIterate1D p lam h k φ f u₀ ℓ))
            (Finset.mem_range.mpr hnM)
        · omega
      have hfac_le : 1 + 2 * lam * (φ k / h ^ 2) *
          phiPMax1D p h (nsfdIterate1D p lam h k φ f u₀ n) + L * φ k ≤ C :=
        add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hphi_le
          (show 0 ≤ 2 * lam * (φ k / h ^ 2) by positivity)) 1) (L * φ k)
      have hm_pos := nsfdIterate1D_pos (p := p) (f := f) hlam hh hφ hu₀ n
      have hstep := gridMax1D_nsfdStep1D_le (p := p) hlam hh hφ hL hf hm_pos
      calc
        gridMax1D (nsfdStep1D p lam h k φ f (nsfdIterate1D p lam h k φ f u₀ n))
            ≤ (1 + 2 * lam * (φ k / h ^ 2) *
                phiPMax1D p h (nsfdIterate1D p lam h k φ f u₀ n) + L * φ k) *
              gridMax1D (nsfdIterate1D p lam h k φ f u₀ n) := hstep
        _ ≤ C * (C ^ n * gridMax1D u₀) :=
              mul_le_mul hfac_le (ih hnM.le) (gridMax1D_pos hm_pos).le (zero_le_one.trans hC1)
        _ = C * C ^ n * gridMax1D u₀ := (mul_assoc _ _ _).symm
  exact ⟨hiter m hm, mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hm) hU0⟩

end Papers.arxiv_2607_00489
