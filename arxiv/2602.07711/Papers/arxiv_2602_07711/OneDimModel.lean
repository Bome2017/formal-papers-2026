module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Gryazin, Ron Gonzales, Xiaoye Sherry
   Li, "High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and
   Eigenvector-Based Preconditioning", arXiv:2602.07711, https://arxiv.org/abs/2602.07711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Compact Helmholtz Model Problem and GMRES Convergence Estimates

This module formalizes Section 3.1 of `arXiv:2602.07711` under standard Lean axioms:
- The $2r$-th order compact finite-difference discretization $A = \Lambda - 2 d_r I$ and
  second-order preconditioner $A_p = \Lambda - 2(1 - \tau^2 / 2) I$ for the 1D Dirichlet Helmholtz
  equation.
- Exact orthonormal discrete sine eigenbasis $V$ of $\Lambda$, proving $V \in U(N)$,
  $\kappa_2(V) = 1$, and exact eigenvalues of $\Lambda$, $A$, $A_p$, and $A A_p^{-1}$.
- Definition of an $m$-th order preconditioned system and the general GMRES residual convergence
  bound $\|r_n\|_2 \le \kappa_2(V) (M h^m)^n \|r_0\|_2$.
- Proof that for any even order $2r$ ($r \ge 2$), the second-order preconditioner yields a
  second-order preconditioned system with explicit grid-independent contraction bound.

## Main declarations

- `dirichletTridiag`, `compactCoeff`, `compactHelmholtzMat`, `helmholtzPrecondMat`, `compactRhs1D`
- `discreteSineMatrix`, `discreteSineMatrix_conjTranspose_mul_self`,
  `discreteSineMatrix_mul_conjTranspose_self`, `l2CondNumber_discreteSineMatrix`,
  `dirichletTridiag_mul_discreteSineMatrix`
- `IsOrderPreconditionedSystem`, `gmres_convergence_of_order_preconditioned`
- `oneDim_compact_second_order_preconditioned`, `oneDim_compact_gmres_convergence`

## Source correspondence

- `LinAlgebra_2025_Revised_UNmarked.tex`:
  - Eqs.--: `dirichletTridiag`, `compactCoeff`,
    `compactHelmholtzMat`, `helmholtzPrecondMat`, `compactRhs1D`.
  - Definition: `IsOrderPreconditionedSystem`.
  - Theorem: `gmres_convergence_of_order_preconditioned`.
  - Theorem and Eq.: `discreteSineMatrix`,
    `oneDim_compact_second_order_preconditioned`, `oneDim_compact_gmres_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07711

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-- The $N \times N$ symmetric tridiagonal matrix $\Lambda$ with zeros on the diagonal and ones on
the first sub- and super-diagonals. -/
def dirichletTridiag (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0

@[simp] theorem dirichletTridiag_apply (N : ℕ) (i j : Fin N) :
    dirichletTridiag N i j =
      if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  simp [dirichletTridiag]

/-- Relation $\Lambda = 2 I_N - T_N$ between `dirichletTridiag` and `Matrix.poissonTridiag`. -/
theorem dirichletTridiag_eq_two_sub_poissonTridiag (N : ℕ) :
    dirichletTridiag N =
      (2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (Matrix.poissonTridiag N).map Complex.ofReal := by
  ext i j
  simp only [dirichletTridiag, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, Matrix.poissonTridiag_apply, smul_eq_mul]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hfin : i = j := Fin.ext hij
    have hnot : ¬ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
    simp [hfin]
  · have hfin : i ≠ j := fun h ↦ hij (congr_arg Fin.val h)
    by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    · simp [hij, hfin, hadj]
    · simp [hij, hfin, hadj]

/-- Compact finite-difference diagonal coefficient
$d_r = \sum_{j=0}^{r} (-1)^j \tau^{2j} / (2j)!$ for order $2r$. -/
def compactCoeff (r : ℕ) (τ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℂ) ^ j * τ ^ (2 * j) / ((2 * j).factorial : ℂ)

/-- Second-order specialization $d_1 = 1 - \tau^2 / 2$. -/
theorem compactCoeff_one (τ : ℂ) : compactCoeff 1 τ = 1 - τ ^ 2 / 2 := by
  simp [compactCoeff, Finset.sum_range_succ]
  ring

/-- Fourth-order specialization $d_2 = 1 - \tau^2 / 2 + \tau^4 / 24$. -/
theorem compactCoeff_two (τ : ℂ) : compactCoeff 2 τ = 1 - τ ^ 2 / 2 + τ ^ 4 / 24 := by
  simp [compactCoeff, Finset.sum_range_succ]
  norm_num
  ring

/-- The $N \times N$ compact finite-difference Helmholtz matrix $A = \Lambda - 2 d_r I_N$ of even
order $2r$. -/
def compactHelmholtzMat (N r : ℕ) (τ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  dirichletTridiag N - (2 * compactCoeff r τ) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- The $N \times N$ second-order central-difference preconditioning matrix
$A_p = \Lambda - 2 (1 - \tau^2 / 2) I_N$. -/
def helmholtzPrecondMat (N : ℕ) (τ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  dirichletTridiag N - (2 * (1 - τ ^ 2 / 2)) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Identification $A_p = A|_{r=1}$. -/
theorem helmholtzPrecondMat_eq_compactHelmholtzMat_one (N : ℕ) (τ : ℂ) :
    helmholtzPrecondMat N τ = compactHelmholtzMat N 1 τ := by
  rw [helmholtzPrecondMat, compactHelmholtzMat, compactCoeff_one]

/-- Modified right-hand side $F_{r,i}$ of the 1D $2r$-th order compact scheme. -/
def compactRhs1D (r : ℕ) (h : ℝ) (τ : ℂ) (fDeriv : ℕ → ℂ) : ℂ :=
  2 * (h : ℂ) ^ 2 * ∑ j ∈ Finset.range r,
    fDeriv (2 * j) * (h : ℂ) ^ (2 * j) *
      ∑ l ∈ Finset.range (r - j),
        (-1 : ℂ) ^ l * τ ^ (2 * l) / ((2 * (l + j + 1)).factorial : ℂ)

/-- Fourth-order ($r = 2$) specialization $F_{2,i} = h^2 (1 - \tau^2 / 12) f_i +
\frac{h^4}{12} f_i''$. -/
theorem compactRhs1D_two (h : ℝ) (τ : ℂ) (fDeriv : ℕ → ℂ) :
    compactRhs1D 2 h τ fDeriv =
      (h : ℂ) ^ 2 * (1 - τ ^ 2 / 12) * fDeriv 0 + ((h : ℂ) ^ 4 / 12) * fDeriv 2 := by
  simp [compactRhs1D, Finset.sum_range_succ]
  norm_num
  ring

/-- Orthonormal discrete sine eigenvector matrix $V \in \mathbb{C}^{N \times N}$ with entries
$V_{l,i} = \sqrt{\frac{2}{N+1}} \sin\left(\frac{\pi (i+1)(l+1)}{N+1}\right)$. -/
def discreteSineMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun l i ↦
    ((Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i l : ℝ) : ℂ)

private lemma sum_cos_two_mul_discreteSine_angle (N : ℕ) (i : Fin N) :
    (∑ l : Fin N, Real.cos (2 * (((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))) =
      -1 := by
  let θ : ℝ := 2 * ((i.1 + 1 : ℝ) * Real.pi / ((N : ℝ) + 1))
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨m, hm⟩
    have him : θ = (m : ℝ) * (2 * Real.pi) := by
      have him0 := congr_arg Complex.im hm
      simpa using him0
    have hpos : 0 < θ := by dsimp [θ]; positivity
    have hlt : θ < 2 * Real.pi := by
      dsimp [θ]
      rw [mul_lt_mul_iff_right₀ two_pos, div_lt_iff₀ (by positivity)]
      have hi1 : (i.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
      nlinarith [Real.pi_pos]
    have hm_pos : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have hm_lt : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hm_int_pos : (0 : ℤ) < m := by exact_mod_cast hm_pos
    have hm_int_lt : m < (1 : ℤ) := by exact_mod_cast hm_lt
    omega
  have hz_pow : z ^ (N + 1) = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨((i.1 + 1 : ℕ) : ℤ), ?_⟩
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have hangle : ((N : ℝ) + 1) * θ = ((i.1 : ℝ) + 1) * (2 * Real.pi) := by
      dsimp [θ]
      field_simp
    apply Complex.ext
    · simp
    · simp [hangle]
  have hgeom : (∑ r ∈ Finset.range (N + 1), z ^ r) = 0 := by
    have hmul := geom_sum_mul z (N + 1)
    rw [hz_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz_ne)
  rw [Finset.sum_range_succ'] at hgeom
  simp only [pow_zero] at hgeom
  have hsum_fin : (∑ l : Fin N, z ^ (l.1 + 1)) = -1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ z ^ (l + 1))] at hgeom
    exact eq_neg_of_add_eq_zero_left hgeom
  have hre := congr_arg Complex.re hsum_fin
  rw [Complex.re_sum] at hre
  have hterm : ∀ l : Fin N,
      (z ^ (l.1 + 1)).re =
        Real.cos (2 * (((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) := by
    intro l
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : ((l.1 + 1 : ℕ) : ℝ) * θ =
        2 * (((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) := by
      dsimp [θ]
      push_cast
      ring
    have hexp : ((l.1 + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
        (((2 * (((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) *
          Complex.I := by
      rw [← harg]
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hterm] at hre
  simpa using hre

private lemma dotProduct_discreteSineMode_self (N : ℕ) (i : Fin N) :
    dotProduct (Matrix.discreteSineMode N i) (Matrix.discreteSineMode N i) =
      ((N : ℝ) + 1) / 2 := by
  simp only [dotProduct, Matrix.discreteSineMode_apply]
  have hsq : ∀ l : Fin N,
      Real.sin ((((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) *
          Real.sin ((((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) =
        (1 - Real.cos (2 * (((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))) / 2 := by
    intro l
    have h2 :
        2 * (((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) =
          2 * ((((l.1 + 1) * (i.1 + 1) : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    ring
  simp_rw [hsq, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_cos_two_mul_discreteSine_angle]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private lemma dotProduct_discreteSineMode_of_ne (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    dotProduct (Matrix.discreteSineMode N i) (Matrix.discreteSineMode N j) = 0 := by
  let μi : ℝ := 4 * Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2
  let μj : ℝ := 4 * Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2
  have hsym := (Matrix.isSymm_poissonTridiag N).dotProduct_mulVec_comm
    (x := Matrix.discreteSineMode N i) (y := Matrix.discreteSineMode N j)
  rw [Matrix.mulVec_poissonTridiag_discreteSineMode, Matrix.mulVec_poissonTridiag_discreteSineMode,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (Matrix.discreteSineMode N j)] at hsym
  have hsub : (μj - μi) * dotProduct (Matrix.discreteSineMode N i) (Matrix.discreteSineMode N j) =
      0 := by
    dsimp [μi, μj]; linarith
  rcases mul_eq_zero.mp hsub with hμ | hdot
  · exfalso
    apply hij
    have hang : ∀ k : Fin N, 0 < ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) ∧
        ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) < Real.pi / 2 := fun k ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hk : (k.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
      nlinarith [Real.pi_pos]
    have hsi_pos := Real.sin_pos_of_pos_of_lt_pi (hang i).1 (by linarith [(hang i).2, Real.pi_pos])
    have hsj_pos := Real.sin_pos_of_pos_of_lt_pi (hang j).1 (by linarith [(hang j).2, Real.pi_pos])
    have hsin_sq_eq : Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 =
        Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 := by
      dsimp [μi, μj] at hμ; linarith
    have hang_eq := Real.injOn_sin ⟨by linarith [(hang i).1, Real.pi_pos], (hang i).2.le⟩
      ⟨by linarith [(hang j).1, Real.pi_pos], (hang j).2.le⟩ (by nlinarith)
    have hnum := (div_left_inj₀ (by positivity : (2 : ℝ) * ((N : ℝ) + 1) ≠ 0)).mp hang_eq
    ext
    exact_mod_cast add_right_cancel (mul_right_cancel₀ Real.pi_ne_zero hnum)
  · exact hdot

/-- Orthonormality of the columns of `discreteSineMatrix N`: $V^* V = I_N$. -/
theorem discreteSineMatrix_conjTranspose_mul_self (N : ℕ) :
    (discreteSineMatrix N)ᴴ * discreteSineMatrix N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, discreteSineMatrix, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  have hreal :
      (∑ l : Fin N,
        (Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i l) *
          (Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N j l)) =
        (2 / ((N : ℝ) + 1)) *
          dotProduct (Matrix.discreteSineMode N i) (Matrix.discreteSineMode N j) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsq : Real.sqrt (2 / ((N : ℝ) + 1)) * Real.sqrt (2 / ((N : ℝ) + 1)) =
        2 / ((N : ℝ) + 1) :=
      Real.mul_self_sqrt (by positivity)
    calc
      Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i l *
          (Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N j l)
        = (Real.sqrt (2 / ((N : ℝ) + 1)) * Real.sqrt (2 / ((N : ℝ) + 1))) *
            (Matrix.discreteSineMode N i l * Matrix.discreteSineMode N j l) := by ring
      _ = 2 / ((N : ℝ) + 1) *
            (Matrix.discreteSineMode N i l * Matrix.discreteSineMode N j l) := by rw [hsq]
  have hsum :
      (∑ l : Fin N,
        ((Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i l : ℝ) : ℂ) *
          ((Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N j l : ℝ) : ℂ)) =
        (((2 / ((N : ℝ) + 1)) *
          dotProduct (Matrix.discreteSineMode N i) (Matrix.discreteSineMode N j) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    rw [dotProduct_discreteSineMode_self]
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (2 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) / 2) = 1 := by field_simp
    simp [h1]
  · rw [dotProduct_discreteSineMode_of_ne N hij]
    simp [hij]

/-- Unitarity of `discreteSineMatrix N` on the right: $V V^* = I_N$. -/
theorem discreteSineMatrix_mul_conjTranspose_self (N : ℕ) :
    discreteSineMatrix N * (discreteSineMatrix N)ᴴ = 1 :=
  mul_eq_one_comm.mp (discreteSineMatrix_conjTranspose_mul_self N)

/-- `discreteSineMatrix N` belongs to the unitary group $U(N)$. -/
theorem discreteSineMatrix_mem_unitaryGroup (N : ℕ) :
    discreteSineMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨discreteSineMatrix_conjTranspose_mul_self N, discreteSineMatrix_mul_conjTranspose_self N⟩

/-- Invertibility of `discreteSineMatrix N`. -/
theorem isUnit_discreteSineMatrix (N : ℕ) : IsUnit (discreteSineMatrix N) :=
  ⟨⟨discreteSineMatrix N, (discreteSineMatrix N)ᴴ,
      discreteSineMatrix_mul_conjTranspose_self N,
      discreteSineMatrix_conjTranspose_mul_self N⟩, rfl⟩

/-- Symmetry of `discreteSineMatrix N` under conjugate transpose: $V^* = V$. -/
theorem discreteSineMatrix_conjTranspose (N : ℕ) :
    (discreteSineMatrix N)ᴴ = discreteSineMatrix N := by
  ext l i
  simp only [discreteSineMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.discreteSineMode_apply]
  congr 2
  ring

/-- Involution property `V⁻¹ = V` of the real-symmetric orthogonal discrete sine matrix. -/
theorem discreteSineMatrix_inv_eq_self (N : ℕ) :
    (discreteSineMatrix N)⁻¹ = discreteSineMatrix N := by
  rw [Matrix.inv_eq_right_inv (discreteSineMatrix_mul_conjTranspose_self N),
    discreteSineMatrix_conjTranspose]

/-- When $1 \le N$, `discreteSineMatrix N` has unit $\ell^2$ operator norm and unit condition
number $\kappa_2(V) = 1$. -/
theorem l2CondNumber_discreteSineMatrix {N : ℕ} (hN : 1 ≤ N) :
    ‖discreteSineMatrix N‖ = 1 ∧ ‖(discreteSineMatrix N)⁻¹‖ = 1 ∧
      (discreteSineMatrix N).l2CondNumber = 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hV_sq : ‖discreteSineMatrix N‖ ^ 2 = 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
      discreteSineMatrix_conjTranspose_mul_self N, norm_one]
  have hV : ‖discreteSineMatrix N‖ = 1 := by nlinarith [norm_nonneg (discreteSineMatrix N)]
  have hVinv : ‖(discreteSineMatrix N)⁻¹‖ = 1 := by
    rw [discreteSineMatrix_inv_eq_self N, hV]
  refine ⟨hV, hVinv, ?_⟩
  rw [Matrix.l2CondNumber_def, hV, hVinv, mul_one]

/-- Exact eigenvector relation $\Lambda V = V \mathrm{diag}(2 \cos(\pi h (i+1)))$ where
$h = 1 / (N + 1)$. -/
theorem dirichletTridiag_mul_discreteSineMatrix (N : ℕ) :
    let h : ℝ := 1 / ((N : ℝ) + 1)
    dirichletTridiag N * discreteSineMatrix N =
      discreteSineMatrix N *
        Matrix.diagonal (fun i : Fin N ↦
          ((2 * Real.cos (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
  intro h
  rw [dirichletTridiag_eq_two_sub_poissonTridiag, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  ext l i
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.map_apply, discreteSineMatrix, Matrix.of_apply, smul_eq_mul]
  have hrow_real :
      (∑ x : Fin N,
        Matrix.poissonTridiag N l x *
          (Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i x)) =
        Real.sqrt (2 / ((N : ℝ) + 1)) *
          ((Matrix.poissonTridiag N *ᵥ Matrix.discreteSineMode N i) l) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hrow :
      (∑ x : Fin N,
        (Matrix.poissonTridiag N l x : ℂ) *
          ((Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i x : ℝ) : ℂ)) =
        ((Real.sqrt (2 / ((N : ℝ) + 1)) *
          ((Matrix.poissonTridiag N *ᵥ Matrix.discreteSineMode N i) l) : ℝ) : ℂ) := by
    exact_mod_cast hrow_real
  rw [hrow, Matrix.mulVec_poissonTridiag_discreteSineMode]
  simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hang : ((i.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) =
      Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2 := by
    dsimp [h]
    push_cast
    field_simp
  have hcos : 2 - 4 * Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 =
      2 * Real.cos (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ)) := by
    rw [hang]
    have h2 : Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) =
        2 * (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  calc
    2 * (Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i l) -
        Real.sqrt (2 / ((N : ℝ) + 1)) *
          (4 * Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 *
            Matrix.discreteSineMode N i l)
      = Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i l *
          (2 - 4 * Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2) := by ring
    _ = Real.sqrt (2 / ((N : ℝ) + 1)) * Matrix.discreteSineMode N i l *
          (2 * Real.cos (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ))) := by rw [hcos]

/-- **Definition of an $m$-th order preconditioned system**: $0 < h < 1$, $A_p$ is nonsingular, and
$A A_p^{-1} = V^{-1} (I + h^m D) V$ for an invertible matrix $V$ and diagonal entries $d_{ii}$
bounded uniformly by $\|d_{ii}\| < M$ with $M > 0$. -/
def IsOrderPreconditionedSystem {N : ℕ} (A A_p : Matrix (Fin N) (Fin N) ℂ)
    (h M : ℝ) (m : ℕ) : Prop :=
  0 < h ∧ h < 1 ∧ 0 < M ∧ IsUnit A_p ∧
    ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ),
      IsUnit V ∧
      A * A_p⁻¹ =
        V⁻¹ * (1 + ((h ^ m : ℝ) : ℂ) • Matrix.diagonal d) * V ∧
      ∀ i : Fin N, ‖d i‖ < M

private lemma isUnit_nonsing_inv_of_isUnit {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : IsUnit B) :
    IsUnit B⁻¹ := by
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  exact ⟨⟨B⁻¹, B, Matrix.nonsing_inv_mul B hdet, Matrix.mul_nonsing_inv B hdet⟩, rfl⟩

/-- **GMRES convergence bound for an $m$-th order preconditioned system**: when
$A A_p^{-1} = V^{-1} (I + h^m D) V$ with $\max_i \|d_{ii}\| \le M$ and $A, A_p$ invertible, the
$n$-th right-preconditioned GMRES residual $r_n = F - A U^{(n)}$ satisfies
$\|r_n\|_2 \le \kappa_2(V) (M h^m)^n \|r_0\|_2$. -/
theorem gmres_convergence_of_order_preconditioned {N : ℕ} (hN : 1 ≤ N)
    {A A_p : Matrix (Fin N) (Fin N) ℂ} {h M : ℝ} {m : ℕ}
    (hh0 : 0 < h) (hA : IsUnit A) (hAp : IsUnit A_p)
    {V : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℂ} (hV : IsUnit V)
    (hdiag : A * A_p⁻¹ = V⁻¹ * (1 + ((h ^ m : ℝ) : ℂ) • Matrix.diagonal d) * V)
    (hd : ∀ i : Fin N, ‖d i‖ ≤ M)
    (F U₀ : EuclideanSpace ℂ (Fin N)) (n : ℕ) :
    let Mprec : Matrix (Fin N) (Fin N) ℂ := A * A_p⁻¹
    let Y₀ : EuclideanSpace ℂ (Fin N) := A_p.toEuclideanLin U₀
    let Yₙ : EuclideanSpace ℂ (Fin N) := Mprec.gmresIterate F Y₀ n
    let Uₙ : EuclideanSpace ℂ (Fin N) := A_p⁻¹.toEuclideanLin Yₙ
    let r₀ : EuclideanSpace ℂ (Fin N) := F - A.toEuclideanLin U₀
    let rₙ : EuclideanSpace ℂ (Fin N) := F - A.toEuclideanLin Uₙ
    ‖rₙ‖ ≤ V.l2CondNumber * (M * h ^ m) ^ n * ‖r₀‖ := by
  intro Mprec Y₀ Yₙ Uₙ r₀ rₙ
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let lam : Fin N → ℂ := fun i ↦ 1 + ((h ^ m : ℝ) : ℂ) * d i
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hVinv_inv : (V⁻¹)⁻¹ = V :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul V hdetV)
  have hMprec_diag : Mprec = V⁻¹ * Matrix.diagonal lam * (V⁻¹)⁻¹ := by
    rw [hVinv_inv]
    calc
      Mprec = V⁻¹ * (1 + ((h ^ m : ℝ) : ℂ) • Matrix.diagonal d) * V := hdiag
      _ = V⁻¹ * Matrix.diagonal lam * V := by
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [lam, hij]
  have hMprec_unit : IsUnit Mprec := hA.mul (isUnit_nonsing_inv_of_isUnit hAp)
  have hdetAp : IsUnit A_p.det := A_p.isUnit_iff_isUnit_det.mp hAp
  have hr0_eq : F - Mprec.toEuclideanLin Y₀ = r₀ := by
    dsimp [Mprec, Y₀, r₀, Matrix.toEuclideanLin]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul A_p hdetAp, Matrix.mul_one]
  have hrn_eq : rₙ = F - Mprec.toEuclideanLin Yₙ := by
    dsimp [rₙ, Uₙ, Mprec, Matrix.toEuclideanLin]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  let p : Polynomial ℂ := (1 - Polynomial.X) ^ n
  have hp_deg : p.natDegree ≤ n := by
    have hlin : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    calc
      p.natDegree ≤ n * (1 - Polynomial.X : Polynomial ℂ).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ n * 1 := Nat.mul_le_mul_left n hlin
      _ = n := mul_one n
  have hp_mem : p ∈ Polynomial.residualPolySet ℂ n := by
    rw [Polynomial.mem_residualPolySet_iff]
    exact ⟨Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hp_deg)), by simp [p]⟩
  have hbound := Matrix.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup
    hMprec_unit (isUnit_nonsing_inv_of_isUnit hV) hMprec_diag F Y₀ n hp_mem
  dsimp at hbound
  rw [hr0_eq, ← hrn_eq] at hbound
  have hcond : V⁻¹.l2CondNumber = V.l2CondNumber := by
    rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hVinv_inv, mul_comm]
  have hsup : sSup (Set.range fun i : Fin N ↦ ‖p.eval (lam i)‖) ≤ (M * h ^ m) ^ n := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    have heval : ‖p.eval (lam i)‖ = (h ^ m * ‖d i‖) ^ n := by
      simp [p, lam, Complex.norm_real, abs_of_pos hh0]
    rw [heval]
    have hstep : h ^ m * ‖d i‖ ≤ M * h ^ m := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hd i) (pow_nonneg hh0.le m)
    exact pow_le_pow_left₀ (by positivity) hstep n
  calc
    ‖rₙ‖ ≤ V⁻¹.l2CondNumber * sSup (Set.range fun i : Fin N ↦ ‖p.eval (lam i)‖) * ‖r₀‖ := hbound
    _ = V.l2CondNumber * sSup (Set.range fun i : Fin N ↦ ‖p.eval (lam i)‖) * ‖r₀‖ := by rw [hcond]
    _ ≤ V.l2CondNumber * (M * h ^ m) ^ n * ‖r₀‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsup (Matrix.l2CondNumber_nonneg V)) (norm_nonneg r₀)

private lemma compactHelmholtzMat_mul_discreteSineMatrix (N r : ℕ) (k : ℝ) :
    let h : ℝ := 1 / ((N : ℝ) + 1)
    let τ : ℂ := ((k * h : ℝ) : ℂ)
    let lamA : Fin N → ℂ := fun i ↦
      ((-4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 : ℝ) : ℂ) +
        2 * ∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (j - 1) * τ ^ (2 * j) / ((2 * j).factorial : ℂ)
    compactHelmholtzMat N r τ * discreteSineMatrix N =
      discreteSineMatrix N * Matrix.diagonal lamA := by
  intro h τ lamA
  rw [compactHelmholtzMat, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    dirichletTridiag_mul_discreteSineMatrix N]
  have hdiag_diff :
      Matrix.diagonal (fun i : Fin N ↦
        ((2 * Real.cos (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) -
      (2 * compactCoeff r τ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal lamA := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, lamA]
      have hcos : 2 * Real.cos (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ)) =
          2 - 4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 := by
        have h2 : Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) =
            2 * (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) := by ring
        rw [h2, Real.cos_two_mul, Real.cos_sq']
        ring
      have hcosC : ((2 * Real.cos (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
          2 + ((-4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 : ℝ) : ℂ) := by
        rw [hcos]
        push_cast
        ring
      have hcoeff : compactCoeff r τ =
          1 - ∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (j - 1) * τ ^ (2 * j) / ((2 * j).factorial : ℂ) := by
        rw [compactCoeff, Finset.sum_range_succ']
        simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        have hIcc : Finset.Icc 1 r = (Finset.range r).image (· + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
        rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub, pow_succ]
        have hexp : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [hexp, pow_add]
        ring
      rw [hcosC, hcoeff]
      ring
    · simp [hij]
  rw [← hdiag_diff, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

private lemma helmholtzPrecondMat_eigen_factored (N : ℕ) (k : ℝ) :
    let h : ℝ := 1 / ((N : ℝ) + 1)
    let τ : ℂ := ((k * h : ℝ) : ℂ)
    let Δ : Fin N → ℝ := fun i ↦
      4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 / h ^ 2 - k ^ 2
    helmholtzPrecondMat N τ * discreteSineMatrix N =
      discreteSineMatrix N *
        Matrix.diagonal (fun i : Fin N ↦ -(((h ^ 2 : ℝ) : ℂ) * ((Δ i : ℝ) : ℂ))) := by
  intro h τ Δ
  rw [helmholtzPrecondMat_eq_compactHelmholtzMat_one,
    compactHelmholtzMat_mul_discreteSineMatrix N 1 k]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, pow_zero, one_mul, mul_one, Nat.factorial_two, Nat.cast_ofNat]
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [h]; positivity)
    dsimp [Δ, τ, h]
    push_cast
    field_simp [hh_ne]
    ring
  · simp [hij]

private lemma compactHelmholtzMat_eigen_factored (N r : ℕ) (hr : 1 ≤ r) (k : ℝ)
    (hΔ_ne : ∀ i : Fin N,
      let h : ℝ := 1 / ((N : ℝ) + 1)
      4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 / h ^ 2 - k ^ 2 ≠ 0) :
    let h : ℝ := 1 / ((N : ℝ) + 1)
    let τ : ℂ := ((k * h : ℝ) : ℂ)
    let Δ : Fin N → ℝ := fun i ↦
      4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 / h ^ 2 - k ^ 2
    let d : Fin N → ℂ := fun i ↦
      -2 * ((k ^ 4 : ℝ) : ℂ) *
        (∑ l ∈ Finset.range (r - 1),
          (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)) /
        ((Δ i : ℝ) : ℂ)
    compactHelmholtzMat N r τ * discreteSineMatrix N =
      discreteSineMatrix N *
        Matrix.diagonal (fun i : Fin N ↦
          -(((h ^ 2 : ℝ) : ℂ) * ((Δ i : ℝ) : ℂ)) * (1 + ((h ^ 2 : ℝ) : ℂ) * d i)) := by
  intro h τ Δ d
  rw [compactHelmholtzMat_mul_discreteSineMatrix N r k]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hsplit :
        (∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (j - 1) * τ ^ (2 * j) / ((2 * j).factorial : ℂ)) =
          τ ^ 2 / 2 +
            ∑ l ∈ Finset.range (r - 1),
              (-1 : ℂ) ^ (l + 1) * τ ^ (2 * (l + 2)) / ((2 * (l + 2)).factorial : ℂ) := by
      have hIcc1 : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩) <;> omega
      have hIcc2 : Finset.Icc 2 r = (Finset.range (r - 1)).image (fun l ↦ l + 2) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 r := by simp
      rw [hIcc1, Finset.sum_insert hnotmem, hIcc2,
        Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      simp [Nat.factorial]
    rw [hsplit]
    have hterm_pow : ∀ l : ℕ,
        (-1 : ℂ) ^ (l + 1) * τ ^ (2 * (l + 2)) / ((2 * (l + 2)).factorial : ℂ) =
          ((k ^ 4 : ℝ) : ℂ) * ((h ^ 4 : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)) := by
      intro l
      dsimp [τ]
      push_cast
      have hexp : 2 * (l + 2) = 2 * l + 4 := by ring
      rw [hexp, pow_add]
      ring
    simp_rw [hterm_pow, ← Finset.mul_sum]
    set S : ℂ :=
      ∑ l ∈ Finset.range (r - 1),
        (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [h]; positivity)
    have hΔC : ((Δ i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΔ_ne i)
    set s : ℂ :=
      ((Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
    have hΔ_eq : ((Δ i : ℝ) : ℂ) = 4 * s ^ 2 / (h : ℂ) ^ 2 - ((k : ℝ) : ℂ) ^ 2 := by
      simp only [Δ, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
      rfl
    rw [hΔ_eq] at hΔC
    have hΔC' : 4 * s ^ 2 - ((k : ℝ) : ℂ) ^ 2 * (h : ℂ) ^ 2 ≠ 0 := by
      intro h0
      apply hΔC
      rw [div_sub' (pow_ne_zero 2 hhC), mul_comm ((h : ℂ) ^ 2), h0, zero_div]
    simp only [d, Δ, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hsin_eq :
        ((Real.sin (Real.pi * (1 / ((N : ℝ) + 1)) * ((i.1 + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = s := rfl
    have hS_eq :
        (∑ l ∈ Finset.range (r - 1),
          (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)) = S := rfl
    rw [hsin_eq, hS_eq]
    dsimp [τ]
    push_cast
    field_simp [hhC, hΔC']
    ring
  · simp [hij]

/-- **1D high-order compact Helmholtz preconditioning and GMRES convergence theorem**: for any
$N \ge 1$, step $h = 1 / (N + 1)$, even order $2r$ ($r \ge 2$), nonzero real wavenumber $k$, and
spectral separation $\delta_0 > 0$ satisfying
$\left| \frac{4 \sin^2((i+1) \pi h / 2)}{h^2} - k^2 \right| \ge k^2 \delta_0$,
the right-preconditioned system $A A_p^{-1} Y = F$ is a second-order preconditioned system and
its GMRES residuals satisfy
$\|r_n\|_2 \le \left( \frac{2 \tau^2}{\delta_0} \sum_{l=0}^{r-2} \frac{k^{2l}}{4^l [2(l+2)]!}
\right)^n \|r_0\|_2$. -/
theorem oneDim_compact_second_order_preconditioned {N r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {k δ₀ : ℝ} (hk : k ≠ 0) (hδ₀ : 0 < δ₀)
    (hsep : ∀ i : Fin N,
      let h : ℝ := 1 / ((N : ℝ) + 1)
      k ^ 2 * δ₀ ≤
        |4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 / h ^ 2 - k ^ 2|) :
    let h : ℝ := 1 / ((N : ℝ) + 1)
    let τ : ℂ := ((k * h : ℝ) : ℂ)
    let A : Matrix (Fin N) (Fin N) ℂ := compactHelmholtzMat N r τ
    let A_p : Matrix (Fin N) (Fin N) ℂ := helmholtzPrecondMat N τ
    let M₀ : ℝ := (2 * k ^ 2 / δ₀) *
      ∑ l ∈ Finset.range (r - 1), k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ))
    0 < M₀ ∧ IsUnit A_p ∧
      ∃ d : Fin N → ℂ,
        A * A_p⁻¹ =
          (discreteSineMatrix N)⁻¹ * (1 + ((h ^ 2 : ℝ) : ℂ) • Matrix.diagonal d) *
            discreteSineMatrix N ∧
        ∀ i : Fin N, ‖d i‖ ≤ M₀ := by
  intro h τ A A_p M₀
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le_half : h ≤ 1 / 2 := by
    dsimp [h]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]
    refine mul_pos (by positivity) ?_
    obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 2, by omega⟩
    rw [hm, Finset.sum_range_succ']
    have hfirst : 0 < k ^ (2 * 0) / ((4 : ℝ) ^ 0 * ((2 * (0 + 2)).factorial : ℝ)) := by
      norm_num
    have hrest : 0 ≤ ∑ x ∈ Finset.range m,
        k ^ (2 * (x + 1)) / ((4 : ℝ) ^ (x + 1) * ((2 * (x + 1 + 2)).factorial : ℝ)) := by
      refine Finset.sum_nonneg fun x _ ↦ ?_
      have hk_even : 0 ≤ k ^ (2 * (x + 1)) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg k) (x + 1)
      positivity
    linarith
  have hV : IsUnit (discreteSineMatrix N) := isUnit_discreteSineMatrix N
  have hdetV : IsUnit (discreteSineMatrix N).det :=
    (discreteSineMatrix N).isUnit_iff_isUnit_det.mp hV
  let Δ : Fin N → ℝ := fun i ↦
    4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 / h ^ 2 - k ^ 2
  have hΔ_ne : ∀ i : Fin N, Δ i ≠ 0 := by
    intro i h0
    have hge := hsep i
    dsimp [Δ] at h0 hge
    rw [h0, abs_zero] at hge
    nlinarith
  let lamAp : Fin N → ℂ := fun i ↦ -(((h ^ 2 : ℝ) : ℂ) * ((Δ i : ℝ) : ℂ))
  have hlamAp_ne : ∀ i : Fin N, lamAp i ≠ 0 := by
    intro i
    dsimp [lamAp]
    exact neg_ne_zero.mpr (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hh_pos.ne'))
      (Complex.ofReal_ne_zero.mpr (hΔ_ne i)))
  have hAp_mul : A_p * discreteSineMatrix N = discreteSineMatrix N * Matrix.diagonal lamAp :=
    helmholtzPrecondMat_eigen_factored N k
  have hAp_diag :
      A_p = discreteSineMatrix N * Matrix.diagonal lamAp * (discreteSineMatrix N)⁻¹ := by
    calc
      A_p = A_p * (discreteSineMatrix N * (discreteSineMatrix N)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdetV, Matrix.mul_one]
      _ = (A_p * discreteSineMatrix N) * (discreteSineMatrix N)⁻¹ := by rw [Matrix.mul_assoc]
      _ = discreteSineMatrix N * Matrix.diagonal lamAp * (discreteSineMatrix N)⁻¹ := by
            rw [hAp_mul]
  have hdiag_unit : IsUnit (Matrix.diagonal lamAp) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlamAp_ne i)
  have hAp_unit : IsUnit A_p := by
    rw [hAp_diag]
    exact (hV.mul hdiag_unit).mul (isUnit_nonsing_inv_of_isUnit hV)
  have hAp_inv :
      A_p⁻¹ = discreteSineMatrix N * Matrix.diagonal (fun i ↦ (lamAp i)⁻¹) *
        (discreteSineMatrix N)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAp_diag]
    calc
      discreteSineMatrix N * Matrix.diagonal lamAp * (discreteSineMatrix N)⁻¹ *
          (discreteSineMatrix N * Matrix.diagonal (fun i ↦ (lamAp i)⁻¹) *
            (discreteSineMatrix N)⁻¹)
        = discreteSineMatrix N *
            (Matrix.diagonal lamAp * ((discreteSineMatrix N)⁻¹ * discreteSineMatrix N) *
              Matrix.diagonal (fun i ↦ (lamAp i)⁻¹)) * (discreteSineMatrix N)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = discreteSineMatrix N *
            (Matrix.diagonal lamAp * Matrix.diagonal (fun i ↦ (lamAp i)⁻¹)) *
            (discreteSineMatrix N)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hdetV, Matrix.mul_one]
      _ = discreteSineMatrix N * 1 * (discreteSineMatrix N)⁻¹ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp [hlamAp_ne i]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetV]
  let d : Fin N → ℂ := fun i ↦
    -2 * ((k ^ 4 : ℝ) : ℂ) *
      (∑ l ∈ Finset.range (r - 1),
        (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)) /
      ((Δ i : ℝ) : ℂ)
  have hA_mul :
      A * discreteSineMatrix N =
        discreteSineMatrix N *
          Matrix.diagonal (fun i ↦ lamAp i * (1 + ((h ^ 2 : ℝ) : ℂ) * d i)) :=
    compactHelmholtzMat_eigen_factored N r (by omega) k hΔ_ne
  refine ⟨hM₀_pos, hAp_unit, d, ?_, ?_⟩
  · have hA_diag :
        A = discreteSineMatrix N *
          Matrix.diagonal (fun i ↦ lamAp i * (1 + ((h ^ 2 : ℝ) : ℂ) * d i)) *
          (discreteSineMatrix N)⁻¹ := by
      calc
        A = A * (discreteSineMatrix N * (discreteSineMatrix N)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hdetV, Matrix.mul_one]
        _ = (A * discreteSineMatrix N) * (discreteSineMatrix N)⁻¹ := by rw [Matrix.mul_assoc]
        _ = discreteSineMatrix N *
              Matrix.diagonal (fun i ↦ lamAp i * (1 + ((h ^ 2 : ℝ) : ℂ) * d i)) *
              (discreteSineMatrix N)⁻¹ := by rw [hA_mul]
    rw [hA_diag, hAp_inv, discreteSineMatrix_inv_eq_self N]
    have hVV : discreteSineMatrix N * discreteSineMatrix N = 1 := by
      calc
        discreteSineMatrix N * discreteSineMatrix N =
            discreteSineMatrix N * (discreteSineMatrix N)ᴴ := by
              rw [discreteSineMatrix_conjTranspose]
        _ = 1 := discreteSineMatrix_mul_conjTranspose_self N
    calc
      discreteSineMatrix N *
          Matrix.diagonal (fun i ↦ lamAp i * (1 + ((h ^ 2 : ℝ) : ℂ) * d i)) *
          discreteSineMatrix N *
          (discreteSineMatrix N * Matrix.diagonal (fun i ↦ (lamAp i)⁻¹) *
            discreteSineMatrix N)
        = discreteSineMatrix N *
            (Matrix.diagonal (fun i ↦ lamAp i * (1 + ((h ^ 2 : ℝ) : ℂ) * d i)) *
              (discreteSineMatrix N * discreteSineMatrix N) *
              Matrix.diagonal (fun i ↦ (lamAp i)⁻¹)) * discreteSineMatrix N := by
            simp only [Matrix.mul_assoc]
      _ = discreteSineMatrix N *
            (Matrix.diagonal (fun i ↦ lamAp i * (1 + ((h ^ 2 : ℝ) : ℂ) * d i)) *
              Matrix.diagonal (fun i ↦ (lamAp i)⁻¹)) * discreteSineMatrix N := by
            rw [hVV, Matrix.mul_one]
      _ = discreteSineMatrix N * (1 + ((h ^ 2 : ℝ) : ℂ) • Matrix.diagonal d) *
            discreteSineMatrix N := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
                Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
              rw [mul_comm (lamAp i) (1 + ((h ^ 2 : ℝ) : ℂ) * d i), mul_assoc,
                mul_inv_cancel₀ (hlamAp_ne i), mul_one]
            · simp [hij]
  · intro i
    dsimp [d, M₀]
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ k ^ 4)]
    have hsum_le :
        ‖∑ l ∈ Finset.range (r - 1),
          (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)‖ ≤
        ∑ l ∈ Finset.range (r - 1),
          k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_natCast]
      dsimp [τ]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh_pos]
      have hkh_pow : (|k| * h) ^ (2 * l) ≤ k ^ (2 * l) / (4 : ℝ) ^ l := by
        have hsq_le : (|k| * h) ^ 2 ≤ k ^ 2 / 4 := by
          have hh_sq : h ^ 2 ≤ 1 / 4 := by nlinarith
          calc
            (|k| * h) ^ 2 = k ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs]
            _ ≤ k ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hh_sq (sq_nonneg k)
            _ = k ^ 2 / 4 := by ring
        calc
          (|k| * h) ^ (2 * l) = ((|k| * h) ^ 2) ^ l := by rw [pow_mul]
          _ ≤ (k ^ 2 / 4) ^ l := pow_le_pow_left₀ (sq_nonneg _) hsq_le l
          _ = k ^ (2 * l) / (4 : ℝ) ^ l := by rw [div_pow, ← pow_mul]
      rw [← div_div]
      exact div_le_div_of_nonneg_right hkh_pow (by positivity)
    have hΔ_ge : k ^ 2 * δ₀ ≤ |Δ i| := hsep i
    have hnum_nonneg :
        0 ≤ 2 * k ^ 4 *
          ‖∑ l ∈ Finset.range (r - 1),
            (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)‖ := by
      positivity
    have hnum_le :
        2 * k ^ 4 *
          ‖∑ l ∈ Finset.range (r - 1),
            (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)‖ ≤
        2 * k ^ 4 *
          ∑ l ∈ Finset.range (r - 1),
            k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    calc
      2 * k ^ 4 *
          ‖∑ l ∈ Finset.range (r - 1),
            (-1 : ℂ) ^ (l + 1) * τ ^ (2 * l) / ((2 * (l + 2)).factorial : ℂ)‖ / |Δ i|
        ≤ (2 * k ^ 4 *
            ∑ l ∈ Finset.range (r - 1),
              k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ))) / (k ^ 2 * δ₀) :=
          div_le_div₀ (le_trans hnum_nonneg hnum_le) hnum_le (mul_pos hk2_pos hδ₀) hΔ_ge
      _ = 2 * k ^ 2 / δ₀ *
            ∑ l ∈ Finset.range (r - 1),
              k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ)) := by
          field_simp [hk, hδ₀.ne']

/-- **Main 1D GMRES convergence bound**: combining `oneDim_compact_second_order_preconditioned`,
`l2CondNumber_discreteSineMatrix`, and `gmres_convergence_of_order_preconditioned` yields
$\|r_n\|_2 \le \left( \frac{2 \tau^2}{\delta_0} \sum_{l=0}^{r-2} \frac{k^{2l}}{4^l [2(l+2)]!}
\right)^n \|r_0\|_2$ when $A$ is nonsingular. -/
theorem oneDim_compact_gmres_convergence {N r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {k δ₀ : ℝ} (hk : k ≠ 0) (hδ₀ : 0 < δ₀)
    (hsep : ∀ i : Fin N,
      let h : ℝ := 1 / ((N : ℝ) + 1)
      k ^ 2 * δ₀ ≤
        |4 * Real.sin (Real.pi * h * ((i.1 + 1 : ℕ) : ℝ) / 2) ^ 2 / h ^ 2 - k ^ 2|)
    (hA : IsUnit (compactHelmholtzMat N r (((k * (1 / ((N : ℝ) + 1)) : ℝ) : ℂ))))
    (F U₀ : EuclideanSpace ℂ (Fin N)) (n : ℕ) :
    let h : ℝ := 1 / ((N : ℝ) + 1)
    let τ : ℂ := ((k * h : ℝ) : ℂ)
    let A : Matrix (Fin N) (Fin N) ℂ := compactHelmholtzMat N r τ
    let A_p : Matrix (Fin N) (Fin N) ℂ := helmholtzPrecondMat N τ
    let Mprec : Matrix (Fin N) (Fin N) ℂ := A * A_p⁻¹
    let Y₀ : EuclideanSpace ℂ (Fin N) := A_p.toEuclideanLin U₀
    let Yₙ : EuclideanSpace ℂ (Fin N) := Mprec.gmresIterate F Y₀ n
    let Uₙ : EuclideanSpace ℂ (Fin N) := A_p⁻¹.toEuclideanLin Yₙ
    let r₀ : EuclideanSpace ℂ (Fin N) := F - A.toEuclideanLin U₀
    let rₙ : EuclideanSpace ℂ (Fin N) := F - A.toEuclideanLin Uₙ
    ‖rₙ‖ ≤
      ((2 * (k * h) ^ 2 / δ₀) *
        ∑ l ∈ Finset.range (r - 1),
          k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ))) ^ n * ‖r₀‖ := by
  intro h τ A A_p Mprec Y₀ Yₙ Uₙ r₀ rₙ
  have hh_pos : 0 < h := by dsimp [h]; positivity
  obtain ⟨_, hAp, d, hdiag, hd⟩ :=
    oneDim_compact_second_order_preconditioned hN hr hk hδ₀ hsep
  have hgmres := gmres_convergence_of_order_preconditioned hN hh_pos hA hAp
    (isUnit_discreteSineMatrix N) hdiag hd F U₀ n
  dsimp at hgmres
  rw [(l2CondNumber_discreteSineMatrix hN).2.2, one_mul] at hgmres
  have hbase :
      ((2 * k ^ 2 / δ₀) *
        ∑ l ∈ Finset.range (r - 1),
          k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ))) * h ^ 2 =
      (2 * (k * h) ^ 2 / δ₀) *
        ∑ l ∈ Finset.range (r - 1),
          k ^ (2 * l) / ((4 : ℝ) ^ l * ((2 * (l + 2)).factorial : ℝ)) := by
    ring
  rw [hbase] at hgmres
  exact hgmres

end Papers.arxiv_2602_07711
