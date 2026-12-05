module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.KrylovRecurrences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Separation of Hestenes–Stiefel CG and Direct Lanczos–Galerkin

This module formalizes the exact finite-precision separation construction, its modified
Gram–Schmidt reorthogonalization corollary, and Paige's step-one local-orthogonality analysis in
`arXiv:2609.08066` under standard Lean axioms:

1. **System parameters and spectral conditioning**: for binary significand precision `p ≥ 2` and
   unit roundoff `u = 2 ^ (-p)`, defines `s = ⌈(p + 2) / 2⌉₊`, `H = 2 ^ s`, `h = H⁻¹`,
   `ε_A = h ^ 2 * u / 4`, `A = diag(ε_A, 1)`, and `b = (1, H)ᵀ`, proving positive definiteness,
   normal-float representability, and `κ_2(A) = ε_A⁻¹ ≥ 16 / u ^ 2`.
2. **Hestenes–Stiefel CG vs. direct Lanczos–Galerkin**: traces every rounded assignment directly
   from `rnBinade p` on `InNormalRange p eMin eMax`, showing that four Hestenes–Stiefel CG steps
   store the exact solution `x_4 = (ε_A⁻¹, H)ᵀ = A⁻¹ b` (zero true residual and zero normwise
   relative backward error, with recursive residual `(-u / 4, 0)ᵀ`), whereas two direct Lanczos
   steps produce the singular stored tridiagonal matrix `T_2 = [[1, h], [h, h ^ 2]]` for which the
   projected Galerkin system `T_2 y = β_1 e_1 = H e_1` is inconsistent.
3. **One or two MGS reorthogonalization passes**: proves that for `ν ∈ {1, 2}`, `ν`-pass modified
   Gram–Schmidt reorthogonalization yields `v_2^(ν) = (-1, h)ᵀ` and the same singular matrix
   `T_2^(ν) = [[1, h], [h, h ^ 2]]`, leaving `T_2^(ν) y = H e_1` inconsistent.
4. **Paige step-one local orthogonality**: computes `v_1ᵀ v_2 = -h`,
   `β_2 v_1ᵀ v_2 = -h ^ 2 ∈ {-u / 4, -u / 8}`, the rounded Rayleigh–Paige expression
   `α_2 = fl(v_2ᵀ A v_2 - β_2 v_2ᵀ v_1) = fl(ε_A + h ^ 2) = h ^ 2`, and the exact positive
   definite Galerkin matrix `V_2ᵀ A V_2` of determinant `ε_A`.

## Main declarations

- `Papers.«arxiv-2609.08066».cgLanczosShift`, `Papers.«arxiv-2609.08066».cgLanczosH`,
  `Papers.«arxiv-2609.08066».cgLanczosInvH`, `Papers.«arxiv-2609.08066».cgLanczosEpsA`,
  `Papers.«arxiv-2609.08066».cgLanczosMat`, `Papers.«arxiv-2609.08066».cgLanczosRhs`.
- `Papers.«arxiv-2609.08066».cgLanczosMat_posDef`,
  `Papers.«arxiv-2609.08066».cgLanczosMat_l2CondNumber`,
  `Papers.«arxiv-2609.08066».cgLanczos_rounding_identities`,
  `Papers.«arxiv-2609.08066».cgLanczos_exponentRange_iff`.
- `Papers.«arxiv-2609.08066».cgLanczos_hscg_trace`,
  `Papers.«arxiv-2609.08066».cgLanczos_lanczos_trace`,
  `Papers.«arxiv-2609.08066».cg_lanczos_separation`,
  `Papers.«arxiv-2609.08066».cg_lanczos_separation_binary64_witness`.
- `Papers.«arxiv-2609.08066».cg_lanczos_reorthogonalization`.
- `Papers.«arxiv-2609.08066».paige_step_one_loss_of_orthogonality`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Section 4, Theorem `\label{thm:cg-lanczos-separation}` and Figure `\label{fig:cg-lanczos}`:
    `cgLanczosShift`, `cgLanczosH`, `cgLanczosInvH`, `cgLanczosEpsA`, `cgLanczosMat`,
    `cgLanczosRhs`, `cgLanczos_rounding_identities`, `cgLanczos_exponentRange_iff`,
    `cgLanczos_hscg_trace`, `cgLanczos_lanczos_trace`, `cg_lanczos_separation`,
    `cg_lanczos_separation_binary64_witness`.
  - Section 4, Corollary `\label{cor:cg-lanczos-reorthogonalization}`:
    `cg_lanczos_reorthogonalization`.
  - Section 4.1 (`\label{sec:mechanism-216}`), Proposition `\label{prop:paige-step-one}`:
    `paige_step_one_loss_of_orthogonality`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### System parameters, dyadic identities, and spectral conditioning -/

section Parameters

/-- Exponent shift `s = ⌈(p + 2) / 2⌉₊` for the `2 × 2` CG–Lanczos separation family at
significand precision `p`. -/
noncomputable def cgLanczosShift (p : ℕ) : ℕ :=
  ⌈((p : ℝ) + 2) / 2⌉₊

/-- Definitional expansion of `cgLanczosShift`. -/
theorem cgLanczosShift_def (p : ℕ) : cgLanczosShift p = ⌈((p : ℝ) + 2) / 2⌉₊ := by rfl

/-- Integer ceiling form `(cgLanczosShift p : ℤ) = ⌈((p : ℝ) + 2) / 2⌉`. -/
theorem cgLanczosShift_intCast (p : ℕ) :
    (cgLanczosShift p : ℤ) = ⌈((p : ℝ) + 2) / 2⌉ := by
  rw [cgLanczosShift_def]
  have hpos : (0 : ℝ) < ((p : ℝ) + 2) / 2 := by positivity
  exact (Int.ceil_eq_iff.mpr ⟨by
    have hlt : ((⌈((p : ℝ) + 2) / 2⌉₊ : ℝ) - 1) < ((p : ℝ) + 2) / 2 := by
      have hne : ⌈((p : ℝ) + 2) / 2⌉₊ ≠ 0 := (Nat.ceil_pos.mpr hpos).ne'
      have h1 := Nat.lt_ceil.mp (Nat.pred_lt hne)
      rw [Nat.pred_eq_sub_one, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne)] at h1
      simpa using h1
    simpa using hlt, Nat.le_ceil _⟩).symm

/-- Arithmetic evaluation `cgLanczosShift p = (p + 3) / 2`. -/
theorem cgLanczosShift_eq_div (p : ℕ) : cgLanczosShift p = (p + 3) / 2 := by
  rw [cgLanczosShift_def]
  refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩
  · have hle : 2 * ((p + 3) / 2 - 1) < p + 2 := by omega
    have hR : (2 : ℝ) * (((p + 3) / 2 - 1 : ℕ) : ℝ) < (p : ℝ) + 2 := by exact_mod_cast hle
    linarith
  · have hge : p + 2 ≤ 2 * ((p + 3) / 2) := by omega
    have hR : (p : ℝ) + 2 ≤ (2 : ℝ) * (((p + 3) / 2 : ℕ) : ℝ) := by exact_mod_cast hge
    linarith

/-- For `2 ≤ p`, the exponent shift satisfies `2 ≤ cgLanczosShift p`. -/
theorem two_le_cgLanczosShift {p : ℕ} (hp : 2 ≤ p) : 2 ≤ cgLanczosShift p := by
  rw [cgLanczosShift_eq_div]; omega

/-- Lower and upper bounds `p + 2 ≤ 2 * cgLanczosShift p` and `2 * cgLanczosShift p ≤ p + 3`. -/
theorem two_mul_cgLanczosShift_bounds (p : ℕ) :
    p + 2 ≤ 2 * cgLanczosShift p ∧ 2 * cgLanczosShift p ≤ p + 3 := by
  rw [cgLanczosShift_eq_div]; omega

/-- For even `p`, `2 * cgLanczosShift p = p + 2`. -/
theorem two_mul_cgLanczosShift_of_even {p : ℕ} (heven : Even p) :
    2 * cgLanczosShift p = p + 2 := by
  rcases heven with ⟨k, rfl⟩
  rw [cgLanczosShift_eq_div]; omega

/-- For odd `p`, `2 * cgLanczosShift p = p + 3`. -/
theorem two_mul_cgLanczosShift_of_odd {p : ℕ} (hodd : Odd p) :
    2 * cgLanczosShift p = p + 3 := by
  rcases hodd with ⟨k, rfl⟩
  rw [cgLanczosShift_eq_div]; omega

/-- Large dyadic scale `H = 2 ^ s` with `s = cgLanczosShift p`. -/
noncomputable def cgLanczosH (p : ℕ) : ℝ :=
  (2 : ℝ) ^ cgLanczosShift p

/-- Definitional expansion of `cgLanczosH`. -/
theorem cgLanczosH_def (p : ℕ) : cgLanczosH p = (2 : ℝ) ^ cgLanczosShift p := by rfl

/-- Integer-power representation of `cgLanczosH`. -/
theorem cgLanczosH_eq_zpow (p : ℕ) : cgLanczosH p = (2 : ℝ) ^ (cgLanczosShift p : ℤ) := by
  rw [cgLanczosH_def, zpow_natCast]

/-- `cgLanczosH p` is strictly positive. -/
theorem cgLanczosH_pos (p : ℕ) : 0 < cgLanczosH p := by
  rw [cgLanczosH_def]; positivity

/-- Reciprocal dyadic scale `h = H⁻¹ = 2 ^ (-s)`. -/
noncomputable def cgLanczosInvH (p : ℕ) : ℝ :=
  (cgLanczosH p)⁻¹

/-- Definitional expansion of `cgLanczosInvH`. -/
theorem cgLanczosInvH_def (p : ℕ) : cgLanczosInvH p = (cgLanczosH p)⁻¹ := by rfl

/-- Integer-power representation `cgLanczosInvH p = 2 ^ (-s)`. -/
theorem cgLanczosInvH_eq_zpow (p : ℕ) :
    cgLanczosInvH p = (2 : ℝ) ^ (-(cgLanczosShift p : ℤ)) := by
  rw [cgLanczosInvH_def, cgLanczosH_eq_zpow, zpow_neg]

/-- `cgLanczosInvH p` is strictly positive. -/
theorem cgLanczosInvH_pos (p : ℕ) : 0 < cgLanczosInvH p := by
  rw [cgLanczosInvH_def]; exact inv_pos.mpr (cgLanczosH_pos p)

/-- Exact reciprocity `h * H = 1`. -/
@[simp, grind =] theorem cgLanczosInvH_mul_cgLanczosH (p : ℕ) :
    cgLanczosInvH p * cgLanczosH p = 1 := by
  rw [cgLanczosInvH_def, inv_mul_cancel₀ (cgLanczosH_pos p).ne']

/-- Exact reciprocity `H * h = 1`. -/
@[simp, grind =] theorem cgLanczosH_mul_cgLanczosInvH (p : ℕ) :
    cgLanczosH p * cgLanczosInvH p = 1 := by
  rw [mul_comm, cgLanczosInvH_mul_cgLanczosH]

/-- For even `p`, `h ^ 2 = unitRoundoff p / 4`. -/
theorem cgLanczosInvH_sq_eq_of_even {p : ℕ} (heven : Even p) :
    cgLanczosInvH p ^ 2 = unitRoundoff p / 4 := by
  have h2s : (2 * (cgLanczosShift p : ℤ)) = (p : ℤ) + 2 := by
    exact_mod_cast two_mul_cgLanczosShift_of_even heven
  rw [cgLanczosInvH_eq_zpow, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), unitRoundoff_def,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

/-- For odd `p`, `h ^ 2 = unitRoundoff p / 8`. -/
theorem cgLanczosInvH_sq_eq_of_odd {p : ℕ} (hodd : Odd p) :
    cgLanczosInvH p ^ 2 = unitRoundoff p / 8 := by
  have h2s : (2 * (cgLanczosShift p : ℤ)) = (p : ℤ) + 3 := by
    exact_mod_cast two_mul_cgLanczosShift_of_odd hodd
  rw [cgLanczosInvH_eq_zpow, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), unitRoundoff_def,
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

/-- For every `p`, `h ^ 2` belongs to `{unitRoundoff p / 4, unitRoundoff p / 8}`. -/
theorem cgLanczosInvH_sq_mem (p : ℕ) :
    cgLanczosInvH p ^ 2 ∈ ({unitRoundoff p / 4, unitRoundoff p / 8} : Set ℝ) := by
  rcases Nat.even_or_odd p with heven | hodd
  · exact Set.mem_insert_iff.mpr (Or.inl (cgLanczosInvH_sq_eq_of_even heven))
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
      (cgLanczosInvH_sq_eq_of_odd hodd)))

/-- Upper bound `h ^ 2 ≤ unitRoundoff p / 4`. -/
theorem cgLanczosInvH_sq_le_quarter_unitRoundoff (p : ℕ) :
    cgLanczosInvH p ^ 2 ≤ unitRoundoff p / 4 := by
  have hu : 0 < unitRoundoff p := unitRoundoff_pos p
  rcases cgLanczosInvH_sq_mem p with h4 | h8
  · linarith
  · have h8' : cgLanczosInvH p ^ 2 = unitRoundoff p / 8 := h8
    linarith

/-- Strict inequality `h ^ 2 < unitRoundoff p / 2`. -/
theorem cgLanczosInvH_sq_lt_half_unitRoundoff (p : ℕ) :
    cgLanczosInvH p ^ 2 < unitRoundoff p / 2 := by
  linarith [cgLanczosInvH_sq_le_quarter_unitRoundoff p, unitRoundoff_pos p]

/-- Smallest eigenvalue parameter `ε_A = h ^ 2 * unitRoundoff p / 4`. -/
noncomputable def cgLanczosEpsA (p : ℕ) : ℝ :=
  cgLanczosInvH p ^ 2 * unitRoundoff p / 4

/-- Definitional expansion of `cgLanczosEpsA`. -/
theorem cgLanczosEpsA_def (p : ℕ) :
    cgLanczosEpsA p = cgLanczosInvH p ^ 2 * unitRoundoff p / 4 := by rfl

/-- Dyadic power formula `ε_A = 2 ^ (-(2 * s + p + 2))`. -/
theorem cgLanczosEpsA_eq_zpow (p : ℕ) :
    cgLanczosEpsA p = (2 : ℝ) ^ (-(2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2)) := by
  rw [cgLanczosEpsA_def, cgLanczosInvH_eq_zpow, unitRoundoff_def, sq,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

/-- Reciprocal dyadic power formula `ε_A⁻¹ = 2 ^ (2 * s + p + 2)`. -/
theorem cgLanczosEpsA_inv_eq_zpow (p : ℕ) :
    (cgLanczosEpsA p)⁻¹ = (2 : ℝ) ^ (2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2) := by
  rw [cgLanczosEpsA_eq_zpow, ← zpow_neg, neg_neg]

/-- `cgLanczosEpsA p` is strictly positive. -/
theorem cgLanczosEpsA_pos (p : ℕ) : 0 < cgLanczosEpsA p := by
  rw [cgLanczosEpsA_eq_zpow]; positivity

/-- Exact product `ε_A * H ^ 2 = unitRoundoff p / 4`. -/
theorem cgLanczosEpsA_mul_sq_H (p : ℕ) :
    cgLanczosEpsA p * cgLanczosH p ^ 2 = unitRoundoff p / 4 := by
  rw [cgLanczosEpsA_def]
  have h1 : cgLanczosInvH p ^ 2 * cgLanczosH p ^ 2 = 1 := by
    rw [← mul_pow, cgLanczosInvH_mul_cgLanczosH, one_pow]
  calc cgLanczosInvH p ^ 2 * unitRoundoff p / 4 * cgLanczosH p ^ 2
      = (cgLanczosInvH p ^ 2 * cgLanczosH p ^ 2) * (unitRoundoff p / 4) := by ring
    _ = unitRoundoff p / 4 := by rw [h1, one_mul]

/-- For `2 ≤ p`, `ε_A < 1`. -/
theorem cgLanczosEpsA_lt_one {p : ℕ} (hp : 2 ≤ p) : cgLanczosEpsA p < 1 := by
  rw [cgLanczosEpsA_eq_zpow]
  have hs : 2 ≤ cgLanczosShift p := two_le_cgLanczosShift hp
  calc (2 : ℝ) ^ (-(2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
      < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    _ = 1 := zpow_zero 2

/-- Diagonal SPD matrix `A = diag(ε_A, 1)` on `Fin 2`. -/
noncomputable def cgLanczosMat (p : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![cgLanczosEpsA p, 1]

/-- Definitional expansion of `cgLanczosMat`. -/
theorem cgLanczosMat_def (p : ℕ) :
    cgLanczosMat p = Matrix.diagonal ![cgLanczosEpsA p, 1] := by rfl

/-- Right-hand side vector `b = (1, H)ᵀ` on `Fin 2`. -/
noncomputable def cgLanczosRhs (p : ℕ) : Fin 2 → ℝ :=
  ![1, cgLanczosH p]

/-- Definitional expansion of `cgLanczosRhs`. -/
theorem cgLanczosRhs_def (p : ℕ) : cgLanczosRhs p = ![1, cgLanczosH p] := by rfl

/-- `cgLanczosMat p` is symmetric. -/
theorem cgLanczosMat_isSymm (p : ℕ) : (cgLanczosMat p).IsSymm := by
  rw [cgLanczosMat_def]; exact Matrix.isSymm_diagonal _

/-- `cgLanczosMat p` is Hermitian. -/
theorem cgLanczosMat_isHermitian (p : ℕ) : (cgLanczosMat p).IsHermitian := by
  rw [cgLanczosMat_def]; exact Matrix.isHermitian_diagonal _

/-- `cgLanczosMat p` is symmetric positive definite. -/
theorem cgLanczosMat_posDef (p : ℕ) : (cgLanczosMat p).PosDef := by
  rw [cgLanczosMat_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · simpa using cgLanczosEpsA_pos p
  · norm_num

/-- Exact inverse formula `(cgLanczosMat p)⁻¹ = diag(ε_A⁻¹, 1)`. -/
theorem cgLanczosMat_inv (p : ℕ) :
    (cgLanczosMat p)⁻¹ = Matrix.diagonal ![(cgLanczosEpsA p)⁻¹, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [cgLanczosMat_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_inv_cancel₀ (cgLanczosEpsA_pos p).ne']

/-- Exact solution `A⁻¹ b = (ε_A⁻¹, H)ᵀ`. -/
theorem cgLanczosMat_inv_mulVec_rhs (p : ℕ) :
    (cgLanczosMat p)⁻¹ *ᵥ cgLanczosRhs p = ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] := by
  rw [cgLanczosMat_inv, cgLanczosRhs_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For `2 ≤ p`, the smallest and largest eigenvalues of `cgLanczosMat p` are `ε_A` and `1`, and
its spectral condition number is `κ_2(A) = ε_A⁻¹ ∈ {16 / u ^ 2, 32 / u ^ 2}`, satisfying
`16 / u ^ 2 ≤ κ_2(A)`. -/
theorem cgLanczosMat_l2CondNumber {p : ℕ} (hp : 2 ≤ p) :
    (cgLanczosMat_posDef p).isHermitian.minEigenvalue = cgLanczosEpsA p ∧
    (cgLanczosMat_posDef p).isHermitian.maxEigenvalue = 1 ∧
    Matrix.l2CondNumber (cgLanczosMat p) = (cgLanczosEpsA p)⁻¹ ∧
    Matrix.l2CondNumber (cgLanczosMat p) ∈
      ({16 / unitRoundoff p ^ 2, 32 / unitRoundoff p ^ 2} : Set ℝ) ∧
    16 / unitRoundoff p ^ 2 ≤ Matrix.l2CondNumber (cgLanczosMat p) := by
  set hH := (cgLanczosMat_posDef p).isHermitian
  have htr : (cgLanczosMat p).trace = cgLanczosEpsA p + 1 := by
    rw [cgLanczosMat_def, Matrix.trace_diagonal, Fin.sum_univ_two]; simp
  have hdet : (cgLanczosMat p).det = cgLanczosEpsA p := by
    rw [cgLanczosMat_def, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have heps_lt : cgLanczosEpsA p < 1 := cgLanczosEpsA_lt_one hp
  have hdisc : Real.sqrt (((cgLanczosMat p).trace) ^ 2 - 4 * (cgLanczosMat p).det) =
      1 - cgLanczosEpsA p := by
    rw [htr, hdet, show (cgLanczosEpsA p + 1) ^ 2 - 4 * cgLanczosEpsA p =
      (1 - cgLanczosEpsA p) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hmin : hH.minEigenvalue = cgLanczosEpsA p := by
    rw [hH.minEigenvalue_fin_two]; simp only [RCLike.re_to_real]; rw [hdisc, htr]; ring
  have hmax : hH.maxEigenvalue = 1 := by
    rw [hH.maxEigenvalue_fin_two]; simp only [RCLike.re_to_real]; rw [hdisc, htr]; ring
  have hcond : Matrix.l2CondNumber (cgLanczosMat p) = (cgLanczosEpsA p)⁻¹ := by
    rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue (cgLanczosMat_posDef p),
      hmin, hmax, one_div]
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hmem : (cgLanczosEpsA p)⁻¹ ∈
      ({16 / unitRoundoff p ^ 2, 32 / unitRoundoff p ^ 2} : Set ℝ) := by
    rcases cgLanczosInvH_sq_mem p with h4 | h8
    · left; rw [cgLanczosEpsA_def, h4]; field_simp [hu_pos.ne']; ring
    · right
      have h8' : cgLanczosInvH p ^ 2 = unitRoundoff p / 8 := h8
      rw [Set.mem_singleton_iff, cgLanczosEpsA_def, h8']; field_simp [hu_pos.ne']; ring
  have hge : 16 / unitRoundoff p ^ 2 ≤ (cgLanczosEpsA p)⁻¹ := by
    have hsq_pos : 0 < unitRoundoff p ^ 2 := sq_pos_of_pos hu_pos
    rcases hmem with h16 | h32
    · linarith
    · have h32' : (cgLanczosEpsA p)⁻¹ = 32 / unitRoundoff p ^ 2 := h32
      rw [h32']; exact div_le_div_of_nonneg_right (by norm_num) hsq_pos.le
  rw [hcond]
  exact ⟨hmin, hmax, rfl, hmem, hge⟩

end Parameters

/-! ### Normal-range helpers, `Fin 2` evaluators, and rounding absorption identities -/

section RoundingIdentities

private lemma vec_fin_two_eq {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma flDotOp_two_eq (fl : ℝ → ℝ) {x0 x1 y0 y1 p0 p1 s : ℝ}
    (hp0 : fl (x0 * y0) = p0) (hp1 : fl (x1 * y1) = p1) (hs : fl (p0 + p1) = s) :
    flDotOp fl ![x0, x1] ![y0, y1] = s := by
  rw [flDotOp_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hp0, hp1, hs]

private lemma flAxpyOp_two_eq (fl : ℝ → ℝ) {a x0 x1 y0 y1 p0 p1 z0 z1 : ℝ}
    (hp0 : fl (a * y0) = p0) (hz0 : fl (x0 + p0) = z0)
    (hp1 : fl (a * y1) = p1) (hz1 : fl (x1 + p1) = z1) :
    flAxpyOp fl a ![x0, x1] ![y0, y1] = ![z0, z1] := by
  refine vec_fin_two_eq ?_ ?_
  · rw [flAxpyOp_apply]; simp only [Matrix.cons_val_zero]; rw [hp0, hz0]
  · rw [flAxpyOp_apply]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [hp1, hz1]

private lemma flSubAxpyOp_two_eq (fl : ℝ → ℝ) {a x0 x1 y0 y1 p0 p1 z0 z1 : ℝ}
    (hp0 : fl (a * y0) = p0) (hz0 : fl (x0 - p0) = z0)
    (hp1 : fl (a * y1) = p1) (hz1 : fl (x1 - p1) = z1) :
    flSubAxpyOp fl a ![x0, x1] ![y0, y1] = ![z0, z1] := by
  refine vec_fin_two_eq ?_ ?_
  · rw [flSubAxpyOp_apply]; simp only [Matrix.cons_val_zero]; rw [hp0, hz0]
  · rw [flSubAxpyOp_apply]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [hp1, hz1]

private lemma flDivVecOp_two_eq (fl : ℝ → ℝ) {x0 x1 b z0 z1 : ℝ}
    (hz0 : fl (x0 / b) = z0) (hz1 : fl (x1 / b) = z1) :
    flDivVecOp fl ![x0, x1] b = ![z0, z1] := by
  refine vec_fin_two_eq ?_ ?_
  · rw [flDivVecOp_apply]; simp only [Matrix.cons_val_zero]; exact hz0
  · rw [flDivVecOp_apply]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hz1

private lemma fl_zero_eq {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) : fl 0 = 0 := by
  rw [hfl 0 (inNormalRange_zero p eMin eMax), rnBinade_zero]

private lemma flMulVecOp_cgLanczosMat {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {x0 x1 y0 : ℝ} (hy0 : fl (cgLanczosEpsA p * x0) = y0) (hy0_idem : fl y0 = y0)
    (hx1 : fl x1 = x1) :
    flMulVecOp fl (cgLanczosMat p) ![x0, x1] = ![y0, x1] := by
  have hz0 : fl 0 = 0 := fl_zero_eq hfl
  refine vec_fin_two_eq ?_ ?_
  · rw [flMulVecOp_apply, flDotOp_fin_two, cgLanczosMat_def]
    simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul]
    rw [hy0, hz0, add_zero, hy0_idem]
  · rw [flMulVecOp_apply, flDotOp_fin_two, cgLanczosMat_def]
    simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul]
    rw [hz0, hx1, zero_add, hx1]

private lemma inNormalRange_and_fl_of_bounds {p : ℕ} (hp : 1 ≤ p) {eMin eMax kLo kHi : ℤ}
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    (hlo : eMin ≤ kLo) (hhi : kHi ≤ eMax) {z : ℝ} (hz : (2 : ℝ) ^ kLo ≤ |z|)
    (hrn : |rnBinade p z| = (2 : ℝ) ^ kHi) :
    InNormalRange p eMin eMax z ∧ fl z = rnBinade p z := by
  have h1 : (1 : ℝ) ≤ 2 - machineEps p := by linarith [machineEps_le_one hp]
  have hin : InNormalRange p eMin eMax z := by
    rw [inNormalRange_iff]
    refine Or.inr ⟨(zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlo).trans hz, ?_⟩
    rw [hrn]
    calc (2 : ℝ) ^ kHi ≤ (2 : ℝ) ^ eMax :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhi
      _ = 1 * (2 : ℝ) ^ eMax := (one_mul _).symm
      _ ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  exact ⟨hin, hfl z hin⟩

private lemma fl_of_eq_zpow {p : ℕ} (hp : 1 ≤ p) {eMin eMax k : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) {x : ℝ}
    (hx : x = (2 : ℝ) ^ k) (hlo : eMin ≤ k) (hhi : k ≤ eMax) :
    fl x = x ∧ fl (-x) = -x := by
  subst hx
  have hnorm := isNormalBinaryFloat_zpow_two hp hlo hhi
  exact ⟨fl_eq_self_of_isNormalBinaryFloat hp hfl hnorm,
    fl_eq_self_of_isNormalBinaryFloat hp hfl hnorm.neg⟩

private lemma fl_zpow_add_eq {p : ℕ} (hp : 2 ≤ p) {eMin eMax k : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    (hlo : eMin ≤ k) (hhi : k ≤ eMax) {ε : ℝ} (h0 : 0 ≤ ε)
    (hε : ε ≤ (2 : ℝ) ^ k * unitRoundoff p) :
    fl ((2 : ℝ) ^ k + ε) = (2 : ℝ) ^ k ∧
      fl (ε + (2 : ℝ) ^ k) = (2 : ℝ) ^ k ∧
      fl (-ε - (2 : ℝ) ^ k) = -(2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrn : rnBinade p ((2 : ℝ) ^ k + ε) = (2 : ℝ) ^ k :=
    rnBinade_zpow_two_add_eq_self_of_le hp k h0 hε
  have hz : (2 : ℝ) ^ k ≤ |(2 : ℝ) ^ k + ε| := by rw [abs_of_pos (by linarith)]; linarith
  have hrn_abs : |rnBinade p ((2 : ℝ) ^ k + ε)| = (2 : ℝ) ^ k := by rw [hrn, abs_of_pos hkpos]
  obtain ⟨hin, hfl_eq⟩ := inNormalRange_and_fl_of_bounds (by omega) hfl hlo hhi hz hrn_abs
  have hfl_pos : fl ((2 : ℝ) ^ k + ε) = (2 : ℝ) ^ k := hfl_eq.trans hrn
  refine ⟨hfl_pos, by rwa [add_comm], ?_⟩
  rw [show -ε - (2 : ℝ) ^ k = -((2 : ℝ) ^ k + ε) by ring, hfl _ hin.neg, rnBinade_neg, hrn]

private lemma fl_zpow_sub_eq {p : ℕ} (hp : 2 ≤ p) {eMin eMax k : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    (hlo : eMin ≤ k - 1) (hhi : k ≤ eMax) {ε : ℝ} (h0 : 0 ≤ ε)
    (hε : ε < (2 : ℝ) ^ k * unitRoundoff p / 2) :
    fl ((2 : ℝ) ^ k - ε) = (2 : ℝ) ^ k ∧ fl (ε - (2 : ℝ) ^ k) = -(2 : ℝ) ^ k := by
  have hk1 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (k - 1) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hu_le : unitRoundoff p ≤ 1 / 2 := unitRoundoff_le_half (by omega)
  have hε_lt : ε < (2 : ℝ) ^ (k - 1) := by
    have hkpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    calc ε < (2 : ℝ) ^ k * unitRoundoff p / 2 := hε
      _ = (2 : ℝ) ^ (k - 1) * unitRoundoff p := by rw [hk1]; ring
      _ ≤ (2 : ℝ) ^ (k - 1) * (1 / 2) := mul_le_mul_of_nonneg_left hu_le hkpos.le
      _ < (2 : ℝ) ^ (k - 1) := by linarith
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hz : (2 : ℝ) ^ (k - 1) ≤ |(2 : ℝ) ^ k - ε| := by rw [abs_of_pos (by linarith)]; linarith
  have hrn : rnBinade p ((2 : ℝ) ^ k - ε) = (2 : ℝ) ^ k :=
    rnBinade_zpow_two_sub_eq_self_of_lt hp k h0 hε
  have hrn_abs : |rnBinade p ((2 : ℝ) ^ k - ε)| = (2 : ℝ) ^ k := by rw [hrn, abs_of_pos hkpos]
  obtain ⟨hin, hfl_eq⟩ := inNormalRange_and_fl_of_bounds (by omega) hfl hlo hhi hz hrn_abs
  refine ⟨hfl_eq.trans hrn, ?_⟩
  rw [show ε - (2 : ℝ) ^ k = -((2 : ℝ) ^ k - ε) by ring, hfl _ hin.neg, rnBinade_neg, hrn]

private lemma cgLanczos_fl_dyadics {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    (fl 1 = 1 ∧ fl (-1) = -1) ∧
    (fl (cgLanczosH p) = cgLanczosH p ∧ fl (-cgLanczosH p) = -cgLanczosH p) ∧
    fl (2 * cgLanczosH p) = 2 * cgLanczosH p ∧
    fl (cgLanczosH p ^ 2) = cgLanczosH p ^ 2 ∧
    (fl (cgLanczosInvH p) = cgLanczosInvH p ∧ fl (-cgLanczosInvH p) = -cgLanczosInvH p) ∧
    (fl (cgLanczosInvH p ^ 2) = cgLanczosInvH p ^ 2 ∧
      fl (-cgLanczosInvH p ^ 2) = -cgLanczosInvH p ^ 2) ∧
    fl (-cgLanczosInvH p ^ 3) = -cgLanczosInvH p ^ 3 ∧
    fl (cgLanczosInvH p ^ 4) = cgLanczosInvH p ^ 4 ∧
    (fl (cgLanczosEpsA p) = cgLanczosEpsA p ∧ fl (-cgLanczosEpsA p) = -cgLanczosEpsA p) ∧
    fl (cgLanczosEpsA p)⁻¹ = (cgLanczosEpsA p)⁻¹ ∧
    (fl (unitRoundoff p / 4) = unitRoundoff p / 4 ∧
      fl (-unitRoundoff p / 4) = -unitRoundoff p / 4) ∧
    fl (4 / unitRoundoff p) = 4 / unitRoundoff p ∧
    fl (unitRoundoff p / 4 * cgLanczosH p ^ 2) = unitRoundoff p / 4 * cgLanczosH p ^ 2 ∧
    (fl (cgLanczosEpsA p * cgLanczosInvH p) = cgLanczosEpsA p * cgLanczosInvH p ∧
      fl (-(cgLanczosEpsA p * cgLanczosInvH p)) = -(cgLanczosEpsA p * cgLanczosInvH p)) ∧
    fl (cgLanczosEpsA p * cgLanczosInvH p ^ 2) = cgLanczosEpsA p * cgLanczosInvH p ^ 2 := by
  set s : ℤ := (cgLanczosShift p : ℤ)
  have hs : 2 ≤ cgLanczosShift p := two_le_cgLanczosShift hp
  have h2s := two_mul_cgLanczosShift_bounds p
  have hH2 : cgLanczosH p ^ 2 = (2 : ℝ) ^ (2 * s) := by
    rw [cgLanczosH_eq_zpow, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), two_mul]
  have hh2 : cgLanczosInvH p ^ 2 = (2 : ℝ) ^ (-(2 * s)) := by
    rw [cgLanczosInvH_eq_zpow, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hu4 : unitRoundoff p / 4 = (2 : ℝ) ^ (-((p : ℤ) + 2)) := by
    rw [unitRoundoff_def, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  refine ⟨fl_of_eq_zpow (by omega) hfl (zpow_zero 2).symm (by omega) (by omega),
    fl_of_eq_zpow (by omega) hfl (cgLanczosH_eq_zpow p) (by omega) (by omega),
    (fl_of_eq_zpow (by omega) hfl (k := s + 1) (by
      rw [cgLanczosH_eq_zpow, show (2 : ℝ) * (2 : ℝ) ^ s = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ s by
        norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]) (by omega) (by omega)).1,
    (fl_of_eq_zpow (by omega) hfl hH2 (by omega) (by omega)).1,
    fl_of_eq_zpow (by omega) hfl (cgLanczosInvH_eq_zpow p) (by omega) (by omega),
    fl_of_eq_zpow (by omega) hfl hh2 (by omega) (by omega),
    (fl_of_eq_zpow (by omega) hfl (k := -(3 * s)) (by
      rw [show cgLanczosInvH p ^ 3 = cgLanczosInvH p ^ 2 * cgLanczosInvH p by ring, hh2,
        cgLanczosInvH_eq_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring)
      (by omega) (by omega)).2,
    (fl_of_eq_zpow (by omega) hfl (k := -(4 * s)) (by
      rw [show cgLanczosInvH p ^ 4 = (cgLanczosInvH p ^ 2) ^ 2 by ring, hh2, sq,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring)
      (by omega) (by omega)).1,
    fl_of_eq_zpow (by omega) hfl (cgLanczosEpsA_eq_zpow p) (by omega) (by omega),
    (fl_of_eq_zpow (by omega) hfl (cgLanczosEpsA_inv_eq_zpow p) (by omega) (by omega)).1,
    by simpa only [neg_div] using fl_of_eq_zpow (by omega) hfl hu4 (by omega) (by omega),
    (fl_of_eq_zpow (by omega) hfl (k := (p : ℤ) + 2) (by
      rw [unitRoundoff_def, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring) (by omega) (by omega)).1,
    (fl_of_eq_zpow (by omega) hfl (k := 2 * s - (p : ℤ) - 2) (by
      rw [hu4, hH2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring)
      (by omega) (by omega)).1,
    fl_of_eq_zpow (by omega) hfl (k := -(3 * s + (p : ℤ) + 2)) (by
      rw [cgLanczosEpsA_eq_zpow, cgLanczosInvH_eq_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring) (by omega) (by omega),
    (fl_of_eq_zpow (by omega) hfl (k := -(4 * s + (p : ℤ) + 2)) (by
      rw [cgLanczosEpsA_eq_zpow, hh2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring) (by omega) (by omega)).1⟩

/-- Normal-float representability of `cgLanczosMat p`, `cgLanczosRhs p`, and `0` when the exponent
range covers `[-(4 * s + p + 2), 2 * s + p + 2]`. -/
theorem cgLanczos_inputs_isNormalBinaryFloat {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax) :
    (∀ i j, IsNormalBinaryFloat p eMin eMax (cgLanczosMat p i j)) ∧
    (∀ i, IsNormalBinaryFloat p eMin eMax (cgLanczosRhs p i)) ∧
    (∀ i : Fin 2, IsNormalBinaryFloat p eMin eMax ((0 : Fin 2 → ℝ) i)) := by
  have hs : 2 ≤ cgLanczosShift p := two_le_cgLanczosShift hp
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun _ ↦ isNormalBinaryFloat_zero p eMin eMax⟩
  · rw [cgLanczosMat_def]
    fin_cases i <;> fin_cases j
    · simpa [cgLanczosEpsA_eq_zpow] using isNormalBinaryFloat_zpow_two (p := p) (by omega)
        (k := -(2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2)) (by omega) (by omega)
    · exact isNormalBinaryFloat_zero p eMin eMax
    · exact isNormalBinaryFloat_zero p eMin eMax
    · simpa using isNormalBinaryFloat_zpow_two (p := p) (by omega) (k := 0) (by omega) (by omega)
  · rw [cgLanczosRhs_def]
    fin_cases i
    · simpa using isNormalBinaryFloat_zpow_two (p := p) (by omega) (k := 0) (by omega) (by omega)
    · simpa [cgLanczosH_eq_zpow] using isNormalBinaryFloat_zpow_two (p := p) (by omega)
        (k := (cgLanczosShift p : ℤ)) (by omega) (by omega)

/-- Exact rounding absorption identities governing the four CG steps, two direct Lanczos steps,
and MGS reorthogonalization passes. -/
theorem cgLanczos_rounding_identities {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    let H := cgLanczosH p; let h := cgLanczosInvH p; let epsA := cgLanczosEpsA p
    fl (H ^ 2 + 1) = H ^ 2 ∧ fl (1 + h ^ 2) = 1 ∧ fl (h + h ^ 3) = h ∧
    fl (h - h ^ 3) = h ∧ fl (h ^ 2 + epsA) = h ^ 2 ∧
    fl (1 + epsA * H ^ 2) = 1 ∧ fl (1 - epsA * H ^ 2) = 1 := by
  dsimp only
  set s : ℤ := (cgLanczosShift p : ℤ)
  have hs : 2 ≤ cgLanczosShift p := two_le_cgLanczosShift hp
  have h2s_ge : p + 2 ≤ 2 * cgLanczosShift p := (two_mul_cgLanczosShift_bounds p).1
  have hH2 : cgLanczosH p ^ 2 = (2 : ℝ) ^ (2 * s) := by
    rw [cgLanczosH_eq_zpow, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), two_mul]
  have hh : cgLanczosInvH p = (2 : ℝ) ^ (-s) := cgLanczosInvH_eq_zpow p
  have hh2 : cgLanczosInvH p ^ 2 = (2 : ℝ) ^ (-(2 * s)) := by
    rw [hh, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hh3 : cgLanczosInvH p ^ 3 = (2 : ℝ) ^ (-s) * cgLanczosInvH p ^ 2 := by rw [← hh]; ring
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hh2_le := cgLanczosInvH_sq_le_quarter_unitRoundoff p
  have hh2_le' : ((2 : ℝ) ^ (-s)) ^ 2 ≤ unitRoundoff p / 4 := by rwa [← hh]
  have hh2_pos : 0 < cgLanczosInvH p ^ 2 := sq_pos_of_pos (cgLanczosInvH_pos p)
  have h1_le_H2u : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s) * unitRoundoff p := by
    rw [unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (zpow_zero (2 : ℝ)).symm.trans_le
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  refine ⟨by rw [hH2]; exact (fl_zpow_add_eq hp hfl (by omega) (by omega) (by norm_num)
        h1_le_H2u).1,
    by simpa using (fl_zpow_add_eq hp hfl (k := 0) (by omega) (by omega) hh2_pos.le
        (by simp; linarith)).1,
    by rw [hh3, hh]; exact (fl_zpow_add_eq hp hfl (k := -s) (by omega) (by omega) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1, ?_, ?_,
    by rw [cgLanczosEpsA_mul_sq_H]; simpa using (fl_zpow_add_eq hp hfl (k := 0) (by omega)
        (by omega) (by positivity) (by simp; linarith)).1,
    by rw [cgLanczosEpsA_mul_sq_H]; simpa using (fl_zpow_sub_eq hp hfl (k := 0) (by omega)
        (by omega) (by positivity) (by simp; linarith)).1⟩
  · rw [hh3, hh]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
    exact (fl_zpow_sub_eq hp hfl (k := -s) (by omega) (by omega) (by positivity) (by nlinarith)).1
  · rw [hh2]
    have heps_le : cgLanczosEpsA p ≤ (2 : ℝ) ^ (-(2 * s)) * unitRoundoff p := by
      rw [cgLanczosEpsA_def, hh2]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * s)) := by positivity
      nlinarith
    exact (fl_zpow_add_eq hp hfl (k := -(2 * s)) (by omega) (by omega)
      (cgLanczosEpsA_pos p).le heps_le).1

private lemma cgLanczos_aux_absorptions {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    fl (cgLanczosEpsA p + cgLanczosH p ^ 2) = cgLanczosH p ^ 2 ∧
    fl (1 - cgLanczosEpsA p) = 1 ∧
    fl (cgLanczosH p ^ 2 + (cgLanczosEpsA p)⁻¹) = (cgLanczosEpsA p)⁻¹ ∧
    fl ((cgLanczosEpsA p)⁻¹ + cgLanczosH p ^ 2) = (cgLanczosEpsA p)⁻¹ ∧
    fl (unitRoundoff p / 4 * cgLanczosH p ^ 2 + cgLanczosH p ^ 2) = cgLanczosH p ^ 2 ∧
    fl (cgLanczosEpsA p * cgLanczosInvH p ^ 2 + 1) = 1 ∧
    fl (cgLanczosEpsA p * cgLanczosInvH p - cgLanczosInvH p) = -cgLanczosInvH p ∧
    fl (cgLanczosInvH p - cgLanczosEpsA p * cgLanczosInvH p) = cgLanczosInvH p ∧
    fl (-cgLanczosEpsA p - cgLanczosInvH p ^ 2) = -cgLanczosInvH p ^ 2 ∧
    fl (-cgLanczosInvH p - -cgLanczosInvH p ^ 3) = -cgLanczosInvH p ∧
    fl (cgLanczosInvH p ^ 2 + cgLanczosInvH p ^ 4) = cgLanczosInvH p ^ 2 := by
  set s : ℤ := (cgLanczosShift p : ℤ)
  have hs : 2 ≤ cgLanczosShift p := two_le_cgLanczosShift hp
  have h2s_ge : p + 2 ≤ 2 * cgLanczosShift p := (two_mul_cgLanczosShift_bounds p).1
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hh2_le := cgLanczosInvH_sq_le_quarter_unitRoundoff p
  have heps_pos : 0 < cgLanczosEpsA p := cgLanczosEpsA_pos p
  have heps_lt_one : cgLanczosEpsA p < 1 := cgLanczosEpsA_lt_one hp
  have heps_lt_u2 : cgLanczosEpsA p < unitRoundoff p / 2 := by
    rw [cgLanczosEpsA_def]; nlinarith [unitRoundoff_le_half (p := p) (by omega)]
  have hH2 : cgLanczosH p ^ 2 = (2 : ℝ) ^ (2 * s) := by
    rw [cgLanczosH_eq_zpow, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), two_mul]
  have hh : cgLanczosInvH p = (2 : ℝ) ^ (-s) := cgLanczosInvH_eq_zpow p
  have hh2 : cgLanczosInvH p ^ 2 = (2 : ℝ) ^ (-(2 * s)) := by
    rw [hh, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have h1_le_H2u : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s) * unitRoundoff p := by
    rw [unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (zpow_zero (2 : ℝ)).symm.trans_le
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  have hsub_epsh :
      fl (cgLanczosInvH p - cgLanczosEpsA p * cgLanczosInvH p) = cgLanczosInvH p ∧
        fl (cgLanczosEpsA p * cgLanczosInvH p - cgLanczosInvH p) = -cgLanczosInvH p := by
    have hlt : cgLanczosEpsA p * cgLanczosInvH p < (2 : ℝ) ^ (-s) * unitRoundoff p / 2 := by
      rw [← hh]; nlinarith [cgLanczosInvH_pos p]
    have hsub := fl_zpow_sub_eq hp hfl (k := -s) (by omega) (by omega)
      (mul_nonneg heps_pos.le (cgLanczosInvH_pos p).le) hlt
    rwa [← hh] at hsub
  have hadd_epsInv :
      fl ((cgLanczosEpsA p)⁻¹ + cgLanczosH p ^ 2) = (cgLanczosEpsA p)⁻¹ ∧
        fl (cgLanczosH p ^ 2 + (cgLanczosEpsA p)⁻¹) = (cgLanczosEpsA p)⁻¹ := by
    have hle : cgLanczosH p ^ 2 ≤ (2 : ℝ) ^ (2 * s + (p : ℤ) + 2) * unitRoundoff p := by
      rw [hH2, unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hadd := fl_zpow_add_eq hp hfl (k := 2 * s + (p : ℤ) + 2) (by omega) (by omega)
      (by positivity) hle
    rw [← cgLanczosEpsA_inv_eq_zpow p] at hadd
    exact ⟨hadd.1, hadd.2.1⟩
  refine ⟨by rw [hH2]; exact (fl_zpow_add_eq hp hfl (by omega) (by omega) heps_pos.le
        (by linarith)).2.1,
    by simpa using (fl_zpow_sub_eq hp hfl (k := 0) (by omega) (by omega) heps_pos.le
        (by simpa using heps_lt_u2)).1,
    hadd_epsInv.2, hadd_epsInv.1,
    by rw [hH2]; have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
       exact (fl_zpow_add_eq hp hfl (k := 2 * s) (by omega) (by omega) (by positivity)
         (by nlinarith)).2.1,
    by exact (fl_zpow_add_eq hp hfl (k := 0) (by omega) (by omega) (by positivity)
         (by simp only [zpow_zero, one_mul]; nlinarith)).2.1,
    hsub_epsh.2, hsub_epsh.1, ?_, ?_, ?_⟩
  · have hle : cgLanczosEpsA p ≤ (2 : ℝ) ^ (-(2 * s)) * unitRoundoff p := by
      rw [cgLanczosEpsA_def, hh2]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * s)) := by positivity
      nlinarith
    have hadd := fl_zpow_add_eq hp hfl (k := -(2 * s)) (by omega) (by omega) heps_pos.le hle
    rw [← hh2] at hadd; exact hadd.2.2
  · have hh_pos : 0 < cgLanczosInvH p := cgLanczosInvH_pos p
    have hlt : cgLanczosInvH p ^ 3 < (2 : ℝ) ^ (-s) * unitRoundoff p / 2 := by
      calc cgLanczosInvH p ^ 3 = (2 : ℝ) ^ (-s) * cgLanczosInvH p ^ 2 := by rw [← hh]; ring
        _ ≤ (2 : ℝ) ^ (-s) * (unitRoundoff p / 4) :=
            mul_le_mul_of_nonneg_left hh2_le (by positivity)
        _ < (2 : ℝ) ^ (-s) * unitRoundoff p / 2 := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
            nlinarith
    have hsub := fl_zpow_sub_eq hp hfl (k := -s) (by omega) (by omega) (by positivity) hlt
    rw [← hh] at hsub
    simpa [show -cgLanczosInvH p - -cgLanczosInvH p ^ 3 =
      cgLanczosInvH p ^ 3 - cgLanczosInvH p by ring] using hsub.2
  · rw [hh2]
    have hle : cgLanczosInvH p ^ 4 ≤ (2 : ℝ) ^ (-(2 * s)) * unitRoundoff p := by
      rw [show cgLanczosInvH p ^ 4 = cgLanczosInvH p ^ 2 * cgLanczosInvH p ^ 2 by ring, hh2]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * s)) := by positivity
      have hh2_le' : (2 : ℝ) ^ (-(2 * s)) ≤ unitRoundoff p / 4 := by rwa [← hh2]
      nlinarith
    exact (fl_zpow_add_eq hp hfl (k := -(2 * s)) (by omega) (by omega) (by positivity) hle).1

end RoundingIdentities

/-! ### Four-step Hestenes–Stiefel CG trajectory and two-step direct Lanczos trajectory -/

section SeparationTraces

/-- Complete four-step stored trajectory of Hestenes–Stiefel CG on `(cgLanczosMat p,
cgLanczosRhs p, 0)`, verifying all intermediate iterates `(x_j, r_j, p_j)`, step lengths
`a_0 = 1, a_1 = H ^ 2, a_2 = 4 / u, a_3 = 1`, direction coefficients
`b_1 = h ^ 2, b_2 = H ^ 2, b_3 = 1`, exact convergence `x_4 = (ε_A⁻¹, H)ᵀ = A⁻¹ b`, stored
residual `r_4 = (-u / 4, 0)ᵀ`, and zero normwise relative backward error. -/
theorem cgLanczos_hscg_trace {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    let σ := Equiv.refl (Fin 2)
    let A := cgLanczosMat p
    let b := cgLanczosRhs p
    let H := cgLanczosH p
    let h := cgLanczosInvH p
    let u := unitRoundoff p
    let epsA := cgLanczosEpsA p
    hscgInitRes fl σ A b 0 = ![1, H] ∧
    hscgIter fl σ A b 0 0 = (0, ![1, H], ![1, H]) ∧
    hscgAlpha fl σ A ![1, H] ![1, H] = 1 ∧
    hscgBeta fl σ A ![1, H] ![1, H] = h ^ 2 ∧
    hscgIter fl σ A b 0 1 = (![1, H], ![1, 0], ![1, h]) ∧
    hscgAlpha fl σ A ![1, 0] ![1, h] = H ^ 2 ∧
    hscgBeta fl σ A ![1, 0] ![1, h] = H ^ 2 ∧
    hscgIter fl σ A b 0 2 = (![H ^ 2, 2 * H], ![1, -H], ![H ^ 2, 0]) ∧
    hscgAlpha fl σ A ![1, -H] ![H ^ 2, 0] = 4 / u ∧
    hscgBeta fl σ A ![1, -H] ![H ^ 2, 0] = 1 ∧
    hscgIter fl σ A b 0 3 = (![epsA⁻¹, 2 * H], ![0, -H], ![H ^ 2, -H]) ∧
    hscgAlpha fl σ A ![0, -H] ![H ^ 2, -H] = 1 ∧
    (hscgIter fl σ A b 0 4).1 = ![epsA⁻¹, H] ∧
    (hscgIter fl σ A b 0 4).2.1 = ![-u / 4, 0] ∧
    (hscgIter fl σ A b 0 4).1 = A⁻¹ *ᵥ b ∧
    A *ᵥ (hscgIter fl σ A b 0 4).1 = b ∧
    relBackwardError A (WithLp.toLp 2 b)
      (WithLp.toLp 2 (hscgIter fl σ A b 0 4).1) = 0 := by
  dsimp only
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hH_pos : 0 < cgLanczosH p := cgLanczosH_pos p
  have hh_pos : 0 < cgLanczosInvH p := cgLanczosInvH_pos p
  have heps_pos : 0 < cgLanczosEpsA p := cgLanczosEpsA_pos p
  have hz0 : fl 0 = 0 := fl_zero_eq hfl
  obtain ⟨hfl_1, hfl_H, hfl_2H, hfl_H2, hfl_h, hfl_h2, -, -, hfl_epsA, hfl_epsInv,
    hfl_u4, hfl_4u, hfl_u4H2, -, -⟩ := cgLanczos_fl_dyadics hp heMin heMax hfl
  obtain ⟨hround_H2_1, hround_1_h2, -, -, hround_h2_eps, -, hround_1_sub_u4⟩ :=
    cgLanczos_rounding_identities hp heMin heMax hfl
  obtain ⟨hfl_eps_H2, hfl_1_sub_eps, hfl_H2_epsInv, hfl_epsInv_H2, hfl_u4H2_H2,
    -, -, -, -, -, -⟩ := cgLanczos_aux_absorptions hp heMin heMax hfl
  have hfl_1_H2 : fl (1 + cgLanczosH p ^ 2) = cgLanczosH p ^ 2 := by rwa [add_comm]
  have hfl_eps_h2 : fl (cgLanczosEpsA p + cgLanczosInvH p ^ 2) = cgLanczosInvH p ^ 2 := by
    rwa [add_comm]
  have hfl_1_sub_u4 : fl (1 - unitRoundoff p / 4) = 1 := by
    simpa [cgLanczosEpsA_mul_sq_H] using hround_1_sub_u4
  -- Algebraic identities
  have hH2_div_H2 : cgLanczosH p ^ 2 / cgLanczosH p ^ 2 = 1 :=
    div_self (pow_ne_zero 2 hH_pos.ne')
  have h1_div_H2 : 1 / cgLanczosH p ^ 2 = cgLanczosInvH p ^ 2 := by
    rw [one_div, ← inv_pow, cgLanczosInvH_def]
  have h1_div_h2 : 1 / cgLanczosInvH p ^ 2 = cgLanczosH p ^ 2 := by
    rw [one_div, cgLanczosInvH_def, inv_pow, inv_inv]
  have hh2_mul_H : cgLanczosInvH p ^ 2 * cgLanczosH p = cgLanczosInvH p := by
    calc cgLanczosInvH p ^ 2 * cgLanczosH p =
          cgLanczosInvH p * (cgLanczosInvH p * cgLanczosH p) := by ring
      _ = cgLanczosInvH p := by rw [cgLanczosInvH_mul_cgLanczosH, mul_one]
  have hH2_mul_h : cgLanczosH p ^ 2 * cgLanczosInvH p = cgLanczosH p := by
    calc cgLanczosH p ^ 2 * cgLanczosInvH p =
          cgLanczosH p * (cgLanczosH p * cgLanczosInvH p) := by ring
      _ = cgLanczosH p := by rw [cgLanczosH_mul_cgLanczosInvH, mul_one]
  have hH2_mul_eps : cgLanczosH p ^ 2 * cgLanczosEpsA p = unitRoundoff p / 4 := by
    rw [mul_comm]; exact cgLanczosEpsA_mul_sq_H p
  have h4u_mul_H2 : 4 / unitRoundoff p * cgLanczosH p ^ 2 = (cgLanczosEpsA p)⁻¹ := by
    rw [cgLanczosEpsA_def]
    have hh2_inv : (cgLanczosInvH p ^ 2)⁻¹ = cgLanczosH p ^ 2 := by
      rw [cgLanczosInvH_def, inv_pow, inv_inv]
    calc 4 / unitRoundoff p * cgLanczosH p ^ 2 =
          (cgLanczosInvH p ^ 2)⁻¹ * (4 / unitRoundoff p) := by rw [hh2_inv, mul_comm]
      _ = (cgLanczosInvH p ^ 2 * unitRoundoff p / 4)⁻¹ := by
          field_simp [hh_pos.ne', hu_pos.ne']
  have h4u_mul_u4 : 4 / unitRoundoff p * (unitRoundoff p / 4) = 1 := by
    field_simp [hu_pos.ne']
  -- Step 0 initialization
  have h0_eq : (0 : Fin 2 → ℝ) = ![0, 0] := vec_fin_two_eq rfl rfl
  have hq_zero : flMulVecOp fl (cgLanczosMat p) 0 = ![0, 0] := by
    rw [h0_eq]; exact flMulVecOp_cgLanczosMat hfl (by rw [mul_zero, hz0]) hz0 hz0
  have hinit : hscgInitRes fl (Equiv.refl (Fin 2)) (cgLanczosMat p) (cgLanczosRhs p) 0 =
      ![1, cgLanczosH p] := by
    rw [hscgInitRes_def, flMulVecPermOp_refl, hq_zero, cgLanczosRhs_def]
    refine vec_fin_two_eq ?_ ?_
    · rw [flSubVecOp_apply]; simp only [Matrix.cons_val_zero, sub_zero]; exact hfl_1.1
    · rw [flSubVecOp_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]; exact hfl_H.1
  have hiter0 : hscgIter fl (Equiv.refl (Fin 2)) (cgLanczosMat p) (cgLanczosRhs p) 0 0 =
      (0, ![1, cgLanczosH p], ![1, cgLanczosH p]) := by
    rw [hscgIter_zero, hinit]
  -- Step 0 -> 1
  have hr0_ne : (![1, cgLanczosH p] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  have hq0 : flMulVecOp fl (cgLanczosMat p) ![1, cgLanczosH p] =
      ![cgLanczosEpsA p, cgLanczosH p] :=
    flMulVecOp_cgLanczosMat hfl (by rw [mul_one, hfl_epsA.1]) hfl_epsA.1 hfl_H.1
  have hrr0 : flDotOp fl ![1, cgLanczosH p] ![1, cgLanczosH p] = cgLanczosH p ^ 2 :=
    flDotOp_two_eq fl (by rw [mul_one, hfl_1.1]) (by rw [← sq, hfl_H2]) hfl_1_H2
  have hqp0 : flDotOp fl ![cgLanczosEpsA p, cgLanczosH p] ![1, cgLanczosH p] =
      cgLanczosH p ^ 2 :=
    flDotOp_two_eq fl (by rw [mul_one, hfl_epsA.1]) (by rw [← sq, hfl_H2]) hfl_eps_H2
  have ha0 : hscgAlpha fl (Equiv.refl (Fin 2)) (cgLanczosMat p)
      ![1, cgLanczosH p] ![1, cgLanczosH p] = 1 := by
    rw [hscgAlpha_def, flMulVecPermOp_refl, flDotPermOp_refl, flDotPermOp_refl, hq0, hrr0, hqp0,
      hH2_div_H2, hfl_1.1]
  have hx1 : flAxpyOp fl 1 0 ![1, cgLanczosH p] = ![1, cgLanczosH p] := by
    rw [h0_eq]
    exact flAxpyOp_two_eq fl (by rw [one_mul, hfl_1.1]) (by rw [zero_add, hfl_1.1])
      (by rw [one_mul, hfl_H.1]) (by rw [zero_add, hfl_H.1])
  have hr1 : flSubAxpyOp fl 1 ![1, cgLanczosH p] ![cgLanczosEpsA p, cgLanczosH p] = ![1, 0] :=
    flSubAxpyOp_two_eq fl (by rw [one_mul, hfl_epsA.1]) hfl_1_sub_eps
      (by rw [one_mul, hfl_H.1]) (by rw [sub_self, hz0])
  have hrr1 : flDotOp fl ![1, 0] ![1, 0] = 1 :=
    flDotOp_two_eq fl (by rw [mul_one, hfl_1.1]) (by rw [mul_zero, hz0])
      (by rw [add_zero, hfl_1.1])
  have hb1 : hscgBeta fl (Equiv.refl (Fin 2)) (cgLanczosMat p)
      ![1, cgLanczosH p] ![1, cgLanczosH p] = cgLanczosInvH p ^ 2 := by
    rw [hscgBeta_def, ha0, flMulVecPermOp_refl, hq0, hr1, flDotPermOp_refl, flDotPermOp_refl,
      hrr1, hrr0, h1_div_H2, hfl_h2.1]
  have hp1 : flAxpyOp fl (cgLanczosInvH p ^ 2) ![1, 0] ![1, cgLanczosH p] =
      ![1, cgLanczosInvH p] :=
    flAxpyOp_two_eq fl (by rw [mul_one, hfl_h2.1]) hround_1_h2
      (by rw [hh2_mul_H, hfl_h.1]) (by rw [zero_add, hfl_h.1])
  have hiter1 : hscgIter fl (Equiv.refl (Fin 2)) (cgLanczosMat p) (cgLanczosRhs p) 0 1 =
      (![1, cgLanczosH p], ![1, 0], ![1, cgLanczosInvH p]) := by
    rw [hscgIter_succ, hiter0, hscgStep_of_ne_zero _ _ _ _ _ hr0_ne, hscgStepRaw_def, ha0, hb1,
      flMulVecPermOp_refl, hq0, hx1, hr1, hp1]
  -- Step 1 -> 2
  have hr1_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  have hq1 : flMulVecOp fl (cgLanczosMat p) ![1, cgLanczosInvH p] =
      ![cgLanczosEpsA p, cgLanczosInvH p] :=
    flMulVecOp_cgLanczosMat hfl (by rw [mul_one, hfl_epsA.1]) hfl_epsA.1 hfl_h.1
  have hqp1 : flDotOp fl ![cgLanczosEpsA p, cgLanczosInvH p] ![1, cgLanczosInvH p] =
      cgLanczosInvH p ^ 2 :=
    flDotOp_two_eq fl (by rw [mul_one, hfl_epsA.1]) (by rw [← sq, hfl_h2.1]) hfl_eps_h2
  have ha1 : hscgAlpha fl (Equiv.refl (Fin 2)) (cgLanczosMat p) ![1, 0] ![1, cgLanczosInvH p] =
      cgLanczosH p ^ 2 := by
    rw [hscgAlpha_def, flMulVecPermOp_refl, flDotPermOp_refl, flDotPermOp_refl, hq1, hrr1, hqp1,
      h1_div_h2, hfl_H2]
  have hx2 : flAxpyOp fl (cgLanczosH p ^ 2) ![1, cgLanczosH p] ![1, cgLanczosInvH p] =
      ![cgLanczosH p ^ 2, 2 * cgLanczosH p] :=
    flAxpyOp_two_eq fl (by rw [mul_one, hfl_H2]) hfl_1_H2
      (by rw [hH2_mul_h, hfl_H.1]) (by rw [← two_mul, hfl_2H])
  have hr2 : flSubAxpyOp fl (cgLanczosH p ^ 2) ![1, 0] ![cgLanczosEpsA p, cgLanczosInvH p] =
      ![1, -cgLanczosH p] :=
    flSubAxpyOp_two_eq fl (by rw [hH2_mul_eps, hfl_u4.1]) hfl_1_sub_u4
      (by rw [hH2_mul_h, hfl_H.1]) (by rw [zero_sub, hfl_H.2])
  have hrr2 : flDotOp fl ![1, -cgLanczosH p] ![1, -cgLanczosH p] = cgLanczosH p ^ 2 :=
    flDotOp_two_eq fl (by rw [mul_one, hfl_1.1]) (by rw [neg_mul_neg, ← sq, hfl_H2]) hfl_1_H2
  have hb2 : hscgBeta fl (Equiv.refl (Fin 2)) (cgLanczosMat p) ![1, 0] ![1, cgLanczosInvH p] =
      cgLanczosH p ^ 2 := by
    rw [hscgBeta_def, ha1, flMulVecPermOp_refl, hq1, hr2, flDotPermOp_refl, flDotPermOp_refl,
      hrr2, hrr1, div_one, hfl_H2]
  have hp2 : flAxpyOp fl (cgLanczosH p ^ 2) ![1, -cgLanczosH p] ![1, cgLanczosInvH p] =
      ![cgLanczosH p ^ 2, 0] :=
    flAxpyOp_two_eq fl (by rw [mul_one, hfl_H2]) hfl_1_H2
      (by rw [hH2_mul_h, hfl_H.1]) (by rw [neg_add_cancel, hz0])
  have hiter2 : hscgIter fl (Equiv.refl (Fin 2)) (cgLanczosMat p) (cgLanczosRhs p) 0 2 =
      (![cgLanczosH p ^ 2, 2 * cgLanczosH p], ![1, -cgLanczosH p], ![cgLanczosH p ^ 2, 0]) := by
    rw [hscgIter_succ, hiter1, hscgStep_of_ne_zero _ _ _ _ _ hr1_ne, hscgStepRaw_def, ha1, hb2,
      flMulVecPermOp_refl, hq1, hx2, hr2, hp2]
  -- Step 2 -> 3
  have hr2_ne : (![1, -cgLanczosH p] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  have hq2 : flMulVecOp fl (cgLanczosMat p) ![cgLanczosH p ^ 2, 0] = ![unitRoundoff p / 4, 0] :=
    flMulVecOp_cgLanczosMat hfl (by rw [cgLanczosEpsA_mul_sq_H, hfl_u4.1]) hfl_u4.1 hz0
  have hqp2 : flDotOp fl ![unitRoundoff p / 4, 0] ![cgLanczosH p ^ 2, 0] =
      unitRoundoff p / 4 * cgLanczosH p ^ 2 :=
    flDotOp_two_eq fl hfl_u4H2 (by rw [mul_zero, hz0]) (by rw [add_zero, hfl_u4H2])
  have ha2_div : cgLanczosH p ^ 2 / (unitRoundoff p / 4 * cgLanczosH p ^ 2) =
      4 / unitRoundoff p := by
    field_simp [hu_pos.ne', hH_pos.ne']
  have ha2 : hscgAlpha fl (Equiv.refl (Fin 2)) (cgLanczosMat p)
      ![1, -cgLanczosH p] ![cgLanczosH p ^ 2, 0] = 4 / unitRoundoff p := by
    rw [hscgAlpha_def, flMulVecPermOp_refl, flDotPermOp_refl, flDotPermOp_refl, hq2, hrr2, hqp2,
      ha2_div, hfl_4u]
  have hx3 : flAxpyOp fl (4 / unitRoundoff p)
      ![cgLanczosH p ^ 2, 2 * cgLanczosH p] ![cgLanczosH p ^ 2, 0] =
      ![(cgLanczosEpsA p)⁻¹, 2 * cgLanczosH p] :=
    flAxpyOp_two_eq fl (by rw [h4u_mul_H2, hfl_epsInv]) hfl_H2_epsInv
      (by rw [mul_zero, hz0]) (by rw [add_zero, hfl_2H])
  have hr3 : flSubAxpyOp fl (4 / unitRoundoff p) ![1, -cgLanczosH p] ![unitRoundoff p / 4, 0] =
      ![0, -cgLanczosH p] :=
    flSubAxpyOp_two_eq fl (by rw [h4u_mul_u4, hfl_1.1]) (by rw [sub_self, hz0])
      (by rw [mul_zero, hz0]) (by rw [sub_zero, hfl_H.2])
  have hrr3 : flDotOp fl ![0, -cgLanczosH p] ![0, -cgLanczosH p] = cgLanczosH p ^ 2 :=
    flDotOp_two_eq fl (by rw [mul_zero, hz0]) (by rw [neg_mul_neg, ← sq, hfl_H2])
      (by rw [zero_add, hfl_H2])
  have hb3 : hscgBeta fl (Equiv.refl (Fin 2)) (cgLanczosMat p)
      ![1, -cgLanczosH p] ![cgLanczosH p ^ 2, 0] = 1 := by
    rw [hscgBeta_def, ha2, flMulVecPermOp_refl, hq2, hr3, flDotPermOp_refl, flDotPermOp_refl,
      hrr3, hrr2, hH2_div_H2, hfl_1.1]
  have hp3 : flAxpyOp fl 1 ![0, -cgLanczosH p] ![cgLanczosH p ^ 2, 0] =
      ![cgLanczosH p ^ 2, -cgLanczosH p] :=
    flAxpyOp_two_eq fl (by rw [one_mul, hfl_H2]) (by rw [zero_add, hfl_H2])
      (by rw [mul_zero, hz0]) (by rw [add_zero, hfl_H.2])
  have hiter3 : hscgIter fl (Equiv.refl (Fin 2)) (cgLanczosMat p) (cgLanczosRhs p) 0 3 =
      (![(cgLanczosEpsA p)⁻¹, 2 * cgLanczosH p], ![0, -cgLanczosH p],
        ![cgLanczosH p ^ 2, -cgLanczosH p]) := by
    rw [hscgIter_succ, hiter2, hscgStep_of_ne_zero _ _ _ _ _ hr2_ne, hscgStepRaw_def, ha2, hb3,
      flMulVecPermOp_refl, hq2, hx3, hr3, hp3]
  -- Step 3 -> 4
  have hr3_ne : (![0, -cgLanczosH p] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_eq_zero] at this
    exact hH_pos.ne' this
  have hq3 : flMulVecOp fl (cgLanczosMat p) ![cgLanczosH p ^ 2, -cgLanczosH p] =
      ![unitRoundoff p / 4, -cgLanczosH p] :=
    flMulVecOp_cgLanczosMat hfl (by rw [cgLanczosEpsA_mul_sq_H, hfl_u4.1]) hfl_u4.1 hfl_H.2
  have hqp3 : flDotOp fl ![unitRoundoff p / 4, -cgLanczosH p]
      ![cgLanczosH p ^ 2, -cgLanczosH p] = cgLanczosH p ^ 2 :=
    flDotOp_two_eq fl hfl_u4H2 (by rw [neg_mul_neg, ← sq, hfl_H2]) hfl_u4H2_H2
  have ha3 : hscgAlpha fl (Equiv.refl (Fin 2)) (cgLanczosMat p)
      ![0, -cgLanczosH p] ![cgLanczosH p ^ 2, -cgLanczosH p] = 1 := by
    rw [hscgAlpha_def, flMulVecPermOp_refl, flDotPermOp_refl, flDotPermOp_refl, hq3, hrr3, hqp3,
      hH2_div_H2, hfl_1.1]
  have hx4 : flAxpyOp fl 1 ![(cgLanczosEpsA p)⁻¹, 2 * cgLanczosH p]
      ![cgLanczosH p ^ 2, -cgLanczosH p] = ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] :=
    flAxpyOp_two_eq fl (by rw [one_mul, hfl_H2]) hfl_epsInv_H2
      (by rw [one_mul, hfl_H.2]) (by rw [show 2 * cgLanczosH p + -cgLanczosH p =
        cgLanczosH p by ring, hfl_H.1])
  have hr4 : flSubAxpyOp fl 1 ![0, -cgLanczosH p] ![unitRoundoff p / 4, -cgLanczosH p] =
      ![-unitRoundoff p / 4, 0] :=
    flSubAxpyOp_two_eq fl (by rw [one_mul, hfl_u4.1])
      (by rw [zero_sub, show -(unitRoundoff p / 4) = -unitRoundoff p / 4 by ring, hfl_u4.2])
      (by rw [one_mul, hfl_H.2]) (by rw [sub_self, hz0])
  have hiter4_x :
      (hscgIter fl (Equiv.refl (Fin 2)) (cgLanczosMat p) (cgLanczosRhs p) 0 4).1 =
        ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] := by
    rw [hscgIter_succ, hiter3, hscgStep_of_ne_zero _ _ _ _ _ hr3_ne, hscgStepRaw_fst, ha3, hx4]
  have hiter4_r :
      (hscgIter fl (Equiv.refl (Fin 2)) (cgLanczosMat p) (cgLanczosRhs p) 0 4).2.1 =
        ![-unitRoundoff p / 4, 0] := by
    rw [hscgIter_succ, hiter3, hscgStep_of_ne_zero _ _ _ _ _ hr3_ne, hscgStepRaw_snd_fst, ha3,
      flMulVecPermOp_refl, hq3, hr4]
  -- Exact residual and zero normwise relative backward error
  have hx4_sol : ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] =
      (cgLanczosMat p)⁻¹ *ᵥ cgLanczosRhs p :=
    (cgLanczosMat_inv_mulVec_rhs p).symm
  have hAx4 : cgLanczosMat p *ᵥ ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] = cgLanczosRhs p := by
    rw [cgLanczosMat_def, cgLanczosRhs_def]
    refine vec_fin_two_eq ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_inv_cancel₀ heps_pos.ne']
  have hbE_ne : (WithLp.toLp 2 (cgLanczosRhs p) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro hb0
    have h0 := congrFun (congrArg WithLp.ofLp hb0) 0
    simp [cgLanczosRhs_def] at h0
  have hden_pos : 0 < ‖cgLanczosMat p‖ *
      ‖(WithLp.toLp 2 ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] : EuclideanSpace ℝ (Fin 2))‖ +
      ‖(WithLp.toLp 2 (cgLanczosRhs p) : EuclideanSpace ℝ (Fin 2))‖ := by
    have hb_pos : 0 < ‖(WithLp.toLp 2 (cgLanczosRhs p) : EuclideanSpace ℝ (Fin 2))‖ :=
      norm_pos_iff.mpr hbE_ne
    have hnn : 0 ≤ ‖cgLanczosMat p‖ *
        ‖(WithLp.toLp 2 ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] : EuclideanSpace ℝ (Fin 2))‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith only [hb_pos, hnn]
  have hrel_zero : relBackwardError (cgLanczosMat p) (WithLp.toLp 2 (cgLanczosRhs p))
      (WithLp.toLp 2 ![(cgLanczosEpsA p)⁻¹, cgLanczosH p]) = 0 := by
    rw [relBackwardError_of_pos _ _ _ hden_pos]
    have hsub : (WithLp.toLp 2 (cgLanczosRhs p) : EuclideanSpace ℝ (Fin 2)) -
        (cgLanczosMat p).toEuclideanLin
          (WithLp.toLp 2 ![(cgLanczosEpsA p)⁻¹, cgLanczosH p]) = 0 := by
      apply WithLp.ofLp_injective 2
      change cgLanczosRhs p - cgLanczosMat p *ᵥ ![(cgLanczosEpsA p)⁻¹, cgLanczosH p] = 0
      rw [hAx4, sub_self]
    rw [hsub, norm_zero, zero_div]
  rw [hiter4_x]
  exact ⟨hinit, hiter0, ha0, hb1, hiter1, ha1, hb2, hiter2, ha2, hb3, hiter3, ha3, rfl,
    hiter4_r, hx4_sol, hAx4, hrel_zero⟩

/-- Complete two-step direct Lanczos trajectory on `(cgLanczosMat p, cgLanczosRhs p)`, computing
`β_1 = H`, `v_1 = (h, 1)ᵀ`, `(α_1, β_2, z_1, v_2) = (1, h, (-h, 0)ᵀ, (-1, 0)ᵀ)`,
`(α_2, β_3, z_2, v_3) = (h ^ 2, h, (0, -h)ᵀ, (0, -1)ᵀ)`, the singular tridiagonal matrix
`T_2 = [[1, h], [h, h ^ 2]]`, its range `{z | z_2 = h z_1}`, and inconsistency of
`T_2 y = H e_1`. -/
theorem cgLanczos_lanczos_trace {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    let A := cgLanczosMat p; let b := cgLanczosRhs p
    let H := cgLanczosH p; let h := cgLanczosInvH p
    let T2 := lanczosTridiag ![1, h ^ 2] ![0, h]
    lanczosInit fl b = (H, ![h, 1]) ∧
    lanczosStep fl A 0 ![h, 1] H = (1, h, ![-h, 0], ![-1, 0]) ∧
    lanczosStep fl A ![h, 1] ![-1, 0] h = (h ^ 2, h, ![0, -h], ![0, -1]) ∧
    T2.det = 0 ∧
    (∀ z : Fin 2 → ℝ, (∃ y : Fin 2 → ℝ, T2 *ᵥ y = z) ↔ z 1 = h * z 0) ∧
    ¬ ∃ y : Fin 2 → ℝ, T2 *ᵥ y = H • Pi.single 0 (1 : ℝ) := by
  dsimp only
  have hH_pos : 0 < cgLanczosH p := cgLanczosH_pos p
  have hh_pos : 0 < cgLanczosInvH p := cgLanczosInvH_pos p
  have hz0 : fl 0 = 0 := fl_zero_eq hfl
  have h0_eq : (0 : Fin 2 → ℝ) = ![0, 0] := vec_fin_two_eq rfl rfl
  obtain ⟨hfl_1, hfl_H, -, hfl_H2, hfl_h, hfl_h2, -, -, hfl_epsA, -, -, -, -,
    hfl_eps_h, hfl_eps_h2⟩ := cgLanczos_fl_dyadics hp heMin heMax hfl
  obtain ⟨hround_H2_1, -, -, -, -, -, -⟩ := cgLanczos_rounding_identities hp heMin heMax hfl
  obtain ⟨-, -, -, -, -, hfl_epsh2_1, hfl_epsh_sub_h, -, hfl_neg_eps_sub_h2, -, -⟩ :=
    cgLanczos_aux_absorptions hp heMin heMax hfl
  have hfl_1_H2 : fl (1 + cgLanczosH p ^ 2) = cgLanczosH p ^ 2 := by rwa [add_comm]
  -- Initial normalization
  have hrho0 : flDotOp fl (cgLanczosRhs p) (cgLanczosRhs p) = cgLanczosH p ^ 2 := by
    rw [cgLanczosRhs_def]
    exact flDotOp_two_eq fl (by rw [mul_one, hfl_1.1]) (by rw [← sq, hfl_H2]) hfl_1_H2
  have hbeta1 : fl (Real.sqrt (cgLanczosH p ^ 2)) = cgLanczosH p := by
    rw [Real.sqrt_sq hH_pos.le, hfl_H.1]
  have hinit_lan : lanczosInit fl (cgLanczosRhs p) =
      (cgLanczosH p, ![cgLanczosInvH p, 1]) := by
    rw [lanczosInit_def, hrho0, hbeta1,
      ite_eq_right_iff.mpr fun h0 ↦ False.elim (hH_pos.ne' h0)]
    congr 1
    rw [cgLanczosRhs_def]
    exact flDivVecOp_two_eq fl
      (by rw [one_div, ← cgLanczosInvH_def, hfl_h.1])
      (by rw [div_self hH_pos.ne', hfl_1.1])
  -- Step 1
  have hq1 : flMulVecOp fl (cgLanczosMat p) ![cgLanczosInvH p, 1] =
      ![cgLanczosEpsA p * cgLanczosInvH p, 1] :=
    flMulVecOp_cgLanczosMat hfl hfl_eps_h.1 hfl_eps_h.1 hfl_1.1
  have hw1 : flSubAxpyOp fl (cgLanczosH p) ![cgLanczosEpsA p * cgLanczosInvH p, 1] 0 =
      ![cgLanczosEpsA p * cgLanczosInvH p, 1] := by
    rw [h0_eq]
    exact flSubAxpyOp_two_eq fl (by rw [mul_zero, hz0]) (by rw [sub_zero, hfl_eps_h.1])
      (by rw [mul_zero, hz0]) (by rw [sub_zero, hfl_1.1])
  have halpha1 : flDotOp fl ![cgLanczosInvH p, 1] ![cgLanczosEpsA p * cgLanczosInvH p, 1] = 1 :=
    flDotOp_two_eq fl
      (by rw [show cgLanczosInvH p * (cgLanczosEpsA p * cgLanczosInvH p) =
        cgLanczosEpsA p * cgLanczosInvH p ^ 2 by ring, hfl_eps_h2])
      (by rw [mul_one, hfl_1.1]) hfl_epsh2_1
  have hz1 : flSubAxpyOp fl 1 ![cgLanczosEpsA p * cgLanczosInvH p, 1]
      ![cgLanczosInvH p, 1] = ![-cgLanczosInvH p, 0] :=
    flSubAxpyOp_two_eq fl (by rw [one_mul, hfl_h.1]) hfl_epsh_sub_h
      (by rw [one_mul, hfl_1.1]) (by rw [sub_self, hz0])
  have hrho1 : flDotOp fl ![-cgLanczosInvH p, 0] ![-cgLanczosInvH p, 0] =
      cgLanczosInvH p ^ 2 :=
    flDotOp_two_eq fl (by rw [neg_mul_neg, ← sq, hfl_h2.1]) (by rw [mul_zero, hz0])
      (by rw [add_zero, hfl_h2.1])
  have hbeta2 : fl (Real.sqrt (cgLanczosInvH p ^ 2)) = cgLanczosInvH p := by
    rw [Real.sqrt_sq hh_pos.le, hfl_h.1]
  have hv2 : flDivVecOp fl ![-cgLanczosInvH p, 0] (cgLanczosInvH p) = ![-1, 0] :=
    flDivVecOp_two_eq fl (by rw [neg_div, div_self hh_pos.ne', hfl_1.2])
      (by rw [zero_div, hz0])
  have hstep1 : lanczosStep fl (cgLanczosMat p) 0 ![cgLanczosInvH p, 1] (cgLanczosH p) =
      (1, cgLanczosInvH p, ![-cgLanczosInvH p, 0], ![-1, 0]) := by
    rw [lanczosStep_def]; dsimp only
    rw [hq1, hw1, halpha1, hz1, hrho1, hbeta2,
      ite_eq_right_iff.mpr fun h0 ↦ False.elim (hh_pos.ne' h0), hv2]
  -- Step 2
  have hq2 : flMulVecOp fl (cgLanczosMat p) ![-1, 0] = ![-cgLanczosEpsA p, 0] :=
    flMulVecOp_cgLanczosMat hfl (by rw [mul_neg_one, hfl_epsA.2]) hfl_epsA.2 hz0
  have hw2 : flSubAxpyOp fl (cgLanczosInvH p) ![-cgLanczosEpsA p, 0] ![cgLanczosInvH p, 1] =
      ![-cgLanczosInvH p ^ 2, -cgLanczosInvH p] :=
    flSubAxpyOp_two_eq fl (by rw [← sq, hfl_h2.1]) hfl_neg_eps_sub_h2
      (by rw [mul_one, hfl_h.1]) (by rw [zero_sub, hfl_h.2])
  have halpha2 : flDotOp fl ![-1, 0] ![-cgLanczosInvH p ^ 2, -cgLanczosInvH p] =
      cgLanczosInvH p ^ 2 :=
    flDotOp_two_eq fl (by rw [neg_one_mul, neg_neg, hfl_h2.1]) (by rw [zero_mul, hz0])
      (by rw [add_zero, hfl_h2.1])
  have hz2 : flSubAxpyOp fl (cgLanczosInvH p ^ 2)
      ![-cgLanczosInvH p ^ 2, -cgLanczosInvH p] ![-1, 0] = ![0, -cgLanczosInvH p] :=
    flSubAxpyOp_two_eq fl (by rw [mul_neg_one, hfl_h2.2]) (by rw [sub_self, hz0])
      (by rw [mul_zero, hz0]) (by rw [sub_zero, hfl_h.2])
  have hrho2 : flDotOp fl ![0, -cgLanczosInvH p] ![0, -cgLanczosInvH p] =
      cgLanczosInvH p ^ 2 :=
    flDotOp_two_eq fl (by rw [mul_zero, hz0]) (by rw [neg_mul_neg, ← sq, hfl_h2.1])
      (by rw [zero_add, hfl_h2.1])
  have hv3 : flDivVecOp fl ![0, -cgLanczosInvH p] (cgLanczosInvH p) = ![0, -1] :=
    flDivVecOp_two_eq fl (by rw [zero_div, hz0])
      (by rw [neg_div, div_self hh_pos.ne', hfl_1.2])
  have hstep2 : lanczosStep fl (cgLanczosMat p) ![cgLanczosInvH p, 1] ![-1, 0]
      (cgLanczosInvH p) = (cgLanczosInvH p ^ 2, cgLanczosInvH p, ![0, -cgLanczosInvH p],
        ![0, -1]) := by
    rw [lanczosStep_def]; dsimp only
    rw [hq2, hw2, halpha2, hz2, hrho2, hbeta2,
      ite_eq_right_iff.mpr fun h0 ↦ False.elim (hh_pos.ne' h0), hv3]
  -- Singularity, range, and Galerkin inconsistency of T2
  set T2 := lanczosTridiag ![1, cgLanczosInvH p ^ 2] ![0, cgLanczosInvH p]
  have hT2_det : T2.det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [T2, lanczosTridiag_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
    norm_num; ring
  have hT2_range : ∀ z : Fin 2 → ℝ,
      (∃ y : Fin 2 → ℝ, T2 *ᵥ y = z) ↔ z 1 = cgLanczosInvH p * z 0 := by
    intro z
    constructor
    · rintro ⟨y, rfl⟩
      simp only [T2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lanczosTridiag_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one]
      norm_num; ring
    · intro hz
      refine ⟨![z 0, 0], vec_fin_two_eq ?_ ?_⟩
      · simp [T2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lanczosTridiag_apply]
      · simp [T2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lanczosTridiag_apply, hz]
  have hT2_incons : ¬ ∃ y : Fin 2 → ℝ, T2 *ᵥ y = cgLanczosH p • Pi.single 0 (1 : ℝ) := by
    rw [hT2_range]
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_one, mul_zero, cgLanczosInvH_mul_cgLanczosH]
    norm_num
  exact ⟨hinit_lan, hstep1, hstep2, hT2_det, hT2_range, hT2_incons⟩

/-- Exact characterization of the exponent-range hypothesis `[eMin, eMax]`: the bounds
`eMin ≤ -(4 * s + p + 2)` and `2 * s + p + 2 ≤ eMax` hold if and only if the Lanczos step-one
inner-product summand `h * (ε_A * h)` and the CG step-three update product `(4 / u) * H ^ 2` both
lie in `InNormalRange p eMin eMax`. -/
theorem cgLanczos_exponentRange_iff {p : ℕ} (hp : 2 ≤ p) (eMin eMax : ℤ) :
    (eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2) ∧
      2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax) ↔
    (InNormalRange p eMin eMax (cgLanczosInvH p * (cgLanczosEpsA p * cgLanczosInvH p)) ∧
      InNormalRange p eMin eMax (4 / unitRoundoff p * cgLanczosH p ^ 2)) := by
  set s : ℤ := (cgLanczosShift p : ℤ)
  have hprod_lo : cgLanczosInvH p * (cgLanczosEpsA p * cgLanczosInvH p) =
      (2 : ℝ) ^ (-(4 * s + (p : ℤ) + 2)) := by
    rw [cgLanczosInvH_eq_zpow, cgLanczosEpsA_eq_zpow]
    calc (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ (-(2 * s + (p : ℤ) + 2)) * (2 : ℝ) ^ (-s))
        = (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (-(2 * s + (p : ℤ) + 2) + -s) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = (2 : ℝ) ^ (-s + (-(2 * s + (p : ℤ) + 2) + -s)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = (2 : ℝ) ^ (-(4 * s + (p : ℤ) + 2)) := by congr 1; ring
  have hprod_hi : 4 / unitRoundoff p * cgLanczosH p ^ 2 =
      (2 : ℝ) ^ (2 * s + (p : ℤ) + 2) := by
    rw [unitRoundoff_def, cgLanczosH_eq_zpow, sq,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  rw [hprod_lo, hprod_hi]
  constructor
  · rintro ⟨heMin, heMax⟩
    have hs : 2 ≤ cgLanczosShift p := two_le_cgLanczosShift hp
    exact ⟨(isNormalBinaryFloat_zpow_two (by omega) heMin (by omega)).inNormalRange (by omega),
      (isNormalBinaryFloat_zpow_two (by omega) (by omega) heMax).inNormalRange (by omega)⟩
  · rintro ⟨hlo, hhi⟩
    rw [inNormalRange_iff] at hlo hhi
    have hpos_lo : (2 : ℝ) ^ (-(4 * s + (p : ℤ) + 2)) ≠ 0 := by positivity
    have hpos_hi : (2 : ℝ) ^ (2 * s + (p : ℤ) + 2) ≠ 0 := by positivity
    rcases hlo with h0 | ⟨hlo_le, -⟩
    · exact False.elim (hpos_lo h0)
    · rcases hhi with h0 | ⟨-, hhi_le⟩
      · exact False.elim (hpos_hi h0)
      · rw [abs_of_pos (by positivity)] at hlo_le
        rw [rnBinade_zpow_two (by omega), abs_of_pos (by positivity)] at hhi_le
        have hlt_max : (2 : ℝ) ^ (2 * s + (p : ℤ) + 2) < (2 : ℝ) ^ (eMax + 1) := by
          have hm_pos : 0 < machineEps p := machineEps_pos p
          have heMax_pos : (0 : ℝ) < (2 : ℝ) ^ eMax := by positivity
          calc (2 : ℝ) ^ (2 * s + (p : ℤ) + 2)
              ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax := hhi_le
            _ < 2 * (2 : ℝ) ^ eMax := mul_lt_mul_of_pos_right (by linarith) heMax_pos
            _ = (2 : ℝ) ^ (eMax + 1) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
        have h1 : eMin ≤ -(4 * s + (p : ℤ) + 2) :=
          (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlo_le
        have h2 : 2 * s + (p : ℤ) + 2 < eMax + 1 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_max
        exact ⟨h1, by omega⟩

/-- Separation of Hestenes–Stiefel CG and direct Lanczos–Galerkin in finite precision: for
precision `p ≥ 2` and any rounding map `fl` agreeing with `rnBinade p` on `InNormalRange p eMin
eMax` with `eMin ≤ -(4 * s + p + 2)` and `2 * s + p + 2 ≤ eMax`, four Hestenes–Stiefel CG steps on
`A = diag(ε_A, 1)`, `b = (1, H)ᵀ`, `x_0 = 0` store the exact solution `x_4 = (ε_A⁻¹, H)ᵀ = A⁻¹ b`,
whereas two direct Lanczos steps produce `β_1 = H` and the singular stored tridiagonal matrix
`T_2 = [[1, h], [h, h ^ 2]]`, making the projected Galerkin system `T_2 y = β_1 e_1`
inconsistent. -/
theorem cg_lanczos_separation {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    let σ := Equiv.refl (Fin 2); let A := cgLanczosMat p; let b := cgLanczosRhs p
    let H := cgLanczosH p; let h := cgLanczosInvH p; let epsA := cgLanczosEpsA p
    let x4 := (hscgIter fl σ A b 0 4).1
    let initLan := lanczosInit fl b
    let step1Lan := lanczosStep fl A 0 initLan.2 initLan.1
    let step2Lan := lanczosStep fl A initLan.2 step1Lan.2.2.2 step1Lan.2.1
    let T2 := lanczosTridiag ![step1Lan.1, step2Lan.1] ![0, step1Lan.2.1]
    A.PosDef ∧
    (∀ i j, IsNormalBinaryFloat p eMin eMax (A i j)) ∧
    (∀ i, IsNormalBinaryFloat p eMin eMax (b i)) ∧
    16 / unitRoundoff p ^ 2 ≤ Matrix.l2CondNumber A ∧
    x4 = ![epsA⁻¹, H] ∧
    x4 = A⁻¹ *ᵥ b ∧
    relBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 x4) = 0 ∧
    initLan.1 = H ∧
    T2 = lanczosTridiag ![1, h ^ 2] ![0, h] ∧
    T2.det = 0 ∧
    ¬ ∃ y : Fin 2 → ℝ, T2 *ᵥ y = initLan.1 • Pi.single 0 (1 : ℝ) := by
  dsimp only
  obtain ⟨hA_norm, hb_norm, -⟩ := cgLanczos_inputs_isNormalBinaryFloat hp heMin heMax
  obtain ⟨-, -, -, -, hcond_ge⟩ := cgLanczosMat_l2CondNumber hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hx4, -, hx4_sol, -, hrel⟩ :=
    cgLanczos_hscg_trace hp heMin heMax hfl
  obtain ⟨hinit_lan, hstep1, hstep2, hT2_det, -, hT2_incons⟩ :=
    cgLanczos_lanczos_trace hp heMin heMax hfl
  rw [hinit_lan]; dsimp only; rw [hstep1]; dsimp only; rw [hstep2]; dsimp only
  exact ⟨cgLanczosMat_posDef p, hA_norm, hb_norm, hcond_ge, hx4, hx4_sol, hrel, rfl, rfl,
    hT2_det, hT2_incons⟩

/-- Exponent-range verification for IEEE binary32 (`p = 24`), binary64 (`p = 53`), and binary128
(`p = 113`), contrasted with binary16 (`p = 11`, `eMin = -14`, `eMax = 15`) where
`ε_A = 2 ^ (-27)` underflows the normal range. -/
theorem cgLanczos_ieee_formats :
    ((-126 : ℤ) ≤ -(4 * (cgLanczosShift 24 : ℤ) + 24 + 2) ∧
      2 * (cgLanczosShift 24 : ℤ) + 24 + 2 ≤ 127) ∧
    ((-1022 : ℤ) ≤ -(4 * (cgLanczosShift 53 : ℤ) + 53 + 2) ∧
      2 * (cgLanczosShift 53 : ℤ) + 53 + 2 ≤ 1023) ∧
    ((-16382 : ℤ) ≤ -(4 * (cgLanczosShift 113 : ℤ) + 113 + 2) ∧
      2 * (cgLanczosShift 113 : ℤ) + 113 + 2 ≤ 16383) ∧
    cgLanczosEpsA 11 = (2 : ℝ) ^ (-27 : ℤ) ∧
    ¬ InNormalRange 11 (-14) 15 (cgLanczosEpsA 11) := by
  have hs24 : cgLanczosShift 24 = 13 := by rw [cgLanczosShift_eq_div]
  have hs53 : cgLanczosShift 53 = 28 := by rw [cgLanczosShift_eq_div]
  have hs113 : cgLanczosShift 113 = 58 := by rw [cgLanczosShift_eq_div]
  have hs11 : cgLanczosShift 11 = 7 := by rw [cgLanczosShift_eq_div]
  have heps11 : cgLanczosEpsA 11 = (2 : ℝ) ^ (-27 : ℤ) := by
    rw [cgLanczosEpsA_eq_zpow, hs11]; norm_num
  have hnot11 : ¬ InNormalRange 11 (-14) 15 (cgLanczosEpsA 11) := by
    rw [heps11, inNormalRange_iff]
    rintro (h0 | ⟨hlo, -⟩)
    · norm_num at h0
    · rw [abs_of_pos (by positivity)] at hlo
      have hlt : (2 : ℝ) ^ (-27 : ℤ) < (2 : ℝ) ^ (-14 : ℤ) :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      linarith
  refine ⟨by rw [hs24]; omega, by rw [hs53]; omega, by rw [hs113]; omega, heps11, hnot11⟩

/-- Concrete IEEE-754 binary64 (`p = 53`, `eMin = -1022`, `eMax = 1023`) witness instantiating
`cg_lanczos_separation` with `s = 28`, `H = 2 ^ 28`, and `ε_A = 2 ^ (-111)`. -/
theorem cg_lanczos_separation_binary64_witness :
    let σ := Equiv.refl (Fin 2); let A := cgLanczosMat 53; let b := cgLanczosRhs 53
    let fl := rnBinade 53; let x4 := (hscgIter fl σ A b 0 4).1
    let initLan := lanczosInit fl b
    let step1Lan := lanczosStep fl A 0 initLan.2 initLan.1
    let step2Lan := lanczosStep fl A initLan.2 step1Lan.2.2.2 step1Lan.2.1
    let T2 := lanczosTridiag ![step1Lan.1, step2Lan.1] ![0, step1Lan.2.1]
    A.PosDef ∧
    (∀ i j, IsNormalBinaryFloat 53 (-1022) 1023 (A i j)) ∧
    (∀ i, IsNormalBinaryFloat 53 (-1022) 1023 (b i)) ∧
    cgLanczosH 53 = (2 : ℝ) ^ (28 : ℕ) ∧
    cgLanczosEpsA 53 = (2 : ℝ) ^ (-111 : ℤ) ∧
    x4 = ![(2 : ℝ) ^ (111 : ℤ), (2 : ℝ) ^ (28 : ℕ)] ∧
    x4 = A⁻¹ *ᵥ b ∧
    relBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 x4) = 0 ∧
    T2.det = 0 ∧
    ¬ ∃ y : Fin 2 → ℝ, T2 *ᵥ y = initLan.1 • Pi.single 0 (1 : ℝ) := by
  dsimp only
  obtain ⟨-, ⟨heMin, heMax⟩, -, -, -⟩ := cgLanczos_ieee_formats
  have hsep := cg_lanczos_separation (p := 53) (by omega) heMin heMax (fun _ _ ↦ rfl)
  dsimp only at hsep
  rcases hsep with ⟨hpos, hAnorm, hbnorm, -, hx4, hx4_sol, hrel, -, -, hdet, hincons⟩
  have hs53 : cgLanczosShift 53 = 28 := by rw [cgLanczosShift_eq_div]
  have hH53 : cgLanczosH 53 = (2 : ℝ) ^ (28 : ℕ) := by rw [cgLanczosH_def, hs53]
  have heps53 : cgLanczosEpsA 53 = (2 : ℝ) ^ (-111 : ℤ) := by
    rw [cgLanczosEpsA_eq_zpow, hs53]; norm_num
  have heps53_inv : (cgLanczosEpsA 53)⁻¹ = (2 : ℝ) ^ (111 : ℤ) := by
    rw [cgLanczosEpsA_inv_eq_zpow, hs53]; norm_num
  refine ⟨hpos, hAnorm, hbnorm, hH53, heps53, ?_, hx4_sol, hrel, hdet, hincons⟩
  rw [hx4, heps53_inv, hH53]

end SeparationTraces

/-! ### One or two passes of modified Gram–Schmidt reorthogonalization -/

section Reorthogonalization

/-- One or two modified Gram–Schmidt reorthogonalization passes after forming `z_1` in the first
Lanczos step produce `v_2^(ν) = (-1, h)ᵀ` and the same singular tridiagonal matrix
`T_2^(ν) = [[1, h], [h, h ^ 2]]` for both `ν ∈ {1, 2}`, leaving `T_2^(ν) y = H e_1` inconsistent. -/
theorem cg_lanczos_reorthogonalization {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    let A := cgLanczosMat p; let b := cgLanczosRhs p; let h := cgLanczosInvH p
    let initLan := lanczosInit fl b
    let step1Lan := lanczosStep fl A 0 initLan.2 initLan.1
    let v1 := initLan.2; let z1 := step1Lan.2.2.1; let alpha1 := step1Lan.1
    flDotOp fl v1 z1 = -h ^ 2 ∧
    lanczosMGSReorthPass fl v1 z1 = ![-h, h ^ 2] ∧
    flDotOp fl v1 (lanczosMGSReorthPass fl v1 z1) = 0 ∧
    ∀ ν ∈ ({1, 2} : Set ℕ),
      (lanczosMGSReorthStep fl A v1 z1 alpha1 ν).1 = ![-1, h] ∧
      (lanczosMGSReorthStep fl A v1 z1 alpha1 ν).2 = lanczosTridiag ![1, h ^ 2] ![0, h] ∧
      ((lanczosMGSReorthStep fl A v1 z1 alpha1 ν).2).det = 0 ∧
      ¬ ∃ y : Fin 2 → ℝ,
        (lanczosMGSReorthStep fl A v1 z1 alpha1 ν).2 *ᵥ y =
          initLan.1 • Pi.single 0 (1 : ℝ) := by
  dsimp only
  have hh_pos : 0 < cgLanczosInvH p := cgLanczosInvH_pos p
  have hz0 : fl 0 = 0 := fl_zero_eq hfl
  obtain ⟨hfl_1, -, -, -, hfl_h, hfl_h2, hfl_h3, hfl_h4, hfl_epsA, -, -, -, -, hfl_eps_h, -⟩ :=
    cgLanczos_fl_dyadics hp heMin heMax hfl
  obtain ⟨hinit_lan, hstep1, -, hT2_det, -, hT2_incons⟩ :=
    cgLanczos_lanczos_trace hp heMin heMax hfl
  obtain ⟨-, -, -, -, hround_h2_eps, -, -⟩ := cgLanczos_rounding_identities hp heMin heMax hfl
  obtain ⟨-, -, -, -, -, -, -, hfl_h_sub_epsh, -, hfl_neg_h_add_h3, hfl_h2_h4⟩ :=
    cgLanczos_aux_absorptions hp heMin heMax hfl
  have hfl_eps_h2 : fl (cgLanczosEpsA p + cgLanczosInvH p ^ 2) = cgLanczosInvH p ^ 2 := by
    rwa [add_comm]
  have hc1 : flDotOp fl ![cgLanczosInvH p, 1] ![-cgLanczosInvH p, 0] = -cgLanczosInvH p ^ 2 :=
    flDotOp_two_eq fl (by rw [show cgLanczosInvH p * -cgLanczosInvH p = -cgLanczosInvH p ^ 2
      by ring, hfl_h2.2]) (by rw [mul_zero, hz0]) (by rw [add_zero, hfl_h2.2])
  have hpass1 : lanczosMGSReorthPass fl ![cgLanczosInvH p, 1] ![-cgLanczosInvH p, 0] =
      ![-cgLanczosInvH p, cgLanczosInvH p ^ 2] := by
    rw [lanczosMGSReorthPass_def, hc1]
    exact flSubAxpyOp_two_eq fl
      (by rw [show -cgLanczosInvH p ^ 2 * cgLanczosInvH p = -cgLanczosInvH p ^ 3 by ring, hfl_h3])
      hfl_neg_h_add_h3 (by rw [mul_one, hfl_h2.2]) (by rw [zero_sub, neg_neg, hfl_h2.1])
  have hc2 : flDotOp fl ![cgLanczosInvH p, 1] ![-cgLanczosInvH p, cgLanczosInvH p ^ 2] = 0 :=
    flDotOp_two_eq fl (by rw [show cgLanczosInvH p * -cgLanczosInvH p = -cgLanczosInvH p ^ 2
      by ring, hfl_h2.2]) (by rw [one_mul, hfl_h2.1]) (by rw [neg_add_cancel, hz0])
  have hpass2 : lanczosMGSReorthPass fl ![cgLanczosInvH p, 1]
      ![-cgLanczosInvH p, cgLanczosInvH p ^ 2] = ![-cgLanczosInvH p, cgLanczosInvH p ^ 2] := by
    rw [lanczosMGSReorthPass_def, hc2]
    exact flSubAxpyOp_two_eq fl (by rw [zero_mul, hz0]) (by rw [sub_zero, hfl_h.2])
      (by rw [zero_mul, hz0]) (by rw [sub_zero, hfl_h2.1])
  have hrho_reorth : flDotOp fl ![-cgLanczosInvH p, cgLanczosInvH p ^ 2]
      ![-cgLanczosInvH p, cgLanczosInvH p ^ 2] = cgLanczosInvH p ^ 2 :=
    flDotOp_two_eq fl (by rw [neg_mul_neg, ← sq, hfl_h2.1])
      (by rw [show cgLanczosInvH p ^ 2 * cgLanczosInvH p ^ 2 = cgLanczosInvH p ^ 4 by ring,
        hfl_h4]) hfl_h2_h4
  have hnorm_z : fl (Real.sqrt (flDotOp fl ![-cgLanczosInvH p, cgLanczosInvH p ^ 2]
      ![-cgLanczosInvH p, cgLanczosInvH p ^ 2])) = cgLanczosInvH p := by
    rw [hrho_reorth, Real.sqrt_sq hh_pos.le, hfl_h.1]
  have hv2_reorth : flDivVecOp fl ![-cgLanczosInvH p, cgLanczosInvH p ^ 2] (cgLanczosInvH p) =
      ![-1, cgLanczosInvH p] :=
    flDivVecOp_two_eq fl (by rw [neg_div, div_self hh_pos.ne', hfl_1.2])
      (by rw [sq, mul_div_cancel_right₀ _ hh_pos.ne', hfl_h.1])
  have hAv2 : flMulVecOp fl (cgLanczosMat p) ![-1, cgLanczosInvH p] =
      ![-cgLanczosEpsA p, cgLanczosInvH p] :=
    flMulVecOp_cgLanczosMat hfl (by rw [mul_neg_one, hfl_epsA.2]) hfl_epsA.2 hfl_h.1
  have ht12 : flDotOp fl ![cgLanczosInvH p, 1] ![-cgLanczosEpsA p, cgLanczosInvH p] =
      cgLanczosInvH p :=
    flDotOp_two_eq fl
      (by rw [show cgLanczosInvH p * -cgLanczosEpsA p =
        -(cgLanczosEpsA p * cgLanczosInvH p) by ring, hfl_eps_h.2])
      (by rw [one_mul, hfl_h.1])
      (by rw [show -(cgLanczosEpsA p * cgLanczosInvH p) + cgLanczosInvH p =
        cgLanczosInvH p - cgLanczosEpsA p * cgLanczosInvH p by ring, hfl_h_sub_epsh])
  have ht22 : flDotOp fl ![-1, cgLanczosInvH p] ![-cgLanczosEpsA p, cgLanczosInvH p] =
      cgLanczosInvH p ^ 2 :=
    flDotOp_two_eq fl (by rw [neg_one_mul, neg_neg, hfl_epsA.1]) (by rw [← sq, hfl_h2.1])
      hfl_eps_h2
  rw [hinit_lan]; dsimp only; rw [hstep1]; dsimp only
  refine ⟨hc1, hpass1, by rw [hpass1, hc2], fun ν hν ↦ ?_⟩
  have hzNu : (lanczosMGSReorthPass fl ![cgLanczosInvH p, 1])^[ν] ![-cgLanczosInvH p, 0] =
      ![-cgLanczosInvH p, cgLanczosInvH p ^ 2] := by
    rcases hν with rfl | hν2
    · simpa using hpass1
    · rcases Set.mem_singleton_iff.mp hν2 with rfl
      simp [Function.iterate_succ_apply', hpass1, hpass2]
  have hstep_nu :
      lanczosMGSReorthStep fl (cgLanczosMat p) ![cgLanczosInvH p, 1] ![-cgLanczosInvH p, 0] 1 ν =
        (![-1, cgLanczosInvH p],
          lanczosTridiag ![1, cgLanczosInvH p ^ 2] ![0, cgLanczosInvH p]) := by
    rw [lanczosMGSReorthStep_def]; dsimp only
    rw [hzNu, hnorm_z, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hh_pos.ne' h0), hv2_reorth,
      hAv2, ht12, ht22]
  rw [hstep_nu]
  exact ⟨rfl, rfl, hT2_det, hT2_incons⟩

end Reorthogonalization

/-! ### Paige step-one local orthogonality and the exact Galerkin matrix -/

section PaigeStepOne

/-- Loss of orthogonality and exact Galerkin matrix in the two-step direct Lanczos computation:
the stored basis vectors `v_1 = (h, 1)ᵀ` and `v_2 = (-1, 0)ᵀ` satisfy `v_1ᵀ v_2 = -h`,
`β_2 v_1ᵀ v_2 = -h ^ 2 ∈ {-u / 4, -u / 8}`, and
`α_2 = fl(v_2ᵀ A v_2 - β_2 v_2ᵀ v_1) = fl(ε_A + h ^ 2) = h ^ 2`, while the exact Galerkin matrix
`V_2ᵀ A V_2 = [[1 + ε_A h ^ 2, -ε_A h], [-ε_A h, ε_A]]` is positive definite with determinant
`ε_A < -β_2 v_2ᵀ v_1`. -/
theorem paige_step_one_loss_of_orthogonality {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -(4 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2))
    (heMax : 2 * (cgLanczosShift p : ℤ) + (p : ℤ) + 2 ≤ eMax)
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    let A := cgLanczosMat p; let b := cgLanczosRhs p; let h := cgLanczosInvH p
    let u := unitRoundoff p; let epsA := cgLanczosEpsA p
    let initLan := lanczosInit fl b
    let step1Lan := lanczosStep fl A 0 initLan.2 initLan.1
    let v1 := initLan.2; let beta2 := step1Lan.2.1; let v2 := step1Lan.2.2.2
    let alpha2 := (lanczosStep fl A v1 v2 beta2).1
    let V2 : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.of ![v1, v2])ᵀ
    v1 = ![h, 1] ∧
    v2 = ![-1, 0] ∧
    dotProduct v1 v2 = -h ∧
    beta2 * dotProduct v1 v2 = -h ^ 2 ∧
    beta2 * dotProduct v1 v2 ∈ ({-u / 4, -u / 8} : Set ℝ) ∧
    dotProduct v2 (A *ᵥ v2) - beta2 * dotProduct v2 v1 = epsA + h ^ 2 ∧
    alpha2 = fl (dotProduct v2 (A *ᵥ v2) - beta2 * dotProduct v2 v1) ∧
    fl (epsA + h ^ 2) = h ^ 2 ∧
    alpha2 = h ^ 2 ∧
    V2ᵀ * A * V2 =
      Matrix.of ![![1 + epsA * h ^ 2, -epsA * h], ![-epsA * h, epsA]] ∧
    (V2ᵀ * A * V2).PosDef ∧
    (V2ᵀ * A * V2).det = epsA ∧
    -beta2 * dotProduct v2 v1 = h ^ 2 ∧
    epsA < -beta2 * dotProduct v2 v1 := by
  dsimp only
  obtain ⟨hinit_lan, hstep1, hstep2, -, -, -⟩ :=
    cgLanczos_lanczos_trace hp heMin heMax hfl
  obtain ⟨-, -, -, -, hround_h2_eps, -, -⟩ :=
    cgLanczos_rounding_identities hp heMin heMax hfl
  have hdot12 : dotProduct (![cgLanczosInvH p, 1] : Fin 2 → ℝ) ![-1, 0] = -cgLanczosInvH p := by
    simp [dotProduct, Fin.sum_univ_two]
  have hdot21 : dotProduct (![-1, 0] : Fin 2 → ℝ) ![cgLanczosInvH p, 1] = -cgLanczosInvH p := by
    simp [dotProduct, Fin.sum_univ_two]
  have hweighted :
      cgLanczosInvH p * dotProduct (![cgLanczosInvH p, 1] : Fin 2 → ℝ) ![-1, 0] =
        -cgLanczosInvH p ^ 2 := by rw [hdot12]; ring
  have hweighted_mem :
      -cgLanczosInvH p ^ 2 ∈ ({-unitRoundoff p / 4, -unitRoundoff p / 8} : Set ℝ) := by
    rcases cgLanczosInvH_sq_mem p with h4 | h8
    · left; linarith
    · right
      have h8' : cgLanczosInvH p ^ 2 = unitRoundoff p / 8 := h8
      rw [Set.mem_singleton_iff]; linarith
  have hv2Av2 : dotProduct (![-1, 0] : Fin 2 → ℝ) (cgLanczosMat p *ᵥ ![-1, 0]) =
      cgLanczosEpsA p := by
    rw [cgLanczosMat_def]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpaige_arg :
      dotProduct (![-1, 0] : Fin 2 → ℝ) (cgLanczosMat p *ᵥ ![-1, 0]) -
        cgLanczosInvH p * dotProduct (![-1, 0] : Fin 2 → ℝ) ![cgLanczosInvH p, 1] =
      cgLanczosEpsA p + cgLanczosInvH p ^ 2 := by
    rw [hv2Av2, hdot21]; ring
  have hfl_eps_h2 : fl (cgLanczosEpsA p + cgLanczosInvH p ^ 2) = cgLanczosInvH p ^ 2 := by
    rwa [add_comm]
  set V2 : Matrix (Fin 2) (Fin 2) ℝ :=
    (Matrix.of ![(![cgLanczosInvH p, 1] : Fin 2 → ℝ), ![-1, 0]])ᵀ
  set G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 + cgLanczosEpsA p * cgLanczosInvH p ^ 2,
        -cgLanczosEpsA p * cgLanczosInvH p],
      ![-cgLanczosEpsA p * cgLanczosInvH p, cgLanczosEpsA p]]
  have hgalerkin : V2ᵀ * cgLanczosMat p * V2 = G := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V2, G, cgLanczosMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hG_herm : G.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_det : G.det = cgLanczosEpsA p := by
    rw [Matrix.det_fin_two]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hG_posDef : G.PosDef := by
    rw [hG_herm.posDef_fin_two_iff_trace_pos_and_det_pos]
    refine ⟨?_, ?_⟩
    · rw [Matrix.trace_fin_two]
      simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have heps_pos : 0 < cgLanczosEpsA p := cgLanczosEpsA_pos p
      positivity
    · rw [hG_det]; exact cgLanczosEpsA_pos p
  have hdom : cgLanczosEpsA p < cgLanczosInvH p ^ 2 := by
    rw [cgLanczosEpsA_def]
    have hh2_pos : 0 < cgLanczosInvH p ^ 2 := sq_pos_of_pos (cgLanczosInvH_pos p)
    have hu_le : unitRoundoff p ≤ 1 / 2 := unitRoundoff_le_half (by omega)
    nlinarith
  rw [hinit_lan]; dsimp only; rw [hstep1]; dsimp only; rw [hstep2]; dsimp only
  refine ⟨rfl, rfl, hdot12, hweighted, ?_, hpaige_arg, ?_, hfl_eps_h2, rfl, hgalerkin,
    by rwa [hgalerkin], by rw [hgalerkin, hG_det], by rw [hdot21]; ring, ?_⟩
  · rwa [hweighted]
  · rw [hpaige_arg, hfl_eps_h2]
  · rw [hdot21]; linarith

end PaigeStepOne

end Papers.arxiv_2609_08066
