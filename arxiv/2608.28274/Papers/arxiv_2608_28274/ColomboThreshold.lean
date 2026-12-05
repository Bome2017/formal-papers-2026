module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28274.Defs
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Colombo's Threshold Theorem, Subcritical Rank, and Pfaffian Sign Properties

This file formalizes the classical structural properties of Colombo's difference-power matrices
`\mathbf{A}_d(\boldsymbol{\lambda}) = [(\lambda_r - \lambda_s)^d]_{r,s=1}^n` used in
`arXiv:2608.28274v1`:

1. The Vandermonde–binomial factorization
   `\mathbf{A}_d(\boldsymbol{\lambda}) = V_{n, d+1}(\boldsymbol{\lambda}) \, D_d \,
   V_{n, d+1}(\boldsymbol{\lambda})^{\mathsf{T}}`, where
   `V_{n, d+1}(\boldsymbol{\lambda})_{r,a} = \lambda_r^a` is the `n × (d + 1)` rectangular
   Vandermonde matrix and `D_d` is the `(d + 1) × (d + 1)` binomial anti-diagonal matrix with
   `(a, b)` entry `(-1)^b \binom{d}{b}` when `a + b = d` and `0` otherwise.
2. Colombo's threshold theorem (Property VI): at `d = n - 1`,
   `\det \mathbf{A}_{n-1}(\boldsymbol{\lambda}) =
   \bigl(\prod_{a=0}^{n-1} \binom{n-1}{a}\bigr) \det V(\boldsymbol{\lambda})^2 > 0`
   whenever the nodes `\lambda_1, \dots, \lambda_n` are pairwise distinct.
3. Subcritical vanishing and exact rank formula (Property VII): for `0 \le d < n - 1`,
   `\det \mathbf{A}_d(\boldsymbol{\lambda}) = 0`, and for all `d \le n - 1` with pairwise distinct
   nodes, `\mathrm{rank} \mathbf{A}_d(\boldsymbol{\lambda}) = d + 1`.
4. Alternating structure and odd-exponent determinant signs (Property III and Cayley's Pfaffian
   identity): for odd `d`, `\mathbf{A}_d(\boldsymbol{\lambda})` is alternating, its determinant
   vanishes for odd `n`, and for even `n` its determinant equals
   `\mathrm{Pf}(\mathbf{A}_d)^2 \ge 0`, hence is strictly positive whenever
   `\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0`.

## Main declarations

- `Papers.«arxiv-2608.28274».binAntiDiag`: the `(d + 1) × (d + 1)` binomial anti-diagonal matrix
  `D_d`.
- `Papers.«arxiv-2608.28274».det_binAntiDiag`: exact positive determinant
  `\det D_d = \prod_{a=0}^d \binom{d}{a}`.
- `Papers.«arxiv-2608.28274».diffPowerMatrix_eq_rectVandermonde_mul`: matrix factorization
  `\mathbf{A}_d(\boldsymbol{\lambda}) =
  V_{n, d+1}(\boldsymbol{\lambda}) D_d V_{n, d+1}(\boldsymbol{\lambda})^{\mathsf{T}}` using
  Mathlib's `Matrix.rectVandermonde`.
- `Papers.«arxiv-2608.28274».det_diffPowerMatrix_pred`: threshold determinant identity at
  `d = n - 1`.
- `Papers.«arxiv-2608.28274».det_diffPowerMatrix_pred_pos`,
  `Papers.«arxiv-2608.28274».det_diffPowerMatrix_pred_ne_zero`: positivity and nonsingularity at
  `d = n - 1` for pairwise distinct nodes.
- `Papers.«arxiv-2608.28274».det_diffPowerMatrix_eq_zero_of_lt`: vanishing of
  `\det \mathbf{A}_d(\boldsymbol{\lambda})` for `d + 1 < n`.
- `Papers.«arxiv-2608.28274».rank_diffPowerMatrix_of_le`,
  `Papers.«arxiv-2608.28274».rank_diffPowerMatrix_of_det_ne_zero`: exact rank `d + 1` in the
  subcritical/threshold regime `d + 1 \le n` and full rank `n` when nonsingular.
- `Papers.«arxiv-2608.28274».isAlternating_diffPowerMatrix_of_odd`,
  `Papers.«arxiv-2608.28274».det_diffPowerMatrix_eq_zero_of_odd_of_odd`,
  `Papers.«arxiv-2608.28274».det_diffPowerMatrix_nonneg_of_even_of_odd`,
  `Papers.«arxiv-2608.28274».det_diffPowerMatrix_pos_of_ne_zero_of_odd`: alternating structure,
  odd-order vanishing, and even-order Pfaffian nonnegativity/positivity for odd exponents `d`.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Sections 1 and 4):
- Section 1, Property II (`\Mat{A}_d^{\mathsf T}=(-1)^d\Mat{A}_d`): `binAntiDiag_transpose`,
  `binAntiDiag_transpose_of_even`, `binAntiDiag_transpose_of_odd`.
- Section 1, Property III & Section 4, Proposition `\ref{prop:det-sign}` (odd-`d` Pfaffian sign):
  `isAlternating_diffPowerMatrix_of_odd`, `det_diffPowerMatrix_eq_zero_of_odd_of_odd`,
  `det_diffPowerMatrix_nonneg_of_even_of_odd`, `det_diffPowerMatrix_pos_of_ne_zero_of_odd`.
- Section 1, Property VI & Section 4, Proof of Theorem `\ref{thm:main}` (`d = n - 1` threshold):
  `diffPowerMatrix_eq_rectVandermonde_mul`, `det_binAntiDiag`, `det_diffPowerMatrix_pred`,
  `det_diffPowerMatrix_pred_pos`, `det_diffPowerMatrix_pred_ne_zero`.
- Section 1, Property VII & Section 4, Proof of Corollary `\ref{cor:rank-formula}` (rank for
  `d < n - 1` and `d \ge n - 1`): `det_diffPowerMatrix_eq_zero_of_lt`,
  `rank_diffPowerMatrix_of_le`, `rank_diffPowerMatrix_of_det_ne_zero`.
-/

public section

namespace Papers.arxiv_2608_28274

open scoped Matrix

/-! ### 1. Rectangular Vandermonde and Binomial Anti-Diagonal Factorization -/

/-- The `(d + 1) × (d + 1)` binomial anti-diagonal matrix `D_d` with `(a, b)` entry
`(-1)^b \binom{d}{b}` when `a + b = d` and `0` otherwise. -/
def binAntiDiag (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun (a : Fin (d + 1)) (b : Fin (d + 1)) ↦
    if (a : ℕ) + (b : ℕ) = d then (-1 : ℝ) ^ (b : ℕ) * (Nat.choose d (b : ℕ) : ℝ) else 0

/-- Definitional unfolding of `binAntiDiag`. -/
theorem binAntiDiag_def (d : ℕ) :
    binAntiDiag d = Matrix.of fun (a : Fin (d + 1)) (b : Fin (d + 1)) ↦
      if (a : ℕ) + (b : ℕ) = d then (-1 : ℝ) ^ (b : ℕ) * (Nat.choose d (b : ℕ) : ℝ) else 0 := (rfl)

/-- Entrywise evaluation of `binAntiDiag`. -/
@[simp]
theorem binAntiDiag_apply (d : ℕ) (a b : Fin (d + 1)) :
    binAntiDiag d a b =
      if (a : ℕ) + (b : ℕ) = d then (-1 : ℝ) ^ (b : ℕ) * (Nat.choose d (b : ℕ) : ℝ) else 0 := (rfl)

private lemma neg_one_pow_sub {d a : ℕ} (had : a ≤ d) :
    (-1 : ℝ) ^ (d - a) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ a := by
  have h1 : (-1 : ℝ) ^ (d - a) * (-1 : ℝ) ^ a = (-1 : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel had]
  have h2 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = (1 : ℝ) := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ (d - a) = (-1 : ℝ) ^ (d - a) * ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) := by rw [h2, mul_one]
    _ = ((-1 : ℝ) ^ (d - a) * (-1 : ℝ) ^ a) * (-1 : ℝ) ^ a := by ring
    _ = (-1 : ℝ) ^ d * (-1 : ℝ) ^ a := by rw [h1]

/-- Transpose symmetry of `binAntiDiag d`: `D_d^{\mathsf{T}} = (-1)^d D_d`. -/
theorem binAntiDiag_transpose (d : ℕ) :
    (binAntiDiag d)ᵀ = (-1 : ℝ) ^ d • binAntiDiag d := by
  ext a b
  simp only [Matrix.transpose_apply, binAntiDiag_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2
  · have ha_eq : (a : ℕ) = d - (b : ℕ) := by omega
    have hbd : (b : ℕ) ≤ d := by omega
    rw [ha_eq, Nat.choose_symm hbd, neg_one_pow_sub hbd]
    ring
  · omega
  · omega
  · simp

/-- For even `d`, `binAntiDiag d` is symmetric. -/
theorem binAntiDiag_transpose_of_even {d : ℕ} (hd : Even d) :
    (binAntiDiag d)ᵀ = binAntiDiag d := by
  rw [binAntiDiag_transpose, hd.neg_one_pow, one_smul]

/-- For odd `d`, `binAntiDiag d` is skew-symmetric. -/
theorem binAntiDiag_transpose_of_odd {d : ℕ} (hd : Odd d) :
    (binAntiDiag d)ᵀ = -binAntiDiag d := by
  rw [binAntiDiag_transpose, hd.neg_one_pow, neg_one_smul]

/-- Reversing the rows of `binAntiDiag d` yields the diagonal matrix with entries
`(-1)^b \binom{d}{b}`. -/
private lemma binAntiDiag_submatrix_rev (d : ℕ) :
    (binAntiDiag d).submatrix Fin.rev id =
      Matrix.diagonal fun b : Fin (d + 1) ↦ (-1 : ℝ) ^ (b : ℕ) * (Nat.choose d (b : ℕ) : ℝ) := by
  ext a b
  simp only [Matrix.submatrix_apply, id_eq, binAntiDiag_apply, Fin.val_rev,
    Matrix.diagonal_apply]
  have ha : (a : ℕ) < d + 1 := a.2
  have hb : (b : ℕ) < d + 1 := b.2
  split_ifs with h1 h2
  · rw [h2]
  · exfalso
    apply h2
    ext
    omega
  · omega
  · rfl

/-- Exact determinant of `binAntiDiag d`: `\det D_d = \prod_{a=0}^d \binom{d}{a}`. -/
theorem det_binAntiDiag (d : ℕ) :
    (binAntiDiag d).det = ∏ a : Fin (d + 1), (Nat.choose d (a : ℕ) : ℝ) := by
  have hperm := Matrix.det_permute (Fin.revPerm (n := d + 1)) (binAntiDiag d)
  have hsub : (binAntiDiag d).submatrix (Fin.revPerm (n := d + 1)) id =
      Matrix.diagonal fun b : Fin (d + 1) ↦ (-1 : ℝ) ^ (b : ℕ) * (Nat.choose d (b : ℕ) : ℝ) :=
    binAntiDiag_submatrix_rev d
  rw [hsub, Matrix.det_diagonal, Finset.prod_mul_distrib, Fin.sign_revPerm (d + 1),
    Nat.choose_two_right, Nat.add_sub_cancel] at hperm
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hperm
  have hsum : ∑ b : Fin (d + 1), (b : ℕ) = (d + 1) * d / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun b ↦ b), Finset.sum_range_id, Nat.add_sub_cancel]
  have hpow : (∏ b : Fin (d + 1), (-1 : ℝ) ^ (b : ℕ)) = (-1 : ℝ) ^ ((d + 1) * d / 2) := by
    rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun b : Fin (d + 1) ↦ (b : ℕ)) (-1 : ℝ), hsum]
  rw [hpow] at hperm
  have hsq : (-1 : ℝ) ^ ((d + 1) * d / 2) * (-1 : ℝ) ^ ((d + 1) * d / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (binAntiDiag d).det =
        (-1 : ℝ) ^ ((d + 1) * d / 2) *
          ((-1 : ℝ) ^ ((d + 1) * d / 2) * (binAntiDiag d).det) := by
      rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℝ) ^ ((d + 1) * d / 2) *
          ((-1 : ℝ) ^ ((d + 1) * d / 2) * ∏ a : Fin (d + 1), (Nat.choose d (a : ℕ) : ℝ)) := by
      rw [hperm]
    _ = ∏ a : Fin (d + 1), (Nat.choose d (a : ℕ) : ℝ) := by
      rw [← mul_assoc, hsq, one_mul]

/-- The determinant of `binAntiDiag d` is strictly positive. -/
theorem det_binAntiDiag_pos (d : ℕ) : 0 < (binAntiDiag d).det := by
  rw [det_binAntiDiag]
  refine Finset.prod_pos fun a _ ↦ ?_
  exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp a.2))

/-- The determinant of `binAntiDiag d` is a unit in `ℝ`. -/
theorem isUnit_det_binAntiDiag (d : ℕ) : IsUnit (binAntiDiag d).det :=
  (det_binAntiDiag_pos d).ne'.isUnit

/-- **Vandermonde–binomial factorization**:
`\mathbf{A}_d(\boldsymbol{\lambda}) =
V_{n, d+1}(\boldsymbol{\lambda}) D_d V_{n, d+1}(\boldsymbol{\lambda})^{\mathsf{T}}`. -/
theorem diffPowerMatrix_eq_rectVandermonde_mul (n d : ℕ) (lam : Fin n → ℝ) :
    diffPowerMatrix n d lam =
      Matrix.rectVandermonde lam 1 (d + 1) * binAntiDiag d *
        (Matrix.rectVandermonde lam 1 (d + 1))ᵀ := by
  ext r s
  simp only [diffPowerMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.rectVandermonde_apply, Pi.one_apply, one_pow, mul_one, binAntiDiag_apply]
  have hinner (a : Fin (d + 1)) :
      (∑ k : Fin (d + 1),
        lam r ^ (k : ℕ) *
          if (k : ℕ) + (a : ℕ) = d then
            (-1 : ℝ) ^ (a : ℕ) * (Nat.choose d (a : ℕ) : ℝ)
          else 0) =
        lam r ^ (d - (a : ℕ)) * ((-1 : ℝ) ^ (a : ℕ) * (Nat.choose d (a : ℕ) : ℝ)) := by
    let k₀ : Fin (d + 1) := ⟨d - (a : ℕ), by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : (k₀ : ℕ) + (a : ℕ) = d := by
        have ha : (a : ℕ) ≤ d := Nat.lt_succ_iff.mp a.2
        simp [k₀, Nat.sub_add_cancel ha]
      simp [k₀, hk₀]
    · intro k _ hne
      have hcond : ¬ ((k : ℕ) + (a : ℕ) = d) := by
        intro h
        apply hne
        ext
        simp [k₀]
        omega
      simp [hcond]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range
      (fun a ↦ lam r ^ (d - a) * ((-1 : ℝ) ^ a * (Nat.choose d a : ℝ)) * lam s ^ a),
    sub_eq_add_neg, add_comm (lam r), add_pow]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [neg_pow]
  ring

/-! ### 2. Colombo's Threshold Theorem (`d = n - 1`, Property VI) -/

/-- At the threshold `d = n - 1` (`n ≥ 1`),
`\det \mathbf{A}_{n-1}(\boldsymbol{\lambda}) =
\bigl(\prod_{a=0}^{n-1} \binom{n-1}{a}\bigr) \det V(\boldsymbol{\lambda})^2`. -/
theorem det_diffPowerMatrix_pred {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) :
    (diffPowerMatrix n (n - 1) lam).det =
      (∏ a : Fin n, (Nat.choose (n - 1) (a : ℕ) : ℝ)) * (Matrix.vandermonde lam).det ^ 2 := by
  let d := n - 1
  have hd : d + 1 = n := Nat.sub_add_cancel hn
  let e : Fin (d + 1) ≃ Fin n := finCongr hd
  let D' : Matrix (Fin n) (Fin n) ℝ := (binAntiDiag d).submatrix e.symm e.symm
  have hfac :
      diffPowerMatrix n d lam = Matrix.vandermonde lam * D' * (Matrix.vandermonde lam)ᵀ := by
    rw [diffPowerMatrix_eq_rectVandermonde_mul]
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.rectVandermonde_apply,
      Pi.one_apply, one_pow, mul_one, Matrix.vandermonde_apply, D', Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [e]
  have hdetD' : D'.det = ∏ a : Fin n, (Nat.choose (n - 1) (a : ℕ) : ℝ) := by
    rw [Matrix.det_submatrix_equiv_self e.symm, det_binAntiDiag, ← e.prod_comp]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [e, d]
  change (diffPowerMatrix n d lam).det = _
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetD']
  ring

/-- **Colombo's threshold theorem (Property VI, positivity)**: for `n ≥ 1` and pairwise distinct
real nodes `\lambda_1, \dots, \lambda_n`, `\det \mathbf{A}_{n-1}(\boldsymbol{\lambda}) > 0`. -/
theorem det_diffPowerMatrix_pred_pos {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : Function.Injective lam) :
    0 < (diffPowerMatrix n (n - 1) lam).det := by
  rw [det_diffPowerMatrix_pred hn lam]
  refine mul_pos (Finset.prod_pos fun a _ ↦ ?_) (sq_pos_of_ne_zero ?_)
  · exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (by omega)))
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr hlam

/-- **Colombo's threshold theorem (Property VI, nonsingularity)**: for `n ≥ 1` and pairwise distinct
real nodes `\lambda_1, \dots, \lambda_n`, `\det \mathbf{A}_{n-1}(\boldsymbol{\lambda}) \ne 0`. -/
theorem det_diffPowerMatrix_pred_ne_zero {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : Function.Injective lam) :
    (diffPowerMatrix n (n - 1) lam).det ≠ 0 :=
  (det_diffPowerMatrix_pred_pos hn hlam).ne'

/-! ### 3. Subcritical Vanishing and Rank Formula (Property VII) -/

/-- **Colombo Property VII (subcritical determinant vanishing)**: whenever `d + 1 < n`,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) = 0` for all `\boldsymbol{\lambda} \in \mathbb{R}^n`. -/
theorem det_diffPowerMatrix_eq_zero_of_lt {n d : ℕ} (hd : d + 1 < n) (lam : Fin n → ℝ) :
    (diffPowerMatrix n d lam).det = 0 := by
  rw [diffPowerMatrix_eq_rectVandermonde_mul]
  exact Matrix.det_mul_eq_zero_of_card_lt (Matrix.rectVandermonde lam 1 (d + 1) * binAntiDiag d)
    (Matrix.rectVandermonde lam 1 (d + 1))ᵀ (by simpa using hd)

/-- Upper bound `\mathrm{rank} \mathbf{A}_d(\boldsymbol{\lambda}) \le d + 1` for all `d` and
`\boldsymbol{\lambda}`. -/
theorem rank_diffPowerMatrix_le {n d : ℕ} (lam : Fin n → ℝ) :
    (diffPowerMatrix n d lam).rank ≤ d + 1 := by
  rw [diffPowerMatrix_eq_rectVandermonde_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using (Matrix.rectVandermonde lam 1 (d + 1) * binAntiDiag d).rank_le_card_width)

/-- **Colombo Property VII (exact subcritical/threshold rank)**: for `d + 1 \le n` and pairwise
distinct real nodes `\lambda_1, \dots, \lambda_n`,
`\mathrm{rank} \mathbf{A}_d(\boldsymbol{\lambda}) = d + 1`. -/
theorem rank_diffPowerMatrix_of_le {n d : ℕ} (hd : d + 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : Function.Injective lam) :
    (diffPowerMatrix n d lam).rank = d + 1 := by
  apply le_antisymm (rank_diffPowerMatrix_le lam)
  let ι : Fin (d + 1) → Fin n := Fin.castLE hd
  have hsub : (diffPowerMatrix n d lam).submatrix ι ι = diffPowerMatrix (d + 1) d (lam ∘ ι) := by
    ext r s
    simp [diffPowerMatrix_apply]
  have hlam' : Function.Injective (lam ∘ ι) := hlam.comp (Fin.castLE_injective hd)
  have hdet_sub : ((diffPowerMatrix n d lam).submatrix ι ι).det ≠ 0 := by
    rw [hsub]
    have hpred := det_diffPowerMatrix_pred_ne_zero (n := d + 1) (by omega) hlam'
    rwa [Nat.add_sub_cancel] at hpred
  calc
    d + 1 = Fintype.card (Fin (d + 1)) := (Fintype.card_fin (d + 1)).symm
    _ = ((diffPowerMatrix n d lam).submatrix ι ι).rank :=
      (Matrix.rank_of_det_ne_zero hdet_sub).symm
    _ ≤ (diffPowerMatrix n d lam).rank := Matrix.rank_submatrix_le _ ι ι

/-- Any nonsingular `n × n` difference-power matrix has full rank `n`. -/
theorem rank_diffPowerMatrix_of_det_ne_zero {n d : ℕ} {lam : Fin n → ℝ}
    (hdet : (diffPowerMatrix n d lam).det ≠ 0) :
    (diffPowerMatrix n d lam).rank = n := by
  simpa using Matrix.rank_of_det_ne_zero hdet

/-! ### 4. Odd-Exponent Alternating Structure and Pfaffian Positivity (Property III) -/

/-- For odd `d`, `\mathbf{A}_d(\boldsymbol{\lambda})` is an alternating matrix
(`\mathbf{A}_d^{\mathsf{T}} = -\mathbf{A}_d` with zero diagonal). -/
theorem isAlternating_diffPowerMatrix_of_odd {n d : ℕ} (hd : Odd d) (lam : Fin n → ℝ) :
    (diffPowerMatrix n d lam).IsAlternating :=
  Matrix.isAlternating_iff.mpr
    ⟨diffPowerMatrix_transpose_of_odd hd lam, fun r ↦ diffPowerMatrix_diag_of_pos hd.pos lam r⟩

/-- **Colombo Property III (odd order, odd exponent)**: when both `n` and `d` are odd,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) = 0`. -/
theorem det_diffPowerMatrix_eq_zero_of_odd_of_odd {n d : ℕ} (hn : Odd n) (hd : Odd d)
    (lam : Fin n → ℝ) :
    (diffPowerMatrix n d lam).det = 0 :=
  (isAlternating_diffPowerMatrix_of_odd hd lam).det_eq_zero_of_odd (by simpa using hn)

/-- **Colombo Property III (even order, odd exponent)**: for even order `2m` and odd exponent `d`,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) =
\mathrm{Pf}(\mathbf{A}_d(\boldsymbol{\lambda}))^2 \ge 0`. -/
theorem det_diffPowerMatrix_nonneg_of_even_of_odd {m d : ℕ} (hd : Odd d)
    (lam : Fin (2 * m) → ℝ) :
    0 ≤ (diffPowerMatrix (2 * m) d lam).det := by
  rw [← (isAlternating_diffPowerMatrix_of_odd hd lam).pfaffian_sq_eq_det]
  exact sq_nonneg _

/-- For even `n` and odd `d`, if `\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0`, then
`\det \mathbf{A}_d(\boldsymbol{\lambda}) > 0`. -/
theorem det_diffPowerMatrix_pos_of_ne_zero_of_odd {n d : ℕ} (hn : Even n) (hd : Odd d)
    {lam : Fin n → ℝ} (hdet : (diffPowerMatrix n d lam).det ≠ 0) :
    0 < (diffPowerMatrix n d lam).det := by
  obtain ⟨m, hm⟩ := hn
  let e : Fin n ≃ Fin (2 * m) := finCongr (by omega)
  have hsub : diffPowerMatrix (2 * m) d (lam ∘ e.symm) =
      (diffPowerMatrix n d lam).submatrix e.symm e.symm := by
    ext r s
    simp [diffPowerMatrix_apply]
  have hdet_eq :
      (diffPowerMatrix n d lam).det = (diffPowerMatrix (2 * m) d (lam ∘ e.symm)).det := by
    rw [hsub, Matrix.det_submatrix_equiv_self e.symm]
  have hnonneg : 0 ≤ (diffPowerMatrix n d lam).det := by
    rw [hdet_eq]
    exact det_diffPowerMatrix_nonneg_of_even_of_odd hd (lam ∘ e.symm)
  exact lt_of_le_of_ne hnonneg (Ne.symm hdet)

end Papers.arxiv_2608_28274
