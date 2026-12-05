module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailyn Hall, Kimsear Lor, "Theory and
   Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer
   Transformation", arXiv:2607.15300, https://arxiv.org/abs/2607.15300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15300.Preliminaries
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Theory of Non-Uniform Discrete Sturm--Liouville Problems

This module formalizes the spectral theorem (`\label{thm:spectral}`) and its Section 4
(`\label{sec:spectral}`) proof for the non-uniform discrete Sturm--Liouville Dirichlet problem
`\eqref{eq:main}` of Hall--Lor (`arXiv:2607.15300`).

## Main declarations

- `eigenvalue_isReal`, `exists_real_of_isEigenvalue`: every eigenvalue $\lambda \in \mathbb{C}$
  of `\eqref{eq:main}` (when $h_k > 0$ and $w_k > 0$) is real, proved via the self-adjointness of
  `sturmOp` and `weightOp` and positivity of `slInner h n (weightOp w x) x`.
- `slMassDiag`, `slStiffMatrix`, `slPencilMatrix`, `slPencilPoly`: the diagonal mass matrix $D$,
  the symmetric tridiagonal stiffness matrix $B$, the matrix pencil $M(\lambda) = B - \lambda D$,
  and its characteristic polynomial $P(\lambda) = \det(B - \lambda D)$.
- `slStiffMatrix_isSymm`: symmetry of the tridiagonal stiffness matrix $B$.
- `isSturmLiouvilleSol_iff_mulVec`, `isEigenvalue_iff_det_eq_zero`,
  `isEigenvalue_iff_isRoot_slPencilPoly`: equivalence between `\eqref{eq:main}`, the kernel of
  $B - \lambda D$, and complex roots of $P(\lambda)$.
- `slPencilPoly_coeff_of_gt`, `slPencilPoly_coeff_nat`, `slPencilPoly_natDegree`,
  `slPencilPoly_leadingCoeff`, `slPencilPoly_ne_zero`: exact degree $n$ and leading coefficient
  $(-1)^n \prod_{i=0}^{n-1} h_i w_i \neq 0$ via Leibniz expansion and fixed points of permutations.
- `isRoot_complex_slPencilPoly_im_eq_zero`, `slPencilPoly_splits`, `card_roots_slPencilPoly`,
  `isRoot_real_slPencilPoly_iff_isEigenvalue`: $P$ splits over $\mathbb{R}$ and has exactly $n$
  real roots counted with multiplicity, matching the eigenvalues of `\eqref{eq:main}`.
- `nonuniform_n2_isEigenvalue`: concrete non-vacuity witness on a non-uniform grid of size $n = 2$.

## Source correspondence

- Theorem `\label{thm:spectral}` and Section `\label{sec:spectral}` (`\eqref{eq:opSL}`,
  definitions of $D$, $B$, $M = B - \lambda D$, and $P(\lambda) = \det(B - \lambda D)$).
-/

@[expose] public section

namespace Papers.arxiv_2607_15300

noncomputable section

/-! ### Reality of Eigenvalues via Self-Adjoint Operators -/

section RealityOfEigenvalues

/-- If `lam` is an eigenvalue of the discrete Sturm--Liouville problem with positive grid spacings
`h k > 0` and positive weights `w k > 0` for `k ≤ n`, then `lam.im = 0`. -/
theorem eigenvalue_isReal {h r w q : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k ≤ n, 0 < h k) (hw : ∀ k ≤ n, 0 < w k) {lam : ℂ}
    (hlam : IsEigenvalue h r w q n lam) : lam.im = 0 := by
  rcases hlam with ⟨x, hx_ne, hx_sol⟩
  obtain ⟨h_op, hx_dir⟩ := (isSturmLiouvilleSol_iff_opEq h r w q n lam x).mp hx_sol
  have hh_ne : ∀ k ≤ n, h k ≠ 0 := fun k hk ↦ (hh k hk).ne'
  have h_left : slInner h n (sturmOp h r q x) x = lam * slInner h n (weightOp w x) x := by
    rw [← slInner_smul_left]
    simp only [slInner_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt
    · simp [hx_dir.2]
    · rw [h_op k hk_lt]
  have h_right : slInner h n x (sturmOp h r q x) = star lam * slInner h n (weightOp w x) x := by
    have h_inner_eq :
        slInner h n x (sturmOp h r q x) = slInner h n x (fun k ↦ lam * weightOp w x k) := by
      simp only [slInner_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · simp [hx_dir.2]
      · rw [h_op k hk_lt]
    rw [h_inner_eq, slInner_conj_symm, slInner_smul_left, star_mul',
      ← slInner_conj_symm, weightOp_selfAdjoint]
  have h_sa : slInner h n (sturmOp h r q x) x = slInner h n x (sturmOp h r q x) :=
    sturmOp_selfAdjoint r q hh_ne hx_dir hx_dir
  have h_prod : (lam - star lam) * slInner h n (weightOp w x) x = 0 := by
    linear_combination h_left.symm + h_sa + h_right
  have h_pos := weightOp_inner_self_pos hh hw hx_dir hx_ne
  have h_w_ne : slInner h n (weightOp w x) x ≠ 0 := by
    intro h0
    have hre : (slInner h n (weightOp w x) x).re = 0 := by rw [h0, Complex.zero_re]
    linarith [h_pos.1]
  have h_sub_eq : lam - star lam = 0 := (mul_eq_zero.mp h_prod).resolve_right h_w_ne
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h_sub_eq).symm

/-- Every eigenvalue of the discrete Sturm--Liouville problem with positive grid spacings and
weights is the complex coercion of a real number. -/
theorem exists_real_of_isEigenvalue {h r w q : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k ≤ n, 0 < h k) (hw : ∀ k ≤ n, 0 < w k) {lam : ℂ}
    (hlam : IsEigenvalue h r w q n lam) : ∃ lamR : ℝ, lam = (lamR : ℂ) :=
  ⟨lam.re, Complex.ext rfl (by simp [eigenvalue_isReal hh hw hlam])⟩

end RealityOfEigenvalues

/-! ### Matrix Formulation and Characteristic Polynomial -/

section MatrixFormulation

/-- Diagonal mass matrix $D = \mathrm{diag}(h_0 w_0, \dots, h_{n-1} w_{n-1})$. -/
def slMassDiag (h w : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ h i.1 * w i.1

/-- Definitional unfolding of `slMassDiag`. -/
lemma slMassDiag_def (h w : ℕ → ℝ) (n : ℕ) :
    slMassDiag h w n = Matrix.diagonal fun i ↦ h i.1 * w i.1 := rfl

/-- Entrywise evaluation of `slMassDiag`. -/
@[simp, grind =]
lemma slMassDiag_apply (h w : ℕ → ℝ) (n : ℕ) (i j : Fin n) :
    slMassDiag h w n i j = if i = j then h i.1 * w i.1 else 0 := by
  simp [slMassDiag, Matrix.diagonal_apply]

/-- Symmetric tridiagonal stiffness matrix $B$ associated with the Dirichlet Sturm--Liouville
operator: diagonal $(B)_{i,i} = r_{i+1}/h_{i+1} + r_i/h_i + h_i q_i$ and off-diagonals
$(B)_{i,i+1} = (B)_{i+1,i} = -r_{i+1}/h_{i+1}$. -/
def slStiffMatrix (h r q : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then
      r (i.1 + 1) / h (i.1 + 1) + r i.1 / h i.1 + h i.1 * q i.1
    else if i.1 + 1 = j.1 then
      -r (i.1 + 1) / h (i.1 + 1)
    else if j.1 + 1 = i.1 then
      -r (j.1 + 1) / h (j.1 + 1)
    else
      0

/-- Definitional unfolding of `slStiffMatrix`. -/
lemma slStiffMatrix_def (h r q : ℕ → ℝ) (n : ℕ) :
    slStiffMatrix h r q n =
      Matrix.of fun i j ↦
        if i.1 = j.1 then
          r (i.1 + 1) / h (i.1 + 1) + r i.1 / h i.1 + h i.1 * q i.1
        else if i.1 + 1 = j.1 then
          -r (i.1 + 1) / h (i.1 + 1)
        else if j.1 + 1 = i.1 then
          -r (j.1 + 1) / h (j.1 + 1)
        else
          0 := rfl

/-- Entrywise evaluation of `slStiffMatrix`. -/
@[simp, grind =]
lemma slStiffMatrix_apply (h r q : ℕ → ℝ) (n : ℕ) (i j : Fin n) :
    slStiffMatrix h r q n i j =
      if i.1 = j.1 then
        r (i.1 + 1) / h (i.1 + 1) + r i.1 / h i.1 + h i.1 * q i.1
      else if i.1 + 1 = j.1 then
        -r (i.1 + 1) / h (i.1 + 1)
      else if j.1 + 1 = i.1 then
        -r (j.1 + 1) / h (j.1 + 1)
      else
        0 := rfl

/-- Symmetry of the tridiagonal stiffness matrix `slStiffMatrix`. -/
theorem slStiffMatrix_isSymm (h r q : ℕ → ℝ) (n : ℕ) :
    (slStiffMatrix h r q n).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases h1 : i.1 = j.1
  · simp [slStiffMatrix_apply, h1]
  · by_cases h2 : i.1 + 1 = j.1
    · have h3 : j.1 + 1 ≠ i.1 := by omega
      simp [slStiffMatrix_apply, h1, Ne.symm h1, h2, h3]
    · by_cases h3 : j.1 + 1 = i.1
      · simp [slStiffMatrix_apply, h1, Ne.symm h1, h2, h3]
      · simp [slStiffMatrix_apply, h1, Ne.symm h1, h2, h3]

/-- Complex matrix pencil $M(\lambda) = B - \lambda D$. -/
def slPencilMatrix (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (slStiffMatrix h r q n).map Complex.ofReal - lam • (slMassDiag h w n).map Complex.ofReal

/-- Definitional unfolding of `slPencilMatrix`. -/
lemma slPencilMatrix_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) :
    slPencilMatrix h r w q n lam =
      (slStiffMatrix h r q n).map Complex.ofReal -
        lam • (slMassDiag h w n).map Complex.ofReal := rfl

/-- Entrywise evaluation of `slPencilMatrix`. -/
@[simp, grind =]
lemma slPencilMatrix_apply (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) (i j : Fin n) :
    slPencilMatrix h r w q n lam i j =
      (slStiffMatrix h r q n i j : ℂ) - lam * (slMassDiag h w n i j : ℂ) := rfl

/-- Characteristic polynomial $P(\lambda) = \det(B - \lambda D)$ over $\mathbb{R}$. -/
def slPencilPoly (h r w q : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ((slStiffMatrix h r q n).map (Polynomial.C (R := ℝ)) -
    (Polynomial.X : Polynomial ℝ) • (slMassDiag h w n).map (Polynomial.C (R := ℝ))).det

/-- Definitional unfolding of `slPencilPoly`. -/
lemma slPencilPoly_def (h r w q : ℕ → ℝ) (n : ℕ) :
    slPencilPoly h r w q n =
      ((slStiffMatrix h r q n).map (Polynomial.C (R := ℝ)) -
        (Polynomial.X : Polynomial ℝ) • (slMassDiag h w n).map (Polynomial.C (R := ℝ))).det := rfl

private lemma slPencilMatrix_succ_ind_zero {n : ℕ} {i j : Fin n} (hne : i.1 + 1 ≠ j.1)
    (c : ℂ) :
    (if hj : i.1 + 1 < n then if j = ⟨i.1 + 1, hj⟩ then c else 0 else 0) = 0 := by
  split_ifs with hj heq
  · exact absurd (congrArg Fin.val heq).symm hne
  · rfl
  · rfl

private lemma slPencilMatrix_prev_ind_zero {n : ℕ} {i j : Fin n} (hne : j.1 + 1 ≠ i.1)
    (c : ℂ) :
    (if hi : 0 < i.1 then if j = ⟨i.1 - 1, by omega⟩ then c else 0 else 0) = 0 := by
  split_ifs with hi heq
  · have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · rfl
  · rfl

private lemma slPencilMatrix_mulVec_apply {h r w q : ℕ → ℝ} {n : ℕ} (lam : ℂ) {x : ℕ → ℂ}
    (hx : IsDirichletOn n x) (i : Fin n) :
    (slPencilMatrix h r w q n lam).mulVec (fun m : Fin n ↦ x (m.1 + 1)) i =
      (-((r (i.1 + 1) : ℂ) / (h (i.1 + 1) : ℂ))) * x (i.1 + 2) +
        (((r (i.1 + 1) : ℂ) / (h (i.1 + 1) : ℂ) + (r i.1 : ℂ) / (h i.1 : ℂ) +
            (h i.1 : ℂ) * (q i.1 : ℂ)) -
          lam * ((h i.1 : ℂ) * (w i.1 : ℂ))) * x (i.1 + 1) +
        (-((r i.1 : ℂ) / (h i.1 : ℂ))) * x i.1 := by
  rw [Matrix.mulVec]
  let dTerm : ℂ :=
    (((r (i.1 + 1) : ℂ) / (h (i.1 + 1) : ℂ) + (r i.1 : ℂ) / (h i.1 : ℂ) +
        (h i.1 : ℂ) * (q i.1 : ℂ)) -
      lam * ((h i.1 : ℂ) * (w i.1 : ℂ))) * x (i.1 + 1)
  let sTerm : ℂ := (-((r (i.1 + 1) : ℂ) / (h (i.1 + 1) : ℂ))) * x (i.1 + 2)
  let pTerm : ℂ := (-((r i.1 : ℂ) / (h i.1 : ℂ))) * x i.1
  have hterm : ∀ j : Fin n,
      slPencilMatrix h r w q n lam i j * x (j.1 + 1) =
        (if j = i then dTerm else 0) +
        (if hj : i.1 + 1 < n then if j = ⟨i.1 + 1, hj⟩ then sTerm else 0 else 0) +
        (if hi : 0 < i.1 then if j = ⟨i.1 - 1, by omega⟩ then pTerm else 0 else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [slPencilMatrix_succ_ind_zero (by omega), slPencilMatrix_prev_ind_zero (by omega),
        add_zero, add_zero]
      simp only [dTerm, slPencilMatrix_apply, slStiffMatrix_apply, slMassDiag_apply, ↓reduceIte,
        Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul]
    · have hne_val : i.1 ≠ j.1 := fun hval ↦ hji (Fin.ext hval.symm)
      have hjne : i ≠ j := fun h ↦ hji h.symm
      by_cases hsucc : i.1 + 1 = j.1
      · have hj_lt : i.1 + 1 < n := hsucc ▸ j.isLt
        have hj_eq : j = ⟨i.1 + 1, hj_lt⟩ := Fin.ext hsucc.symm
        have hM : slPencilMatrix h r w q n lam i j = -((r (i.1 + 1) : ℂ) / (h (i.1 + 1) : ℂ)) := by
          simp only [slPencilMatrix_apply, slStiffMatrix_apply, slMassDiag_apply, eq_false hne_val,
            eq_false hjne, eq_true hsucc, ↓reduceIte, Complex.ofReal_zero, mul_zero, sub_zero,
            Complex.ofReal_div, Complex.ofReal_neg, neg_div]
        rw [hM, slPencilMatrix_prev_ind_zero (by omega), add_zero]
        simp only [sTerm, eq_false hji, eq_true hj_lt, eq_true hj_eq, ↓reduceIte, ↓reduceDIte,
          zero_add]
        rw [← hsucc]
      · by_cases hprev : j.1 + 1 = i.1
        · have hi0 : 0 < i.1 := by omega
          have hj_eq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hM : slPencilMatrix h r w q n lam i j = -((r i.1 : ℂ) / (h i.1 : ℂ)) := by
            simp only [slPencilMatrix_apply, slStiffMatrix_apply, slMassDiag_apply,
              eq_false hne_val, eq_false hjne, eq_false hsucc, eq_true hprev, ↓reduceIte,
              Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_neg,
              neg_div]
            rw [hprev]
          rw [hM, slPencilMatrix_succ_ind_zero hsucc]
          simp only [pTerm, eq_false hji, eq_true hi0, eq_true hj_eq, ↓reduceIte, ↓reduceDIte,
            zero_add, add_zero]
          rw [hprev]
        · have hM : slPencilMatrix h r w q n lam i j = 0 := by
            simp [slPencilMatrix_apply, slStiffMatrix_apply, slMassDiag_apply, hne_val, hjne,
              hsucc, hprev]
          rw [hM, slPencilMatrix_succ_ind_zero hsucc, slPencilMatrix_prev_ind_zero hprev]
          simp [hji]
  change (∑ j : Fin n, slPencilMatrix h r w q n lam i j * x (j.1 + 1)) = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  have hdiag : (if True then dTerm else 0) = dTerm := rfl
  have hsucc_term :
      (∑ j : Fin n, if hj : i.1 + 1 < n then if j = ⟨i.1 + 1, hj⟩ then sTerm else 0 else 0) =
        sTerm := by
    by_cases hj : i.1 + 1 < n
    · simp [hj]
    · have hx2 : x (i.1 + 2) = 0 := by
        have hstep : i.1 + 2 = n + 1 := by omega
        rw [hstep, hx.2]
      simp [sTerm, hj, hx2]
  have hprev_term :
      (∑ j : Fin n, if hi : 0 < i.1 then if j = ⟨i.1 - 1, by omega⟩ then pTerm else 0 else 0) =
        pTerm := by
    by_cases hi : 0 < i.1
    · simp [hi]
    · have hi0 : i.1 = 0 := by omega
      simp [pTerm, hi0, hx.1]
  rw [hdiag, hsucc_term, hprev_term]
  simp only [dTerm, sTerm, pTerm]
  ring

/-- Equivalence between a solution of the Sturm--Liouville Dirichlet problem and the matrix kernel
equation `(slPencilMatrix h r w q n lam) *ᵥ v = 0` for the interior vector
`v i = x (i.1 + 1)`. -/
theorem isSturmLiouvilleSol_iff_mulVec {h r w q : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) (lam : ℂ) (x : ℕ → ℂ) :
    IsSturmLiouvilleSol h r w q n lam x ↔
      IsDirichletOn n x ∧
        (slPencilMatrix h r w q n lam).mulVec (fun i : Fin n ↦ x (i.1 + 1)) = 0 := by
  constructor
  · rintro ⟨hde, hdir⟩
    refine ⟨hdir, funext fun i ↦ ?_⟩
    have hi_le : i.1 ≤ n := i.isLt.le
    have hi1_le : i.1 + 1 ≤ n := i.isLt
    have h0C : (h i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh i.1 hi_le)
    have h1C : (h (i.1 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh (i.1 + 1) hi1_le)
    have heq := hde i.1 i.isLt
    dsimp only [Pi.zero_apply]
    rw [slPencilMatrix_mulVec_apply lam hdir i]
    simp only [principalOp_succ, deltaH_apply] at heq
    have hmul :
        -(h i.1 : ℂ) *
            ((((r (i.1 + 1) : ℂ) * ((x (i.1 + 2) - x (i.1 + 1)) / (h (i.1 + 1) : ℂ)) -
                (r i.1 : ℂ) * ((x (i.1 + 1) - x i.1) / (h i.1 : ℂ))) / (h i.1 : ℂ)) +
              (lam * (w i.1 : ℂ) - (q i.1 : ℂ)) * x (i.1 + 1)) = 0 := by
      rw [heq, mul_zero]
    rw [← hmul]
    field_simp [h0C, h1C]
    ring
  · rintro ⟨hdir, hmul⟩
    refine ⟨fun k hk ↦ ?_, hdir⟩
    have hk_le : k ≤ n := hk.le
    have hk1_le : k + 1 ≤ n := hk
    have h0C : (h k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh k hk_le)
    have h1C : (h (k + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh (k + 1) hk1_le)
    have hi := congrFun hmul ⟨k, hk⟩
    dsimp only [Pi.zero_apply] at hi
    rw [slPencilMatrix_mulVec_apply lam hdir ⟨k, hk⟩] at hi
    simp only [principalOp_succ, deltaH_apply]
    have hscaled :
        -(h k : ℂ) *
            ((((r (k + 1) : ℂ) * ((x (k + 2) - x (k + 1)) / (h (k + 1) : ℂ)) -
                (r k : ℂ) * ((x (k + 1) - x k) / (h k : ℂ))) / (h k : ℂ)) +
              (lam * (w k : ℂ) - (q k : ℂ)) * x (k + 1)) = 0 := by
      rw [← hi]
      field_simp [h0C, h1C]
      ring
    exact (mul_eq_zero.mp hscaled).resolve_left (neg_ne_zero.mpr h0C)

/-- Characterization of eigenvalues via vanishing of the matrix pencil determinant. -/
theorem isEigenvalue_iff_det_eq_zero {h r w q : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) (lam : ℂ) :
    IsEigenvalue h r w q n lam ↔ (slPencilMatrix h r w q n lam).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, ⟨m, hm_le, hm_ne⟩, hx_sol⟩
    obtain ⟨hx_dir, hmul⟩ := (isSturmLiouvilleSol_iff_mulVec hh lam x).mp hx_sol
    refine ⟨fun i : Fin n ↦ x (i.1 + 1), ?_, hmul⟩
    have hm_pos : 0 < m := by
      by_contra hm0
      exact hm_ne ((Nat.eq_zero_of_not_pos hm0) ▸ hx_dir.1)
    have hm_lt : m < n + 1 := by
      by_contra hm_ge
      exact hm_ne ((Nat.le_antisymm hm_le (Nat.not_lt.mp hm_ge)) ▸ hx_dir.2)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hj_lt : j < n := by omega
    intro hv0
    have hvj := congrFun hv0 ⟨j, hj_lt⟩
    exact hm_ne hvj
  · rintro ⟨v, hv_ne, hv_mul⟩
    let x : ℕ → ℂ := fun k ↦
      match k with
      | 0 => 0
      | j + 1 => if hj : j < n then v ⟨j, hj⟩ else 0
    have hx_dir : IsDirichletOn n x := by
      refine ⟨rfl, ?_⟩
      change (if hn : n < n then v ⟨n, hn⟩ else 0) = 0
      simp
    have hx_vec : (fun i : Fin n ↦ x (i.1 + 1)) = v := by
      ext i
      change (if hi : i.1 < n then v ⟨i.1, hi⟩ else 0) = v i
      simp [i.isLt]
    have hx_sol : IsSturmLiouvilleSol h r w q n lam x :=
      (isSturmLiouvilleSol_iff_mulVec hh lam x).mpr ⟨hx_dir, by simpa [hx_vec] using hv_mul⟩
    have hx_ne : IsNontrivialOn n x := by
      have hex : ∃ i : Fin n, v i ≠ 0 := by
        by_contra h_all
        push Not at h_all
        exact hv_ne (funext h_all)
      rcases hex with ⟨i, hi⟩
      refine ⟨i.1 + 1, by omega, ?_⟩
      change (if hi_lt : i.1 < n then v ⟨i.1, hi_lt⟩ else 0) ≠ 0
      simpa [i.isLt] using hi
    exact ⟨x, hx_ne, hx_sol⟩

/-- Evaluation of the complexified characteristic polynomial `slPencilPoly` at `lam` equals the
determinant of `slPencilMatrix`. -/
lemma eval_map_slPencilPoly (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) :
    ((slPencilPoly h r w q n).map Complex.ofRealHom).eval lam =
      (slPencilMatrix h r w q n lam).det := by
  let φ : Polynomial ℝ →+* ℂ :=
    (Polynomial.evalRingHom lam).comp (Polynomial.mapRingHom Complex.ofRealHom)
  have h_lhs :
      ((slPencilPoly h r w q n).map Complex.ofRealHom).eval lam = φ (slPencilPoly h r w q n) := by
    simp [φ, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
  rw [h_lhs, slPencilPoly_def, RingHom.map_det]
  congr 1
  ext i j
  simp [φ, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    slPencilMatrix_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
  ring

/-- Characterization of eigenvalues via complex roots of `slPencilPoly`. -/
theorem isEigenvalue_iff_isRoot_slPencilPoly {h r w q : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) (lam : ℂ) :
    IsEigenvalue h r w q n lam ↔
      ((slPencilPoly h r w q n).map Complex.ofRealHom).IsRoot lam := by
  rw [isEigenvalue_iff_det_eq_zero hh lam, Polynomial.IsRoot, eval_map_slPencilPoly]

end MatrixFormulation

/-! ### Degree and Leading Coefficient of the Characteristic Polynomial -/

section DegreeAndLeadingCoeff

private noncomputable def slPencilPolyMatrix (h r w q : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
  (slStiffMatrix h r q n).map (Polynomial.C (R := ℝ)) -
    (Polynomial.X : Polynomial ℝ) • (slMassDiag h w n).map (Polynomial.C (R := ℝ))

private lemma slPencilPolyMatrix_diag_natDegree_le (h r w q : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    (slPencilPolyMatrix h r w q n i i).natDegree ≤ 1 := by
  have h_eq :
      slPencilPolyMatrix h r w q n i i =
        Polynomial.C (slStiffMatrix h r q n i i) -
          Polynomial.X * Polynomial.C (slMassDiag h w n i i) := rfl
  rw [h_eq]
  have h1 : (Polynomial.C (slStiffMatrix h r q n i i)).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_C]
    exact zero_le_one
  have h2 : (Polynomial.X * Polynomial.C (slMassDiag h w n i i)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X, Polynomial.natDegree_C]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)

private lemma slPencilPolyMatrix_diag_coeff_one (h r w q : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    (slPencilPolyMatrix h r w q n i i).coeff 1 = -(h i.1 * w i.1) := by
  have h_eq :
      slPencilPolyMatrix h r w q n i i =
        Polynomial.C (slStiffMatrix h r q n i i) -
          Polynomial.X * Polynomial.C (h i.1 * w i.1) := by
    simp [slPencilPolyMatrix, slMassDiag_apply]
  rw [h_eq, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_zero]
  simp

private lemma slPencilPolyMatrix_offDiag_natDegree (h r w q : ℕ → ℝ) (n : ℕ) {i j : Fin n}
    (hij : i ≠ j) : (slPencilPolyMatrix h r w q n i j).natDegree = 0 := by
  have h_eq : slPencilPolyMatrix h r w q n i j = Polynomial.C (slStiffMatrix h r q n i j) := by
    simp [slPencilPolyMatrix, slMassDiag_apply, hij]
  rw [h_eq, Polynomial.natDegree_C]

private lemma perm_ne_one_card_fixedPts_le {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    (Finset.univ.filter fun i : Fin n ↦ σ i = i).card + 2 ≤ n := by
  have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
    by_contra h_all
    push Not at h_all
    exact hσ (Equiv.ext h_all)
  rcases hex with ⟨i₀, hi₀⟩
  have hsi₀ : σ (σ i₀) ≠ σ i₀ := fun h ↦ hi₀ (σ.injective h)
  set F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ σ i = i
  set S : Finset (Fin n) := {i₀, σ i₀}
  have hS_card : S.card = 2 := Finset.card_pair hi₀.symm
  have hdisj : Disjoint S F := by
    rw [Finset.disjoint_left]
    intro i hiS hiF
    have hfix : σ i = i := (Finset.mem_filter.mp hiF).2
    rcases Finset.mem_insert.mp hiS with rfl | hiS'
    · exact hi₀ hfix
    · rw [Finset.mem_singleton.mp hiS'] at hfix
      exact hsi₀ hfix
  have hsub : S ∪ F ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hS_card, Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma perm_prod_natDegree_le (h r w q : ℕ → ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, slPencilPolyMatrix h r w q n (σ i) i).natDegree ≤
      (Finset.univ.filter fun i : Fin n ↦ σ i = i).card := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm :
      ∑ i : Fin n, (slPencilPolyMatrix h r w q n (σ i) i).natDegree ≤
        ∑ i : Fin n, if σ i = i then 1 else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hfix
    · rw [hfix]
      exact slPencilPolyMatrix_diag_natDegree_le h r w q n i
    · exact (slPencilPolyMatrix_offDiag_natDegree h r w q n hfix).le
  refine hterm.trans_eq ?_
  rw [← Finset.card_filter]

private lemma perm_ne_one_coeff_ge {h r w q : ℕ → ℝ} {n k : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) (hk : n ≤ k) :
    (Equiv.Perm.sign σ • ∏ i : Fin n, slPencilPolyMatrix h r w q n (σ i) i).coeff k = 0 := by
  have hdeg : (∏ i : Fin n, slPencilPolyMatrix h r w q n (σ i) i).natDegree < k := by
    have h1 := perm_prod_natDegree_le h r w q n σ
    have h2 := perm_ne_one_card_fixedPts_le hσ
    omega
  rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, smul_zero]

/-- All coefficients of `slPencilPoly` strictly above degree `n` vanish. -/
theorem slPencilPoly_coeff_of_gt (h r w q : ℕ → ℝ) (n : ℕ) {k : ℕ} (hk : n < k) :
    (slPencilPoly h r w q n).coeff k = 0 := by
  change (slPencilPolyMatrix h r w q n).det.coeff k = 0
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hσ : σ = 1
  · subst hσ
    simp only [map_one, one_smul]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg := perm_prod_natDegree_le h r w q n 1
    have hcard : (Finset.univ.filter fun i : Fin n ↦ (1 : Equiv.Perm (Fin n)) i = i).card ≤ n := by
      simp
    omega
  · exact perm_ne_one_coeff_ge hσ hk.le

/-- The degree-`n` coefficient of `slPencilPoly` is $(-1)^n \prod_{i=0}^{n-1} h_i w_i$. -/
theorem slPencilPoly_coeff_nat (h r w q : ℕ → ℝ) (n : ℕ) :
    (slPencilPoly h r w q n).coeff n = (-1 : ℝ) ^ n * ∏ i : Fin n, (h i.1 * w i.1) := by
  change (slPencilPolyMatrix h r w q n).det.coeff n = _
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    have hprod := Polynomial.coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin n))
      (fun i ↦ slPencilPolyMatrix h r w q n i i) 1
      fun i _ ↦ slPencilPolyMatrix_diag_natDegree_le h r w q n i
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hprod
    rw [hprod]
    simp_rw [slPencilPolyMatrix_diag_coeff_one]
    have hconst : (-1 : ℝ) ^ n = ∏ _i : Fin n, (-1 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  · intro σ _ hσ
    exact perm_ne_one_coeff_ge hσ le_rfl
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

/-- When `h k ≠ 0` and `w k ≠ 0` for all `k < n`, the characteristic polynomial `slPencilPoly`
is nonzero. -/
theorem slPencilPoly_ne_zero {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k < n, h k ≠ 0 ∧ w k ≠ 0) : slPencilPoly h r w q n ≠ 0 := by
  intro h0
  have hc := slPencilPoly_coeff_nat h r w q n
  rw [h0, Polynomial.coeff_zero, eq_comm, mul_eq_zero] at hc
  rcases hc with hpow | hprod
  · exact pow_ne_zero n (neg_ne_zero.mpr one_ne_zero) hpow
  · rw [Finset.prod_eq_zero_iff] at hprod
    rcases hprod with ⟨i, _, hi⟩
    rcases mul_eq_zero.mp hi with hh0 | hw0
    · exact (hhw i.1 i.isLt).1 hh0
    · exact (hhw i.1 i.isLt).2 hw0

/-- When `h k ≠ 0` and `w k ≠ 0` for all `k < n`, the characteristic polynomial `slPencilPoly`
has `natDegree = n`. -/
theorem slPencilPoly_natDegree {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k < n, h k ≠ 0 ∧ w k ≠ 0) : (slPencilPoly h r w q n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      slPencilPoly_coeff_of_gt h r w q n hk
  · rw [slPencilPoly_coeff_nat]
    refine mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact mul_ne_zero (hhw i.1 i.isLt).1 (hhw i.1 i.isLt).2

/-- Leading coefficient formula for `slPencilPoly` when `h k ≠ 0` and `w k ≠ 0` for `k < n`. -/
theorem slPencilPoly_leadingCoeff {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k < n, h k ≠ 0 ∧ w k ≠ 0) :
    (slPencilPoly h r w q n).leadingCoeff = (-1 : ℝ) ^ n * ∏ i : Fin n, (h i.1 * w i.1) := by
  rw [Polynomial.leadingCoeff, slPencilPoly_natDegree hhw, slPencilPoly_coeff_nat]

/-- The leading coefficient of `slPencilPoly` is nonzero when `h k ≠ 0` and `w k ≠ 0` for
`k < n`. -/
theorem slPencilPoly_leadingCoeff_ne_zero {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k < n, h k ≠ 0 ∧ w k ≠ 0) :
    (slPencilPoly h r w q n).leadingCoeff ≠ 0 := by
  rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
  exact slPencilPoly_ne_zero hhw

end DegreeAndLeadingCoeff

/-! ### Splitting Over the Reals and Counting Eigenvalues -/

section SpectralTheorem

/-- Every complex root of `slPencilPoly` has zero imaginary part when `0 < h k` and `0 < w k`
for all `k ≤ n`. -/
theorem isRoot_complex_slPencilPoly_im_eq_zero {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k ≤ n, 0 < h k ∧ 0 < w k) {lam : ℂ}
    (hroot : ((slPencilPoly h r w q n).map Complex.ofRealHom).IsRoot lam) : lam.im = 0 := by
  have hh : ∀ k ≤ n, 0 < h k := fun k hk ↦ (hhw k hk).1
  have hw : ∀ k ≤ n, 0 < w k := fun k hk ↦ (hhw k hk).2
  have hh_ne : ∀ k ≤ n, h k ≠ 0 := fun k hk ↦ (hh k hk).ne'
  exact eigenvalue_isReal hh hw ((isEigenvalue_iff_isRoot_slPencilPoly hh_ne lam).mpr hroot)

/-- The real characteristic polynomial `slPencilPoly` splits completely over `ℝ` when `0 < h k`
and `0 < w k` for all `k ≤ n`. -/
theorem slPencilPoly_splits {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k ≤ n, 0 < h k ∧ 0 < w k) : (slPencilPoly h r w q n).Splits := by
  refine Polynomial.Splits.of_splits_map_of_injective (RingHom.injective Complex.ofRealHom)
    (IsAlgClosed.splits _) fun z hz ↦ ?_
  have hroot : ((slPencilPoly h r w q n).map Complex.ofRealHom).IsRoot z :=
    (Polynomial.mem_roots'.mp hz).2
  have him : z.im = 0 := isRoot_complex_slPencilPoly_im_eq_zero hhw hroot
  refine ⟨z.re, Complex.ext rfl ?_⟩
  simp [him]

/-- The characteristic polynomial `slPencilPoly` has exactly `n` real roots counted with
multiplicity when `0 < h k` and `0 < w k` for all `k ≤ n`. -/
theorem card_roots_slPencilPoly {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k ≤ n, 0 < h k ∧ 0 < w k) : (slPencilPoly h r w q n).roots.card = n := by
  rw [Polynomial.splits_iff_card_roots.mp (slPencilPoly_splits hhw)]
  exact slPencilPoly_natDegree fun k hk ↦ ⟨(hhw k hk.le).1.ne', (hhw k hk.le).2.ne'⟩

/-- Real roots of `slPencilPoly` coincide with eigenvalues of the discrete Sturm--Liouville
problem when `h k ≠ 0` for all `k ≤ n`. -/
theorem isRoot_real_slPencilPoly_iff_isEigenvalue {h r w q : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) (lamR : ℝ) :
    (slPencilPoly h r w q n).IsRoot lamR ↔ IsEigenvalue h r w q n (lamR : ℂ) := by
  rw [isEigenvalue_iff_isRoot_slPencilPoly hh (lamR : ℂ)]
  exact (Polynomial.isRoot_map_iff Complex.ofReal_injective).symm

/-- Membership in the multiset of real roots of `slPencilPoly` characterizes eigenvalues when
`0 < h k` and `0 < w k` for all `k ≤ n`. -/
theorem mem_roots_slPencilPoly_iff_isEigenvalue {h r w q : ℕ → ℝ} {n : ℕ}
    (hhw : ∀ k ≤ n, 0 < h k ∧ 0 < w k) (lamR : ℝ) :
    lamR ∈ (slPencilPoly h r w q n).roots ↔ IsEigenvalue h r w q n (lamR : ℂ) := by
  have hne : slPencilPoly h r w q n ≠ 0 :=
    slPencilPoly_ne_zero fun k hk ↦ ⟨(hhw k hk.le).1.ne', (hhw k hk.le).2.ne'⟩
  have hh_ne : ∀ k ≤ n, h k ≠ 0 := fun k hk ↦ (hhw k hk).1.ne'
  rw [Polynomial.mem_roots hne, isRoot_real_slPencilPoly_iff_isEigenvalue hh_ne lamR]

/-- For `n > 0` with positive grid spacings and weights, the Sturm--Liouville problem has at
least one real eigenvalue. -/
theorem exists_eigenvalue_of_pos {h r w q : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hhw : ∀ k ≤ n, 0 < h k ∧ 0 < w k) : ∃ lamR : ℝ, IsEigenvalue h r w q n (lamR : ℂ) := by
  have hpos : 0 < (slPencilPoly h r w q n).roots.card := by
    rw [card_roots_slPencilPoly hhw]
    exact hn
  obtain ⟨lamR, hmem⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨lamR, (mem_roots_slPencilPoly_iff_isEigenvalue hhw lamR).mp hmem⟩

end SpectralTheorem

/-! ### Non-Vacuity Witness on a Non-Uniform Grid -/

section NonVacuity

/-- Concrete non-vacuity witness on a non-uniform grid with `n = 2` (`h 0 = 1`, `h 1 = 2`,
`h 2 = 1`), nontrivial coefficients `r, w, q`, and explicit eigenvalue `lam = 3`. -/
theorem nonuniform_n2_isEigenvalue :
    let h : ℕ → ℝ := fun k ↦ if k = 1 then 2 else 1
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 4 else 1
    let w : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let q : ℕ → ℝ := fun k ↦ (k : ℝ) + 4
    (∀ k ≤ 2, 0 < h k ∧ 0 < w k) ∧ (∀ k ≤ 2, r k ≠ 0) ∧
      IsEigenvalue h r w q 2 (3 : ℂ) := by
  intro h r w q
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    interval_cases k <;> norm_num [h, w]
  · intro k hk
    interval_cases k <;> simp [r]
  · let x : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0
    refine isEigenvalue_of_real (x := x) ?_ ?_
    · exact ⟨1, by omega, by simp [x]⟩
    · refine ⟨fun k hk ↦ ?_, by simp [x], by simp [x]⟩
      interval_cases k <;> simp [deltaH_apply, h, r, w, q, x] <;> norm_num

end NonVacuity

end

end Papers.arxiv_2607_15300
