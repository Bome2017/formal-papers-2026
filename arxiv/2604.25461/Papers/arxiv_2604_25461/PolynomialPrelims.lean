module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Block Sylvester Matrices, Resultants, Artin–Schreier Quadratics, and Minimal Polynomial Norms

This module formalizes the polynomial, resultant, Artin–Schreier quadratic, and minimal-polynomial
norm preliminaries from Section 2 together with the explicit cubic resultant evaluation from
Section 5 of Kudo–Nogata (`arXiv:2604.25461`).

## Main declarations

* `sylvesterBlockA11`, `sylvesterBlockA12`, `sylvesterBlockA21`, `sylvesterBlockA22`,
  `blockSylvester`, `det_blockSylvester`, `det_blockSylvester_natDegree`: block Sylvester matrix
  $S(f, g)$ and resultant bridge.
* `resultant_ne_zero_iff_no_common_root`, `resultant_eq_zero_iff_exists_common_root`, and
  `AlgebraicClosure` / `blockSylvester` forms: resultant vanishing vs common roots in an
  algebraically closed extension.
* `irreducible_X_sq_add_X_add_C_iff`, `not_irreducible_X_sq_add_X_add_C_iff`,
  `splits_X_sq_add_X_add_C_iff`: Artin–Schreier quadratic trace criterion in characteristic $2$.
* `minpoly_coeff_zero_eq_sign_mul_norm_gen`, `minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one`,
  and algebraic / primitive-element corollaries: minimal-polynomial values at $0$ and $-1$ via
  relative norms.
* `det_blockSylvester_X_pow_three_sub_C_X_add_one_pow_three_sub_C`,
  `resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C`,
  `resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C_natDegree`: explicit cubic resultant
  $\mathrm{Res}(X^3 - u, (X + 1)^3 - v) = (1 + u - v)^3 + 27 u v$.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`):
  * Section 2 (lines 361–369): `sylvesterBlockA11`, `sylvesterBlockA12`, `sylvesterBlockA21`,
    `sylvesterBlockA22`, `blockSylvester`, `det_blockSylvester`, `det_blockSylvester_natDegree`.
  * `\label{fac:resultant-common-root}`: `resultant_ne_zero_iff_no_common_root`,
    `resultant_eq_zero_iff_exists_common_root`,
    `resultant_ne_zero_iff_no_common_root_algebraicClosure`,
    `resultant_eq_zero_iff_exists_common_root_algebraicClosure`,
    `det_blockSylvester_ne_zero_iff_no_common_root`,
    `det_blockSylvester_eq_zero_iff_exists_common_root`.
  * `\label{fac:artin-schreier-quadratic}`: `irreducible_X_sq_add_X_add_C_iff`,
    `not_irreducible_X_sq_add_X_add_C_iff`, `splits_X_sq_add_X_add_C_iff`.
  * `\label{lem:minpoly-norm}`: `minpoly_coeff_zero_eq_sign_mul_norm_gen`,
    `minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one`,
    `minpoly_coeff_zero_eq_sign_mul_norm_gen_of_isAlgebraic`,
    `minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one_of_isAlgebraic`,
    `minpoly_coeff_zero_eq_sign_mul_norm_of_adjoin_eq_top`,
    `minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_adjoin_eq_top`,
    `minpoly_coeff_zero_eq_sign_mul_norm_of_natDegree_eq_finrank`,
    `minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_natDegree_eq_finrank`.
  * `\label{lem:resultant-r3-general}`:
    `det_blockSylvester_X_pow_three_sub_C_X_add_one_pow_three_sub_C`,
    `resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C`,
    `resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C_natDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25461

open IntermediateField Polynomial
open scoped Matrix

section BlockSylvesterDefs

variable {R : Type*} [Semiring R]

/-- Top-left $n \times n$ block $A_{11} = (a_{m + i - j})$ of $S(f, g)$ at bounds $(m, n)$. -/
def sylvesterBlockA11 (f : R[X]) (m n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    let t : ℤ := (m : ℤ) + (i : ℕ) - (j : ℕ); if 0 ≤ t ∧ t ≤ m then f.coeff t.toNat else 0
/-- Definitional expansion of `sylvesterBlockA11`. -/
theorem sylvesterBlockA11_def (f : R[X]) (m n : ℕ) :
    sylvesterBlockA11 f m n = Matrix.of fun (i : Fin n) (j : Fin n) ↦
      let t : ℤ := (m : ℤ) + (i : ℕ) - (j : ℕ); if 0 ≤ t ∧ t ≤ m then f.coeff t.toNat else 0 := by
  rfl
@[simp, grind =] theorem sylvesterBlockA11_apply (f : R[X]) (m n : ℕ) (i j : Fin n) :
    sylvesterBlockA11 f m n i j =
      if 0 ≤ (m : ℤ) + (i : ℕ) - (j : ℕ) ∧ (m : ℤ) + (i : ℕ) - (j : ℕ) ≤ m then
        f.coeff ((m : ℤ) + (i : ℕ) - (j : ℕ)).toNat else 0 := by rfl

/-- Top-right $n \times m$ block $A_{12} = (a_{m - n + i - j})$ of $S(f, g)$ at bounds $(m, n)$. -/
def sylvesterBlockA12 (f : R[X]) (m n : ℕ) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦
    let t : ℤ := (m : ℤ) - n + (i : ℕ) - (j : ℕ); if 0 ≤ t ∧ t ≤ m then f.coeff t.toNat else 0
/-- Definitional expansion of `sylvesterBlockA12`. -/
theorem sylvesterBlockA12_def (f : R[X]) (m n : ℕ) :
    sylvesterBlockA12 f m n = Matrix.of fun (i : Fin n) (j : Fin m) ↦
      let t : ℤ := (m : ℤ) - n + (i : ℕ) - (j : ℕ)
      if 0 ≤ t ∧ t ≤ m then f.coeff t.toNat else 0 := by rfl
@[simp, grind =] theorem sylvesterBlockA12_apply (f : R[X]) (m n : ℕ) (i : Fin n) (j : Fin m) :
    sylvesterBlockA12 f m n i j =
      if 0 ≤ (m : ℤ) - n + (i : ℕ) - (j : ℕ) ∧ (m : ℤ) - n + (i : ℕ) - (j : ℕ) ≤ m then
        f.coeff ((m : ℤ) - n + (i : ℕ) - (j : ℕ)).toNat else 0 := by rfl

/-- Bottom-left $m \times n$ block $A_{21} = (b_{n + i - j})$ of $S(f, g)$ at bounds $(m, n)$. -/
def sylvesterBlockA21 (g : R[X]) (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦
    let t : ℤ := (n : ℤ) + (i : ℕ) - (j : ℕ); if 0 ≤ t ∧ t ≤ n then g.coeff t.toNat else 0
/-- Definitional expansion of `sylvesterBlockA21`. -/
theorem sylvesterBlockA21_def (g : R[X]) (m n : ℕ) :
    sylvesterBlockA21 g m n = Matrix.of fun (i : Fin m) (j : Fin n) ↦
      let t : ℤ := (n : ℤ) + (i : ℕ) - (j : ℕ); if 0 ≤ t ∧ t ≤ n then g.coeff t.toNat else 0 := by
  rfl
@[simp, grind =] theorem sylvesterBlockA21_apply (g : R[X]) (m n : ℕ) (i : Fin m) (j : Fin n) :
    sylvesterBlockA21 g m n i j =
      if 0 ≤ (n : ℤ) + (i : ℕ) - (j : ℕ) ∧ (n : ℤ) + (i : ℕ) - (j : ℕ) ≤ n then
        g.coeff ((n : ℤ) + (i : ℕ) - (j : ℕ)).toNat else 0 := by rfl

/-- Bottom-right $m \times m$ block $A_{22} = (b_{i - j})$ of $S(f, g)$ at bounds $(m, n)$. -/
def sylvesterBlockA22 (g : R[X]) (m n : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    let t : ℤ := (i : ℕ) - (j : ℕ); if 0 ≤ t ∧ t ≤ n then g.coeff t.toNat else 0
/-- Definitional expansion of `sylvesterBlockA22`. -/
theorem sylvesterBlockA22_def (g : R[X]) (m n : ℕ) :
    sylvesterBlockA22 g m n = Matrix.of fun (i : Fin m) (j : Fin m) ↦
      let t : ℤ := (i : ℕ) - (j : ℕ); if 0 ≤ t ∧ t ≤ n then g.coeff t.toNat else 0 := by rfl
@[simp, grind =] theorem sylvesterBlockA22_apply (g : R[X]) (m n : ℕ) (i j : Fin m) :
    sylvesterBlockA22 g m n i j =
      if 0 ≤ (i : ℤ) - (j : ℤ) ∧ (i : ℤ) - (j : ℤ) ≤ n then
        g.coeff ((i : ℤ) - (j : ℤ)).toNat else 0 := by rfl

/-- The $(n + m) \times (n + m)$ block Sylvester matrix $S(f, g)$ at bounds $(m, n)$. -/
def blockSylvester (f g : R[X]) (m n : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R :=
  Matrix.fromBlocks (sylvesterBlockA11 f m n) (sylvesterBlockA12 f m n)
    (sylvesterBlockA21 g m n) (sylvesterBlockA22 g m n)
/-- Definitional expansion of `blockSylvester` via `Matrix.fromBlocks`. -/
theorem blockSylvester_def (f g : R[X]) (m n : ℕ) :
    blockSylvester f g m n = Matrix.fromBlocks (sylvesterBlockA11 f m n)
      (sylvesterBlockA12 f m n) (sylvesterBlockA21 g m n) (sylvesterBlockA22 g m n) := by rfl

@[simp, grind =] theorem blockSylvester_inl_inl (f g : R[X]) (m n : ℕ) (i j : Fin n) :
    blockSylvester f g m n (Sum.inl i) (Sum.inl j) = sylvesterBlockA11 f m n i j := by rfl
@[simp, grind =] theorem blockSylvester_inl_inr (f g : R[X]) (m n : ℕ) (i : Fin n) (j : Fin m) :
    blockSylvester f g m n (Sum.inl i) (Sum.inr j) = sylvesterBlockA12 f m n i j := by rfl
@[simp, grind =] theorem blockSylvester_inr_inl (f g : R[X]) (m n : ℕ) (i : Fin m) (j : Fin n) :
    blockSylvester f g m n (Sum.inr i) (Sum.inl j) = sylvesterBlockA21 g m n i j := by rfl
@[simp, grind =] theorem blockSylvester_inr_inr (f g : R[X]) (m n : ℕ) (i j : Fin m) :
    blockSylvester f g m n (Sum.inr i) (Sum.inr j) = sylvesterBlockA22 g m n i j := by rfl

private def blockSylvesterRowEquiv (m n : ℕ) : Fin n ⊕ Fin m ≃ Fin (m + n) :=
  finSumFinEquiv.trans (Fin.revPerm.trans (finCongr (Nat.add_comm n m)))

private def blockSylvesterColEquiv (m n : ℕ) : Fin n ⊕ Fin m ≃ Fin (m + n) :=
  (Equiv.sumComm (Fin n) (Fin m)).trans
    ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans finSumFinEquiv)

private theorem coeff_ite_int_eq_nat (p : R[X]) {t : ℤ} {a b d : ℕ} (ht : t = (a : ℤ) - (b : ℤ)) :
    (if 0 ≤ t ∧ t ≤ d then p.coeff t.toNat else 0) =
      if b ≤ a ∧ a ≤ b + d then p.coeff (a - b) else 0 := by
  by_cases h : 0 ≤ t ∧ t ≤ d
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim,
      ite_eq_left_iff.mpr fun h' ↦ (h' ⟨by omega, by omega⟩).elim]
    congr 1; omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim,
      ite_eq_right_iff.mpr fun h' ↦ (h ⟨by omega, by omega⟩).elim]

private theorem transpose_blockSylvester_eq_submatrix (f g : R[X]) (m n : ℕ) :
    (blockSylvester f g m n)ᵀ =
      (sylvester f g m n).submatrix (blockSylvesterRowEquiv m n) (blockSylvesterColEquiv m n) := by
  ext (c | c) (r | r) <;>
    simp only [Matrix.transpose_apply, blockSylvester_inl_inl, blockSylvester_inl_inr,
      blockSylvester_inr_inl, blockSylvester_inr_inr, sylvesterBlockA11_apply,
      sylvesterBlockA12_apply, sylvesterBlockA21_apply, sylvesterBlockA22_apply,
      Matrix.submatrix_apply, blockSylvesterRowEquiv, blockSylvesterColEquiv, Equiv.trans_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.revPerm_apply, finCongr_apply,
      Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Set.mem_Icc,
      Fin.val_cast, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd] <;>
    exact coeff_ite_int_eq_nat _ (by have := c.isLt; have := r.isLt; omega)

private theorem blockSylvester_X_pow_one (m n : ℕ) :
    blockSylvester (X ^ m : R[X]) 1 m n = 1 := by
  rw [blockSylvester_def, ← Matrix.fromBlocks_one]; congr 1
  · ext i j; simp only [sylvesterBlockA11_apply, coeff_X_pow, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have := Fin.val_ne_of_ne hij
      rw [ite_eq_right_iff.mpr fun h' ↦ (hij h').elim]; split_ifs <;> first | rfl | omega
  · ext i j; simp only [sylvesterBlockA12_apply, coeff_X_pow, Matrix.zero_apply]
    have := i.isLt; have := j.isLt; split_ifs <;> first | rfl | omega
  · ext i j; simp only [sylvesterBlockA21_apply, coeff_one, Matrix.zero_apply]
    have := i.isLt; have := j.isLt; split_ifs <;> first | rfl | omega
  · ext i j; simp only [sylvesterBlockA22_apply, coeff_one, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have := Fin.val_ne_of_ne hij
      rw [ite_eq_right_iff.mpr fun h' ↦ (hij h').elim]; split_ifs <;> first | rfl | omega

end BlockSylvesterDefs

section BlockSylvesterDet

variable {R : Type*} [CommRing R]

private def blockSylvesterPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  (blockSylvesterColEquiv m n).symm.trans (blockSylvesterRowEquiv m n)

private theorem det_blockSylvester_eq_sign_mul_resultant (f g : R[X]) (m n : ℕ) :
    (blockSylvester f g m n).det =
      ((Equiv.Perm.sign (blockSylvesterPerm m n) : ℤˣ) : R) * f.resultant g m n := by
  have hsub : (sylvester f g m n).submatrix (blockSylvesterRowEquiv m n)
      (blockSylvesterColEquiv m n) =
        ((sylvester f g m n).submatrix (blockSylvesterPerm m n) id).submatrix
          (blockSylvesterColEquiv m n) (blockSylvesterColEquiv m n) := by
    ext i j; simp [Matrix.submatrix_apply, blockSylvesterPerm]
  rw [← Matrix.det_transpose, transpose_blockSylvester_eq_submatrix, hsub,
    Matrix.det_submatrix_equiv_self, Matrix.det_permute, resultant]

/-- Over any commutative ring `R`, `(blockSylvester f g m n).det = f.resultant g m n`. -/
theorem det_blockSylvester (f g : R[X]) (m n : ℕ) :
    (blockSylvester f g m n).det = f.resultant g m n := by
  have hsign : ((Equiv.Perm.sign (blockSylvesterPerm m n) : ℤˣ) : ℤ) = 1 := by
    have h := det_blockSylvester_eq_sign_mul_resultant (X ^ m : ℤ[X]) 1 m n
    rw [blockSylvester_X_pow_one, Matrix.det_one, resultant_one_right, coeff_X_pow_self,
      one_pow, mul_one] at h; exact h.symm
  have hcast : ((Equiv.Perm.sign (blockSylvesterPerm m n) : ℤˣ) : R) =
      (((Equiv.Perm.sign (blockSylvesterPerm m n) : ℤˣ) : ℤ) : R) := by simp
  rw [det_blockSylvester_eq_sign_mul_resultant, hcast, hsign, Int.cast_one, one_mul]

/-- At the actual natural degrees, `(blockSylvester f g f.natDegree g.natDegree).det` equals
`f.resultant g`. -/
theorem det_blockSylvester_natDegree (f g : R[X]) :
    (blockSylvester f g f.natDegree g.natDegree).det = f.resultant g :=
  det_blockSylvester f g f.natDegree g.natDegree

end BlockSylvesterDet

section ResultantCommonRoot

variable {F : Type*} [Field F]

/-- Over a field `F`, nonzero `f g : F[X]` satisfy `f.resultant g = 0` iff they share a root in an
algebraically closed extension `Ω` of `F`. -/
theorem resultant_eq_zero_iff_exists_common_root (Ω : Type*) [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    f.resultant g = 0 ↔ ∃ x : Ω, aeval x f = 0 ∧ aeval x g = 0 := by
  have hinj : Function.Injective (algebraMap F Ω) := (algebraMap F Ω).injective
  have hfΩ : f.map (algebraMap F Ω) ≠ 0 := Polynomial.map_ne_zero hf
  have hgΩ : g.map (algebraMap F Ω) ≠ 0 := Polynomial.map_ne_zero hg
  rw [← hinj.eq_iff, map_zero, ← resultant_map_map,
    ← natDegree_map_eq_of_injective hinj f, ← natDegree_map_eq_of_injective hinj g,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    mul_eq_zero_iff_left (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hfΩ)),
    Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨x, hx_mem, hx_eval⟩
    refine ⟨x, by simpa [IsRoot.def, eval_map_algebraMap] using (mem_roots hfΩ).mp hx_mem, ?_⟩
    simpa [IsRoot.def, eval_map_algebraMap] using
      (mem_roots hgΩ).mp ((mem_roots hgΩ).mpr hx_eval)
  · rintro ⟨x, hxf, hxg⟩
    refine ⟨x, (mem_roots hfΩ).mpr (by simpa [IsRoot.def, eval_map_algebraMap] using hxf), ?_⟩
    exact (mem_roots hgΩ).mp
      ((mem_roots hgΩ).mpr (by simpa [IsRoot.def, eval_map_algebraMap] using hxg))

/-- Over a field `F`, nonzero `f g : F[X]` satisfy `f.resultant g ≠ 0` iff they share no root in
an algebraically closed extension `Ω` of `F`. -/
theorem resultant_ne_zero_iff_no_common_root (Ω : Type*) [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    f.resultant g ≠ 0 ↔ ¬ ∃ x : Ω, aeval x f = 0 ∧ aeval x g = 0 :=
  (resultant_eq_zero_iff_exists_common_root Ω hf hg).not
/-- Specialization of `resultant_eq_zero_iff_exists_common_root` to
`AlgebraicClosure F`. -/
theorem resultant_eq_zero_iff_exists_common_root_algebraicClosure {f g : F[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    f.resultant g = 0 ↔ ∃ x : AlgebraicClosure F, aeval x f = 0 ∧ aeval x g = 0 :=
  resultant_eq_zero_iff_exists_common_root (AlgebraicClosure F) hf hg
/-- Specialization of `resultant_ne_zero_iff_no_common_root` to `AlgebraicClosure F`. -/
theorem resultant_ne_zero_iff_no_common_root_algebraicClosure {f g : F[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    f.resultant g ≠ 0 ↔ ¬ ∃ x : AlgebraicClosure F, aeval x f = 0 ∧ aeval x g = 0 :=
  resultant_ne_zero_iff_no_common_root (AlgebraicClosure F) hf hg
/-- Block Sylvester determinant form of `resultant_eq_zero_iff_exists_common_root`. -/
theorem det_blockSylvester_eq_zero_iff_exists_common_root (Ω : Type*) [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (blockSylvester f g f.natDegree g.natDegree).det = 0 ↔
      ∃ x : Ω, aeval x f = 0 ∧ aeval x g = 0 := by
  rw [det_blockSylvester_natDegree]; exact resultant_eq_zero_iff_exists_common_root Ω hf hg
/-- Block Sylvester determinant form of `resultant_ne_zero_iff_no_common_root`. -/
theorem det_blockSylvester_ne_zero_iff_no_common_root (Ω : Type*) [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (blockSylvester f g f.natDegree g.natDegree).det ≠ 0 ↔
      ¬ ∃ x : Ω, aeval x f = 0 ∧ aeval x g = 0 := by
  rw [det_blockSylvester_natDegree]; exact resultant_ne_zero_iff_no_common_root Ω hf hg
end ResultantCommonRoot

section MinpolyNorm

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem minpoly_eval_eq_sign_mul_norm_gen_sub {x : E} (hx : IsIntegral K x) (r : K) :
    (minpoly K x).eval r =
      (-1) ^ (minpoly K x).natDegree *
        Algebra.norm K (AdjoinSimple.gen K x - algebraMap K K⟮x⟯ r) := by
  set pb := IntermediateField.adjoin.powerBasis hx
  have hgen : pb.gen = AdjoinSimple.gen K x := IntermediateField.adjoin.powerBasis_gen hx
  have hdim : pb.dim = (minpoly K x).natDegree := IntermediateField.adjoin.powerBasis_dim hx
  have hchar : (Algebra.leftMulMatrix pb.basis pb.gen).charpoly = minpoly K x := by
    rw [_root_.charpoly_leftMulMatrix pb, hgen, IntermediateField.minpoly_gen]
  have hscalar : Algebra.leftMulMatrix pb.basis (algebraMap K K⟮x⟯ r) =
      Matrix.diagonal fun _ : Fin pb.dim ↦ r := by
    rw [(Algebra.leftMulMatrix pb.basis).commutes, Matrix.algebraMap_eq_diagonal]; rfl
  have hmat : (evalRingHom r).mapMatrix (Algebra.leftMulMatrix pb.basis pb.gen).charmatrix =
      -(Algebra.leftMulMatrix pb.basis (pb.gen - algebraMap K K⟮x⟯ r)) := by
    rw [map_sub, hscalar]; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · simp [hij]
  calc
    (minpoly K x).eval r
      = ((evalRingHom r).mapMatrix (Algebra.leftMulMatrix pb.basis pb.gen).charmatrix).det := by
      rw [← hchar, Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det]
    _ = (-1) ^ pb.dim * Algebra.norm K (pb.gen - algebraMap K K⟮x⟯ r) := by
      rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Algebra.norm_eq_matrix_det pb.basis]
    _ = (-1) ^ (minpoly K x).natDegree *
          Algebra.norm K (AdjoinSimple.gen K x - algebraMap K K⟮x⟯ r) := by rw [hdim, hgen]

/-- For `x : E` integral over `K`, `(minpoly K x).coeff 0` equals
`(-1) ^ (minpoly K x).natDegree * Algebra.norm K (AdjoinSimple.gen K x)`. -/
theorem minpoly_coeff_zero_eq_sign_mul_norm_gen {x : E} (hx : IsIntegral K x) :
    (minpoly K x).coeff 0 =
      (-1) ^ (minpoly K x).natDegree * Algebra.norm K (AdjoinSimple.gen K x) := by
  rw [coeff_zero_eq_eval_zero, minpoly_eval_eq_sign_mul_norm_gen_sub hx 0, map_zero, sub_zero]

/-- For `x : E` integral over `K`, `(minpoly K x).eval (-1)` equals
`(-1) ^ (minpoly K x).natDegree * Algebra.norm K (AdjoinSimple.gen K x + 1)`. -/
theorem minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one {x : E} (hx : IsIntegral K x) :
    (minpoly K x).eval (-1) =
      (-1) ^ (minpoly K x).natDegree * Algebra.norm K (AdjoinSimple.gen K x + 1) := by
  rw [minpoly_eval_eq_sign_mul_norm_gen_sub hx (-1), map_neg, map_one, sub_neg_eq_add]

/-- Algebraic-extension form of `minpoly_coeff_zero_eq_sign_mul_norm_gen`. -/
theorem minpoly_coeff_zero_eq_sign_mul_norm_gen_of_isAlgebraic [Algebra.IsAlgebraic K E] (x : E) :
    (minpoly K x).coeff 0 =
      (-1) ^ (minpoly K x).natDegree * Algebra.norm K (AdjoinSimple.gen K x) :=
  minpoly_coeff_zero_eq_sign_mul_norm_gen (Algebra.IsIntegral.isIntegral x)
/-- Algebraic-extension form of `minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one`. -/
theorem minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one_of_isAlgebraic
    [Algebra.IsAlgebraic K E] (x : E) :
    (minpoly K x).eval (-1) =
      (-1) ^ (minpoly K x).natDegree * Algebra.norm K (AdjoinSimple.gen K x + 1) :=
  minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one (Algebra.IsIntegral.isIntegral x)

private theorem minpoly_eval_eq_sign_mul_norm_sub_of_adjoin_eq_top [FiniteDimensional K E]
    {x : E} (htop : K⟮x⟯ = ⊤) (r : K) :
    (minpoly K x).eval r = (-1) ^ Module.finrank K E * Algebra.norm K (x - algebraMap K E r) := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let e : K⟮x⟯ ≃ₐ[K] E := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have hdeg : (minpoly K x).natDegree = Module.finrank K E := by
    rw [← IntermediateField.adjoin.finrank hx, e.toLinearEquiv.finrank_eq]
  have he : e (AdjoinSimple.gen K x - algebraMap K K⟮x⟯ r) = x - algebraMap K E r := by
    rw [map_sub, AlgEquiv.commutes]; rfl
  rw [minpoly_eval_eq_sign_mul_norm_gen_sub hx r, hdeg, ← Algebra.norm_eq_of_algEquiv e, he]

/-- In a finite-dimensional extension `E / K` with `K⟮x⟯ = ⊤`,
`(minpoly K x).coeff 0 = (-1) ^ Module.finrank K E * Algebra.norm K x`. -/
theorem minpoly_coeff_zero_eq_sign_mul_norm_of_adjoin_eq_top [FiniteDimensional K E]
    {x : E} (htop : K⟮x⟯ = ⊤) :
    (minpoly K x).coeff 0 = (-1) ^ Module.finrank K E * Algebra.norm K x := by
  rw [coeff_zero_eq_eval_zero, minpoly_eval_eq_sign_mul_norm_sub_of_adjoin_eq_top htop 0,
    map_zero, sub_zero]

/-- In a finite-dimensional extension `E / K` with `K⟮x⟯ = ⊤`,
`(minpoly K x).eval (-1) = (-1) ^ Module.finrank K E * Algebra.norm K (x + 1)`. -/
theorem minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_adjoin_eq_top [FiniteDimensional K E]
    {x : E} (htop : K⟮x⟯ = ⊤) :
    (minpoly K x).eval (-1) = (-1) ^ Module.finrank K E * Algebra.norm K (x + 1) := by
  rw [minpoly_eval_eq_sign_mul_norm_sub_of_adjoin_eq_top htop (-1), map_neg, map_one,
    sub_neg_eq_add]

private theorem adjoin_eq_top_of_natDegree_minpoly_eq_finrank [FiniteDimensional K E] {x : E}
    (hdeg : (minpoly K x).natDegree = Module.finrank K E) : K⟮x⟯ = ⊤ := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  exact IntermediateField.toSubalgebra_injective <| Subalgebra.toSubmodule_injective <|
    Submodule.eq_top_of_finrank_eq ((IntermediateField.adjoin.finrank hx).trans hdeg)

/-- In a finite-dimensional extension `E / K`, `(minpoly K x).natDegree = Module.finrank K E`
implies `(minpoly K x).coeff 0 = (-1) ^ Module.finrank K E * Algebra.norm K x`. -/
theorem minpoly_coeff_zero_eq_sign_mul_norm_of_natDegree_eq_finrank [FiniteDimensional K E]
    {x : E} (hdeg : (minpoly K x).natDegree = Module.finrank K E) :
    (minpoly K x).coeff 0 = (-1) ^ Module.finrank K E * Algebra.norm K x :=
  minpoly_coeff_zero_eq_sign_mul_norm_of_adjoin_eq_top
    (adjoin_eq_top_of_natDegree_minpoly_eq_finrank hdeg)

/-- In a finite-dimensional extension `E / K`, `(minpoly K x).natDegree = Module.finrank K E`
implies `(minpoly K x).eval (-1) = (-1) ^ Module.finrank K E * Algebra.norm K (x + 1)`. -/
theorem minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_natDegree_eq_finrank
    [FiniteDimensional K E] {x : E} (hdeg : (minpoly K x).natDegree = Module.finrank K E) :
    (minpoly K x).eval (-1) = (-1) ^ Module.finrank K E * Algebra.norm K (x + 1) :=
  minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_adjoin_eq_top
    (adjoin_eq_top_of_natDegree_minpoly_eq_finrank hdeg)

end MinpolyNorm

section CubicResultant

variable {R : Type*} [CommRing R]

private theorem coeff_X_pow_three_sub_C (u : R) (k : ℕ) :
    (X ^ 3 - C u : R[X]).coeff k = if k = 3 then 1 else if k = 0 then -u else 0 := by
  rw [coeff_sub, coeff_X_pow, coeff_C]; split_ifs with h3 h0 <;> simp_all

private theorem coeff_X_add_one_pow_three_sub_C (v : R) (k : ℕ) :
    ((X + 1) ^ 3 - C v : R[X]).coeff k =
      if k = 3 then 1 else if k = 2 then 3 else if k = 1 then 3
      else if k = 0 then 1 - v else 0 := by
  have hexp : ((X + 1) ^ 3 - C v : R[X]) = X ^ 3 + C 3 * X ^ 2 + C 3 * X + C (1 - v) := by
    simp only [map_sub, C_1, C_ofNat]; ring
  rw [hexp]; simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases k with _ | _ | _ | _ | k <;> simp

private theorem sylvesterBlockA11_X_pow_three_sub_C (u : R) :
    sylvesterBlockA11 (X ^ 3 - C u : R[X]) 3 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sylvesterBlockA11_apply]

/-- Schur-complement evaluation of `(blockSylvester (X ^ 3 - C u) ((X + 1) ^ 3 - C v) 3 3).det`. -/
theorem det_blockSylvester_X_pow_three_sub_C_X_add_one_pow_three_sub_C (u v : R) :
    (blockSylvester (X ^ 3 - C u) ((X + 1) ^ 3 - C v) 3 3).det =
      (1 + u - v) ^ 3 + 27 * u * v := by
  rw [blockSylvester_def, sylvesterBlockA11_X_pow_three_sub_C, Matrix.det_fromBlocks_one₁₁,
    Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
    sylvesterBlockA22_apply, sylvesterBlockA21_apply, sylvesterBlockA12_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, coeff_X_pow_three_sub_C, coeff_X_add_one_pow_three_sub_C]
  norm_num; ring

/-- Over any commutative ring `R`, `resultant (X ^ 3 - C u) ((X + 1) ^ 3 - C v) 3 3` equals
`(1 + u - v) ^ 3 + 27 * u * v`. -/
theorem resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C (u v : R) :
    Polynomial.resultant (X ^ 3 - C u) ((X + 1) ^ 3 - C v) 3 3 = (1 + u - v) ^ 3 + 27 * u * v := by
  rw [← det_blockSylvester, det_blockSylvester_X_pow_three_sub_C_X_add_one_pow_three_sub_C]

private lemma natDegree_X_pow_three_sub_C [Nontrivial R] (u : R) :
    (X ^ 3 - C u : R[X]).natDegree = 3 := by compute_degree!

private lemma natDegree_X_add_one_pow_three_sub_C [Nontrivial R] (v : R) :
    ((X + 1) ^ 3 - C v : R[X]).natDegree = 3 := by
  have hexp : ((X + 1) ^ 3 - C v : R[X]) = X ^ 3 + C 3 * X ^ 2 + C 3 * X + C (1 - v) := by
    simp only [map_sub, C_1, C_ofNat]; ring
  rw [hexp]; compute_degree!

/-- Default-degree resultant `resultant (X ^ 3 - C u) ((X + 1) ^ 3 - C v)`. -/
theorem resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C_natDegree (u v : R) :
    Polynomial.resultant (X ^ 3 - C u) ((X + 1) ^ 3 - C v) = (1 + u - v) ^ 3 + 27 * u * v := by
  nontriviality R
  rw [resultant, ← resultant, natDegree_X_pow_three_sub_C, natDegree_X_add_one_pow_three_sub_C,
    resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C]

end CubicResultant

section ArtinSchreierQuadratic

attribute [local instance] ZMod.algebra

variable {K : Type*} [Field K]

private theorem monic_X_sq_add_X_add_C (c : K) : (X ^ 2 + X + C c : K[X]).Monic := by monicity!
private theorem natDegree_X_sq_add_X_add_C (c : K) : (X ^ 2 + X + C c : K[X]).natDegree = 2 := by
  compute_degree!

variable [Finite K] [CharP K 2]

/-- Over a finite field `K` of characteristic `2`, `X ^ 2 + X + C c` is reducible iff
`Algebra.trace (ZMod 2) K c = 0`. -/
theorem not_irreducible_X_sq_add_X_add_C_iff (c : K) :
    ¬ Irreducible (X ^ 2 + X + C c : K[X]) ↔ Algebra.trace (ZMod 2) K c = 0 := by
  have hm : (X ^ 2 + X + C c : K[X]).Monic := monic_X_sq_add_X_add_C c
  have hd : (X ^ 2 + X + C c : K[X]).natDegree = 2 := natDegree_X_sq_add_X_add_C c
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero, Classical.not_forall,
    FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (K := ZMod 2) (L := K) c, Nat.card_zmod]
  refine exists_congr fun y ↦ ?_
  simp only [not_not, IsRoot.def, eval_add, eval_pow, eval_X, eval_C, CharTwo.sub_eq_add]
  exact ⟨CharTwo.add_eq_zero.mp, fun h ↦ by rw [h, CharTwo.add_self_eq_zero]⟩

/-- Over a finite field `K` of characteristic `2`, `X ^ 2 + X + C c` is irreducible iff
`Algebra.trace (ZMod 2) K c = 1`. -/
theorem irreducible_X_sq_add_X_add_C_iff (c : K) :
    Irreducible (X ^ 2 + X + C c : K[X]) ↔ Algebra.trace (ZMod 2) K c = 1 := by
  rw [← not_iff_not, not_irreducible_X_sq_add_X_add_C_iff]
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (Algebra.trace (ZMod 2) K c) with h | h <;> simp [h]

/-- Over a finite field `K` of characteristic `2`, `X ^ 2 + X + C c` splits over `K` iff
`Algebra.trace (ZMod 2) K c = 0`. -/
theorem splits_X_sq_add_X_add_C_iff (c : K) :
    (X ^ 2 + X + C c : K[X]).Splits ↔ Algebra.trace (ZMod 2) K c = 0 := by
  rw [FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (K := ZMod 2) (L := K) c, Nat.card_zmod]
  constructor
  · intro hsp
    have hdeg : (X ^ 2 + X + C c : K[X]).degree ≠ 0 := by
      rw [degree_eq_natDegree (monic_X_sq_add_X_add_C c).ne_zero, natDegree_X_sq_add_X_add_C]
      decide
    obtain ⟨y, hy⟩ := hsp.exists_eval_eq_zero hdeg
    simp only [eval_add, eval_pow, eval_X, eval_C] at hy
    exact ⟨y, by rw [CharTwo.sub_eq_add]; exact CharTwo.add_eq_zero.mp hy⟩
  · rintro ⟨y, rfl⟩
    have hfac : (X ^ 2 + X + C (y ^ 2 - y) : K[X]) = (X - C y) * (X - C (y + 1)) := by
      have h2 : (2 : K[X]) = 0 := CharTwo.two_eq_zero
      rw [CharTwo.sub_eq_add, map_add, map_add, map_pow, C_1]
      linear_combination (X + C y * X) * h2
    rw [hfac]; exact Splits.mul (Splits.X_sub_C y) (Splits.X_sub_C (y + 1))

end ArtinSchreierQuadratic

section Examples

example : (blockSylvester (X ^ 2 - 1 : ℤ[X]) (X + C 2) 2 1).det = 3 ∧
    (X ^ 2 - 1 : ℤ[X]).resultant (X + C 2) 2 1 = 3 := by
  have hres : (X ^ 2 - 1 : ℤ[X]).resultant (X + C 2) 2 1 = 3 := by
    rw [resultant_X_add_C_right (f := (X ^ 2 - 1 : ℤ[X])) 2 (2 : ℤ) (by compute_degree!)]; simp
  exact ⟨(det_blockSylvester _ _ 2 1).trans hres, hres⟩

private theorem trace_zmod_two_eq_of_algebra {K : Type*} [Field K] [CharP K 2]
    (alg : Algebra (ZMod 2) K) (c : K) :
    @Algebra.trace (ZMod 2) K _ _ alg c = @Algebra.trace (ZMod 2) K _ _ (ZMod.algebra K 2) c := by
  obtain rfl : alg = ZMod.algebra K 2 := Subsingleton.elim _ _; rfl

example : (∃ c : GaloisField 2 2, Irreducible (X ^ 2 + X + C c : (GaloisField 2 2)[X])) ∧
    (X ^ 2 + X + C (1 : GaloisField 2 2) : (GaloisField 2 2)[X]).Splits ∧
    ∃ x : GaloisField 2 2, (minpoly (ZMod 2) x).coeff 0 = Algebra.norm (ZMod 2) x ∧
      (minpoly (ZMod 2) x).eval (-1) = Algebra.norm (ZMod 2) (x + 1) := by
  obtain ⟨c, hc⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := GaloisField 2 2) 1
  refine ⟨⟨c, (irreducible_X_sq_add_X_add_C_iff c).mpr ?_⟩, ?_, ?_⟩
  · rwa [← trace_zmod_two_eq_of_algebra (inferInstance : Algebra (ZMod 2) (GaloisField 2 2)) c]
  · rw [splits_X_sq_add_X_add_C_iff,
      ← trace_zmod_two_eq_of_algebra (inferInstance : Algebra (ZMod 2) (GaloisField 2 2)) 1]
    change Algebra.trace (ZMod 2) (GaloisField 2 2) (algebraMap (ZMod 2) (GaloisField 2 2) 1) = 0
    rw [Algebra.trace_algebraMap, GaloisField.finrank 2 two_ne_zero]; decide
  · have hnot : c ∉ (⊥ : IntermediateField (ZMod 2) (GaloisField 2 2)) := by
      rintro ⟨a, rfl⟩
      change Algebra.trace (ZMod 2) (GaloisField 2 2) (algebraMap (ZMod 2) (GaloisField 2 2) a) = 1
        at hc
      rw [Algebra.trace_algebraMap, GaloisField.finrank 2 two_ne_zero] at hc; revert a hc; decide
    have hdvd : Module.finrank (ZMod 2) ↥(ZMod 2)⟮c⟯ ∣ 2 := by
      simpa [GaloisField.finrank 2 two_ne_zero] using
        (IntermediateField.le_iff_finrank_dvd (ZMod 2)⟮c⟯ ⊤).mp le_top
    have hne1 : Module.finrank (ZMod 2) ↥(ZMod 2)⟮c⟯ ≠ 1 := fun h1 ↦
      hnot (((IntermediateField.eq_iff_finrank_eq _ _).mpr
        (h1.trans IntermediateField.finrank_bot.symm)) ▸
          IntermediateField.mem_adjoin_simple_self (ZMod 2) c)
    have htop : (ZMod 2)⟮c⟯ = ⊤ := (IntermediateField.eq_iff_finrank_eq _ _).mpr <| by
      rw [IntermediateField.finrank_top', GaloisField.finrank 2 two_ne_zero]
      exact ((Nat.Prime.dvd_iff_eq Nat.prime_two hne1).mp hdvd).symm
    exact ⟨c, by rw [minpoly_coeff_zero_eq_sign_mul_norm_of_adjoin_eq_top htop,
      GaloisField.finrank 2 two_ne_zero, neg_one_sq, one_mul],
      by rw [minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_adjoin_eq_top htop,
        GaloisField.finrank 2 two_ne_zero, neg_one_sq, one_mul]⟩

example : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (blockSylvester (X ^ 3 - C (2 : ZMod 5)) ((X + 1) ^ 3 - C (4 : ZMod 5)) 3 3).det = 0 ∧
      (∃ x : AlgebraicClosure (ZMod 5), aeval x (X ^ 3 - C (2 : ZMod 5) : (ZMod 5)[X]) = 0 ∧
        aeval x ((X + 1) ^ 3 - C (4 : ZMod 5) : (ZMod 5)[X]) = 0) ∧
      Polynomial.resultant (X ^ 3 - C (2 : ZMod 5)) ((X + 1) ^ 3 - C (2 : ZMod 5)) = 4 ∧
      ¬ ∃ x : AlgebraicClosure (ZMod 5), aeval x (X ^ 3 - C (2 : ZMod 5) : (ZMod 5)[X]) = 0 ∧
        aeval x ((X + 1) ^ 3 - C (2 : ZMod 5) : (ZMod 5)[X]) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf : (X ^ 3 - C (2 : ZMod 5) : (ZMod 5)[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_X_pow_three_sub_C]; omega)
  have hg (v : ZMod 5) : ((X + 1) ^ 3 - C v : (ZMod 5)[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_X_add_one_pow_three_sub_C]; omega)
  have hres0 : (X ^ 3 - C (2 : ZMod 5)).resultant ((X + 1) ^ 3 - C (4 : ZMod 5)) = 0 := by
    rw [resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C_natDegree]; decide
  have hres4 : (X ^ 3 - C (2 : ZMod 5)).resultant ((X + 1) ^ 3 - C (2 : ZMod 5)) = 4 := by
    rw [resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C_natDegree]; decide
  refine ⟨by rw [det_blockSylvester_X_pow_three_sub_C_X_add_one_pow_three_sub_C]; decide,
    (resultant_eq_zero_iff_exists_common_root_algebraicClosure hf (hg 4)).mp hres0, hres4,
    (resultant_ne_zero_iff_no_common_root_algebraicClosure hf (hg 2)).mp (by rw [hres4]; decide)⟩

end Examples

end Papers.arxiv_2604_25461
