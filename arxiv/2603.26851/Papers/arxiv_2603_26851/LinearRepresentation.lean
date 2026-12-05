module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangzhou Liu, "The nontrivial kernel of
   Manturov-Nikonov map from classical braids to virtual braids", arXiv:2603.26851,
   https://arxiv.org/abs/2603.26851v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateLaurent
public import PaperLib.GroupTheory.Braid.VirtualCylindricalBraid
public import TauCeti.KnotTheory.Burau.Basic
public import PaperLib.KnotTheory.Burau.HeckeTower
public import PaperLib.KnotTheory.Burau.BigelowKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Group

/-!
# Linear Representation of Virtual Cylindrical Braid Groups and Burau Restriction

Definition 3, Remark 1, and the cyclic-shift order property used in Theorem 2 of Yangzhou Liu,
*"The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual braids"*
(`arXiv:2603.26851v1`), over any commutative ring $R$ with units $t, s \in R^\times$ and universally
over $\mathbb{Z}[t^{\pm 1}, s^{\pm 1}] = \mathrm{BivariateLaurent}\;\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2603_26851.virtualCrossingMatrix`, `Papers.arxiv_2603_26851.virtualCrossingGL`,
  `Papers.arxiv_2603_26851.virtualCrossingMatrix_mul_self`,
  `Papers.arxiv_2603_26851.det_virtualCrossingMatrix`,
  `Papers.arxiv_2603_26851.det_virtualCrossingGL`
- `Papers.arxiv_2603_26851.cyclicShiftMatrix`, `Papers.arxiv_2603_26851.cyclicShiftMatrixInv`,
  `Papers.arxiv_2603_26851.cyclicShiftGL`, `Papers.arxiv_2603_26851.cyclicShiftGL_pow_self`,
  `Papers.arxiv_2603_26851.orderOf_cyclicShiftGL`, `Papers.arxiv_2603_26851.det_cyclicShiftGL`
- `Papers.arxiv_2603_26851.mnLinearRep`, `Papers.arxiv_2603_26851.mnLinearRep_comp_ofBraid`,
  `Papers.arxiv_2603_26851.mnLinearRep_ofBraid`,
  `Papers.arxiv_2603_26851.mnLinearRep_ofCylindrical_ofBraid`,
  `Papers.arxiv_2603_26851.det_mnLinearRep_ofCylindrical_deltaC`,
  `Papers.arxiv_2603_26851.map_mnLinearRep`
- `Papers.arxiv_2603_26851.mnUniversalLinearRep`,
  `Papers.arxiv_2603_26851.mnUniversalLinearRep_ofBraid`,
  `Papers.arxiv_2603_26851.evalTwo_mnUniversalLinearRep`

## Source correspondence

- `main.tex` (`arXiv:2603.26851v1`):
  - Lines 78–98 (Definition 3): `virtualCrossingMatrix`, `virtualCrossingGL`, `cyclicShiftMatrix`,
    `cyclicShiftGL`, `mnLinearRep`, `mnUniversalLinearRep`.
  - Lines 99–101 (Remark 1): `mnLinearRep_comp_ofBraid`, `mnLinearRep_ofBraid`,
    `mnLinearRep_ofCylindrical_ofBraid`, `mnUniversalLinearRep_ofBraid`.
  - Line 129 (Theorem 2 proof, order of $\rho(\zeta)$): `cyclicShiftGL_pow_self`,
    `orderOf_cyclicShiftGL`, `det_cyclicShiftGL`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_26851

open TauCeti TauCeti.KnotTheory KnotTheory PaperLib
open scoped Matrix

/-! ### 1. Elementary Two-Block Helper and Virtual Crossing Matrices -/

section VirtualCrossing

variable {R : Type*} [CommRing R]

private def twoBlockMatrix {n : ℕ} (p00 p01 p10 p11 : R) (u v : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b ↦
    if a = u then (if b = u then p00 else if b = v then p01 else 0)
    else if a = v then (if b = u then p10 else if b = v then p11 else 0)
    else if a = b then 1 else 0

private lemma matrix_eq_of_mulVec_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (h : ∀ x : Fin n → R, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j; have hij := congrFun (h (Pi.single j 1)) i
  have hsingle (M : Matrix (Fin n) (Fin n) R) : (M *ᵥ Pi.single j 1) i = M i j := by
    rw [Matrix.mulVec_apply, dotProduct]
    exact (Finset.sum_eq_single j (fun b _ hbj ↦ by simp [Pi.single_eq_of_ne hbj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by simp)
  rwa [hsingle, hsingle] at hij

private lemma twoBlockMatrix_mulVec {n : ℕ} (p00 p01 p10 p11 : R) {u v : Fin n} (huv : u ≠ v)
    (x : Fin n → R) (a : Fin n) :
    (twoBlockMatrix p00 p01 p10 p11 u v *ᵥ x) a =
      if a = u then p00 * x u + p01 * x v
      else if a = v then p10 * x u + p11 * x v else x a := by
  rw [Matrix.mulVec_apply, dotProduct]; simp only [Matrix.row_apply]
  by_cases ha : a = u ∨ a = v
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have h0 : ∑ b ∈ (Finset.univ.erase u).erase v,
        twoBlockMatrix p00 p01 p10 p11 u v a b * x b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rcases Finset.mem_erase.mp hb with ⟨hbv, hbu⟩
        rcases ha with rfl | rfl <;> simp [twoBlockMatrix, (Finset.mem_erase.mp hbu).1, hbv]
    rw [h0, add_zero]
    rcases ha with rfl | rfl <;> simp [twoBlockMatrix, huv.symm]
  · rw [not_or] at ha
    rw [ite_eq_right ha.1, ite_eq_right ha.2]
    exact (Finset.sum_eq_single a (fun b _ hba ↦ by simp [twoBlockMatrix, ha.1, ha.2, hba.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h)).trans (by simp [twoBlockMatrix, ha.1, ha.2])

private lemma twoBlockMatrix_strand_comm {n : ℕ} (p00 p01 p10 p11 q00 q01 q10 q11 : R)
    {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    twoBlockMatrix p00 p01 p10 p11 (BraidGroup.strand i) (BraidGroup.strandSucc i) *
        twoBlockMatrix q00 q01 q10 q11 (BraidGroup.strand j) (BraidGroup.strandSucc j) =
      twoBlockMatrix q00 q01 q10 q11 (BraidGroup.strand j) (BraidGroup.strandSucc j) *
        twoBlockMatrix p00 p01 p10 p11 (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
  have huu' : BraidGroup.strand i ≠ BraidGroup.strand j :=
    Fin.ne_of_val_ne (by simp [BraidGroup.val_strand]; omega)
  have huv' : BraidGroup.strand i ≠ BraidGroup.strandSucc j :=
    Fin.ne_of_val_ne (by simp [BraidGroup.val_strand, BraidGroup.val_strandSucc]; omega)
  have hvu' : BraidGroup.strandSucc i ≠ BraidGroup.strand j :=
    Fin.ne_of_val_ne (by simp [BraidGroup.val_strand, BraidGroup.val_strandSucc]; omega)
  have hvv' : BraidGroup.strandSucc i ≠ BraidGroup.strandSucc j :=
    Fin.ne_of_val_ne (by simp [BraidGroup.val_strandSucc]; omega)
  have huv := BraidGroup.strand_ne_strandSucc i; have hu'v' := BraidGroup.strand_ne_strandSucc j
  refine matrix_eq_of_mulVec_eq fun x ↦ funext fun a ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [twoBlockMatrix_mulVec _ _ _ _ huv, twoBlockMatrix_mulVec _ _ _ _ hu'v']
  split_ifs <;> simp_all

private lemma burauMatrix_eq_twoBlockMatrix {n : ℕ} (t : R) (i : Fin (n - 1)) :
    burauMatrix t i =
      twoBlockMatrix (1 - t) t 1 0 (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
  refine matrix_eq_of_mulVec_eq fun x ↦ funext fun a ↦ ?_
  have hne := BraidGroup.strand_ne_strandSucc i
  rw [burauMatrix_mulVec, burauRow_dotProduct, twoBlockMatrix_mulVec _ _ _ _ hne, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, burauCol_apply]
  split_ifs; all_goals simp_all
  ring

/-- Elementary virtual crossing matrix on $n$ strands at generator `i : Fin (n - 1)` for `s : Rˣ`,
with block `(0, s; s⁻¹, 0)` on `(strand i, strandSucc i)` and `1` elsewhere on the diagonal. -/
def virtualCrossingMatrix {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b ↦
    if a = BraidGroup.strand i then (if b = BraidGroup.strandSucc i then (s : R) else 0)
    else if a = BraidGroup.strandSucc i then (if b = BraidGroup.strand i then ↑s⁻¹ else 0)
    else if a = b then 1 else 0

/-- Definitional formula for `virtualCrossingMatrix`. -/
theorem virtualCrossingMatrix_def {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    virtualCrossingMatrix s i = Matrix.of fun a b ↦
      if a = BraidGroup.strand i then (if b = BraidGroup.strandSucc i then (s : R) else 0)
      else if a = BraidGroup.strandSucc i then (if b = BraidGroup.strand i then ↑s⁻¹ else 0)
      else if a = b then 1 else 0 := (rfl)

/-- Entry formula for `virtualCrossingMatrix s i` at `(a, b)`. -/
theorem virtualCrossingMatrix_apply {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) (a b : Fin n) :
    virtualCrossingMatrix s i a b =
      if a = BraidGroup.strand i then (if b = BraidGroup.strandSucc i then (s : R) else 0)
      else if a = BraidGroup.strandSucc i then (if b = BraidGroup.strand i then ↑s⁻¹ else 0)
      else if a = b then 1 else 0 := (rfl)

/-- Diagonal `(strand i, strand i)` entry of `virtualCrossingMatrix s i` is `0`. -/
@[simp, grind =] theorem virtualCrossingMatrix_apply_strand_strand {n : ℕ} (s : Rˣ)
    (i : Fin (n - 1)) :
    virtualCrossingMatrix s i (BraidGroup.strand i) (BraidGroup.strand i) = 0 := by
  simp [virtualCrossingMatrix_apply, BraidGroup.strand_ne_strandSucc i]

/-- Off-diagonal `(strand i, strandSucc i)` entry of `virtualCrossingMatrix s i` is `s`. -/
@[simp, grind =] theorem virtualCrossingMatrix_apply_strand_strandSucc {n : ℕ} (s : Rˣ)
    (i : Fin (n - 1)) :
    virtualCrossingMatrix s i (BraidGroup.strand i) (BraidGroup.strandSucc i) = (s : R) := by
  simp [virtualCrossingMatrix_apply]

/-- Off-diagonal `(strandSucc i, strand i)` entry of `virtualCrossingMatrix s i` is `s⁻¹`. -/
@[simp, grind =] theorem virtualCrossingMatrix_apply_strandSucc_strand {n : ℕ} (s : Rˣ)
    (i : Fin (n - 1)) :
    virtualCrossingMatrix s i (BraidGroup.strandSucc i) (BraidGroup.strand i) = ↑s⁻¹ := by
  simp [virtualCrossingMatrix_apply, (BraidGroup.strand_ne_strandSucc i).symm]

/-- Diagonal `(strandSucc i, strandSucc i)` entry of `virtualCrossingMatrix s i` is `0`. -/
@[simp, grind =] theorem virtualCrossingMatrix_apply_strandSucc_strandSucc {n : ℕ} (s : Rˣ)
    (i : Fin (n - 1)) :
    virtualCrossingMatrix s i (BraidGroup.strandSucc i) (BraidGroup.strandSucc i) = 0 := by
  simp [virtualCrossingMatrix_apply, (BraidGroup.strand_ne_strandSucc i).symm]

/-- Outside rows `strand i` and `strandSucc i`, `virtualCrossingMatrix s i` agrees with `1`. -/
theorem virtualCrossingMatrix_apply_of_ne {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) {a : Fin n}
    (h₁ : a ≠ BraidGroup.strand i) (h₂ : a ≠ BraidGroup.strandSucc i) (b : Fin n) :
    virtualCrossingMatrix s i a b = if a = b then 1 else 0 := by
  simp [virtualCrossingMatrix_apply, h₁, h₂]

private lemma virtualCrossingMatrix_eq_twoBlockMatrix {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    virtualCrossingMatrix s i =
      twoBlockMatrix 0 (s : R) ↑s⁻¹ 0 (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
  ext a b; have hne := BraidGroup.strand_ne_strandSucc i
  dsimp [virtualCrossingMatrix, twoBlockMatrix]; split_ifs <;> simp_all

/-- Every elementary virtual crossing matrix is an involution. -/
@[simp, grind =] theorem virtualCrossingMatrix_mul_self {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    virtualCrossingMatrix s i * virtualCrossingMatrix s i = 1 := by
  refine matrix_eq_of_mulVec_eq fun x ↦ funext fun a ↦ ?_
  have hne := BraidGroup.strand_ne_strandSucc i
  rw [virtualCrossingMatrix_eq_twoBlockMatrix, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simp only [twoBlockMatrix_mulVec _ _ _ _ hne]; split_ifs <;> simp_all [← mul_assoc]

/-- Every elementary virtual crossing matrix has determinant `-1`. -/
@[simp, grind =] theorem det_virtualCrossingMatrix {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    (virtualCrossingMatrix s i).det = -1 := by
  let d : Fin n → R := Function.update 1 (BraidGroup.strand i) (s : R)
  let di : Fin n → R := Function.update 1 (BraidGroup.strand i) ((s⁻¹ : Rˣ) : R)
  have hddi : Matrix.diagonal d * Matrix.diagonal di = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext a b
    by_cases hab : a = b
    · subst hab; by_cases hau : a = BraidGroup.strand i <;> simp [d, di, hau]
    · simp [hab]
  have hconj : virtualCrossingMatrix s i =
      Matrix.diagonal d * burauMatrix (1 : R) i * Matrix.diagonal di := by
    ext a b; have hne := BraidGroup.strand_ne_strandSucc i
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
      virtualCrossingMatrix_apply, burauMatrix_eq_twoBlockMatrix]
    dsimp [twoBlockMatrix, d, di]; split_ifs <;> simp_all
  have hmul : (virtualCrossingMatrix s i).det =
      (Matrix.diagonal d * Matrix.diagonal di).det * (burauMatrix (1 : R) i).det := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
  rw [hmul, hddi, Matrix.det_one, det_burauMatrix, one_mul]

/-- Scalar base change for `virtualCrossingMatrix` along a ring homomorphism `φ : R →+* S`. -/
@[simp, grind =] theorem map_virtualCrossingMatrix {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (s : Rˣ) (i : Fin (n - 1)) :
    (virtualCrossingMatrix s i).map φ = virtualCrossingMatrix (Units.map φ.toMonoidHom s) i := by
  ext a b; simp only [Matrix.map_apply, virtualCrossingMatrix_apply]; split_ifs <;> simp

/-- Bundled general linear element in `GL (Fin n) R` for the `i`-th virtual crossing. -/
def virtualCrossingGL {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) : Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨virtualCrossingMatrix s i, virtualCrossingMatrix s i,
    virtualCrossingMatrix_mul_self s i, virtualCrossingMatrix_mul_self s i⟩

/-- Underlying matrix of `virtualCrossingGL s i` is `virtualCrossingMatrix s i`. -/
@[simp, grind =] theorem coe_virtualCrossingGL {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    (virtualCrossingGL s i : Matrix (Fin n) (Fin n) R) = virtualCrossingMatrix s i := (rfl)

/-- `virtualCrossingGL s i` is an involution in `GL (Fin n) R`. -/
@[simp, grind =] theorem virtualCrossingGL_mul_self {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    virtualCrossingGL s i * virtualCrossingGL s i = 1 :=
  Units.ext (virtualCrossingMatrix_mul_self s i)

/-- Inverse of `virtualCrossingGL s i` equals itself. -/
@[simp, grind =] theorem virtualCrossingGL_inv {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    (virtualCrossingGL s i)⁻¹ = virtualCrossingGL s i :=
  inv_eq_of_mul_eq_one_right (virtualCrossingGL_mul_self s i)

/-- Determinant of `virtualCrossingGL s i` in `Rˣ` is `-1`. -/
@[simp, grind =] theorem det_virtualCrossingGL {n : ℕ} (s : Rˣ) (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup.det (virtualCrossingGL s i) = -1 :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply])

end VirtualCrossing

/-! ### 2. Cyclic Shift Permutation Matrix, Exact Order, and Determinant -/

section CyclicShift

/-- Cyclic shift permutation matrix $\rho(\zeta)$ with block form `[0 | I_{n-1}; 1 | 0]` in
`Matrix (Fin n) (Fin n) R`, having `1` at `(a, cyclicShiftPerm n a)` and `0` elsewhere. -/
def cyclicShiftMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b ↦ if b = BraidGroup.cyclicShiftPerm n a then 1 else 0

/-- Definitional formula for `cyclicShiftMatrix R n`. -/
theorem cyclicShiftMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    cyclicShiftMatrix R n =
      Matrix.of fun a b ↦ if b = BraidGroup.cyclicShiftPerm n a then 1 else 0 := (rfl)

/-- Entry of `cyclicShiftMatrix R n` at `(a, b)`. -/
@[simp, grind =] theorem cyclicShiftMatrix_apply (R : Type*) [CommRing R] {n : ℕ} (a b : Fin n) :
    cyclicShiftMatrix R n a b = if b = BraidGroup.cyclicShiftPerm n a then 1 else 0 := (rfl)

/-- Top `(n - 1) × n` block `[0 | I_{n-1}]` of `cyclicShiftMatrix R n` (`a.1 + 1 < n`). -/
theorem cyclicShiftMatrix_apply_of_lt (R : Type*) [CommRing R] {n : ℕ} {a : Fin n}
    (ha : a.1 + 1 < n) (b : Fin n) :
    cyclicShiftMatrix R n a b = if b = ⟨a.1 + 1, ha⟩ then 1 else 0 := by
  rw [cyclicShiftMatrix_apply, show BraidGroup.cyclicShiftPerm n a = ⟨a.1 + 1, ha⟩ from
    Fin.ext (by simp [Nat.mod_eq_of_lt ha])]

/-- Bottom row `[1 | 0]` of `cyclicShiftMatrix R (m + 1)` at `Fin.last m`. -/
theorem cyclicShiftMatrix_apply_last (R : Type*) [CommRing R] (m : ℕ) (b : Fin (m + 1)) :
    cyclicShiftMatrix R (m + 1) (Fin.last m) b = if b = 0 then 1 else 0 := by
  rw [cyclicShiftMatrix_apply, BraidGroup.cyclicShiftPerm_last]

/-- Inverse (transpose) cyclic shift matrix in `Matrix (Fin n) (Fin n) R`. -/
def cyclicShiftMatrixInv (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b ↦ if a = BraidGroup.cyclicShiftPerm n b then 1 else 0

/-- Definitional formula for `cyclicShiftMatrixInv R n`. -/
theorem cyclicShiftMatrixInv_def (R : Type*) [CommRing R] (n : ℕ) :
    cyclicShiftMatrixInv R n =
      Matrix.of fun a b ↦ if a = BraidGroup.cyclicShiftPerm n b then 1 else 0 := (rfl)

/-- Entry of `cyclicShiftMatrixInv R n` at `(a, b)`. -/
@[simp, grind =] theorem cyclicShiftMatrixInv_apply (R : Type*) [CommRing R] {n : ℕ}
    (a b : Fin n) :
    cyclicShiftMatrixInv R n a b = if a = BraidGroup.cyclicShiftPerm n b then 1 else 0 := (rfl)

/-- `cyclicShiftMatrix R n` coincides with `(BraidGroup.cyclicShiftPerm n).permMatrix R`. -/
theorem cyclicShiftMatrix_eq_permMatrix (R : Type*) [CommRing R] (n : ℕ) :
    cyclicShiftMatrix R n = (BraidGroup.cyclicShiftPerm n).permMatrix R := by
  ext a b; simp [cyclicShiftMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- `cyclicShiftMatrixInv R n` coincides with `((BraidGroup.cyclicShiftPerm n)⁻¹).permMatrix R`. -/
theorem cyclicShiftMatrixInv_eq_permMatrix (R : Type*) [CommRing R] (n : ℕ) :
    cyclicShiftMatrixInv R n = ((BraidGroup.cyclicShiftPerm n)⁻¹).permMatrix R := by
  ext a b; simp [cyclicShiftMatrixInv_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- Right inverse identity `cyclicShiftMatrix R n * cyclicShiftMatrixInv R n = 1`. -/
@[simp, grind =] theorem cyclicShiftMatrix_mul_cyclicShiftMatrixInv (R : Type*) [CommRing R]
    (n : ℕ) : cyclicShiftMatrix R n * cyclicShiftMatrixInv R n = 1 := by
  rw [cyclicShiftMatrix_eq_permMatrix, cyclicShiftMatrixInv_eq_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Left inverse identity `cyclicShiftMatrixInv R n * cyclicShiftMatrix R n = 1`. -/
@[simp, grind =] theorem cyclicShiftMatrixInv_mul_cyclicShiftMatrix (R : Type*) [CommRing R]
    (n : ℕ) : cyclicShiftMatrixInv R n * cyclicShiftMatrix R n = 1 := by
  rw [cyclicShiftMatrix_eq_permMatrix, cyclicShiftMatrixInv_eq_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Scalar base change for `cyclicShiftMatrix` along a ring homomorphism `φ : R →+* S`. -/
@[simp, grind =] theorem map_cyclicShiftMatrix {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) : (cyclicShiftMatrix R n).map φ = cyclicShiftMatrix S n := by
  ext a b; simp only [Matrix.map_apply, cyclicShiftMatrix_apply]; split_ifs <;> simp

/-- Conjugating any $n \times n$ matrix `M` by `cyclicShiftMatrix R n` shifts both row and column
indices forward along `BraidGroup.cyclicShiftPerm n`. -/
theorem cyclicShiftMatrix_mul_mul_inv_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (a d : Fin n) :
    (cyclicShiftMatrix R n * M * cyclicShiftMatrixInv R n) a d =
      M (BraidGroup.cyclicShiftPerm n a) (BraidGroup.cyclicShiftPerm n d) := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (BraidGroup.cyclicShiftPerm n d)
    (fun c _ hc ↦ by simp [cyclicShiftMatrixInv_apply, hc])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  rw [cyclicShiftMatrixInv_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply]
  refine (Finset.sum_eq_single (BraidGroup.cyclicShiftPerm n a)
    (fun b _ hb ↦ by simp [cyclicShiftMatrix_apply, hb])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  rw [cyclicShiftMatrix_apply, ite_eq_left rfl, one_mul]

/-- Bundled general linear element $\rho(\zeta) \in \mathrm{GL}_n(R)$ for the cyclic shift. -/
def cyclicShiftGL (R : Type*) [CommRing R] (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨cyclicShiftMatrix R n, cyclicShiftMatrixInv R n,
    cyclicShiftMatrix_mul_cyclicShiftMatrixInv R n,
    cyclicShiftMatrixInv_mul_cyclicShiftMatrix R n⟩

/-- Underlying matrix of `cyclicShiftGL R n` is `cyclicShiftMatrix R n`. -/
@[simp, grind =] theorem coe_cyclicShiftGL (R : Type*) [CommRing R] (n : ℕ) :
    (cyclicShiftGL R n : Matrix (Fin n) (Fin n) R) = cyclicShiftMatrix R n := (rfl)

/-- Underlying matrix of `(cyclicShiftGL R n)⁻¹` is `cyclicShiftMatrixInv R n`. -/
theorem val_cyclicShiftGL_inv (R : Type*) [CommRing R] (n : ℕ) :
    Units.val ((cyclicShiftGL R n)⁻¹) = cyclicShiftMatrixInv R n := (rfl)

/-- Realization of `cyclicShiftGL R n` via `(Matrix.permMatrixHom).toHomUnits` on
`(BraidGroup.cyclicShiftPerm n)⁻¹`. -/
theorem cyclicShiftGL_eq_permMatrixHom (R : Type*) [CommRing R] (n : ℕ) :
    cyclicShiftGL R n =
      (Matrix.permMatrixHom (R := R)).toHomUnits (BraidGroup.cyclicShiftPerm n)⁻¹ :=
  Units.ext <| by rw [coe_cyclicShiftGL, MonoidHom.coe_toHomUnits, Matrix.permMatrixHom_apply,
    inv_inv, cyclicShiftMatrix_eq_permMatrix]

/-- The `n`-th power of `cyclicShiftGL R n` is the identity in `GL (Fin n) R`. -/
@[simp, grind =] theorem cyclicShiftGL_pow_self (R : Type*) [CommRing R] (n : ℕ) :
    cyclicShiftGL R n ^ n = 1 := by
  rw [cyclicShiftGL_eq_permMatrixHom, ← map_pow, inv_pow, BraidGroup.cyclicShiftPerm_pow_self,
    inv_one, map_one]

private lemma val_cyclicShiftPerm_pow {n : ℕ} (r : ℕ) (k : Fin n) :
    ((BraidGroup.cyclicShiftPerm n ^ r) k : ℕ) = (k.1 + r) % n := by
  induction r generalizing k with
  | zero => simp [Nat.mod_eq_of_lt k.2]
  | succ r ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, BraidGroup.val_cyclicShiftPerm_apply,
      Nat.mod_add_mod, Nat.add_right_comm k.1 1 r, Nat.add_assoc k.1 r 1]

/-- Over any nontrivial commutative ring `R` and `1 ≤ n`, `cyclicShiftGL R n` has exact order `n`.
-/
theorem orderOf_cyclicShiftGL (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    orderOf (cyclicShiftGL R n) = n := by
  refine orderOf_eq_iff (by omega) |>.mpr ⟨cyclicShiftGL_pow_self R n, fun m hmn hm0 hpow ↦ ?_⟩
  have hmat : ((cyclicShiftGL R n ^ m : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = (BraidGroup.cyclicShiftPerm n ^ m).permMatrix R := by
    rw [cyclicShiftGL_eq_permMatrixHom, ← map_pow, MonoidHom.coe_toHomUnits,
      Matrix.permMatrixHom_apply, ← inv_pow, inv_inv]
  have hentry := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦
    (g : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨m, hmn⟩) hpow
  rw [hmat, Units.val_one] at hentry
  have hpm : (BraidGroup.cyclicShiftPerm n ^ m) ⟨0, by omega⟩ = ⟨m, hmn⟩ :=
    Fin.ext (by rw [val_cyclicShiftPerm_pow, Nat.zero_add, Nat.mod_eq_of_lt hmn])
  have h1 : ((BraidGroup.cyclicShiftPerm n ^ m).permMatrix R) ⟨0, by omega⟩ ⟨m, hmn⟩ = 1 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hpm]
  have h0 : (1 : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨m, hmn⟩ = 0 :=
    Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))
  exact one_ne_zero (h1.symm.trans (hentry.trans h0))

private lemma sign_permHom_tauAscSweep (n len : ℕ) (hlen : len ≤ n - 1) :
    Equiv.Perm.sign
      (VirtualCylindricalBraidGroup.permHom n (VirtualCylindricalBraidGroup.tauAscSweep n 0 len)) =
      (-1 : ℤˣ) ^ len := by
  induction len with
  | zero => simp
  | succ l ih =>
    have hl : l < n - 1 := by omega
    rw [VirtualCylindricalBraidGroup.tauAscSweep_succ, zero_add,
      VirtualCylindricalBraidGroup.tauNat_eq_tau hl, map_mul, map_mul, ih (by omega),
      VirtualCylindricalBraidGroup.permHom_tau, BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc ⟨l, hl⟩), pow_succ]

/-- Determinant of `cyclicShiftMatrix R n` for `1 ≤ n` equals `(-1) ^ (n - 1)`. -/
theorem det_cyclicShiftMatrix (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (cyclicShiftMatrix R n).det = (-1 : R) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hsign : Equiv.Perm.sign (BraidGroup.cyclicShiftPerm (m + 1)) = (-1 : ℤˣ) ^ m := by
    rw [← VirtualCylindricalBraidGroup.permHom_deltaV (m + 1),
      VirtualCylindricalBraidGroup.deltaV_def]
    exact sign_permHom_tauAscSweep (m + 1) m le_rfl
  rw [cyclicShiftMatrix_eq_permMatrix, Matrix.det_permutation, hsign, Nat.add_sub_cancel,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- Determinant of `cyclicShiftGL R n` in `Rˣ` for `1 ≤ n` equals `(-1) ^ (n - 1)`. -/
theorem det_cyclicShiftGL (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Matrix.GeneralLinearGroup.det (cyclicShiftGL R n) = (-1 : Rˣ) ^ (n - 1) :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, det_cyclicShiftMatrix R hn])

end CyclicShift

/-! ### 3. Linear Representation $\rho : VCB_n \to \mathrm{GL}_n(R)$ and Burau Restriction -/

section LinearRepresentation

variable {R : Type*} [CommRing R]

private lemma cyclicShift_conj_twoBlockMatrix {n : ℕ} (p00 p01 p10 p11 : R) (u v : Fin n) :
    cyclicShiftMatrix R n *
        twoBlockMatrix p00 p01 p10 p11
          (BraidGroup.cyclicShiftPerm n u) (BraidGroup.cyclicShiftPerm n v) *
        cyclicShiftMatrixInv R n =
      twoBlockMatrix p00 p01 p10 p11 u v := by
  ext a d; rw [cyclicShiftMatrix_mul_mul_inv_apply]
  dsimp [twoBlockMatrix]; simp only [(BraidGroup.cyclicShiftPerm n).injective.eq_iff]

private lemma cyclicShift_shift_twoBlockMatrix {n : ℕ} (p00 p01 p10 p11 : R) {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    cyclicShiftMatrix R n *
        twoBlockMatrix p00 p01 p10 p11 (BraidGroup.strand j) (BraidGroup.strandSucc j) *
        cyclicShiftMatrixInv R n =
      twoBlockMatrix p00 p01 p10 p11 (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
  have hu : BraidGroup.cyclicShiftPerm n (BraidGroup.strand i) = BraidGroup.strand j :=
    Fin.ext (by simp [BraidGroup.val_strand, hij, Nat.mod_eq_of_lt (by omega : j.1 < n)])
  have hv : BraidGroup.cyclicShiftPerm n (BraidGroup.strandSucc i) = BraidGroup.strandSucc j :=
    Fin.ext (by simp [BraidGroup.val_strandSucc, ← hij, Nat.mod_eq_of_lt (by omega : i.1 + 2 < n)])
  rw [← hu, ← hv, cyclicShift_conj_twoBlockMatrix]

private lemma cyclicShift_sq_wrap_twoBlockMatrix {n : ℕ} (p00 p01 p10 p11 : R) (h : 0 < n - 1) :
    cyclicShiftMatrix R n ^ 2 *
        twoBlockMatrix p00 p01 p10 p11 (BraidGroup.strand ⟨0, h⟩) (BraidGroup.strandSucc ⟨0, h⟩) *
        cyclicShiftMatrixInv R n ^ 2 =
      twoBlockMatrix p00 p01 p10 p11
        (BraidGroup.strand ⟨n - 2, by omega⟩) (BraidGroup.strandSucc ⟨n - 2, by omega⟩) := by
  let u := BraidGroup.strand (⟨n - 2, by omega⟩ : Fin (n - 1))
  let v := BraidGroup.strandSucc (⟨n - 2, by omega⟩ : Fin (n - 1))
  have hsq (k : Fin n) : BraidGroup.cyclicShiftPerm n (BraidGroup.cyclicShiftPerm n k) =
      (BraidGroup.cyclicShiftPerm n ^ 2) k := by rw [sq, Equiv.Perm.mul_apply]
  have hu : BraidGroup.cyclicShiftPerm n (BraidGroup.cyclicShiftPerm n u) =
      BraidGroup.strand ⟨0, h⟩ := Fin.ext <| by
    rw [hsq, val_cyclicShiftPerm_pow, BraidGroup.val_strand, BraidGroup.val_strand,
      show n - 2 + 2 = n by omega, Nat.mod_self]
  have hv : BraidGroup.cyclicShiftPerm n (BraidGroup.cyclicShiftPerm n v) =
      BraidGroup.strandSucc ⟨0, h⟩ := Fin.ext <| by
    rw [hsq, val_cyclicShiftPerm_pow, BraidGroup.val_strandSucc, BraidGroup.val_strandSucc,
      show n - 2 + 1 + 2 = n + 1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : 1 < n), zero_add]
  have hassoc : cyclicShiftMatrix R n ^ 2 *
      twoBlockMatrix p00 p01 p10 p11 (BraidGroup.strand ⟨0, h⟩) (BraidGroup.strandSucc ⟨0, h⟩) *
      cyclicShiftMatrixInv R n ^ 2 =
      cyclicShiftMatrix R n * (cyclicShiftMatrix R n *
        twoBlockMatrix p00 p01 p10 p11
          (BraidGroup.cyclicShiftPerm n (BraidGroup.cyclicShiftPerm n u))
          (BraidGroup.cyclicShiftPerm n (BraidGroup.cyclicShiftPerm n v)) *
        cyclicShiftMatrixInv R n) * cyclicShiftMatrixInv R n := by
    rw [sq, sq, ← hu, ← hv]; simp only [Matrix.mul_assoc]
  rw [hassoc, cyclicShift_conj_twoBlockMatrix, cyclicShift_conj_twoBlockMatrix]

private lemma conj_sl_braid_of_shift {G : Type*} [Group G] {n : ℕ} (f : Fin (n - 1) → G) (z : G)
    (hbraid : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → f i * f j * f i = f j * f i * f j)
    (hshift : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → z * f j * z⁻¹ = f i) (h : 1 < n - 1) :
    let sl := z * f ⟨0, by omega⟩ * z⁻¹
    sl * f ⟨0, by omega⟩ * sl = f ⟨0, by omega⟩ * sl * f ⟨0, by omega⟩ := by
  intro sl; have hb := hbraid (i := ⟨0, by omega⟩) (j := ⟨1, h⟩) rfl
  have hs := hshift (i := ⟨0, by omega⟩) (j := ⟨1, h⟩) rfl
  calc sl * f ⟨0, by omega⟩ * sl = z * (f ⟨0, by omega⟩ * f ⟨1, h⟩ * f ⟨0, by omega⟩) * z⁻¹ := by
        dsimp [sl]; rw [← hs]; group
    _ = z * (f ⟨1, h⟩ * f ⟨0, by omega⟩ * f ⟨1, h⟩) * z⁻¹ := by rw [hb]
    _ = f ⟨0, by omega⟩ * sl * f ⟨0, by omega⟩ := by dsimp [sl]; rw [← hs]; group

private lemma conj_sl_comm_of_shift {G : Type*} [Group G] {n : ℕ} (f : Fin (n - 1) → G) (z : G)
    (hcomm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 → f i * f j = f j * f i)
    (hshift : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → z * f j * z⁻¹ = f i)
    (h : 2 < n - 1) {j : Fin (n - 1)} (hj : 1 ≤ j.1 ∧ j.1 ≤ n - 3) :
    let sl := z * f ⟨0, by omega⟩ * z⁻¹
    sl * f j = f j * sl := by
  intro sl; let j' : Fin (n - 1) := ⟨j.1 + 1, by omega⟩
  have hc := hcomm (i := ⟨0, by omega⟩) (j := j') (by dsimp [j']; omega)
  have hs := hshift (i := j) (j := j') rfl
  calc sl * f j = z * (f ⟨0, by omega⟩ * f j') * z⁻¹ := by dsimp [sl]; rw [← hs]; group
    _ = z * (f j' * f ⟨0, by omega⟩) * z⁻¹ := by rw [hc]
    _ = f j * sl := by dsimp [sl]; rw [← hs]; group

private lemma virtualCrossingGL_mul_comm {n : ℕ} (s : Rˣ) {i j : Fin (n - 1)}
    (hij : i.1 + 1 < j.1) :
    virtualCrossingGL s i * virtualCrossingGL s j =
      virtualCrossingGL s j * virtualCrossingGL s i :=
  Units.ext <| by
    simp only [Units.val_mul, coe_virtualCrossingGL, virtualCrossingMatrix_eq_twoBlockMatrix]
    exact twoBlockMatrix_strand_comm _ _ _ _ _ _ _ _ (Or.inl hij)

private lemma burauGL_mul_virtualCrossingGL_comm {n : ℕ} (t s : Rˣ) {i j : Fin (n - 1)}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    burauGL t i * virtualCrossingGL s j = virtualCrossingGL s j * burauGL t i :=
  Units.ext <| by
    simp only [Units.val_mul, coe_burauGL, coe_virtualCrossingGL,
      burauMatrix_eq_twoBlockMatrix, virtualCrossingMatrix_eq_twoBlockMatrix]
    exact twoBlockMatrix_strand_comm _ _ _ _ _ _ _ _ hij

private lemma virtualCrossingGL_braid {n : ℕ} (s : Rˣ) {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    virtualCrossingGL s i * virtualCrossingGL s j * virtualCrossingGL s i =
      virtualCrossingGL s j * virtualCrossingGL s i * virtualCrossingGL s j := by
  apply Units.ext
  have hjs : BraidGroup.strand j = BraidGroup.strandSucc i :=
    Fin.ext (by simp [BraidGroup.val_strand, BraidGroup.val_strandSucc, hij])
  have huv := BraidGroup.strand_ne_strandSucc i
  have hvw : BraidGroup.strandSucc i ≠ BraidGroup.strandSucc j :=
    hjs ▸ BraidGroup.strand_ne_strandSucc j
  have huw : BraidGroup.strand i ≠ BraidGroup.strandSucc j :=
    Fin.ne_of_val_ne (by simp [BraidGroup.val_strand, BraidGroup.val_strandSucc]; omega)
  simp only [Units.val_mul, coe_virtualCrossingGL, virtualCrossingMatrix_eq_twoBlockMatrix, hjs]
  refine matrix_eq_of_mulVec_eq fun x ↦ funext fun a ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [twoBlockMatrix_mulVec _ _ _ _ huv, twoBlockMatrix_mulVec _ _ _ _ hvw]
  split_ifs <;> simp_all [← mul_assoc]

private lemma virtualCrossingGL_burauGL_mixed_detour {n : ℕ} (t s : Rˣ) {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    virtualCrossingGL s i * virtualCrossingGL s j * burauGL t i =
      burauGL t j * virtualCrossingGL s i * virtualCrossingGL s j := by
  apply Units.ext
  have hjs : BraidGroup.strand j = BraidGroup.strandSucc i :=
    Fin.ext (by simp [BraidGroup.val_strand, BraidGroup.val_strandSucc, hij])
  have huv := BraidGroup.strand_ne_strandSucc i
  have hvw : BraidGroup.strandSucc i ≠ BraidGroup.strandSucc j :=
    hjs ▸ BraidGroup.strand_ne_strandSucc j
  have huw : BraidGroup.strand i ≠ BraidGroup.strandSucc j :=
    Fin.ne_of_val_ne (by simp [BraidGroup.val_strand, BraidGroup.val_strandSucc]; omega)
  simp only [Units.val_mul, coe_virtualCrossingGL, coe_burauGL,
    virtualCrossingMatrix_eq_twoBlockMatrix, burauMatrix_eq_twoBlockMatrix, hjs]
  refine matrix_eq_of_mulVec_eq fun x ↦ funext fun a ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [twoBlockMatrix_mulVec _ _ _ _ huv, twoBlockMatrix_mulVec _ _ _ _ hvw]
  split_ifs; all_goals simp_all
  ring

private lemma cyclicShiftGL_burauGL_shift {n : ℕ} (t : Rˣ) {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    cyclicShiftGL R n * burauGL t j * (cyclicShiftGL R n)⁻¹ = burauGL t i :=
  Units.ext <| by
    simp only [Units.val_mul, coe_cyclicShiftGL, coe_burauGL, val_cyclicShiftGL_inv,
      burauMatrix_eq_twoBlockMatrix]
    exact cyclicShift_shift_twoBlockMatrix _ _ _ _ hij

private lemma cyclicShiftGL_burauGL_wrap {n : ℕ} (t : Rˣ) (h : 0 < n - 1) :
    cyclicShiftGL R n ^ 2 * burauGL t ⟨0, h⟩ * (cyclicShiftGL R n ^ 2)⁻¹ =
      burauGL t ⟨n - 2, by omega⟩ :=
  Units.ext <| by
    simp only [← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, coe_cyclicShiftGL, coe_burauGL,
      val_cyclicShiftGL_inv, burauMatrix_eq_twoBlockMatrix]
    exact cyclicShift_sq_wrap_twoBlockMatrix _ _ _ _ h

private lemma cyclicShiftGL_virtualCrossingGL_shift {n : ℕ} (s : Rˣ) {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    cyclicShiftGL R n * virtualCrossingGL s j * (cyclicShiftGL R n)⁻¹ = virtualCrossingGL s i :=
  Units.ext <| by
    simp only [Units.val_mul, coe_cyclicShiftGL, coe_virtualCrossingGL, val_cyclicShiftGL_inv,
      virtualCrossingMatrix_eq_twoBlockMatrix]
    exact cyclicShift_shift_twoBlockMatrix _ _ _ _ hij

private lemma cyclicShiftGL_virtualCrossingGL_wrap {n : ℕ} (s : Rˣ) (h : 0 < n - 1) :
    cyclicShiftGL R n ^ 2 * virtualCrossingGL s ⟨0, h⟩ * (cyclicShiftGL R n ^ 2)⁻¹ =
      virtualCrossingGL s ⟨n - 2, by omega⟩ :=
  Units.ext <| by
    simp only [← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, coe_cyclicShiftGL,
      coe_virtualCrossingGL, val_cyclicShiftGL_inv, virtualCrossingMatrix_eq_twoBlockMatrix]
    exact cyclicShift_sq_wrap_twoBlockMatrix _ _ _ _ h

/-- Manturov–Nikonov linear representation $\rho : VCB_n \to \mathrm{GL}_n(R)$ (Definition 3 of
`arXiv:2603.26851v1`), sending $\sigma_i \mapsto$ `burauGL t i`, $\tau_i \mapsto$
`virtualCrossingGL s i`, and $\zeta \mapsto$ `cyclicShiftGL R n`. -/
def mnLinearRep (n : ℕ) (t s : Rˣ) :
    VirtualCylindricalBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  have hss_comm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 →
      burauGL (n := n) t i * burauGL t j = burauGL t j * burauGL t i := fun hij ↦ by
    rw [← burau_sigma, ← burau_sigma, ← map_mul, ← map_mul,
      BraidGroup.sigma_mul_sigma_comm (Or.inl (by omega))]
  have hss_braid : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 →
      burauGL (n := n) t i * burauGL t j * burauGL t i =
        burauGL t j * burauGL t i * burauGL t j := fun hij ↦ by
    rw [← burau_sigma, ← burau_sigma, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      BraidGroup.sigma_braid (Or.inl hij)]
  VirtualCylindricalBraidGroup.lift
    (burauGL (n := n) t) (virtualCrossingGL (n := n) s) (cyclicShiftGL R n) hss_comm hss_braid
    (cyclicShiftGL_burauGL_shift t) (cyclicShiftGL_burauGL_wrap t)
    (conj_sl_braid_of_shift _ _ hss_braid (cyclicShiftGL_burauGL_shift t))
    (conj_sl_comm_of_shift _ _ hss_comm (cyclicShiftGL_burauGL_shift t))
    (virtualCrossingGL_mul_self s) (virtualCrossingGL_mul_comm s) (virtualCrossingGL_braid s)
    (cyclicShiftGL_virtualCrossingGL_shift s) (cyclicShiftGL_virtualCrossingGL_wrap s)
    (conj_sl_braid_of_shift _ _ (virtualCrossingGL_braid s)
      (cyclicShiftGL_virtualCrossingGL_shift s))
    (conj_sl_comm_of_shift _ _ (virtualCrossingGL_mul_comm s)
      (cyclicShiftGL_virtualCrossingGL_shift s))
    (burauGL_mul_virtualCrossingGL_comm t s) (virtualCrossingGL_burauGL_mixed_detour t s)

/-- Evaluating `mnLinearRep n t s` on a classical generator `sigma i` gives `burauGL t i`. -/
@[simp, grind =] theorem mnLinearRep_sigma {n : ℕ} (t s : Rˣ) (i : Fin (n - 1)) :
    mnLinearRep n t s (VirtualCylindricalBraidGroup.sigma i) = burauGL t i := by
  rw [mnLinearRep, VirtualCylindricalBraidGroup.lift_sigma]

/-- Evaluating `mnLinearRep n t s` on a virtual generator `tau i` gives `virtualCrossingGL s i`. -/
@[simp, grind =] theorem mnLinearRep_tau {n : ℕ} (t s : Rˣ) (i : Fin (n - 1)) :
    mnLinearRep n t s (VirtualCylindricalBraidGroup.tau i) = virtualCrossingGL s i := by
  rw [mnLinearRep, VirtualCylindricalBraidGroup.lift_tau]

/-- Evaluating `mnLinearRep n t s` on the cyclic shift `zeta` gives `cyclicShiftGL R n`. -/
@[simp, grind =] theorem mnLinearRep_zeta (n : ℕ) (t s : Rˣ) :
    mnLinearRep n t s VirtualCylindricalBraidGroup.zeta = cyclicShiftGL R n := by
  rw [mnLinearRep, VirtualCylindricalBraidGroup.lift_zeta]

/-- **Remark 1 (`arXiv:2603.26851v1`)**: restricting `mnLinearRep n t s` to `BraidGroup n` via
`VirtualCylindricalBraidGroup.ofBraid n` recovers `TauCeti.KnotTheory.burau n t`. -/
@[simp] theorem mnLinearRep_comp_ofBraid (n : ℕ) (t s : Rˣ) :
    (mnLinearRep n t s).comp (VirtualCylindricalBraidGroup.ofBraid n) = burau n t :=
  BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, VirtualCylindricalBraidGroup.ofBraid_sigma, mnLinearRep_sigma,
      burau_sigma]

/-- Pointwise form of Remark 1 on `VirtualCylindricalBraidGroup.ofBraid n b`. -/
@[simp, grind =] theorem mnLinearRep_ofBraid (n : ℕ) (t s : Rˣ) (b : BraidGroup n) :
    mnLinearRep n t s (VirtualCylindricalBraidGroup.ofBraid n b) = burau n t b :=
  DFunLike.congr_fun (mnLinearRep_comp_ofBraid n t s) b

/-- Evaluating `mnLinearRep n t s` on `ofCylindrical n (CylindricalBraidGroup.ofBraid n b)`
recovers `TauCeti.KnotTheory.burau n t b`. -/
@[simp] theorem mnLinearRep_ofCylindrical_ofBraid (n : ℕ) (t s : Rˣ) (b : BraidGroup n) :
    mnLinearRep n t s
        (VirtualCylindricalBraidGroup.ofCylindrical n (CylindricalBraidGroup.ofBraid n b)) =
      burau n t b := by
  rw [show VirtualCylindricalBraidGroup.ofCylindrical n (CylindricalBraidGroup.ofBraid n b) =
    VirtualCylindricalBraidGroup.ofBraid n b by
    rw [VirtualCylindricalBraidGroup.ofBraid_def, MonoidHom.comp_apply], mnLinearRep_ofBraid]

/-- Determinant of `mnLinearRep n t s` on the cylindrical torus braid `deltaC n` equals
`(-t) ^ (n - 1)`. -/
theorem det_mnLinearRep_ofCylindrical_deltaC (n : ℕ) (t s : Rˣ) :
    Matrix.GeneralLinearGroup.det
        (mnLinearRep n t s
          (VirtualCylindricalBraidGroup.ofCylindrical n (CylindricalBraidGroup.deltaC n))) =
      (-t) ^ (n - 1) := by
  rw [CylindricalBraidGroup.deltaC_def, mnLinearRep_ofCylindrical_ofBraid, det_burau,
    BraidGroup.exponentSum_torusBraid, toAdd_ofAdd, zpow_natCast]

/-- Scalar functoriality of `mnLinearRep` along any ring homomorphism `φ : R →+* S`. -/
@[simp] theorem map_mnLinearRep {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (t s : Rˣ)
    (w : VirtualCylindricalBraidGroup n) :
    Matrix.GeneralLinearGroup.map φ (mnLinearRep n t s w) =
      mnLinearRep n (Units.map φ.toMonoidHom t) (Units.map φ.toMonoidHom s) w := by
  have hhom : (Matrix.GeneralLinearGroup.map φ).comp (mnLinearRep n t s) =
      mnLinearRep n (Units.map φ.toMonoidHom t) (Units.map φ.toMonoidHom s) :=
    VirtualCylindricalBraidGroup.hom_ext
      (fun i ↦ Units.ext (by simp [map_burauMatrix])) (fun i ↦ Units.ext (by simp))
      (Units.ext (by simp))
  exact DFunLike.congr_fun hhom w

end LinearRepresentation

/-! ### 4. Universal Bivariate Laurent Representation over $\mathbb{Z}[t^{\pm 1}, s^{\pm 1}]$ -/

section UniversalBivariate

/-- Universal Manturov–Nikonov linear representation
$\rho : VCB_n \to \mathrm{GL}_n(\mathbb{Z}[t^{\pm 1}, s^{\pm 1}])$ over
`LaurentPolynomial.BivariateLaurent ℤ`, with $t = x$ (`varXUnit ℤ`) and $s = y$ (`varYUnit ℤ`). -/
noncomputable def mnUniversalLinearRep (n : ℕ) :
    VirtualCylindricalBraidGroup n →*
      Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial.BivariateLaurent ℤ) :=
  mnLinearRep n (LaurentPolynomial.varXUnit ℤ) (LaurentPolynomial.varYUnit ℤ)

/-- Definitional formula for `mnUniversalLinearRep`. -/
theorem mnUniversalLinearRep_def (n : ℕ) :
    mnUniversalLinearRep n =
      mnLinearRep n (LaurentPolynomial.varXUnit ℤ) (LaurentPolynomial.varYUnit ℤ) := (rfl)

/-- Evaluating `mnUniversalLinearRep n` on `sigma i` gives `burauGL (varXUnit ℤ) i`. -/
@[simp, grind =] theorem mnUniversalLinearRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    mnUniversalLinearRep n (VirtualCylindricalBraidGroup.sigma i) =
      burauGL (LaurentPolynomial.varXUnit ℤ) i := by
  rw [mnUniversalLinearRep_def, mnLinearRep_sigma]

/-- Evaluating `mnUniversalLinearRep n` on `tau i` gives `virtualCrossingGL (varYUnit ℤ) i`. -/
@[simp, grind =] theorem mnUniversalLinearRep_tau {n : ℕ} (i : Fin (n - 1)) :
    mnUniversalLinearRep n (VirtualCylindricalBraidGroup.tau i) =
      virtualCrossingGL (LaurentPolynomial.varYUnit ℤ) i := by
  rw [mnUniversalLinearRep_def, mnLinearRep_tau]

/-- Evaluating `mnUniversalLinearRep n` on `zeta` gives `cyclicShiftGL (BivariateLaurent ℤ) n`. -/
@[simp, grind =] theorem mnUniversalLinearRep_zeta (n : ℕ) :
    mnUniversalLinearRep n VirtualCylindricalBraidGroup.zeta =
      cyclicShiftGL (LaurentPolynomial.BivariateLaurent ℤ) n := by
  rw [mnUniversalLinearRep_def, mnLinearRep_zeta]

/-- Evaluating `mnUniversalLinearRep n` on `VirtualCylindricalBraidGroup.ofBraid n b` gives
`burau n (LaurentPolynomial.varXUnit ℤ) b`. -/
@[simp, grind =] theorem mnUniversalLinearRep_ofBraid_eq_burau (n : ℕ) (b : BraidGroup n) :
    mnUniversalLinearRep n (VirtualCylindricalBraidGroup.ofBraid n b) =
      burau n (LaurentPolynomial.varXUnit ℤ) b := by
  rw [mnUniversalLinearRep_def, mnLinearRep_ofBraid]

/-- **Remark 1 over $\mathbb{Z}[t^{\pm 1}, s^{\pm 1}]$**: on any classical braid `b : BraidGroup n`,
`mnUniversalLinearRep n (ofBraid n b)` is the scalar base-change along
`LaurentPolynomial.C : LaurentPolynomial ℤ →+* BivariateLaurent ℤ` of the universal univariate
Burau matrix `TauCeti.KnotTheory.burau n (LaurentPolynomial.genericUnit ℤ) b`. -/
theorem mnUniversalLinearRep_ofBraid (n : ℕ) (b : BraidGroup n) :
    mnUniversalLinearRep n (VirtualCylindricalBraidGroup.ofBraid n b) =
      Matrix.GeneralLinearGroup.map
        (LaurentPolynomial.C : LaurentPolynomial ℤ →+* LaurentPolynomial.BivariateLaurent ℤ)
        (burau n (LaurentPolynomial.genericUnit ℤ) b) := by
  have hunit : Units.map
      (LaurentPolynomial.C :
        LaurentPolynomial ℤ →+* LaurentPolynomial.BivariateLaurent ℤ).toMonoidHom
      (LaurentPolynomial.genericUnit ℤ) = LaurentPolynomial.varXUnit ℤ :=
    Units.ext <| by
      simp [LaurentPolynomial.varXUnit_val, LaurentPolynomial.varX_def]
  rw [mnUniversalLinearRep_ofBraid_eq_burau, map_burau, hunit]

/-- Specializing `mnUniversalLinearRep n w` via `LaurentPolynomial.evalTwo (Int.castRingHom R) t s`
recovers `mnLinearRep n t s w` over any commutative ring `R` and units `t s : Rˣ`. -/
theorem evalTwo_mnUniversalLinearRep {R : Type*} [CommRing R] (n : ℕ) (t s : Rˣ)
    (w : VirtualCylindricalBraidGroup n) :
    Matrix.GeneralLinearGroup.map (LaurentPolynomial.evalTwo (Int.castRingHom R) t s)
        (mnUniversalLinearRep n w) =
      mnLinearRep n t s w := by
  rw [mnUniversalLinearRep_def, map_mnLinearRep]
  have ht : Units.map (LaurentPolynomial.evalTwo (Int.castRingHom R) t s).toMonoidHom
      (LaurentPolynomial.varXUnit ℤ) = t := Units.ext (by simp [LaurentPolynomial.evalTwo_varX])
  have hs : Units.map (LaurentPolynomial.evalTwo (Int.castRingHom R) t s).toMonoidHom
      (LaurentPolynomial.varYUnit ℤ) = s := Units.ext (by simp [LaurentPolynomial.evalTwo_varY])
  rw [ht, hs]

end UniversalBivariate

end Papers.arxiv_2603_26851
