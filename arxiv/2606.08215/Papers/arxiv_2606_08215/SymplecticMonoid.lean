module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symplectic Block Monoid $\mathcal{S}_{[n_1,\dots,n_k]}$ and Congruence

This module formalizes the block-integer monoid $\mathcal{S}_{[n_1,\dots,n_k]}$, its
block-transpose adjoint $\mathbb{H}^*$, the symplectic form $\mathbb{J}$, the phase-space
exponent action `SMat.actFst` / `SMat.actSnd`, and the modular congruence $\equiv$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».SMat`: block-integer matrix data for
  $\mathcal{S}_{[d_1,\dots,d_k]}$.
* `Papers.«arxiv-2606.08215».SMat.toMatrix`: realization of `SMat d` inside
  $\mathrm{M}_{2k}(\mathbb{Z})$.
* `Papers.«arxiv-2606.08215».SMat.adjoint`: block-transpose adjoint $\mathbb{H}^*$.
* `Papers.«arxiv-2606.08215».J2`, `Papers.«arxiv-2606.08215».SMat.J`: standard $2 \times 2$
  and $2k \times 2k$ symplectic forms.
* `Papers.«arxiv-2606.08215».SMat.actFst`, `Papers.«arxiv-2606.08215».SMat.actSnd`:
  phase-space linear action of $\mathbb{H}$ on exponent vectors.
* `Papers.«arxiv-2606.08215».SMat.Congruent`: modular congruence $\equiv$ and its equivalence
  with $\mathbb{D}\mathbb{H} \equiv \mathbb{D}\mathbb{G} \pmod{\mathrm{lcm}(d_1,\dots,d_k)}$.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2, Definition 2.3 (`\label{def_11}`):
  $\mathcal{S}_{[n_1,\dots,n_k]}$, $\mathbb{H}^*$, $\mathbb{D}$, $\equiv$, $\mathbb{J}$,
  and $J_2$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08215

open Matrix

/-- Block-integer matrix data representing an element of $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
structure SMat {k : ℕ} (d : Fin k → ℕ) where
  /-- Unscaled $2 \times 2$ integer block $A_{ij}$ at block position $(i, j)$. -/
  blk : Fin k → Fin k → Matrix (Fin 2) (Fin 2) ℤ

/-- Two elements of $\mathcal{S}_{[d_1,\dots,d_k]}$ are equal iff all their $2 \times 2$ blocks
coincide. -/
@[ext]
theorem SMat.ext {k : ℕ} {d : Fin k → ℕ} {A B : SMat d}
    (h : ∀ i j, A.blk i j = B.blk i j) : A = B := by
  cases A; cases B; simp only [mk.injEq]; funext i j; exact h i j

/-- Realization of `A : SMat d` as a $2k \times 2k$ integer matrix with $(i,j)$-block
$(d_i / \gcd(d_i, d_j)) A_{ij}$. -/
def SMat.toMatrix {k : ℕ} {d : Fin k → ℕ} (A : SMat d) :
    Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℤ :=
  Matrix.of fun ⟨i, α⟩ ⟨j, β⟩ ↦ ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * A.blk i j α β

/-- Explicit matrix formula for `SMat.toMatrix`. -/
theorem SMat.toMatrix_def {k : ℕ} {d : Fin k → ℕ} (A : SMat d) :
    A.toMatrix =
      Matrix.of fun ⟨i, α⟩ ⟨j, β⟩ ↦ ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * A.blk i j α β := by
  rfl

/-- Entry of `SMat.toMatrix` at block-row `(i, α)` and block-column `(j, β)`. -/
@[simp]
theorem SMat.toMatrix_apply {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (i j : Fin k) (α β : Fin 2) :
    A.toMatrix (i, α) (j, β) = ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * A.blk i j α β := by
  rfl

/-- When all dimensions $d_i$ are nonzero, `SMat.toMatrix` is injective. -/
theorem SMat.toMatrix_injective {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] :
    Function.Injective (SMat.toMatrix (d := d)) := by
  intro A B h
  refine SMat.ext fun i j ↦ Matrix.ext fun α β ↦ ?_
  have h1 := congr_fun (congr_fun h (i, α)) (j, β)
  simp only [SMat.toMatrix_apply] at h1
  have hpos : 0 < d i / Nat.gcd (d i) (d j) :=
    Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos (d i)))
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos (d i)))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne') h1

/-- Integer structure coefficient $(\gcd(d_i, d_l) d_j) / (\gcd(d_i, d_j) \gcd(d_j, d_l))$
governing block multiplication in $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
def smatMulCoeff {k : ℕ} (d : Fin k → ℕ) (i j l : Fin k) : ℕ :=
  (Nat.gcd (d i) (d l) * d j) / (Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l))

/-- Explicit quotient formula for `smatMulCoeff`. -/
theorem smatMulCoeff_def {k : ℕ} (d : Fin k → ℕ) (i j l : Fin k) :
    smatMulCoeff d i j l =
      (Nat.gcd (d i) (d l) * d j) / (Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l)) := by
  rfl

/-- Exact divisibility ensuring `smatMulCoeff d i j l` is an exact integer quotient. -/
theorem smatMulCoeff_dvd {k : ℕ} (d : Fin k → ℕ) (i j l : Fin k) :
    Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l) ∣ Nat.gcd (d i) (d l) * d j := by
  have h1 : Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l) ∣ d i * d j :=
    Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have h2 : Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l) ∣ d l * d j := by
    rw [mul_comm (d l) (d j)]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have h3 := Nat.dvd_gcd h1 h2
  rwa [Nat.gcd_mul_right] at h3

/-- Compatibility of `smatMulCoeff` with the block scaling factors $d_i / \gcd(d_i, d_j)$. -/
theorem smatMulCoeff_identity {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (i j l : Fin k) :
    (d i / Nat.gcd (d i) (d l)) * smatMulCoeff d i j l =
      (d i / Nat.gcd (d i) (d j)) * (d j / Nat.gcd (d j) (d l)) := by
  have g1 : 0 < Nat.gcd (d i) (d l) := Nat.gcd_pos_of_pos_left _ (NeZero.pos (d i))
  have g2 : 0 < Nat.gcd (d i) (d j) := Nat.gcd_pos_of_pos_left _ (NeZero.pos (d i))
  have g3 : 0 < Nat.gcd (d j) (d l) := Nat.gcd_pos_of_pos_left _ (NeZero.pos (d j))
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos g1 (Nat.mul_pos g2 g3))
  have hc1 : (d i / Nat.gcd (d i) (d l)) * Nat.gcd (d i) (d l) = d i :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hc2 : smatMulCoeff d i j l * (Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l)) =
      Nat.gcd (d i) (d l) * d j :=
    Nat.div_mul_cancel (smatMulCoeff_dvd d i j l)
  have hc3 : (d i / Nat.gcd (d i) (d j)) * Nat.gcd (d i) (d j) = d i :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hc4 : (d j / Nat.gcd (d j) (d l)) * Nat.gcd (d j) (d l) = d j :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  calc
    (d i / Nat.gcd (d i) (d l)) * smatMulCoeff d i j l *
        (Nat.gcd (d i) (d l) * (Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l)))
      = ((d i / Nat.gcd (d i) (d l)) * Nat.gcd (d i) (d l)) *
          (smatMulCoeff d i j l * (Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l))) := by ring
    _ = d i * (Nat.gcd (d i) (d l) * d j) := by rw [hc1, hc2]
    _ = Nat.gcd (d i) (d l) *
          (((d i / Nat.gcd (d i) (d j)) * Nat.gcd (d i) (d j)) *
            ((d j / Nat.gcd (d j) (d l)) * Nat.gcd (d j) (d l))) := by rw [hc3, hc4]; ring
    _ = (d i / Nat.gcd (d i) (d j)) * (d j / Nat.gcd (d j) (d l)) *
          (Nat.gcd (d i) (d l) * (Nat.gcd (d i) (d j) * Nat.gcd (d j) (d l))) := by ring

/-- Left-diagonal specialization `smatMulCoeff d i i l = 1`. -/
@[simp]
theorem smatMulCoeff_self_left {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (i l : Fin k) :
    smatMulCoeff d i i l = 1 := by
  rw [smatMulCoeff_def, Nat.gcd_self, mul_comm (Nat.gcd (d i) (d l)) (d i)]
  exact Nat.div_self (Nat.mul_pos (NeZero.pos (d i))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos (d i))))

/-- Right-diagonal specialization `smatMulCoeff d i l l = 1`. -/
@[simp]
theorem smatMulCoeff_self_right {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (i l : Fin k) :
    smatMulCoeff d i l l = 1 := by
  rw [smatMulCoeff_def, Nat.gcd_self]
  exact Nat.div_self (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (NeZero.pos (d i)))
    (NeZero.pos (d l)))

/-- Outer-index symmetry `smatMulCoeff d l j i = smatMulCoeff d i j l`. -/
theorem smatMulCoeff_symm {k : ℕ} (d : Fin k → ℕ) (i j l : Fin k) :
    smatMulCoeff d l j i = smatMulCoeff d i j l := by
  rw [smatMulCoeff_def, smatMulCoeff_def, Nat.gcd_comm (d l) (d i), Nat.gcd_comm (d l) (d j),
    Nat.gcd_comm (d j) (d i), mul_comm (Nat.gcd (d i) (d j))]

/-- Identity element of $\mathcal{S}_{[d_1,\dots,d_k]}$ with $I_2$ on the diagonal. -/
instance {k : ℕ} {d : Fin k → ℕ} : One (SMat d) where
  one := ⟨fun i j ↦ if i = j then 1 else 0⟩

/-- Block multiplication on $\mathcal{S}_{[d_1,\dots,d_k]}$ induced by matrix multiplication. -/
instance {k : ℕ} {d : Fin k → ℕ} : Mul (SMat d) where
  mul A B :=
    ⟨fun i l ↦ ∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) • (A.blk i j * B.blk j l)⟩

/-- Entrywise negation on $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
instance {k : ℕ} {d : Fin k → ℕ} : Neg (SMat d) where
  neg A := ⟨fun i j ↦ -A.blk i j⟩

/-- Blocks of the identity element `1 : SMat d`. -/
@[simp]
theorem SMat.one_blk {k : ℕ} {d : Fin k → ℕ} (i j : Fin k) :
    (1 : SMat d).blk i j = if i = j then 1 else 0 := by rfl

/-- Blocks of a product `A * B` in `SMat d`. -/
@[simp]
theorem SMat.mul_blk {k : ℕ} {d : Fin k → ℕ} (A B : SMat d) (i l : Fin k) :
    (A * B).blk i l =
      ∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) • (A.blk i j * B.blk j l) := by rfl

/-- Blocks of `-A` in `SMat d`. -/
@[simp]
theorem SMat.neg_blk {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (i j : Fin k) :
    (-A).blk i j = -A.blk i j := by rfl

/-- `SMat.toMatrix` preserves the identity matrix. -/
@[simp]
theorem SMat.toMatrix_one {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] :
    (1 : SMat d).toMatrix = 1 := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [SMat.toMatrix_apply, SMat.one_blk, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    simp [Nat.div_self (NeZero.pos (d i)), Matrix.one_apply]
  · simp [hij]

/-- `SMat.toMatrix` preserves matrix multiplication. -/
@[simp]
theorem SMat.toMatrix_mul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d) :
    (A * B).toMatrix = A.toMatrix * B.toMatrix := by
  ext ⟨i, α⟩ ⟨l, γ⟩
  simp only [SMat.toMatrix_apply, SMat.mul_blk, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hid : ((d i / Nat.gcd (d i) (d l) : ℕ) : ℤ) * ((smatMulCoeff d i j l : ℕ) : ℤ) =
      ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * ((d j / Nat.gcd (d j) (d l) : ℕ) : ℤ) := by
    exact_mod_cast smatMulCoeff_identity d i j l
  calc
    ((d i / Nat.gcd (d i) (d l) : ℕ) : ℤ) *
        (((smatMulCoeff d i j l : ℕ) : ℤ) * ∑ β : Fin 2, A.blk i j α β * B.blk j l β γ)
      = (((d i / Nat.gcd (d i) (d l) : ℕ) : ℤ) * ((smatMulCoeff d i j l : ℕ) : ℤ)) *
          ∑ β : Fin 2, A.blk i j α β * B.blk j l β γ := by ring
    _ = (((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * ((d j / Nat.gcd (d j) (d l) : ℕ) : ℤ)) *
          ∑ β : Fin 2, A.blk i j α β * B.blk j l β γ := by rw [hid]
    _ = ∑ β : Fin 2, (((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * A.blk i j α β) *
          (((d j / Nat.gcd (d j) (d l) : ℕ) : ℤ) * B.blk j l β γ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `SMat.toMatrix` commutes with negation. -/
@[simp]
theorem SMat.toMatrix_neg {k : ℕ} {d : Fin k → ℕ} (A : SMat d) :
    (-A).toMatrix = -A.toMatrix := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp

/-- Monoid structure on $\mathcal{S}_{[d_1,\dots,d_k]}$ when all $d_i$ are nonzero. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Monoid (SMat d) where
  mul_assoc A B C := SMat.toMatrix_injective (by simp [Matrix.mul_assoc])
  one_mul A := SMat.ext fun i l ↦ by simp
  mul_one A := SMat.ext fun i l ↦ by simp

/-- Left negation law `(-A) * B = -(A * B)` in `SMat d`. -/
theorem SMat.neg_mul {k : ℕ} {d : Fin k → ℕ} (A B : SMat d) : (-A) * B = -(A * B) :=
  SMat.ext fun _ _ ↦ by simp [Finset.sum_neg_distrib]

/-- Right negation law `A * (-B) = -(A * B)` in `SMat d`. -/
theorem SMat.mul_neg {k : ℕ} {d : Fin k → ℕ} (A B : SMat d) : A * (-B) = -(A * B) :=
  SMat.ext fun _ _ ↦ by simp [Finset.sum_neg_distrib]

/-- Double negation `-(-A) = A` in `SMat d`. -/
@[simp]
theorem SMat.neg_neg {k : ℕ} {d : Fin k → ℕ} (A : SMat d) : -(-A) = A :=
  SMat.ext fun _ _ ↦ by simp

/-- Block-transpose adjoint $\mathbb{H}^*$ on $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
def SMat.adjoint {k : ℕ} {d : Fin k → ℕ} (A : SMat d) : SMat d where
  blk i j := (A.blk j i)ᵀ

/-- The $(i, j)$-block of `A.adjoint` is `(A.blk j i)ᵀ`. -/
@[simp]
theorem SMat.adjoint_blk {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (i j : Fin k) :
    A.adjoint.blk i j = (A.blk j i)ᵀ := by rfl

/-- The adjoint fixes the identity element of `SMat d`. -/
@[simp]
theorem SMat.adjoint_one {k : ℕ} {d : Fin k → ℕ} : (1 : SMat d).adjoint = 1 :=
  SMat.ext fun i j ↦ by
    simp only [SMat.adjoint_blk, SMat.one_blk]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]

/-- The adjoint on `SMat d` is involutive. -/
@[simp]
theorem SMat.adjoint_adjoint {k : ℕ} {d : Fin k → ℕ} (A : SMat d) : A.adjoint.adjoint = A :=
  SMat.ext fun _ _ ↦ by simp

/-- The adjoint on `SMat d` reverses products. -/
theorem SMat.adjoint_mul {k : ℕ} {d : Fin k → ℕ} (A B : SMat d) :
    (A * B).adjoint = B.adjoint * A.adjoint :=
  SMat.ext fun i l ↦ by
    simp only [SMat.adjoint_blk, SMat.mul_blk, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.transpose_mul, smatMulCoeff_symm]

/-- The adjoint on `SMat d` commutes with negation. -/
@[simp]
theorem SMat.adjoint_neg {k : ℕ} {d : Fin k → ℕ} (A : SMat d) :
    (-A).adjoint = -A.adjoint :=
  SMat.ext fun _ _ ↦ by simp

/-- Standard $2 \times 2$ symplectic matrix $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0
\end{pmatrix}$. -/
def J2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Top-left entry `J2 0 0 = 0`. -/
@[simp]
theorem J2_zero_zero : J2 0 0 = 0 := by rfl

/-- Top-right entry `J2 0 1 = 1`. -/
@[simp]
theorem J2_zero_one : J2 0 1 = 1 := by rfl

/-- Bottom-left entry `J2 1 0 = -1`. -/
@[simp]
theorem J2_one_zero : J2 1 0 = -1 := by rfl

/-- Bottom-right entry `J2 1 1 = 0`. -/
@[simp]
theorem J2_one_one : J2 1 1 = 0 := by rfl

/-- Square identity $J_2^2 = -I_2$. -/
theorem J2_mul_J2 : J2 * J2 = -1 := by
  ext α β
  fin_cases α <;> fin_cases β <;> decide

/-- Skew-symmetry $J_2^{\mathsf{T}} = -J_2$. -/
theorem J2_transpose : J2ᵀ = -J2 := by
  ext α β
  fin_cases α <;> fin_cases β <;> decide

/-- Block-diagonal symplectic form $\mathbb{J} = \mathrm{diag}(J_2, \dots, J_2)$ in
$\mathcal{S}_{[d_1,\dots,d_k]}$. -/
def SMat.J {k : ℕ} (d : Fin k → ℕ) : SMat d where
  blk i j := if i = j then J2 else 0

/-- Blocks of `SMat.J d`. -/
@[simp]
theorem SMat.J_blk {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) :
    (SMat.J d).blk i j = if i = j then J2 else 0 := by rfl

/-- Square identity $\mathbb{J}^2 = -I$ in $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
theorem SMat.J_mul_J {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    SMat.J d * SMat.J d = -1 :=
  SMat.ext fun i l ↦ by
    simp only [SMat.mul_blk, SMat.J_blk, SMat.neg_blk, SMat.one_blk, ite_mul, zero_mul, mul_ite,
      mul_zero, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with h
    · subst h
      rw [smatMulCoeff_self_left, Nat.cast_one, one_smul]
      exact J2_mul_J2
    · simp

/-- Right-inverse identity $\mathbb{J}(-\mathbb{J}) = I$ in $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
theorem SMat.J_mul_neg_J {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    SMat.J d * (-SMat.J d) = 1 := by
  rw [SMat.mul_neg, SMat.J_mul_J, SMat.neg_neg]

/-- Left-inverse identity $(-\mathbb{J})\mathbb{J} = I$ in $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
theorem SMat.neg_J_mul_J {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    (-SMat.J d) * SMat.J d = 1 := by
  rw [SMat.neg_mul, SMat.J_mul_J, SMat.neg_neg]

/-- Skew-adjointness $\mathbb{J}^* = -\mathbb{J}$ in $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
@[simp]
theorem SMat.adjoint_J {k : ℕ} (d : Fin k → ℕ) : (SMat.J d).adjoint = -SMat.J d :=
  SMat.ext fun i j ↦ by
    simp only [SMat.adjoint_blk, SMat.J_blk, SMat.neg_blk]
    by_cases hij : i = j
    · subst hij
      simpa using J2_transpose
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]

/-- Block expansion of $X \mathbb{J} Y$ in $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
theorem SMat.mul_J_mul_blk {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (X Y : SMat d) (i l : Fin k) :
    (X * SMat.J d * Y).blk i l =
      ∑ j : Fin k, ((smatMulCoeff d i j l : ℕ) : ℤ) • (X.blk i j * J2 * Y.blk j l) := by
  simp

/-- First phase-space component of the linear action of $\mathbb{H} \in
\mathcal{S}_{[d_1,\dots,d_k]}$ on exponent vectors $(a, b) \in \mathbb{Z}^k \times
\mathbb{Z}^k$. -/
def SMat.actFst {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) (i : Fin k) : ℤ :=
  ∑ j : Fin k, (A.toMatrix (i, 0) (j, 0) * a j + A.toMatrix (i, 0) (j, 1) * b j)

/-- Second phase-space component of the linear action of $\mathbb{H} \in
\mathcal{S}_{[d_1,\dots,d_k]}$ on exponent vectors $(a, b) \in \mathbb{Z}^k \times
\mathbb{Z}^k$. -/
def SMat.actSnd {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) (i : Fin k) : ℤ :=
  ∑ j : Fin k, (A.toMatrix (i, 1) (j, 0) * a j + A.toMatrix (i, 1) (j, 1) * b j)

/-- Explicit sum formula for `SMat.actFst`. -/
theorem SMat.actFst_apply {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) (i : Fin k) :
    A.actFst a b i =
      ∑ j : Fin k, (A.toMatrix (i, 0) (j, 0) * a j + A.toMatrix (i, 0) (j, 1) * b j) := by
  rfl

/-- Explicit sum formula for `SMat.actSnd`. -/
theorem SMat.actSnd_apply {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) (i : Fin k) :
    A.actSnd a b i =
      ∑ j : Fin k, (A.toMatrix (i, 1) (j, 0) * a j + A.toMatrix (i, 1) (j, 1) * b j) := by
  rfl

private def actRow {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (α : Fin 2)
    (a b : Fin k → ℤ) (i : Fin k) : ℤ :=
  ∑ j : Fin k, (A.toMatrix (i, α) (j, 0) * a j + A.toMatrix (i, α) (j, 1) * b j)

private theorem actRow_mul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d)
    (α : Fin 2) (a b : Fin k → ℤ) (i : Fin k) :
    actRow (A * B) α a b i = actRow A α (B.actFst a b) (B.actSnd a b) i := by
  simp only [actRow, SMat.actFst_apply, SMat.actSnd_apply, SMat.toMatrix_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The identity matrix acts trivially on the first phase-space component. -/
@[simp]
theorem SMat.actFst_one {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    (1 : SMat d).actFst a b = a := by
  ext i
  rw [SMat.actFst_apply, SMat.toMatrix_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- The identity matrix acts trivially on the second phase-space component. -/
@[simp]
theorem SMat.actSnd_one {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    (1 : SMat d).actSnd a b = b := by
  ext i
  rw [SMat.actSnd_apply, SMat.toMatrix_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Composition law for `SMat.actFst` under matrix multiplication. -/
@[simp]
theorem SMat.actFst_mul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d)
    (a b : Fin k → ℤ) :
    (A * B).actFst a b = A.actFst (B.actFst a b) (B.actSnd a b) :=
  funext (actRow_mul A B 0 a b)

/-- Composition law for `SMat.actSnd` under matrix multiplication. -/
@[simp]
theorem SMat.actSnd_mul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d)
    (a b : Fin k → ℤ) :
    (A * B).actSnd a b = A.actSnd (B.actFst a b) (B.actSnd a b) :=
  funext (actRow_mul A B 1 a b)

/-- `SMat.actFst` maps the zero vector pair to zero. -/
@[simp]
theorem SMat.actFst_zero {k : ℕ} {d : Fin k → ℕ} (A : SMat d) :
    A.actFst 0 0 = 0 := by
  ext i
  simp [SMat.actFst_apply]

/-- `SMat.actSnd` maps the zero vector pair to zero. -/
@[simp]
theorem SMat.actSnd_zero {k : ℕ} {d : Fin k → ℕ} (A : SMat d) :
    A.actSnd 0 0 = 0 := by
  ext i
  simp [SMat.actSnd_apply]

/-- Additivity of `SMat.actFst` in the phase-space exponent vectors. -/
@[simp]
theorem SMat.actFst_add {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a₁ a₂ b₁ b₂ : Fin k → ℤ) :
    A.actFst (a₁ + a₂) (b₁ + b₂) = A.actFst a₁ b₁ + A.actFst a₂ b₂ := by
  ext i
  simp only [SMat.actFst_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additivity of `SMat.actSnd` in the phase-space exponent vectors. -/
@[simp]
theorem SMat.actSnd_add {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a₁ a₂ b₁ b₂ : Fin k → ℤ) :
    A.actSnd (a₁ + a₂) (b₁ + b₂) = A.actSnd a₁ b₁ + A.actSnd a₂ b₂ := by
  ext i
  simp only [SMat.actSnd_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation equivariance of `SMat.actFst` in the phase-space exponent vectors. -/
@[simp]
theorem SMat.actFst_neg {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) :
    A.actFst (-a) (-b) = -A.actFst a b := by
  ext i
  simp only [SMat.actFst_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation equivariance of `SMat.actSnd` in the phase-space exponent vectors. -/
@[simp]
theorem SMat.actSnd_neg {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) :
    A.actSnd (-a) (-b) = -A.actSnd a b := by
  ext i
  simp only [SMat.actSnd_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation in the matrix argument of `SMat.actFst`. -/
@[simp]
theorem SMat.neg_actFst {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) :
    (-A).actFst a b = -A.actFst a b := by
  ext i
  simp only [SMat.actFst_apply, SMat.toMatrix_neg, Matrix.neg_apply, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation in the matrix argument of `SMat.actSnd`. -/
@[simp]
theorem SMat.neg_actSnd {k : ℕ} {d : Fin k → ℕ} (A : SMat d) (a b : Fin k → ℤ) :
    (-A).actSnd a b = -A.actSnd a b := by
  ext i
  simp only [SMat.actSnd_apply, SMat.toMatrix_neg, Matrix.neg_apply, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Congruence $\equiv$ on $\mathcal{S}_{[d_1,\dots,d_k]}$: row $(i, \alpha)$ entries of
`SMat.toMatrix` agree modulo $d_i$. -/
def SMat.Congruent {k : ℕ} {d : Fin k → ℕ} (A B : SMat d) : Prop :=
  ∀ i j α β, (d i : ℤ) ∣ (A.toMatrix (i, α) (j, β) - B.toMatrix (i, α) (j, β))

/-- Explicit divisibility characterization of `SMat.Congruent`. -/
theorem SMat.congruent_def {k : ℕ} {d : Fin k → ℕ} (A B : SMat d) :
    A.Congruent B ↔
      ∀ i j α β, (d i : ℤ) ∣ (A.toMatrix (i, α) (j, β) - B.toMatrix (i, α) (j, β)) := by
  rfl

private theorem dvd_scale_mul (a b : ℕ) : (a : ℤ) ∣ ((a / Nat.gcd a b : ℕ) : ℤ) * (b : ℤ) := by
  have hnat : a ∣ (a / Nat.gcd a b) * b := by
    conv_lhs => rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right a b)
  exact_mod_cast hnat

private theorem actRow_congruent {k : ℕ} {d : Fin k → ℕ} {A B : SMat d} (hAB : A.Congruent B)
    {a₁ a₂ b₁ b₂ : Fin k → ℤ}
    (hab : ∀ j, (a₁ j : ZMod (d j)) = a₂ j ∧ (b₁ j : ZMod (d j)) = b₂ j)
    (α : Fin 2) (i : Fin k) :
    (actRow A α a₁ b₁ i : ZMod (d i)) = actRow B α a₂ b₂ i := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [actRow, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have ha : (d j : ℤ) ∣ (a₁ j - a₂ j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact (hab j).1
  have hb : (d j : ℤ) ∣ (b₁ j - b₂ j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact (hab j).2
  have hterm : ∀ (β : Fin 2) (x₁ x₂ : ℤ), (d j : ℤ) ∣ (x₁ - x₂) →
      (d i : ℤ) ∣ (A.toMatrix (i, α) (j, β) * x₁ - B.toMatrix (i, α) (j, β) * x₂) := by
    intro β x₁ x₂ hx
    have hsplit : A.toMatrix (i, α) (j, β) * x₁ - B.toMatrix (i, α) (j, β) * x₂ =
        A.toMatrix (i, α) (j, β) * (x₁ - x₂) +
          (A.toMatrix (i, α) (j, β) - B.toMatrix (i, α) (j, β)) * x₂ := by ring
    rw [hsplit]
    refine dvd_add ?_ (dvd_mul_of_dvd_left (hAB i j α β) _)
    rw [SMat.toMatrix_apply, mul_comm _ (A.blk i j α β), mul_assoc]
    exact dvd_trans (dvd_scale_mul (d i) (d j))
      (dvd_mul_of_dvd_right (mul_dvd_mul_left _ hx) _)
  have hsum : (A.toMatrix (i, α) (j, 0) * a₁ j + A.toMatrix (i, α) (j, 1) * b₁ j) -
      (B.toMatrix (i, α) (j, 0) * a₂ j + B.toMatrix (i, α) (j, 1) * b₂ j) =
      (A.toMatrix (i, α) (j, 0) * a₁ j - B.toMatrix (i, α) (j, 0) * a₂ j) +
        (A.toMatrix (i, α) (j, 1) * b₁ j - B.toMatrix (i, α) (j, 1) * b₂ j) := by ring
  rw [hsum]
  exact dvd_add (hterm 0 _ _ ha) (hterm 1 _ _ hb)

/-- Congruent matrices in $\mathcal{S}_{[d_1,\dots,d_k]}$ induce identical phase-space actions on
residue vectors in $\prod_i (\mathbb{Z}_{d_i} \times \mathbb{Z}_{d_i})$. -/
theorem SMat.act_congruent {k : ℕ} {d : Fin k → ℕ} {A B : SMat d} (hAB : A.Congruent B)
    {a₁ a₂ b₁ b₂ : Fin k → ℤ}
    (hab : ∀ j, (a₁ j : ZMod (d j)) = a₂ j ∧ (b₁ j : ZMod (d j)) = b₂ j) (i : Fin k) :
    (A.actFst a₁ b₁ i : ZMod (d i)) = B.actFst a₂ b₂ i ∧
      (A.actSnd a₁ b₁ i : ZMod (d i)) = B.actSnd a₂ b₂ i :=
  ⟨actRow_congruent hAB hab 0 i, actRow_congruent hAB hab 1 i⟩

/-- First-component residue invariance of `SMat.actFst` under `SMat.Congruent`. -/
theorem SMat.actFst_congruent {k : ℕ} {d : Fin k → ℕ} {A B : SMat d} (hAB : A.Congruent B)
    {a₁ a₂ b₁ b₂ : Fin k → ℤ}
    (hab : ∀ j, (a₁ j : ZMod (d j)) = a₂ j ∧ (b₁ j : ZMod (d j)) = b₂ j) (i : Fin k) :
    (A.actFst a₁ b₁ i : ZMod (d i)) = B.actFst a₂ b₂ i :=
  (SMat.act_congruent hAB hab i).1

/-- Second-component residue invariance of `SMat.actSnd` under `SMat.Congruent`. -/
theorem SMat.actSnd_congruent {k : ℕ} {d : Fin k → ℕ} {A B : SMat d} (hAB : A.Congruent B)
    {a₁ a₂ b₁ b₂ : Fin k → ℤ}
    (hab : ∀ j, (a₁ j : ZMod (d j)) = a₂ j ∧ (b₁ j : ZMod (d j)) = b₂ j) (i : Fin k) :
    (A.actSnd a₁ b₁ i : ZMod (d i)) = B.actSnd a₂ b₂ i :=
  (SMat.act_congruent hAB hab i).2

/-- Unscaled block characterization of `SMat.Congruent`: the $(i, j)$ blocks agree modulo
$\gcd(d_i, d_j)$. -/
theorem SMat.congruent_iff_gcd {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d) :
    A.Congruent B ↔
      ∀ i j α β, (Nat.gcd (d i) (d j) : ℤ) ∣ (A.blk i j α β - B.blk i j α β) := by
  refine ⟨fun h i j α β ↦ ?_, fun h i j α β ↦ ?_⟩
  · have h1 := h i j α β
    simp only [SMat.toMatrix_apply, ← mul_sub] at h1
    have hd : (d i : ℤ) =
        ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * (Nat.gcd (d i) (d j) : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hpos : 0 < d i / Nat.gcd (d i) (d j) :=
      Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos (d i)))
        (Nat.gcd_pos_of_pos_left _ (NeZero.pos (d i)))
    rw [hd] at h1
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hpos.ne')).mp h1
  · simp only [SMat.toMatrix_apply, ← mul_sub]
    have hd : (d i : ℤ) =
        ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) * (Nat.gcd (d i) (d j) : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    rw [hd]
    exact mul_dvd_mul_left _ (h i j α β)

/-- Equivalence of `SMat.Congruent` with the source paper's formulation
$\mathbb{D}\mathbb{H} \equiv \mathbb{D}\mathbb{G} \pmod{\mathrm{lcm}(d_1,\dots,d_k)}$. -/
theorem SMat.congruent_iff_lcm {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d) :
    A.Congruent B ↔
      let L := Finset.univ.lcm d
      ∀ i j α β, (L : ℤ) ∣
        ((L / d i : ℕ) : ℤ) * (A.toMatrix (i, α) (j, β) - B.toMatrix (i, α) (j, β)) := by
  dsimp only
  set L := Finset.univ.lcm d
  have hL_ne : L ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨i, _, hi⟩
    exact NeZero.ne (d i) hi
  refine ⟨fun h i j α β ↦ ?_, fun h i j α β ↦ ?_⟩
  · have hd_dvd : d i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    have hL_eq : (L : ℤ) = ((L / d i : ℕ) : ℤ) * (d i : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
    rw [hL_eq]
    exact mul_dvd_mul_left _ (h i j α β)
  · have hd_dvd : d i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    have hL_eq : (L : ℤ) = ((L / d i : ℕ) : ℤ) * (d i : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
    have hq_pos : 0 < L / d i :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL_ne) hd_dvd) (NeZero.pos (d i))
    have h1 := h i j α β
    rw [hL_eq] at h1
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq_pos.ne')).mp h1

/-- Reflexivity of `SMat.Congruent`. -/
@[simp]
theorem SMat.congruent_refl {k : ℕ} {d : Fin k → ℕ} (A : SMat d) : A.Congruent A := by
  intro i j α β
  simp

/-- Symmetry of `SMat.Congruent`. -/
theorem SMat.congruent_symm {k : ℕ} {d : Fin k → ℕ} {A B : SMat d} (h : A.Congruent B) :
    B.Congruent A := by
  intro i j α β
  have h1 := dvd_neg.mpr (h i j α β)
  rwa [neg_sub] at h1

/-- Transitivity of `SMat.Congruent`. -/
theorem SMat.congruent_trans {k : ℕ} {d : Fin k → ℕ} {A B C : SMat d}
    (h1 : A.Congruent B) (h2 : B.Congruent C) : A.Congruent C := by
  intro i j α β
  have h3 := dvd_add (h1 i j α β) (h2 i j α β)
  rwa [sub_add_sub_cancel] at h3

/-- Setoid induced by the congruence $\equiv$ on $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
@[expose] def SMat.setoid {k : ℕ} (d : Fin k → ℕ) : Setoid (SMat d) where
  r := SMat.Congruent
  iseqv := ⟨SMat.congruent_refl, SMat.congruent_symm, SMat.congruent_trans⟩

/-- Multiplication in `SMat d` respects `SMat.Congruent`. -/
theorem SMat.mul_congruent {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    {A₁ A₂ B₁ B₂ : SMat d} (hA : A₁.Congruent A₂) (hB : B₁.Congruent B₂) :
    (A₁ * B₁).Congruent (A₂ * B₂) := by
  intro i l α γ
  simp only [SMat.toMatrix_mul, Matrix.mul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun ⟨j, β⟩ _ ↦ ?_
  have hsplit : A₁.toMatrix (i, α) (j, β) * B₁.toMatrix (j, β) (l, γ) -
      A₂.toMatrix (i, α) (j, β) * B₂.toMatrix (j, β) (l, γ) =
    A₁.toMatrix (i, α) (j, β) * (B₁.toMatrix (j, β) (l, γ) - B₂.toMatrix (j, β) (l, γ)) +
      (A₁.toMatrix (i, α) (j, β) - A₂.toMatrix (i, α) (j, β)) *
        B₂.toMatrix (j, β) (l, γ) := by ring
  rw [hsplit]
  refine dvd_add ?_ (dvd_mul_of_dvd_left (hA i j α β) _)
  simp only [SMat.toMatrix_apply, mul_assoc]
  exact dvd_trans (dvd_scale_mul (d i) (d j))
    (mul_dvd_mul_left _ (dvd_mul_of_dvd_right (hB j l β γ) _))

/-- The block-transpose adjoint respects `SMat.Congruent`. -/
theorem SMat.adjoint_congruent {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    {A B : SMat d} (h : A.Congruent B) : A.adjoint.Congruent B.adjoint := by
  rw [SMat.congruent_iff_gcd] at h ⊢
  intro i j α β
  simp only [SMat.adjoint_blk, Matrix.transpose_apply]
  rw [Nat.gcd_comm]
  exact h j i β α

/-- Negation respects `SMat.Congruent`. -/
theorem SMat.neg_congruent {k : ℕ} {d : Fin k → ℕ} {A B : SMat d} (h : A.Congruent B) :
    (-A).Congruent (-B) := by
  intro i j α β
  simp only [SMat.toMatrix_neg, Matrix.neg_apply, neg_sub_neg]
  exact SMat.congruent_symm h i j α β

end Papers.arxiv_2606_08215
