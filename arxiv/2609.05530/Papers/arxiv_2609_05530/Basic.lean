module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "Tensor constructions
   for Euler magic matrices and proper examples of orders 9, 27, 81 and 243", arXiv:2609.05530
   (v1), https://arxiv.org/abs/2609.05530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.List.Chain
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Reindexed Tensor Constructions of Euler Magic Matrices

Core definitions and indexing equivalences for S. S. Mehat, *Tensor constructions for Euler
magic matrices and proper examples of orders 9, 27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».IsEulerMagic`, `Papers.«arxiv-2609.05530».IsProper`: Euler magic
  matrices and properness (Definition 1.1).
- `Papers.«arxiv-2609.05530».IsOrthogonalityFactor`, `Papers.«arxiv-2609.05530».entrySquareArray`,
  `Papers.«arxiv-2609.05530».IsSemiMagic`: orthogonality factors, entry-square arrays, and
  semi-magic arrays (Definition 2.1).
- `Papers.«arxiv-2609.05530».baseDigitsEquiv`: most-significant-digit-first base-$p$ bijection
  $(\mathbb{Z}/p\mathbb{Z})^k \simeq \mathrm{Fin}(p^k)$.
- `Papers.«arxiv-2609.05530».reindexedTensorProd`,
  `Papers.«arxiv-2609.05530».satisfiesSupportCriterion`: $L$-reindexed tensor product and
  support criterion $(\star)$ (Definition 3.1 and Equation (4)).
- `Papers.«arxiv-2609.05530».lexKronecker`, `Papers.«arxiv-2609.05530».directSumGL`:
  lexicographic Kronecker product and block direct sum in $GL_{k+m}$.
- `Papers.«arxiv-2609.05530».injective_of_bucket`: modular bucket criterion for finite
  injectivity verification.

## Source correspondence

- `def:euler` (Section 1): `IsEulerMagic`, `IsProper`.
- `def:factor` (Section 2): `IsOrthogonalityFactor`, `entrySquareArray`, `IsSemiMagic`.
- `def:kronlex` and `\eqref{eq:star}` (Section 3): `baseDigitsEquiv`, `reindexedTensorProd`,
  `satisfiesSupportCriterion`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05530

open Matrix
open scoped Kronecker

/-- An integer matrix `M : Matrix (Fin n) (Fin n) ℤ` is an *Euler magic matrix* with constant
`γ ≠ 0` if `M * Mᵀ = γ • 1` and both the main diagonal and antidiagonal have entry square-sum
equal to `γ`. -/
def IsEulerMagic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ) : Prop :=
  γ ≠ 0 ∧ M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
    ∑ i : Fin n, M i i ^ 2 = γ ∧ ∑ i : Fin n, M i (Fin.rev i) ^ 2 = γ

/-- Unfolding characterization of `IsEulerMagic`. -/
@[simp, grind =]
theorem isEulerMagic_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ) :
    IsEulerMagic M γ ↔
      γ ≠ 0 ∧ M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
        ∑ i : Fin n, M i i ^ 2 = γ ∧ ∑ i : Fin n, M i (Fin.rev i) ^ 2 = γ :=
  Iff.rfl

/-- A matrix `M` is *proper* if all squares of its entries are pairwise distinct. -/
def IsProper {n m : ℕ} {R : Type*} [Monoid R] (M : Matrix (Fin n) (Fin m) R) : Prop :=
  Function.Injective (fun p : Fin n × Fin m ↦ M p.1 p.2 ^ 2)

/-- Unfolding characterization of `IsProper`. -/
@[simp, grind =]
theorem isProper_iff {n m : ℕ} {R : Type*} [Monoid R] (M : Matrix (Fin n) (Fin m) R) :
    IsProper M ↔ Function.Injective (fun p : Fin n × Fin m ↦ M p.1 p.2 ^ 2) :=
  Iff.rfl

/-- An $n \times n$ matrix `A` over a commutative ring `R` is an *orthogonality factor* with
constant `γ ≠ 0` if `A * Aᵀ = γ • 1`. -/
def IsOrthogonalityFactor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (γ : R) : Prop :=
  γ ≠ 0 ∧ A * Aᵀ = γ • (1 : Matrix (Fin n) (Fin n) R)

/-- Unfolding characterization of `IsOrthogonalityFactor`. -/
@[simp, grind =]
theorem isOrthogonalityFactor_iff {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (γ : R) :
    IsOrthogonalityFactor A γ ↔ γ ≠ 0 ∧ A * Aᵀ = γ • (1 : Matrix (Fin n) (Fin n) R) :=
  Iff.rfl

/-- Every Euler magic matrix is an orthogonality factor with the same constant. -/
theorem IsEulerMagic.isOrthogonalityFactor {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (h : IsEulerMagic M γ) : IsOrthogonalityFactor M γ :=
  ⟨h.1, h.2.1⟩

/-- The *entry-square array* `a(x, y) = A_{x,y}^2` associated with a matrix `A`. -/
def entrySquareArray {m n : ℕ} {R : Type*} [Monoid R] (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun x y ↦ A x y ^ 2

@[simp]
theorem entrySquareArray_apply {m n : ℕ} {R : Type*} [Monoid R]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin m) (y : Fin n) :
    entrySquareArray A x y = A x y ^ 2 :=
  rfl

/-- A square array `a` is *semi-magic with line sum `γ`* if every row sum and every column sum
equals `γ`. -/
def IsSemiMagic {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a : Matrix (Fin n) (Fin n) R) (γ : R) : Prop :=
  (∀ x : Fin n, ∑ y : Fin n, a x y = γ) ∧ (∀ y : Fin n, ∑ x : Fin n, a x y = γ)

/-- Unfolding characterization of `IsSemiMagic`. -/
@[simp, grind =]
theorem isSemiMagic_iff {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a : Matrix (Fin n) (Fin n) R) (γ : R) :
    IsSemiMagic a γ ↔
      (∀ x : Fin n, ∑ y : Fin n, a x y = γ) ∧ (∀ y : Fin n, ∑ x : Fin n, a x y = γ) :=
  Iff.rfl

/-- Canonical equivalence between `ZMod p` and `Fin p` for `p ≠ 0`. -/
def zmodFinEquiv (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.val : ZMod p)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_cast_of_lt i.2)

@[simp]
theorem zmodFinEquiv_apply_val (p : ℕ) [NeZero p] (x : ZMod p) :
    (zmodFinEquiv p x).val = x.val :=
  rfl

@[simp]
theorem zmodFinEquiv_symm_apply (p : ℕ) [NeZero p] (i : Fin p) :
    (zmodFinEquiv p).symm i = (i.val : ZMod p) :=
  rfl

/-- Most-significant-digit-first base-`p` bijection `(Fin k → ZMod p) ≃ Fin (p ^ k)`. -/
def baseDigitsEquiv (p : ℕ) [NeZero p] : (k : ℕ) → (Fin k → ZMod p) ≃ Fin (p ^ k)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun v ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun x ↦ Fin.ext (by
        have hx : x.val < 1 := by simpa only [pow_zero] using x.2
        exact (Nat.lt_one_iff.mp hx).symm) }
  | k + 1 =>
    { toFun := fun v ↦
        ⟨(v 0).val * p ^ k + (baseDigitsEquiv p k (Fin.tail v)).val, by
          have hd : (v 0).val + 1 ≤ p := ZMod.val_lt (v 0)
          have hr : (baseDigitsEquiv p k (Fin.tail v)).val < p ^ k :=
            (baseDigitsEquiv p k (Fin.tail v)).2
          calc
            (v 0).val * p ^ k + (baseDigitsEquiv p k (Fin.tail v)).val <
                (v 0).val * p ^ k + p ^ k := Nat.add_lt_add_left hr _
            _ = ((v 0).val + 1) * p ^ k := by ring
            _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hd
            _ = p ^ (k + 1) := (pow_succ' p k).symm⟩
      invFun := fun x ↦
        have hp : 0 < p := NeZero.pos p
        have hpk : 0 < p ^ k := pow_pos hp k
        Fin.cons ((x.val / p ^ k : ℕ) : ZMod p)
          ((baseDigitsEquiv p k).symm ⟨x.val % p ^ k, Nat.mod_lt _ hpk⟩)
      left_inv := fun v ↦ by
        have hp : 0 < p := NeZero.pos p
        have hpk : 0 < p ^ k := pow_pos hp k
        have hrem : (baseDigitsEquiv p k (Fin.tail v)).val < p ^ k :=
          (baseDigitsEquiv p k (Fin.tail v)).2
        have hdiv :
            ((v 0).val * p ^ k + (baseDigitsEquiv p k (Fin.tail v)).val) / p ^ k = (v 0).val := by
          rw [Nat.mul_comm (v 0).val (p ^ k), Nat.mul_add_div hpk, Nat.div_eq_of_lt hrem,
            add_zero]
        have hmod :
            ((v 0).val * p ^ k + (baseDigitsEquiv p k (Fin.tail v)).val) % p ^ k =
              (baseDigitsEquiv p k (Fin.tail v)).val := by
          rw [Nat.mul_comm (v 0).val (p ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero, hdiv, ZMod.natCast_zmod_val]
        · intro j
          simp only [Fin.cons_succ]
          have hfin : (⟨((v 0).val * p ^ k + (baseDigitsEquiv p k (Fin.tail v)).val) % p ^ k,
              Nat.mod_lt _ hpk⟩ : Fin (p ^ k)) = baseDigitsEquiv p k (Fin.tail v) :=
            Fin.ext hmod
          rw [hfin, (baseDigitsEquiv p k).symm_apply_apply]
          rfl
      right_inv := fun x ↦ by
        have hp : 0 < p := NeZero.pos p
        have hpk : 0 < p ^ k := pow_pos hp k
        have hx : x.val < p * p ^ k := by simpa only [pow_succ'] using x.2
        have hq : x.val / p ^ k < p := Nat.div_lt_of_lt_mul (by linarith)
        apply Fin.ext
        simp only [Fin.cons_zero, Fin.tail_cons, (baseDigitsEquiv p k).apply_symm_apply,
          ZMod.val_cast_of_lt hq]
        exact Nat.div_add_mod' x.val (p ^ k) }

theorem baseDigitsEquiv_zero_val (p : ℕ) [NeZero p] (v : Fin 0 → ZMod p) :
    (baseDigitsEquiv p 0 v).val = 0 :=
  rfl

@[simp]
theorem baseDigitsEquiv_succ_val (p : ℕ) [NeZero p] (k : ℕ) (v : Fin (k + 1) → ZMod p) :
    (baseDigitsEquiv p (k + 1) v).val =
      (v 0).val * p ^ k + (baseDigitsEquiv p k (Fin.tail v)).val :=
  rfl

/-- Explicit base-`p` polynomial expansion of `baseDigitsEquiv`. -/
theorem baseDigitsEquiv_val (p : ℕ) [NeZero p] :
    ∀ (k : ℕ) (v : Fin k → ZMod p),
      (baseDigitsEquiv p k v).val = ∑ i : Fin k, (v i).val * p ^ (k - 1 - i.val)
  | 0, v => by simp
  | k + 1, v => by
    rw [baseDigitsEquiv_succ_val, Fin.sum_univ_succ, baseDigitsEquiv_val p k]
    simp only [Fin.val_zero, tsub_zero, Fin.val_succ, add_tsub_cancel_right]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    omega

/-- On `(Fin k → ZMod p)`, `baseDigitsEquiv` maps `0` to `0`. -/
@[simp]
theorem baseDigitsEquiv_apply_zero (p : ℕ) [NeZero p] (k : ℕ) :
    baseDigitsEquiv p k 0 = 0 := by
  apply Fin.ext
  rw [baseDigitsEquiv_val]
  simp

private theorem zmod_neg_one_sub_val {p : ℕ} [NeZero p] (x : ZMod p) :
    ((-1 : ZMod p) - x).val = p - 1 - x.val := by
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hx : x.val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt x)
  have hcast : ((p - 1 - x.val : ℕ) : ZMod p) = (-1 : ZMod p) - x := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_zmod_val,
      ZMod.natCast_self]
    ring
  rw [← hcast, ZMod.val_cast_of_lt (by omega)]

/-- Complementing every base-`p` digit `v_i ↦ -1 - v_i` corresponds to `Fin.rev` on
`Fin (p ^ k)`. -/
theorem baseDigitsEquiv_neg_one_sub (p : ℕ) [NeZero p] :
    ∀ (k : ℕ) (v : Fin k → ZMod p),
      baseDigitsEquiv p k (fun i ↦ (-1 : ZMod p) - v i) = Fin.rev (baseDigitsEquiv p k v)
  | 0, v => by
    apply Fin.ext
    simp
  | k + 1, v => by
    apply Fin.ext
    rw [baseDigitsEquiv_succ_val, Fin.val_rev, baseDigitsEquiv_succ_val]
    have htail : Fin.tail (fun i : Fin (k + 1) ↦ (-1 : ZMod p) - v i) =
        fun i : Fin k ↦ (-1 : ZMod p) - Fin.tail v i := rfl
    rw [htail, baseDigitsEquiv_neg_one_sub p k (Fin.tail v), Fin.val_rev, zmod_neg_one_sub_val]
    have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hd : (v 0).val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt (v 0))
    have hr : (baseDigitsEquiv p k (Fin.tail v)).val ≤ p ^ k - 1 :=
      Nat.le_sub_one_of_lt (baseDigitsEquiv p k (Fin.tail v)).2
    have h1 : (p - 1 - (v 0).val) * p ^ k = (p - 1) * p ^ k - (v 0).val * p ^ k :=
      Nat.sub_mul (p - 1) (v 0).val (p ^ k)
    have h2 : p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := by
      rw [Nat.sub_mul, one_mul, pow_succ', Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]
    have h3 : (v 0).val * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ hd
    rw [h1, h2]
    omega

/-- Concatenating base-`p` digit vectors via `Fin.addCases` corresponds to lexicographic
pairing via `finProdFinEquiv`. -/
theorem baseDigitsEquiv_addCases (p : ℕ) [NeZero p] (k : ℕ) :
    ∀ (m : ℕ) (x : Fin k → ZMod p) (y : Fin m → ZMod p),
      (baseDigitsEquiv p (k + m) (Fin.addCases (motive := fun _ ↦ ZMod p) x y)).val =
        (baseDigitsEquiv p k x).val * p ^ m + (baseDigitsEquiv p m y).val
  | 0, x, y => by
    have h : Fin.addCases (motive := fun _ ↦ ZMod p) x y = x := by
      funext (i : Fin (k + 0))
      exact Fin.addCases_left i
    simp [h]
  | m + 1, x, y => by
    rw [baseDigitsEquiv_val, Fin.sum_univ_add, baseDigitsEquiv_val, baseDigitsEquiv_val,
      Finset.sum_mul]
    have hleft :
        ∑ i : Fin k,
          (Fin.addCases (motive := fun _ ↦ ZMod p) x y (Fin.castAdd (m + 1) i)).val *
            p ^ (k + (m + 1) - 1 - (Fin.castAdd (m + 1) i).val) =
        ∑ i : Fin k, (x i).val * p ^ (k - 1 - i.val) * p ^ (m + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.addCases_left i, Fin.val_castAdd, mul_assoc, ← pow_add]
      congr 2
      omega
    have hright :
        ∑ j : Fin (m + 1),
          (Fin.addCases (motive := fun _ ↦ ZMod p) x y (Fin.natAdd k j)).val *
            p ^ (k + (m + 1) - 1 - (Fin.natAdd k j).val) =
        ∑ j : Fin (m + 1), (y j).val * p ^ (m + 1 - 1 - j.val) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.addCases_right j, Fin.val_natAdd]
      congr 2
      omega
    rw [hleft, hright]

/-- The `L`-reindexed tensor product `M_L(A_1, ..., A_k) ∈ Matrix (Fin (p^k)) (Fin (p^k)) R`
of `k` square matrices of size `p × p`, indexed via `baseDigitsEquiv p k`. -/
def reindexedTensorProd {p k : ℕ} [NeZero p] {R : Type*} [CommRing R]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (A : Fin k → Matrix (Fin p) (Fin p) R) :
    Matrix (Fin (p ^ k)) (Fin (p ^ k)) R :=
  Matrix.of fun r c ↦
    let v := (baseDigitsEquiv p k).symm r
    let w := (baseDigitsEquiv p k).symm c
    ∏ i : Fin k, A i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (w i))

/-- Entry formula for `reindexedTensorProd` evaluated at base-`p` digit vectors `v, w`. -/
theorem reindexedTensorProd_apply_digits {p k : ℕ} [NeZero p] {R : Type*} [CommRing R]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (A : Fin k → Matrix (Fin p) (Fin p) R) (v w : Fin k → ZMod p) :
    reindexedTensorProd L A (baseDigitsEquiv p k v) (baseDigitsEquiv p k w) =
      ∏ i : Fin k, A i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (w i)) := by
  simp [reindexedTensorProd]

/-- Support of a vector `s : Fin k → R` as the set of indices with `s i ≠ 0`. -/
def vecSupport {k : ℕ} {R : Type*} [Zero R] (s : Fin k → R) : Set (Fin k) :=
  Function.support s

@[simp]
theorem mem_vecSupport_iff {k : ℕ} {R : Type*} [Zero R] (s : Fin k → R) (i : Fin k) :
    i ∈ vecSupport s ↔ s i ≠ 0 :=
  Iff.rfl

/-- Condition `(\star)`: `supp(Lᵀ s) ≠ supp(s)` for every nonzero `s : Fin k → ZMod p`. -/
def satisfiesSupportCriterion {p k : ℕ}
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p)) : Prop :=
  ∀ s : Fin k → ZMod p, s ≠ 0 → vecSupport (L.valᵀ *ᵥ s) ≠ vecSupport s

@[simp, grind =]
theorem satisfiesSupportCriterion_iff {p k : ℕ}
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p)) :
    satisfiesSupportCriterion L ↔
      ∀ s : Fin k → ZMod p, s ≠ 0 → vecSupport (L.valᵀ *ᵥ s) ≠ vecSupport s :=
  Iff.rfl

/-- Lexicographic Kronecker product of an `m × m` matrix and an `n × n` matrix, indexed by
`Fin (m * n)` via `finProdFinEquiv`. -/
def lexKronecker {m n : ℕ} {R : Type*} [Mul R]
    (M : Matrix (Fin m) (Fin m) R) (N : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  Matrix.of fun r c ↦
    let p := finProdFinEquiv.symm r
    let q := finProdFinEquiv.symm c
    (M ⊗ₖ N) p q

@[simp]
theorem lexKronecker_apply_prod {m n : ℕ} {R : Type*} [Mul R]
    (M : Matrix (Fin m) (Fin m) R) (N : Matrix (Fin n) (Fin n) R)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    lexKronecker M N (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) =
      M i₁ i₂ * N j₁ j₂ := by
  simp only [lexKronecker, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]

/-- Block-diagonal direct sum `L ⊕ L'` in `GL (Fin (k + m)) R`. -/
def directSumGL {k m : ℕ} {R : Type*} [CommRing R]
    (L : Matrix.GeneralLinearGroup (Fin k) R)
    (L' : Matrix.GeneralLinearGroup (Fin m) R) :
    Matrix.GeneralLinearGroup (Fin (k + m)) R where
  val := (Matrix.fromBlocks L.val 0 0 L'.val).reindex finSumFinEquiv finSumFinEquiv
  inv := (Matrix.fromBlocks L.inv 0 0 L'.inv).reindex finSumFinEquiv finSumFinEquiv
  val_inv := by
    have hL : L.val * L.inv = 1 := Units.mul_inv L
    have hL' : L'.val * L'.inv = 1 := Units.mul_inv L'
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · have hij : i = j ↔ i₁ = j₁ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hij]
      exact congrFun (congrFun hL i₁) j₁
    · have hij : i ≠ j := fun h ↦ by
        have := congrArg finSumFinEquiv.symm h
        rw [hi, hj] at this
        cases this
      simp [hij]
    · have hij : i ≠ j := fun h ↦ by
        have := congrArg finSumFinEquiv.symm h
        rw [hi, hj] at this
        cases this
      simp [hij]
    · have hij : i = j ↔ i₂ = j₂ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inr.injEq]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hij]
      exact congrFun (congrFun hL' i₂) j₂
  inv_val := by
    have hL : L.inv * L.val = 1 := Units.inv_mul L
    have hL' : L'.inv * L'.val = 1 := Units.inv_mul L'
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · have hij : i = j ↔ i₁ = j₁ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hij]
      exact congrFun (congrFun hL i₁) j₁
    · have hij : i ≠ j := fun h ↦ by
        have := congrArg finSumFinEquiv.symm h
        rw [hi, hj] at this
        cases this
      simp [hij]
    · have hij : i ≠ j := fun h ↦ by
        have := congrArg finSumFinEquiv.symm h
        rw [hi, hj] at this
        cases this
      simp [hij]
    · have hij : i = j ↔ i₂ = j₂ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inr.injEq]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hij]
      exact congrFun (congrFun hL' i₂) j₂

/-- Action of `directSumGL L L'` on a concatenated vector `Fin.addCases x y`. -/
theorem directSumGL_val_mulVec_addCases {k m : ℕ} {R : Type*} [CommRing R]
    (L : Matrix.GeneralLinearGroup (Fin k) R)
    (L' : Matrix.GeneralLinearGroup (Fin m) R)
    (x : Fin k → R) (y : Fin m → R) :
    (directSumGL L L').val *ᵥ Fin.addCases (motive := fun _ ↦ R) x y =
      Fin.addCases (motive := fun _ ↦ R) (L.val *ᵥ x) (L'.val *ᵥ y) := by
  ext i
  simp only [directSumGL, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂
  · have hi' : i = Fin.castAdd m i₁ := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, hi]
      simp [finSumFinEquiv]
    subst hi'
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, finSumFinEquiv_apply_left, Fin.addCases_left]
    rfl
  · have hi' : i = Fin.natAdd k i₂ := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, hi]
      simp [finSumFinEquiv]
    subst hi'
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, finSumFinEquiv_apply_right, Fin.addCases_right]
    rfl

/-- Action of `(directSumGL L L')ᵀ` on a concatenated vector `Fin.addCases x y`. -/
theorem directSumGL_transpose_mulVec_addCases {k m : ℕ} {R : Type*} [CommRing R]
    (L : Matrix.GeneralLinearGroup (Fin k) R)
    (L' : Matrix.GeneralLinearGroup (Fin m) R)
    (x : Fin k → R) (y : Fin m → R) :
    (directSumGL L L').valᵀ *ᵥ Fin.addCases (motive := fun _ ↦ R) x y =
      Fin.addCases (motive := fun _ ↦ R) (L.valᵀ *ᵥ x) (L'.valᵀ *ᵥ y) := by
  ext i
  simp only [directSumGL, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂
  · have hi' : i = Fin.castAdd m i₁ := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, hi]
      simp [finSumFinEquiv]
    subst hi'
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, finSumFinEquiv_apply_left, Fin.addCases_left]
    rfl
  · have hi' : i = Fin.natAdd k i₂ := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, hi]
      simp [finSumFinEquiv]
    subst hi'
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, finSumFinEquiv_apply_right, Fin.addCases_right]
    rfl

/-- Modular-bucket criterion for `Function.Injective`: if `bucket` assigns to each residue
`r : Fin B` a list containing every `x` with `f x % B = r` on which `f` is injective (in
particular, sorted strictly increasing), then `f` is globally injective. -/
theorem injective_of_bucket {α : Type*} {B : ℕ} [NeZero B] (f : α → ℕ)
    (bucket : Fin B → List α)
    (hmem : ∀ x, x ∈ bucket ⟨f x % B, Nat.mod_lt _ (NeZero.pos B)⟩)
    (hchain : ∀ r, ((bucket r).map f).IsChain (· < ·)) :
    Function.Injective f := by
  intro x y hxy
  let r : Fin B := ⟨f x % B, Nat.mod_lt _ (NeZero.pos B)⟩
  have hx : x ∈ bucket r := hmem x
  have hy : y ∈ bucket r := by
    have hr : (⟨f y % B, Nat.mod_lt _ (NeZero.pos B)⟩ : Fin B) = r := by
      ext
      simp [r, hxy]
    exact hr ▸ hmem y
  have hnodup : ((bucket r).map f).Nodup :=
    (List.isChain_iff_pairwise.mp (hchain r)).nodup
  exact List.inj_on_of_nodup_map hnodup hx hy hxy

end Papers.arxiv_2609_05530
