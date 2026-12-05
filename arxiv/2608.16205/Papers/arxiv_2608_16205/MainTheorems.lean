module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixuan Gu, Wei Qi, Yaoyu Cheng, "Transpose
   Symmetry of Injectivity over Commutative Semirings", arXiv:2608.16205,
   https://arxiv.org/abs/2608.16205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16205.ParityDet
public import Papers.arxiv_2608_16205.ScaledReversal
public import Papers.arxiv_2608_16205.Separation
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases

/-!
# Transpose Symmetry of Injectivity and Surjectivity over Commutative Semirings

This module formalizes Sections 1 and 5 of Sixuan Gu, Wei Qi, and Yaoyu Cheng,
*Transpose Symmetry of Injectivity over Commutative Semirings* (`arXiv:2608.16205`).

Combining the summand separation and one-column separation lemmas, we prove Theorem 1: for any
commutative semiring $R$ (not necessarily unital or additively cancellative) and any square matrix
$A \in M_n(R)$ with $n \ge 1$, the map $x \mapsto Ax$ on $R^n$ is injective if and only if
$x \mapsto A^T x$ is injective, or equivalently, the left- and right-cancellative elements of the
matrix semigroup $M_n(R)$ coincide. We then deduce the Reutenauer--Straubing stable-finiteness
theorem (Corollary 7), the transpose symmetry of surjectivity (Theorem 9), and the forcing of a
multiplicative identity and matrix invertibility from a surjective square matrix (Corollary 10),
alongside concrete Boolean and natural-number witnesses from Section 1.

## Main declarations

* `Papers.arxiv_2608_16205.mulVec_injective_iff_transpose`: Theorem 1,
  `Function.Injective A.mulVec ↔ Function.Injective Aᵀ.mulVec` for `1 ≤ n`.
* `Papers.arxiv_2608_16205.isLeftRegular_iff_isRightRegular`: Section 1 semigroup cancellation
  equivalence in $M_n(R)$ for `1 ≤ n`.
* `Papers.arxiv_2608_16205.mul_eq_one_comm` and
  `Papers.arxiv_2608_16205.isStablyFiniteRing_of_commSemiring`: Corollary 7
  (Reutenauer--Straubing stable finiteness).
* `Papers.arxiv_2608_16205.IsProdSum`: $m$-fold product-sum submonoid $P_m(R)$.
* `Papers.arxiv_2608_16205.mulVec_surjective_iff_transpose`: Theorem 9,
  `Function.Surjective A.mulVec ↔ Function.Surjective Aᵀ.mulVec` for `1 ≤ n`.
* `Papers.arxiv_2608_16205.isUnital_of_mulVec_surjective` and
  `Papers.arxiv_2608_16205.isUnit_of_mulVec_surjective`: Corollary 10.
* `Papers.arxiv_2608_16205.bool_allOnes_zero_kernel_not_injective`: Section 1 Boolean semiring
  example separating trivial zero-kernel from injectivity.

## Source correspondence

* Section 1, Theorem 1 and Section 5, Proof of Theorem 1: `mulVec_injective_iff_transpose`.
* Section 1, paragraph after Theorem 1: `isLeftRegular_iff_mulVec_injective`,
  `isRightRegular_iff_transpose_mulVec_injective`, `isLeftRegular_iff_isRightRegular`.
* Section 1, display (1.1): `bool_allOnes_zero_kernel_not_injective`.
* Section 5.1, Corollary 7: `mul_eq_one_comm`, `isStablyFiniteRing_of_commSemiring`.
* Section 5.2, Theorem 9: `mulVec_surjective_iff_transpose`.
* Section 5.2, Corollary 10: `isUnital_of_mulVec_surjective`, `isUnit_of_mulVec_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16205

open scoped Matrix

/-! ### Theorem 1: Transpose symmetry of injectivity -/

/-- Forward direction of Theorem 1: if `Aᵀ *ᵥ ·` is injective (`1 ≤ n`), then `A *ᵥ ·` is
injective. -/
theorem mulVec_injective_of_transpose {n : ℕ} (hn : 1 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hAT : Function.Injective Aᵀ.mulVec) :
    Function.Injective A.mulVec := by
  by_cases hn1 : n = 1
  · subst hn1
    have hA : A = Aᵀ := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    rw [hA]
    exact hAT
  · have hn2 : 2 ≤ n := by omega
    intro x y hxy
    ext q
    exact one_column_separation hn2 A hAT q fun p ↦ summand_separation hn2 A hAT hxy p q

/-- **Theorem 1 (Transpose symmetry of injectivity)**: Let `R` be a commutative semiring (not
necessarily unital) and `A ∈ M_n(R)` with `n ≥ 1`. Then `x ↦ A *ᵥ x` is injective if and only if
`x ↦ Aᵀ *ᵥ x` is injective. -/
theorem mulVec_injective_iff_transpose {n : ℕ} (hn : 1 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    Function.Injective A.mulVec ↔ Function.Injective Aᵀ.mulVec := by
  refine ⟨fun hA ↦ ?_, mulVec_injective_of_transpose hn A⟩
  have hAT : Function.Injective Aᵀᵀ.mulVec := by
    rw [Matrix.transpose_transpose]
    exact hA
  exact mulVec_injective_of_transpose hn Aᵀ hAT

/-! ### Semigroup cancellation equivalence in `M_n(R)` -/

/-- For `1 ≤ n`, a matrix `A` is left cancellative (`IsLeftRegular A`) if and only if `A *ᵥ ·`
is injective. -/
theorem isLeftRegular_iff_mulVec_injective {n : ℕ} (hn : 1 ≤ n) {R : Type*}
    [NonUnitalCommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    IsLeftRegular A ↔ Function.Injective A.mulVec := by
  constructor
  · intro hreg x y hxy
    let B : Matrix (Fin n) (Fin n) R := fun i _ ↦ x i
    let C : Matrix (Fin n) (Fin n) R := fun i _ ↦ y i
    have hBC : A * B = A * C := by
      ext i k
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simpa [Matrix.mulVec, dotProduct, B, C] using congrFun hxy i
    have hEq := hreg hBC
    ext i
    exact congrFun (congrFun hEq i) ⟨0, by omega⟩
  · intro hinj B C hBC
    ext i k
    have hcol : A *ᵥ (fun r ↦ B r k) = A *ᵥ (fun r ↦ C r k) := by
      ext r
      have hr : (A * B) r k = (A * C) r k := congrFun (congrFun hBC r) k
      rw [Matrix.mul_apply, Matrix.mul_apply] at hr
      simpa [Matrix.mulVec, dotProduct] using hr
    exact congrFun (hinj hcol) i

/-- For `1 ≤ n`, a matrix `A` is right cancellative (`IsRightRegular A`) if and only if `Aᵀ *ᵥ ·`
is injective. -/
theorem isRightRegular_iff_transpose_mulVec_injective {n : ℕ} (hn : 1 ≤ n) {R : Type*}
    [NonUnitalCommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    IsRightRegular A ↔ Function.Injective Aᵀ.mulVec := by
  have htr : IsRightRegular A ↔ IsLeftRegular Aᵀ := by
    dsimp only [IsRightRegular, IsLeftRegular, Function.Injective]
    constructor
    · intro hreg B C hBC
      have h1 : Bᵀ * A = Cᵀ * A := by
        calc
          Bᵀ * A = Bᵀ * Aᵀᵀ := by rw [Matrix.transpose_transpose]
          _ = (Aᵀ * B)ᵀ := (Matrix.transpose_mul Aᵀ B).symm
          _ = (Aᵀ * C)ᵀ := by rw [hBC]
          _ = Cᵀ * Aᵀᵀ := Matrix.transpose_mul Aᵀ C
          _ = Cᵀ * A := by rw [Matrix.transpose_transpose]
      have h2 := hreg h1
      calc
        B = Bᵀᵀ := (Matrix.transpose_transpose B).symm
        _ = Cᵀᵀ := congrArg Matrix.transpose h2
        _ = C := Matrix.transpose_transpose C
    · intro hreg B C hBC
      have h1 : Aᵀ * Bᵀ = Aᵀ * Cᵀ := by
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hBC]
      have h2 := hreg h1
      calc
        B = Bᵀᵀ := (Matrix.transpose_transpose B).symm
        _ = Cᵀᵀ := congrArg Matrix.transpose h2
        _ = C := Matrix.transpose_transpose C
  exact htr.trans (isLeftRegular_iff_mulVec_injective hn Aᵀ)

/-- **Section 1 semigroup formulation**: Over a commutative semiring `R` and for `n ≥ 1`, the
left- and right-cancellative elements of `M_n(R)` coincide. -/
theorem isLeftRegular_iff_isRightRegular {n : ℕ} (hn : 1 ≤ n) {R : Type*}
    [NonUnitalCommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    IsLeftRegular A ↔ IsRightRegular A :=
  (isLeftRegular_iff_mulVec_injective hn A).trans
    ((mulVec_injective_iff_transpose hn A).trans
      (isRightRegular_iff_transpose_mulVec_injective hn A).symm)

/-! ### Section 5.1: Corollary 7 (Reutenauer--Straubing stable finiteness) -/

/-- **Corollary 7 (Reutenauer--Straubing, matrix form)**: Over any unital commutative semiring `R`,
if `A, B ∈ M_n(R)` satisfy `A * B = 1`, then `B * A = 1`. -/
theorem mul_eq_one_comm {n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hAB : A * B = 1) :
    B * A = 1 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    have hBTAT : Bᵀ * Aᵀ = 1 := by
      rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
    have hAT_inj : Function.Injective Aᵀ.mulVec := by
      intro x y hxy
      calc
        x = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (Bᵀ * Aᵀ) *ᵥ x := by rw [hBTAT]
        _ = Bᵀ *ᵥ (Aᵀ *ᵥ x) := (Matrix.mulVec_mulVec x Bᵀ Aᵀ).symm
        _ = Bᵀ *ᵥ (Aᵀ *ᵥ y) := by rw [hxy]
        _ = (Bᵀ * Aᵀ) *ᵥ y := Matrix.mulVec_mulVec y Bᵀ Aᵀ
        _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ y := by rw [hBTAT]
        _ = y := Matrix.one_mulVec y
    have hA_inj : Function.Injective A.mulVec :=
      (mulVec_injective_iff_transpose (by omega) A).mpr hAT_inj
    have hA_reg : IsLeftRegular A :=
      (isLeftRegular_iff_mulVec_injective (by omega) A).mpr hA_inj
    apply hA_reg
    calc
      A * (B * A) = (A * B) * A := (Matrix.mul_assoc A B A).symm
      _ = 1 * A := by rw [hAB]
      _ = A := Matrix.one_mul A
      _ = A * 1 := (Matrix.mul_one A).symm

/-- **Corollary 7 (Reutenauer--Straubing, ring-class form)**: Every unital commutative semiring
is stably finite (`IsStablyFiniteRing R`). -/
theorem isStablyFiniteRing_of_commSemiring (R : Type*) [CommSemiring R] :
    IsStablyFiniteRing R where
  isDedekindFiniteMonoid _ := ⟨fun {A B} hAB ↦ mul_eq_one_comm A B hAB⟩

/-! ### Section 5.2: Theorem 9 (Transpose symmetry of surjectivity) -/

/-- The additive submonoid `P_m(R)` of `R` generated by `m`-fold products (`m ≥ 1`), defined
inductively as finite sums of products of `m` elements of `R`. -/
inductive IsProdSum {R : Type*} [NonUnitalCommSemiring R] : ℕ → R → Prop
  | zero (m : ℕ) : IsProdSum m 0
  | single {m : ℕ} (hm : 1 ≤ m) (w : Fin m → R) : IsProdSum m (finNonemptyProd hm w)
  | add {m : ℕ} {a b : R} (ha : IsProdSum m a) (hb : IsProdSum m b) : IsProdSum m (a + b)

private theorem isProdSum_two_of_mul {R : Type*} [NonUnitalCommSemiring R] (a b : R) :
    IsProdSum 2 (a * b) := by
  have h := IsProdSum.single (by omega : 1 ≤ 2) ![a, b]
  rwa [finNonemptyProd_succ_succ, finNonemptyProd_one] at h

private theorem isProdSum_mul_right {R : Type*} [NonUnitalCommSemiring R] {m : ℕ} {u : R}
    (hu : IsProdSum m u) (a : R) :
    IsProdSum (m + 1) (u * a) := by
  induction hu with
  | zero =>
    rw [zero_mul]
    exact IsProdSum.zero (m + 1)
  | single hm w =>
    have hprod : finNonemptyProd hm w * a =
        finNonemptyProd (by omega : 1 ≤ m + 1) (Fin.snoc w a) := by
      apply WithOne.coe_inj.mp
      rw [WithOne.coe_mul, coe_finNonemptyProd, coe_finNonemptyProd, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hprod]
    exact IsProdSum.single (by omega) (Fin.snoc w a)
  | add _ _ iha ihb =>
    rw [add_mul]
    exact IsProdSum.add iha ihb

private theorem isProdSum_two_of_mulVec_surjective {n : ℕ} (hn : 1 ≤ n) {R : Type*}
    [NonUnitalCommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (hA : Function.Surjective A.mulVec) (r : R) :
    IsProdSum 2 r := by
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨x, hx⟩ := hA (Pi.single i₀ r)
  have hr : r = ∑ j : Fin n, A i₀ j * x j := by
    have h0 := congrFun hx i₀
    simpa [Matrix.mulVec, dotProduct] using h0.symm
  rw [hr]
  refine Finset.sum_induction (fun j ↦ A i₀ j * x j) (IsProdSum 2)
    (fun _ _ ha hb ↦ IsProdSum.add ha hb) (IsProdSum.zero 2) fun j _ ↦ ?_
  exact isProdSum_two_of_mul (A i₀ j) (x j)

private theorem isProdSum_succ_of_two {R : Type*} [NonUnitalCommSemiring R]
    (h2 : ∀ r : R, IsProdSum 2 r) {m : ℕ} (hm : ∀ r : R, IsProdSum m r) (r : R) :
    IsProdSum (m + 1) r := by
  have hr2 : IsProdSum 2 r := h2 r
  induction hr2 with
  | zero => exact IsProdSum.zero (m + 1)
  | single _ w =>
    simp only [finNonemptyProd_succ_succ, finNonemptyProd_one]
    exact isProdSum_mul_right (hm (w 0)) (w 1)
  | add _ _ iha ihb => exact IsProdSum.add iha ihb

private theorem isProdSum_all_ge_two {R : Type*} [NonUnitalCommSemiring R]
    (h2 : ∀ r : R, IsProdSum 2 r) :
    ∀ {m : ℕ}, 2 ≤ m → ∀ r : R, IsProdSum m r
  | 0, hm, _ => absurd hm (by omega)
  | 1, hm, _ => absurd hm (by omega)
  | 2, _, r => h2 r
  | k + 3, _, r => isProdSum_succ_of_two h2 (isProdSum_all_ge_two h2 (by omega)) r

private theorem exists_left_scaled_identity {n : ℕ} (hn : 2 ≤ n) {R : Type*}
    [NonUnitalCommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (hA : Function.Surjective A.mulVec) (r : R) :
    ∃ Y : Matrix (Fin n) (Fin n) R, Y * A = Matrix.diagonal (fun _ ↦ r) := by
  have hr : IsProdSum n r :=
    isProdSum_all_ge_two (isProdSum_two_of_mulVec_surjective (by omega) A hA) hn r
  induction hr with
  | zero =>
    refine ⟨0, ?_⟩
    ext i j
    simp [Matrix.diagonal_apply]
  | single _ t =>
    choose b hb using fun s : Fin n ↦ hA (Pi.single s (t s))
    let B : Matrix (Fin n) (Fin n) R := fun i s ↦ b s i
    have hAB : A * B = Matrix.diagonal t := by
      ext i s
      have his := congrFun (hb s) i
      rw [Matrix.mul_apply]
      by_cases h : i = s
      · subst h
        simpa [Matrix.mulVec, dotProduct, B] using his
      · simpa [Matrix.mulVec, dotProduct, B, Matrix.diagonal_apply, h] using his
    exact ⟨scaledReversalMatrix hn B t, scaled_reversal hn A B t hAB⟩
  | add _ _ iha ihb =>
    rcases iha with ⟨Ya, hYa⟩
    rcases ihb with ⟨Yb, hYb⟩
    refine ⟨Ya + Yb, ?_⟩
    rw [Matrix.add_mul, hYa, hYb]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> simp

/-- Forward direction of Theorem 9: if `A *ᵥ ·` is surjective (`1 ≤ n`), then `Aᵀ *ᵥ ·` is
surjective. -/
theorem mulVec_surjective_of_transpose {n : ℕ} (hn : 1 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : Function.Surjective A.mulVec) :
    Function.Surjective Aᵀ.mulVec := by
  by_cases hn1 : n = 1
  · subst hn1
    have hAT : Aᵀ = A := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    rw [hAT]
    exact hA
  · have hn2 : 2 ≤ n := by omega
    have hsingle : ∀ (i : Fin n) (c : R), ∃ v : Fin n → R, Aᵀ *ᵥ v = Pi.single i c := by
      intro i c
      have hc2 : IsProdSum 2 c := isProdSum_two_of_mulVec_surjective hn A hA c
      induction hc2 with
      | zero =>
        refine ⟨0, ?_⟩
        ext j
        simp [Matrix.mulVec, dotProduct]
      | single _ w =>
        obtain ⟨Yr, hYr⟩ := exists_left_scaled_identity hn2 A hA (w 0)
        have hATYr : Aᵀ * Yrᵀ = Matrix.diagonal (fun _ ↦ w 0) := by
          rw [← Matrix.transpose_mul, hYr]
          ext a b
          simp [Matrix.diagonal_apply, eq_comm]
        refine ⟨Yrᵀ *ᵥ Pi.single i (w 1), ?_⟩
        rw [Matrix.mulVec_mulVec, hATYr]
        ext j
        simp only [Matrix.mulVec_diagonal, finNonemptyProd_succ_succ, finNonemptyProd_one]
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      | add _ _ iha ihb =>
        rcases iha with ⟨va, hva⟩
        rcases ihb with ⟨vb, hvb⟩
        refine ⟨va + vb, ?_⟩
        rw [Matrix.mulVec_add, hva, hvb, Pi.single_add]
    intro z
    choose v hv using fun i : Fin n ↦ hsingle i (z i)
    refine ⟨∑ i : Fin n, v i, ?_⟩
    rw [Matrix.mulVec_sum]
    simp_rw [hv]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]

/-- **Theorem 9 (Transpose symmetry of surjectivity)**: Let `R` be a commutative semiring (not
necessarily unital) and `A ∈ M_n(R)` with `n ≥ 1`. Then `x ↦ A *ᵥ x` is surjective if and only if
`x ↦ Aᵀ *ᵥ x` is surjective. -/
theorem mulVec_surjective_iff_transpose {n : ℕ} (hn : 1 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    Function.Surjective A.mulVec ↔ Function.Surjective Aᵀ.mulVec := by
  refine ⟨mulVec_surjective_of_transpose hn A, fun hAT ↦ ?_⟩
  have hATT : Function.Surjective Aᵀᵀ.mulVec := mulVec_surjective_of_transpose hn Aᵀ hAT
  rwa [Matrix.transpose_transpose] at hATT

/-! ### Section 5.2: Corollary 10 (Multiplicative identity and invertibility) -/

/-- **Corollary 10 (Part 1, existence of multiplicative identity)**: If a commutative semiring `R`
admits a surjective square matrix `A ∈ M_n(R)` of positive size `n ≥ 1`, then `R` has a
multiplicative identity (`IsUnital R`). -/
theorem isUnital_of_mulVec_surjective {n : ℕ} (hn : 1 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : Function.Surjective A.mulVec) :
    IsUnital R := by
  have hAT : Function.Surjective Aᵀ.mulVec := mulVec_surjective_of_transpose hn A hA
  choose c hc using fun j : Fin n ↦ hAT (fun i ↦ Aᵀ i j)
  let C : Matrix (Fin n) (Fin n) R := fun i j ↦ c j i
  have hATC : Aᵀ * C = Aᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, C] using congrFun (hc j) i
  let E : Matrix (Fin n) (Fin n) R := Cᵀ
  have hEA : E * A = A := by
    calc
      E * A = Cᵀ * Aᵀᵀ := by rw [Matrix.transpose_transpose]
      _ = (Aᵀ * C)ᵀ := (Matrix.transpose_mul Aᵀ C).symm
      _ = Aᵀᵀ := by rw [hATC]
      _ = A := Matrix.transpose_transpose A
  have hE_id : ∀ x : Fin n → R, E *ᵥ x = x := by
    intro x
    obtain ⟨y, rfl⟩ := hA x
    rw [Matrix.mulVec_mulVec, hEA]
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨⟨E i₀ i₀, fun r ↦ ?_⟩⟩
  have hr := congrFun (hE_id (Pi.single i₀ r)) i₀
  have hleft : E i₀ i₀ * r = r := by
    have hsum : (E *ᵥ Pi.single i₀ r) i₀ = E i₀ i₀ * r := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    rwa [hsum] at hr
  exact ⟨hleft, (mul_comm r (E i₀ i₀)).trans hleft⟩

/-- **Corollary 10 (Part 2, invertibility)**: If `R` is a commutative semiring admitting a
surjective square matrix `A ∈ M_n(R)` of positive size `n ≥ 1`, then under the induced unital
commutative semiring structure on `R`, `A` is invertible (`IsUnit A`). -/
theorem isUnit_of_mulVec_surjective {n : ℕ} (hn : 1 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : Function.Surjective A.mulVec) :
    let _ : IsUnital R := isUnital_of_mulVec_surjective hn A hA
    let _ : CommSemiring R := IsUnital.toCommSemiring
    IsUnit A := by
  let _ : IsUnital R := isUnital_of_mulVec_surjective hn A hA
  let _ : CommSemiring R := IsUnital.toCommSemiring
  choose b hb using fun j : Fin n ↦ hA (Pi.single j (1 : R))
  let B : Matrix (Fin n) (Fin n) R := fun i j ↦ b j i
  have hAB : A * B = 1 := by
    ext i j
    have hij := congrFun (hb j) i
    rw [Matrix.mul_apply]
    by_cases h : i = j
    · subst h
      simpa [Matrix.mulVec, dotProduct, B] using hij
    · simpa [Matrix.mulVec, dotProduct, B, Matrix.one_apply, h] using hij
  have hBA : B * A = 1 := mul_eq_one_comm A B hAB
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-! ### Non-vacuity and Section 1 Boolean semiring sanity check -/

/-- The two-element Boolean semiring `({false, true}, ||, &&)`. -/
@[instance_reducible]
def boolSemiring : CommSemiring Bool where
  add := (· || ·)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := false
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul n a := if n = 0 then false else a
  nsmul_zero a := rfl
  nsmul_succ n a := by cases n <;> cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := (· && ·)
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := true
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- **Section 1 display (1.1) (Boolean semiring example)**: Over the Boolean semiring
`({false, true}, ||, &&)`, the `2 × 2` all-ones matrix has trivial zero-kernel
(`M *ᵥ x = 0 → x = 0`), yet `M *ᵥ ·` is not injective since
`M *ᵥ ![true, false] = M *ᵥ ![false, true]`. -/
theorem bool_allOnes_zero_kernel_not_injective :
    let _ : CommSemiring Bool := boolSemiring
    let M : Matrix (Fin 2) (Fin 2) Bool := fun _ _ ↦ true
    (∀ x : Fin 2 → Bool, M *ᵥ x = 0 → x = 0) ∧ ¬ Function.Injective M.mulVec := by
  let _ : CommSemiring Bool := boolSemiring
  let M : Matrix (Fin 2) (Fin 2) Bool := fun _ _ ↦ true
  refine ⟨?_, ?_⟩
  · intro x hx
    ext i
    have h0 := congrFun hx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0
    fin_cases i <;> cases h0x : x 0 <;> cases h1x : x 1 <;>
      simp_all only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.zero_apply] <;>
      first | rfl | cases h0
  · intro hinj
    have heq : M *ᵥ ![true, false] = M *ᵥ ![false, true] := by
      ext i
      fin_cases i <;>
        (simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]; rfl)
    have hvec := hinj heq
    have h0 := congrFun hvec 0
    simp at h0

/-- Intended-domain witness over `ℕ` (a non-ring commutative semiring): the `2 × 2` matrix
`[[2, 1], [1, 1]]` has injective multiplication map, and by Theorem 1 its transpose also has
injective multiplication map. -/
theorem nat_twoByTwo_injective_witness :
    let A : Matrix (Fin 2) (Fin 2) ℕ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 1
    Function.Injective A.mulVec ∧ Function.Injective Aᵀ.mulVec := by
  intro A
  have hA : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h0 h1
    simp at h0 h1
    ext i
    fin_cases i <;> dsimp <;> omega
  exact ⟨hA, (mulVec_injective_iff_transpose (by omega) A).mp hA⟩

end Papers.arxiv_2608_16205
