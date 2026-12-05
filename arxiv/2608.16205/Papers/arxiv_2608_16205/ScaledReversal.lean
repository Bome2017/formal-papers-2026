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
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Parity-Split Adjugate Identity and Scaled Reversal

This module formalizes Section 5.2 (equation (5.1) and Lemma 8, "Scaled reversal") of Sixuan Gu,
Wei Qi, and Yaoyu Cheng, *Transpose Symmetry of Injectivity over Commutative Semirings*
(`arXiv:2608.16205`).

For $n \ge 2$ and matrices $A, B \in M_n(R)$ over a non-unital commutative semiring $R$ with
$C = AB$, separating the positive and negative monomials of the classical polynomial identity
$B \mathrm{adj}(AB) A = \det(AB) I_n$ over $\mathbb{Z}$ yields an equality of
constant-term-free $\mathbb{N}$-polynomials (equation (5.1)) that evaluates directly in $R$
without requiring a multiplicative identity. Specializing to
$AB = \mathrm{diag}(t_1, \dots, t_n)$ produces the scaled reversal matrix
$Y_{is} = b_{is} \prod_{k \ne s} t_k$ satisfying $YA = \mathrm{diag}(T, \dots, T)$ with
$T = \prod_{k=1}^n t_k$.

## Main declarations

* `Papers.arxiv_2608_16205.deleteRowCol`: complementary minor $C^{(r|s)}$ obtained by deleting
  row $r$ and column $s$.
* `Papers.arxiv_2608_16205.parity_adjugate_identity`: equation (5.1), parity-split adjugate
  identity over an arbitrary `[NonUnitalCommSemiring R]` for $n \ge 2$.
* `Papers.arxiv_2608_16205.fullDiagProd`: full diagonal product $T = \prod_{k=1}^n t_k$.
* `Papers.arxiv_2608_16205.omitDiagProd`: leave-one-out diagonal product
  $T_s = \prod_{k \ne s} t_k$.
* `Papers.arxiv_2608_16205.scaledReversalMatrix`: scaled reversal matrix $Y_{is} = b_{is} T_s$.
* `Papers.arxiv_2608_16205.scaled_reversal`: Lemma 8, proving $YA = D_n(T)$ whenever
  $AB = \mathrm{diag}(t_1, \dots, t_n)$.

## Source correspondence

* Section 5.2, equation (5.1): `parity_adjugate_identity`.
* Section 5.2, Lemma 8: `scaled_reversal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16205

open scoped Matrix

/-! ### Complementary minors and commutative-ring determinant decomposition -/

/-- Ordered complementary minor `C^{(r|s)}` obtained from an `n × n` matrix `C` (`2 ≤ n`) by
deleting row `r` and column `s`. -/
def deleteRowCol {n : ℕ} (hn : 2 ≤ n) {α : Type*} (C : Matrix (Fin n) (Fin n) α)
    (r s : Fin n) : Matrix (Fin (n - 1)) (Fin (n - 1)) α :=
  C.submatrix
    (fun a : Fin (n - 1) ↦ ((r.cast (by omega)).succAbove a).cast (by omega))
    (fun b : Fin (n - 1) ↦ ((s.cast (by omega)).succAbove b).cast (by omega))

@[simp]
theorem deleteRowCol_succ_succ {m : ℕ} {α : Type*} (C : Matrix (Fin (m + 2)) (Fin (m + 2)) α)
    (r s : Fin (m + 2)) :
    deleteRowCol (by omega) C r s = C.submatrix r.succAbove s.succAbove := rfl

private theorem finNonemptyProd_eq_prod {S : Type*} [CommMonoid S] {m : ℕ}
    (w : Fin (m + 1) → S) :
    finNonemptyProd (by omega) w = ∏ i : Fin (m + 1), w i := by
  induction m with
  | zero => simp [finNonemptyProd_one]
  | succ m ih =>
    rw [finNonemptyProd_succ_succ, Fin.prod_univ_succ, ih]

private theorem parityDet_eq_sum {R : Type*} [NonUnitalCommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (e : ZMod 2) (M : Matrix (Fin r) (Fin r) R) :
    parityDet hr e M =
      ∑ π : Equiv.Perm (Fin r) with permParity π = e,
        finNonemptyProd hr fun i ↦ M i (π i) := rfl

private theorem permParity_eq_ite {r : ℕ} (π : Equiv.Perm (Fin r)) :
    permParity π = if Equiv.Perm.sign π = 1 then 0 else 1 := rfl

private theorem det_eq_parityDet_sub {S : Type*} [CommRing S] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    M.det = parityDet (by omega) 0 M - parityDet (by omega) 1 M := by
  rw [Matrix.det_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ ↦ permParity σ = 0)]
  have h0 : (∑ σ : Equiv.Perm (Fin (m + 1)) with permParity σ = 0,
      Equiv.Perm.sign σ • ∏ i, M (σ i) i) = parityDet (by omega) 0 Mᵀ := by
    rw [parityDet_eq_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    simp only [permParity_eq_ite] at hσ
    have hsign : Equiv.Perm.sign σ = 1 := by
      by_contra hne
      simp [hne] at hσ
    rw [hsign, one_smul, finNonemptyProd_eq_prod]
    rfl
  have h1 : (∑ σ : Equiv.Perm (Fin (m + 1)) with ¬ permParity σ = 0,
      Equiv.Perm.sign σ • ∏ i, M (σ i) i) = -parityDet (by omega) 1 Mᵀ := by
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ ¬ permParity σ = 0) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ permParity σ = 1 := by
      ext σ
      simp only [permParity_eq_ite]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hfilt, parityDet_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    simp only [permParity_eq_ite] at hσ
    have hsign : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h] at hσ
      · exact h
    rw [hsign, Units.neg_smul, one_smul, finNonemptyProd_eq_prod]
    rfl
  rw [h0, h1, parityDet_transpose, parityDet_transpose, sub_eq_add_neg]

private theorem adjugate_eq_parityDet_sub {S : Type*} [CommRing S] {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) S) (r s : Fin (m + 2)) :
    M.adjugate s r =
      parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2) (M.submatrix r.succAbove s.succAbove) -
      parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
        (M.submatrix r.succAbove s.succAbove) := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ r]
  have hsum : (∑ j : Fin (m + 2), (-1 : S) ^ (r + j : ℕ) *
      (M.updateRow r (Pi.single s 1)) r j *
      ((M.updateRow r (Pi.single s 1)).submatrix r.succAbove j.succAbove).det) =
      (-1 : S) ^ (r.val + s.val) * (M.submatrix r.succAbove s.succAbove).det := by
    rw [Finset.sum_eq_single s]
    · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      have hsub : (M.updateRow r (Pi.single s 1)).submatrix r.succAbove s.succAbove =
          M.submatrix r.succAbove s.succAbove := by
        refine Matrix.ext fun a b ↦ ?_
        simp [Matrix.updateRow_apply, Fin.succAbove_ne]
      rw [hsub]
    · intro j _ hjs
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hjs]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  rw [hsum, det_eq_parityDet_sub]
  rcases Nat.even_or_odd (r.val + s.val) with hev | hodd
  · have hpow : (-1 : S) ^ (r.val + s.val) = 1 := Even.neg_one_pow hev
    have hp0 : ((r.val + s.val : ℕ) : ZMod 2) = 0 := by
      rcases hev with ⟨k, hk⟩
      rw [hk, Nat.cast_add]
      exact CharTwo.add_self_eq_zero _
    have hp1 : ((r.val + s.val + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_add, hp0, zero_add, Nat.cast_one]
    rw [hpow, one_mul, hp0, hp1]
  · have hpow : (-1 : S) ^ (r.val + s.val) = -1 := Odd.neg_one_pow hodd
    have hp1 : ((r.val + s.val : ℕ) : ZMod 2) = 1 := by
      rcases hodd with ⟨k, hk⟩
      rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
        zero_mul, zero_add, Nat.cast_one]
    have hp0 : ((r.val + s.val + 1 : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_add, hp1, Nat.cast_one]
      exact CharTwo.add_self_eq_zero _
    rw [hpow, hp1, hp0]
    ring

private theorem mul_adjugate_mul_eq_det_smul {S : Type*} [CommRing S] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) S) :
    B * (A * B).adjugate * A = (A * B).det • (1 : Matrix (Fin n) (Fin n) S) := by
  calc
    B * (A * B).adjugate * A = B * (B.adjugate * A.adjugate) * A := by
      rw [Matrix.adjugate_mul_distrib]
    _ = (B * B.adjugate) * (A.adjugate * A) := by
      simp only [Matrix.mul_assoc]
    _ = (B.det • (1 : Matrix (Fin n) (Fin n) S)) * (A.det • (1 : Matrix (Fin n) (Fin n) S)) := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
    _ = (B.det * A.det) • (1 : Matrix (Fin n) (Fin n) S) := by
      rw [smul_mul_smul_comm, mul_one]
    _ = (A.det * B.det) • (1 : Matrix (Fin n) (Fin n) S) := by
      rw [mul_comm]
    _ = (A * B).det • (1 : Matrix (Fin n) (Fin n) S) := by
      rw [Matrix.det_mul]

/-! ### Constant-term-free evaluation of `ℕ`-polynomials in non-unital semirings -/

private theorem nsmul_mul_left_nonunital {R : Type*} [NonUnitalCommSemiring R]
    (c : ℕ) (r₁ r₂ : R) :
    c • (r₁ * r₂) = (c • r₁) * r₂ := by
  induction c with
  | zero => simp
  | succ c ih => simp [add_nsmul, add_mul, ih]

private theorem nsmul_mul_right_nonunital {R : Type*} [NonUnitalCommSemiring R]
    (c : ℕ) (r₁ r₂ : R) :
    c • (r₁ * r₂) = r₁ * (c • r₂) := by
  induction c with
  | zero => simp
  | succ c ih => simp [add_nsmul, mul_add, ih]

private theorem nsmul_mul_nsmul_nonunital {R : Type*} [NonUnitalCommSemiring R]
    (c₁ c₂ : ℕ) (r₁ r₂ : R) :
    (c₁ * c₂) • (r₁ * r₂) = (c₁ • r₁) * (c₂ • r₂) := by
  rw [mul_nsmul', nsmul_mul_right_nonunital, nsmul_mul_left_nonunital]

private def evalMonomialTerm {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    (d : σ →₀ ℕ) (c : ℕ) : R :=
  match ∏ x ∈ d.support, (val x : WithOne R) ^ d x with
  | 1 => 0
  | (r : R) => c • r

private theorem prod_pow_support_eq {σ R : Type*} [CommSemigroup R] (val : σ → R)
    (d : σ →₀ ℕ) {s : Finset σ} (hs : d.support ⊆ s) :
    (∏ x ∈ s, (val x : WithOne R) ^ d x) = ∏ x ∈ d.support, (val x : WithOne R) ^ d x := by
  symm
  refine Finset.prod_subset hs fun x _ hx ↦ ?_
  rw [Finsupp.notMem_support_iff] at hx
  simp [hx]

private theorem prod_pow_ne_one_of_ne_zero {σ R : Type*} [CommSemigroup R] (val : σ → R)
    {d : σ →₀ ℕ} (hd : d ≠ 0) :
    (∏ x ∈ d.support, (val x : WithOne R) ^ d x) ≠ 1 := by
  classical
  have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  rcases hne with ⟨x₀, hx₀⟩
  have hdx : 1 ≤ d x₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx₀)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdx
  intro heq
  rw [← Finset.mul_prod_erase d.support _ hx₀, hk, pow_add, pow_one, mul_assoc] at heq
  generalize ((val x₀ : WithOne R) ^ k * ∏ x ∈ d.support.erase x₀, (val x : WithOne R) ^ d x) = q
    at heq
  cases q with
  | one =>
    rw [mul_one] at heq
    exact WithOne.coe_ne_one heq
  | coe a =>
    rw [← WithOne.coe_mul] at heq
    exact WithOne.coe_ne_one heq

private theorem evalMonomialTerm_zero_coeff {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    (d : σ →₀ ℕ) : evalMonomialTerm val d 0 = 0 := by
  unfold evalMonomialTerm
  cases (∏ x ∈ d.support, (val x : WithOne R) ^ d x) <;> simp

private theorem evalMonomialTerm_add_coeff {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    (d : σ →₀ ℕ) (c₁ c₂ : ℕ) :
    evalMonomialTerm val d (c₁ + c₂) = evalMonomialTerm val d c₁ + evalMonomialTerm val d c₂ := by
  unfold evalMonomialTerm
  cases (∏ x ∈ d.support, (val x : WithOne R) ^ d x) with
  | one => simp
  | coe r => simp [add_nsmul]

private theorem evalMonomialTerm_mul {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    {d₁ d₂ : σ →₀ ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (c₁ c₂ : ℕ) :
    evalMonomialTerm val (d₁ + d₂) (c₁ * c₂) =
      evalMonomialTerm val d₁ c₁ * evalMonomialTerm val d₂ c₂ := by
  classical
  unfold evalMonomialTerm
  have hprod : (∏ x ∈ (d₁ + d₂).support, (val x : WithOne R) ^ (d₁ + d₂) x) =
      (∏ x ∈ d₁.support, (val x : WithOne R) ^ d₁ x) *
        (∏ x ∈ d₂.support, (val x : WithOne R) ^ d₂ x) := by
    have hsub1 : d₁.support ⊆ d₁.support ∪ d₂.support := Finset.subset_union_left
    have hsub2 : d₂.support ⊆ d₁.support ∪ d₂.support := Finset.subset_union_right
    have hsub12 : (d₁ + d₂).support ⊆ d₁.support ∪ d₂.support := Finsupp.support_add
    rw [← prod_pow_support_eq val (d₁ + d₂) hsub12, ← prod_pow_support_eq val d₁ hsub1,
      ← prod_pow_support_eq val d₂ hsub2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    simp [pow_add]
  rw [hprod]
  have h1 := prod_pow_ne_one_of_ne_zero val hd₁
  have h2 := prod_pow_ne_one_of_ne_zero val hd₂
  generalize (∏ x ∈ d₁.support, (val x : WithOne R) ^ d₁ x) = q₁ at h1 ⊢
  generalize (∏ x ∈ d₂.support, (val x : WithOne R) ^ d₂ x) = q₂ at h2 ⊢
  cases q₁ with
  | one => exact absurd rfl h1
  | coe r₁ =>
    cases q₂ with
    | one => exact absurd rfl h2
    | coe r₂ =>
      simp only [← WithOne.coe_mul]
      exact nsmul_mul_nsmul_nonunital c₁ c₂ r₁ r₂

private def evalNoConst {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    (p : MvPolynomial σ ℕ) : R :=
  ∑ d ∈ p.support, evalMonomialTerm val d (p.coeff d)

private theorem evalNoConst_zero {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R) :
    evalNoConst val (0 : MvPolynomial σ ℕ) = 0 := by
  simp [evalNoConst]

private theorem evalNoConst_monomial {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    (d : σ →₀ ℕ) (c : ℕ) :
    evalNoConst val (MvPolynomial.monomial d c) = evalMonomialTerm val d c := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [evalNoConst_zero, evalMonomialTerm_zero_coeff]
  · unfold evalNoConst
    have hsupp : (MvPolynomial.monomial d c).support = {d} := by
      change (Finsupp.single d c).support = {d}
      rw [Finsupp.support_single]
      simp [hc]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

private theorem evalNoConst_X {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R) (x : σ) :
    evalNoConst val (MvPolynomial.X x) = val x := by
  change evalNoConst val (MvPolynomial.monomial (Finsupp.single x (1 : ℕ)) 1) = val x
  rw [evalNoConst_monomial]
  unfold evalMonomialTerm
  have hsupp : (Finsupp.single x (1 : ℕ)).support = {x} := by
    rw [Finsupp.support_single]
    simp
  rw [hsupp, Finset.prod_singleton, Finsupp.single_eq_same, pow_one]
  exact one_nsmul (val x)

private theorem evalNoConst_add {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    (p q : MvPolynomial σ ℕ) :
    evalNoConst val (p + q) = evalNoConst val p + evalNoConst val q := by
  classical
  unfold evalNoConst
  have hpq : (p + q).support ⊆ p.support ∪ q.support := Finsupp.support_add
  have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
  have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
  have h1 : (∑ d ∈ (p + q).support, evalMonomialTerm val d ((p + q).coeff d)) =
      ∑ d ∈ p.support ∪ q.support, evalMonomialTerm val d ((p + q).coeff d) := by
    refine Finset.sum_subset hpq fun d _ hd ↦ ?_
    rw [MvPolynomial.notMem_support_iff] at hd
    rw [hd, evalMonomialTerm_zero_coeff]
  have h2 : (∑ d ∈ p.support, evalMonomialTerm val d (p.coeff d)) =
      ∑ d ∈ p.support ∪ q.support, evalMonomialTerm val d (p.coeff d) := by
    refine Finset.sum_subset hp fun d _ hd ↦ ?_
    rw [MvPolynomial.notMem_support_iff] at hd
    rw [hd, evalMonomialTerm_zero_coeff]
  have h3 : (∑ d ∈ q.support, evalMonomialTerm val d (q.coeff d)) =
      ∑ d ∈ p.support ∪ q.support, evalMonomialTerm val d (q.coeff d) := by
    refine Finset.sum_subset hq fun d _ hd ↦ ?_
    rw [MvPolynomial.notMem_support_iff] at hd
    rw [hd, evalMonomialTerm_zero_coeff]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact evalMonomialTerm_add_coeff val d (p.coeff d) (q.coeff d)

private theorem evalNoConst_sum {σ R ι : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    (s : Finset ι) (f : ι → MvPolynomial σ ℕ) :
    evalNoConst val (∑ i ∈ s, f i) = ∑ i ∈ s, evalNoConst val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalNoConst_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, evalNoConst_add, ih, Finset.sum_insert ha]

private theorem evalNoConst_mul {σ R : Type*} [NonUnitalCommSemiring R] (val : σ → R)
    {p q : MvPolynomial σ ℕ} (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    evalNoConst val (p * q) = evalNoConst val p * evalNoConst val q := by
  conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial]
  rw [evalNoConst_sum]
  simp_rw [evalNoConst_sum, evalNoConst_monomial]
  unfold evalNoConst
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  have hd₁0 : d₁ ≠ 0 := by
    intro h0
    subst h0
    exact (MvPolynomial.mem_support_iff.mp hd₁) hp
  have hd₂0 : d₂ ≠ 0 := by
    intro h0
    subst h0
    exact (MvPolynomial.mem_support_iff.mp hd₂) hq
  exact evalMonomialTerm_mul val hd₁0 hd₂0 (p.coeff d₁) (q.coeff d₂)

private theorem coeff_zero_X {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ ℕ).coeff 0 = 0 := by
  classical
  change (MvPolynomial.monomial (Finsupp.single x (1 : ℕ)) (1 : ℕ)).coeff 0 = 0
  rw [MvPolynomial.coeff_monomial]
  have hne : Finsupp.single x (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  simp [hne]

private theorem coeff_zero_add {σ : Type*} {p q : MvPolynomial σ ℕ}
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (p + q).coeff 0 = 0 := by
  change p.coeff 0 + q.coeff 0 = 0
  rw [hp, hq, add_zero]

private theorem coeff_zero_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℕ)
    (hf : ∀ i ∈ s, (f i).coeff 0 = 0) :
    (∑ i ∈ s, f i).coeff 0 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeff_zero_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem coeff_zero_mul {σ : Type*} {p q : MvPolynomial σ ℕ}
    (hp : p.coeff 0 = 0) :
    (p * q).coeff 0 = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal, add_eq_zero] at hx
  simp [hx.1, hp]

private theorem evalNoConst_finNonemptyProd {σ R : Type*} [NonUnitalCommSemiring R]
    (val : σ → R) {r : ℕ} (hr : 1 ≤ r) (w : Fin r → MvPolynomial σ ℕ)
    (hw : ∀ i, (w i).coeff 0 = 0) :
    (finNonemptyProd hr w).coeff 0 = 0 ∧
      evalNoConst val (finNonemptyProd hr w) =
        finNonemptyProd hr (fun i ↦ evalNoConst val (w i)) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [finNonemptyProd_one]
      exact ⟨hw 0, trivial⟩
    | succ m =>
      obtain ⟨hcoeff, heval⟩ := ih (by omega) (fun i ↦ w i.succ) (fun i ↦ hw i.succ)
      simp only [finNonemptyProd_succ_succ]
      refine ⟨coeff_zero_mul (hw 0), ?_⟩
      rw [evalNoConst_mul val (hw 0) hcoeff, heval]

private theorem evalNoConst_parityDet {σ R : Type*} [NonUnitalCommSemiring R]
    (val : σ → R) {r : ℕ} (hr : 1 ≤ r) (e : ZMod 2)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ ℕ))
    (hM : ∀ i j, (M i j).coeff 0 = 0) :
    (parityDet hr e M).coeff 0 = 0 ∧
      evalNoConst val (parityDet hr e M) = parityDet hr e (M.map (evalNoConst val)) := by
  rw [parityDet_eq_sum, parityDet_eq_sum]
  refine ⟨coeff_zero_sum _ _ fun π _ ↦
      (evalNoConst_finNonemptyProd val hr (fun i ↦ M i (π i)) (fun i ↦ hM i (π i))).1, ?_⟩
  rw [evalNoConst_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  exact (evalNoConst_finNonemptyProd val hr (fun i ↦ M i (π i)) (fun i ↦ hM i (π i))).2

/-! ### Casting `MvPolynomial _ ℕ` to `MvPolynomial _ ℤ` and equation (5.1) -/

private theorem natCast_finNonemptyProd {σ : Type*} {r : ℕ} (hr : 1 ≤ r)
    (w : Fin r → MvPolynomial σ ℕ) :
    MvPolynomial.map (Nat.castRingHom ℤ) (finNonemptyProd hr w) =
      finNonemptyProd hr (fun i ↦ MvPolynomial.map (Nat.castRingHom ℤ) (w i)) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [finNonemptyProd_one]
    | succ m =>
      simp only [finNonemptyProd_succ_succ, map_mul]
      rw [ih (by omega) (fun i ↦ w i.succ)]

private theorem natCast_parityDet {σ : Type*} {r : ℕ} (hr : 1 ≤ r) (e : ZMod 2)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ ℕ)) :
    MvPolynomial.map (Nat.castRingHom ℤ) (parityDet hr e M) =
      parityDet hr e (M.map (MvPolynomial.map (Nat.castRingHom ℤ))) := by
  rw [parityDet_eq_sum, parityDet_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  exact natCast_finNonemptyProd hr (fun i ↦ M i (π i))

private theorem parity_adjugate_identity_succ_succ {m : ℕ} {R : Type*} [NonUnitalCommSemiring R]
    (A B : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i j : Fin (m + 2)) :
    (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), B i s * A r j *
      parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
        ((A * B).submatrix r.succAbove s.succAbove)) +
      (if i = j then parityDet (by omega) 1 (A * B) else 0) =
    (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), B i s * A r j *
      parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
        ((A * B).submatrix r.succAbove s.succAbove)) +
      (if i = j then parityDet (by omega) 0 (A * B) else 0) := by
  let σ := Bool × Fin (m + 2) × Fin (m + 2)
  let φ : MvPolynomial σ ℕ →+* MvPolynomial σ ℤ := MvPolynomial.map (Nat.castRingHom ℤ)
  let An : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℕ) :=
    fun r c ↦ MvPolynomial.X (false, r, c)
  let Bn : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℕ) :=
    fun r c ↦ MvPolynomial.X (true, r, c)
  let Cn : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℕ) := An * Bn
  let Az : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ) :=
    fun r c ↦ MvPolynomial.X (false, r, c)
  let Bz : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ) :=
    fun r c ↦ MvPolynomial.X (true, r, c)
  let Cz : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ) := Az * Bz
  have hAnφ : An.map φ = Az := by
    refine Matrix.ext fun r c ↦ ?_
    exact MvPolynomial.map_X _ _
  have hBnφ : Bn.map φ = Bz := by
    refine Matrix.ext fun r c ↦ ?_
    exact MvPolynomial.map_X _ _
  have hCnφ : Cn.map φ = Cz := by
    refine Matrix.ext fun r c ↦ ?_
    simp only [Cn, Cz, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [An, Bn, Az, Bz, φ]
  let lhsN : MvPolynomial σ ℕ :=
    (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bn i s * An r j *
      parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
        (Cn.submatrix r.succAbove s.succAbove)) +
      (if i = j then parityDet (by omega) 1 Cn else 0)
  let rhsN : MvPolynomial σ ℕ :=
    (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bn i s * An r j *
      parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
        (Cn.submatrix r.succAbove s.succAbove)) +
      (if i = j then parityDet (by omega) 0 Cn else 0)
  have hφ_eq : φ lhsN = φ rhsN := by
    have hlhsZ : φ lhsN =
        (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
          parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
            (Cz.submatrix r.succAbove s.succAbove)) +
          (if i = j then parityDet (by omega) 1 Cz else 0) := by
      dsimp only [lhsN]
      rw [map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, map_mul, natCast_parityDet]
        have hBn_is : φ (Bn i s) = Bz i s := congrFun (congrFun hBnφ i) s
        have hAn_rj : φ (An r j) = Az r j := congrFun (congrFun hAnφ r) j
        have hsub : (Cn.submatrix r.succAbove s.succAbove).map φ =
            Cz.submatrix r.succAbove s.succAbove := by
          refine Matrix.ext fun a b ↦ ?_
          exact congrFun (congrFun hCnφ (r.succAbove a)) (s.succAbove b)
        rw [hBn_is, hAn_rj, hsub]
      · split_ifs with hij
        · rw [natCast_parityDet, hCnφ]
        · exact map_zero φ
    have hrhsZ : φ rhsN =
        (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
          parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
            (Cz.submatrix r.succAbove s.succAbove)) +
          (if i = j then parityDet (by omega) 0 Cz else 0) := by
      dsimp only [rhsN]
      rw [map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, map_mul, natCast_parityDet]
        have hBn_is : φ (Bn i s) = Bz i s := congrFun (congrFun hBnφ i) s
        have hAn_rj : φ (An r j) = Az r j := congrFun (congrFun hAnφ r) j
        have hsub : (Cn.submatrix r.succAbove s.succAbove).map φ =
            Cz.submatrix r.succAbove s.succAbove := by
          refine Matrix.ext fun a b ↦ ?_
          exact congrFun (congrFun hCnφ (r.succAbove a)) (s.succAbove b)
        rw [hBn_is, hAn_rj, hsub]
      · split_ifs with hij
        · rw [natCast_parityDet, hCnφ]
        · exact map_zero φ
    rw [hlhsZ, hrhsZ, ← sub_eq_zero]
    have hdiff :
        ((∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
          parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
            (Cz.submatrix r.succAbove s.succAbove)) +
          (if i = j then parityDet (by omega) 1 Cz else 0)) -
        ((∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
          parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
            (Cz.submatrix r.succAbove s.succAbove)) +
          (if i = j then parityDet (by omega) 0 Cz else 0)) =
        (Bz * Cz.adjugate * Az) i j -
          (Cz.det • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ))) i j := by
      have hsum :
          (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
            parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
              (Cz.submatrix r.succAbove s.succAbove)) -
          (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
            parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
              (Cz.submatrix r.succAbove s.succAbove)) =
          (Bz * Cz.adjugate * Az) i j := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← adjugate_eq_parityDet_sub Cz]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      have hdiag :
          (if i = j then parityDet (by omega) 1 Cz else 0) -
          (if i = j then parityDet (by omega) 0 Cz else 0) =
          -((Cz.det • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ))) i j) := by
        rw [det_eq_parityDet_sub Cz]
        split_ifs with hij
        · subst hij
          simp
        · simp [hij]
      calc
        ((∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
          parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
            (Cz.submatrix r.succAbove s.succAbove)) +
          (if i = j then parityDet (by omega) 1 Cz else 0)) -
        ((∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
          parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
            (Cz.submatrix r.succAbove s.succAbove)) +
          (if i = j then parityDet (by omega) 0 Cz else 0))
            = ((∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
                parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
                  (Cz.submatrix r.succAbove s.succAbove)) -
               (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), Bz i s * Az r j *
                parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
                  (Cz.submatrix r.succAbove s.succAbove))) +
              ((if i = j then parityDet (by omega) 1 Cz else 0) -
               (if i = j then parityDet (by omega) 0 Cz else 0)) := by ring
        _ = (Bz * Cz.adjugate * Az) i j -
              (Cz.det • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ))) i j := by
            rw [hsum, hdiag, sub_eq_add_neg]
    rw [hdiff]
    have hmat := congrFun (congrFun (mul_adjugate_mul_eq_det_smul Az Bz) i) j
    exact sub_eq_zero.mpr hmat
  have hN_eq : lhsN = rhsN :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective hφ_eq
  let val : σ → R := fun x ↦ match x with
    | (false, r, c) => A r c
    | (true, r, c) => B r c
  have hCn_coeff : ∀ r c, (Cn r c).coeff 0 = 0 := by
    intro r c
    refine coeff_zero_sum _ _ fun k _ ↦ ?_
    exact coeff_zero_mul (coeff_zero_X _)
  have hCn_eval : Cn.map (evalNoConst val) = A * B := by
    refine Matrix.ext fun r c ↦ ?_
    simp only [Cn, Matrix.map_apply, Matrix.mul_apply]
    rw [evalNoConst_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalNoConst_mul val (coeff_zero_X _) (coeff_zero_X _), evalNoConst_X, evalNoConst_X]
  have hlhs_eval : evalNoConst val lhsN =
      (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), B i s * A r j *
        parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
          ((A * B).submatrix r.succAbove s.succAbove)) +
        (if i = j then parityDet (by omega) 1 (A * B) else 0) := by
    dsimp only [lhsN]
    rw [evalNoConst_add, evalNoConst_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [evalNoConst_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      obtain ⟨hc_det, he_det⟩ := evalNoConst_parityDet val (by omega)
        ((r.val + s.val : ℕ) : ZMod 2) (Cn.submatrix r.succAbove s.succAbove)
        (fun a b ↦ hCn_coeff (r.succAbove a) (s.succAbove b))
      rw [evalNoConst_mul val (coeff_zero_mul (coeff_zero_X _)) hc_det,
        evalNoConst_mul val (coeff_zero_X _) (coeff_zero_X _),
        evalNoConst_X, evalNoConst_X, he_det]
      have hsub : (Cn.submatrix r.succAbove s.succAbove).map (evalNoConst val) =
          (A * B).submatrix r.succAbove s.succAbove := by
        refine Matrix.ext fun a b ↦ ?_
        exact congrFun (congrFun hCn_eval (r.succAbove a)) (s.succAbove b)
      rw [hsub]
    · split_ifs with hij
      · exact (evalNoConst_parityDet val (by omega) 1 Cn hCn_coeff).2.trans (by rw [hCn_eval])
      · exact evalNoConst_zero val
  have hrhs_eval : evalNoConst val rhsN =
      (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), B i s * A r j *
        parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
          ((A * B).submatrix r.succAbove s.succAbove)) +
        (if i = j then parityDet (by omega) 0 (A * B) else 0) := by
    dsimp only [rhsN]
    rw [evalNoConst_add, evalNoConst_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [evalNoConst_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      obtain ⟨hc_det, he_det⟩ := evalNoConst_parityDet val (by omega)
        ((r.val + s.val + 1 : ℕ) : ZMod 2) (Cn.submatrix r.succAbove s.succAbove)
        (fun a b ↦ hCn_coeff (r.succAbove a) (s.succAbove b))
      rw [evalNoConst_mul val (coeff_zero_mul (coeff_zero_X _)) hc_det,
        evalNoConst_mul val (coeff_zero_X _) (coeff_zero_X _),
        evalNoConst_X, evalNoConst_X, he_det]
      have hsub : (Cn.submatrix r.succAbove s.succAbove).map (evalNoConst val) =
          (A * B).submatrix r.succAbove s.succAbove := by
        refine Matrix.ext fun a b ↦ ?_
        exact congrFun (congrFun hCn_eval (r.succAbove a)) (s.succAbove b)
      rw [hsub]
    · split_ifs with hij
      · exact (evalNoConst_parityDet val (by omega) 0 Cn hCn_coeff).2.trans (by rw [hCn_eval])
      · exact evalNoConst_zero val
  rw [← hlhs_eval, ← hrhs_eval, hN_eq]

/-- **Parity-split adjugate identity (equation 5.1)**: For any `2 ≤ n` and matrices `A, B` over
a non-unital commutative semiring `R`, setting `C = A * B` gives
`∑ r, ∑ s, B i s * A r j * Δ_{r + s}(C^{(r|s)}) + δ_{ij} Δ_1(C) =
 ∑ r, ∑ s, B i s * A r j * Δ_{r + s + 1}(C^{(r|s)}) + δ_{ij} Δ_0(C)`. -/
theorem parity_adjugate_identity {n : ℕ} (hn : 2 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (∑ r : Fin n, ∑ s : Fin n, B i s * A r j *
      parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
        (deleteRowCol hn (A * B) r s)) +
      (if i = j then parityDet (by omega) 1 (A * B) else 0) =
    (∑ r : Fin n, ∑ s : Fin n, B i s * A r j *
      parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
        (deleteRowCol hn (A * B) r s)) +
      (if i = j then parityDet (by omega) 0 (A * B) else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact parity_adjugate_identity_succ_succ A B i j

/-! ### Scaled reversal (Lemma 8) -/

/-- Full product `T = ∏_{k=1}^n t_k` of all diagonal entries `t : Fin n → R`, defined for `2 ≤ n`
without requiring a multiplicative identity. -/
def fullDiagProd {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Mul R] (t : Fin n → R) : R :=
  finNonemptyProd (by omega) t

/-- Leave-one-out product `T_s = ∏_{k ≠ s} t_k` of the entries of `t : Fin n → R` omitting index
`s`, defined for `2 ≤ n` without requiring a multiplicative identity. -/
def omitDiagProd {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Mul R] (t : Fin n → R) (s : Fin n) : R :=
  finNonemptyProd (by omega)
    (fun k : Fin (n - 1) ↦ t (((s.cast (by omega)).succAbove k).cast (by omega)))

@[simp]
theorem omitDiagProd_succ_succ {m : ℕ} {R : Type*} [Mul R] (t : Fin (m + 2) → R)
    (s : Fin (m + 2)) :
    omitDiagProd (by omega) t s =
      finNonemptyProd (by omega) (fun k : Fin (m + 1) ↦ t (s.succAbove k)) := rfl

/-- The scaled reversal matrix `Y` with entries `Y_{i, s} = B_{i, s} * T_s`, where
`T_s = ∏_{k ≠ s} t_k`. -/
def scaledReversalMatrix {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Mul R]
    (B : Matrix (Fin n) (Fin n) R) (t : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i s ↦ B i s * omitDiagProd hn t s

@[simp]
theorem scaledReversalMatrix_apply {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Mul R]
    (B : Matrix (Fin n) (Fin n) R) (t : Fin n → R) (i s : Fin n) :
    scaledReversalMatrix hn B t i s = B i s * omitDiagProd hn t s := rfl

private theorem finNonemptyProd_eq_zero_of_exists_zero {R : Type*} [NonUnitalCommSemiring R]
    {r : ℕ} (hr : 1 ≤ r) (w : Fin r → R) {k₀ : Fin r} (hk₀ : w k₀ = 0) :
    finNonemptyProd hr w = 0 := by
  apply WithOne.coe_inj.mp
  rw [coe_finNonemptyProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hk₀]
  generalize (∏ i ∈ Finset.univ.erase k₀, (w i : WithOne R)) = q
  cases q with
  | one => simp
  | coe a => rw [← WithOne.coe_mul, zero_mul]

private theorem parityDet_diagonal_zero {R : Type*} [NonUnitalCommSemiring R]
    {r : ℕ} (hr : 1 ≤ r) (t : Fin r → R) :
    parityDet hr 0 (Matrix.diagonal t) = finNonemptyProd hr t := by
  rw [parityDet_eq_sum, Finset.sum_eq_single 1]
  · simp [Matrix.diagonal]
  · intro π _ hπ1
    have hne : ∃ k₀, π k₀ ≠ k₀ := by
      by_contra hall
      push Not at hall
      exact hπ1 (Equiv.ext hall)
    rcases hne with ⟨k₀, hk₀⟩
    exact finNonemptyProd_eq_zero_of_exists_zero hr _ (Matrix.diagonal_apply_ne t hk₀.symm)
  · intro hmem
    simp at hmem

private theorem parityDet_diagonal_one {R : Type*} [NonUnitalCommSemiring R]
    {r : ℕ} (hr : 1 ≤ r) (t : Fin r → R) :
    parityDet hr 1 (Matrix.diagonal t) = 0 := by
  rw [parityDet_eq_sum]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  have hπ1 : π ≠ 1 := by
    intro h1
    subst h1
    simp at hπ
  have hne : ∃ k₀, π k₀ ≠ k₀ := by
    by_contra hall
    push Not at hall
    exact hπ1 (Equiv.ext hall)
  rcases hne with ⟨k₀, hk₀⟩
  exact finNonemptyProd_eq_zero_of_exists_zero hr _ (Matrix.diagonal_apply_ne t hk₀.symm)

private theorem parityDet_eq_zero_of_zero_row {R : Type*} [NonUnitalCommSemiring R]
    {r : ℕ} (hr : 1 ≤ r) (e : ZMod 2) (M : Matrix (Fin r) (Fin r) R)
    (a₀ : Fin r) (ha₀ : ∀ b, M a₀ b = 0) :
    parityDet hr e M = 0 := by
  rw [parityDet_eq_sum]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  exact finNonemptyProd_eq_zero_of_exists_zero hr _ (ha₀ (π a₀))

private theorem submatrix_diagonal_eq {R : Type*} [Zero R] {m : ℕ} (t : Fin (m + 2) → R)
    (s : Fin (m + 2)) :
    (Matrix.diagonal t).submatrix s.succAbove s.succAbove =
      Matrix.diagonal (fun k : Fin (m + 1) ↦ t (s.succAbove k)) := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hsab : s.succAbove a ≠ s.succAbove b := fun h ↦ hab (Fin.succAbove_right_injective h)
    simp [hab, hsab]

private theorem parityDet_submatrix_diagonal_ne {R : Type*} [NonUnitalCommSemiring R]
    {m : ℕ} (e : ZMod 2) (t : Fin (m + 2) → R) {r s : Fin (m + 2)} (hrs : r ≠ s) :
    parityDet (by omega) e ((Matrix.diagonal t).submatrix r.succAbove s.succAbove) = 0 := by
  obtain ⟨a₀, ha₀⟩ := Fin.exists_succAbove_eq (Ne.symm hrs)
  refine parityDet_eq_zero_of_zero_row (by omega) e _ a₀ fun b ↦ ?_
  simp only [Matrix.submatrix_apply, ha₀]
  exact Matrix.diagonal_apply_ne t (Ne.symm (Fin.succAbove_ne s b))

/-- **Lemma 8 (Scaled reversal)**: For `2 ≤ n` and matrices `A, B : Matrix (Fin n) (Fin n) R` over
a non-unital commutative semiring `R` satisfying `A * B = Matrix.diagonal t`, the scaled reversal
matrix `Y` with entries `Y_{i, s} = B_{i, s} * ∏_{k ≠ s} t_k` satisfies
`Y * A = Matrix.diagonal (fun _ ↦ ∏_k t_k)`. -/
theorem scaled_reversal {n : ℕ} (hn : 2 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A B : Matrix (Fin n) (Fin n) R) (t : Fin n → R)
    (hAB : A * B = Matrix.diagonal t) :
    scaledReversalMatrix hn B t * A = Matrix.diagonal (fun _ ↦ fullDiagProd hn t) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine Matrix.ext fun i j ↦ ?_
  have hid := parity_adjugate_identity_succ_succ A B i j
  rw [hAB] at hid
  have hlhs :
      (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), B i s * A r j *
        parityDet (by omega) ((r.val + s.val : ℕ) : ZMod 2)
          ((Matrix.diagonal t).submatrix r.succAbove s.succAbove)) +
        (if i = j then parityDet (by omega) 1 (Matrix.diagonal t) else 0) =
      (scaledReversalMatrix (by omega) B t * A) i j := by
    rw [parityDet_diagonal_one, ite_self, add_zero, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · have hp : ((r.val + r.val : ℕ) : ZMod 2) = 0 := by
        rw [Nat.cast_add]
        exact CharTwo.add_self_eq_zero _
      rw [hp, submatrix_diagonal_eq, parityDet_diagonal_zero]
      simp only [scaledReversalMatrix_apply, omitDiagProd_succ_succ]
      exact mul_right_comm (B i r) (A r j) (finNonemptyProd (by omega) fun k ↦ t (r.succAbove k))
    · intro s _ hsr
      rw [parityDet_submatrix_diagonal_ne _ _ (Ne.symm hsr), mul_zero]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  have hrhs :
      (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), B i s * A r j *
        parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
          ((Matrix.diagonal t).submatrix r.succAbove s.succAbove)) +
        (if i = j then parityDet (by omega) 0 (Matrix.diagonal t) else 0) =
      Matrix.diagonal (fun _ ↦ fullDiagProd (by omega) t) i j := by
    have hsum0 :
        (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), B i s * A r j *
          parityDet (by omega) ((r.val + s.val + 1 : ℕ) : ZMod 2)
            ((Matrix.diagonal t).submatrix r.succAbove s.succAbove)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hrs : r = s
      · subst hrs
        have hp : ((r.val + r.val + 1 : ℕ) : ZMod 2) = 1 := by
          rw [Nat.cast_add, Nat.cast_add, CharTwo.add_self_eq_zero, zero_add, Nat.cast_one]
        rw [hp, submatrix_diagonal_eq, parityDet_diagonal_one, mul_zero]
      · rw [parityDet_submatrix_diagonal_ne _ _ hrs, mul_zero]
    rw [hsum0, zero_add, parityDet_diagonal_zero]
    simp [Matrix.diagonal_apply, fullDiagProd]
  rw [← hlhs, ← hrhs, hid]

end Papers.arxiv_2608_16205
