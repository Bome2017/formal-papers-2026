module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2609_40291.FriedrichsCriterion
public import Papers.arxiv_2609_40291.WordAlgebra

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution Logarithm, Primitive Projector, and Group-Like Elements

This module formalizes the Hopf-algebraic properties of the convolution logarithm `convLogId`
(the first Eulerian projector on the word bialgebra `FreeAlgebra R A`) and its reduction to the
ordinary power-series logarithm on group-like elements from Appendix `sec:Dyson-Magnus-Eulerian`
of `arXiv:2609.40291v1`, under standard Lean axioms:

- Commutation of homogeneous word projections `wordHomog` with `reducedId`, `reducedConvPow`, and
  `convLogId`.
- Primitivity `isPrimitive_convLogId`, Lie-span membership `convLogId_mem_lieSpan`, fixed-point
  identity on primitive and Lie elements (`convLogId_of_isPrimitive`, `convLogId_of_mem_lieSpan`),
  and idempotence `convLogId_idem`.
- Bialgebra naturality of `shuffleCoprod`, `wordEpsilon`, `reducedConvPow`, and `convLogId` along
  free-algebra lifts sending letters to primitive elements with zero constant term.
- Exact and degree-truncated group-like predicates `IsGroupLike` and `IsGroupLikeUpTo`, reduction
  of `reducedConvPow` and `convLogId` on truncated group-like elements to `(G - 1)^r` and the
  ordinary truncated logarithm, primitivity and Lie-span membership of homogeneous components, and
  non-vacuity via the truncated exponential `truncExp` instantiated on `[ι 0, ι 1]` in
  `FreeAlgebra ℝ (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2609.40291».wordHomog_reducedId`,
  `Papers.«arxiv-2609.40291».wordHomog_reducedConvPow`,
  `Papers.«arxiv-2609.40291».wordHomog_convLogId`.
- `Papers.«arxiv-2609.40291».isPrimitive_convLogId`,
  `Papers.«arxiv-2609.40291».wordEpsilon_convLogId`,
  `Papers.«arxiv-2609.40291».convLogId_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».convLogId_of_isPrimitive`,
  `Papers.«arxiv-2609.40291».convLogId_of_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».convLogId_idem`.
- `Papers.«arxiv-2609.40291».shuffleCoprod_lift_of_isPrimitive`,
  `Papers.«arxiv-2609.40291».wordEpsilon_lift_of_eq_zero`,
  `Papers.«arxiv-2609.40291».reducedConvPow_lift_of_isPrimitive`,
  `Papers.«arxiv-2609.40291».convLogId_lift_of_isPrimitive`.
- `Papers.«arxiv-2609.40291».IsGroupLike`, `Papers.«arxiv-2609.40291».IsGroupLikeUpTo`,
  `Papers.«arxiv-2609.40291».reducedConvPow_groupLikeUpTo`,
  `Papers.«arxiv-2609.40291».convLogId_groupLikeUpTo`,
  `Papers.«arxiv-2609.40291».isPrimitive_wordHomog_convLogId_of_isGroupLikeUpTo`,
  `Papers.«arxiv-2609.40291».truncExp`, `Papers.«arxiv-2609.40291».isGroupLikeUpTo_truncExp`,
  `Papers.«arxiv-2609.40291».wordHomog_convLogId_truncExp`,
  `Papers.«arxiv-2609.40291».convLogId_truncExp_commutator_fin2`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `sec:Dyson-Magnus-Eulerian` (Appendix E.1, group-like elements,
  convolution logarithm, and Dyson-to-Magnus primitive reduction).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open TensorProduct
open scoped TensorProduct BigOperators Papers.arxiv_2609_40291

/-! ### Grading commutation of `reducedId`, `reducedConvPow`, and `convLogId` -/

private lemma wordHomog_convUnit {R A : Type*} [CommRing R] (n : ℕ) (X : FreeAlgebra R A) :
    wordHomog R n (convUnit R A X) = convUnit R A (wordHomog R n X) := by
  classical
  rw [eq_sum_wordBasis R X, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [convUnit_apply, wordEpsilon_wordBasis, wordHomog_wordBasis]
  by_cases hw1 : w = 1
  · subst hw1
    simp only [↓reduceIte, map_one, wordHomog_one, FreeMonoid.toList_one, List.length_nil]
    by_cases hn : 0 = n
    · subst hn; simp [wordBasis_one]
    · have hn' : n ≠ 0 := Ne.symm hn
      simp [hn, hn']
  · simp only [hw1, ↓reduceIte, map_zero]
    by_cases hlen : w.toList.length = n
    · simp [hlen, hw1]
    · simp [hlen]

/-- Homogeneous word projection commutes with the reduced identity operator `reducedId`. -/
theorem wordHomog_reducedId {R A : Type*} [CommRing R] (n : ℕ) (X : FreeAlgebra R A) :
    wordHomog R n (reducedId R A X) = reducedId R A (wordHomog R n X) := by
  have hsub (Y : FreeAlgebra R A) : reducedId R A Y = Y - convUnit R A Y := by
    rw [reducedId_apply, convUnit_apply]
  rw [hsub, map_sub, wordHomog_convUnit, ← hsub]

private lemma wordHomog_convMul_eq {R A : Type*} [CommRing R]
    (f g : FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
    (hf : ∀ m X, wordHomog R m (f X) = f (wordHomog R m X))
    (hg : ∀ m X, wordHomog R m (g X) = g (wordHomog R m X))
    (n : ℕ) (X : FreeAlgebra R A) :
    wordHomog R n (convMul f g X) = ∑ p ∈ Finset.range (n + 1),
      LinearMap.mul' R (FreeAlgebra R A) ((AlgebraTensorModule.map f g)
        ((AlgebraTensorModule.map (wordHomog R p) (wordHomog R (n - p)))
          (shuffleCoprod R A X))) := by
  rw [convMul_apply]
  induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, wordHomog_mul_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hf p u, hg (n - p) v]
  | add T₁ T₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, Finset.sum_add_distrib]

/-- Homogeneous word projection commutes with every convolution power `reducedConvPow`. -/
theorem wordHomog_reducedConvPow {R A : Type*} [CommRing R] (r n : ℕ) (X : FreeAlgebra R A) :
    wordHomog R n (reducedConvPow R A r X) = reducedConvPow R A r (wordHomog R n X) := by
  induction r generalizing n X with
  | zero =>
    rw [reducedConvPow_zero, reducedConvPow_zero, wordHomog_convUnit]
  | succ r ih =>
    rw [reducedConvPow_succ, wordHomog_convMul_eq _ _ (ih ·) wordHomog_reducedId,
      reducedConvPow_succ, convMul_apply, shuffleCoprod_wordHomog, map_sum, map_sum]

/-- Homogeneous word projection commutes with the convolution logarithm `convLogId`. -/
theorem wordHomog_convLogId {R A : Type*} [Field R] [CharZero R] (n : ℕ) (P : FreeAlgebra R A) :
    wordHomog R n (convLogId P) = convLogId (wordHomog R n P) := by
  let M := max (maxWordLen P) (maxWordLen (wordHomog R n P))
  rw [convLogId_eq_sum_of_le P (le_max_left _ _),
    convLogId_eq_sum_of_le (wordHomog R n P) (le_max_right _ _), map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, wordHomog_reducedConvPow]

/-! ### Primitivity, Lie-span membership, and projector property of `convLogId` -/

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 N, f r = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ, add_comm]

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp_rw [← Polynomial.lcoeff_apply, map_sum]

private noncomputable def polyTruncLog {K : Type*} [Ring K] [Algebra ℚ K]
    (M : ℕ) (T : Polynomial K) : Polynomial K :=
  ∑ r ∈ Finset.Icc 1 M, (algebraMap ℚ K (((-1 : ℚ) ^ (r - 1)) / (r : ℚ))) • T ^ r

private lemma derivative_polyTruncLog {K : Type*} [CommRing K] [Algebra ℚ K]
    (M : ℕ) (T : Polynomial K) :
    Polynomial.derivative (polyTruncLog M T) =
      Polynomial.derivative T * ∑ r ∈ Finset.range M, (-T) ^ r := by
  rw [polyTruncLog, map_sum, Finset.mul_sum, sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.derivative_smul, Polynomial.derivative_pow, Nat.add_sub_cancel]
  have hrat : algebraMap ℚ K (((-1 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ))) * ((r + 1 : ℕ) : K) =
      (-1 : K) ^ r := by
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, div_mul_cancel₀ _ (by positivity)]
    simp
  rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, hrat,
    map_pow, map_neg, map_one, neg_eq_neg_one_mul T, mul_pow]
  ring

private lemma poly_geom_neg_sum {K : Type*} [CommRing K] (M : ℕ) (T : Polynomial K) :
    (1 + T) * ∑ r ∈ Finset.range M, (-T) ^ r = 1 - (-T) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma poly_log_add_mul_ideal (N : ℕ) :
    ∃ A B : Polynomial (Polynomial ℚ),
      polyTruncLog (2 * N)
          (Polynomial.C Polynomial.X + Polynomial.X + Polynomial.C Polynomial.X * Polynomial.X) -
        polyTruncLog N (Polynomial.C Polynomial.X) - polyTruncLog N Polynomial.X =
      (Polynomial.C Polynomial.X) ^ (N + 1) * A + Polynomial.X ^ (N + 1) * B := by
  set K := Polynomial ℚ
  set X : Polynomial K := Polynomial.C Polynomial.X
  set Y : Polynomial K := Polynomial.X
  set Z : Polynomial K := X + Y + X * Y
  set P : Polynomial K := polyTruncLog (2 * N) Z - polyTruncLog N X - polyTruncLog N Y
  have hdZ : Polynomial.derivative Z = 1 + X := by
    simp only [Z, X, Y, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X]
    ring
  have hdX : Polynomial.derivative X = 0 := Polynomial.derivative_C
  have hdY : Polynomial.derivative Y = 1 := Polynomial.derivative_X
  have hmul_deriv : (1 + Y) * Polynomial.derivative P =
      (-Y) ^ N - (-Z) ^ (2 * N) := by
    simp only [P, Polynomial.derivative_sub, derivative_polyTruncLog, hdZ, hdX, hdY,
      zero_mul, sub_zero, one_mul]
    have h1Z : (1 + Y) * (1 + X) = 1 + Z := by simp only [Z]; ring
    rw [mul_sub, ← mul_assoc, h1Z, poly_geom_neg_sum (2 * N) Z, poly_geom_neg_sum N Y]
    ring
  have hdvd_mul : ∀ k < N, (Polynomial.X : K) ^ (N + 1) ∣
      ((1 + Y) * Polynomial.derivative P).coeff k := by
    intro k hk
    rw [hmul_deriv, Polynomial.coeff_sub]
    have hkY : ((-Y) ^ N).coeff k = 0 := by
      have hnegY : (-Y) ^ N = Polynomial.C ((-1 : K) ^ N) * Polynomial.X ^ N := by
        rw [map_pow, map_neg, map_one, neg_eq_neg_one_mul Y, mul_pow]
      rw [hnegY, Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun _ ↦ by omega
    have hkZ : (Polynomial.X : K) ^ (N + 1) ∣ ((-Z) ^ (2 * N)).coeff k := by
      have hZeq : (-Z) ^ (2 * N) = ((-(1 + X)) * Y + (-X)) ^ (2 * N) := by
        simp only [Z]; ring
      rw [hZeq, add_pow, poly_finset_sum_coeff]
      refine Finset.dvd_sum fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      let cm : K :=
        (-(1 + Polynomial.X)) ^ m * (-Polynomial.X) ^ (2 * N - m) * ((2 * N).choose m : K)
      have hcm : (-(1 + X) * Y) ^ m * (-X) ^ (2 * N - m) * ((2 * N).choose m : Polynomial K) =
          Polynomial.C cm * Polynomial.X ^ m := by
        rw [mul_pow]
        simp only [cm, X, Y, map_mul, map_pow, map_neg, map_add, map_one, map_natCast]
        ring
      rw [hcm, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hkm
      · have hexp : N + 1 ≤ 2 * N - m := by omega
        have hdvdX : (Polynomial.X : K) ^ (N + 1) ∣ (-Polynomial.X) ^ (2 * N - m) := by
          rw [neg_eq_neg_one_mul, mul_pow]
          exact dvd_mul_of_dvd_right (pow_dvd_pow _ hexp) _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvdX _) _
      · exact dvd_zero _
    rw [hkY, zero_sub]
    exact dvd_neg.mpr hkZ
  have hdvd_deriv : ∀ k < N, (Polynomial.X : K) ^ (N + 1) ∣
      (Polynomial.derivative P).coeff k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hdvd_mul 0 hk
      rwa [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero] at h0
    | succ k ih =>
      intro hk
      have hsucc := hdvd_mul (k + 1) hk
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul] at hsucc
      exact (dvd_add_left (ih (Nat.lt_of_succ_lt hk))).mp hsucc
  have hdvd_P : ∀ m ≤ N, (Polynomial.X : K) ^ (N + 1) ∣ P.coeff m := by
    intro m hm
    rcases m with _ | k
    · have h0 : P.coeff 0 =
          ∑ r ∈ Finset.Icc (N + 1) (2 * N),
            algebraMap ℚ K (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) * Polynomial.X ^ r := by
        simp only [P, polyTruncLog, Polynomial.coeff_sub, poly_finset_sum_coeff,
          AddMonoidAlgebra.coeff_smul_apply]
        have hZ0 : ∀ r : ℕ, (Z ^ r).coeff 0 = Polynomial.X ^ r := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ, Polynomial.mul_coeff_zero, ihr]
            have hZ0' : Z.coeff 0 = Polynomial.X := by simp [Z, X, Y]
            rw [hZ0', ← pow_succ]
        simp_rw [X, ← Polynomial.C_pow, Polynomial.coeff_C_zero, hZ0, Y, Polynomial.coeff_X_pow,
          smul_eq_mul]
        have hsumY : ∑ r ∈ Finset.Icc 1 N,
            algebraMap ℚ K (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) *
              (if (0 : ℕ) = r then (1 : K) else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          rw [ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
        rw [hsumY, sub_zero]
        have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (2 * N) := Finset.Icc_subset_Icc_right (by omega)
        rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
        have hsdiff : Finset.Icc 1 (2 * N) \ Finset.Icc 1 N = Finset.Icc (N + 1) (2 * N) := by
          ext r; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
        rw [hsdiff]
      rw [h0]
      refine Finset.dvd_sum fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hr.1) _
    · have hk := hdvd_deriv k (Nat.lt_of_succ_le hm)
      rw [Polynomial.coeff_derivative] at hk
      have hcast : ((k : K) + 1) = algebraMap ℚ K ((k + 1 : ℕ) : ℚ) := by simp
      rw [hcast] at hk
      have hinv : P.coeff (k + 1) =
          algebraMap ℚ K (((k + 1 : ℕ) : ℚ)⁻¹) *
            (P.coeff (k + 1) * algebraMap ℚ K ((k + 1 : ℕ) : ℚ)) := by
        rw [mul_comm (P.coeff (k + 1)), ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (by positivity), map_one, one_mul]
      rw [hinv]
      exact dvd_mul_of_dvd_right hk _
  have hsplit := Polynomial.as_sum_range' P (max (P.natDegree + 1) (N + 1)) (by omega)
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at hsplit
  have hpart : Finset.range (max (P.natDegree + 1) (N + 1)) =
      Finset.range (N + 1) ∪ Finset.Ico (N + 1) (max (P.natDegree + 1) (N + 1)) := by
    ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N + 1))
      (Finset.Ico (N + 1) (max (P.natDegree + 1) (N + 1))) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  rw [hpart, Finset.sum_union hdisj] at hsplit
  choose Q hQ using fun m (hm : m ∈ Finset.range (N + 1)) ↦
    hdvd_P m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  refine ⟨∑ m ∈ (Finset.range (N + 1)).attach, Polynomial.C (Q m.1 m.2) * Y ^ m.1,
    ∑ m ∈ Finset.Ico (N + 1) (max (P.natDegree + 1) (N + 1)),
      Polynomial.C (P.coeff m) * Y ^ (m - (N + 1)), ?_⟩
  conv_lhs => rw [hsplit]
  congr 1
  · rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (N + 1))]
    refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
    rw [hQ m hm, Polynomial.C_mul, Polynomial.C_pow]
    dsimp only [X, Y]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hexp : N + 1 + (m - (N + 1)) = m := Nat.add_sub_of_le hm.1
    dsimp only [Y]
    symm
    rw [mul_left_comm, ← pow_add, hexp]

private structure ConvEnd (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] where
  toLinearMap : FreeAlgebra R A →ₗ[R] B

private lemma ConvEnd.ext {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {f g : ConvEnd R A B} (h : ∀ X, f.toLinearMap X = g.toLinearMap X) : f = g := by
  cases f; cases g; congr 1; ext1 X; exact h X

private lemma convHomMul_zero_left {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f : FreeAlgebra R A →ₗ[R] B) : convHomMul 0 f = 0 := by
  ext1 X
  rw [convHomMul_apply, LinearMap.zero_apply]
  induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

private lemma convHomMul_zero_right {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f : FreeAlgebra R A →ₗ[R] B) : convHomMul f 0 = 0 := by
  ext1 X
  rw [convHomMul_apply, LinearMap.zero_apply]
  induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

private lemma convHomMul_add_left {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f₁ f₂ g : FreeAlgebra R A →ₗ[R] B) :
    convHomMul (f₁ + f₂) g = convHomMul f₁ g + convHomMul f₂ g := by
  ext1 X
  simp only [convHomMul_apply, LinearMap.add_apply]
  induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
  | tmul u v => simp [add_mul]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel

private lemma convHomMul_add_right {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g₁ g₂ : FreeAlgebra R A →ₗ[R] B) :
    convHomMul f (g₁ + g₂) = convHomMul f g₁ + convHomMul f g₂ := by
  ext1 X
  simp only [convHomMul_apply, LinearMap.add_apply]
  induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
  | tmul u v => simp [mul_add]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel

private lemma convHomMul_smul_left {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (c : R) (f g : FreeAlgebra R A →ₗ[R] B) :
    convHomMul (c • f) g = c • convHomMul f g := by
  ext1 X
  simp only [convHomMul_apply, LinearMap.smul_apply]
  induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]

private lemma convHomMul_smul_right {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (c : R) (f g : FreeAlgebra R A →ₗ[R] B) :
    convHomMul f (c • g) = c • convHomMul f g := by
  ext1 X
  simp only [convHomMul_apply, LinearMap.smul_apply]
  induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]

private instance instZeroConvEnd (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    Zero (ConvEnd R A B) := ⟨⟨0⟩⟩

private noncomputable instance instOneConvEnd (R A B : Type*)
    [CommRing R] [Ring B] [Algebra R B] : One (ConvEnd R A B) := ⟨⟨convHomUnit R A B⟩⟩

private instance instAddConvEnd (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    Add (ConvEnd R A B) := ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap⟩⟩

private instance instNegConvEnd (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    Neg (ConvEnd R A B) := ⟨fun f ↦ ⟨-f.toLinearMap⟩⟩

private instance instSubConvEnd (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    Sub (ConvEnd R A B) := ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap⟩⟩

private noncomputable instance instMulConvEnd (R A B : Type*)
    [CommRing R] [Ring B] [Algebra R B] : Mul (ConvEnd R A B) :=
  ⟨fun f g ↦ ⟨convHomMul f.toLinearMap g.toLinearMap⟩⟩

private instance instSMulNatConvEnd (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    SMul ℕ (ConvEnd R A B) := ⟨fun n f ↦ ⟨n • f.toLinearMap⟩⟩

private instance instSMulIntConvEnd (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    SMul ℤ (ConvEnd R A B) := ⟨fun n f ↦ ⟨n • f.toLinearMap⟩⟩

private noncomputable instance instAddCommGroupConvEnd (R A B : Type*)
    [CommRing R] [Ring B] [Algebra R B] : AddCommGroup (ConvEnd R A B) :=
  Function.Injective.addCommGroup ConvEnd.toLinearMap
    (fun _ _ h ↦ ConvEnd.ext (LinearMap.congr_fun h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance instRingConvEnd (R A B : Type*)
    [CommRing R] [Ring B] [Algebra R B] : Ring (ConvEnd R A B) where
  __ := instAddCommGroupConvEnd R A B
  __ := instOneConvEnd R A B
  __ := instMulConvEnd R A B
  mul_assoc f g h := ConvEnd.ext <| LinearMap.congr_fun (convHomMul_assoc _ _ _)
  one_mul f := ConvEnd.ext <| LinearMap.congr_fun (convHomMul_counit_left _)
  mul_one f := ConvEnd.ext <| LinearMap.congr_fun (convHomMul_counit_right _)
  zero_mul f := ConvEnd.ext <| LinearMap.congr_fun (convHomMul_zero_left _)
  mul_zero f := ConvEnd.ext <| LinearMap.congr_fun (convHomMul_zero_right _)
  left_distrib f g h := ConvEnd.ext <| LinearMap.congr_fun (convHomMul_add_right _ _ _)
  right_distrib f g h := ConvEnd.ext <| LinearMap.congr_fun (convHomMul_add_left _ _ _)

private lemma ConvEnd.zero_toLinearMap {R A B : Type*} [CommRing R] [Ring B] [Algebra R B] :
    (0 : ConvEnd R A B).toLinearMap = 0 := by rfl

private lemma ConvEnd.one_toLinearMap {R A B : Type*} [CommRing R] [Ring B] [Algebra R B] :
    (1 : ConvEnd R A B).toLinearMap = convHomUnit R A B := by rfl

private lemma ConvEnd.add_toLinearMap {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g : ConvEnd R A B) : (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by rfl

private lemma ConvEnd.sub_toLinearMap {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g : ConvEnd R A B) : (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by rfl

private lemma ConvEnd.mul_toLinearMap {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g : ConvEnd R A B) : (f * g).toLinearMap = convHomMul f.toLinearMap g.toLinearMap := by rfl

private noncomputable instance instAlgebraRatConvEnd (R A B : Type*)
    [Field R] [CharZero R] [Ring B] [Algebra R B] : Algebra ℚ (ConvEnd R A B) :=
  RingHom.toAlgebra'
    { toFun := fun q ↦ ⟨algebraMap ℚ R q • convHomUnit R A B⟩
      map_one' := ConvEnd.ext fun _ ↦ by
        rw [ConvEnd.one_toLinearMap]; simp
      map_mul' := fun q₁ q₂ ↦ ConvEnd.ext fun X ↦ by
        change algebraMap ℚ R (q₁ * q₂) • convHomUnit R A B X =
          convHomMul (algebraMap ℚ R q₁ • convHomUnit R A B)
            (algebraMap ℚ R q₂ • convHomUnit R A B) X
        rw [convHomMul_smul_left, convHomMul_smul_right, convHomMul_counit_left, smul_smul,
          map_mul]
        rfl
      map_zero' := ConvEnd.ext fun _ ↦ by
        rw [ConvEnd.zero_toLinearMap]; simp
      map_add' := fun q₁ q₂ ↦ ConvEnd.ext fun X ↦ by
        change algebraMap ℚ R (q₁ + q₂) • convHomUnit R A B X =
          (algebraMap ℚ R q₁ • convHomUnit R A B + algebraMap ℚ R q₂ • convHomUnit R A B) X
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, add_smul] }
    fun q f ↦ ConvEnd.ext fun X ↦ by
      change convHomMul (algebraMap ℚ R q • convHomUnit R A B) f.toLinearMap X =
        convHomMul f.toLinearMap (algebraMap ℚ R q • convHomUnit R A B) X
      rw [convHomMul_smul_left, convHomMul_smul_right, convHomMul_counit_left,
        convHomMul_counit_right]

private lemma ConvEnd.algebraMap_rat_toLinearMap {R A B : Type*}
    [Field R] [CharZero R] [Ring B] [Algebra R B] (q : ℚ) :
    (algebraMap ℚ (ConvEnd R A B) q).toLinearMap = algebraMap ℚ R q • convHomUnit R A B := by
  rfl

/-- Over a field of characteristic zero, `convLogId P` is primitive for every element
`P : FreeAlgebra R A`. -/
theorem isPrimitive_convLogId {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    IsPrimitive (convLogId P) := by
  rw [isPrimitive_iff]
  let B := FreeAlgebra R A ⊗[R] FreeAlgebra R A
  let i₁ : FreeAlgebra R A →ₐ[R] B := Algebra.TensorProduct.includeLeft
  let i₂ : FreeAlgebra R A →ₐ[R] B := Algebra.TensorProduct.includeRight
  let Δ : FreeAlgebra R A →ₐ[R] B := shuffleCoprod R A
  let I₁ : ConvEnd R A B := ⟨i₁.toLinearMap⟩
  let I₂ : ConvEnd R A B := ⟨i₂.toLinearMap⟩
  let D : ConvEnd R A B := ⟨Δ.toLinearMap⟩
  let J₁ : ConvEnd R A B := I₁ - 1
  let J₂ : ConvEnd R A B := I₂ - 1
  have hD_eq : D = I₁ * I₂ ∧ D = I₂ * I₁ := by
    have h12 : I₁ * I₂ = D := ConvEnd.ext fun X ↦ by
      change convHomMul i₁.toLinearMap i₂.toLinearMap X = Δ X
      rw [convHomMul_apply]
      induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
      | tmul u v =>
        dsimp only [B, i₁, i₂]
        simp
      | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    have h21 : I₂ * I₁ = D := ConvEnd.ext fun X ↦ by
      change convHomMul i₂.toLinearMap i₁.toLinearMap X = Δ X
      rw [convHomMul_apply]
      conv_rhs => rw [← shuffleCoprod_cocomm R A X]
      induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
      | tmul u v =>
        dsimp only [B, i₁, i₂]
        simp
      | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    exact ⟨h12.symm, h21.symm⟩
  have hcomm : Commute J₁ J₂ := by
    have hI : Commute I₁ I₂ := hD_eq.1.symm.trans hD_eq.2
    exact (hI.sub_left (Commute.one_left I₂)).sub_right (Commute.one_right _)
  have hD_sub : D - 1 = J₁ + J₂ + J₁ * J₂ := by
    rw [hD_eq.1]
    simp only [J₁, J₂, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hinter : ∀ (φ : FreeAlgebra R A →ₐ[R] B) (r : ℕ) (X : FreeAlgebra R A),
      φ (reducedConvPow R A r X) = ((⟨φ.toLinearMap⟩ - (1 : ConvEnd R A B)) ^ r).toLinearMap X := by
    intro φ r
    have hunit : (⟨φ.toLinearMap.comp (convUnit R A)⟩ : ConvEnd R A B) = 1 :=
      ConvEnd.ext fun X ↦ by
        rw [ConvEnd.one_toLinearMap]
        change φ (convUnit R A X) = convHomUnit R A B X
        rw [convUnit_apply, convHomUnit_apply, AlgHom.commutes]
    have hmul : ∀ f g : FreeAlgebra R A →ₗ[R] FreeAlgebra R A,
        (⟨φ.toLinearMap.comp (convMul f g)⟩ : ConvEnd R A B) =
          ⟨φ.toLinearMap.comp f⟩ * ⟨φ.toLinearMap.comp g⟩ :=
      fun f g ↦ ConvEnd.ext fun X ↦ by
        rw [ConvEnd.mul_toLinearMap]
        change φ (convMul f g X) = convHomMul (φ.toLinearMap.comp f) (φ.toLinearMap.comp g) X
        rw [convMul_apply, convHomMul_apply]
        induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
        | tmul u v => simp
        | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    induction r with
    | zero =>
      intro X
      rw [reducedConvPow_zero, pow_zero, ConvEnd.one_toLinearMap, convUnit_apply,
        convHomUnit_apply, AlgHom.commutes]
    | succ r ih =>
      intro X
      rw [reducedConvPow_succ, pow_succ]
      have hm := congr_arg ConvEnd.toLinearMap (hmul (reducedConvPow R A r) (reducedId R A))
      have hsub : (⟨φ.toLinearMap.comp (reducedId R A)⟩ : ConvEnd R A B) =
          ⟨φ.toLinearMap⟩ - 1 := by
        rw [← hunit]
        exact ConvEnd.ext fun Y ↦ by
          rw [ConvEnd.sub_toLinearMap]
          change φ (reducedId R A Y) = φ Y - φ (convUnit R A Y)
          rw [reducedId_apply, convUnit_apply, map_sub]
      have hr : (⟨φ.toLinearMap.comp (reducedConvPow R A r)⟩ : ConvEnd R A B) =
          (⟨φ.toLinearMap⟩ - 1) ^ r := ConvEnd.ext ih
      rw [hr, hsub] at hm
      exact LinearMap.congr_fun hm X
  set N := maxWordLen P
  have hIdeal : ∀ (E : ConvEnd R A B),
      (∀ w : FreeMonoid A, w.toList.length ≤ N → E.toLinearMap (wordBasis R w) = 0) →
      ∀ (G : ConvEnd R A B),
      (∀ w : FreeMonoid A, w.toList.length ≤ N → (E * G).toLinearMap (wordBasis R w) = 0) ∧
      (∀ w : FreeMonoid A, w.toList.length ≤ N → (G * E).toLinearMap (wordBasis R w) = 0) := by
    intro E hE G
    constructor <;> intro w hw <;>
    · rcases shuffleCoprod_wordBasis_length (R := R) w with ⟨L, hL, hlen⟩
      rw [ConvEnd.mul_toLinearMap, convHomMul_apply, hL, map_list_sum, map_list_sum]
      refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      have hpl := hlen p hp
      simp only [AlgebraTensorModule.map_tmul, LinearMap.mul'_apply]
      first
      | rw [hE p.1 (by omega), zero_mul]
      | rw [hE p.2 (by omega), mul_zero]
  have hJ1_nil : ∀ w : FreeMonoid A, w.toList.length ≤ N →
      (J₁ ^ (N + 1)).toLinearMap (wordBasis R w) = 0 := by
    intro w hw
    have h := hinter i₁ (N + 1) (wordBasis R w)
    rw [reducedConvPow_wordBasis_eq_zero_of_lt (N + 1) w (by omega), map_zero] at h
    exact h.symm
  have hJ2_nil : ∀ w : FreeMonoid A, w.toList.length ≤ N →
      (J₂ ^ (N + 1)).toLinearMap (wordBasis R w) = 0 := by
    intro w hw
    have h := hinter i₂ (N + 1) (wordBasis R w)
    rw [reducedConvPow_wordBasis_eq_zero_of_lt (N + 1) w (by omega), map_zero] at h
    exact h.symm
  obtain ⟨A_poly, B_poly, hpoly⟩ := poly_log_add_mul_ideal N
  let evalX : Polynomial ℚ →ₐ[ℚ] ConvEnd R A B := Polynomial.aeval J₁
  let Φ : Polynomial (Polynomial ℚ) →ₐ[ℚ] ConvEnd R A B :=
    Polynomial.eval₂AlgHom evalX J₂ fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add_left hq
      | monomial k q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hCq : evalX (Polynomial.C q) = algebraMap ℚ (ConvEnd R A B) q :=
          Polynomial.aeval_C J₁ q
        have hXk : evalX Polynomial.X = J₁ := Polynomial.aeval_X J₁
        rw [hCq, hXk]
        exact Commute.mul_left (Algebra.commutes q J₂) (hcomm.pow_left k)
  have heval_log : ∀ (M : ℕ) (T : Polynomial (Polynomial ℚ)),
      Φ (polyTruncLog M T) =
        ∑ r ∈ Finset.Icc 1 M,
          ((((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) : ℚ) • (Φ T) ^ r := by
    intro M T
    rw [polyTruncLog, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    have hC : Φ (Polynomial.C ((algebraMap ℚ (Polynomial ℚ)) (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)))) =
        algebraMap ℚ (ConvEnd R A B) (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) := by
      simp [Φ, evalX]
    rw [Polynomial.algebraMap_eq, hC, ← Algebra.smul_def]
  have hΦX : Φ (Polynomial.C Polynomial.X) = J₁ := by simp [Φ, evalX]
  have hΦY : Φ Polynomial.X = J₂ := by simp [Φ]
  have hΦZ : Φ (Polynomial.C Polynomial.X + Polynomial.X + Polynomial.C Polynomial.X *
      Polynomial.X) = D - 1 := by
    simp only [map_add, map_mul, hΦX, hΦY, hD_sub]
  have hΦ_eq := congr_arg Φ hpoly
  rw [map_sub, map_sub, map_add, map_mul, map_mul, map_pow, map_pow,
    heval_log (2 * N), heval_log N, heval_log N, hΦX, hΦY, hΦZ] at hΦ_eq
  have hvan : ((J₁ ^ (N + 1) * Φ A_poly + J₂ ^ (N + 1) * Φ B_poly).toLinearMap) P = 0 := by
    rw [eq_sum_wordBasis R P, map_sum]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [map_smul, smul_eq_zero]; right
    rw [ConvEnd.add_toLinearMap, LinearMap.add_apply,
      (hIdeal _ hJ1_nil (Φ A_poly)).1 w (length_le_maxWordLen hw),
      (hIdeal _ hJ2_nil (Φ B_poly)).1 w (length_le_maxWordLen hw), add_zero]
  have htoLin_sum : ∀ (M : ℕ) (E : ConvEnd R A B),
      (∑ r ∈ Finset.Icc 1 M, ((((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) : ℚ) • E ^ r).toLinearMap P =
        ∑ r ∈ Finset.Icc 1 M,
          ((((-1 : R) ^ (r - 1)) / (r : R)) • ((E ^ r).toLinearMap P)) := by
    intro M E
    induction (Finset.Icc 1 M) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, ConvEnd.zero_toLinearMap, LinearMap.zero_apply]
    | insert r s hrs ihs =>
      rw [Finset.sum_insert hrs, Finset.sum_insert hrs, ConvEnd.add_toLinearMap,
        LinearMap.add_apply, ihs]
      congr 1
      rw [Algebra.smul_def, ConvEnd.mul_toLinearMap, ConvEnd.algebraMap_rat_toLinearMap,
        convHomMul_smul_left, convHomMul_counit_left, LinearMap.smul_apply]
      congr 1
      rw [map_div₀, map_pow, map_neg, map_one, map_natCast]
  have hsum_eval : ∀ (M : ℕ) (φ : FreeAlgebra R A →ₐ[R] B),
      (∑ r ∈ Finset.Icc 1 M, ((((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) : ℚ) •
        (⟨φ.toLinearMap⟩ - (1 : ConvEnd R A B)) ^ r).toLinearMap P =
      φ (∑ r ∈ Finset.Icc 1 M, (((-1 : R) ^ (r - 1)) / (r : R)) • reducedConvPow R A r P) := by
    intro M φ
    rw [htoLin_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hinter φ r P, map_smul]
  have hLHS : (∑ r ∈ Finset.Icc 1 (2 * N), ((((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) : ℚ) •
      (D - 1) ^ r).toLinearMap P = Δ (convLogId P) := by
    rw [convLogId_eq_sum_of_le P (by omega : maxWordLen P ≤ 2 * N)]
    exact hsum_eval (2 * N) Δ
  have hRHS1 : (∑ r ∈ Finset.Icc 1 N, ((((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) : ℚ) •
      J₁ ^ r).toLinearMap P = convLogId P ⊗ₜ[R] 1 := by
    rw [← Algebra.TensorProduct.includeLeft_apply (S := R)]
    change _ = i₁ (convLogId P)
    rw [convLogId_eq_sum_of_le P (le_refl N)]
    exact hsum_eval N i₁
  have hRHS2 : (∑ r ∈ Finset.Icc 1 N, ((((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) : ℚ) •
      J₂ ^ r).toLinearMap P = 1 ⊗ₜ[R] convLogId P := by
    rw [← Algebra.TensorProduct.includeRight_apply]
    change _ = i₂ (convLogId P)
    rw [convLogId_eq_sum_of_le P (le_refl N)]
    exact hsum_eval N i₂
  have heqP := LinearMap.congr_fun (congr_arg ConvEnd.toLinearMap hΦ_eq) P
  rw [ConvEnd.sub_toLinearMap, ConvEnd.sub_toLinearMap, LinearMap.sub_apply,
    LinearMap.sub_apply, hLHS, hRHS1, hRHS2, hvan, sub_eq_zero, sub_eq_iff_eq_add,
    add_comm] at heqP
  exact heqP

/-- The constant term (counit) of `convLogId P` vanishes for every `P`. -/
@[simp] lemma wordEpsilon_convLogId {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    wordEpsilon R A (convLogId P) = 0 := by
  have hred : ∀ (r : ℕ), 1 ≤ r → ∀ X : FreeAlgebra R A,
      wordEpsilon R A (reducedConvPow R A r X) = 0 := by
    intro r hr X
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    rw [reducedConvPow_succ, convMul_apply]
    induction (shuffleCoprod R A X) using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, map_mul]
      have hrv : wordEpsilon R A (reducedId R A v) = 0 := by
        rw [reducedId_apply, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          sub_self]
      rw [hrv, mul_zero]
    | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  rw [convLogId_apply, map_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  rw [map_smul, hred r hr.1 P, smul_zero]

/-- Over a field of characteristic zero, `convLogId P` lies in the free Lie algebra `lieSpan R A`
for every `P : FreeAlgebra R A`. -/
theorem convLogId_mem_lieSpan {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    convLogId P ∈ lieSpan R A :=
  mem_lieSpan_of_isPrimitive (isPrimitive_convLogId P) (wordEpsilon_convLogId P)

/-- Every primitive element `P` with vanishing constant term (`ε(P) = 0`) is fixed by
`convLogId`. -/
theorem convLogId_of_isPrimitive {R A : Type*} [Field R] [CharZero R] {P : FreeAlgebra R A}
    (hP : IsPrimitive P) (heps : wordEpsilon R A P = 0) : convLogId P = P := by
  have hJ1 : reducedId R A (1 : FreeAlgebra R A) = 0 := by
    rw [reducedId_apply, map_one, map_one, sub_self]
  have hJP : reducedId R A P = P := by
    rw [reducedId_apply, heps, map_zero, sub_zero]
  have hpow1 : ∀ r : ℕ, 1 ≤ r → reducedConvPow R A r (1 : FreeAlgebra R A) = 0 := by
    intro r hr
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    rw [reducedConvPow_succ, convMul_apply, map_one, Algebra.TensorProduct.one_def,
      AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, hJ1, mul_zero]
  have hpowP : ∀ r : ℕ, 2 ≤ r → reducedConvPow R A r P = 0 := by
    intro r hr
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    rw [reducedConvPow_succ, convMul_apply, (isPrimitive_iff P).mp hP, map_add,
      AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, hJ1, hpow1 k hk, mul_zero, zero_mul, add_zero]
  have hpowP1 : reducedConvPow R A 1 P = P := by
    rw [reducedConvPow_succ, convMul_apply, (isPrimitive_iff P).mp hP, map_add,
      AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, reducedConvPow_zero, reducedConvPow_zero,
      convUnit_apply, convUnit_apply, heps, map_one (wordEpsilon R A), map_zero,
      map_one (algebraMap R (FreeAlgebra R A)), hJ1, hJP, mul_zero, one_mul, zero_add]
  let M := max (maxWordLen P) 1
  rw [convLogId_eq_sum_of_le P (le_max_left _ _ : maxWordLen P ≤ M)]
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩
  rw [Finset.sum_eq_single_of_mem 1 hmem]
  · simp [hpowP1]
  · intro r hr hr1
    rw [Finset.mem_Icc] at hr
    rw [hpowP r (by omega), smul_zero]

/-- Over a field of characteristic zero, `convLogId` fixes every Lie polynomial
`P ∈ lieSpan R A`. -/
theorem convLogId_of_mem_lieSpan {R A : Type*} [Field R] [CharZero R]
    {P : FreeAlgebra R A} (hP : P ∈ lieSpan R A) : convLogId P = P := by
  obtain ⟨hprim, heps⟩ := (lieSpan_iff_isPrimitive P).mp hP
  exact convLogId_of_isPrimitive hprim heps

/-- Over a field of characteristic zero, `convLogId` is an idempotent projector onto
`lieSpan R A`. -/
theorem convLogId_idem {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    convLogId (convLogId P) = convLogId P :=
  convLogId_of_mem_lieSpan (convLogId_mem_lieSpan P)

/-! ### Naturality of `reducedConvPow` and `convLogId` along primitive-letter algebra maps -/

/-- Any `R`-algebra lift sending letters to primitive elements intertwines `shuffleCoprod`. -/
theorem shuffleCoprod_lift_of_isPrimitive {R A B : Type*} [CommRing R]
    {f : A → FreeAlgebra R B} (hf : ∀ a, IsPrimitive (f a)) (P : FreeAlgebra R A) :
    shuffleCoprod R B (FreeAlgebra.lift R f P) =
      Algebra.TensorProduct.map (FreeAlgebra.lift R f) (FreeAlgebra.lift R f)
        (shuffleCoprod R A P) := by
  have hhom : (shuffleCoprod R B).comp (FreeAlgebra.lift R f) =
      (Algebra.TensorProduct.map (FreeAlgebra.lift R f) (FreeAlgebra.lift R f)).comp
        (shuffleCoprod R A) := by
    refine FreeAlgebra.hom_ext (funext fun a ↦ ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
      shuffleCoprod_ι, map_add, Algebra.TensorProduct.map_tmul, map_one]
    exact (isPrimitive_iff (f a)).mp (hf a)
  exact AlgHom.congr_fun hhom P

/-- Any `R`-algebra lift sending letters to elements of zero counit preserves `wordEpsilon`. -/
theorem wordEpsilon_lift_of_eq_zero {R A B : Type*} [CommRing R]
    {f : A → FreeAlgebra R B} (heps : ∀ a, wordEpsilon R B (f a) = 0) (P : FreeAlgebra R A) :
    wordEpsilon R B (FreeAlgebra.lift R f P) = wordEpsilon R A P := by
  have hhom : (wordEpsilon R B).comp (FreeAlgebra.lift R f) = wordEpsilon R A := by
    refine FreeAlgebra.hom_ext (funext fun a ↦ ?_)
    simp [heps a]
  exact AlgHom.congr_fun hhom P

/-- Any `R`-algebra lift sending letters to primitive elements of zero counit intertwines every
convolution power `reducedConvPow`. -/
theorem reducedConvPow_lift_of_isPrimitive {R A B : Type*} [CommRing R]
    {f : A → FreeAlgebra R B} (hf : ∀ a, IsPrimitive (f a))
    (heps : ∀ a, wordEpsilon R B (f a) = 0) (r : ℕ) (P : FreeAlgebra R A) :
    FreeAlgebra.lift R f (reducedConvPow R A r P) =
      reducedConvPow R B r (FreeAlgebra.lift R f P) := by
  have hred : ∀ X : FreeAlgebra R A,
      FreeAlgebra.lift R f (reducedId R A X) = reducedId R B (FreeAlgebra.lift R f X) :=
    fun X ↦ by
      rw [reducedId_apply, map_sub, AlgHom.commutes, ← wordEpsilon_lift_of_eq_zero heps X,
        ← reducedId_apply]
  induction r generalizing P with
  | zero =>
    rw [reducedConvPow_zero, reducedConvPow_zero, convUnit_apply, convUnit_apply,
      AlgHom.commutes, wordEpsilon_lift_of_eq_zero heps P]
  | succ r ih =>
    rw [reducedConvPow_succ, reducedConvPow_succ, convMul_apply, convMul_apply,
      shuffleCoprod_lift_of_isPrimitive hf P]
    induction (shuffleCoprod R A P) using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [AlgebraTensorModule.map_tmul, Algebra.TensorProduct.map_tmul,
        LinearMap.mul'_apply, map_mul, ih u, hred v]
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]

/-- Any `R`-algebra lift sending letters to primitive elements of zero counit intertwines the
convolution logarithm `convLogId`. -/
theorem convLogId_lift_of_isPrimitive {R A B : Type*} [Field R] [CharZero R]
    {f : A → FreeAlgebra R B} (hf : ∀ a, IsPrimitive (f a))
    (heps : ∀ a, wordEpsilon R B (f a) = 0) (P : FreeAlgebra R A) :
    FreeAlgebra.lift R f (convLogId P) = convLogId (FreeAlgebra.lift R f P) := by
  let M := max (maxWordLen P) (maxWordLen (FreeAlgebra.lift R f P))
  rw [convLogId_eq_sum_of_le P (le_max_left _ _),
    convLogId_eq_sum_of_le (FreeAlgebra.lift R f P) (le_max_right _ _), map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, reducedConvPow_lift_of_isPrimitive hf heps r P]

/-! ### Group-like elements, ordinary logarithm reduction, and truncated exponential witness -/

/-- Exact group-like predicate `Δ G = G ⊗ G` and `ε(G) = 1` on `FreeAlgebra R A`. -/
def IsGroupLike {R A : Type*} [CommRing R] (G : FreeAlgebra R A) : Prop :=
  shuffleCoprod R A G = G ⊗ₜ[R] G ∧ wordEpsilon R A G = 1

/-- Unapplied definition of `IsGroupLike`. -/
lemma isGroupLike_def {R A : Type*} [CommRing R] :
    IsGroupLike (R := R) (A := A) =
      fun G ↦ shuffleCoprod R A G = G ⊗ₜ[R] G ∧ wordEpsilon R A G = 1 := by
  rfl

/-- Characterization of exact group-like elements in `FreeAlgebra R A`. -/
@[simp] lemma isGroupLike_iff {R A : Type*} [CommRing R] (G : FreeAlgebra R A) :
    IsGroupLike G ↔ shuffleCoprod R A G = G ⊗ₜ[R] G ∧ wordEpsilon R A G = 1 := by
  rfl

/-- Truncated group-like predicate up to word degree `N`: `ε(G) = 1` and for all `p + q ≤ N`,
the degree-`(p, q)` homogeneous component of `Δ G` equals `G_p ⊗ G_q`. -/
def IsGroupLikeUpTo {R A : Type*} [CommRing R] (N : ℕ) (G : FreeAlgebra R A) : Prop :=
  wordEpsilon R A G = 1 ∧ ∀ p q : ℕ, p + q ≤ N →
    (AlgebraTensorModule.map (wordHomog R p) (wordHomog R q)) (shuffleCoprod R A G) =
      wordHomog R p G ⊗ₜ[R] wordHomog R q G

/-- Unapplied definition of `IsGroupLikeUpTo`. -/
lemma isGroupLikeUpTo_def {R A : Type*} [CommRing R] :
    IsGroupLikeUpTo (R := R) (A := A) =
      fun N G ↦ wordEpsilon R A G = 1 ∧ ∀ p q : ℕ, p + q ≤ N →
        (AlgebraTensorModule.map (wordHomog R p) (wordHomog R q)) (shuffleCoprod R A G) =
          wordHomog R p G ⊗ₜ[R] wordHomog R q G := by
  rfl

/-- Characterization of group-like elements truncated up to word degree `N`. -/
@[simp] lemma isGroupLikeUpTo_iff {R A : Type*} [CommRing R] (N : ℕ) (G : FreeAlgebra R A) :
    IsGroupLikeUpTo N G ↔
      wordEpsilon R A G = 1 ∧ ∀ p q : ℕ, p + q ≤ N →
        (AlgebraTensorModule.map (wordHomog R p) (wordHomog R q)) (shuffleCoprod R A G) =
          wordHomog R p G ⊗ₜ[R] wordHomog R q G := by
  rfl

/-- Every exact group-like element is group-like up to any word degree `N`. -/
theorem IsGroupLike.isGroupLikeUpTo {R A : Type*} [CommRing R] {G : FreeAlgebra R A}
    (hG : IsGroupLike G) (N : ℕ) : IsGroupLikeUpTo N G := by
  rw [isGroupLike_iff] at hG
  refine ⟨hG.2, fun p q _ ↦ ?_⟩
  rw [hG.1, AlgebraTensorModule.map_tmul]

/-- For an element `G` group-like up to word degree `N`, the convolution power
`reducedConvPow R A r G` agrees with `(G - 1)^r` in every homogeneous word degree `n ≤ N`. -/
theorem reducedConvPow_groupLikeUpTo {R A : Type*} [CommRing R] {N : ℕ} {G : FreeAlgebra R A}
    (hG : IsGroupLikeUpTo N G) (r n : ℕ) (hn : n ≤ N) :
    wordHomog R n (reducedConvPow R A r G) = wordHomog R n ((G - 1) ^ r) := by
  obtain ⟨heps, hcop⟩ := (isGroupLikeUpTo_iff N G).mp hG
  have hredG : reducedId R A G = G - 1 := by
    rw [reducedId_apply, heps, map_one]
  induction r generalizing n with
  | zero =>
    rw [reducedConvPow_zero, pow_zero, convUnit_apply, heps, map_one]
  | succ r ih =>
    rw [reducedConvPow_succ, wordHomog_convMul_eq _ _ (wordHomog_reducedConvPow r)
      wordHomog_reducedId, pow_succ, wordHomog_mul_eq]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rw [hcop p (n - p) (by omega), AlgebraTensorModule.map_tmul, LinearMap.mul'_apply,
      ← wordHomog_reducedConvPow, ih p (by omega), ← wordHomog_reducedId, hredG]

private lemma wordHomog_pow_eq_zero_of_lt {R A : Type*} [CommRing R] {X : FreeAlgebra R A}
    (hX0 : wordHomog R 0 X = 0) :
    ∀ (r m : ℕ), m < r → wordHomog R m (X ^ r) = 0
  | 0, _, hm => by omega
  | r + 1, m, hm => by
    rw [pow_succ, wordHomog_mul_eq]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rcases eq_or_ne p m with rfl | hpm
    · rw [Nat.sub_self, hX0, mul_zero]
    · rw [wordHomog_pow_eq_zero_of_lt hX0 r p (by omega), zero_mul]

/-- For an element `G` group-like up to word degree `N`, the convolution logarithm `convLogId G`
coincides in every homogeneous word degree `n ≤ N` with the ordinary truncated logarithm
`∑_{r=1}^N ((-1)^{r-1} / r) (G - 1)^r`. -/
theorem convLogId_groupLikeUpTo {R A : Type*} [Field R] [CharZero R] {N : ℕ}
    {G : FreeAlgebra R A} (hG : IsGroupLikeUpTo N G) (n : ℕ) (hn : n ≤ N) :
    wordHomog R n (convLogId G) =
      wordHomog R n (∑ r ∈ Finset.Icc 1 N, (((-1 : R) ^ (r - 1)) / (r : R)) • (G - 1) ^ r) := by
  have heps : wordEpsilon R A G = 1 := ((isGroupLikeUpTo_iff N G).mp hG).1
  have hG0 : wordHomog R 0 (G - 1) = 0 := by
    rw [map_sub, wordHomog_zero_eq_convUnit, convUnit_apply, heps, map_one, wordHomog_one]
    simp
  let M := max (maxWordLen G) N
  rw [convLogId_eq_sum_of_le G (le_max_left _ _ : maxWordLen G ≤ M), map_sum, map_sum]
  have hcongr : (∑ r ∈ Finset.Icc 1 M,
      wordHomog R n ((((-1 : R) ^ (r - 1)) / (r : R)) • reducedConvPow R A r G)) =
      ∑ r ∈ Finset.Icc 1 M,
        wordHomog R n ((((-1 : R) ^ (r - 1)) / (r : R)) • (G - 1) ^ r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, reducedConvPow_groupLikeUpTo hG r n hn]
  rw [hcongr]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun r hrM hrN ↦ ?_
  rw [Finset.mem_Icc] at hrM
  simp only [Finset.mem_Icc, not_and, not_le] at hrN
  have hlt : n < r := lt_of_le_of_lt hn (hrN hrM.1)
  rw [map_smul, wordHomog_pow_eq_zero_of_lt hG0 r n hlt, smul_zero]

/-- For an element `G` group-like up to word degree `N` over a field of characteristic zero,
every homogeneous component of degree `1 ≤ n ≤ N` of `convLogId G` — and equivalently of the
ordinary truncated logarithm `∑_{r=1}^N ((-1)^{r-1}/r)(G - 1)^r` — is primitive and lies in
`lieSpan R A`. -/
theorem isPrimitive_wordHomog_convLogId_of_isGroupLikeUpTo
    {R A : Type*} [Field R] [CharZero R] {N n : ℕ} {G : FreeAlgebra R A}
    (hG : IsGroupLikeUpTo N G) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    IsPrimitive (wordHomog R n (convLogId G)) ∧
      wordHomog R n (convLogId G) ∈ lieSpan R A ∧
      IsPrimitive (wordHomog R n
        (∑ r ∈ Finset.Icc 1 N, (((-1 : R) ^ (r - 1)) / (r : R)) • (G - 1) ^ r)) ∧
      wordHomog R n
        (∑ r ∈ Finset.Icc 1 N, (((-1 : R) ^ (r - 1)) / (r : R)) • (G - 1) ^ r) ∈
        lieSpan R A := by
  have hprim : IsPrimitive (wordHomog R n (convLogId G)) :=
    isPrimitive_wordHomog (isPrimitive_convLogId G) hn1
  have heps : wordEpsilon R A (wordHomog R n (convLogId G)) = 0 := by
    rw [wordHomog_convLogId, wordEpsilon_convLogId]
  have hlie : wordHomog R n (convLogId G) ∈ lieSpan R A :=
    mem_lieSpan_of_isPrimitive hprim heps
  have hlog := convLogId_groupLikeUpTo hG n hnN
  exact ⟨hprim, hlie, hlog ▸ hprim, hlog ▸ hlie⟩

/-- Degree-`N` truncated exponential `∑_{k=0}^N (1 / k!) X^k` in `FreeAlgebra R A` over a field of
characteristic zero. -/
noncomputable def truncExp {R A : Type*} [Field R] [CharZero R] (N : ℕ)
    (X : FreeAlgebra R A) : FreeAlgebra R A :=
  ∑ k ∈ Finset.range (N + 1), (algebraMap ℚ R (1 / (k.factorial : ℚ))) • X ^ k

/-- Explicit formula for `truncExp N X` as `∑_{k=0}^N (1 / k!) • X^k`. -/
lemma truncExp_def {R A : Type*} [Field R] [CharZero R] (N : ℕ) (X : FreeAlgebra R A) :
    truncExp N X = ∑ k ∈ Finset.range (N + 1), (1 / (k.factorial : R)) • X ^ k := by
  unfold truncExp
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp

/-- At truncation order `0`, `truncExp 0 X = 1`. -/
@[simp] lemma truncExp_zero {R A : Type*} [Field R] [CharZero R] (X : FreeAlgebra R A) :
    truncExp 0 X = 1 := by
  rw [truncExp_def]
  simp

/-- For any Lie polynomial `X ∈ lieSpan R A` over a field of characteristic zero, the truncated
exponential `truncExp N X` is group-like up to word degree `N`. -/
theorem isGroupLikeUpTo_truncExp {R A : Type*} [Field R] [CharZero R] (N : ℕ)
    {X : FreeAlgebra R A} (hX : X ∈ lieSpan R A) : IsGroupLikeUpTo N (truncExp N X) := by
  obtain ⟨hprim, heps⟩ := (lieSpan_iff_isPrimitive X).mp hX
  have hX0 : wordHomog R 0 X = 0 := by
    rw [wordHomog_zero_eq_convUnit, convUnit_apply, heps, map_zero]
  rw [isGroupLikeUpTo_iff]
  refine ⟨?_, fun p q hpq ↦ ?_⟩
  · rw [truncExp_def, map_sum, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, pow_zero, one_smul,
      map_one, map_smul, map_pow, heps]
    have h0 : (∑ k ∈ Finset.range N,
        (1 / ((k + 1).factorial : R)) • (0 : R) ^ (k + 1) : R) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [h0, zero_add]
  · have htrunc_homog : ∀ (m : ℕ), m ≤ N →
        wordHomog R m (truncExp N X) =
          ∑ i ∈ Finset.range (m + 1), (1 / (i.factorial : R)) • wordHomog R m (X ^ i) := by
      intro m hm
      rw [truncExp_def, map_sum]
      simp_rw [map_smul]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hiN him ↦ ?_
      rw [Finset.mem_range] at hiN
      rw [Finset.mem_range, not_lt] at him
      rw [wordHomog_pow_eq_zero_of_lt hX0 i m (by omega), smul_zero]
    have hcop_pow : ∀ k : ℕ, shuffleCoprod R A (X ^ k) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : R) • ((X ^ i) ⊗ₜ[R] (X ^ (k - i))) := by
      intro k
      rw [map_pow, (isPrimitive_iff X).mp hprim]
      let T := FreeAlgebra R A ⊗[R] FreeAlgebra R A
      have hcomm : Commute (X ⊗ₜ[R] (1 : FreeAlgebra R A)) ((1 : FreeAlgebra R A) ⊗ₜ[R] X) := by
        change (X ⊗ₜ[R] (1 : FreeAlgebra R A)) * (1 ⊗ₜ[R] X) =
          (1 ⊗ₜ[R] X) * (X ⊗ₜ[R] (1 : FreeAlgebra R A))
        simp
      rw [hcomm.add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hL : (X ⊗ₜ[R] (1 : FreeAlgebra R A)) ^ i = (X ^ i) ⊗ₜ[R] 1 := by
        rw [← Algebra.TensorProduct.includeLeft_apply (S := R), ← map_pow,
          Algebra.TensorProduct.includeLeft_apply (S := R)]
      have hR : ((1 : FreeAlgebra R A) ⊗ₜ[R] X) ^ (k - i) = 1 ⊗ₜ[R] (X ^ (k - i)) := by
        rw [← Algebra.TensorProduct.includeRight_apply, ← map_pow,
          Algebra.TensorProduct.includeRight_apply]
      rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hnat : ((k.choose i : ℕ) : T) = algebraMap R T (k.choose i : R) := by simp
      rw [hnat, ← Algebra.commutes, ← Algebra.smul_def]
    rw [htrunc_homog p (by omega), htrunc_homog q (by omega), TensorProduct.sum_tmul]
    simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
    rw [truncExp_def, map_sum, map_sum]
    have hterm : ∀ k : ℕ,
        (AlgebraTensorModule.map (wordHomog R p) (wordHomog R q))
          (shuffleCoprod R A ((1 / (k.factorial : R)) • X ^ k)) =
        ∑ i ∈ Finset.range (k + 1),
          ((1 / (k.factorial : R)) * (k.choose i : R)) •
            (wordHomog R p (X ^ i) ⊗ₜ[R] wordHomog R q (X ^ (k - i))) := by
      intro k
      rw [map_smul, map_smul, hcop_pow k, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_smul, AlgebraTensorModule.map_tmul]
    simp_rw [hterm]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    set S₁ : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range (N + 1)).sigma fun k ↦ Finset.range (k + 1)
    set S₂ : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range (p + 1)).sigma fun _ ↦ Finset.range (q + 1)
    set φ' : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x ↦ ⟨x.1 + x.2, x.1⟩
    let F : (Σ _ : ℕ, ℕ) → FreeAlgebra R A ⊗[R] FreeAlgebra R A := fun y ↦
      ((1 / (y.1.factorial : R)) * (y.1.choose y.2 : R)) •
        (wordHomog R p (X ^ y.2) ⊗ₜ[R] wordHomog R q (X ^ (y.1 - y.2)))
    have hsub : S₂.image φ' ⊆ S₁ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
      simp only [S₂, S₁, Finset.mem_sigma, Finset.mem_range, φ'] at hij ⊢
      omega
    have hinj : Set.InjOn φ' S₂ := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [φ', Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨hsum, rfl⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel hsum))
    symm
    calc ∑ x ∈ S₂, ((1 / (x.1.factorial : R)) * (1 / (x.2.factorial : R))) •
          (wordHomog R p (X ^ x.1) ⊗ₜ[R] wordHomog R q (X ^ x.2))
        = ∑ x ∈ S₂, F (φ' x) := by
          refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
          simp only [F, φ', Nat.add_sub_cancel_left]
          congr 1
          have hchoose : ((j + i).choose i : R) * (j.factorial : R) * (i.factorial : R) =
              ((j + i).factorial : R) := by
            exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j i
          rw [add_comm j i] at hchoose
          have hi0 : (i.factorial : R) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          have hj0 : (j.factorial : R) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hij0 : ((i + j).factorial : R) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + j))
          rw [one_div_mul_one_div, one_div_mul_eq_div,
            div_eq_div_iff (mul_ne_zero hi0 hj0) hij0, one_mul, ← hchoose]
          ring
      _ = ∑ y ∈ S₂.image φ', F y := (Finset.sum_image (f := F) hinj).symm
      _ = ∑ y ∈ S₁, F y := by
          refine Finset.sum_subset hsub fun ⟨k, i⟩ hki hnot ↦ ?_
          dsimp only [S₁] at hki
          simp only [Finset.mem_sigma, Finset.mem_range] at hki
          by_cases hip : i ≤ p
          · have hqk : q < k - i := by
              by_contra hle
              push Not at hle
              apply hnot
              refine Finset.mem_image.mpr ⟨⟨i, k - i⟩, ?_, ?_⟩
              · dsimp only [S₂]
                simp only [Finset.mem_sigma, Finset.mem_range]
                omega
              · dsimp only [φ']
                simp only [Sigma.mk.inj_iff, heq_eq_eq]
                exact ⟨by omega, trivial⟩
            dsimp only [F]
            rw [wordHomog_pow_eq_zero_of_lt hX0 (k - i) q hqk, TensorProduct.tmul_zero, smul_zero]
          · dsimp only [F]
            rw [wordHomog_pow_eq_zero_of_lt hX0 i p (by omega), TensorProduct.zero_tmul, smul_zero]

private noncomputable def polyTruncExpAux (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 N, (1 / (k.factorial : ℚ)) • Polynomial.X ^ k

private lemma poly_truncLog_truncExp_ideal (N : ℕ) :
    ∃ R_poly : Polynomial ℚ,
      polyTruncLog N (polyTruncExpAux N) - Polynomial.X =
        Polynomial.X ^ (N + 1) * R_poly := by
  set E : Polynomial ℚ := polyTruncExpAux N
  set Q : Polynomial ℚ := polyTruncLog N E - Polynomial.X
  have hE_sum : E = ∑ j ∈ Finset.range N,
      (1 / ((j + 1).factorial : ℚ)) • Polynomial.X ^ (j + 1) := by
    simpa [E, polyTruncExpAux] using
      sum_Icc_one_eq_sum_range N fun k ↦ (1 / (k.factorial : ℚ)) • (Polynomial.X : Polynomial ℚ) ^ k
  have hE_fac : E = Polynomial.X * ∑ j ∈ Finset.range N,
      (1 / ((j + 1).factorial : ℚ)) • Polynomial.X ^ j := by
    rw [hE_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, pow_succ']
  have hdE : Polynomial.derivative E =
      (1 + E) - (1 / (N.factorial : ℚ)) • Polynomial.X ^ N := by
    have hd1 : Polynomial.derivative E =
        ∑ j ∈ Finset.range N, (1 / (j.factorial : ℚ)) • Polynomial.X ^ j := by
      rw [hE_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.derivative_smul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
      have hfac : Polynomial.C (1 / ((j + 1).factorial : ℚ)) * Polynomial.C ((j + 1 : ℕ) : ℚ) =
          Polynomial.C (1 / (j.factorial : ℚ)) := by
        rw [← Polynomial.C_mul]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hjf : (j.factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp
      rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc, hfac]
    have h1E : 1 + E = (∑ j ∈ Finset.range N, (1 / (j.factorial : ℚ)) • Polynomial.X ^ j) +
        (1 / (N.factorial : ℚ)) • Polynomial.X ^ N := by
      have hfull : ∑ k ∈ Finset.range (N + 1), (1 / (k.factorial : ℚ)) • Polynomial.X ^ k =
          1 + E := by
        rw [Finset.sum_range_succ', hE_sum]
        simp [add_comm]
      rw [← hfull, Finset.sum_range_succ]
    rw [hd1, h1E, add_sub_cancel_right]
  have hdQ_dvd : Polynomial.X ^ N ∣ Polynomial.derivative Q := by
    have hdQ : Polynomial.derivative Q =
        -((-E) ^ N + ((1 / (N.factorial : ℚ)) • Polynomial.X ^ N) *
          ∑ r ∈ Finset.range N, (-E) ^ r) := by
      simp only [Q, Polynomial.derivative_sub, derivative_polyTruncLog, Polynomial.derivative_X,
        hdE]
      rw [sub_mul, poly_geom_neg_sum N E]
      ring
    rw [hdQ, dvd_neg]
    refine dvd_add ?_ ?_
    · rw [hE_fac, neg_eq_neg_one_mul, ← mul_assoc, mul_comm (-1) Polynomial.X, mul_assoc, mul_pow]
      exact dvd_mul_right _ _
    · rw [smul_mul_assoc, Algebra.smul_def]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hcoeff_Q : ∀ m ≤ N, Q.coeff m = 0 := by
    intro m hm
    rcases m with _ | k
    · simp only [Q, polyTruncLog, Polynomial.coeff_sub, poly_finset_sum_coeff,
        AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_zero, sub_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨s, rfl⟩
      rw [hE_fac, mul_pow, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero, smul_zero]
    · rcases hdQ_dvd with ⟨D_poly, hD⟩
      have hk : (Polynomial.derivative Q).coeff k = 0 := by
        rw [hD, mul_comm, Polynomial.coeff_mul_X_pow']
        exact ite_eq_right_iff.mpr fun hle ↦ by omega
      rw [Polynomial.coeff_derivative] at hk
      have hne : (k : ℚ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hk).resolve_right hne
  have hsplit := Polynomial.as_sum_range' Q (max (Q.natDegree + 1) (N + 1)) (by omega)
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at hsplit
  have hpart : Finset.range (max (Q.natDegree + 1) (N + 1)) =
      Finset.range (N + 1) ∪ Finset.Ico (N + 1) (max (Q.natDegree + 1) (N + 1)) := by
    ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N + 1))
      (Finset.Ico (N + 1) (max (Q.natDegree + 1) (N + 1))) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  rw [hpart, Finset.sum_union hdisj] at hsplit
  have hzero_low : ∑ m ∈ Finset.range (N + 1), Polynomial.C (Q.coeff m) *
      Polynomial.X ^ m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [hcoeff_Q m (by omega), map_zero, zero_mul]
  rw [hzero_low, zero_add] at hsplit
  refine ⟨∑ m ∈ Finset.Ico (N + 1) (max (Q.natDegree + 1) (N + 1)),
    Polynomial.C (Q.coeff m) * Polynomial.X ^ (m - (N + 1)), ?_⟩
  conv_lhs => rw [hsplit]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  have hexp : N + 1 + (m - (N + 1)) = m := Nat.add_sub_of_le hm.1
  symm
  rw [mul_left_comm, ← pow_add, hexp]

/-- Over a field of characteristic zero, the convolution logarithm `convLogId` inverts `truncExp N`
on any Lie polynomial `X ∈ lieSpan R A` in every homogeneous word degree `n ≤ N`. -/
theorem wordHomog_convLogId_truncExp {R A : Type*} [Field R] [CharZero R]
    {N n : ℕ} {X : FreeAlgebra R A} (hX : X ∈ lieSpan R A) (hn : n ≤ N) :
    wordHomog R n (convLogId (truncExp N X)) = wordHomog R n X := by
  obtain ⟨_, heps⟩ := (lieSpan_iff_isPrimitive X).mp hX
  have hX0 : wordHomog R 0 X = 0 := by
    rw [wordHomog_zero_eq_convUnit, convUnit_apply, heps, map_zero]
  rw [convLogId_groupLikeUpTo (isGroupLikeUpTo_truncExp N hX) n hn]
  obtain ⟨R_poly, hpoly⟩ := poly_truncLog_truncExp_ideal N
  let ev : Polynomial ℚ →ₐ[ℚ] FreeAlgebra R A := Polynomial.aeval X
  have hevE : ev (polyTruncExpAux N) = truncExp N X - 1 := by
    rw [polyTruncExpAux, map_sum, sum_Icc_one_eq_sum_range, truncExp_def, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, pow_zero, one_smul,
      add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, Polynomial.aeval_X,
      IsScalarTower.algebraMap_apply ℚ R (FreeAlgebra R A), ← Algebra.smul_def]
    congr 1
    simp
  have hevLog : ev (polyTruncLog N (polyTruncExpAux N)) =
      ∑ r ∈ Finset.Icc 1 N, (((-1 : R) ^ (r - 1)) / (r : R)) • (truncExp N X - 1) ^ r := by
    rw [polyTruncLog, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, hevE,
      IsScalarTower.algebraMap_apply ℚ R (FreeAlgebra R A), ← Algebra.smul_def]
    congr 1
    rw [Algebra.algebraMap_self, RingHom.id_apply, map_div₀, map_pow, map_neg, map_one,
      map_natCast]
  have hev := congr_arg ev hpoly
  rw [map_sub, hevLog, Polynomial.aeval_X, map_mul, map_pow, Polynomial.aeval_X,
    sub_eq_iff_eq_add] at hev
  rw [hev, map_add]
  have hrem : wordHomog R n (X ^ (N + 1) * ev R_poly) = 0 := by
    rw [wordHomog_mul_eq]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rw [wordHomog_pow_eq_zero_of_lt hX0 (N + 1) p (by omega), zero_mul]
  rw [hrem, zero_add]

/-- Non-vacuity witness on `FreeAlgebra ℝ (Fin 2)`: for the non-zero commutator
`X = [ι 0, ι 1]` and any truncation order `N ≥ 2`, `truncExp N X` is group-like up to degree `N`
and `convLogId` recovers `X` in homogeneous degree `2`. -/
theorem convLogId_truncExp_commutator_fin2 {N : ℕ} (hN : 2 ≤ N) :
    let X : FreeAlgebra ℝ (Fin 2) :=
      ⁅FreeAlgebra.ι ℝ (0 : Fin 2), FreeAlgebra.ι ℝ (1 : Fin 2)⁆
    IsGroupLikeUpTo N (truncExp N X) ∧
      wordHomog ℝ 2 (convLogId (truncExp N X)) = X ∧
      X ≠ 0 := by
  intro X
  have hX_lie : X ∈ lieSpan ℝ (Fin 2) := by
    rw [lieSpan_def]
    exact (LieSubalgebra.lieSpan ℝ (FreeAlgebra ℝ (Fin 2)) _).lie_mem
      (LieSubalgebra.subset_lieSpan (Set.mem_range_self 0))
      (LieSubalgebra.subset_lieSpan (Set.mem_range_self 1))
  have hX_def : X = wordBasis ℝ (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) -
      wordBasis ℝ (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0) := by
    change FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 - FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0 = _
    rw [wordBasis_mul, wordBasis_mul, wordBasis_of, wordBasis_of]
  have hX_homog : wordHomog ℝ 2 X = X := by
    rw [hX_def, map_sub, wordHomog_wordBasis, wordHomog_wordBasis]
    simp
  have hX_ne : X ≠ 0 := by
    intro h0
    have hc := congr_arg (wordCoeff ℝ (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h0
    rw [hX_def, map_sub, map_zero, wordCoeff_wordBasis, wordCoeff_wordBasis] at hc
    have hne : FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0 ≠
        FreeMonoid.of 0 * FreeMonoid.of 1 := by
      intro heq
      have hl := congr_arg FreeMonoid.toList heq
      simp at hl
    simp [hne] at hc
  refine ⟨isGroupLikeUpTo_truncExp N hX_lie, ?_, hX_ne⟩
  rw [wordHomog_convLogId_truncExp hX_lie hN, hX_homog]

end Papers.arxiv_2609_40291
