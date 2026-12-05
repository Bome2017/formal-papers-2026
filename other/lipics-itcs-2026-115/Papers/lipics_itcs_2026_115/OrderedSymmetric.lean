/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Shastri, "Lower Bounds for
   Noncommutative Circuits with Low Syntactic Degree", lipics-itcs-2026-115, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.115. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_115.SyntacticDegree
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upper Bound for Ordered Symmetric Polynomials (`lipics-itcs-2026-115`, Section 5)

Formalization of Section 5 of Pratik Shastri, *Lower Bounds for Noncommutative Circuits with Low
Syntactic Degree* (`lipics-itcs-2026-115`): explicit `O(n log² n)`-size noncommutative arithmetic
circuits over `ℂ` of syntactic degree `n = 2^k` computing all ordered symmetric polynomials
`OS_n^k(x_0, …, x_{n-1}) = ∑_{i_0 < … < i_{k-1}} x_{i_0} ⋯ x_{i_{k-1}}` simultaneously.

## Main definitions

* `Papers.«lipics-itcs-2026-115».orderedSymmetric`: the noncommutative ordered symmetric
  polynomial `OS_n^k` in `FreeAlgebra K (Fin n)`.
* `Papers.«lipics-itcs-2026-115».osGenPoly`: the noncommutative generating polynomial
  `∏_{i=0}^{n-1} (x_i + t)` in `(FreeAlgebra K (Fin n))[X]`.
* `Papers.«lipics-itcs-2026-115».fftCircuit`, `ifftCircuit`, `osCircuit`: explicit
  `arithSignature ℂ` circuits implementing radix-2 Cooley–Tukey FFT/IFFT and recursive
  divide-and-conquer multiplication for `∏_{i=0}^{2^k - 1} (x_i + t)`.

## Main results

* `Papers.«lipics-itcs-2026-115».coeff_osGenPoly_eq_orderedSymmetric`: the coefficient of `t^{n-k}`
  in `osGenPoly K n` is `orderedSymmetric K n k`.
* `Papers.«lipics-itcs-2026-115».noncommPolynomial_osCircuit`: `osCircuit k` simultaneously computes
  every `OS_{2^k}^m` for `0 ≤ m ≤ 2^k`.
* `Papers.«lipics-itcs-2026-115».circuitSyntacticDegree_osCircuit`: the syntactic degree of
  `osCircuit k` is `2^k`.
* `Papers.«lipics-itcs-2026-115».isBigO_size_osCircuit`: `(osCircuit k).size = O(2^k * (k + 1)^2)`
  (i.e. `O(n log² n)` for `n = 2^k`).
-/

public section

namespace Papers.lipics_itcs_2026_115

open Cslib.Circuits FreeAlgebra

section OrderedSymmetricDef

variable (K : Type*) [CommSemiring K]

/-- The ordered symmetric polynomial `OS_n^k(x_0, …, x_{n-1})`: the sum of ordered products
`x_{i_0} ⋯ x_{i_{k-1}}` over all `0 ≤ i_0 < ⋯ < i_{k-1} < n`. -/
noncomputable def orderedSymmetric (n k : ℕ) : FreeAlgebra K (Fin n) := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((s.sort (· ≤ ·)).map (ι K)).prod

/-- Noncommutative generating polynomial `∏_{i=0}^{n-1} (x_i + t)` in `(FreeAlgebra K (Fin n))[X]`,
with product taken in ascending variable order `i = 0, 1, …, n - 1`. -/
noncomputable def osGenPoly (n : ℕ) : Polynomial (FreeAlgebra K (Fin n)) :=
  ((List.finRange n).map fun i => Polynomial.C (ι K i) + Polynomial.X).prod

theorem orderedSymmetric_zero (n : ℕ) : orderedSymmetric K n 0 = 1 := by
  classical
  simp [orderedSymmetric]

theorem orderedSymmetric_eq_zero_of_lt {n k : ℕ} (hk : n < k) :
    orderedSymmetric K n k = 0 := by
  classical
  have h : (Finset.univ : Finset (Fin n)).powersetCard k = ∅ := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.notMem_empty,
      iff_false]
    have hs : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
    omega
  simp [orderedSymmetric, h]

theorem orderedSymmetric_self (n : ℕ) :
    orderedSymmetric K n n = ((List.finRange n).map (ι K)).prod := by
  classical
  have h : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hs
      exact Finset.eq_univ_of_card s (by simpa using hs)
    · intro rfl
      simp
  rw [orderedSymmetric, h, Finset.sum_singleton, Fin.sort_univ]

private noncomputable def listLinearProd {R : Type*} [Semiring R] (l : List R) : Polynomial R :=
  (l.map fun r => Polynomial.C r + Polynomial.X).prod

private def sublistProdSum {R : Type*} [Semiring R] : List R → ℕ → R
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: tl, k + 1 => a * sublistProdSum tl k + sublistProdSum tl (k + 1)

@[simp] private theorem sublistProdSum_zero {R : Type*} [Semiring R] (l : List R) :
    sublistProdSum l 0 = 1 := by
  cases l <;> rfl

private theorem sublistProdSum_eq_zero_of_lt {R : Type*} [Semiring R] (l : List R) {k : ℕ}
    (hk : l.length < k) : sublistProdSum l k = 0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => rfl
  | cons a tl ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons] at hk
      rw [sublistProdSum]
      have hk1 : tl.length < k + 1 := by omega
      by_cases hktl : tl.length < k
      · rw [ih hktl, ih hk1, mul_zero, add_zero]
      · omega

private theorem natDegree_listLinearProd_le {R : Type*} [Semiring R] (l : List R) :
    (listLinearProd l).natDegree ≤ l.length := by
  rw [listLinearProd]
  refine (Polynomial.natDegree_list_prod_le _).trans ?_
  have hmap : ((l.map fun r => Polynomial.C r + Polynomial.X).map Polynomial.natDegree).sum ≤
      l.length := by
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hd : (Polynomial.C a + Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp [Polynomial.natDegree_C, Polynomial.natDegree_X_le]
      omega
  exact hmap

private theorem coeff_listLinearProd {R : Type*} [Semiring R] (l : List R) {k : ℕ}
    (hk : k ≤ l.length) :
    (listLinearProd l).coeff (l.length - k) = sublistProdSum l k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [listLinearProd]
    | succ k => simp at hk
  | cons a tl ih =>
    have hprod : listLinearProd (a :: tl) =
        (Polynomial.C a + Polynomial.X) * listLinearProd tl := by
      simp [listLinearProd]
    cases k with
    | zero =>
      simp only [List.length_cons, Nat.sub_zero, sublistProdSum_zero]
      rw [hprod, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hdeg := natDegree_listLinearProd_le tl
      have h0 : (listLinearProd tl).coeff (tl.length + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero, zero_add]
      simpa using ih (Nat.zero_le tl.length)
    | succ k =>
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub] at hk ⊢
      rw [hprod, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, sublistProdSum]
      have hk' : k ≤ tl.length := by omega
      rw [ih hk']
      by_cases hktl : k + 1 ≤ tl.length
      · have hpos : ∃ s, tl.length - k = s + 1 := ⟨tl.length - (k + 1), by omega⟩
        obtain ⟨s, hs⟩ := hpos
        rw [hs, Polynomial.coeff_X_mul]
        have hs' : s = tl.length - (k + 1) := by omega
        rw [hs', ih hktl]
      · have hkeq : k = tl.length := by omega
        subst hkeq
        rw [Nat.sub_self]
        have hzero := sublistProdSum_eq_zero_of_lt tl (by omega : tl.length < tl.length + 1)
        have hx0 : (Polynomial.X * listLinearProd tl).coeff 0 = 0 := by simp
        rw [hx0, hzero, add_zero]

private theorem sublistProdSum_map_sorted {R : Type*} [Semiring R] {α : Type*} [LinearOrder α]
    (f : α → R) (l : List α) (hsorted : l.Pairwise (· < ·)) (k : ℕ) :
    sublistProdSum (l.map f) k =
      ∑ s ∈ l.toFinset.powersetCard k, ((s.sort (· ≤ ·)).map f).prod := by
  classical
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : (∅ : Finset α).powersetCard (k + 1) = ∅ := by
        ext s
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        simp
      simp [sublistProdSum, h0]
  | cons a tl ih =>
    have htl_sorted : tl.Pairwise (· < ·) := hsorted.tail
    have ha_lt : ∀ x ∈ tl, a < x := fun x hx => List.rel_of_pairwise_cons hsorted hx
    have ha_notin : a ∉ tl := fun h => (ha_lt a h).false
    have ha_notin_fs : a ∉ tl.toFinset := by simpa using ha_notin
    cases k with
    | zero =>
      simp
    | succ k =>
      simp only [List.map_cons, List.toFinset_cons, sublistProdSum]
      rw [ih htl_sorted k, ih htl_sorted (k + 1)]
      let U := (insert a tl.toFinset).powersetCard (k + 1)
      have hsplit := (Finset.sum_filter_add_sum_filter_not U (fun s => a ∈ s)
        (fun s => ((s.sort (· ≤ ·)).map f).prod)).symm
      rw [hsplit]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => insert a t) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          have hat : a ∉ t := fun h => ha_notin_fs (ht.1 h)
          exact ⟨⟨Finset.insert_subset_insert a ht.1, by simp [hat, ht.2]⟩,
            Finset.mem_insert_self a t⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_powersetCard] at ht₁ ht₂
          have ha1 : a ∉ t₁ := fun h => ha_notin_fs (ht₁.1 h)
          have ha2 : a ∉ t₂ := fun h => ha_notin_fs (ht₂.1 h)
          have := congrArg (fun u => Finset.erase u a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
        · intro u hu
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hu
          refine ⟨u.erase a, ?_, Finset.insert_erase hu.2⟩
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => ?_, by simp [hu.2, hu.1.2]⟩
          rcases Finset.mem_insert.mp (hu.1.1 (Finset.erase_subset _ _ hx)) with rfl | hxt
          · exact absurd hx (Finset.notMem_erase _ _)
          · exact hxt
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          have ha_t : a ∉ t := fun h => ha_notin_fs (ht.1 h)
          have hle : ∀ b ∈ t, a ≤ b := fun b hb => (ha_lt b (List.mem_toFinset.mp (ht.1 hb))).le
          rw [Finset.sort_insert (· ≤ ·) hle ha_t, List.map_cons, List.prod_cons]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext s
        simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
        constructor
        · rintro ⟨hs1, hs2⟩
          exact ⟨⟨fun x hx => Finset.mem_insert_of_mem (hs1 hx), hs2⟩,
            fun ha => ha_notin_fs (hs1 ha)⟩
        · rintro ⟨⟨hs1, hs2⟩, hna⟩
          refine ⟨fun x hx => ?_, hs2⟩
          rcases Finset.mem_insert.mp (hs1 hx) with rfl | hx'
          · exact absurd hx hna
          · exact hx'

theorem coeff_osGenPoly_eq_orderedSymmetric (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (osGenPoly K n).coeff (n - k) = orderedSymmetric K n k := by
  have h1 : osGenPoly K n = listLinearProd ((List.finRange n).map (ι K)) := by
    simp [osGenPoly, listLinearProd, List.map_map, Function.comp_def]
  have h2 := coeff_listLinearProd ((List.finRange n).map (ι K)) (by simpa using hk)
  have hlen : ((List.finRange n).map (ι K)).length = n := by simp
  rw [hlen] at h2
  have hsort : (List.finRange n).Pairwise (· < ·) := (List.sortedLT_finRange n).pairwise
  have h3 := sublistProdSum_map_sorted (ι K) (List.finRange n) hsort k
  have hfs : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [hfs] at h3
  rw [h1, h2, h3, orderedSymmetric]

theorem natDegree_osGenPoly_le (n : ℕ) : (osGenPoly K n).natDegree ≤ n := by
  have h1 : osGenPoly K n = listLinearProd ((List.finRange n).map (ι K)) := by
    simp [osGenPoly, listLinearProd, List.map_map, Function.comp_def]
  rw [h1]
  exact (natDegree_listLinearProd_le _).trans (by simp)

theorem osGenPoly_add (a b : ℕ) :
    osGenPoly K (a + b) =
      (osGenPoly K a).map (FreeAlgebra.lift K fun i => ι K (Fin.castAdd b i)).toRingHom *
        (osGenPoly K b).map (FreeAlgebra.lift K fun i => ι K (Fin.natAdd a i)).toRingHom := by
  have hrange : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
      List.getElem_map]
    split_ifs with h
    · rfl
    · ext
      simp only [Fin.val_natAdd, Fin.val_cast]
      omega
  rw [osGenPoly, hrange, List.map_append, List.prod_append, List.map_map, List.map_map]
  congr 1
  · rw [osGenPoly, Polynomial.map_list_prod]
    simp [List.map_map, Function.comp_def, FreeAlgebra.lift_ι_apply]
  · rw [osGenPoly, Polynomial.map_list_prod]
    simp [List.map_map, Function.comp_def, FreeAlgebra.lift_ι_apply]

end OrderedSymmetricDef

section NoncommDFT

private def algDft {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (ω : R) (a : Fin n → A) (j : Fin n) : A :=
  ∑ i : Fin n, algebraMap R A (ω ^ ((i : ℕ) * j)) * a i

private def algCyclicConv {A : Type*} [Semiring A] {n : ℕ} (a b : Fin n → A) (k : Fin n) : A :=
  ∑ i : Fin n, a i * b (k - i)

private theorem algDft_fin_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : R) (a : Fin 1 → A) : algDft ω a = a := by
  funext j
  simp [algDft, Fin.fin_one_eq_zero j]

private theorem sum_even_add_sum_odd {M : Type*} [AddCommMonoid M] {n m : ℕ} (hn : n = 2 * m)
    (f : Fin n → M) :
    ∑ i, f i = ∑ i : Fin m, f ⟨2 * i, by omega⟩ + ∑ i : Fin m, f ⟨2 * i + 1, by omega⟩ := by
  subst hn
  rw [← (finProdFinEquiv.trans (finCongr (mul_comm m 2))).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext ?_) <;>
    simp only [Equiv.trans_apply, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one] <;> ring

private theorem algDft_eq_add_of_lt {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n m : ℕ} (hn : n = 2 * m) (ω : R) (a : Fin n → A) (j : Fin n) (hj : (j : ℕ) < m) :
    algDft ω a j =
      algDft (ω ^ 2) (fun i : Fin m => a ⟨2 * i, by omega⟩) ⟨j, hj⟩ +
        algebraMap R A (ω ^ (j : ℕ)) *
          algDft (ω ^ 2) (fun i : Fin m => a ⟨2 * i + 1, by omega⟩) ⟨j, hj⟩ := by
  rw [algDft, sum_even_add_sum_odd hn, algDft, algDft, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · simp [pow_mul, mul_assoc]
  · rw [← mul_assoc, ← map_mul]
    congr 2
    rw [← pow_mul, ← pow_add]
    congr 1
    ring

private theorem algDft_eq_sub_of_le {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n m : ℕ} (hn : n = 2 * m) {ω : R} (hω : ω ^ m = -1) (a : Fin n → A) (j : Fin n)
    (hj : m ≤ (j : ℕ)) :
    algDft ω a j =
      algDft (ω ^ 2) (fun i : Fin m => a ⟨2 * i, by omega⟩) ⟨j - m, by omega⟩ +
        algebraMap R A (-(ω ^ ((j : ℕ) - m))) *
          algDft (ω ^ 2) (fun i : Fin m => a ⟨2 * i + 1, by omega⟩) ⟨j - m, by omega⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = d + m := ⟨j - m, by omega⟩
  rw [algDft, sum_even_add_sum_odd hn, algDft, algDft, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    simp only [hd, Nat.add_sub_cancel]
  · have hpow : ω ^ (2 * (i : ℕ) * (d + m)) = (ω ^ 2) ^ ((i : ℕ) * d) := by
      rw [show 2 * (i : ℕ) * (d + m) = 2 * ((i : ℕ) * d) + m * (2 * (i : ℕ)) by ring, pow_add,
        pow_mul ω m, hω, pow_mul (-1 : R) 2, neg_one_sq, one_pow, mul_one, pow_mul]
    rw [hpow]
  · rw [← mul_assoc, ← map_mul]
    congr 2
    have hpow : ω ^ ((2 * (i : ℕ) + 1) * (d + m)) = -(ω ^ d) * (ω ^ 2) ^ ((i : ℕ) * d) := by
      rw [show (2 * (i : ℕ) + 1) * (d + m) =
          d + 2 * ((i : ℕ) * d) + m * (2 * (i : ℕ)) + m by ring,
        pow_add, pow_add, pow_add, pow_mul ω m, hω, pow_mul (-1 : R) 2, neg_one_sq, one_pow,
        mul_one, pow_mul]
      ring
    exact hpow

private theorem pow_val_add {R : Type*} [CommRing R] {n : ℕ} {ω : R} (hω : ω ^ n = 1)
    (m i j : Fin n) :
    ω ^ (((m + i : Fin n) : ℕ) * j) = ω ^ ((m : ℕ) * j) * ω ^ ((i : ℕ) * j) := by
  rw [Fin.val_add, pow_eq_pow_mod _ hω, Nat.mod_mul_mod, ← pow_eq_pow_mod _ hω, add_mul, pow_add]

private theorem algDft_cyclicConv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n : ℕ} {ω : R} (hω : ω ^ n = 1) (a b : Fin n → A) (j : Fin n) :
    algDft ω (algCyclicConv a b) j = algDft ω a j * algDft ω b j := by
  rcases n with _ | n
  · exact j.elim0
  simp only [algDft, algCyclicConv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ x : Fin (n + 1), algebraMap R A (ω ^ ((x : ℕ) * j)) * (a i * b (x - i))
      = ∑ m : Fin (n + 1),
          algebraMap R A (ω ^ (((m + i : Fin (n + 1)) : ℕ) * j)) * (a i * b m) :=
        (Fintype.sum_equiv (Equiv.addRight i) _ _ fun m => by
          simp only [Equiv.coe_addRight, add_sub_cancel_right]).symm
    _ = ∑ m : Fin (n + 1),
          algebraMap R A (ω ^ ((i : ℕ) * j)) * a i *
            (algebraMap R A (ω ^ ((m : ℕ) * j)) * b m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcomm :
            algebraMap R A (ω ^ ((m : ℕ) * j)) * a i =
              a i * algebraMap R A (ω ^ ((m : ℕ) * j)) :=
          Algebra.commutes _ _
        rw [pow_val_add hω m i j, mul_comm (ω ^ ((m : ℕ) * j)), map_mul]
        calc
          (algebraMap R A (ω ^ ((i : ℕ) * j)) * algebraMap R A (ω ^ ((m : ℕ) * j))) *
              (a i * b m)
              = algebraMap R A (ω ^ ((i : ℕ) * j)) *
                  ((algebraMap R A (ω ^ ((m : ℕ) * j)) * a i) * b m) := by
                simp only [mul_assoc]
          _ = algebraMap R A (ω ^ ((i : ℕ) * j)) *
                  ((a i * algebraMap R A (ω ^ ((m : ℕ) * j))) * b m) := by
                rw [hcomm]
          _ = algebraMap R A (ω ^ ((i : ℕ) * j)) * a i *
                  (algebraMap R A (ω ^ ((m : ℕ) * j)) * b m) := by
                simp only [mul_assoc]

private theorem algDft_algDft_neg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n : ℕ} [NeZero n] {ω : R} (hω : IsPrincipalRoot ω n) (a : Fin n → A) (j : Fin n) :
    algDft ω (algDft ω a) (-j) = algebraMap R A (n : R) * a j := by
  have hdvd : ∀ i : Fin n, n ∣ (i : ℕ) + ((-j : Fin n) : ℕ) ↔ i = j := fun i => by
    rw [Nat.dvd_iff_mod_eq_zero, ← Fin.val_add, Fin.val_eq_zero_iff, add_neg_eq_zero]
  have hinner : ∀ i : Fin n,
      ∑ l : Fin n, algebraMap R A (ω ^ ((l : ℕ) * (-j : Fin n))) *
        (algebraMap R A (ω ^ ((i : ℕ) * l)) * a i) =
      algebraMap R A (∑ l ∈ Finset.range n, (ω ^ ((i : ℕ) + (-j : Fin n))) ^ l) * a i := by
    intro i
    rw [map_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ← map_mul, ← pow_mul, ← pow_add]
    congr 2
    ring
  simp only [algDft, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hinner, hω.geom_sum_pow, hdvd]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem algCyclicConv_coeff {A : Type*} [Semiring A] {n : ℕ} {p q : Polynomial A}
    (hpq : p.natDegree + q.natDegree < n) (k : Fin n) :
    algCyclicConv (fun i : Fin n => p.coeff i) (fun i : Fin n => q.coeff i) k =
      (p * q).coeff k := by
  have hsub : ∀ i : Fin n,
      ((k - i : Fin n) : ℕ) = if (i : ℕ) ≤ k then (k : ℕ) - i else n - i + k := fun i => by
    rw [Fin.val_sub]
    split_ifs with h
    · rw [show n - (i : ℕ) + k = (k - i) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hL : algCyclicConv (fun i : Fin n => p.coeff i) (fun i : Fin n => q.coeff i) k =
      ∑ i ∈ Finset.range n,
        p.coeff i * q.coeff (if i ≤ (k : ℕ) then (k : ℕ) - i else n - i + k) := by
    rw [algCyclicConv, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [hsub]
  rw [hL, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_add_sum_Ico _ (show (k : ℕ) + 1 ≤ n by omega),
    Finset.sum_eq_zero (s := Finset.Ico _ _) fun i hi => ?_, add_zero]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ite_eq_left (by omega)]
  · rw [Finset.mem_Ico] at hi
    rw [ite_eq_right (by omega)]
    by_cases hp : i ≤ p.natDegree
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

end NoncommDFT

section Circuits

open scoped Complex

private def synDegWith (K : Type*) {n g : ℕ} (init : Fin n → ℕ)
    (p : Program (arithSignature K) n g) (w : Wire n g) : ℕ :=
  p.trace (synDegInterpretation K) init w

private theorem synDegWith_eq_wireSynDeg {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    synDegWith K (fun _ => 1) p w = wireSynDeg p w := rfl

private theorem synDegWith_mono {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {d₁ d₂ : Fin n → ℕ} (hd : ∀ i, d₁ i ≤ d₂ i) (w : Wire n g) :
    synDegWith K d₁ p w ≤ synDegWith K d₂ p w :=
  p.trace_rel (· ≤ ·) hd (fun k _ _ hab => synDegInterpretation_mono (p.lines k).op hab) w

private theorem synDegWith_mapInputs {K : Type*} {n m g : ℕ} (f : Fin n → Fin m)
    (init : Fin m → ℕ) (p : Program (arithSignature K) n g) (w : Wire n g) :
    synDegWith K init (p.mapInputs f) (w.mapInputs f) = synDegWith K (init ∘ f) p w := by
  simp [synDegWith, Program.trace]

private theorem synDegWith_mapInputs' {K : Type*} {n m k : ℕ} (f : Fin n → Fin m)
    (init : Fin m → ℕ) (c : Circuit (arithSignature K) n k) (o : Fin k) :
    synDegWith K init (c.mapInputs f).program ((c.mapInputs f).outputs o) =
      synDegWith K (init ∘ f) c.program (c.outputs o) := by
  rw [Circuit.mapInputs_program, Circuit.mapInputs_outputs, Function.comp_apply]
  exact synDegWith_mapInputs f init c.program (c.outputs o)

private noncomputable def butterflyCircuit (c : ℂ) : Circuit (arithSignature ℂ) 2 2 where
  size := 6
  program :=
    let p0 : Program (arithSignature ℂ) 2 0 := .empty
    let p1 : Program (arithSignature ℂ) 2 1 := p0.gate ⟨ArithOp.const c, finZeroElim⟩
    let p2 : Program (arithSignature ℂ) 2 2 :=
      p1.gate ⟨ArithOp.mul, ![Wire.gate 0, Wire.input 1]⟩
    let p3 : Program (arithSignature ℂ) 2 3 :=
      p2.gate ⟨ArithOp.add, ![Wire.input 0, Wire.gate 1]⟩
    let p4 : Program (arithSignature ℂ) 2 4 := p3.gate ⟨ArithOp.const (-c), finZeroElim⟩
    let p5 : Program (arithSignature ℂ) 2 5 :=
      p4.gate ⟨ArithOp.mul, ![Wire.gate 3, Wire.input 1]⟩
    p5.gate ⟨ArithOp.add, ![Wire.input 0, Wire.gate 4]⟩
  outputs := ![Wire.gate 2, Wire.gate 5]

private noncomputable def butterflyCircuitVal {U : Type*} (I : Interpretation (arithSignature ℂ) U)
    (c : ℂ) (x : Fin 2 → U) : Wire 2 6 → U
  | .input i => x i
  | .gate ⟨0, _⟩ => I (.const c) finZeroElim
  | .gate ⟨1, _⟩ => I .mul ![I (.const c) finZeroElim, x 1]
  | .gate ⟨2, _⟩ => I .add ![x 0, I .mul ![I (.const c) finZeroElim, x 1]]
  | .gate ⟨3, _⟩ => I (.const (-c)) finZeroElim
  | .gate ⟨4, _⟩ => I .mul ![I (.const (-c)) finZeroElim, x 1]
  | .gate ⟨5, _⟩ => I .add ![x 0, I .mul ![I (.const (-c)) finZeroElim, x 1]]

private theorem butterflyCircuit_trace {U : Type*} (I : Interpretation (arithSignature ℂ) U)
    (c : ℂ) (x : Fin 2 → U) :
    (butterflyCircuit c).program.trace I x = butterflyCircuitVal I c x := by
  symm
  refine Program.eq_trace_of_forall_gate (fun _ => rfl) (fun k => ?_)
  dsimp only [butterflyCircuit]
  fin_cases k <;>
    exact congrArg (I _) (funext fun a => by first | exact a.elim0 | (fin_cases a <;> rfl))

private theorem butterflyCircuit_eval {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ)
    (x : Fin 2 → A) :
    (butterflyCircuit c).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) x =
      ![x 0 + algebraMap ℂ A c * x 1, x 0 + algebraMap ℂ A (-c) * x 1] := by
  funext i
  dsimp only [Circuit.eval]
  rw [butterflyCircuit_trace]
  dsimp only [butterflyCircuit]
  fin_cases i <;> simp [butterflyCircuitVal, arithInterpretationWith]

private theorem butterflyCircuit_synDeg (c : ℂ) (init : Fin 2 → ℕ) (i : Fin 2) :
    synDegWith ℂ init (butterflyCircuit c).program ((butterflyCircuit c).outputs i) ≤
      max (init 0) (init 1) := by
  dsimp only [synDegWith]
  rw [butterflyCircuit_trace]
  dsimp only [butterflyCircuit]
  fin_cases i <;>
    simp [butterflyCircuitVal, synDegInterpretation_add, synDegInterpretation_mul]

private noncomputable def butterflyRange (m : ℕ) (w : ℕ → ℂ) :
    (r : ℕ) → r ≤ 2 ^ m → Circuit (arithSignature ℂ) (2 ^ m + 2 ^ m) (2 * r)
  | 0, _ => Circuit.wiring (arithSignature ℂ) finZeroElim
  | r + 1, hr =>
    let prev := butterflyRange m w r (by omega)
    let pair : Fin 2 → Fin (2 ^ m + 2 ^ m) :=
      ![Fin.castAdd (2 ^ m) ⟨r, hr⟩, Fin.natAdd (2 ^ m) ⟨r, hr⟩]
    let step := (butterflyCircuit (w r)).mapInputs pair
    (prev.append step).comapOutputs (finCongr (by ring))

private theorem size_butterflyRange (m : ℕ) (w : ℕ → ℂ) (r : ℕ) (hr : r ≤ 2 ^ m) :
    (butterflyRange m w r hr).size = 6 * r := by
  induction r with
  | zero => simp [butterflyRange]
  | succ r ih =>
    simp only [butterflyRange, Circuit.comapOutputs_size, Circuit.size_append,
      Circuit.mapInputs_size, ih (by omega), butterflyCircuit]
    ring

private theorem eval_butterflyRange {A : Type*} [Ring A] [Algebra ℂ A] (m : ℕ) (w : ℕ → ℂ)
    (r : ℕ) (hr : r ≤ 2 ^ m) (x : Fin (2 ^ m + 2 ^ m) → A) (j : Fin r) :
    let e := (butterflyRange m w r hr).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) x
    e ⟨2 * j, by omega⟩ = x (Fin.castAdd (2 ^ m) ⟨j, by omega⟩) +
        algebraMap ℂ A (w j) * x (Fin.natAdd (2 ^ m) ⟨j, by omega⟩) ∧
      e ⟨2 * j + 1, by omega⟩ = x (Fin.castAdd (2 ^ m) ⟨j, by omega⟩) +
        algebraMap ℂ A (-(w j)) * x (Fin.natAdd (2 ^ m) ⟨j, by omega⟩) := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    intro e
    dsimp only [e, butterflyRange]
    rw [Circuit.eval_comapOutputs, Circuit.eval_append]
    by_cases hj : (j : ℕ) < r
    · have ihj := ih (by omega) ⟨j, hj⟩
      have h0 : ∀ h : 2 * (r + 1) = 2 * r + 2,
          finCongr h ⟨2 * j, by omega⟩ = Fin.castAdd 2 ⟨2 * j, by omega⟩ :=
        fun _ => Fin.ext rfl
      have h1 : ∀ h : 2 * (r + 1) = 2 * r + 2,
          finCongr h ⟨2 * j + 1, by omega⟩ = Fin.castAdd 2 ⟨2 * j + 1, by omega⟩ :=
        fun _ => Fin.ext rfl
      constructor
      · rw [Function.comp_apply, h0 _, Fin.append_left]
        exact ihj.1
      · rw [Function.comp_apply, h1 _, Fin.append_left]
        exact ihj.2
    · have hjr : (j : ℕ) = r := by omega
      have h0 : ∀ h : 2 * (r + 1) = 2 * r + 2,
          finCongr h ⟨2 * j, by omega⟩ = Fin.natAdd (2 * r) 0 :=
        fun _ => Fin.ext (by simp [hjr])
      have h1 : ∀ h : 2 * (r + 1) = 2 * r + 2,
          finCongr h ⟨2 * j + 1, by omega⟩ = Fin.natAdd (2 * r) 1 :=
        fun _ => Fin.ext (by simp [hjr])
      constructor
      · rw [Function.comp_apply, h0 _, Fin.append_right, Circuit.eval_mapInputs,
          butterflyCircuit_eval]
        simp [hjr]
      · rw [Function.comp_apply, h1 _, Fin.append_right, Circuit.eval_mapInputs,
          butterflyCircuit_eval]
        simp [hjr]

private noncomputable def butterflyLayer (m : ℕ) (w : ℕ → ℂ) :
    Circuit (arithSignature ℂ) (2 ^ m + 2 ^ m) (2 ^ (m + 1)) :=
  (butterflyRange m w (2 ^ m) le_rfl).comapOutputs fun i =>
    if h : (i : ℕ) < 2 ^ m then ⟨2 * i, by rw [Nat.pow_succ'] at *; omega⟩
    else ⟨2 * (i - 2 ^ m) + 1, by have := i.isLt; rw [Nat.pow_succ'] at *; omega⟩

private noncomputable def fftCircuit : (m : ℕ) → (ℕ → ℂ) →
    Circuit (arithSignature ℂ) (2 ^ m) (2 ^ m)
  | 0, _ => Circuit.id (arithSignature ℂ) 1
  | m + 1, w =>
    let fe : Fin (2 ^ m) → Fin (2 ^ (m + 1)) := fun i => ⟨2 * i, by rw [Nat.pow_succ']; omega⟩
    let fo : Fin (2 ^ m) → Fin (2 ^ (m + 1)) :=
      fun i => ⟨2 * i + 1, by rw [Nat.pow_succ']; omega⟩
    let ce := (fftCircuit m fun j => w (2 * j)).mapInputs fe
    let co := (fftCircuit m fun j => w (2 * j)).mapInputs fo
    (butterflyLayer m w).comp (ce.append co)

private theorem size_fftCircuit (m : ℕ) (w : ℕ → ℂ) :
    (fftCircuit m w).size = 3 * m * 2 ^ m := by
  induction m generalizing w with
  | zero => simp [fftCircuit]
  | succ m ih =>
    simp only [fftCircuit, Circuit.size_comp, Circuit.size_append, Circuit.mapInputs_size, ih,
      butterflyLayer, Circuit.comapOutputs_size, size_butterflyRange]
    rw [Nat.pow_succ']
    ring

private theorem eval_fftCircuit {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} {ω : ℂ}
    {w : ℕ → ℂ} (hw : ∀ j < 2 ^ k, w j = ω ^ j) (hω : ω ^ 2 ^ k = -1)
    (x : Fin (2 ^ (k + 1)) → A) :
    (fftCircuit (k + 1) w).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) x =
      algDft ω x := by
  induction k generalizing ω w with
  | zero =>
    funext i
    simp only [fftCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
      Circuit.eval_wiring, butterflyLayer, Circuit.eval_comapOutputs, Function.comp_apply,
      Function.comp_id]
    have hbf0 := eval_butterflyRange 0 w 1 le_rfl
      (Fin.append (x ∘ fun i : Fin 1 => ⟨2 * i, by omega⟩)
        (x ∘ fun i : Fin 1 => ⟨2 * i + 1, by omega⟩)) 0
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, Fin.val_zero, mul_zero,
      zero_add] at hbf0
    have hω1 : ω = -1 := by simpa using hω
    fin_cases i
    · simp only [Nat.pow_zero, Nat.zero_lt_one, ↓reduceDIte, mul_zero]
      rw [hbf0.1]
      simp [algDft, Fin.sum_univ_two, hw 0 (by omega)]
    · simp only [Nat.pow_zero, lt_self_iff_false, ↓reduceDIte, Nat.sub_self, mul_zero, zero_add]
      rw [hbf0.2]
      simp [algDft, Fin.sum_univ_two, hw 0 (by omega), hω1]
  | succ k ih =>
    funext i
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hw' : ∀ j < 2 ^ k, w (2 * j) = (ω ^ 2) ^ j := fun j hj => by
      rw [hw _ (by rw [pow_succ]; omega), pow_mul]
    have hω' : (ω ^ 2) ^ 2 ^ k = -1 := by rw [← pow_mul, ← pow_succ', hω]
    let xe : Fin (2 ^ (k + 1)) → A := fun j => x ⟨2 * j, by have := j.isLt; omega⟩
    let xo : Fin (2 ^ (k + 1)) → A := fun j => x ⟨2 * j + 1, by have := j.isLt; omega⟩
    have ihe := ih hw' hω' xe
    have iho := ih hw' hω' xo
    conv_lhs => unfold fftCircuit
    dsimp only [butterflyLayer]
    rw [Circuit.eval_comp, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append,
      Circuit.eval_mapInputs, Circuit.eval_mapInputs]
    have hxe : x ∘ (fun j : Fin (2 ^ (k + 1)) => ⟨2 * j, by have := j.isLt; omega⟩) = xe := rfl
    have hxo :
        x ∘ (fun j : Fin (2 ^ (k + 1)) => ⟨2 * j + 1, by have := j.isLt; omega⟩) = xo := rfl
    rw [hxe, hxo, ihe, iho]
    split_ifs with hi
    · rw [algDft_eq_add_of_lt (@Nat.pow_succ' 2 (k + 1)) ω x i hi]
      have hbf := (eval_butterflyRange (k + 1) w (2 ^ (k + 1)) le_rfl
        (Fin.append (algDft (ω ^ 2) xe) (algDft (ω ^ 2) xo)) ⟨i, hi⟩).1
      rw [Fin.append_left, Fin.append_right] at hbf
      simpa [hw (i : ℕ) hi] using hbf
    · rw [algDft_eq_sub_of_le (@Nat.pow_succ' 2 (k + 1)) hω x i (by omega)]
      have hbf := (eval_butterflyRange (k + 1) w (2 ^ (k + 1)) le_rfl
        (Fin.append (algDft (ω ^ 2) xe) (algDft (ω ^ 2) xo))
        ⟨i - 2 ^ (k + 1), by have := i.isLt; omega⟩).2
      rw [Fin.append_left, Fin.append_right] at hbf
      simpa [hw (i - 2 ^ (k + 1)) (by have := i.isLt; omega)] using hbf

private noncomputable def scaleGate (c : ℂ) : Circuit (arithSignature ℂ) 1 1 where
  size := 2
  program :=
    let p0 : Program (arithSignature ℂ) 1 0 := .empty
    let p1 := p0.gate ⟨.const c, finZeroElim⟩
    p1.gate ⟨.mul, ![.gate ⟨0, by omega⟩, .input 0]⟩
  outputs := ![.gate 1]

private noncomputable def scaleGateVal {U : Type*} (I : Interpretation (arithSignature ℂ) U)
    (c : ℂ) (x : Fin 1 → U) : Wire 1 2 → U
  | .input i => x i
  | .gate ⟨0, _⟩ => I (.const c) finZeroElim
  | .gate ⟨1, _⟩ => I .mul ![I (.const c) finZeroElim, x 0]

private theorem scaleGate_trace {U : Type*} (I : Interpretation (arithSignature ℂ) U)
    (c : ℂ) (x : Fin 1 → U) :
    (scaleGate c).program.trace I x = scaleGateVal I c x := by
  symm
  refine Program.eq_trace_of_forall_gate (fun _ => rfl) (fun k => ?_)
  dsimp only [scaleGate]
  fin_cases k <;>
    exact congrArg (I _) (funext fun a => by first | exact a.elim0 | (fin_cases a <;> rfl))

private noncomputable def scaleRange (m : ℕ) (c : ℂ) :
    (r : ℕ) → r ≤ m → Circuit (arithSignature ℂ) m r
  | 0, _ => Circuit.wiring (arithSignature ℂ) finZeroElim
  | r + 1, hr =>
    let prev := scaleRange m c r (by omega)
    let step := (scaleGate c).mapInputs (fun _ => ⟨r, hr⟩)
    prev.append step

private theorem size_scaleRange (m : ℕ) (c : ℂ) (r : ℕ) (hr : r ≤ m) :
    (scaleRange m c r hr).size = 2 * r := by
  induction r with
  | zero => simp [scaleRange]
  | succ r ih =>
    simp only [scaleRange, Circuit.size_append, Circuit.mapInputs_size, ih (by omega), scaleGate]
    ring

private theorem eval_scaleRange {A : Type*} [Ring A] [Algebra ℂ A] (m : ℕ) (c : ℂ)
    (r : ℕ) (hr : r ≤ m) (x : Fin m → A) (j : Fin r) :
    (scaleRange m c r hr).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) x j =
      algebraMap ℂ A c * x ⟨j, by omega⟩ := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    simp only [scaleRange, Circuit.eval_append, Circuit.eval_mapInputs]
    by_cases hj : (j : ℕ) < r
    · have hjeq : j = Fin.castAdd 1 ⟨j, hj⟩ := Fin.ext rfl
      rw [hjeq, Fin.append_left]
      exact ih (by omega) ⟨j, hj⟩
    · have hjr : (j : ℕ) = r := by omega
      have hjeq : j = Fin.natAdd r 0 := Fin.ext (by simp [hjr])
      rw [hjeq, Fin.append_right]
      dsimp only [Circuit.eval]
      rw [scaleGate_trace]
      dsimp only [scaleGate]
      simp [scaleGateVal, arithInterpretationWith]

private noncomputable def ifftCircuit (m : ℕ) (w : ℕ → ℂ) (nInv : ℂ) :
    Circuit (arithSignature ℂ) (2 ^ m) (2 ^ m) :=
  let f := fftCircuit m w
  let negPerm : Circuit (arithSignature ℂ) (2 ^ m) (2 ^ m) :=
    Circuit.wiring (arithSignature ℂ) (fun j => -j)
  (scaleRange (2 ^ m) nInv (2 ^ m) le_rfl).comp (negPerm.comp f)

private theorem size_ifftCircuit (m : ℕ) (w : ℕ → ℂ) (nInv : ℂ) :
    (ifftCircuit m w nInv).size = (3 * m + 2) * 2 ^ m := by
  simp only [ifftCircuit, Circuit.size_comp, Circuit.size_wiring, size_fftCircuit,
    size_scaleRange]
  ring

private theorem eval_ifftCircuit_algDft {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ}
    {ω nInv : ℂ} {w : ℕ → ℂ} (hw : ∀ j < 2 ^ k, w j = ω ^ j) (hω : ω ^ 2 ^ k = -1)
    (hnInv : nInv * (2 ^ (k + 1) : ℂ) = 1) (x : Fin (2 ^ (k + 1)) → A) :
    (ifftCircuit (k + 1) w nInv).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) (algDft ω x) =
      x := by
  funext j
  simp only [ifftCircuit, Circuit.eval_comp, eval_scaleRange, Circuit.eval_wiring,
    Function.comp_apply, eval_fftCircuit hw hω]
  have hp : IsPrincipalRoot ω (2 ^ (k + 1)) := IsPrincipalRoot.of_pow_two_pow_eq_neg_one hω
  rw [algDft_algDft_neg hp x j, ← mul_assoc, ← map_mul, Nat.cast_pow, Nat.cast_ofNat, hnInv,
    map_one, one_mul]

private noncomputable def mulGate : Circuit (arithSignature ℂ) 2 1 where
  size := 1
  program := Program.empty.gate ⟨.mul, ![.input 0, .input 1]⟩
  outputs := ![.gate 0]

private theorem mulGate_trace {U : Type*} (I : Interpretation (arithSignature ℂ) U)
    (x : Fin 2 → U) :
    mulGate.program.trace I x = fun w => match w with
      | .input i => x i | .gate _ => I .mul ![x 0, x 1] := by
  symm
  refine Program.eq_trace_of_forall_gate (fun _ => rfl) fun k => ?_
  fin_cases k
  exact congrArg (I .mul) (funext fun a => by fin_cases a <;> rfl)

private noncomputable def pointwiseMulRange (m : ℕ) :
    (r : ℕ) → r ≤ m → Circuit (arithSignature ℂ) (m + m) r
  | 0, _ => Circuit.wiring (arithSignature ℂ) finZeroElim
  | r + 1, hr =>
    let prev := pointwiseMulRange m r (by omega)
    let step := mulGate.mapInputs ![Fin.castAdd m ⟨r, hr⟩, Fin.natAdd m ⟨r, hr⟩]
    prev.append step

private theorem size_pointwiseMulRange (m r : ℕ) (hr : r ≤ m) :
    (pointwiseMulRange m r hr).size = r := by
  induction r with
  | zero => simp [pointwiseMulRange]
  | succ r ih =>
    simp [pointwiseMulRange, ih (by omega), mulGate]

private theorem eval_pointwiseMulRange {A : Type*} [Ring A] [Algebra ℂ A] (m r : ℕ) (hr : r ≤ m)
    (x : Fin (m + m) → A) (j : Fin r) :
    (pointwiseMulRange m r hr).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) x j =
      x (Fin.castAdd m ⟨j, by omega⟩) * x (Fin.natAdd m ⟨j, by omega⟩) := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    simp only [pointwiseMulRange, Circuit.eval_append, Circuit.eval_mapInputs]
    by_cases hj : (j : ℕ) < r
    · have hjeq : j = Fin.castAdd 1 ⟨j, hj⟩ := Fin.ext rfl
      rw [hjeq, Fin.append_left]
      exact ih (by omega) ⟨j, hj⟩
    · have hjr : (j : ℕ) = r := by omega
      have hjeq : j = Fin.natAdd r 0 := Fin.ext (by simp [hjr])
      rw [hjeq, Fin.append_right]
      dsimp only [Circuit.eval]
      rw [mulGate_trace]
      dsimp only [mulGate]
      simp [arithInterpretationWith]

private noncomputable def padCircuit (a b : ℕ) : Circuit (arithSignature ℂ) a b where
  size := 1
  program := Program.empty.gate ⟨.const 0, finZeroElim⟩
  outputs i := if h : (i : ℕ) < a then .input ⟨i, h⟩ else .gate 0

private theorem padCircuit_trace {U : Type*} (I : Interpretation (arithSignature ℂ) U)
    (a b : ℕ) (x : Fin a → U) :
    (padCircuit a b).program.trace I x = fun w => match w with
      | .input i => x i | .gate _ => I (.const 0) finZeroElim := by
  symm
  refine Program.eq_trace_of_forall_gate (fun _ => rfl) fun k => ?_
  fin_cases k
  exact congrArg (I (.const 0)) (funext fun i => i.elim0)

private theorem eval_padCircuit {A : Type*} [Ring A] [Algebra ℂ A] (a b : ℕ)
    (x : Fin a → A) (i : Fin b) :
    (padCircuit a b).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) x i =
      if h : (i : ℕ) < a then x ⟨i, h⟩ else 0 := by
  change (padCircuit a b).program.trace _ x ((padCircuit a b).outputs i) = _
  rw [padCircuit_trace]
  dsimp only [padCircuit]
  split_ifs <;> simp [arithInterpretationWith]

private def osFE (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))⟩

private def osFO (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i, by have := i.isLt; rw [Nat.pow_succ']; omega⟩

/-- Explicit `O(n log² n)`-size circuit of syntactic degree `n = 2^k` computing all ordered
symmetric polynomials `{OS_{2^k}^m}_{m=0}^{2^k}` as coefficients of `∏_{i=0}^{2^k-1} (x_i + t)`. -/
noncomputable def osCircuit : (k : ℕ) → Circuit (arithSignature ℂ) (2 ^ k) (2 ^ k + 1)
  | 0 =>
    { size := 1
      program := Program.empty.gate ⟨.const 1, finZeroElim⟩
      outputs := ![.input 0, .gate 0] }
  | k + 1 =>
    let n : ℕ := 2 ^ k
    let N : ℕ := 2 ^ (k + 2)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    let w : ℕ → ℂ := fun j => ω ^ j
    let cA := (osCircuit k).mapInputs (osFE k)
    let cB := (osCircuit k).mapInputs (osFO k)
    let padA := (padCircuit (n + 1) N).comp cA
    let padB := (padCircuit (n + 1) N).comp cB
    let fA := (fftCircuit (k + 2) w).comp padA
    let fB := (fftCircuit (k + 2) w).comp padB
    let prod := (pointwiseMulRange N N le_rfl).comp (fA.append fB)
    let inv := (ifftCircuit (k + 2) w ((N : ℂ)⁻¹)).comp prod
    let tr : Circuit (arithSignature ℂ) N (2 ^ (k + 1) + 1) :=
      Circuit.wiring (arithSignature ℂ) fun i => ⟨i, by
        have := i.isLt
        have hn1 : 1 ≤ n := Nat.one_le_two_pow
        have h1 : 2 ^ (k + 1) = 2 * n := by simp [n]; ring
        have h2 : N = 4 * n := by simp [N, n]; ring
        omega⟩
    tr.comp inv

theorem size_osCircuit_le (k : ℕ) :
    (osCircuit k).size ≤ 20 * 2 ^ k * (k + 1) ^ 2 := by
  induction k with
  | zero =>
    dsimp only [osCircuit]
    norm_num
  | succ k ih =>
    have hrec : (osCircuit (k + 1)).size =
        2 * (osCircuit k).size + 2 + 2 * (3 * (k + 2) * 2 ^ (k + 2)) + 2 ^ (k + 2) +
          (3 * (k + 2) + 2) * 2 ^ (k + 2) := by
      dsimp only [osCircuit]
      simp only [Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
        Circuit.mapInputs_size, padCircuit, size_fftCircuit, size_pointwiseMulRange,
        size_ifftCircuit]
      ring
    rw [hrec]
    have h1 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [h1, h2]
    nlinarith

theorem isBigO_size_osCircuit :
    (fun k : ℕ => ((osCircuit k).size : ℝ)) =O[Filter.atTop]
      (fun k : ℕ => (2 ^ k : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 20 (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcast : ((osCircuit k).size : ℝ) ≤ ((20 * 2 ^ k * (k + 1) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (size_osCircuit_le k)
  push_cast at hcast
  linarith

end Circuits

section CorrectnessAndSyntacticDegree

open scoped Complex

private theorem synDegWith_append_castAdd {K : Type*} {n k g₁ g₂ : ℕ}
    (p : Program (arithSignature K) n g₁) (feed : Fin k → Wire n g₁)
    (q : Program (arithSignature K) k g₂) (init : Fin n → ℕ) (w : Wire n g₁) :
    synDegWith K init (p.append feed q) (w.castAdd g₂) = synDegWith K init p w :=
  Program.trace_append_castAdd p feed (synDegInterpretation K) init q w

private theorem synDegWith_append_appendedWire {K : Type*} {n k g₁ g₂ : ℕ}
    (p : Program (arithSignature K) n g₁) (feed : Fin k → Wire n g₁)
    (q : Program (arithSignature K) k g₂) (init : Fin n → ℕ) (w : Wire k g₂) :
    synDegWith K init (p.append feed q) (Program.appendedWire feed w) =
      synDegWith K (fun i => synDegWith K init p (feed i)) q w :=
  Program.trace_append_appendedWire p feed (synDegInterpretation K) init q w

private theorem synDegWith_butterflyRange {m : ℕ} (w : ℕ → ℂ) (r : ℕ) (hr : r ≤ 2 ^ m)
    (init : Fin (2 ^ m + 2 ^ m) → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D) :
    ∀ i : Fin (2 * r), synDegWith ℂ init (butterflyRange m w r hr).program
      ((butterflyRange m w r hr).outputs i) ≤ D := by
  induction r with
  | zero =>
    intro i
    exact i.elim0
  | succ r ih =>
    intro i
    change (butterflyRange m w (r + 1) hr).eval (synDegInterpretation ℂ) init i ≤ D
    dsimp only [butterflyRange]
    rw [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append]
    generalize (finCongr (by ring : 2 * (r + 1) = 2 * r + 2) i) = idx
    induction idx using Fin.addCases with
    | left l =>
      rw [Fin.append_left]
      exact ih (by omega) l
    | right l =>
      rw [Fin.append_right, Circuit.eval_mapInputs]
      exact (butterflyCircuit_synDeg (w r) _ l).trans (max_le (hinit _) (hinit _))

private theorem synDegWith_fftCircuit (m : ℕ) (w : ℕ → ℂ)
    (init : Fin (2 ^ m) → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D) :
    ∀ i : Fin (2 ^ m), synDegWith ℂ init (fftCircuit m w).program ((fftCircuit m w).outputs i) ≤
      D := by
  induction m generalizing w with
  | zero =>
    intro i
    simpa [fftCircuit, synDegWith] using hinit i
  | succ m ih =>
    intro i
    change (fftCircuit (m + 1) w).eval (synDegInterpretation ℂ) init i ≤ D
    dsimp only [fftCircuit, butterflyLayer]
    rw [Circuit.eval_comp, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append,
      Circuit.eval_mapInputs, Circuit.eval_mapInputs]
    refine synDegWith_butterflyRange w (2 ^ m) le_rfl _ D (fun j => ?_) _
    induction j using Fin.addCases with
    | left l =>
      rw [Fin.append_left]
      exact ih _ _ (fun a => hinit _) l
    | right l =>
      rw [Fin.append_right]
      exact ih _ _ (fun a => hinit _) l

private theorem synDegWith_scaleRange (m : ℕ) (c : ℂ) (r : ℕ) (hr : r ≤ m)
    (init : Fin m → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D) :
    ∀ i : Fin r, synDegWith ℂ init (scaleRange m c r hr).program
      ((scaleRange m c r hr).outputs i) ≤ D := by
  induction r with
  | zero =>
    intro i
    exact i.elim0
  | succ r ih =>
    intro i
    change (scaleRange m c (r + 1) hr).eval (synDegInterpretation ℂ) init i ≤ D
    dsimp only [scaleRange]
    rw [Circuit.eval_append]
    induction i using Fin.addCases with
    | left l =>
      rw [Fin.append_left]
      exact ih (by omega) l
    | right l =>
      rw [Fin.append_right, Circuit.eval_mapInputs]
      dsimp only [Circuit.eval]
      rw [scaleGate_trace]
      dsimp only [scaleGate]
      fin_cases l
      simp [scaleGateVal, hinit ⟨r, hr⟩]

private theorem synDegWith_ifftCircuit (m : ℕ) (w : ℕ → ℂ) (nInv : ℂ)
    (init : Fin (2 ^ m) → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D) :
    ∀ i : Fin (2 ^ m), synDegWith ℂ init (ifftCircuit m w nInv).program
      ((ifftCircuit m w nInv).outputs i) ≤ D := by
  intro i
  change (ifftCircuit m w nInv).eval (synDegInterpretation ℂ) init i ≤ D
  dsimp only [ifftCircuit]
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring]
  exact synDegWith_scaleRange (2 ^ m) nInv (2 ^ m) le_rfl _ D
    (fun j => synDegWith_fftCircuit m w init D hinit (-j)) i

private theorem synDegWith_pointwiseMulRange (m r : ℕ) (hr : r ≤ m)
    (init : Fin (m + m) → ℕ) (D₁ D₂ : ℕ)
    (h1 : ∀ i : Fin m, init (Fin.castAdd m i) ≤ D₁)
    (h2 : ∀ i : Fin m, init (Fin.natAdd m i) ≤ D₂) :
    ∀ i : Fin r, synDegWith ℂ init (pointwiseMulRange m r hr).program
      ((pointwiseMulRange m r hr).outputs i) ≤ D₁ + D₂ := by
  induction r with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    intro i
    change (pointwiseMulRange m (r + 1) hr).eval (synDegInterpretation ℂ) init i ≤ D₁ + D₂
    dsimp only [pointwiseMulRange]
    rw [Circuit.eval_append]
    induction i using Fin.addCases with
    | left l => rw [Fin.append_left]; exact ih (by omega) l
    | right l =>
      rw [Fin.append_right, Circuit.eval_mapInputs]
      dsimp only [Circuit.eval]
      rw [mulGate_trace]
      dsimp only [mulGate]
      fin_cases l
      simp only [synDegInterpretation_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Nat.add_le_add (h1 ⟨r, hr⟩) (h2 ⟨r, hr⟩)

private theorem synDegWith_padCircuit (a b : ℕ) (init : Fin a →
    ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D) :
    ∀ i : Fin b, synDegWith ℂ init (padCircuit a b).program
      ((padCircuit a b).outputs i) ≤ D := by
  intro i
  change (padCircuit a b).program.trace _ init ((padCircuit a b).outputs i) ≤ D
  rw [padCircuit_trace]
  dsimp only [padCircuit]
  split_ifs with h
  · exact hinit ⟨i, h⟩
  · simp

private theorem synDegWith_append_le {K : Type*} {n k g₁ g₂ : ℕ}
    {p : Program (arithSignature K) n g₁} {feed : Fin k → Wire n g₁}
    {q : Program (arithSignature K) k g₂} {init : Fin n → ℕ} {D : ℕ}
    (hp : ∀ w, synDegWith K init p w ≤ D)
    (hq : ∀ w, synDegWith K (fun i => synDegWith K init p (feed i)) q w ≤ D)
    (w : Wire n (g₁ + g₂)) :
    synDegWith K init (p.append feed q) w ≤ D := by
  cases w with
  | input i => simpa [synDegWith] using hp (.input i)
  | gate j =>
    induction j using Fin.addCases with
    | left j₁ =>
      change synDegWith K init (p.append feed q) ((Wire.gate j₁).castAdd g₂) ≤ D
      rw [synDegWith_append_castAdd]; exact hp (.gate j₁)
    | right j₂ =>
      change synDegWith K init (p.append feed q) (Program.appendedWire feed (.gate j₂)) ≤ D
      rw [synDegWith_append_appendedWire]; exact hq (.gate j₂)

private theorem synDegWith_circuit_append {K : Type*} {n m₁ m₂ : ℕ}
    {c₁ : Circuit (arithSignature K) n m₁} {c₂ : Circuit (arithSignature K) n m₂}
    {init : Fin n → ℕ} {D : ℕ}
    (h1 : ∀ w, synDegWith K init c₁.program w ≤ D)
    (h2 : ∀ w, synDegWith K init c₂.program w ≤ D)
    (w : Wire n (c₁.append c₂).size) :
    synDegWith K init (c₁.append c₂).program w ≤ D :=
  synDegWith_append_le h1 (fun v => by
    cases v with
    | input i => dsimp only [synDegWith]; rw [Program.trace_input]; exact h1 (.input i)
    | gate j => exact h2 (.gate j)) w

private theorem synDegWith_circuit_comp {K : Type*} {n k m : ℕ}
    {c₁ : Circuit (arithSignature K) n k} {c₂ : Circuit (arithSignature K) k m}
    {init : Fin n → ℕ} {D : ℕ}
    (h1 : ∀ w, synDegWith K init c₁.program w ≤ D)
    (h2 : ∀ w, synDegWith K (fun i => synDegWith K init c₁.program (c₁.outputs i))
      c₂.program w ≤ D)
    (w : Wire n (c₂.comp c₁).size) :
    synDegWith K init (c₂.comp c₁).program w ≤ D :=
  synDegWith_append_le h1 h2 w

private theorem synDegWith_comp_out {K : Type*} {n k m : ℕ}
    (c₁ : Circuit (arithSignature K) n k) (c₂ : Circuit (arithSignature K) k m)
    (init : Fin n → ℕ) (o : Fin m) :
    synDegWith K init (c₂.comp c₁).program ((c₂.comp c₁).outputs o) =
      synDegWith K (fun i => synDegWith K init c₁.program (c₁.outputs i))
        c₂.program (c₂.outputs o) :=
  synDegWith_append_appendedWire c₁.program c₁.outputs c₂.program init (c₂.outputs o)

private theorem synDegWith_mapInputs_gate {K : Type*} {n m g : ℕ} (f : Fin n → Fin m)
    (init : Fin m → ℕ) (p : Program (arithSignature K) n g) (j : Fin g) :
    synDegWith K init (p.mapInputs f) (.gate j) = synDegWith K (init ∘ f) p (.gate j) := by
  simp [synDegWith, Program.trace, Program.eval_mapInputs]

private theorem synDegWith_mapInputs_all {K : Type*} {n m g : ℕ} (f : Fin n → Fin m)
    (init : Fin m → ℕ) (p : Program (arithSignature K) n g) (D : ℕ)
    (hinit : ∀ i, init i ≤ D) (hp : ∀ w, synDegWith K (init ∘ f) p w ≤ D)
    (w : Wire m g) : synDegWith K init (p.mapInputs f) w ≤ D := by
  cases w with
  | input i => simpa [synDegWith] using hinit i
  | gate j => rw [synDegWith_mapInputs_gate]; exact hp (.gate j)

private theorem synDegWith_circuit_mapInputs {K : Type*} {n m m₁ : ℕ} (f : Fin n → Fin m)
    {c : Circuit (arithSignature K) n m₁} {init : Fin m → ℕ} {D : ℕ}
    (hinit : ∀ i, init i ≤ D) (hc : ∀ w, synDegWith K (init ∘ f) c.program w ≤ D)
    (w : Wire m (c.mapInputs f).size) :
    synDegWith K init (c.mapInputs f).program w ≤ D :=
  synDegWith_mapInputs_all f init c.program D hinit hc w

private theorem synDeg_allWires_butterflyCircuit (c : ℂ) (init : Fin 2 → ℕ) (D : ℕ)
    (hinit : ∀ i, init i ≤ D) (w : Wire 2 (butterflyCircuit c).size) :
    synDegWith ℂ init (butterflyCircuit c).program w ≤ D := by
  cases w with
  | input i => simpa [synDegWith] using hinit i
  | gate j =>
    dsimp only [synDegWith]; rw [butterflyCircuit_trace]
    fin_cases j <;> simp [butterflyCircuitVal, hinit 0, hinit 1]

private theorem synDeg_allWires_butterflyRange (m : ℕ) (w : ℕ → ℂ) (r : ℕ) (hr : r ≤ 2 ^ m)
    (init : Fin (2 ^ m + 2 ^ m) → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D)
    (wi : Wire (2 ^ m + 2 ^ m) (butterflyRange m w r hr).size) :
    synDegWith ℂ init (butterflyRange m w r hr).program wi ≤ D := by
  induction r with
  | zero =>
    cases wi with
    | input i => simpa [synDegWith] using hinit i
    | gate j => exact j.elim0
  | succ r ih =>
    dsimp only [butterflyRange, Circuit.comapOutputs_size, Circuit.comapOutputs_program] at wi ⊢
    refine synDegWith_circuit_append (fun u => ih (by omega) u)
      (synDegWith_circuit_mapInputs _ hinit fun v =>
        synDeg_allWires_butterflyCircuit (w r) _ D (fun _ => hinit _) v) wi

private theorem synDeg_allWires_fftCircuit (m : ℕ) (w : ℕ → ℂ)
    (init : Fin (2 ^ m) → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D)
    (wi : Wire (2 ^ m) (fftCircuit m w).size) :
    synDegWith ℂ init (fftCircuit m w).program wi ≤ D := by
  induction m generalizing w with
  | zero =>
    cases wi with
    | input i => simpa [fftCircuit, synDegWith] using hinit i
    | gate j => exact j.elim0
  | succ m ih =>
    dsimp only [fftCircuit] at wi ⊢
    refine synDegWith_circuit_comp (synDegWith_circuit_append
      (synDegWith_circuit_mapInputs _ hinit fun v => ih _ _ (fun _ => hinit _) v)
      (synDegWith_circuit_mapInputs _ hinit fun v => ih _ _ (fun _ => hinit _) v))
      (fun u => ?_) wi
    dsimp only [butterflyLayer, Circuit.comapOutputs_program] at u ⊢
    refine synDeg_allWires_butterflyRange m w (2 ^ m) le_rfl _ D (fun j => ?_) u
    change (_ : Circuit (arithSignature ℂ) (2 ^ (m + 1)) (2 ^ m + 2 ^ m)).eval
      (synDegInterpretation ℂ) init j ≤ D
    rw [Circuit.eval_append]
    induction j using Fin.addCases with
    | left l =>
      rw [Fin.append_left, Circuit.eval_mapInputs]
      exact synDegWith_fftCircuit m _ _ D (fun a => hinit _) l
    | right l =>
      rw [Fin.append_right, Circuit.eval_mapInputs]
      exact synDegWith_fftCircuit m _ _ D (fun a => hinit _) l

private theorem synDeg_allWires_scaleRange (m : ℕ) (c : ℂ) (r : ℕ) (hr : r ≤ m)
    (init : Fin m → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D)
    (wi : Wire m (scaleRange m c r hr).size) :
    synDegWith ℂ init (scaleRange m c r hr).program wi ≤ D := by
  induction r with
  | zero =>
    cases wi with
    | input i => simpa [synDegWith] using hinit i
    | gate j => exact j.elim0
  | succ r ih =>
    dsimp only [scaleRange] at wi ⊢
    refine synDegWith_circuit_append (fun u => ih (by omega) u) ?_ wi
    intro u
    refine synDegWith_mapInputs_all _ _ _ D (fun i => by simpa [synDegWith] using hinit i)
      (fun v => ?_) u
    cases v with
    | input i => simpa [synDegWith] using hinit ⟨r, hr⟩
    | gate j =>
      dsimp only [synDegWith]; rw [scaleGate_trace]
      fin_cases j <;> simp [scaleGateVal, hinit ⟨r, hr⟩]

private theorem synDeg_allWires_ifftCircuit (m : ℕ) (w : ℕ → ℂ) (nInv : ℂ)
    (init : Fin (2 ^ m) → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D)
    (wi : Wire (2 ^ m) (ifftCircuit m w nInv).size) :
    synDegWith ℂ init (ifftCircuit m w nInv).program wi ≤ D := by
  dsimp only [ifftCircuit] at wi ⊢
  refine synDegWith_circuit_comp (synDegWith_circuit_comp
    (synDeg_allWires_fftCircuit m w init D hinit) (fun v => by
      cases v with
      | input i => simpa [synDegWith] using synDegWith_fftCircuit m w init D hinit i
      | gate j => exact j.elim0)) ?_ wi
  refine fun v => synDeg_allWires_scaleRange (2 ^ m) nInv (2 ^ m) le_rfl _ D (fun j => ?_) v
  change ((Circuit.wiring (arithSignature ℂ) fun j => -j).comp (fftCircuit m w)).eval
    (synDegInterpretation ℂ) init j ≤ D
  rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
  exact synDegWith_fftCircuit m w init D hinit (-j)

private theorem synDeg_allWires_pointwiseMulRange (m r : ℕ) (hr : r ≤ m)
    (init : Fin (m + m) → ℕ) (D₁ D₂ : ℕ)
    (h1 : ∀ i : Fin m, init (Fin.castAdd m i) ≤ D₁)
    (h2 : ∀ i : Fin m, init (Fin.natAdd m i) ≤ D₂)
    (hinit : ∀ i, init i ≤ D₁ + D₂)
    (wi : Wire (m + m) (pointwiseMulRange m r hr).size) :
    synDegWith ℂ init (pointwiseMulRange m r hr).program wi ≤ D₁ + D₂ := by
  induction r with
  | zero =>
    cases wi with
    | input i => simpa [synDegWith] using hinit i
    | gate j => exact j.elim0
  | succ r ih =>
    dsimp only [pointwiseMulRange] at wi ⊢
    refine synDegWith_circuit_append (fun u => ih (by omega) u) ?_ wi
    intro u
    refine synDegWith_mapInputs_all _ _ _ (D₁ + D₂) (fun i => by simpa [synDegWith] using hinit i)
      (fun v => ?_) u
    cases v with
    | input i =>
      fin_cases i
      · exact (h1 ⟨r, hr⟩).trans (Nat.le_add_right _ _)
      · exact (h2 ⟨r, hr⟩).trans (Nat.le_add_left _ _)
    | gate j =>
      dsimp only [synDegWith]; rw [mulGate_trace]
      fin_cases j
      simp only [synDegInterpretation_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Nat.add_le_add (h1 ⟨r, hr⟩) (h2 ⟨r, hr⟩)

private theorem synDeg_allWires_padCircuit (a b : ℕ) (init : Fin a → ℕ) (D : ℕ)
    (hinit : ∀ i, init i ≤ D) (wi : Wire a (padCircuit a b).size) :
    synDegWith ℂ init (padCircuit a b).program wi ≤ D := by
  dsimp only [synDegWith]; rw [padCircuit_trace]
  cases wi with
  | input i => exact hinit i
  | gate j => simp

private theorem os0_trace {U : Type*} (I : Interpretation (arithSignature ℂ) U)
    (x : Fin 1 → U) :
    (osCircuit 0).program.trace I x = fun w => match w with
      | .input i => x i | .gate _ => I (.const 1) finZeroElim := by
  symm
  refine Program.eq_trace_of_forall_gate (fun _ => rfl) fun k => ?_
  fin_cases k
  exact congrArg (I (.const 1)) (funext fun i => i.elim0)

private theorem synDeg_allWires_osCircuit (k : ℕ) :
    (∀ wi, wireSynDeg (osCircuit k).program wi ≤ 2 ^ k) ∧
      (∀ o, wireSynDeg (osCircuit k).program ((osCircuit k).outputs o) ≤ 2 ^ k) := by
  suffices h : ∀ k (init : Fin (2 ^ k) → ℕ) (D : ℕ), (∀ i, init i ≤ D) →
      (∀ wi, synDegWith ℂ init (osCircuit k).program wi ≤ D * 2 ^ k) ∧
        (∀ o, synDegWith ℂ init (osCircuit k).program ((osCircuit k).outputs o) ≤ D * 2 ^ k) by
    simpa [synDegWith_eq_wireSynDeg, one_mul] using h k (fun _ => 1) 1 (fun _ => le_rfl)
  intro k
  induction k with
  | zero =>
    intro init D hinit
    constructor
    · intro wi
      dsimp only [synDegWith]; rw [os0_trace]
      cases wi with
      | input i => exact (hinit i).trans (by simp)
      | gate j => simp
    · intro o
      dsimp only [synDegWith]; rw [os0_trace]
      fin_cases o
      · simpa [osCircuit] using hinit 0
      · simp [osCircuit]
  | succ k ih =>
    intro init D hinit
    set n : ℕ := 2 ^ k
    set N : ℕ := 2 ^ (k + 2)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    let w : ℕ → ℂ := fun j => ω ^ j
    have mk_branch : ∀ f : Fin n → Fin (2 ^ (k + 1)),
        let c := (fftCircuit (k + 2) w).comp ((padCircuit (n +
          1) N).comp ((osCircuit k).mapInputs f))
        (∀ wi, synDegWith ℂ init c.program wi ≤ D * 2 ^ k) ∧
          (∀ o, synDegWith ℂ init c.program (c.outputs o) ≤ D * 2 ^ k) := by
      intro f
      have ihf := ih (init ∘ f) D (fun i => hinit _)
      let c0 := (osCircuit k).mapInputs f
      let pad := (padCircuit (n + 1) N).comp c0
      have hc0_all : ∀ wi, synDegWith ℂ init c0.program wi ≤ D * 2 ^ k := fun wi =>
        synDegWith_mapInputs_all _ _ _ (D * 2 ^ k)
          (fun i => (hinit i).trans (Nat.le_mul_of_pos_right D Nat.one_le_two_pow)) ihf.1 wi
      have hc0_out : ∀ o, synDegWith ℂ init c0.program (c0.outputs o) ≤ D * 2 ^ k := fun o => by
        rw [synDegWith_mapInputs']; exact ihf.2 o
      have hpad_all : ∀ wi, synDegWith ℂ init pad.program wi ≤ D * 2 ^ k :=
        synDegWith_circuit_comp hc0_all (synDeg_allWires_padCircuit _ _ _ _ hc0_out)
      have hpad_out : ∀ o, synDegWith ℂ init pad.program (pad.outputs o) ≤ D * 2 ^ k := fun o => by
        rw [synDegWith_comp_out]; exact synDegWith_padCircuit _ _ _ _ hc0_out o
      refine ⟨synDegWith_circuit_comp hpad_all
          (synDeg_allWires_fftCircuit (k + 2) w _ _ hpad_out), fun o => ?_⟩
      rw [synDegWith_comp_out]
      exact synDegWith_fftCircuit (k + 2) w _ _ hpad_out o
    obtain ⟨hfA_all, hfA_out⟩ := mk_branch (osFE k)
    obtain ⟨hfB_all, hfB_out⟩ := mk_branch (osFO k)
    let fA := (fftCircuit (k + 2) w).comp
      ((padCircuit (n + 1) N).comp ((osCircuit k).mapInputs (osFE k)))
    let fB := (fftCircuit (k + 2) w).comp
      ((padCircuit (n + 1) N).comp ((osCircuit k).mapInputs (osFO k)))
    let prod := (pointwiseMulRange N N le_rfl).comp (fA.append fB)
    let inv := (ifftCircuit (k + 2) w ((N : ℂ)⁻¹)).comp prod
    have hD2 : D * 2 ^ k ≤ D * 2 ^ (k + 1) := by
      calc D * 2 ^ k = D * 2 ^ k * 1 := (mul_one _).symm
        _ ≤ D * 2 ^ k * 2 := Nat.mul_le_mul_left _ (by omega)
        _ = D * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have happ_all : ∀ wi, synDegWith ℂ init (fA.append fB).program wi ≤ D * 2 ^ (k + 1) :=
      synDegWith_circuit_append (fun u => (hfA_all u).trans hD2) (fun u => (hfB_all u).trans hD2)
    have hmul_eq : D * 2 ^ k + D * 2 ^ k = D * 2 ^ (k + 1) := by rw [Nat.pow_succ']; ring
    have happ_out_l : ∀ i : Fin N, synDegWith ℂ init (fA.append fB).program
        ((fA.append fB).outputs (Fin.castAdd N i)) ≤ D * 2 ^ k := fun i => by
      change (fA.append fB).eval (synDegInterpretation ℂ) init (Fin.castAdd N i) ≤ D * 2 ^ k
      rw [Circuit.eval_append, Fin.append_left]; exact hfA_out i
    have happ_out_r : ∀ i : Fin N, synDegWith ℂ init (fA.append fB).program
        ((fA.append fB).outputs (Fin.natAdd N i)) ≤ D * 2 ^ k := fun i => by
      change (fA.append fB).eval (synDegInterpretation ℂ) init (Fin.natAdd N i) ≤ D * 2 ^ k
      rw [Circuit.eval_append, Fin.append_right]; exact hfB_out i
    have happ_out_all : ∀ o, synDegWith ℂ init (fA.append fB).program
        ((fA.append fB).outputs o) ≤ D * 2 ^ (k + 1) := fun o =>
      Fin.addCases (fun l => (happ_out_l l).trans hD2) (fun r => (happ_out_r r).trans hD2) o
    have hprod_all : ∀ wi, synDegWith ℂ init prod.program wi ≤ D * 2 ^ (k + 1) :=
      synDegWith_circuit_comp happ_all fun wi =>
        hmul_eq ▸ synDeg_allWires_pointwiseMulRange N N le_rfl _ (D * 2 ^ k) (D * 2 ^ k)
          happ_out_l happ_out_r (hmul_eq ▸ happ_out_all) wi
    have hprod_out : ∀ o, synDegWith ℂ init prod.program (prod.outputs o) ≤ D * 2 ^ (k + 1) :=
      fun o => by
        rw [synDegWith_comp_out, ← hmul_eq]
        exact synDegWith_pointwiseMulRange N N le_rfl _ (D * 2 ^ k) (D * 2 ^ k)
          happ_out_l happ_out_r o
    have hinv_all : ∀ wi, synDegWith ℂ init inv.program wi ≤ D * 2 ^ (k + 1) :=
      synDegWith_circuit_comp hprod_all (synDeg_allWires_ifftCircuit (k + 2) w _ _ _ hprod_out)
    have hinv_out : ∀ o, synDegWith ℂ init inv.program (inv.outputs o) ≤ D * 2 ^ (k + 1) :=
      fun o => by
        rw [synDegWith_comp_out]; exact synDegWith_ifftCircuit (k + 2) w _ _ _ hprod_out o
    constructor
    · intro wi
      dsimp only [osCircuit]
      exact synDegWith_circuit_comp hinv_all (fun v => by
        cases v with
        | input i => dsimp only [synDegWith]; rw [Program.trace_input]; exact hinv_out i
        | gate j => exact j.elim0) wi
    · intro o
      change (osCircuit (k + 1)).eval (synDegInterpretation ℂ) init o ≤ D * 2 ^ (k + 1)
      dsimp only [osCircuit]
      rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
      exact hinv_out _

private theorem eval_osCircuit {A : Type*} [Ring A] [Algebra ℂ A] (k : ℕ)
    (x : Fin (2 ^ k) → A) (r : Fin (2 ^ k + 1)) :
    (osCircuit k).eval (arithInterpretationWith ℂ (algebraMap ℂ A)) x r =
      ((List.finRange (2 ^ k)).map fun i => Polynomial.C (x i) + Polynomial.X).prod.coeff r := by
  induction k with
  | zero =>
    change (osCircuit 0).program.trace _ x ((osCircuit 0).outputs r) = _
    rw [os0_trace]
    fin_cases r <;> simp [osCircuit, arithInterpretationWith, List.finRange_succ]
  | succ k ih =>
    set n : ℕ := 2 ^ k
    set N : ℕ := 2 ^ (k + 2)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    let w : ℕ → ℂ := fun j => ω ^ j
    let polyOf (f : Fin n → Fin (2 ^ (k + 1))) : Polynomial A :=
      ((List.finRange n).map fun i => Polynomial.C (x (f i)) + Polynomial.X).prod
    let pA : Polynomial A := polyOf (osFE k)
    let pB : Polynomial A := polyOf (osFO k)
    have hdeg_le : ∀ f, (polyOf f).natDegree ≤ n := fun f => by
      simpa [polyOf, listLinearProd, List.map_map, Function.comp_def] using
        natDegree_listLinearProd_le ((List.finRange n).map fun i => x (f i))
    have hdegA : pA.natDegree ≤ n := hdeg_le (osFE k)
    have hdegB : pB.natDegree ≤ n := hdeg_le (osFO k)
    have hN_ne : N ≠ 0 := by dsimp only [N]; exact pow_ne_zero _ two_ne_zero
    have hω_prim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN_ne
    have hω_neg : ω ^ 2 ^ (k + 1) = -1 := by
      have hN : N = 2 ^ ((k + 1) + 1) := rfl
      rw [hN] at hω_prim
      exact hω_prim.pow_two_pow_eq_neg_one
    have hnInv : ((N : ℂ)⁻¹) * (2 ^ ((k + 1) + 1) : ℂ) = 1 := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
      rw [show (2 ^ ((k + 1) + 1) : ℂ) = (N : ℂ) by dsimp only [N]; norm_cast,
        inv_mul_cancel₀ hN0]
    have hw : ∀ j < 2 ^ (k + 1), w j = ω ^ j := fun _ _ => rfl
    have heval_fun : ∀ f : Fin n → Fin (2 ^ (k + 1)),
        ((padCircuit (n + 1) N).comp ((osCircuit k).mapInputs f)).eval
          (arithInterpretationWith ℂ (algebraMap ℂ A)) x =
        fun i : Fin N => (polyOf f).coeff i := fun f => funext fun i => by
      rw [Circuit.eval_comp, eval_padCircuit, Circuit.eval_mapInputs]
      split_ifs with hi
      · exact ih (x ∘ f) ⟨i, hi⟩
      · have hlt : (polyOf f).natDegree < i := by have := hdeg_le f; omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
    have hprod_eval :
        ((pointwiseMulRange N N le_rfl).comp
          (((fftCircuit (k + 2) w).comp
              ((padCircuit (n + 1) N).comp ((osCircuit k).mapInputs (osFE k)))).append
            ((fftCircuit (k + 2) w).comp
              ((padCircuit (n + 1) N).comp ((osCircuit k).mapInputs (osFO k)))))).eval
          (arithInterpretationWith ℂ (algebraMap ℂ A)) x =
        algDft ω (algCyclicConv (fun i : Fin N => pA.coeff i) (fun i : Fin N => pB.coeff i)) := by
      funext j
      rw [Circuit.eval_comp, eval_pointwiseMulRange, Circuit.eval_append, Fin.append_left,
        Fin.append_right, Circuit.eval_comp (fftCircuit _ _), Circuit.eval_comp (fftCircuit _ _),
        heval_fun (osFE k), heval_fun (osFO k), eval_fftCircuit hw hω_neg,
        eval_fftCircuit hw hω_neg, ← algDft_cyclicConv (by simpa using hω_prim.pow_eq_one)]
    have hsplit_prod :
        ((List.finRange (2 ^ (k + 1))).map fun i => Polynomial.C (x i) + Polynomial.X).prod =
          pA * pB := by
      have h2 : 2 ^ (k + 1) = n + n := by simp only [n, Nat.pow_succ']; ring
      have hfin : List.finRange (2 ^ (k + 1)) =
          (List.finRange n).map (osFE k) ++ (List.finRange n).map (osFO k) := by
        refine List.ext_getElem (by simp [h2]) fun i hi1 hi2 => ?_
        simp only [List.getElem_finRange, List.getElem_append, List.length_map,
          List.length_finRange, List.getElem_map]
        split_ifs with h
        · rfl
        · ext; dsimp only [osFO]; change i = 2 ^ k + (i - n); have hn : n = 2 ^ k := rfl; omega
      rw [hfin, List.map_append, List.map_map, List.map_map, List.prod_append]
      rfl
    dsimp only [n, N, ω, w] at hprod_eval
    dsimp only [osCircuit]
    rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, Circuit.eval_comp, hprod_eval,
      eval_ifftCircuit_algDft hw hω_neg hnInv, hsplit_prod]
    refine algCyclicConv_coeff (by
      have := Nat.one_le_two_pow (n := k)
      change pA.natDegree + pB.natDegree < N
      rw [show N = 4 * n by simp [N, n]; ring]
      omega) _

/-- **Section 5 Correctness** (`lipics-itcs-2026-115`): `osCircuit k` simultaneously computes
all coefficients of `∏_{i=0}^{2^k - 1} (x_i + t)`, hence every `OS_{2^k}^m` for `0 ≤ m ≤ 2^k`. -/
theorem noncommPolynomial_osCircuit (k : ℕ) (r : Fin (2 ^ k + 1)) :
    (osCircuit k).noncommPolynomial r = (osGenPoly ℂ (2 ^ k)).coeff r := by
  rw [Circuit.noncommPolynomial_eq_eval]
  exact eval_osCircuit k (ι ℂ : Fin (2 ^ k) → FreeAlgebra ℂ (Fin (2 ^ k))) r

theorem noncommPolynomial_osCircuit_eq_orderedSymmetric (k m : ℕ) (hm : m ≤ 2 ^ k) :
    (osCircuit k).noncommPolynomial ⟨2 ^ k - m, by omega⟩ = orderedSymmetric ℂ (2 ^ k) m := by
  rw [noncommPolynomial_osCircuit, coeff_osGenPoly_eq_orderedSymmetric ℂ (2 ^ k) hm]

/-- **Section 5 Syntactic Degree** (`lipics-itcs-2026-115`): `osCircuit k` has syntactic degree
exactly `2^k`. -/
theorem circuitSyntacticDegree_osCircuit (k : ℕ) :
    circuitSyntacticDegree (osCircuit k) = 2 ^ k := by
  have hub : circuitSyntacticDegree (osCircuit k) ≤ 2 ^ k :=
    circuitSyntacticDegree_le (osCircuit k) (synDeg_allWires_osCircuit k).1
  have hlb : 2 ^ k ≤ circuitSyntacticDegree (osCircuit k) := by
    have hout0 : (osCircuit k).noncommPolynomial 0 =
        ((List.finRange (2 ^ k)).map (ι ℂ)).prod := by
      have h := noncommPolynomial_osCircuit_eq_orderedSymmetric k (2 ^ k) le_rfl
      have h0 : (⟨2 ^ k - 2 ^ k, by omega⟩ : Fin (2 ^ k + 1)) = 0 := Fin.ext (Nat.sub_self _)
      rw [h0] at h
      simpa [orderedSymmetric_self] using h
    have hdeg := hasDegreeLE_noncommPolynomial (osCircuit k) 0
    rw [hout0] at hdeg
    let w : FreeMonoid (Fin (2 ^ k)) := FreeMonoid.ofList (List.finRange (2 ^ k))
    have hprod_eq : ((List.finRange (2 ^ k)).map (ι ℂ)).prod = FreeMonoid.lift (ι ℂ) w := by
      change ((List.finRange (2 ^ k)).map (ι ℂ)).prod =
        FreeMonoid.lift (ι ℂ) (FreeMonoid.ofList (List.finRange (2 ^ k)))
      induction List.finRange (2 ^ k) with
      | nil => simp
      | cons a tl ih =>
        change ι ℂ a * (tl.map (ι ℂ)).prod =
          FreeMonoid.lift (ι ℂ) (FreeMonoid.of a * FreeMonoid.ofList tl)
        rw [map_mul, FreeMonoid.lift_eval_of, ih]
    have hcoeff : coeff w (((List.finRange (2 ^ k)).map (ι ℂ)).prod) ≠ 0 := by
      rw [hprod_eq, coeff_lift_ι]
      simp
    have hwlen : w.toList.length = 2 ^ k := by simp [w]
    have hle := hdeg w hcoeff
    rw [hwlen] at hle
    exact hle.trans (wireSynDeg_le_circuitSyntacticDegree (osCircuit k) ((osCircuit k).outputs 0))
  exact le_antisymm hub hlb

end CorrectnessAndSyntacticDegree

end Papers.lipics_itcs_2026_115

