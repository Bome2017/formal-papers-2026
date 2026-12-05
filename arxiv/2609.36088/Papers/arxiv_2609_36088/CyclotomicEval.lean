module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36088.Reduction

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Exact Cyclotomic Evaluation and Alcove Normal Forms

This module provides a verified computable bridge for enumerating the alcove $\mathcal{A}(m, N)$,
evaluating alcove roots $r_x$ exactly in $\mathbb{Z}[X]/(\Phi_m(X))$ via $O(m)$ cyclic shift
multiplication and monic cyclotomic reduction, proving injectivity of evaluation at $\zeta_m$ on
trimmed vectors of degree $< \varphi(m)$, and establishing the cyclotomic annihilators for
$m \in \{4, 5, 6, 7, 8, 9, 10, 13\}$.

## Main declarations

* `Papers.«arxiv-2609.36088».alcoveList`, `Papers.«arxiv-2609.36088».listToAlcoveTuple`,
  `Papers.«arxiv-2609.36088».sum_alcove_eq_list_sum`,
  `Papers.«arxiv-2609.36088».prod_alcove_eq_list_prod`: computable alcove enumeration and
  equivalence with finite sums and products over `alcove m N`.
* `Papers.«arxiv-2609.36088».evalList`, `Papers.«arxiv-2609.36088».evalRev`,
  `Papers.«arxiv-2609.36088».alcoveUnitVec`, `Papers.«arxiv-2609.36088».reduceRev`,
  `Papers.«arxiv-2609.36088».alcoveCycloNorm`: exact cyclotomic reduction for `alcoveRoot`.
* `Papers.«arxiv-2609.36088».addRev`, `Papers.«arxiv-2609.36088».subRev`,
  `Papers.«arxiv-2609.36088».mulRev`, `Papers.«arxiv-2609.36088».revCoeffsToPoly`,
  `Papers.«arxiv-2609.36088».evalRev_inj_of_noLeadingZero`: exact cyclotomic arithmetic and
  injectivity via `minpoly ℚ (circleRoot m 1) = cyclotomic m ℚ`.
* `Papers.«arxiv-2609.36088».cycloAnnih_of_prime`, `Papers.«arxiv-2609.36088».cycloAnnih_four` ..
  `Papers.«arxiv-2609.36088».cycloAnnih_ten`: monic cyclotomic annihilators for explicit examples.

## Source correspondence

* Supports Section 5.2 (`ex:resonance-N4m13`) and Section 6 (`ex:N3m4` through `ex:N8m10`) of
  `JKS_SUN_26Sep_AK.tex` (`arXiv:2609.36088`).
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Computable enumeration of `alcove m N` -/

/-- Enumerates all strictly increasing integer lists of length `len` in `[lo, hi)`. -/
@[expose] def strictIncLists (lo hi : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | k + 1 =>
    if lo < hi then
      (List.range (hi - lo)).flatMap fun d ↦
        (strictIncLists (lo + d + 1) hi k).map fun tl ↦ ((lo + d : ℕ) : ℤ) :: tl
    else []

/-- Computable enumeration of the alcove $\mathcal{A}(m, N)$ as integer lists of length
$N - 1$. -/
@[expose] def alcoveList (m N : ℕ) : List (List ℤ) :=
  strictIncLists 1 m (N - 1)

/-- Converts an integer list to a tuple `Fin k → ℤ`. -/
def listToAlcoveTuple (k : ℕ) (xs : List ℤ) : Fin k → ℤ :=
  fun i ↦ xs.getD i.1 0

theorem listToAlcoveTuple_ofFn {k : ℕ} (x : Fin k → ℤ) :
    listToAlcoveTuple k (List.ofFn x) = x := by
  funext i
  simp [listToAlcoveTuple, List.getD_eq_getElem?_getD]

theorem ofFn_listToAlcoveTuple {k : ℕ} {xs : List ℤ} (hlen : xs.length = k) :
    List.ofFn (listToAlcoveTuple k xs) = xs := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  simp [listToAlcoveTuple, List.getD_eq_getElem?_getD, hi2]

private lemma mem_strictIncLists_iff {lo hi k : ℕ} {xs : List ℤ} :
    xs ∈ strictIncLists lo hi k ↔
      xs.length = k ∧ List.Pairwise (· < ·) xs ∧
        ∀ z ∈ xs, (lo : ℤ) ≤ z ∧ z < (hi : ℤ) := by
  induction k generalizing lo xs with
  | zero =>
    cases xs with
    | nil => simp [strictIncLists]
    | cons a as => simp [strictIncLists]
  | succ k ih =>
    simp only [strictIncLists]
    split_ifs with hlt
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map, ih]
      constructor
      · rintro ⟨d, hd, tl, ⟨htl_len, htl_pw, htl_bds⟩, rfl⟩
        refine ⟨by simp [htl_len], List.Pairwise.cons ?_ htl_pw, ?_⟩
        · intro z hz
          have h1 := (htl_bds z hz).1
          omega
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · have h1 := htl_bds z hz
            omega
      · rintro ⟨hlen, hpw, hbds⟩
        cases xs with
        | nil => simp at hlen
        | cons a tl =>
          have hpw_cons := List.pairwise_cons.mp hpw
          have ha_bds := hbds a (List.mem_cons_self)
          let d : ℕ := (a - (lo : ℤ)).toNat
          have hd_eq : ((lo + d : ℕ) : ℤ) = a := by omega
          have hd_lt : d < hi - lo := by omega
          refine ⟨d, hd_lt, tl, ⟨by simpa using hlen, hpw_cons.2, fun z hz ↦ ?_⟩, ?_⟩
          · have hza := hpw_cons.1 z hz
            have hzb := hbds z (List.mem_cons_of_mem _ hz)
            omega
          · simp [hd_eq]
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hlen, _, hbds⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl =>
        have ha := hbds a (List.mem_cons_self)
        omega

private lemma nodup_strictIncLists (lo hi k : ℕ) : (strictIncLists lo hi k).Nodup := by
  induction k generalizing lo with
  | zero => simp [strictIncLists]
  | succ k ih =>
    simp only [strictIncLists]
    split_ifs with hlt
    · refine List.nodup_flatMap.mpr ⟨fun d _ ↦ (ih _).map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
      refine List.Pairwise.imp ?_ (List.nodup_range)
      intro d₁ d₂ hne xs hx₁ hx₂
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨tl₁, _, h1⟩ := hx₁
      obtain ⟨tl₂, _, h2⟩ := hx₂
      have hhd := congrArg List.head? (h1.trans h2.symm)
      simp only [List.head?_cons, Option.some.injEq] at hhd
      omega
    · simp

private lemma strictMono_listToAlcoveTuple_iff {k : ℕ} {xs : List ℤ} (hlen : xs.length = k) :
    StrictMono (listToAlcoveTuple k xs) ↔ List.Pairwise (· < ·) xs := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    have hi_lt : i < k := hlen ▸ hi
    have hj_lt : j < k := hlen ▸ hj
    have hlt := h (show (⟨i, hi_lt⟩ : Fin k) < ⟨j, hj_lt⟩ from hij)
    simpa [listToAlcoveTuple, List.getD_eq_getElem?_getD, hi, hj] using hlt
  · intro h i j hij
    have hi : i.1 < xs.length := hlen ▸ i.2
    have hj : j.1 < xs.length := hlen ▸ j.2
    simpa [listToAlcoveTuple, List.getD_eq_getElem?_getD, hi, hj] using h i.1 j.1 hi hj hij

theorem mem_alcove_iff_mem_alcoveList {m N : ℕ} {x : Fin (N - 1) → ℤ} :
    x ∈ alcove m N ↔ List.ofFn x ∈ alcoveList m N := by
  rw [mem_alcove_iff, alcoveList, mem_strictIncLists_iff]
  simp only [List.length_ofFn, Nat.cast_one, true_and]
  constructor
  · rintro ⟨hmono, hbds⟩
    refine ⟨(strictMono_listToAlcoveTuple_iff (List.length_ofFn)).mp ?_, fun z hz ↦ ?_⟩
    · rwa [listToAlcoveTuple_ofFn]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      have hi' : i < N - 1 := by simpa using hi
      simp only [List.getElem_ofFn]
      have hbi := hbds ⟨i, hi'⟩
      omega
  · rintro ⟨hpw, hbds⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← listToAlcoveTuple_ofFn x]
      exact (strictMono_listToAlcoveTuple_iff (List.length_ofFn)).mpr hpw
    · have hi := hbds (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      omega

theorem length_of_mem_alcoveList {m N : ℕ} {xs : List ℤ} (hxs : xs ∈ alcoveList m N) :
    xs.length = N - 1 :=
  (mem_strictIncLists_iff.mp hxs).1

theorem listToAlcoveTuple_mem_alcove {m N : ℕ} {xs : List ℤ} (hxs : xs ∈ alcoveList m N) :
    listToAlcoveTuple (N - 1) xs ∈ alcove m N := by
  have hlen : xs.length = N - 1 := length_of_mem_alcoveList hxs
  rwa [mem_alcove_iff_mem_alcoveList, ofFn_listToAlcoveTuple hlen]

theorem nodup_alcoveList_map (m N : ℕ) :
    ((alcoveList m N).map (listToAlcoveTuple (N - 1))).Nodup := by
  refine List.Nodup.map_on ?_ (nodup_strictIncLists 1 m (N - 1))
  intro xs₁ h₁ xs₂ h₂ heq
  have hl₁ : xs₁.length = N - 1 := length_of_mem_alcoveList h₁
  have hl₂ : xs₂.length = N - 1 := length_of_mem_alcoveList h₂
  rw [← ofFn_listToAlcoveTuple hl₁, ← ofFn_listToAlcoveTuple hl₂, heq]

theorem alcove_eq_map_alcoveList_toFinset (m N : ℕ) :
    alcove m N = ((alcoveList m N).map (listToAlcoveTuple (N - 1))).toFinset := by
  ext x
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · intro hx
    exact ⟨List.ofFn x, mem_alcove_iff_mem_alcoveList.mp hx, listToAlcoveTuple_ofFn x⟩
  · rintro ⟨xs, hxs, rfl⟩
    exact listToAlcoveTuple_mem_alcove hxs

theorem sum_alcove_eq_list_sum {M : Type*} [AddCommMonoid M] (m N : ℕ)
    (f : (Fin (N - 1) → ℤ) → M) :
    ∑ x ∈ alcove m N, f x =
      ((alcoveList m N).map fun xs ↦ f (listToAlcoveTuple (N - 1) xs)).sum := by
  rw [alcove_eq_map_alcoveList_toFinset, List.sum_toFinset _ (nodup_alcoveList_map m N),
    List.map_map]
  rfl

theorem prod_alcove_eq_list_prod {M : Type*} [CommMonoid M] (m N : ℕ)
    (f : (Fin (N - 1) → ℤ) → M) :
    ∏ x ∈ alcove m N, f x =
      ((alcoveList m N).map fun xs ↦ f (listToAlcoveTuple (N - 1) xs)).prod := by
  rw [alcove_eq_map_alcoveList_toFinset, List.prod_toFinset _ (nodup_alcoveList_map m N),
    List.map_map]
  rfl

/-! ### Cyclotomic vector arithmetic and monic reduction -/

/-- Horner evaluation of a low-degree-first integer list at `z : ℂ`. -/
def evalList (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: as => (a : ℂ) + z * evalList z as

@[simp] theorem evalList_nil (z : ℂ) : evalList z [] = 0 := by rfl

@[simp] theorem evalList_cons (z : ℂ) (a : ℤ) (as : List ℤ) :
    evalList z (a :: as) = (a : ℂ) + z * evalList z as := by rfl

theorem evalList_append (z : ℂ) (u v : List ℤ) :
    evalList z (u ++ v) = evalList z u + z ^ u.length * evalList z v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalList_cons, List.length_cons, ih, pow_succ']
    ring

theorem evalList_replicate_zero (z : ℂ) (k : ℕ) : evalList z (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem evalList_zipWith_sub (z : ℂ) {u v : List ℤ} (h : u.length = v.length) :
    evalList z (List.zipWith (· - ·) u v) = evalList z u - evalList z v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp at h ⊢
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, evalList_cons, ih h, Int.cast_sub]
      ring

theorem evalList_zipWith_double_sub (z : ℂ) {u v : List ℤ} (h : u.length = v.length) :
    evalList z (List.zipWith (fun a b ↦ 2 * a - b) u v) = 2 * evalList z u - evalList z v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp at h ⊢
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, evalList_cons, ih h, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat]
      ring

/-- Cyclically shifts a list right by `d` positions. -/
@[expose] def rotRight (d : ℕ) (v : List ℤ) : List ℤ :=
  if v.length = 0 then []
  else
    let k := v.length - d % v.length
    v.drop k ++ v.take k

/-- Cyclically shifts a list left by `d` positions. -/
@[expose] def rotLeft (d : ℕ) (v : List ℤ) : List ℤ :=
  if v.length = 0 then []
  else
    let k := d % v.length
    v.drop k ++ v.take k

private lemma length_rotRight (d : ℕ) (v : List ℤ) : (rotRight d v).length = v.length := by
  simp only [rotRight]
  split_ifs with h0
  · exact h0.symm
  · simp only [List.length_append, List.length_drop, List.length_take]
    omega

private lemma length_rotLeft (d : ℕ) (v : List ℤ) : (rotLeft d v).length = v.length := by
  simp only [rotLeft]
  split_ifs with h0
  · exact h0.symm
  · simp only [List.length_append, List.length_drop, List.length_take]
    omega

private lemma evalList_rotRight {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m = 1) (d : ℕ)
    {v : List ℤ} (hv : v.length = m) :
    evalList z (rotRight d v) = z ^ d * evalList z v := by
  have hm0 : m ≠ 0 := by omega
  simp only [rotRight, hv, hm0, ↓reduceIte]
  have hz_mod : z ^ d = z ^ (d % m) := by
    conv_lhs => rw [← Nat.div_add_mod d m, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [hz_mod]
  by_cases hd0 : d % m = 0
  · simp only [hd0, Nat.sub_zero, pow_zero, one_mul]
    rw [List.drop_of_length_le hv.le, List.take_of_length_le hv.le, List.nil_append]
  · have hmod_lt : d % m < m := Nat.mod_lt d (by omega)
    let k := m - d % m
    have hk_lt : k ≤ v.length := by dsimp only [k]; omega
    have hdrop_len : (v.drop k).length = d % m := by
      rw [List.length_drop, hv]; dsimp only [k]; omega
    have htake_len : (v.take k).length = k := List.length_take_of_le hk_lt
    have hv_eq : evalList z v = evalList z (v.take k) + z ^ k * evalList z (v.drop k) := by
      conv_lhs => rw [← List.take_append_drop k v]
      rw [evalList_append, htake_len]
    rw [evalList_append, hdrop_len, hv_eq, mul_add, ← mul_assoc, ← pow_add,
      show d % m + k = m from by dsimp only [k]; omega, hz, one_mul, add_comm]

private lemma evalList_rotLeft {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m = 1) (d : ℕ)
    {v : List ℤ} (hv : v.length = m) :
    evalList z (rotLeft d v) = z ^ (m - d % m) * evalList z v := by
  have hm0 : m ≠ 0 := by omega
  simp only [rotLeft, hv, hm0, ↓reduceIte]
  let k := d % m
  have hk_lt : k ≤ v.length := by
    rw [hv]; exact Nat.le_of_lt (Nat.mod_lt d (by omega))
  have hdrop_len : (v.drop k).length = m - k := by rw [List.length_drop, hv]
  have htake_len : (v.take k).length = k := List.length_take_of_le hk_lt
  have hv_eq : evalList z v = evalList z (v.take k) + z ^ k * evalList z (v.drop k) := by
    conv_lhs => rw [← List.take_append_drop k v]
    rw [evalList_append, htake_len]
  rw [evalList_append, hdrop_len, hv_eq, mul_add, ← mul_assoc, ← pow_add,
    show m - k + k = m from by
      dsimp only [k]; exact Nat.sub_add_cancel (Nat.mod_lt d (by omega)).le,
    hz, one_mul, add_comm]

/-- Multiplies `v` in $\mathbb{Z}[\zeta_m]$ by $2 - \zeta_m^d - \zeta_m^{-d}$ in $O(m)$ time. -/
@[expose] def circStep (m d : ℕ) (v : List ℤ) : List ℤ :=
  List.zipWith (· - ·) (List.zipWith (fun a b ↦ 2 * a - b) v (rotRight (d % m) v))
    (rotLeft (d % m) v)

private lemma length_circStep {m : ℕ} (d : ℕ) {v : List ℤ} (hv : v.length = m) :
    (circStep m d v).length = m := by
  simp [circStep, length_rotRight, length_rotLeft, hv]

private lemma evalList_circStep {m : ℕ} (hm : 1 ≤ m) (d : ℕ) {v : List ℤ} (hv : v.length = m) :
    evalList (circleRoot m 1) (circStep m d v) =
      ((2 : ℂ) - circleRoot m (d : ℤ) - circleRoot m (-(d : ℤ))) *
        evalList (circleRoot m 1) v := by
  have hz : circleRoot m 1 ^ m = 1 := circleRoot_pow_eq_one (by omega) 1
  have h1 : evalList (circleRoot m 1) (circStep m d v) =
      2 * evalList (circleRoot m 1) v -
        evalList (circleRoot m 1) (rotRight (d % m) v) -
        evalList (circleRoot m 1) (rotLeft (d % m) v) := by
    rw [circStep, evalList_zipWith_sub, evalList_zipWith_double_sub]
    · exact (length_rotRight (d % m) v).symm
    · simp [length_rotRight, length_rotLeft, hv]
  rw [h1, evalList_rotRight hm hz _ hv, evalList_rotLeft hm hz _ hv]
  have hmod_r : circleRoot m 1 ^ (d % m) = circleRoot m (d : ℤ) := by
    rw [← zpow_natCast, ← circleRoot_eq_zpow m _, circleRoot_eq_zpow m (d : ℤ)]
    rw [circleRoot_eq_zpow m (d % m : ℕ)]
    rw [← circleRoot_eq_zpow, ← circleRoot_eq_zpow]
    refine circleRoot_eq_of_zmod_eq hm ?_
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod]
  have hmod_l : circleRoot m 1 ^ (m - (d % m) % m) = circleRoot m (-(d : ℤ)) := by
    rw [Nat.mod_mod]
    have hlt : d % m < m := Nat.mod_lt d (by omega)
    rw [← zpow_natCast, ← circleRoot_eq_zpow m _]
    refine circleRoot_eq_of_zmod_eq hm ?_
    rw [Int.natCast_sub hlt.le, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Int.cast_neg, Int.cast_natCast]
  rw [hmod_r, hmod_l]
  ring

/-- Lists all unordered difference residues `(b - a).natMod m` over pairs in `l`. -/
@[expose] def diffPairs (m : ℕ) : List ℤ → List ℕ
  | [] => []
  | a :: as => (as.map fun b ↦ (b - a).natMod m) ++ diffPairs m as

/-- Exact `List ℤ` vector of length `m` representing `alcoveRoot m xs` in $\mathbb{Z}[\zeta_m]$. -/
@[expose] def alcoveUnitVec (m : ℕ) (xs : List ℤ) : List ℤ :=
  (diffPairs m (0 :: xs)).foldl (fun v d ↦ circStep m d v) (1 :: List.replicate (m - 1) 0)

/-- Ordered Vandermonde difference product $\prod_{i < j} (u_i - u_j)$ on a list. -/
def listVanderProd {R : Type*} [CommRing R] : List R → R
  | [] => 1
  | a :: as => (as.map fun b ↦ a - b).prod * listVanderProd as

private lemma vandermondeProd_eq_listVanderProd {N : ℕ} {R : Type*} [CommRing R] (u : Fin N → R) :
    vandermondeProd u = listVanderProd (List.ofFn u) := by
  induction N with
  | zero => simp [listVanderProd]
  | succ n ih =>
    rw [List.ofFn_succ, listVanderProd, vandermondeProd_def, Fin.prod_univ_succ]
    congr 1
    · rw [List.map_ofFn, Fin.prod_ofFn]
      have hIoi : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
        ext j
        cases j using Fin.cases <;> simp
      rw [hIoi, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      rfl
    · rw [← ih (fun i ↦ u i.succ), vandermondeProd_def]
      have hsub : ∀ i : Fin n,
          (∏ b ∈ Finset.Ioi i.succ, (u i.succ - u b)) =
            ∏ j ∈ Finset.Ioi i, (u i.succ - u j.succ) := fun i ↦ by
        have hset : Finset.Ioi i.succ = (Finset.Ioi i).image Fin.succ := by
          ext j
          cases j using Fin.cases <;> simp [Fin.succ_lt_succ_iff]
        rw [hset, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      exact Finset.prod_congr rfl fun i _ ↦ hsub i

private lemma normSq_listVanderProd_circleRoot {m : ℕ} (hm : 1 ≤ m) (l : List ℤ) :
    (Complex.normSq (listVanderProd (l.map (circleRoot m))) : ℂ) =
      ((diffPairs m l).map fun d : ℕ ↦
        (2 : ℂ) - circleRoot m (d : ℤ) - circleRoot m (-(d : ℤ))).prod := by
  induction l with
  | nil => simp [listVanderProd, diffPairs]
  | cons a as ih =>
    simp only [List.map_cons, listVanderProd, diffPairs, List.map_append, List.prod_append,
      map_mul, Complex.ofReal_mul, ← ih, map_list_prod Complex.normSq, List.map_map,
      Function.comp_def]
    congr 1
    clear ih
    induction as with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.prod_cons, Complex.ofReal_mul, ihb]
      congr 1
      rw [Complex.normSq_eq_conj_mul_self, map_sub, star_circleRoot, star_circleRoot]
      have hba : circleRoot m ((b - a).natMod m : ℤ) = circleRoot m (b - a) := by
        refine circleRoot_eq_of_zmod_eq hm ?_
        rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        simp
      have hab : circleRoot m (-((b - a).natMod m : ℤ)) = circleRoot m (a - b) := by
        refine circleRoot_eq_of_zmod_eq hm ?_
        rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        simp [sub_eq_add_neg]
      rw [hba, hab]
      have hm1 : circleRoot m (-a) * circleRoot m a = 1 := by
        rw [← circleRoot_add, neg_add_cancel, circleRoot_zero]
      have hm2 : circleRoot m (-b) * circleRoot m b = 1 := by
        rw [← circleRoot_add, neg_add_cancel, circleRoot_zero]
      have hm3 : circleRoot m (-a) * circleRoot m b = circleRoot m (b - a) := by
        rw [← circleRoot_add, neg_add_eq_sub]
      have hm4 : circleRoot m (-b) * circleRoot m a = circleRoot m (a - b) := by
        rw [← circleRoot_add, neg_add_eq_sub]
      calc
        (circleRoot m (-a) - circleRoot m (-b)) * (circleRoot m a - circleRoot m b)
            = circleRoot m (-a) * circleRoot m a + circleRoot m (-b) * circleRoot m b -
                circleRoot m (-a) * circleRoot m b - circleRoot m (-b) * circleRoot m a := by
              ring
        _ = 2 - circleRoot m (b - a) - circleRoot m (a - b) := by
              rw [hm1, hm2, hm3, hm4]; ring

/-- Evaluates a highest-degree-first integer polynomial list at `z : ℂ`. -/
def evalRev (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | c :: cs => (c : ℂ) * z ^ cs.length + evalRev z cs

@[simp] theorem evalRev_nil (z : ℂ) : evalRev z [] = 0 := by rfl

@[simp] theorem evalRev_cons (z : ℂ) (c : ℤ) (cs : List ℤ) :
    evalRev z (c :: cs) = (c : ℂ) * z ^ cs.length + evalRev z cs := by rfl

theorem evalRev_singleton (z : ℂ) (c : ℤ) : evalRev z [c] = (c : ℂ) := by simp

private lemma evalRev_append (z : ℂ) (u v : List ℤ) :
    evalRev z (u ++ v) = evalRev z u * z ^ v.length + evalRev z v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalRev_cons, List.length_append, ih, pow_add]
    ring

theorem evalRev_reverse (z : ℂ) (v : List ℤ) : evalRev z v.reverse = evalList z v := by
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.reverse_cons, evalRev_append, evalList_cons, List.length_singleton, pow_one,
      evalRev_singleton, ih]
    ring

/-- Strips leading zeros from a highest-degree-first list. -/
@[expose] def trimZerosRev : List ℤ → List ℤ
  | 0 :: xs => trimZerosRev xs
  | xs => xs

@[simp] theorem evalRev_trimZerosRev (z : ℂ) (v : List ℤ) :
    evalRev z (trimZerosRev v) = evalRev z v := by
  induction v with
  | nil => simp [trimZerosRev]
  | cons a v ih =>
    cases a with
    | ofNat n =>
      cases n with
      | zero => simpa [trimZerosRev] using ih
      | succ n => rfl
    | negSucc n => rfl

/-- Subtracts `c * q` from a prefix of `bs`. -/
@[expose] def subPrefix (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | _ :: _, [] => []
  | a :: as, b :: bs => (b - c * a) :: subPrefix c as bs

private lemma length_subPrefix (c : ℤ) (q bs : List ℤ) (h : q.length ≤ bs.length) :
    (subPrefix c q bs).length = bs.length := by
  induction q generalizing bs with
  | nil => simp [subPrefix]
  | cons a q ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      simp [subPrefix, ih bs h]

private lemma evalRev_subPrefix (z : ℂ) (c : ℤ) (q bs : List ℤ) (h : q.length ≤ bs.length) :
    evalRev z (subPrefix c q bs) =
      evalRev z bs - (c : ℂ) * evalRev z q * z ^ (bs.length - q.length) := by
  induction q generalizing bs with
  | nil => simp [subPrefix]
  | cons a q ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      simp only [subPrefix, evalRev_cons, length_subPrefix c q bs h, ih bs h,
        List.length_cons, Nat.succ_sub_succ_eq_sub, Int.cast_sub, Int.cast_mul]
      have hpow : z ^ q.length * z ^ (bs.length - q.length) = z ^ bs.length := by
        rw [← pow_add, Nat.add_sub_cancel' h]
      linear_combination (c : ℂ) * (a : ℂ) * hpow

/-- Structural-recursion helper reducing a highest-degree-first integer list modulo
`X ^ qTail.length + qTail` for up to `fuel` steps. -/
@[expose] def reduceRevFuel : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, v => v
  | _ + 1, _, [] => []
  | fuel + 1, qTail, c :: cs =>
    if qTail.length ≤ cs.length then
      reduceRevFuel fuel qTail (subPrefix c qTail cs)
    else
      c :: cs

/-- Reduces a highest-degree-first integer list modulo monic `X ^ qTail.length + qTail`. -/
@[expose] def reduceRev (qTail v : List ℤ) : List ℤ :=
  reduceRevFuel v.length qTail v

private lemma evalRev_reduceRevFuel {z : ℂ} (qTail : List ℤ)
    (hq : z ^ qTail.length + evalRev z qTail = 0) :
    ∀ (fuel : ℕ) (v : List ℤ), evalRev z (reduceRevFuel fuel qTail v) = evalRev z v
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, c :: cs => by
    simp only [reduceRevFuel]
    split_ifs with h
    · rw [evalRev_reduceRevFuel qTail hq fuel (subPrefix c qTail cs),
        evalRev_subPrefix z c qTail cs h, evalRev_cons]
      have hpow : z ^ cs.length = z ^ qTail.length * z ^ (cs.length - qTail.length) := by
        rw [← pow_add, Nat.add_sub_cancel' h]
      linear_combination -(c : ℂ) * z ^ (cs.length - qTail.length) * hq - (c : ℂ) * hpow
    · rfl

theorem evalRev_reduceRev {z : ℂ} (qTail : List ℤ) (hq : z ^ qTail.length + evalRev z qTail = 0)
    (v : List ℤ) : evalRev z (reduceRev qTail v) = evalRev z v :=
  evalRev_reduceRevFuel qTail hq v.length v

/-- Canonical normal form of `alcoveRoot m xs` modulo `X ^ qTail.length + qTail`. -/
@[expose] def alcoveCycloNorm (m : ℕ) (qTail xs : List ℤ) : List ℤ :=
  trimZerosRev (reduceRev qTail (alcoveUnitVec m xs).reverse)

/-- Main evaluation bridge: for $1 \le m$, $1 \le N$, $x \in \mathcal{A}(m, N)$ given by `xs`, and
any monic annihilator $X^d + q_{\mathrm{tail}}$ of $\zeta_m$,
`evalRev (circleRoot m 1) (alcoveCycloNorm m qTail xs) = alcoveRoot m x`. -/
theorem evalRev_alcoveCycloNorm {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (qTail : List ℤ)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {xs : List ℤ} (hlen : xs.length = N - 1) :
    evalRev (circleRoot m 1) (alcoveCycloNorm m qTail xs) =
      (alcoveRoot m (listToAlcoveTuple (N - 1) xs) : ℂ) := by
  rw [alcoveCycloNorm, evalRev_trimZerosRev, evalRev_reduceRev qTail hq, evalRev_reverse]
  have hfold : ∀ (ds : List ℕ) (v : List ℤ), v.length = m →
      (ds.foldl (fun acc d ↦ circStep m d acc) v).length = m ∧
        evalList (circleRoot m 1) (ds.foldl (fun acc d ↦ circStep m d acc) v) =
          (ds.map fun d : ℕ ↦ (2 : ℂ) - circleRoot m (d : ℤ) - circleRoot m (-(d : ℤ))).prod *
            evalList (circleRoot m 1) v := by
    intro ds
    induction ds with
    | nil => intro v hv; simp [hv]
    | cons d ds ih =>
      intro v hv
      have hlen1 : (circStep m d v).length = m := length_circStep d hv
      obtain ⟨hl2, he2⟩ := ih (circStep m d v) hlen1
      refine ⟨hl2, ?_⟩
      simp only [List.foldl_cons, he2, evalList_circStep hm d hv, List.map_cons, List.prod_cons]
      ring
  have hinit_len : (1 :: List.replicate (m - 1) (0 : ℤ)).length = m := by simp; omega
  have hinit_eval : evalList (circleRoot m 1) (1 :: List.replicate (m - 1) (0 : ℤ)) = 1 := by
    simp [evalList_replicate_zero]
  have hvec := (hfold (diffPairs m (0 :: xs)) _ hinit_len).2
  rw [hinit_eval, mul_one] at hvec
  rw [alcoveUnitVec, hvec, alcoveRoot_eq_normSq_vandermondeProd, vandermondeProd_eq_listVanderProd]
  have hofFn : List.ofFn (alcoveTupleC m (listToAlcoveTuple (N - 1) xs)) =
      (0 :: xs).map (circleRoot m) := by
    refine List.ext_getElem (by simp [hlen]; omega) fun i hi1 hi2 ↦ ?_
    have hiN : i < N := by simpa using hi1
    simp only [List.getElem_ofFn, alcoveTupleC_apply, List.getElem_map]
    congr 1
    cases i with
    | zero => simp [alcoveExtFin_zero hN]
    | succ j =>
      have hj' : j < N - 1 := by omega
      have hsucc := alcoveExtFin_succ hN (listToAlcoveTuple (N - 1) xs) ⟨j, hj'⟩
      rw [hsucc]
      have hj_xs : j < xs.length := by omega
      simp [listToAlcoveTuple, List.getD_eq_getElem?_getD, hj_xs]
  rw [hofFn, normSq_listVanderProd_circleRoot hm]

/-! ### Cyclotomic ring operations and polynomial injectivity -/

/-- Auxiliary low-degree-first list addition. -/
@[expose] def addRevAux : List ℤ → List ℤ → List ℤ
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a + b) :: addRevAux u v

/-- Adds two highest-degree-first integer lists. -/
@[expose] def addRev (u v : List ℤ) : List ℤ :=
  trimZerosRev (addRevAux u.reverse v.reverse).reverse

/-- Auxiliary low-degree-first list subtraction. -/
@[expose] def subRevAux : List ℤ → List ℤ → List ℤ
  | [], v => v.map (- ·)
  | u, [] => u
  | a :: u, b :: v => (a - b) :: subRevAux u v

/-- Subtracts two highest-degree-first integer lists. -/
@[expose] def subRev (u v : List ℤ) : List ℤ :=
  trimZerosRev (subRevAux u.reverse v.reverse).reverse

private lemma evalList_addRevAux (z : ℂ) (u v : List ℤ) :
    evalList z (addRevAux u v) = evalList z u + evalList z v := by
  induction u generalizing v with
  | nil => simp [addRevAux]
  | cons a u ih =>
    cases v with
    | nil => simp [addRevAux]
    | cons b v =>
      simp only [addRevAux, evalList_cons, ih v, Int.cast_add]
      ring

private lemma evalList_subRevAux (z : ℂ) (u v : List ℤ) :
    evalList z (subRevAux u v) = evalList z u - evalList z v := by
  induction u generalizing v with
  | nil =>
    simp only [subRevAux, evalList_nil, zero_sub]
    induction v with
    | nil => simp
    | cons b v ih => simp [ih]; ring
  | cons a u ih =>
    cases v with
    | nil => simp [subRevAux]
    | cons b v =>
      simp only [subRevAux, evalList_cons, ih v, Int.cast_sub]
      ring

theorem evalRev_addRev (z : ℂ) (u v : List ℤ) :
    evalRev z (addRev u v) = evalRev z u + evalRev z v := by
  rw [addRev, evalRev_trimZerosRev, evalRev_reverse, evalList_addRevAux, ← evalRev_reverse,
    ← evalRev_reverse, List.reverse_reverse, List.reverse_reverse]

theorem evalRev_subRev (z : ℂ) (u v : List ℤ) :
    evalRev z (subRev u v) = evalRev z u - evalRev z v := by
  rw [subRev, evalRev_trimZerosRev, evalRev_reverse, evalList_subRevAux, ← evalRev_reverse,
    ← evalRev_reverse, List.reverse_reverse, List.reverse_reverse]

/-- Auxiliary low-degree-first schoolbook list multiplication. -/
@[expose] def mulListAux : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => addRevAux (bs.map (a * ·)) (0 :: mulListAux as bs)

private lemma evalList_mulListAux (z : ℂ) (u v : List ℤ) :
    evalList z (mulListAux u v) = evalList z u * evalList z v := by
  have hmap : ∀ a : ℤ, evalList z (v.map (a * ·)) = (a : ℂ) * evalList z v := by
    intro a
    induction v with
    | nil => simp
    | cons b v ihv =>
      simp only [List.map_cons, evalList_cons, Int.cast_mul, ihv]
      ring
  induction u with
  | nil => simp [mulListAux]
  | cons a u ih =>
    simp only [mulListAux, evalList_addRevAux, evalList_cons, hmap, ih]
    ring

/-- Multiplies two highest-degree-first lists and reduces modulo `X ^ qTail.length + qTail`. -/
@[expose] def mulRev (qTail u v : List ℤ) : List ℤ :=
  trimZerosRev (reduceRev qTail (mulListAux u.reverse v.reverse).reverse)

theorem evalRev_mulRev {z : ℂ} (qTail : List ℤ) (hq : z ^ qTail.length + evalRev z qTail = 0)
    (u v : List ℤ) : evalRev z (mulRev qTail u v) = evalRev z u * evalRev z v := by
  rw [mulRev, evalRev_trimZerosRev, evalRev_reduceRev qTail hq, evalRev_reverse,
    evalList_mulListAux, ← evalRev_reverse, ← evalRev_reverse, List.reverse_reverse,
    List.reverse_reverse]

/-- Converts a highest-degree-first list of integer coefficients to a polynomial in `ℤ[X]`. -/
noncomputable def revCoeffsToPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c * X ^ cs.length + revCoeffsToPoly cs

@[simp] theorem revCoeffsToPoly_nil : revCoeffsToPoly [] = 0 := by rfl

@[simp] theorem revCoeffsToPoly_cons (c : ℤ) (cs : List ℤ) :
    revCoeffsToPoly (c :: cs) = C c * X ^ cs.length + revCoeffsToPoly cs := by rfl

theorem eval_revCoeffsToPoly_map (z : ℂ) (cs : List ℤ) :
    ((revCoeffsToPoly cs).map (Int.castRingHom ℂ)).eval z = evalRev z cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [revCoeffsToPoly_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, evalRev_cons, ih]
    simp

theorem degree_revCoeffsToPoly_lt (cs : List ℤ) :
    (revCoeffsToPoly cs).degree < (cs.length : WithBot ℕ) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [revCoeffsToPoly_cons, List.length_cons, Nat.cast_succ]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      refine (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)).trans_lt ?_
      rw [zero_add]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self cs.length)
    · exact lt_trans ih (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self cs.length))

private lemma coeff_revCoeffsToPoly_of_ge {cs : List ℤ} {k : ℕ} (hk : cs.length ≤ k) :
    (revCoeffsToPoly cs).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (degree_revCoeffsToPoly_lt cs) (WithBot.coe_le_coe.mpr hk))

private lemma degree_revCoeffsToPoly_eq_of_head_ne_zero {c : ℤ} (hc : c ≠ 0) (cs : List ℤ) :
    (revCoeffsToPoly (c :: cs)).natDegree = cs.length := by
  have hcoeff : (revCoeffsToPoly (c :: cs)).coeff cs.length = c := by
    simp [revCoeffsToPoly_cons, coeff_revCoeffsToPoly_of_ge le_rfl]
  have hp0 : revCoeffsToPoly (c :: cs) ≠ 0 := fun h ↦ by
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact hc hcoeff.symm
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc))
  have hdeg : (revCoeffsToPoly (c :: cs)).degree < ((cs.length + 1 : ℕ) : WithBot ℕ) := by
    simpa using degree_revCoeffsToPoly_lt (c :: cs)
  exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hdeg)

private lemma revCoeffsToPoly_inj_of_length_eq :
    ∀ {u v : List ℤ}, u.length = v.length → revCoeffsToPoly u = revCoeffsToPoly v → u = v
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff as.length) heq
    rw [revCoeffsToPoly_cons, revCoeffsToPoly_cons, ← hlen] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
      coeff_revCoeffsToPoly_of_ge le_rfl, coeff_revCoeffsToPoly_of_ge hlen.symm.le,
      add_zero] at hc
    have ha_eq : a = b := hc
    subst ha_eq
    have htail : revCoeffsToPoly as = revCoeffsToPoly bs := by
      have heq' := heq
      rw [revCoeffsToPoly_cons, revCoeffsToPoly_cons, ← hlen] at heq'
      exact add_left_cancel heq'
    exact congrArg (a :: ·) (revCoeffsToPoly_inj_of_length_eq hlen htail)

/-- `revCoeffsToPoly` is injective on highest-degree-first lists without leading zeros. -/
theorem revCoeffsToPoly_inj_of_noLeadingZero {u v : List ℤ}
    (hu : u.head? ≠ some 0) (hv : v.head? ≠ some 0)
    (heq : revCoeffsToPoly u = revCoeffsToPoly v) : u = v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      exfalso
      have hb : b ≠ 0 := by simpa using hv
      have hc := congrArg (fun p : ℤ[X] ↦ p.coeff bs.length) heq
      have hcb : 0 = b := by
        simpa [revCoeffsToPoly_cons, coeff_revCoeffsToPoly_of_ge le_rfl] using hc
      exact hb hcb.symm
  | cons a as =>
    cases v with
    | nil =>
      exfalso
      have ha : a ≠ 0 := by simpa using hu
      have hc := congrArg (fun p : ℤ[X] ↦ p.coeff as.length) heq
      have hca : a = 0 := by
        simpa [revCoeffsToPoly_cons, coeff_revCoeffsToPoly_of_ge le_rfl] using hc
      exact ha hca
    | cons b bs =>
      have ha : a ≠ 0 := by simpa using hu
      have hb : b ≠ 0 := by simpa using hv
      have hna := degree_revCoeffsToPoly_eq_of_head_ne_zero ha as
      have hnb := degree_revCoeffsToPoly_eq_of_head_ne_zero hb bs
      have hlen : (a :: as).length = (b :: bs).length := by
        simp only [List.length_cons, ← hna, ← hnb, heq]
      exact revCoeffsToPoly_inj_of_length_eq hlen heq

private lemma length_reduceRevFuel_le (qTail : List ℤ) :
    ∀ (fuel : ℕ) (v : List ℤ), v.length ≤ fuel + qTail.length →
      (reduceRevFuel fuel qTail v).length ≤ qTail.length
  | 0, _, hv => by simpa [reduceRevFuel] using hv
  | _ + 1, [], _ => by simp [reduceRevFuel]
  | fuel + 1, c :: cs, hv => by
    simp only [reduceRevFuel]
    split_ifs with h
    · refine length_reduceRevFuel_le qTail fuel (subPrefix c qTail cs) ?_
      rw [length_subPrefix c qTail cs h]
      simp only [List.length_cons] at hv
      omega
    · simp only [List.length_cons]
      omega

theorem length_reduceRev_le (qTail v : List ℤ) : (reduceRev qTail v).length ≤ qTail.length :=
  length_reduceRevFuel_le qTail v.length v (Nat.le_add_right _ _)

theorem length_trimZerosRev_le (v : List ℤ) : (trimZerosRev v).length ≤ v.length := by
  induction v with
  | nil => simp [trimZerosRev]
  | cons a v ih =>
    by_cases ha : a = 0
    · subst ha
      exact ih.trans (Nat.le_succ _)
    · have htrim : trimZerosRev (a :: v) = a :: v := by
        cases a with
        | ofNat n =>
          cases n with
          | zero => contradiction
          | succ _ => rfl
        | negSucc _ => rfl
      rw [htrim]

theorem head?_trimZerosRev_ne_zero (v : List ℤ) : (trimZerosRev v).head? ≠ some 0 := by
  induction v with
  | nil => simp [trimZerosRev]
  | cons a v ih =>
    by_cases ha : a = 0
    · subst ha
      simpa [trimZerosRev] using ih
    · have htrim : trimZerosRev (a :: v) = a :: v := by
        cases a with
        | ofNat n =>
          cases n with
          | zero => contradiction
          | succ _ => rfl
        | negSucc _ => rfl
      rw [htrim]
      simpa using ha

theorem length_alcoveCycloNorm_le (m : ℕ) (qTail xs : List ℤ) :
    (alcoveCycloNorm m qTail xs).length ≤ qTail.length :=
  (length_trimZerosRev_le _).trans (length_reduceRev_le qTail _)

theorem head?_alcoveCycloNorm_ne_zero (m : ℕ) (qTail xs : List ℤ) :
    (alcoveCycloNorm m qTail xs).head? ≠ some 0 :=
  head?_trimZerosRev_ne_zero _

/-- Injectivity of cyclotomic evaluation at $\zeta_m$ on trimmed integer vectors of degree
less than $\varphi(m)$. -/
theorem evalRev_inj_of_noLeadingZero {m : ℕ} (hm : 2 ≤ m) {u v : List ℤ}
    (hu_nz : u.head? ≠ some 0) (hv_nz : v.head? ≠ some 0)
    (hu_len : u.length ≤ Nat.totient m) (hv_len : v.length ≤ Nat.totient m)
    (heq : evalRev (circleRoot m 1) u = evalRev (circleRoot m 1) v) : u = v := by
  let P : ℚ[X] := (revCoeffsToPoly u - revCoeffsToPoly v).map (Int.castRingHom ℚ)
  have hP_aeval : Polynomial.aeval (circleRoot m 1) P = 0 := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext fun n ↦ by simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp only [P, Polynomial.map_map, hcomp, Polynomial.map_sub, Polynomial.eval_sub,
      eval_revCoeffsToPoly_map, heq, sub_self]
  have hmin_dvd : minpoly ℚ (circleRoot m 1) ∣ P := minpoly.dvd ℚ _ hP_aeval
  have hcyc_eq : Polynomial.cyclotomic m ℚ = minpoly ℚ (circleRoot m 1) :=
    Polynomial.cyclotomic_eq_minpoly_rat (circleRoot_one_isPrimitiveRoot (by omega)) (by omega)
  rw [← hcyc_eq] at hmin_dvd
  have hcyc_ne : Polynomial.cyclotomic m ℚ ≠ 0 :=
    (Polynomial.cyclotomic.irreducible_rat (n := m) (by omega)).ne_zero
  have hcyc_deg : (Polynomial.cyclotomic m ℚ).degree = (Nat.totient m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hcyc_ne, Polynomial.natDegree_cyclotomic]
  have hdeg_lt : P.degree < (Polynomial.cyclotomic m ℚ).degree := by
    rw [hcyc_deg]
    simp only [P, Polynomial.map_sub]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · refine Polynomial.degree_map_le.trans_lt ?_
      exact (degree_revCoeffsToPoly_lt u).trans_le (WithBot.coe_le_coe.mpr hu_len)
    · refine Polynomial.degree_map_le.trans_lt ?_
      exact (degree_revCoeffsToPoly_lt v).trans_le (WithBot.coe_le_coe.mpr hv_len)
  have hP0 : P = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hmin_dvd hdeg_lt
  have hZ0 : revCoeffsToPoly u - revCoeffsToPoly v = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [P] using hP0)
  exact revCoeffsToPoly_inj_of_noLeadingZero hu_nz hv_nz (sub_eq_zero.mp hZ0)

/-! ### Monic cyclotomic annihilators for $m \in \{4, 5, 6, 7, 8, 9, 10, 13\}$ -/

private lemma evalRev_replicate_one (z : ℂ) (k : ℕ) :
    evalRev z (List.replicate k 1) = ∑ i ∈ Finset.range k, z ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, evalRev_cons, List.length_replicate, ih, Finset.sum_range_succ,
      Int.cast_one, one_mul, add_comm]

theorem cycloAnnih_of_prime {p : ℕ} (hp : Nat.Prime p) :
    (List.replicate (p - 1) 1).length = Nat.totient p ∧
      circleRoot p 1 ^ (List.replicate (p - 1) 1).length +
        evalRev (circleRoot p 1) (List.replicate (p - 1) 1) = 0 := by
  refine ⟨by simp [Nat.totient_prime hp], ?_⟩
  rw [List.length_replicate, evalRev_replicate_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hpart : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  have hsum : (∑ i ∈ Finset.range p, circleRoot p 1 ^ i) =
      circleRoot p 1 ^ (p - 1) + ∑ i ∈ Finset.range (p - 1), circleRoot p 1 ^ i := by
    rw [hpart, Finset.sum_insert (by simp)]
  rw [← hsum]
  have hprim := circleRoot_one_isPrimitiveRoot hp.one_le
  have hne : circleRoot p 1 - 1 ≠ 0 := sub_ne_zero.mpr (hprim.ne_one hp.one_lt)
  have hmul : (∑ i ∈ Finset.range p, circleRoot p 1 ^ i) * (circleRoot p 1 - 1) = 0 := by
    rw [geom_sum_mul, hprim.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right hne

theorem cycloAnnih_four :
    ([0, 1] : List ℤ).length = Nat.totient 4 ∧
      circleRoot 4 1 ^ ([0, 1] : List ℤ).length + evalRev (circleRoot 4 1) [0, 1] = 0 := by
  refine ⟨by decide, ?_⟩
  have hprim := circleRoot_one_isPrimitiveRoot (m := 4) (by omega)
  have h4 : circleRoot 4 1 ^ 4 = 1 := hprim.pow_eq_one
  have h2 : circleRoot 4 1 ^ 2 ≠ 1 := fun h ↦ by
    have hd := Nat.le_of_dvd (by omega) ((hprim.pow_eq_one_iff_dvd 2).mp h)
    omega
  have hmul : (circleRoot 4 1 ^ 2 - 1) * (circleRoot 4 1 ^ 2 + 1) = 0 := by
    linear_combination h4
  simpa [evalRev_cons] using (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h2)

theorem cycloAnnih_six :
    ([-1, 1] : List ℤ).length = Nat.totient 6 ∧
      circleRoot 6 1 ^ ([-1, 1] : List ℤ).length + evalRev (circleRoot 6 1) [-1, 1] = 0 := by
  refine ⟨by decide, ?_⟩
  have hprim := circleRoot_one_isPrimitiveRoot (m := 6) (by omega)
  have h6 : circleRoot 6 1 ^ 6 = 1 := hprim.pow_eq_one
  have h3 : circleRoot 6 1 ^ 3 ≠ 1 := fun h ↦ by
    have hd := Nat.le_of_dvd (by omega) ((hprim.pow_eq_one_iff_dvd 3).mp h)
    omega
  have h2 : circleRoot 6 1 ^ 2 ≠ 1 := fun h ↦ by
    have hd := Nat.le_of_dvd (by omega) ((hprim.pow_eq_one_iff_dvd 2).mp h)
    omega
  have h3neg : circleRoot 6 1 ^ 3 + 1 = 0 := by
    have hmul : (circleRoot 6 1 ^ 3 - 1) * (circleRoot 6 1 ^ 3 + 1) = 0 := by
      linear_combination h6
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h3)
  have hne : circleRoot 6 1 + 1 ≠ 0 := fun h ↦ h2 (by linear_combination (circleRoot 6 1 - 1) * h)
  have hmul : (circleRoot 6 1 + 1) * (circleRoot 6 1 ^ 2 - circleRoot 6 1 + 1) = 0 := by
    linear_combination h3neg
  have hres := (mul_eq_zero.mp hmul).resolve_left hne
  simpa [evalRev_cons] using by linear_combination hres

theorem cycloAnnih_eight :
    ([0, 0, 0, 1] : List ℤ).length = Nat.totient 8 ∧
      circleRoot 8 1 ^ ([0, 0, 0, 1] : List ℤ).length +
        evalRev (circleRoot 8 1) [0, 0, 0, 1] = 0 := by
  refine ⟨by decide, ?_⟩
  have hprim := circleRoot_one_isPrimitiveRoot (m := 8) (by omega)
  have h8 : circleRoot 8 1 ^ 8 = 1 := hprim.pow_eq_one
  have h4 : circleRoot 8 1 ^ 4 ≠ 1 := fun h ↦ by
    have hd := Nat.le_of_dvd (by omega) ((hprim.pow_eq_one_iff_dvd 4).mp h)
    omega
  have hmul : (circleRoot 8 1 ^ 4 - 1) * (circleRoot 8 1 ^ 4 + 1) = 0 := by
    linear_combination h8
  simpa [evalRev_cons] using (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h4)

theorem cycloAnnih_nine :
    ([0, 0, 1, 0, 0, 1] : List ℤ).length = Nat.totient 9 ∧
      circleRoot 9 1 ^ ([0, 0, 1, 0, 0, 1] : List ℤ).length +
        evalRev (circleRoot 9 1) [0, 0, 1, 0, 0, 1] = 0 := by
  refine ⟨by decide, ?_⟩
  have hprim := circleRoot_one_isPrimitiveRoot (m := 9) (by omega)
  have h9 : circleRoot 9 1 ^ 9 = 1 := hprim.pow_eq_one
  have h3 : circleRoot 9 1 ^ 3 ≠ 1 := fun h ↦ by
    have hd := Nat.le_of_dvd (by omega) ((hprim.pow_eq_one_iff_dvd 3).mp h)
    omega
  have hmul : (circleRoot 9 1 ^ 3 - 1) *
      (circleRoot 9 1 ^ 6 + circleRoot 9 1 ^ 3 + 1) = 0 := by
    linear_combination h9
  have hres := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h3)
  simpa [evalRev_cons] using by linear_combination hres

theorem cycloAnnih_ten :
    ([-1, 1, -1, 1] : List ℤ).length = Nat.totient 10 ∧
      circleRoot 10 1 ^ ([-1, 1, -1, 1] : List ℤ).length +
        evalRev (circleRoot 10 1) [-1, 1, -1, 1] = 0 := by
  refine ⟨by decide, ?_⟩
  have hprim := circleRoot_one_isPrimitiveRoot (m := 10) (by omega)
  have h10 : circleRoot 10 1 ^ 10 = 1 := hprim.pow_eq_one
  have h5 : circleRoot 10 1 ^ 5 ≠ 1 := fun h ↦ by
    have hd := Nat.le_of_dvd (by omega) ((hprim.pow_eq_one_iff_dvd 5).mp h)
    omega
  have h2 : circleRoot 10 1 ^ 2 ≠ 1 := fun h ↦ by
    have hd := Nat.le_of_dvd (by omega) ((hprim.pow_eq_one_iff_dvd 2).mp h)
    omega
  have h5neg : circleRoot 10 1 ^ 5 + 1 = 0 := by
    have hmul : (circleRoot 10 1 ^ 5 - 1) * (circleRoot 10 1 ^ 5 + 1) = 0 := by
      linear_combination h10
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h5)
  have hne : circleRoot 10 1 + 1 ≠ 0 := fun h ↦
    h2 (by linear_combination (circleRoot 10 1 - 1) * h)
  have hmul : (circleRoot 10 1 + 1) *
      (circleRoot 10 1 ^ 4 - circleRoot 10 1 ^ 3 + circleRoot 10 1 ^ 2 -
        circleRoot 10 1 + 1) = 0 := by
    linear_combination h5neg
  have hres := (mul_eq_zero.mp hmul).resolve_left hne
  simpa [evalRev_cons] using by linear_combination hres

end Papers.arxiv_2609_36088
