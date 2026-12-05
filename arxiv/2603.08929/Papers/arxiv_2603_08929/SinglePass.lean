module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín Guzmán, "bsort: A theoretically
   efficient non-comparison-based sorting algorithm for integer and floating-point numbers",
   arXiv:2603.08929, https://arxiv.org/abs/2603.08929. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Perm.Basic

/-!
# Algorithm 1: Single-Pass Bitwise Partition (`singlePassBSort`)

This module formalizes Algorithm 1 (`alg:single-pass-bsort`, `main.tex:181-230`) of
arXiv:2603.08929, which partitions an array slice `[ps, pe)` in-place according to a bitmask `m`
and a sort direction `asc`.

## Main definitions

- `Papers.arxiv_2603_08929.arraySlice`: the half-open slice `[ps, pe)` of an array as a list.
- `Papers.arxiv_2603_08929.passesMask`: the bitwise predicate from `main.tex:198`.
- `Papers.arxiv_2603_08929.singlePassBSortLoop`: the in-place two-pointer partitioning loop.
- `Papers.arxiv_2603_08929.singlePassBSort`: Algorithm 1 (`alg:single-pass-bsort`).

## Main results

- `Papers.arxiv_2603_08929.singlePassBSort_size`: `singlePassBSort` preserves array length.
- `Papers.arxiv_2603_08929.singlePassBSort_bounds`: returned split index `k` lies in `[ps, pe]`.
- `Papers.arxiv_2603_08929.singlePassBSort_outside`: entries outside `[ps, pe)` are unchanged.
- `Papers.arxiv_2603_08929.singlePassBSort_perm_slice`: `[ps, pe)` is permuted in-place.
- `Papers.arxiv_2603_08929.singlePassBSort_perm`: the full array is a permutation of the input.
- `Papers.arxiv_2603_08929.singlePassBSort_partition_bit`: exact Algorithm 1 output invariant for
  single-bit masks `m = 1 <<< b` (`main.tex:192`).
-/

public section

namespace Papers.arxiv_2603_08929

/-- The half-open slice `[ps, pe)` of an array `a`, viewed as a list. -/
@[expose] def arraySlice {α : Type*} (a : Array α) (ps pe : ℕ) : List α :=
  (a.toList.drop ps).take (pe - ps)

/-- Length of `arraySlice a ps pe` when `pe ≤ a.size`. -/
theorem arraySlice_length {α : Type*} (a : Array α) {ps pe : ℕ}
    (hpe : pe ≤ a.size) : (arraySlice a ps pe).length = pe - ps := by
  simp only [arraySlice, List.length_take, List.length_drop, Array.length_toList]
  omega

/-- Indexing into `arraySlice a ps pe`. -/
theorem arraySlice_getElem {α : Type*} (a : Array α) {ps pe j : ℕ}
    (hj : j < (arraySlice a ps pe).length) :
    (arraySlice a ps pe)[j] = a[ps + j]'(by
      simp only [arraySlice, List.length_take, List.length_drop, Array.length_toList] at hj
      omega) := by
  simp [arraySlice]

/-- Membership characterization for `arraySlice a ps pe`. -/
theorem mem_arraySlice_iff {α : Type*} {a : Array α} {ps pe : ℕ} {x : α}
    (hpe : pe ≤ a.size) :
    x ∈ arraySlice a ps pe ↔ ∃ (i : ℕ) (hi : i < a.size), ps ≤ i ∧ i < pe ∧ a[i] = x := by
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨j, hj, hEq⟩
    have hj' : j < pe - ps := by
      rwa [arraySlice_length a hpe] at hj
    rw [arraySlice_getElem] at hEq
    exact ⟨ps + j, by omega, by omega, by omega, hEq⟩
  · rintro ⟨i, hi, hps, hlt, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i - ps, ?_, ?_⟩
    · rw [arraySlice_length a hpe]; omega
    · rw [arraySlice_getElem]
      have hidx : ps + (i - ps) = i := by omega
      simp only [hidx]

/-- Full-array slice `[0, a.size)` equals `a.toList`. -/
@[simp] theorem arraySlice_full {α : Type*} (a : Array α) :
    arraySlice a 0 a.size = a.toList := by
  simp [arraySlice, List.take_of_length_le]

/-- Splitting `arraySlice a ps pe` at an intermediate index `k ∈ [ps, pe]`. -/
theorem arraySlice_append {α : Type*} (a : Array α) {ps k pe : ℕ}
    (hpk : ps ≤ k) (hke : k ≤ pe) :
    arraySlice a ps pe = arraySlice a ps k ++ arraySlice a k pe := by
  apply List.ext_getElem
  · simp only [arraySlice, List.length_append, List.length_take, List.length_drop,
      Array.length_toList]
    omega
  · intro j h₁ h₂
    simp only [arraySlice, List.length_take, List.length_drop, Array.length_toList] at h₁
    by_cases hjk : j < k - ps
    · have hlen : j < (arraySlice a ps k).length := by
        simp only [arraySlice, List.length_take, List.length_drop, Array.length_toList]
        omega
      rw [List.getElem_append_left hlen, arraySlice_getElem, arraySlice_getElem]
    · have hlen : ¬ j < (arraySlice a ps k).length := by
        simp only [arraySlice, List.length_take, List.length_drop, Array.length_toList]
        omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlen), arraySlice_getElem,
        arraySlice_getElem]
      have hlen_eq : (arraySlice a ps k).length = k - ps := by
        simp only [arraySlice, List.length_take, List.length_drop, Array.length_toList]
        omega
      have hidx : k + (j - (arraySlice a ps k).length) = ps + j := by omega
      simp only [hidx]

/-- Two arrays agreeing on `[ps, pe)` have identical `arraySlice`s. -/
theorem arraySlice_congr {α : Type*} {a b : Array α} {ps pe : ℕ}
    (hpa : pe ≤ a.size) (hpb : pe ≤ b.size)
    (heq : ∀ i, (hia : i < a.size) → (hib : i < b.size) → ps ≤ i → i < pe → a[i] = b[i]) :
    arraySlice a ps pe = arraySlice b ps pe := by
  apply List.ext_getElem
  · rw [arraySlice_length a hpa, arraySlice_length b hpb]
  · intro j h₁ h₂
    rw [arraySlice_getElem, arraySlice_getElem]
    rw [arraySlice_length a hpa] at h₁
    exact heq (ps + j) (by omega) (by omega) (by omega) (by omega)

/-- Swapping an index with itself leaves an array unchanged. -/
private theorem array_swap_self {α : Type*} (a : Array α) {i : ℕ} (hi : i < a.size) :
    a.swap i i hi hi = a := by
  apply Array.ext
  · exact Array.size_swap
  · intro j hj₁ hj₂
    rw [Array.getElem_swap]
    split_ifs with h1
    · subst h1; rfl
    · rfl

/-- Swapping an index with itself via `swapIfInBounds` leaves an array unchanged. -/
private theorem array_swapIfInBounds_self {α : Type*} (a : Array α) (i : ℕ) :
    a.swapIfInBounds i i = a := by
  by_cases hi : i < a.size
  · simp [Array.swapIfInBounds, hi, array_swap_self]
  · simp [Array.swapIfInBounds, hi]

/-- Swapping two indices inside `[ps, pe)` permutes `arraySlice a ps pe`. -/
theorem arraySlice_swapIfInBounds_perm {α : Type*} (a : Array α) {ps pe i k : ℕ}
    (hpe : pe ≤ a.size) (hi_lo : ps ≤ i) (hi_hi : i < pe) (hk_lo : ps ≤ k) (hk_hi : k < pe) :
    (arraySlice (a.swapIfInBounds i k) ps pe).Perm (arraySlice a ps pe) := by
  classical
  have hi : i < a.size := by omega
  have hk : k < a.size := by omega
  have hswap : a.swapIfInBounds i k = a.swap i k hi hk := by
    simp [Array.swapIfInBounds, hi, hk]
  rw [hswap]
  have hsize : (a.swap i k hi hk).size = a.size := Array.size_swap
  have hlen1 : (arraySlice (a.swap i k hi hk) ps pe).length = pe - ps :=
    arraySlice_length _ (by omega)
  have hlen2 : (arraySlice a ps pe).length = pe - ps :=
    arraySlice_length _ hpe
  let p : ℕ := i - ps
  let q : ℕ := k - ps
  have hp_lt : p < (arraySlice a ps pe).length := by omega
  have hq_lt : q < (arraySlice a ps pe).length := by omega
  have hset : arraySlice (a.swap i k hi hk) ps pe =
      ((arraySlice a ps pe).set p (arraySlice a ps pe)[q]).set q (arraySlice a ps pe)[p] := by
    apply List.ext_getElem
    · simp [hlen1, hlen2]
    · intro j hj₁ hj₂
      have hj_lt : j < pe - ps := by omega
      rw [arraySlice_getElem, Array.getElem_swap]
      have hp_eq : (arraySlice a ps pe)[p] = a[i] := by
        rw [arraySlice_getElem]
        have hidx : ps + p = i := by omega
        simp only [hidx]
      have hq_eq : (arraySlice a ps pe)[q] = a[k] := by
        rw [arraySlice_getElem]
        have hidx : ps + q = k := by omega
        simp only [hidx]
      by_cases hjq : j = q
      · simp only [hjq, List.getElem_set_self, hp_eq]
        have hkj : ps + q = k := by omega
        by_cases hij : ps + q = i
        · have hik : k = i := by omega
          simp [hij, hik]
        · have hki : k ≠ i := fun h => hij (hkj.trans h)
          simp [hkj, hki]
      · rw [List.getElem_set_ne (by omega)]
        by_cases hjp : j = p
        · simp only [hjp, List.getElem_set_self, hq_eq]
          have hij : ps + p = i := by omega
          simp [hij]
        · rw [List.getElem_set_ne (by omega), arraySlice_getElem]
          have hne_i : ps + j ≠ i := by omega
          have hne_k : ps + j ≠ k := by omega
          simp [hne_i, hne_k]
  rw [hset, List.perm_iff_count]
  intro y
  let l := arraySlice a ps pe
  by_cases hpq : p = q
  · simp only [hpq, List.set_getElem_self]
  · have h1 : ((l.set p l[q]).set q l[p]).count y =
        (l.set p l[q]).count y -
        (if (l.set p l[q])[q]'(by simp [l, hq_lt]) == y then 1 else 0) +
        (if l[p] == y then 1 else 0) :=
      List.count_set (by simp [l, hq_lt])
    have h2 : (l.set p l[q]).count y =
        l.count y - (if l[p] == y then 1 else 0) + (if l[q] == y then 1 else 0) :=
      List.count_set hp_lt
    have h3 : (l.set p l[q])[q]'(by simp [l, hq_lt]) = l[q] :=
      List.getElem_set_ne (by omega) _
    have hcp : (if l[p] == y then 1 else 0) ≤ l.count y := by
      split_ifs with h
      · exact List.count_pos_iff.mpr (by
          rw [beq_iff_eq] at h; rw [← h]; exact List.getElem_mem hp_lt)
      · exact Nat.zero_le _
    have hcq : (if l[q] == y then 1 else 0) ≤ l.count y := by
      split_ifs with h
      · exact List.count_pos_iff.mpr (by
          rw [beq_iff_eq] at h; rw [← h]; exact List.getElem_mem hq_lt)
      · exact Nat.zero_le _
    change ((l.set p l[q]).set q l[p]).count y = l.count y
    rw [h1, h3, h2]
    omega

/-- Bitwise pass predicate from Algorithm 1 (`main.tex:198`): returns `true` when `x` belongs
in the front partition `[ps, k)` for mask `m` and direction `asc`. -/
@[expose] def passesMask {w : ℕ} (x m : BitVec w) (asc : Bool) : Bool :=
  (asc && !((x &&& m) != 0)) || (!asc && ((x &&& m) != 0))

/-- Characterization of `passesMask x m true = true`. -/
theorem passesMask_true_iff {w : ℕ} (x m : BitVec w) :
    passesMask x m true = true ↔ x &&& m = 0 := by
  simp [passesMask]

/-- Characterization of `passesMask x m true = false`. -/
theorem passesMask_true_false_iff {w : ℕ} (x m : BitVec w) :
    passesMask x m true = false ↔ x &&& m ≠ 0 := by
  simp [passesMask]

/-- Characterization of `passesMask x m false = true`. -/
theorem passesMask_false_iff {w : ℕ} (x m : BitVec w) :
    passesMask x m false = true ↔ x &&& m ≠ 0 := by
  simp [passesMask]

/-- Characterization of `passesMask x m false = false`. -/
theorem passesMask_false_false_iff {w : ℕ} (x m : BitVec w) :
    passesMask x m false = false ↔ x &&& m = 0 := by
  simp [passesMask]

/-- For a single-bit mask `m = 1 <<< b` (`b < w`), `x &&& m = 0` iff bit `b` of `x` is `false`. -/
theorem and_one_shiftLeft_eq_zero_iff {w : ℕ} (x : BitVec w) {b : ℕ} (hb : b < w) :
    x &&& ((1 : BitVec w) <<< b) = 0 ↔ x.getLsbD b = false := by
  constructor
  · intro h
    have hbit := congrArg (fun v : BitVec w => v.getLsbD b) h
    simpa [hb] using hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    by_cases htb : t = b
    · subst htb; simp [h]
    · by_cases hbt : b ≤ t
      · have hne : t - b ≠ 0 := by omega
        simp [hne]
      · simp [hbt]

/-- For a single-bit mask `m = 1 <<< b` (`b < w`), `x &&& m ≠ 0` iff `x &&& m = m`. -/
theorem and_one_shiftLeft_ne_zero_iff_eq {w : ℕ} (x : BitVec w) {b : ℕ} (hb : b < w) :
    x &&& ((1 : BitVec w) <<< b) ≠ 0 ↔ x &&& ((1 : BitVec w) <<< b) = (1 : BitVec w) <<< b := by
  constructor
  · intro hne
    have htrue : x.getLsbD b = true := by
      cases hx : x.getLsbD b
      · exact False.elim (hne ((and_one_shiftLeft_eq_zero_iff x hb).mpr hx))
      · rfl
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    by_cases htb : t = b
    · subst htb; simp [htrue]
    · by_cases hbt : b ≤ t
      · have hne' : t - b ≠ 0 := by omega
        simp [hne']
      · simp [hbt]
  · intro heq hzero
    rw [hzero] at heq
    have hbit := congrArg (fun v : BitVec w => v.getLsbD b) heq
    simp [hb] at hbit

/-- For a single-bit mask `m = 1 <<< b` (`b < w`), `x &&& m ≠ 0` iff bit `b` of `x` is `true`. -/
theorem and_one_shiftLeft_ne_zero_iff {w : ℕ} (x : BitVec w) {b : ℕ} (hb : b < w) :
    x &&& ((1 : BitVec w) <<< b) ≠ 0 ↔ x.getLsbD b = true := by
  rw [ne_eq, and_one_shiftLeft_eq_zero_iff x hb]
  cases x.getLsbD b <;> simp

/-- For a single-bit mask `m = 1 <<< b` (`b < w`), `passesMask x m asc = true` iff
`x.getLsbD b = !asc`. -/
theorem passesMask_one_shiftLeft_iff {w : ℕ} (x : BitVec w) {b : ℕ} (hb : b < w) (asc : Bool) :
    passesMask x ((1 : BitVec w) <<< b) asc = true ↔ x.getLsbD b = !asc := by
  cases asc
  · rw [passesMask_false_iff, and_one_shiftLeft_ne_zero_iff x hb]; rfl
  · rw [passesMask_true_iff, and_one_shiftLeft_eq_zero_iff x hb]; rfl

/-- Loop body of Algorithm 1 (`singlePassBSort`, `main.tex:197-203`), performing `steps`
iterations scanning `i` upward while maintaining write pointer `k`. -/
@[expose] def singlePassBSortLoop {w : ℕ} :
    ℕ → Array (BitVec w) → BitVec w → ℕ → ℕ → Bool → Array (BitVec w) × ℕ
  | 0, a, _, _, k, _ => (a, k)
  | steps + 1, a, m, i, k, asc =>
    let x := a.getD i 0
    if passesMask x m asc then
      singlePassBSortLoop steps (a.swapIfInBounds i k) m (i + 1) (k + 1) asc
    else
      singlePassBSortLoop steps a m (i + 1) k asc

/-- Algorithm 1 (`alg:single-pass-bsort`, `main.tex:181-230`): in-place bitwise partition of the
half-open slice `[ps, pe)` of `a` with bitmask `m` and direction `asc`, returning `(a', k)`. -/
@[expose] def singlePassBSort {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) : Array (BitVec w) × ℕ :=
  singlePassBSortLoop (pe - ps) a m ps ps asc

/-- Combined loop invariant of `singlePassBSortLoop`. -/
private theorem singlePassBSortLoop_spec {w : ℕ} (steps : ℕ) (a : Array (BitVec w)) (m : BitVec w)
    (ps i k : ℕ) (asc : Bool)
    (hpk : ps ≤ k) (hki : k ≤ i) (hpe : i + steps ≤ a.size)
    (hfront : ∀ j, (hj : j < a.size) → ps ≤ j → j < k → passesMask a[j] m asc = true)
    (hback : ∀ j, (hj : j < a.size) → k ≤ j → j < i → passesMask a[j] m asc = false) :
    let pe := i + steps
    let res := singlePassBSortLoop steps a m i k asc
    res.1.size = a.size ∧
    k ≤ res.2 ∧ res.2 ≤ pe ∧
    (∀ j, (hj₁ : j < res.1.size) → (hj₂ : j < a.size) →
      (j < ps ∨ pe ≤ j) → res.1[j] = a[j]) ∧
    (arraySlice res.1 ps pe).Perm (arraySlice a ps pe) ∧
    (∀ j, (hj : j < res.1.size) → ps ≤ j → j < res.2 → passesMask res.1[j] m asc = true) ∧
    (∀ j, (hj : j < res.1.size) → res.2 ≤ j → j < pe → passesMask res.1[j] m asc = false) := by
  induction steps generalizing a i k with
  | zero =>
    exact ⟨rfl, Nat.le_refl k, hki, fun _ _ _ _ => rfl, List.Perm.refl _, hfront, hback⟩
  | succ d ih =>
    have hi_lt : i < a.size := by omega
    have hk_lt : k < a.size := by omega
    have hpe_eq : i + (d + 1) = (i + 1) + d := by omega
    dsimp only [singlePassBSortLoop]
    have hgetD : a.getD i 0 = a[i] := by simp [Array.getD, hi_lt]
    rw [hgetD]
    by_cases hpass : passesMask a[i] m asc = true
    · simp only [hpass, ↓reduceIte]
      have ha₁_eq : a.swapIfInBounds i k = a.swap i k hi_lt hk_lt := by
        simp [Array.swapIfInBounds, hi_lt, hk_lt]
      have ha₁_size : (a.swapIfInBounds i k).size = a.size := by simp [ha₁_eq]
      have hfront₁ : ∀ j, (hj : j < (a.swapIfInBounds i k).size) → ps ≤ j → j < k + 1 →
          passesMask (a.swapIfInBounds i k)[j] m asc = true := by
        intro j hj hpsj hjk
        have hj' : j < a.size := by omega
        have hidx : (a.swapIfInBounds i k)[j] =
            (a.swap i k hi_lt hk_lt)[j]'(by rw [Array.size_swap]; exact hj') := by
          simp [ha₁_eq]
        rw [hidx, Array.getElem_swap]
        by_cases hjk_eq : j = k
        · subst hjk_eq
          by_cases hji : j = i
          · subst hji; simp [hpass]
          · simp [hji, hpass]
        · have hne_i : j ≠ i := by omega
          have hne_k : j ≠ k := by omega
          simp only [hne_i, hne_k, ↓reduceIte]
          exact hfront j hj' hpsj (by omega)
      have hback₁ : ∀ j, (hj : j < (a.swapIfInBounds i k).size) → k + 1 ≤ j → j < i + 1 →
          passesMask (a.swapIfInBounds i k)[j] m asc = false := by
        intro j hj hkj hji
        have hj' : j < a.size := by omega
        have hidx : (a.swapIfInBounds i k)[j] =
            (a.swap i k hi_lt hk_lt)[j]'(by rw [Array.size_swap]; exact hj') := by
          simp [ha₁_eq]
        rw [hidx, Array.getElem_swap]
        by_cases hji_eq : j = i
        · subst hji_eq
          have hki_lt : k < j := by omega
          simp only [↓reduceIte]
          exact hback k hk_lt (Nat.le_refl k) hki_lt
        · have hne_i : j ≠ i := by omega
          have hne_k : j ≠ k := by omega
          simp only [hne_i, hne_k, ↓reduceIte]
          exact hback j hj' (by omega) (by omega)
      have hrec := ih (a.swapIfInBounds i k) (i + 1) (k + 1) (by omega) (by omega)
        (by omega) hfront₁ hback₁
      rcases hrec with ⟨hsz, hk1, hk2, hout, hperm, hfr, hbk⟩
      refine ⟨by omega, by omega, by omega, ?_, ?_, hfr, ?_⟩
      · intro j hj₁ hj₂ hcond
        have hj₃ : j < (a.swapIfInBounds i k).size := by omega
        rw [hout j hj₁ hj₃ (by omega)]
        have hidx : (a.swapIfInBounds i k)[j] =
            (a.swap i k hi_lt hk_lt)[j]'(by rw [Array.size_swap]; exact hj₂) := by
          simp [ha₁_eq]
        rw [hidx, Array.getElem_swap]
        have hne_i : j ≠ i := by omega
        have hne_k : j ≠ k := by omega
        simp [hne_i, hne_k]
      · rw [hpe_eq]
        exact hperm.trans (arraySlice_swapIfInBounds_perm a (by omega) (by omega) (by omega)
          hpk (by omega))
      · intro j hj h1 h2
        exact hbk j hj h1 (by omega)
    · have hpassF : passesMask a[i] m asc = false := Bool.eq_false_iff.mpr hpass
      simp only [hpassF, Bool.false_eq_true, ↓reduceIte]
      have hback₁ : ∀ j, (hj : j < a.size) → k ≤ j → j < i + 1 →
          passesMask a[j] m asc = false := by
        intro j hj hkj hji
        by_cases hji_eq : j = i
        · subst hji_eq; exact hpassF
        · exact hback j hj hkj (by omega)
      have hrec := ih a (i + 1) k hpk (by omega) (by omega) hfront hback₁
      rw [hpe_eq]
      exact hrec

/-- `singlePassBSort` preserves the array size. -/
theorem singlePassBSort_size {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    (singlePassBSort a m ps pe asc).1.size = a.size :=
  (singlePassBSortLoop_spec (pe - ps) a m ps ps ps asc (Nat.le_refl ps) (Nat.le_refl ps)
    (by omega) (fun _ _ h₁ h₂ => by omega) (fun _ _ h₁ h₂ => by omega)).1

/-- The partition index returned by `singlePassBSort` lies in `[ps, pe]`. -/
theorem singlePassBSort_bounds {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    ps ≤ (singlePassBSort a m ps pe asc).2 ∧ (singlePassBSort a m ps pe asc).2 ≤ pe := by
  unfold singlePassBSort
  have h := singlePassBSortLoop_spec (pe - ps) a m ps ps ps asc (Nat.le_refl ps) (Nat.le_refl ps)
    (by omega) (fun _ _ h₁ h₂ => by omega) (fun _ _ h₁ h₂ => by omega)
  exact ⟨h.2.1, by omega⟩

/-- `singlePassBSort` leaves every entry outside `[ps, pe)` unchanged. -/
theorem singlePassBSort_outside {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size)
    {j : ℕ} (hj₁ : j < (singlePassBSort a m ps pe asc).1.size) (hj₂ : j < a.size)
    (hout : j < ps ∨ pe ≤ j) :
    (singlePassBSort a m ps pe asc).1[j] = a[j] := by
  have h := singlePassBSortLoop_spec (pe - ps) a m ps ps ps asc (Nat.le_refl ps) (Nat.le_refl ps)
    (by omega) (fun _ _ h₁ h₂ => by omega) (fun _ _ h₁ h₂ => by omega)
  exact h.2.2.2.1 j hj₁ hj₂ (by omega)

/-- `singlePassBSort` permutes the slice `[ps, pe)` in-place. -/
theorem singlePassBSort_perm_slice {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    (arraySlice (singlePassBSort a m ps pe asc).1 ps pe).Perm (arraySlice a ps pe) := by
  unfold singlePassBSort
  have h := singlePassBSortLoop_spec (pe - ps) a m ps ps ps asc (Nat.le_refl ps) (Nat.le_refl ps)
    (by omega) (fun _ _ h₁ h₂ => by omega) (fun _ _ h₁ h₂ => by omega)
  have hpe_eq : ps + (pe - ps) = pe := by omega
  simpa only [hpe_eq] using h.2.2.2.2.1

/-- `singlePassBSort` produces a permutation of the entire input array. -/
theorem singlePassBSort_perm {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    (singlePassBSort a m ps pe asc).1.toList.Perm a.toList := by
  let a' := (singlePassBSort a m ps pe asc).1
  have hsz : a'.size = a.size := singlePassBSort_size a m asc hps hpe
  rw [← arraySlice_full a', ← arraySlice_full a, hsz]
  rw [arraySlice_append a' (Nat.zero_le pe) hpe, arraySlice_append a' (Nat.zero_le ps) hps]
  rw [arraySlice_append a (Nat.zero_le pe) hpe, arraySlice_append a (Nat.zero_le ps) hps]
  have hpre : arraySlice a' 0 ps = arraySlice a 0 ps := by
    apply arraySlice_congr (by omega) (by omega)
    intro j hj₁ hj₂ _ hlt
    exact singlePassBSort_outside a m asc hps hpe hj₁ hj₂ (Or.inl hlt)
  have hsuf : arraySlice a' pe a.size = arraySlice a pe a.size := by
    apply arraySlice_congr (by omega) (Nat.le_refl _)
    intro j hj₁ hj₂ hge _
    exact singlePassBSort_outside a m asc hps hpe hj₁ hj₂ (Or.inr hge)
  rw [hpre, hsuf]
  exact ((List.Perm.refl _).append (singlePassBSort_perm_slice a m asc hps hpe)).append
    (List.Perm.refl _)

/-- Partition invariant of `singlePassBSort` in terms of `passesMask`. -/
theorem singlePassBSort_partition {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    (∀ j, (hj : j < (singlePassBSort a m ps pe asc).1.size) →
      ps ≤ j → j < (singlePassBSort a m ps pe asc).2 →
      passesMask (singlePassBSort a m ps pe asc).1[j] m asc = true) ∧
    (∀ j, (hj : j < (singlePassBSort a m ps pe asc).1.size) →
      (singlePassBSort a m ps pe asc).2 ≤ j → j < pe →
      passesMask (singlePassBSort a m ps pe asc).1[j] m asc = false) := by
  have h := singlePassBSortLoop_spec (pe - ps) a m ps ps ps asc (Nat.le_refl ps) (Nat.le_refl ps)
    (by omega) (fun _ _ h₁ h₂ => by omega) (fun _ _ h₁ h₂ => by omega)
  have hpe_eq : ps + (pe - ps) = pe := by omega
  exact ⟨h.2.2.2.2.2.1, fun j hj h1 h2 => h.2.2.2.2.2.2 j hj h1 (by omega)⟩

/-- Exact Algorithm 1 output specification (`alg:single-pass-bsort`, `main.tex:192`) for a
single-bit mask `m = 1 <<< b` (`b < w`). -/
theorem singlePassBSort_partition_bit {w : ℕ} (a : Array (BitVec w))
    {b ps pe : ℕ} (hb : b < w) (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    let m : BitVec w := (1 : BitVec w) <<< b
    let res := singlePassBSort a m ps pe asc
    ps ≤ res.2 ∧ res.2 ≤ pe ∧
    (if asc then
      (∀ i, (hi : i < res.1.size) → ps ≤ i → i < res.2 → res.1[i] &&& m = 0) ∧
      (∀ j, (hj : j < res.1.size) → res.2 ≤ j → j < pe → res.1[j] &&& m = m)
    else
      (∀ i, (hi : i < res.1.size) → ps ≤ i → i < res.2 → res.1[i] &&& m = m) ∧
      (∀ j, (hj : j < res.1.size) → res.2 ≤ j → j < pe → res.1[j] &&& m = 0)) := by
  intro m res
  have hbnd := singlePassBSort_bounds a m asc hps hpe
  have hpart := singlePassBSort_partition a m asc hps hpe
  refine ⟨hbnd.1, hbnd.2, ?_⟩
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro i hi h1 h2
      have h := (passesMask_false_iff _ m).mp (hpart.1 i hi h1 h2)
      exact (and_one_shiftLeft_ne_zero_iff_eq _ hb).mp h
    · intro j hj h1 h2
      exact (passesMask_false_false_iff _ m).mp (hpart.2 j hj h1 h2)
  · simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro i hi h1 h2
      exact (passesMask_true_iff _ m).mp (hpart.1 i hi h1 h2)
    · intro j hj h1 h2
      have h := (passesMask_true_false_iff _ m).mp (hpart.2 j hj h1 h2)
      exact (and_one_shiftLeft_ne_zero_iff_eq _ hb).mp h

/-- Any slice-wide property of elements in `[ps, pe)` is preserved by `singlePassBSort`. -/
theorem singlePassBSort_preserves_forall {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) (P : BitVec w → Prop)
    (hP : ∀ i, (hi : i < a.size) → ps ≤ i → i < pe → P a[i]) :
    ∀ i, (hi : i < (singlePassBSort a m ps pe asc).1.size) → ps ≤ i → i < pe →
      P (singlePassBSort a m ps pe asc).1[i] := by
  intro i hi hps_i hi_pe
  have hsz := singlePassBSort_size a m asc hps hpe
  have hmem : (singlePassBSort a m ps pe asc).1[i] ∈
      arraySlice (singlePassBSort a m ps pe asc).1 ps pe :=
    (mem_arraySlice_iff (by omega)).mpr ⟨i, hi, hps_i, hi_pe, rfl⟩
  have hmem0 : (singlePassBSort a m ps pe asc).1[i] ∈ arraySlice a ps pe :=
    (singlePassBSort_perm_slice a m asc hps hpe).subset hmem
  rcases (mem_arraySlice_iff hpe).mp hmem0 with ⟨j, hj, hps_j, hj_pe, hEq⟩
  rw [← hEq]
  exact hP j hj hps_j hj_pe

/-- On an empty or singleton slice (`pe ≤ ps + 1`), `singlePassBSort` leaves the array unchanged. -/
theorem singlePassBSort_of_subsingleton {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hsub : pe ≤ ps + 1) :
    (singlePassBSort a m ps pe asc).1 = a := by
  unfold singlePassBSort
  by_cases hlt : ps < pe
  · have hdiff : pe - ps = 1 := by omega
    rw [hdiff]
    dsimp only [singlePassBSortLoop]
    split_ifs
    · exact array_swapIfInBounds_self a ps
    · rfl
  · have hdiff : pe - ps = 0 := by omega
    rw [hdiff]
    rfl

/-- On an empty or singleton slice (`pe ≤ ps + 1`), the returned split index satisfies
`k ≤ ps + 1` and `pe ≤ k + 1`. -/
theorem singlePassBSort_subsingleton_bounds {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hsub : pe ≤ ps + 1) :
    (singlePassBSort a m ps pe asc).2 ≤ ps + 1 ∧
      pe ≤ (singlePassBSort a m ps pe asc).2 + 1 := by
  unfold singlePassBSort
  by_cases hlt : ps < pe
  · have hdiff : pe - ps = 1 := by omega
    rw [hdiff]
    dsimp only [singlePassBSortLoop]
    split_ifs <;> omega
  · have hdiff : pe - ps = 0 := by omega
    rw [hdiff]
    dsimp only [singlePassBSortLoop]
    omega

/-- With zero mask `m = 0`, `singlePassBSort` leaves the array unchanged. -/
theorem singlePassBSort_mask_zero {w : ℕ} (a : Array (BitVec w))
    {ps pe : ℕ} (asc : Bool) :
    (singlePassBSort a 0 ps pe asc).1 = a := by
  unfold singlePassBSort
  have hloop : ∀ (steps i k : ℕ), (asc = true → i = k) →
      (singlePassBSortLoop steps a 0 i k asc).1 = a := by
    intro steps
    induction steps with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro i k hik
      dsimp only [singlePassBSortLoop]
      cases asc
      · have hpf : passesMask (a.getD i 0) 0 false = false :=
          (passesMask_false_false_iff _ 0).mpr BitVec.and_zero
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) k (fun h => by cases h)
      · have hkeq : i = k := hik rfl
        subst hkeq
        have hpt : passesMask (a.getD i 0) 0 true = true :=
          (passesMask_true_iff _ 0).mpr BitVec.and_zero
        simp only [hpt, ↓reduceIte, array_swapIfInBounds_self]
        exact ih (i + 1) (i + 1) (fun _ => rfl)
  exact hloop (pe - ps) ps ps (fun _ => rfl)

/-- Base equation for `singlePassBSortLoop` with zero remaining iterations. -/
theorem singlePassBSortLoop_zero {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (i k : ℕ) (asc : Bool) :
    singlePassBSortLoop 0 a m i k asc = (a, k) := rfl

/-- Step equation for `singlePassBSortLoop` on `steps + 1` iterations. -/
theorem singlePassBSortLoop_succ {w : ℕ} (steps : ℕ) (a : Array (BitVec w)) (m : BitVec w)
    (i k : ℕ) (asc : Bool) :
    singlePassBSortLoop (steps + 1) a m i k asc =
      if passesMask (a.getD i 0) m asc then
        singlePassBSortLoop steps (a.swapIfInBounds i k) m (i + 1) (k + 1) asc
      else
        singlePassBSortLoop steps a m (i + 1) k asc := rfl

/-- Closed-form evaluation of `singlePassBSort` on a two-element array `#[x, y]`. -/
theorem singlePassBSort_pair {w : ℕ} (x y m : BitVec w) (asc : Bool) :
    singlePassBSort #[x, y] m 0 2 asc =
      match passesMask x m asc, passesMask y m asc with
      | true, true => (#[x, y], 2)
      | true, false => (#[x, y], 1)
      | false, true => (#[y, x], 1)
      | false, false => (#[x, y], 0) := by
  unfold singlePassBSort
  change singlePassBSortLoop 2 #[x, y] m 0 0 asc = _
  dsimp only [singlePassBSortLoop]
  have hsw10 : (#[x, y] : Array (BitVec w)).swapIfInBounds 1 0 = #[y, x] := by
    apply Array.ext
    · simp [Array.swapIfInBounds]
    · intro j hj₁ hj₂
      have hj2 : j < 2 := by simpa using hj₂
      have hs : (#[x, y] : Array (BitVec w)).swapIfInBounds 1 0 =
          (#[x, y] : Array (BitVec w)).swap 1 0 (by simp) (by simp) := by
        simp [Array.swapIfInBounds]
      simp only [hs, Array.getElem_swap]
      match j, hj2 with
      | 0, _ => rfl
      | 1, _ => rfl
  cases hx : passesMask x m asc <;> cases hy : passesMask y m asc <;>
    simp [hx, hy, array_swapIfInBounds_self, hsw10]

end Papers.arxiv_2603_08929
