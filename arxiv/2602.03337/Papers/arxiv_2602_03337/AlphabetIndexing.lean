module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.ZArray
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Fast Suffix Indicators and Concrete Finite-Alphabet Indexing Primitives (Appendix A)

This module provides the $O(1)$-per-entry Z-array suffix indicator $\mathbf{S}_l$ and concrete
array-indexing and mask-partition primitives shared by the incremental preprocessing and bottom-up
dynamic programming algorithms in Section 5 (`computation.tex`) and Appendix A (`appendix.tex`) of
Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël Salson, *Vigemers: on the number of
$k$-mers sharing the same XOR-based minimizer* (`arXiv:2602.03337v1`):

1. **$O(1)$-per-entry suffix indicator $\mathbf{S}_l$**: `fastSuffixInd` evaluated from Gusfield's
   Z-array (`zArray`) and exact agreement `fastSuffixInd_eq`.
2. **Concrete finite-alphabet enumeration**: `alphArray` and `alphRank` indexing any finite
   linearly ordered alphabet $\Sigma$ into $\{0, \dots, |\Sigma| - 1\}$ without function closures.
3. **Reusable $O(|\Sigma|)$ mask-intersection and single-pass partition primitives**:
   `intersectMaskWithInsert`, `sumArrayMap`, `partitionMaskByVec`, and `partitionMaskByVec_spec`,
   used both in `Preprocessing.lean` ($\Sigma_A^\star(i)$, $\Sigma_D^\star(i)$) and in
   `DynamicProgramming.lean` ($\Sigma_P^\star(i, \beta')$ for $\beta' > m$).

## Main declarations

- `Papers.arxiv_2602_03337.fastSuffixInd`, `Papers.arxiv_2602_03337.fastSuffixInd_eq`:
  $O(1)$-per-entry computation of $\mathbf{S}_l$ from `zArray`.
- `Papers.arxiv_2602_03337.alphArray`, `Papers.arxiv_2602_03337.alphRank`:
  sorted concrete alphabet array and $O(1)$-rank bijection.
- `Papers.arxiv_2602_03337.intersectMaskWithInsert`,
  `Papers.arxiv_2602_03337.sumArrayMap`,
  `Papers.arxiv_2602_03337.partitionMaskByVec`,
  `Papers.arxiv_2602_03337.partitionMaskByVec_spec`: concrete boolean-mask intersection and
  single-pass zero/nonzero transition partitioning.

## Source correspondence

- `appendix.tex` (Appendix A, lines 5–10 and 28–42):
  - `\label{lemma:preprocess}`, `\label{lemma:postmers_computation}`: `fastSuffixInd`,
    `fastSuffixInd_eq`, `alphArray`, `alphRank`, `intersectMaskWithInsert`, `partitionMaskByVec`.
-/

public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

/-! ### 1. Fast Suffix Indicator $\mathbf{S}_l$ from Z-Array -/

section FastSuffixInd

variable {α : Type*} {m : ℕ}

/-- Helper computing $\mathbf{S}_l$ from a known Z-array value `r = Z[l + 1]`. -/
def fastSuffixIndAux [Add α] [LinearOrder α]
    (w γ : List.Vector α m) (l r : ℕ) : ℕ :=
  if _hr : r < m - l - 1 then
    if w.toList[l + 1 + r]'(by rw [vec_len w]; omega) +
        γ.toList[l + 1 + r]'(by rw [vec_len γ]; omega) <
        w.toList[r]'(by rw [vec_len w]; omega) +
        γ.toList[l + 1 + r]'(by rw [vec_len γ]; omega) then 1 else 0
  else 0

/-- $O(1)$-per-entry computation of $\mathbf{S}_l$ (`0 ≤ l < m`) from the precomputed Z-array. -/
def fastSuffixInd [Add α] [LinearOrder α]
    (w γ : List.Vector α m) (l : ℕ) (z : Array ℕ) : ℕ :=
  if _hl : l < m then
    let r := if hz : l + 1 < z.size then z[l + 1]'hz else 0
    fastSuffixIndAux w γ l r
  else 0

/-- `fastSuffixInd w γ l (zArray w.toList)` agrees with `antemerSuffixInd w γ l` for all
`l < m`. -/
theorem fastSuffixInd_eq [AddCommGroup α] [LinearOrder α]
    (w γ : List.Vector α m) {l : ℕ} (hl : l < m) :
    fastSuffixInd w γ l (zArray w.toList) = antemerSuffixInd w γ l := by
  have hw : w.toList.length = m := vec_len w
  have hg : γ.toList.length = m := vec_len γ
  have hsz : (zArray w.toList).size = m := by rw [zArray_size, hw]
  by_cases hl1 : l + 1 < m
  · have hl1' : l + 1 < (zArray w.toList).size := by rw [hsz]; exact hl1
    rw [fastSuffixInd]
    simp only [hl, ↓reduceDIte, hl1']
    set r := (zArray w.toList)[l + 1]'hl1'
    have hr_eq : r = lcp w.toList (w.toList.drop (l + 1)) :=
      zArray_getElem w.toList (Nat.succ_pos l) (by omega)
    have hr_le : r ≤ m - l - 1 := by
      rw [hr_eq]
      have hlr := lcp_le_right w.toList (w.toList.drop (l + 1))
      rw [List.length_drop, hw] at hlr
      omega
    set u := wordXor (w.toList.drop (l + 1)) (γ.toList.drop (l + 1))
    set v := wordXor (w.toList.take (m - l - 1)) (γ.toList.drop (l + 1))
    have hu_len : u.length = m - l - 1 := by
      simp [u, hw, hg]; omega
    have hv_len : v.length = m - l - 1 := by
      simp [v, hw, hg]; omega
    have htake_uv : u.take r = v.take r := by
      simp only [u, v]
      rw [wordXor_take, wordXor_take]
      congr 1
      have htake_w : (w.toList.drop (l + 1)).take r = w.toList.take r :=
        (take_eq_of_le_lcp w.toList (w.toList.drop (l + 1)) r (le_of_eq hr_eq)).symm
      rw [htake_w, List.take_take, Nat.min_eq_left hr_le]
    rw [fastSuffixIndAux]
    split_ifs with hrlt hlt
    · symm
      rw [antemerSuffixInd_eq_one_iff]
      refine list_lt_of_take_eq_of_getElem_lt
        (by rw [hu_len]; omega) (by rw [hv_len]; omega) htake_uv ?_
      rw [getElem_wordXor _ _ r (by simp [hw]; omega) (by simp [hg]; omega),
        getElem_wordXor _ _ r (by simp [hw]; omega) (by simp [hg]; omega),
        List.getElem_drop, List.getElem_drop, List.getElem_take]
      exact hlt
    · have hne_uv : u[r]'(by rw [hu_len]; omega) ≠ v[r]'(by rw [hv_len]; omega) := by
        rw [getElem_wordXor _ _ r (by simp [hw]; omega) (by simp [hg]; omega),
          getElem_wordXor _ _ r (by simp [hw]; omega) (by simp [hg]; omega),
          List.getElem_drop, List.getElem_drop, List.getElem_take]
        intro heq
        have hne : w.toList[r]'(by omega) ≠ (w.toList.drop (l + 1))[r]'(by simp [hw]; omega) := by
          simpa [← hr_eq] using
            getElem_lcp_ne w.toList (w.toList.drop (l + 1))
              (by rw [← hr_eq]; omega) (by simp [hw, ← hr_eq]; omega)
        rw [List.getElem_drop] at hne
        exact hne.symm ((xor_right_inj _ _ _).mp heq)
      have hnot : ¬ (u < v) := by
        rw [list_lt_iff_getElem_lt_of_take_eq_of_ne
            (by rw [hu_len]; omega) (by rw [hv_len]; omega) htake_uv hne_uv,
          getElem_wordXor _ _ r (by simp [hw]; omega) (by simp [hg]; omega),
          getElem_wordXor _ _ r (by simp [hw]; omega) (by simp [hg]; omega),
          List.getElem_drop, List.getElem_drop, List.getElem_take]
        exact hlt
      symm
      rw [antemerSuffixInd_def]
      exact ite_eq_right hnot
    · have hr_eq_len : r = m - l - 1 := by omega
      have hu_eq_v : u = v := by
        calc
          u = u.take r := (List.take_of_length_le (by omega)).symm
          _ = v.take r := htake_uv
          _ = v := List.take_of_length_le (by omega)
      symm
      rw [antemerSuffixInd_def]
      dsimp only [u, v] at hu_eq_v
      rw [hu_eq_v]
      exact ite_eq_right (lt_irrefl v)
  · have hnot_sz : ¬ (l + 1 < (zArray w.toList).size) := by rw [hsz]; exact hl1
    have hnot_lt : ¬ (0 < m - l - 1) := by omega
    rw [fastSuffixInd]
    simp only [hl, ↓reduceDIte, hnot_sz, fastSuffixIndAux, hnot_lt]
    symm
    rw [antemerSuffixInd_def]
    have hdrop : w.toList.drop (l + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hsub : m - l - 1 = 0 := by omega
    rw [hdrop, hsub, List.take_zero, wordXor_nil_left]
    exact ite_eq_right (lt_irrefl [])

end FastSuffixInd

/-! ### 2. Concrete Alphabet Enumeration and Mask Partition Primitives -/

section AlphabetAndMaskHelpers

/-- Sorted concrete array enumerating the finite linearly ordered alphabet `α`
(`size = Fintype.card α`). -/
def alphArray (α : Type*) [LinearOrder α] [Fintype α] : Array α :=
  Array.ofFn (Fintype.orderIsoFinOfCardEq α rfl)

/-- Rank `0 ≤ alphRank a < Fintype.card α` of `a : α` in `alphArray α`. -/
def alphRank {α : Type*} [LinearOrder α] [Fintype α] (a : α) : ℕ :=
  ((Fintype.orderIsoFinOfCardEq α rfl).symm a).1

@[simp]
theorem alphArray_size (α : Type*) [LinearOrder α] [Fintype α] :
    (alphArray α).size = Fintype.card α := by
  simp [alphArray]

/-- Every alphabet rank is strictly less than `Fintype.card α`. -/
theorem alphRank_lt {α : Type*} [LinearOrder α] [Fintype α] (a : α) :
    alphRank a < Fintype.card α :=
  ((Fintype.orderIsoFinOfCardEq α rfl).symm a).2

@[simp]
theorem alphArray_getElem_alphRank {α : Type*} [LinearOrder α] [Fintype α] (a : α) :
    (alphArray α)[alphRank a]'(by rw [alphArray_size]; exact alphRank_lt a) = a := by
  simp [alphArray, alphRank]

@[simp]
theorem alphRank_alphArray_getElem {α : Type*} [LinearOrder α] [Fintype α]
    (idx : ℕ) (h : idx < Fintype.card α) :
    alphRank ((alphArray α)[idx]'(by rw [alphArray_size]; exact h)) = idx := by
  have heq : (alphArray α)[idx]'(by rw [alphArray_size]; exact h) =
      Fintype.orderIsoFinOfCardEq α rfl ⟨idx, h⟩ := by
    simp [alphArray]
  rw [heq, alphRank]
  simp

/-- Two letters have equal `alphRank` if and only if they are equal. -/
theorem alphRank_inj {α : Type*} [LinearOrder α] [Fintype α] {a b : α} :
    alphRank a = alphRank b ↔ a = b := by
  constructor
  · intro h
    have hfin : (Fintype.orderIsoFinOfCardEq α rfl).symm a =
        (Fintype.orderIsoFinOfCardEq α rfl).symm b := Fin.ext h
    exact (Fintype.orderIsoFinOfCardEq α rfl).symm.injective hfin
  · rintro rfl; rfl

private theorem array_getD_eq_getElem {β : Type*} (arr : Array β) (i : ℕ) (d : β)
    (hi : i < arr.size) : arr.getD i d = arr[i]'hi := by
  simp [Array.getD, hi]

/-- Pointwise intersection of a boolean alphabet mask `mask` with `specMask ∪ {sIdx}`. -/
def intersectMaskWithInsert (mask specMask : Array Bool) (sIdx : ℕ) : Array Bool :=
  (Array.range mask.size).map fun idx ↦
    mask.getD idx false && (specMask.getD idx false || decide (idx = sIdx))

@[simp]
theorem intersectMaskWithInsert_size (mask specMask : Array Bool) (sIdx : ℕ) :
    (intersectMaskWithInsert mask specMask sIdx).size = mask.size := by
  simp [intersectMaskWithInsert]

/-- Elementwise value of `intersectMaskWithInsert`. -/
theorem intersectMaskWithInsert_getElem (mask specMask : Array Bool) (sIdx : ℕ)
    {idx : ℕ} (h1 : idx < mask.size) (h2 : idx < specMask.size) :
    (intersectMaskWithInsert mask specMask sIdx)[idx]'(by simp [h1]) =
      (mask[idx]'h1 && (specMask[idx]'h2 || decide (idx = sIdx))) := by
  simp only [intersectMaskWithInsert, Array.getElem_map, Array.getElem_range]
  rw [array_getD_eq_getElem _ _ _ h1, array_getD_eq_getElem _ _ _ h2]

private def sumArrayMapAux (arr : Array ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumArrayMapAux arr g k + g (arr.getD k 0)

/-- Iterative sum $\sum_{j=0}^{\mathrm{arr.size}-1} g(\mathrm{arr}[j])$ over an `Array ℕ`. -/
def sumArrayMap (arr : Array ℕ) (g : ℕ → ℕ) : ℕ :=
  sumArrayMapAux arr g arr.size

private theorem sumArrayMapAux_push_lt (arr : Array ℕ) (x : ℕ) (g : ℕ → ℕ) :
    ∀ k ≤ arr.size, sumArrayMapAux (arr.push x) g k = sumArrayMapAux arr g k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [sumArrayMapAux, sumArrayMapAux, sumArrayMapAux_push_lt arr x g k (by omega)]
    have h1 : (arr.push x).getD k 0 = arr[k]'(by omega) := by
      rw [array_getD_eq_getElem _ _ _ (by simp; omega), Array.getElem_push_lt (by omega)]
    have h2 : arr.getD k 0 = arr[k]'(by omega) := array_getD_eq_getElem _ _ _ (by omega)
    rw [h1, h2]

@[simp]
theorem sumArrayMap_empty (g : ℕ → ℕ) : sumArrayMap #[] g = 0 := by
  simp [sumArrayMap, sumArrayMapAux]

/-- Appending an element to `arr` adds `g x` to `sumArrayMap arr g`. -/
theorem sumArrayMap_push (arr : Array ℕ) (x : ℕ) (g : ℕ → ℕ) :
    sumArrayMap (arr.push x) g = sumArrayMap arr g + g x := by
  rw [sumArrayMap, Array.size_push, sumArrayMapAux,
    sumArrayMapAux_push_lt arr x g arr.size le_rfl]
  have h : (arr.push x).getD arr.size 0 = x := by
    rw [array_getD_eq_getElem _ _ _ (by simp), Array.getElem_push_eq]
  rw [h, sumArrayMap]

/-- Pointwise bound on `sumArrayMap arr g` when every element satisfies `g arr[idx] ≤ B`. -/
theorem sumArrayMap_le_mul (arr : Array ℕ) (g : ℕ → ℕ) (B : ℕ)
    (hB : ∀ idx (hidx : idx < arr.size), g (arr[idx]'hidx) ≤ B) :
    sumArrayMap arr g ≤ arr.size * B := by
  rw [sumArrayMap]
  suffices ∀ k ≤ arr.size, sumArrayMapAux arr g k ≤ k * B from this arr.size le_rfl
  intro k hk
  induction k with
  | zero => simp [sumArrayMapAux]
  | succ k ih =>
    rw [sumArrayMapAux, array_getD_eq_getElem _ _ _ (by omega), Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (hB k (by omega))

/-- Congruence for `sumArrayMap`. -/
theorem sumArrayMap_congr {arr : Array ℕ} {g₁ g₂ : ℕ → ℕ}
    (h : ∀ idx (hidx : idx < arr.size), g₁ (arr[idx]'hidx) = g₂ (arr[idx]'hidx)) :
    sumArrayMap arr g₁ = sumArrayMap arr g₂ := by
  rw [sumArrayMap, sumArrayMap]
  suffices ∀ k ≤ arr.size, sumArrayMapAux arr g₁ k = sumArrayMapAux arr g₂ k from
    this arr.size le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumArrayMapAux, sumArrayMapAux, ih (by omega), array_getD_eq_getElem _ _ _ (by omega)]
    exact congrArg _ (h k (by omega))

/-- `sumArrayMap` over `(Array.range n).map f` equals `∑ i ∈ Finset.range n, g (f i)`. -/
theorem sumArrayMap_range_map (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ) :
    sumArrayMap ((Array.range n).map f) g = ∑ i ∈ Finset.range n, g (f i) := by
  rw [sumArrayMap]
  have hsz : ((Array.range n).map f).size = n := by simp
  rw [hsz]
  suffices ∀ k ≤ n,
      sumArrayMapAux ((Array.range n).map f) g k = ∑ i ∈ Finset.range k, g (f i) from
    this n le_rfl
  intro k hk
  induction k with
  | zero => simp [sumArrayMapAux]
  | succ k ih =>
    rw [sumArrayMapAux, ih (by omega), Finset.sum_range_succ,
      array_getD_eq_getElem _ _ _ (by simp; omega)]
    simp

private def partitionMaskAux (mask : Array Bool) (tVec : Array ℕ) : ℕ → ℕ × Array ℕ
  | 0 => (0, #[])
  | k + 1 =>
    let prev := partitionMaskAux mask tVec k
    if mask.getD k false then
      let t := tVec.getD k 0
      if t = 0 then (prev.1 + 1, prev.2) else (prev.1, prev.2.push t)
    else prev

/-- Single-pass $O(|\Sigma|)$ partition of a boolean mask `mask` by a transition vector `tVec`,
returning `(zeroCard, nonzeroTransitions)`. -/
def partitionMaskByVec (mask : Array Bool) (tVec : Array ℕ) : ℕ × Array ℕ :=
  partitionMaskAux mask tVec mask.size

private theorem partitionMaskAux_spec (mask : Array Bool) (tVec : Array ℕ) :
    ∀ k : ℕ,
      let res := partitionMaskAux mask tVec k
      res.1 = ((Finset.range k).filter fun idx ↦
        mask.getD idx false = true ∧ tVec.getD idx 0 = 0).card ∧
      res.2.size = ((Finset.range k).filter fun idx ↦
        mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0).card ∧
      (∀ g : ℕ → ℕ, sumArrayMap res.2 g =
        ∑ idx ∈ (Finset.range k).filter (fun idx ↦
          mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0), g (tVec.getD idx 0)) ∧
      (∀ pos (hpos : pos < res.2.size),
        ∃ idx < k, mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0 ∧
          res.2[pos]'hpos = tVec.getD idx 0)
  | 0 => by
    refine ⟨by simp [partitionMaskAux], by simp [partitionMaskAux],
      fun _ ↦ by simp [partitionMaskAux, sumArrayMap, sumArrayMapAux],
      fun _ hpos ↦ False.elim (by simp [partitionMaskAux] at hpos)⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := partitionMaskAux_spec mask tVec k
    dsimp only at h1 h2 h3 h4 ⊢
    rw [Finset.range_add_one]
    have hnotmem : k ∉ Finset.range k := by simp
    by_cases hm : mask.getD k false = true
    · by_cases ht : tVec.getD k 0 = 0
      · have hres : partitionMaskAux mask tVec (k + 1) =
            ((partitionMaskAux mask tVec k).1 + 1, (partitionMaskAux mask tVec k).2) := by
          rw [partitionMaskAux, ite_eq_left hm, ite_eq_left ht]
        have hf1 : ((insert k (Finset.range k)).filter fun idx ↦
            mask.getD idx false = true ∧ tVec.getD idx 0 = 0) =
            insert k ((Finset.range k).filter fun idx ↦
              mask.getD idx false = true ∧ tVec.getD idx 0 = 0) := by
          rw [Finset.filter_insert, ite_eq_left ⟨hm, ht⟩]
        have hf2 : ((insert k (Finset.range k)).filter fun idx ↦
            mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0) =
            ((Finset.range k).filter fun idx ↦
              mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0) := by
          rw [Finset.filter_insert, ite_eq_right (fun h ↦ h.2 ht)]
        rw [hres, hf1, Finset.card_insert_of_notMem (by simp [hnotmem]), hf2]
        refine ⟨by omega, h2, h3, fun pos hpos ↦ ?_⟩
        obtain ⟨idx, hidx, hmi, hti, heq⟩ := h4 pos hpos
        exact ⟨idx, by omega, hmi, hti, heq⟩
      · have hres : partitionMaskAux mask tVec (k + 1) =
            ((partitionMaskAux mask tVec k).1,
              (partitionMaskAux mask tVec k).2.push (tVec.getD k 0)) := by
          rw [partitionMaskAux, ite_eq_left hm, ite_eq_right ht]
        have hf1 : ((insert k (Finset.range k)).filter fun idx ↦
            mask.getD idx false = true ∧ tVec.getD idx 0 = 0) =
            ((Finset.range k).filter fun idx ↦
              mask.getD idx false = true ∧ tVec.getD idx 0 = 0) := by
          rw [Finset.filter_insert, ite_eq_right (fun h ↦ ht h.2)]
        have hf2 : ((insert k (Finset.range k)).filter fun idx ↦
            mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0) =
            insert k ((Finset.range k).filter fun idx ↦
              mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0) := by
          rw [Finset.filter_insert, ite_eq_left ⟨hm, ht⟩]
        rw [hres, hf1, hf2]
        have hnotmem_f : k ∉ (Finset.range k).filter (fun idx ↦
            mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0) := by
          simp [hnotmem]
        refine ⟨h1, ?_, ?_, ?_⟩
        · rw [Array.size_push, h2, Finset.card_insert_of_notMem hnotmem_f]
        · intro g
          rw [sumArrayMap_push, h3 g, Finset.sum_insert hnotmem_f, add_comm]
        · intro pos hpos
          rw [Array.size_push] at hpos
          by_cases hlt : pos < (partitionMaskAux mask tVec k).2.size
          · rw [Array.getElem_push_lt hlt]
            obtain ⟨idx, hidx, hmi, hti, heq⟩ := h4 pos hlt
            exact ⟨idx, by omega, hmi, hti, heq⟩
          · have heq_pos : pos = (partitionMaskAux mask tVec k).2.size := by omega
            subst heq_pos
            rw [Array.getElem_push_eq]
            exact ⟨k, by omega, hm, ht, rfl⟩
    · have hm' : mask.getD k false = false := Bool.eq_false_iff.mpr hm
      have hres : partitionMaskAux mask tVec (k + 1) = partitionMaskAux mask tVec k := by
        rw [partitionMaskAux, ite_eq_right hm]
      have hf1 : ((insert k (Finset.range k)).filter fun idx ↦
          mask.getD idx false = true ∧ tVec.getD idx 0 = 0) =
          ((Finset.range k).filter fun idx ↦
            mask.getD idx false = true ∧ tVec.getD idx 0 = 0) := by
        rw [Finset.filter_insert, ite_eq_right (fun h ↦ hm h.1)]
      have hf2 : ((insert k (Finset.range k)).filter fun idx ↦
          mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0) =
          ((Finset.range k).filter fun idx ↦
            mask.getD idx false = true ∧ tVec.getD idx 0 ≠ 0) := by
        rw [Finset.filter_insert, ite_eq_right (fun h ↦ hm h.1)]
      rw [hres, hf1, hf2]
      refine ⟨h1, h2, h3, fun pos hpos ↦ ?_⟩
      obtain ⟨idx, hidx, hmi, hti, heq⟩ := h4 pos hpos
      exact ⟨idx, by omega, hmi, hti, heq⟩

private theorem filter_range_card_eq {α : Type*} [LinearOrder α] [Fintype α]
    (mask : Array Bool) (tVec : Array ℕ) (S : Finset α) (tFn : α → ℕ) (P : ℕ → Prop)
    [DecidablePred P]
    (hmask_sz : mask.size = Fintype.card α)
    (ht_sz : tVec.size = Fintype.card α)
    (hmask : ∀ idx (h : idx < Fintype.card α),
      mask[idx]'(by omega) = decide ((alphArray α)[idx]'(by simp [h]) ∈ S))
    (ht : ∀ idx (h : idx < Fintype.card α),
      tVec[idx]'(by omega) = tFn ((alphArray α)[idx]'(by simp [h]))) :
    ((Finset.range (Fintype.card α)).filter fun idx ↦
      mask.getD idx false = true ∧ P (tVec.getD idx 0)).card =
      (S.filter fun a ↦ P (tFn a)).card := by
  refine Finset.card_bij (fun idx hidx ↦ (alphArray α)[idx]'(by
      rw [alphArray_size]; exact Finset.mem_range.mp (Finset.mem_filter.mp hidx).1))
    (fun idx hidx ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hidx
    rcases hidx with ⟨hlt, hm, hp⟩
    rw [array_getD_eq_getElem _ _ _ (by omega), hmask idx hlt, decide_eq_true_eq] at hm
    rw [array_getD_eq_getElem _ _ _ (by omega), ht idx hlt] at hp
    exact Finset.mem_filter.mpr ⟨hm, hp⟩
  · have hlt₁ : i₁ < Fintype.card α := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hlt₂ : i₂ < Fintype.card α := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    have hr := congrArg alphRank heq
    rwa [alphRank_alphArray_getElem i₁ hlt₁, alphRank_alphArray_getElem i₂ hlt₂] at hr
  · rw [Finset.mem_filter] at ha
    refine ⟨alphRank a, ?_, alphArray_getElem_alphRank a⟩
    have hlt := alphRank_lt a
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hlt, ?_, ?_⟩
    · rw [array_getD_eq_getElem _ _ _ (by omega), hmask _ hlt, alphArray_getElem_alphRank]
      exact decide_eq_true ha.1
    · rw [array_getD_eq_getElem _ _ _ (by omega), ht _ hlt, alphArray_getElem_alphRank]
      exact ha.2

/-- Exact specification connecting `partitionMaskByVec mask tVec` to `Finset` cardinalities and
sums over any finite ordered alphabet `α`. -/
theorem partitionMaskByVec_spec {α : Type*} [LinearOrder α] [Fintype α]
    (mask : Array Bool) (tVec : Array ℕ) (S : Finset α) (tFn : α → ℕ)
    (hmask_sz : mask.size = Fintype.card α)
    (ht_sz : tVec.size = Fintype.card α)
    (hmask : ∀ idx (h : idx < Fintype.card α),
      mask[idx]'(by omega) = decide ((alphArray α)[idx]'(by simp [h]) ∈ S))
    (ht : ∀ idx (h : idx < Fintype.card α),
      tVec[idx]'(by omega) = tFn ((alphArray α)[idx]'(by simp [h]))) :
    let res := partitionMaskByVec mask tVec
    res.1 = (S.filter fun a ↦ tFn a = 0).card ∧
    res.2.size = (S.filter fun a ↦ tFn a ≠ 0).card ∧
    (∀ g : ℕ → ℕ, sumArrayMap res.2 g =
      ∑ a ∈ S.filter (fun a ↦ tFn a ≠ 0), g (tFn a)) ∧
    (∀ pos (hpos : pos < res.2.size),
      ∃ a ∈ S, tFn a ≠ 0 ∧ res.2[pos]'hpos = tFn a) := by
  rw [partitionMaskByVec, hmask_sz]
  obtain ⟨h1, h2, h3, h4⟩ := partitionMaskAux_spec mask tVec (Fintype.card α)
  dsimp only at h1 h2 h3 h4 ⊢
  refine ⟨h1.trans (filter_range_card_eq mask tVec S tFn (· = 0) hmask_sz ht_sz hmask ht),
    h2.trans (filter_range_card_eq mask tVec S tFn (· ≠ 0) hmask_sz ht_sz hmask ht),
    fun g ↦ ?_, fun pos hpos ↦ ?_⟩
  · rw [h3 g]
    refine Finset.sum_bij (fun idx hidx ↦ (alphArray α)[idx]'(by
        rw [alphArray_size]; exact Finset.mem_range.mp (Finset.mem_filter.mp hidx).1))
      (fun idx hidx ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun a ha ↦ ?_) (fun idx hidx ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hidx
      rcases hidx with ⟨hlt, hm, ht0⟩
      rw [array_getD_eq_getElem _ _ _ (by omega), hmask idx hlt, decide_eq_true_eq] at hm
      rw [array_getD_eq_getElem _ _ _ (by omega), ht idx hlt] at ht0
      exact Finset.mem_filter.mpr ⟨hm, ht0⟩
    · have hlt₁ : i₁ < Fintype.card α := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have hlt₂ : i₂ < Fintype.card α := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      have hr := congrArg alphRank heq
      rwa [alphRank_alphArray_getElem i₁ hlt₁, alphRank_alphArray_getElem i₂ hlt₂] at hr
    · rw [Finset.mem_filter] at ha
      refine ⟨alphRank a, ?_, alphArray_getElem_alphRank a⟩
      have hlt := alphRank_lt a
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt, ?_, ?_⟩
      · rw [array_getD_eq_getElem _ _ _ (by omega), hmask _ hlt, alphArray_getElem_alphRank]
        exact decide_eq_true ha.1
      · rw [array_getD_eq_getElem _ _ _ (by omega), ht _ hlt, alphArray_getElem_alphRank]
        exact ha.2
    · have hlt : idx < Fintype.card α := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
      exact congrArg g ((array_getD_eq_getElem _ _ _ (by omega)).trans (ht idx hlt))
  · obtain ⟨idx, hlt, hm, hti, heq⟩ := h4 pos hpos
    rw [array_getD_eq_getElem _ _ _ (by omega), hmask idx hlt, decide_eq_true_eq] at hm
    rw [array_getD_eq_getElem _ _ _ (by omega), ht idx hlt] at hti heq
    exact ⟨(alphArray α)[idx]'(by simp [hlt]), hm, hti, heq⟩

end AlphabetAndMaskHelpers

end Papers.arxiv_2602_03337
