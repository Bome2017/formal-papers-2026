module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SymplecticColumnReduction

/-!
# Symplectic Columns, Removal Subwords, and Watanabe's Reduction Map

This module formalizes Section 2.1 (and the reduction-map preliminaries of Section 3.1)
of Olga Azenhas, *The inverse reduction map in the quantum Littlewood-Richardson bijection*
(`arXiv:2606.24840v2`), under standard Lean axioms:

1. **Symplectic tableaux and columns (Section 2.1)**:
   - `def_s_int`, `def_s_nat`, `paritySwap_involutive_int`, `minmax_parity_int`, `minmax_parity`
     (`\label{def:s}`, `\eqref{s}`, `\eqref{minmax}`).
   - `isSymplectic_iff_one_based`, `isSymplecticCol_iff_one_based`,
     `symplecticTableau_colList_iff`, `firstColList`, `firstColSSYT`: King's 1-based condition
     and first-column extraction.
   - `prop_symplectic1_colLen_le`, `prop_symplectic1_le_last`, `prop_symplectic1_first_fail`,
     `prop_symplectic1_first_fail_eq`, `prop_symplectic1_four`, `prop_symplectic1_four_adj`,
     `prop_symplectic1_four_col` (`\label{prop:symplectic1}`, `\eqref{G1}`–`\eqref{G2}`), and
     `prop_symplectic1_block_lower_bound` (direct consequence of `\label{def:symp}`).
   - `symplecticcolumn_a_nonempty`, `symplecticcolumn_a_zero`, `symplecticcolumn_a_odd_even`,
     `symplecticcolumn_a_one`, `symplecticcolumn_a_one_set_eq`, `symplecticcolumn_a_eq_iff`,
     `symplecticcolumn_a_eq_iff_of_le`, `symplecticcolumn_b`, `symplecticcolumn_c_of_sublist`,
     `symplecticcolumn_c_of_BoundedSSYT`, `symplecticcolumn_c_suppress`, `symplecticcolumn_d`,
     `symplecticcolumn_d_tableau`, `symplecticcolumn_d_set_eq`.
2. **Removal subword and reduction map (Section 3.1)**:
   - `removal_rec_le_one`, `removal_rec_eq`, `removal_rec_eq_full`, `red_eq_filter_sdiff`
     (`\eqref{removal}`).
   - `prop_removcontain_one`–`prop_removcontain_five`.
   - `prop_rem_one`–`prop_rem_three`.
   - `empty0_one`–`empty0_four`, `example_L353`, `example_L355`,
     `prop_redu_one`–`prop_redu_three`.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### Private helpers -/

private theorem take_succ_eq_append {a : List ℕ} {i : ℕ} (hi : i < a.length) :
    a.take (i + 1) = a.take i ++ [a[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private theorem colList_take_pred_append_last {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hl : 1 ≤ l) :
    T.colList.take (l - 1) ++
        [T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega)] = T.colList := by
  have hi : l - 1 < T.colList.length := by rw [BoundedSSYT.length_colList]; omega
  have h := (take_succ_eq_append hi).symm
  rwa [Nat.sub_add_cancel hl, List.take_of_length_le T.length_colList.le] at h

private theorem colList_take_sub_two_append_last_two {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hl : 2 ≤ l) :
    T.colList.take (l - 2) ++
        [T.colList[l - 2]'(by rw [BoundedSSYT.length_colList]; omega),
         T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega)] = T.colList := by
  have hi1 : l - 2 < T.colList.length := by rw [BoundedSSYT.length_colList]; omega
  have hi2 : l - 1 < T.colList.length := by rw [BoundedSSYT.length_colList]; omega
  have h1 := take_succ_eq_append hi1
  have h2 := take_succ_eq_append hi2
  rw [show l - 2 + 1 = l - 1 by omega] at h1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l),
    List.take_of_length_le T.length_colList.le] at h2
  rw [← List.singleton_append, ← List.append_assoc, ← h1, ← h2]

private theorem length_filter_eq_card {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (p : α → Bool) :
    (l.filter p).length = (l.toFinset.filter (fun i ↦ p i = true)).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    have hx_not : x ∉ xs.toFinset := by simpa using hx
    cases hp : p x
    · simp [hp, ih hxs, Finset.filter_insert]
    · have hnot : x ∉ xs.toFinset.filter (fun i ↦ p i = true) := by
        intro hmem; exact hx_not (Finset.mem_filter.mp hmem).1
      simp [hp, ih hxs, Finset.filter_insert, hnot]

/-! ### Section 2.1: Symplectic tableaux and columns -/

/-- **One-based symplectic tableau characterization**: `T : BoundedSSYT (2 * n) μ` is symplectic
if and only if for every $1 \le k \le \mu.\mathrm{colLen}(0)$, $2k - 1 \le T(k - 1, 0) + 1$. -/
theorem isSymplectic_iff_one_based {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    T.IsKingSymplectic ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ μ.colLen 0 → 2 * k - 1 ≤ T.1 (k - 1) 0 + 1 := by
  rw [BoundedSSYT.isKingSymplectic_iff]
  refine ⟨fun h k hk1 hk ↦ by have h0 := h (k - 1) (by omega); omega, fun h k hk ↦ ?_⟩
  have h1 := h (k + 1) (Nat.succ_le_of_lt (Nat.zero_lt_succ k)) hk
  rw [Nat.add_sub_cancel] at h1; omega

/-- **1-based symplectic column characterization**: `IsSymplecticCol a` holds if and only if $2k
- 1 \le a[k - 1]$ for all $1 \le k \le a.\mathrm{length}$. -/
theorem isSymplecticCol_iff_one_based (a : List ℕ) :
    IsSymplecticCol a ↔
      ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk : k ≤ a.length) → 2 * k - 1 ≤ a[k - 1]'(by omega) := by
  rw [isSymplecticCol_iff]
  refine ⟨fun h k hk1 hk ↦ by have h0 := h (k - 1) (by omega); omega, fun h k hk ↦ ?_⟩
  have h1 := h (k + 1) (Nat.succ_le_of_lt (Nat.zero_lt_succ k)) hk
  simp only [Nat.add_sub_cancel] at h1; omega

/-- A single-column tableau `T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)` is symplectic if
and only if its 1-based column entries satisfy the 1-based King inequality. -/
theorem symplecticTableau_colList_iff {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.IsKingSymplectic ↔
      ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk : k ≤ l) →
        2 * k - 1 ≤ T.colList[k - 1]'(by rw [BoundedSSYT.length_colList]; omega) := by
  rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol, isSymplecticCol_iff_one_based]
  exact ⟨fun h k hk1 hk ↦ h k hk1 (T.length_colList.symm ▸ hk),
    fun h k hk1 hk ↦ h k hk1 (T.length_colList ▸ hk)⟩

/-- The 1-based first column of an arbitrary bounded semistandard Young tableau
`T : BoundedSSYT (2 * n) μ`, represented as a list of length `μ.colLen 0`. -/
def firstColList {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) : List ℕ :=
  List.ofFn fun i : Fin (μ.colLen 0) ↦ T.1 i.1 0 + 1

/-- Definitional equation for `firstColList`. -/
theorem firstColList_def {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    firstColList T = List.ofFn fun i : Fin (μ.colLen 0) ↦ T.1 i.1 0 + 1 := rfl

/-- The length of `firstColList T` is `μ.colLen 0`. -/
@[simp]
theorem length_firstColList {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    (firstColList T).length = μ.colLen 0 := by
  simp [firstColList]

/-- Index lookup in `firstColList T`. -/
@[simp]
theorem getElem_firstColList {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    (i : ℕ) (hi : i < (firstColList T).length) :
    (firstColList T)[i] = T.1 i 0 + 1 := by
  simp [firstColList]

/-- Membership characterization for `firstColList T`. -/
theorem mem_firstColList_iff {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) (x : ℕ) :
    x ∈ firstColList T ↔ ∃ k : ℕ, k < μ.colLen 0 ∧ T.1 k 0 + 1 = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, length_firstColList T ▸ hk, (getElem_firstColList T k hk).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hlen : k < (firstColList T).length := length_firstColList T ▸ hk
    exact ⟨k, hlen, getElem_firstColList T k hlen⟩

/-- On a single-column shape `YoungDiagram.vertical l`, `firstColList T` equals `T.colList`. -/
@[simp]
theorem firstColList_vertical {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    firstColList T = T.colList := by
  rw [firstColList_def, BoundedSSYT.colList_def, YoungDiagram.colLen_vertical_zero]

/-- The 1-based first column `firstColList T` is a strict bounded column of length
`μ.colLen 0` in `{1, ..., 2n}`. -/
theorem isStrictBoundedColumn_firstColList {n : ℕ} {μ : YoungDiagram}
    (T : BoundedSSYT (2 * n) μ) :
    IsStrictBoundedColumn n (μ.colLen 0) (firstColList T) := by
  refine ⟨length_firstColList T, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [getElem_firstColList T i hi, getElem_firstColList T j hj]
    rw [length_firstColList] at hj
    exact Nat.succ_lt_succ (T.1.col_strict hij (YoungDiagram.mem_iff_lt_colLen.mpr hj))
  · rcases (mem_firstColList_iff T x).mp hx with ⟨k, hk, rfl⟩
    exact ⟨Nat.succ_pos _, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr hk)⟩

/-- Restricting `T : BoundedSSYT (2 * n) μ` to its first column gives a single-column bounded
semistandard tableau of shape `YoungDiagram.vertical (μ.colLen 0)`. -/
def firstColSSYT {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical (μ.colLen 0)) :=
  ofColList (isStrictBoundedColumn_firstColList T)

/-- Definitional equation for `firstColSSYT`. -/
theorem firstColSSYT_def {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    firstColSSYT T = ofColList (isStrictBoundedColumn_firstColList T) := rfl

/-- The column list of `firstColSSYT T` equals `firstColList T`. -/
@[simp]
theorem colList_firstColSSYT {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    (firstColSSYT T).colList = firstColList T :=
  colList_ofColList (isStrictBoundedColumn_firstColList T)

/-- `T : BoundedSSYT (2 * n) μ` is symplectic if and only if its first-column restriction
`firstColSSYT T` is symplectic. -/
theorem isKingSymplectic_iff_firstColSSYT {n : ℕ} {μ : YoungDiagram}
    (T : BoundedSSYT (2 * n) μ) :
    T.IsKingSymplectic ↔ (firstColSSYT T).IsKingSymplectic := by
  rw [BoundedSSYT.isKingSymplectic_iff, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol,
    colList_firstColSSYT, isSymplecticCol_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk' : k < μ.colLen 0 := length_firstColList T ▸ hk
    rw [getElem_firstColList T k hk]
    have := h k hk'
    omega
  · have hk' : k < (firstColList T).length := (length_firstColList T).symm ▸ hk
    have h1 := h k hk'
    rw [getElem_firstColList T k hk'] at h1
    omega

/-- Any shape `μ` admitting a bounded semistandard tableau on `{0, ..., 2n - 1}` has
first-column height at most `2n`. -/
theorem colLen_le_two_mul_of_nonempty {n : ℕ} {μ : YoungDiagram}
    (h : Nonempty (BoundedSSYT (2 * n) μ)) : μ.colLen 0 ≤ 2 * n := by
  by_contra! hlt
  exact (BoundedSSYT.isEmpty_of_lt_colLen hlt).false h.some

/-- **First-column height bound for symplectic tableaux**: if `SymplecticTableau n μ` is
nonempty, then `μ.colLen 0 ≤ n`. -/
theorem prop_symplectic1_colLen_le {n : ℕ} {μ : YoungDiagram}
    (h : Nonempty (SymplecticTableau n μ)) : μ.colLen 0 ≤ n :=
  SymplecticTableau.colLen_zero_le_of_nonempty h

/-- Pointwise first-column height bound: a symplectic tableau `T : BoundedSSYT (2 * n) μ` forces
`μ.colLen 0 ≤ n`. -/
theorem prop_symplectic1_colLen_le_of_isSymplectic {n : ℕ} {μ : YoungDiagram}
    {T : BoundedSSYT (2 * n) μ} (hT : T.IsKingSymplectic) : μ.colLen 0 ≤ n :=
  prop_symplectic1_colLen_le ⟨⟨T, hT⟩⟩

/-- **Bottom-entry symplectic lower bound** (tableau form): for `G : SymplecticTableau n
(YoungDiagram.vertical t)` with `0 < t`, we have `t ≤ n` and $t \le \lfloor (a_t + 1) / 2
\rfloor$. -/
theorem prop_symplectic1_le_last {n t : ℕ} (G : SymplecticTableau n (YoungDiagram.vertical t))
    (ht : 0 < t) :
    t ≤ n ∧
      t ≤ (G.1.colList[t - 1]'(G.1.length_colList.symm ▸ Nat.sub_lt ht Nat.one_pos) + 1) / 2 := by
  refine ⟨by simpa using prop_symplectic1_colLen_le ⟨G⟩, ?_⟩
  have hsym := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  have hlen : 0 < G.1.colList.length := by rw [BoundedSSYT.length_colList]; exact ht
  simpa [BoundedSSYT.length_colList] using hsym.le_last_add_one_div_two hlen

/-- **Bottom-entry symplectic lower bound** (column-list form): for a strict bounded symplectic
column `a` of length `0 < t` in `{1, ..., 2n}`, we have `t ≤ n` and $t \le \lfloor (a_t + 1)
/ 2 \rfloor$. -/
theorem prop_symplectic1_le_last_col {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (ht : 0 < t) :
    t ≤ n ∧ t ≤ (a[t - 1]'(ha.1.symm ▸ Nat.sub_lt ht Nat.one_pos) + 1) / 2 := by
  have hG := prop_symplectic1_le_last ((SymplecticTableau.colEquiv n t).symm ⟨a, ha, hsym⟩) ht
  simpa [SymplecticTableau.colEquiv_symm_apply, colList_ofColList] using hG

/-- **Adjacent pair identity at the first symplectic failure**: for any `i` with `2 ≤ i ≤
μ.colLen 0` where `T` fails King's condition at `i` after satisfying it on `[1, i - 1]`, the
`(i - 1)`-st and `i`-th 1-based entries are `2i - 3` and `2i - 2`. -/
theorem prop_symplectic1_first_fail_eq {n : ℕ} {μ : YoungDiagram}
    (T : BoundedSSYT (2 * n) μ) {i : ℕ} (hi2 : 2 ≤ i) (hi_col : i ≤ μ.colLen 0)
    (hfail : T.1 (i - 1) 0 + 1 < 2 * i - 1)
    (hprev : ∀ k : ℕ, 1 ≤ k → k ≤ i - 1 → 2 * k - 1 ≤ T.1 (k - 1) 0 + 1) :
    T.1 (i - 2) 0 + 1 = 2 * i - 3 ∧ T.1 (i - 1) 0 + 1 = 2 * i - 2 := by
  have hprev_eq := hprev (i - 1) (by omega) le_rfl
  rw [show i - 1 - 1 = i - 2 from rfl] at hprev_eq
  have hmem : (i - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hstrict : T.1 (i - 2) 0 < T.1 (i - 1) 0 := T.1.col_strict (by omega) hmem
  omega

/-- **Unique index and adjacent entries of first symplectic failure**: if `T : BoundedSSYT (2 *
n) μ` is not symplectic, there is a unique index $i \in [2, 2n]$ (with $i \le
\mu.\mathrm{colLen}(0)$) of first symplectic failure, and at every such index the `(i -
1)`-st and `i`-th 1-based entries are `2i - 3` and `2i - 2`. -/
theorem prop_symplectic1_first_fail {n : ℕ} {μ : YoungDiagram}
    (T : BoundedSSYT (2 * n) μ) (hnot : ¬ T.IsKingSymplectic) :
    (∃! i : ℕ, 2 ≤ i ∧ i ≤ 2 * n ∧ i ≤ μ.colLen 0 ∧
        T.1 (i - 1) 0 + 1 < 2 * i - 1 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ i - 1 → 2 * k - 1 ≤ T.1 (k - 1) 0 + 1) ∧
      (∀ i : ℕ,
        (2 ≤ i ∧ i ≤ 2 * n ∧ i ≤ μ.colLen 0 ∧ T.1 (i - 1) 0 + 1 < 2 * i - 1 ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ i - 1 → 2 * k - 1 ≤ T.1 (k - 1) 0 + 1) →
        T.1 (i - 2) 0 + 1 = 2 * i - 3 ∧ T.1 (i - 1) 0 + 1 = 2 * i - 2) := by
  classical
  have hcol_le : μ.colLen 0 ≤ 2 * n := colLen_le_two_mul_of_nonempty ⟨T⟩
  have hex : ∃ k : ℕ, k < μ.colLen 0 ∧ T.1 k 0 < 2 * k := by
    rw [BoundedSSYT.isKingSymplectic_iff] at hnot; push Not at hnot; exact hnot
  let k₀ := Nat.find hex
  have hk₀ : k₀ < μ.colLen 0 ∧ T.1 k₀ 0 < 2 * k₀ := Nat.find_spec hex
  have hk₀_min : ∀ m : ℕ, m < k₀ → ¬ (m < μ.colLen 0 ∧ T.1 m 0 < 2 * m) :=
    fun m hm ↦ Nat.find_min hex hm
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra! h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0] at hk₀
    omega
  refine ⟨⟨k₀ + 1, ⟨by omega, by omega, by omega, by simp; omega, fun k hk1 hk ↦ ?_⟩, ?_⟩, ?_⟩
  · have hm := hk₀_min (k - 1) (by omega)
    have hge : 2 * (k - 1) ≤ T.1 (k - 1) 0 := by by_contra! hlt; exact hm ⟨by omega, hlt⟩
    omega
  · rintro j ⟨hj2, hjn, hjcol, hjfail, hjprev⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hk₀_min (j - 1) (by omega) ⟨by omega, by omega⟩
    · have hge := hjprev (k₀ + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hge; omega
  · rintro i ⟨hi2, hin, hi_col, hfail, hprev⟩
    exact prop_symplectic1_first_fail_eq T hi2 hi_col hfail hprev

/-- **Sufficient condition for symplecticness (adjacent-row form, `\label{prop:symplectic1}`(4))**:
if the first column of `T : BoundedSSYT (2 * n) μ` contains no adjacent entries forming an
odd integer followed by the consecutive even integer, then `T` is symplectic. -/
theorem prop_symplectic1_four_adj {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    (hno : ∀ k : ℕ, k + 1 < μ.colLen 0 →
      ¬ (¬ Even (T.1 k 0 + 1) ∧ T.1 (k + 1) 0 + 1 = T.1 k 0 + 2)) :
    T.IsKingSymplectic := by
  by_contra hnot
  have hff := prop_symplectic1_first_fail T hnot
  rcases hff.1 with ⟨i, hi_prop, _⟩
  have heq := hff.2 i hi_prop
  rcases hi_prop with ⟨hi2, _, hicol, _, _⟩
  have hk_lt : i - 2 + 1 < μ.colLen 0 := by omega
  have heq2 : T.1 (i - 2 + 1) 0 + 1 = T.1 (i - 2) 0 + 2 := by
    rw [show i - 2 + 1 = i - 1 by omega, heq.2]
    omega
  refine hno (i - 2) hk_lt ⟨?_, heq2⟩
  rw [heq.1]
  rintro ⟨m, hm⟩
  omega

/-- **Sufficient condition for symplecticness (first-column interval form,
`\label{prop:symplectic1}`(4))**: if the first column `firstColList T` contains no interval
`[x, s(x)]` with `x` odd (`¬ Even x`), then `T` is symplectic. -/
theorem prop_symplectic1_four {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    (hno : ∀ x : ℕ, ¬ Even x → ¬ (x ∈ firstColList T ∧ Nat.paritySwap x ∈ firstColList T)) :
    T.IsKingSymplectic := by
  refine prop_symplectic1_four_adj T fun k hk ⟨hodd, heq⟩ ↦ ?_
  refine hno (T.1 k 0 + 1) hodd ⟨?_, ?_⟩
  · exact (mem_firstColList_iff T _).mpr ⟨k, by omega, rfl⟩
  · rw [Nat.paritySwap_apply_odd hodd]
    exact (mem_firstColList_iff T _).mpr ⟨k + 1, hk, by omega⟩

/-- **Sufficient condition for symplecticness (single-column form,
`\label{prop:symplectic1}`(4))**: if `T.colList` contains no odd-even interval `[x, s(x)]`,
then `T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)` is symplectic. -/
theorem prop_symplectic1_four_col {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l))
    (hno : ∀ x : ℕ, ¬ Even x → ¬ (x ∈ T.colList ∧ Nat.paritySwap x ∈ T.colList)) :
    T.IsKingSymplectic :=
  prop_symplectic1_four T (by simpa [firstColList_vertical] using hno)

/-- **Start-entry lower bound for a consecutive symplectic column**: if a single-column
symplectic tableau `G` of even positive height `t` (necessarily `≤ n`) consists of
consecutive integers starting at an odd integer `a₁`, then `t + 1 ≤ a₁`. This is a direct
consequence of King's symplectic definition, rather than item (4) of
Proposition `\label{prop:symplectic1}` (which in `v2` characterizes symplecticness via absence
of consecutive odd-even intervals `[x, s(x)]` in the first column). -/
theorem prop_symplectic1_block_lower_bound {n t a₁ : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t)) (ht1 : 1 ≤ t)
    (ht_even : Even t) (ha₁_odd : ¬ Even a₁) (hcol : G.1.colList = List.range' a₁ t) :
    t + 1 ≤ a₁ := by
  have hcol_sym : IsSymplecticCol (List.range' a₁ t) :=
    hcol ▸ BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  have hlast := hcol_sym (t - 1) (by rw [List.length_range']; omega)
  rw [List.getElem_range'] at hlast
  have hle : t ≤ a₁ := by omega
  have hne : a₁ ≠ t := fun heq ↦ ha₁_odd (heq ▸ ht_even)
  omega

/-- **Nonemptiness of single-column symplectic tableaux**: for `t ≤ n`, `SymplecticTableau n
(YoungDiagram.vertical t)` is nonempty. -/
theorem symplecticcolumn_a_nonempty {n t : ℕ} (ht : t ≤ n) :
    Nonempty (SymplecticTableau n (YoungDiagram.vertical t)) :=
  SymplecticTableau.nonempty_vertical_iff.mpr ht

/-- **Uniqueness of the height-zero symplectic column**: `SymplecticTableau n
(YoungDiagram.vertical 0)` has a unique element, the empty column. -/
@[instance_reducible]
def symplecticcolumn_a_zero (n : ℕ) : Unique (SymplecticTableau n (YoungDiagram.vertical 0)) where
  default := SymplecticTableau.oddCol (Nat.zero_le n)
  uniq G := Subtype.ext <| (boundedSSYTColEquiv n 0).injective <| Subtype.ext <|
    (List.eq_nil_of_length_eq_zero (BoundedSSYT.length_colList G.1)).trans
      (List.eq_nil_of_length_eq_zero
        (BoundedSSYT.length_colList (SymplecticTableau.oddCol (Nat.zero_le n)).1)).symm

/-- **Explicit odd and even symplectic columns**: for `1 ≤ t ≤ n`, both `(1, 3, ..., 2t - 1)`
and `(2, 4, ..., 2t)` belong to `SymplecticTableau n (YoungDiagram.vertical t)` and are
distinct. -/
theorem symplecticcolumn_a_odd_even {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    ∃ G H : SymplecticTableau n (YoungDiagram.vertical t),
      G.1.colList = (List.ofFn fun i : Fin t ↦ 2 * i.1 + 1) ∧
      H.1.colList = (List.ofFn fun i : Fin t ↦ 2 * i.1 + 2) ∧ G ≠ H := by
  refine ⟨SymplecticTableau.oddCol ht, SymplecticTableau.evenCol ht,
    SymplecticTableau.colList_oddCol ht, SymplecticTableau.colList_evenCol ht, fun heq ↦ ?_⟩
  have hcol := congrArg (fun X : SymplecticTableau n (YoungDiagram.vertical t) ↦ X.1.colList) heq
  rw [SymplecticTableau.colList_oddCol ht, SymplecticTableau.colList_evenCol ht] at hcol
  have h0 := congrArg (fun xs : List ℕ ↦ xs[0]?) hcol
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h0
  simp only [List.getElem_ofFn, mul_zero, zero_add, Option.some.injEq] at h0; omega

/-- **Equality characterization between bounded and symplectic columns**: every bounded
semistandard column of height `t` in `{1, ..., 2n}` is symplectic if and only if `t ≤ 1` or
`2 * n < t` (in which case the type of bounded columns is empty). -/
theorem symplecticcolumn_a_eq_iff {n t : ℕ} :
    (∀ T : BoundedSSYT (2 * n) (YoungDiagram.vertical t), T.IsKingSymplectic) ↔
      t ≤ 1 ∨ 2 * n < t := by
  constructor
  · intro h
    by_contra! hnot
    rcases hnot with ⟨ht2, htn⟩
    have hstrict : IsStrictBoundedColumn n t (List.range' 1 t) :=
      ⟨List.length_range', List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega,
        fun x hx ↦ by rw [List.mem_range'] at hx; omega⟩
    have hsym := h (ofColList hstrict)
    rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol, colList_ofColList] at hsym
    have h1 := hsym 1 (by rw [List.length_range']; omega)
    rw [List.getElem_range'] at h1; omega
  · rintro (ht1 | hgt) T
    · rw [BoundedSSYT.isKingSymplectic_iff]
      intro k hk
      rw [YoungDiagram.colLen_vertical_zero] at hk
      have hk0 : k = 0 := by omega
      rw [hk0]; exact Nat.zero_le _
    · exact False.elim ((BoundedSSYT.isEmpty_of_lt_colLen (by simpa using hgt)).false T)

/-- Under `t ≤ 2 * n`, all bounded semistandard columns of height `t` are symplectic if and only
if `t ≤ 1`. -/
theorem symplecticcolumn_a_eq_iff_of_le {n t : ℕ} (ht : t ≤ 2 * n) :
    (∀ T : BoundedSSYT (2 * n) (YoungDiagram.vertical t), T.IsKingSymplectic) ↔ t ≤ 1 := by
  rw [symplecticcolumn_a_eq_iff]
  exact ⟨fun h ↦ h.resolve_right (not_lt_of_ge ht), Or.inl⟩

/-- Under `t ≤ n`, all bounded semistandard columns of height `t` are symplectic if and only if
`t ≤ 1`. -/
theorem symplecticcolumn_a_eq_iff_of_le_n {n t : ℕ} (ht : t ≤ n) :
    (∀ T : BoundedSSYT (2 * n) (YoungDiagram.vertical t), T.IsKingSymplectic) ↔ t ≤ 1 :=
  symplecticcolumn_a_eq_iff_of_le (by omega)

/-- **Height-one symplectic columns coincide with bounded semistandard columns**
(`\label{symplecticcolumn}`(a)): every bounded semistandard column `T` of shape
`YoungDiagram.vertical 1` in `{1, ..., 2n}` is symplectic. -/
theorem symplecticcolumn_a_one {n : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical 1)) :
    T.IsKingSymplectic :=
  symplecticcolumn_a_eq_iff.mpr (Or.inl le_rfl) T

/-- **Set equality for height-one columns** (`\label{symplecticcolumn}`(a)):
`SpT_{2n}(ϖ_1) = SST_{2n}(ϖ_1)`. -/
theorem symplecticcolumn_a_one_set_eq {n : ℕ} :
    {T : BoundedSSYT (2 * n) (YoungDiagram.vertical 1) | T.IsKingSymplectic} = Set.univ :=
  Set.eq_univ_iff_forall.mpr symplecticcolumn_a_one

/-- **Nonemptiness criterion for symplectic tableaux of arbitrary shape**: `SymplecticTableau n
μ` is nonempty if and only if `μ.colLen 0 ≤ n`. -/
theorem symplecticcolumn_b {n : ℕ} {μ : YoungDiagram} :
    Nonempty (SymplecticTableau n μ) ↔ μ.colLen 0 ≤ n :=
  SymplecticTableau.nonempty_iff_colLen_zero_le

/-- **Subcolumn stability of symplectic columns** (sublist form): if `a'` and `a''` are sublists
of lengths `t - t₀` and `t₀` of the 1-based column list of `G : SymplecticTableau n
(YoungDiagram.vertical t)`, then both realize symplectic tableaux of shapes `vertical (t -
t₀)` and `vertical t₀`. -/
theorem symplecticcolumn_c_of_sublist {n t t₀ : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t)) {a' a'' : List ℕ}
    (ha' : a'.Sublist G.1.colList) (hlen' : a'.length = t - t₀)
    (ha'' : a''.Sublist G.1.colList) (hlen'' : a''.length = t₀) :
    (∃ G' : SymplecticTableau n (YoungDiagram.vertical (t - t₀)), G'.1.colList = a') ∧
      (∃ G'' : SymplecticTableau n (YoungDiagram.vertical t₀), G''.1.colList = a'') := by
  have hcol_g := G.1.isStrictBoundedColumn_colList
  have hsym_g := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  have h1 := hcol_g.sublist ha'
  have h2 := hcol_g.sublist ha''
  exact ⟨⟨(SymplecticTableau.colEquiv n (t - t₀)).symm
      ⟨a', ⟨hlen', h1.2.1, h1.2.2⟩, hsym_g.sublist ha'⟩, by simp⟩,
    ⟨(SymplecticTableau.colEquiv n t₀).symm
      ⟨a'', ⟨hlen'', h2.2.1, h2.2.2⟩, hsym_g.sublist ha''⟩, by simp⟩⟩

/-- **Subcolumn stability of symplectic columns** (tableau form): any single-column bounded
semistandard tableaux `T'` and `T''` of heights `t - t₀` and `t₀` whose 1-based column
entries are sublists of `G.1.colList` are symplectic. -/
theorem symplecticcolumn_c_of_BoundedSSYT {n t t₀ : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    {T' : BoundedSSYT (2 * n) (YoungDiagram.vertical (t - t₀))}
    {T'' : BoundedSSYT (2 * n) (YoungDiagram.vertical t₀)}
    (hsub' : T'.colList.Sublist G.1.colList) (hsub'' : T''.colList.Sublist G.1.colList) :
    T'.IsKingSymplectic ∧ T''.IsKingSymplectic :=
  ⟨SymplecticTableau.of_colList_sublist G hsub', SymplecticTableau.of_colList_sublist G hsub''⟩

/-- **Subcolumn stability of symplectic columns** (index-suppression form): suppressing any
subset `S : Finset (Fin t)` of entries from `G : SymplecticTableau n (YoungDiagram.vertical
t)` yields symplectic tableaux `G'` of height `t - S.card` and `G''` of height `S.card`. -/
theorem symplecticcolumn_c_suppress {n t : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t)) (S : Finset (Fin t)) :
    (∃ G' : SymplecticTableau n (YoungDiagram.vertical (t - S.card)),
        G'.1.colList =
          ((List.finRange t).filter (fun i ↦ decide (i ∉ S))).map (fun i ↦ G.1.1 i.1 0 + 1)) ∧
      (∃ G'' : SymplecticTableau n (YoungDiagram.vertical S.card),
        G''.1.colList =
          ((List.finRange t).filter (fun i ↦ decide (i ∈ S))).map (fun i ↦ G.1.1 i.1 0 + 1)) := by
  classical
  let f : Fin t → ℕ := fun i ↦ G.1.1 i.1 0 + 1
  have hcol_map : G.1.colList = (List.finRange t).map f :=
    List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ by simp [f]
  have hsub1 : (((List.finRange t).filter (fun i ↦ decide (i ∉ S))).map f).Sublist
      G.1.colList := by rw [hcol_map]; exact List.filter_sublist.map _
  have hsub2 : (((List.finRange t).filter (fun i ↦ decide (i ∈ S))).map f).Sublist
      G.1.colList := by rw [hcol_map]; exact List.filter_sublist.map _
  have hlen1 : (((List.finRange t).filter (fun i ↦ decide (i ∉ S))).map f).length =
      t - S.card := by
    rw [List.length_map, length_filter_eq_card (List.nodup_finRange t), List.toFinset_finRange]
    have hc : (Finset.univ.filter (fun i : Fin t ↦ decide (i ∉ S) = true)) = Sᶜ := by ext i; simp
    rw [hc, Finset.card_compl, Fintype.card_fin]
  have hlen2 : (((List.finRange t).filter (fun i ↦ decide (i ∈ S))).map f).length = S.card := by
    rw [List.length_map, length_filter_eq_card (List.nodup_finRange t), List.toFinset_finRange]
    have hf : (Finset.univ.filter (fun i : Fin t ↦ decide (i ∈ S) = true)) = S := by ext i; simp
    rw [hf]
  exact symplecticcolumn_c_of_sublist G hsub1 hlen1 hsub2 hlen2

/-- Unrestricted first-column characterization of symplecticness: `S : BoundedSSYT (2 * n) μ`
is symplectic if and only if `firstColList S` satisfies `IsSymplecticCol`. -/
theorem isKingSymplectic_iff_isSymplecticCol_firstColList {n : ℕ} {μ : YoungDiagram}
    (S : BoundedSSYT (2 * n) μ) :
    S.IsKingSymplectic ↔ IsSymplecticCol (firstColList S) := by
  rw [isKingSymplectic_iff_firstColSSYT S, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol,
    colList_firstColSSYT]

/-- **First-column characterization of symplectic tableaux** (`\label{symplecticcolumn}`(d),
column-predicate form): `S : BoundedSSYT (2 * n) μ` is symplectic if and only if its 1-based
first column satisfies `IsSymplecticCol` (stated in the paper for `μ.colLen 0 ≤ n`, and
holding unconditionally since both sides imply `μ.colLen 0 ≤ n`). -/
theorem symplecticcolumn_d {n : ℕ} {μ : YoungDiagram} (S : BoundedSSYT (2 * n) μ) :
    S.IsKingSymplectic ↔
      IsSymplecticCol (List.ofFn fun i : Fin (μ.colLen 0) ↦ S.1 i.1 0 + 1) :=
  isKingSymplectic_iff_isSymplecticCol_firstColList S

/-- **First-column characterization of symplectic tableaux** (`\label{symplecticcolumn}`(d),
single-column tableau form): `S : BoundedSSYT (2 * n) μ` is symplectic if and only if its
1-based first column is the column list of a single-column symplectic tableau
`G : SymplecticTableau n (YoungDiagram.vertical (μ.colLen 0))` (holding unconditionally, and
in particular for `μ.colLen 0 ≤ n`). -/
theorem symplecticcolumn_d_tableau {n : ℕ} {μ : YoungDiagram} (S : BoundedSSYT (2 * n) μ) :
    S.IsKingSymplectic ↔
      ∃ G : SymplecticTableau n (YoungDiagram.vertical (μ.colLen 0)),
        G.1.colList = List.ofFn fun i : Fin (μ.colLen 0) ↦ S.1 i.1 0 + 1 := by
  rw [symplecticcolumn_d S, ← firstColList_def S]
  constructor
  · intro hsym
    refine ⟨⟨firstColSSYT S, ?_⟩, colList_firstColSSYT S⟩
    rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol, colList_firstColSSYT]
    exact hsym
  · rintro ⟨G, hcol⟩
    rw [← hcol]
    exact BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2

/-- **Set-equality form of Corollary `symplecticcolumn`(d)**: for any shape `μ` (in
particular with `μ.colLen 0 ≤ n`), the set of symplectic tableaux of shape `μ` equals the set
of bounded semistandard tableaux of shape `μ` whose 1-based first column belongs to a
single-column symplectic tableau of height `μ.colLen 0`. -/
theorem symplecticcolumn_d_set_eq {n : ℕ} (μ : YoungDiagram) :
    {S : BoundedSSYT (2 * n) μ | S.IsKingSymplectic} =
      {S : BoundedSSYT (2 * n) μ |
        ∃ G : SymplecticTableau n (YoungDiagram.vertical (μ.colLen 0)),
          G.1.colList = List.ofFn fun i : Fin (μ.colLen 0) ↦ S.1 i.1 0 + 1} := by
  ext S
  exact symplecticcolumn_d_tableau S

/-! ### Section 3.1: Removal subword, parity-swapping involution, and reduction -/

/-- Base case of the removal recurrence: if `a.length ≤ 1`, then `remCol a = []`. -/
theorem removal_rec_le_one {a : List ℕ} (ha : a.length ≤ 1) : remCol a = [] := by
  rcases a with _ | ⟨x, xs⟩
  · exact remCol_nil
  · have hnil : xs = [] := by simpa using ha
    rw [hnil]; exact remCol_singleton x

/-- **Removal recurrence (length ≥ 2)**: `remCol a` satisfies the 1-based recursive formula on
every list `a` of length `2 ≤ a.length`. -/
theorem removal_rec_eq {a : List ℕ} (ha : 2 ≤ a.length) :
    remCol a =
      if Even (a[a.length - 1]'(by omega)) ∧
          a[a.length - 2]'(by omega) + 1 = a[a.length - 1]'(by omega) ∧
          a[a.length - 1]'(by omega) <
            2 * a.length - (remCol (a.take (a.length - 2))).length - 1 then
        remCol (a.take (a.length - 2)) ++
          [a[a.length - 2]'(by omega), a[a.length - 1]'(by omega)]
      else
        remCol (a.take (a.length - 1)) := by
  have h1 := take_succ_eq_append (a := a) (i := a.length - 2) (by omega)
  have h2 := take_succ_eq_append (a := a) (i := a.length - 1) (by omega)
  rw [show a.length - 2 + 1 = a.length - 1 by omega] at h1
  rw [show a.length - 1 + 1 = a.length by omega, List.take_length] at h2
  have hsplit2 : a.take (a.length - 2) ++
      [a[a.length - 2]'(by omega), a[a.length - 1]'(by omega)] = a := by
    rw [← List.singleton_append, ← List.append_assoc, ← h1, ← h2]
  conv_lhs => rw [← hsplit2]
  rw [remCol_append_pair, List.length_take_of_le (by omega),
    show a.length - 2 + 2 = a.length by omega, ← h1]

/-- **Full removal recurrence**: unified form of `removal_rec_le_one` and `removal_rec_eq`. -/
theorem removal_rec_eq_full (a : List ℕ) :
    remCol a =
      if ha : a.length ≤ 1 then []
      else if Even (a[a.length - 1]'(by omega)) ∧
          a[a.length - 2]'(by omega) + 1 = a[a.length - 1]'(by omega) ∧
          a[a.length - 1]'(by omega) <
            2 * a.length - (remCol (a.take (a.length - 2))).length - 1 then
        remCol (a.take (a.length - 2)) ++
          [a[a.length - 2]'(by omega), a[a.length - 1]'(by omega)]
      else remCol (a.take (a.length - 1)) := by
  split_ifs with ha hcond
  · exact removal_rec_le_one ha
  · rw [removal_rec_eq (by omega)]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot
  · rw [removal_rec_eq (by omega)]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond

/-- **Definition of reduction**: the 1-based column entries of `T.red` equal `T.colList` with
the elements of `T.rem` filtered out. -/
theorem red_eq_filter_sdiff {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.1.colList = T.colList.filter (fun x ↦ decide (x ∉ T.rem)) := by
  rw [BoundedSSYT.colList_red, Young.redCol_def, BoundedSSYT.rem_def]

/-- Membership characterization for the reduced column entries `T.red.1.colList`. -/
theorem mem_red_colList_iff {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l))
    (x : ℕ) : x ∈ T.red.1.colList ↔ x ∈ T.colList ∧ x ∉ T.rem := by
  rw [BoundedSSYT.colList_red, mem_redCol_iff, BoundedSSYT.rem_def]

/-- **Removal subword containment property**: if the last entry $a_l$ of `T : BoundedSSYT (2 *
n) (vertical l)` belongs to `T.rem`, then $a_l$ is even. -/
theorem prop_removcontain_one {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hl : 1 ≤ l)
    (hmem : T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega) ∈ T.rem) :
    Even (T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega)) := by
  have hne : T.colList ≠ [] := by
    intro h0; have hlen := T.length_colList; rw [h0, List.length_nil] at hlen; omega
  have hget_last : T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega) =
      T.colList.getLast hne := by rw [List.getLast_eq_getElem]; simp [T.length_colList]
  rw [hget_last] at hmem ⊢
  exact even_last_of_last_mem_remCol T.pairwise_lt_colList hne (BoundedSSYT.rem_def T ▸ hmem)

/-- **Removal subword containment property**: if the last entry $a_l$ does not belong to
`T.rem`, then `T.rem = remCol (T.colList.take (l - 1))`. -/
theorem prop_removcontain_two {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hl : 1 ≤ l)
    (hnot : T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega) ∉ T.rem) :
    T.rem = remCol (T.colList.take (l - 1)) := by
  have hsplit := colList_take_pred_append_last T hl
  rw [BoundedSSYT.rem_def] at hnot ⊢
  conv_lhs => rw [← hsplit]
  exact remCol_append_singleton_of_not_mem (by rwa [hsplit])

/-- **Removal subword containment property**: if the last entry $a_l$ is odd, then $a_l \notin
\mathrm{rem}(T)$ and `T.rem = remCol (T.colList.take (l - 1))`. -/
theorem prop_removcontain_three {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hl : 1 ≤ l)
    (hodd : ¬ Even (T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega))) :
    T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega) ∉ T.rem ∧
      T.rem = remCol (T.colList.take (l - 1)) := by
  have hsplit := colList_take_pred_append_last T hl
  have hres := remCol_append_singleton_of_odd (hsplit.symm ▸ T.pairwise_lt_colList) hodd
  rw [hsplit] at hres; simpa [BoundedSSYT.rem_def] using hres

/-- **Removal subword containment property**: if $a_l \in \mathrm{rem}(T)$, then $a_l$ is even
(and $2 \le l$) and `remCol (T.colList.take (l - 1)) = remCol (T.colList.take (l - 2))`. -/
theorem prop_removcontain_four {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hl : 1 ≤ l)
    (hmem : T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega) ∈ T.rem) :
    Even (T.colList[l - 1]'(by rw [BoundedSSYT.length_colList]; omega)) ∧
      remCol (T.colList.take (l - 1)) = remCol (T.colList.take (l - 2)) := by
  have hl2 : 2 ≤ l := by
    by_contra! hl_lt
    have hrem_nil : T.rem = [] := by
      rw [BoundedSSYT.rem_def]
      exact removal_rec_le_one (by rw [BoundedSSYT.length_colList]; omega)
    rw [hrem_nil] at hmem; simp at hmem
  have hsplit2 := colList_take_sub_two_append_last_two T hl2
  have hsplit1 : T.colList.take (l - 2) ++
      [T.colList[l - 2]'(by rw [BoundedSSYT.length_colList]; omega)] =
      T.colList.take (l - 1) := by
    have h := (take_succ_eq_append (a := T.colList) (i := l - 2)
      (by rw [BoundedSSYT.length_colList]; omega)).symm
    rwa [show l - 2 + 1 = l - 1 by omega] at h
  have hres := remCol_append_pair_of_mem (hsplit2.symm ▸ T.pairwise_lt_colList)
    (by rw [hsplit2, ← BoundedSSYT.rem_def]; exact hmem)
  rwa [hsplit1] at hres

/-- **Removal subword containment property**: for every $k \in [0, l]$, `remCol (T.colList.take
k)` is a subword (and subset) of `T.rem`. -/
theorem prop_removcontain_five {n l k : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hk : k ≤ l) :
    (remCol (T.colList.take k)).Sublist T.rem ∧
      ∀ x ∈ remCol (T.colList.take k), x ∈ T.rem := by
  have hsub : (remCol (T.colList.take k)).Sublist T.rem := by
    rw [BoundedSSYT.rem_def]
    exact remCol_take_sublist T.colList (T.length_colList.symm ▸ hk)
  exact ⟨hsub, fun x hx ↦ hsub.subset hx⟩

/-- **Definition of the parity-swapping involution on `ℤ`** (`\label{def:s}`, `\eqref{s}`):
`Int.paritySwap x = x + 1` if `x` is odd and `x - 1` if `x` is even. -/
theorem def_s_int (x : ℤ) : Int.paritySwap x = if ¬ Even x then x + 1 else x - 1 := by
  by_cases hx : Even x <;> simp [hx]

/-- **Definition of the parity-swapping involution on `ℕ`** (`\label{def:s}`, `\eqref{s}`):
`Nat.paritySwap x = x + 1` if `x` is odd and `x - 1` if `x` is even. -/
theorem def_s_nat (x : ℕ) : Nat.paritySwap x = if ¬ Even x then x + 1 else x - 1 := by
  by_cases hx : Even x <;> simp [hx]

/-- **Definition of the parity-swapping involution (on `ℤ`)**: `Int.paritySwap` is an
involution. -/
theorem paritySwap_involutive_int : Function.Involutive Int.paritySwap :=
  Int.paritySwap_involutive

/-- **Min/max parity properties on `ℤ`**: for every `x : ℤ`, `min x (s x)` is odd, `min x (s x)
- 1` is even, `max x (s x)` is even, and `max x (s x) + 1` is odd. -/
theorem minmax_parity_int (x : ℤ) :
    ¬ Even (min x (Int.paritySwap x)) ∧ Even (min x (Int.paritySwap x) - 1) ∧
      Even (max x (Int.paritySwap x)) ∧ ¬ Even (max x (Int.paritySwap x) + 1) := by
  by_cases hx : Even x
  · rw [Int.paritySwap_apply_even hx, min_eq_right (by omega), max_eq_left (by omega),
      Int.even_sub_one, Int.even_sub_one, Int.even_add_one]
    exact ⟨not_not.mpr hx,
      by simpa [sub_sub] using (Int.even_sub.mpr (iff_of_true hx even_two)), hx, not_not.mpr hx⟩
  · rw [Int.paritySwap_apply_odd hx, min_eq_left (by omega), max_eq_right (by omega),
      Int.even_sub_one, Int.even_add_one]
    refine ⟨hx, hx, hx, fun h ↦ ?_⟩
    rw [show x + 1 + 1 = x + 2 by omega, Int.even_add] at h
    exact hx (h.mpr even_two)

/-- **Min/max parity properties on `ℕ`**: for every $1 \le x$, `min x (s x)` is odd, `min x (s
x) - 1` is even, `max x (s x)` is even, and `max x (s x) + 1` is odd. -/
theorem minmax_parity {x : ℕ} (hx : 1 ≤ x) :
    ¬ Even (min x (Nat.paritySwap x)) ∧ Even (min x (Nat.paritySwap x) - 1) ∧
      Even (max x (Nat.paritySwap x)) ∧ ¬ Even (max x (Nat.paritySwap x) + 1) :=
  ⟨Nat.not_even_min_paritySwap hx, Nat.even_min_paritySwap_sub_one hx,
    Nat.even_max_paritySwap hx, Nat.not_even_max_paritySwap_add_one hx⟩

/-- **Min/max parity properties on column entries**: for every entry $a_i$ of `T : BoundedSSYT
(2 * n) (YoungDiagram.vertical l)` with $1 \le i \le l$, the four parity properties hold for
`a_i` and `Nat.paritySwap a_i`. -/
theorem minmax_parity_entry {n l i : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hi1 : 1 ≤ i) (hil : i ≤ l) :
    let aᵢ := T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega)
    ¬ Even (min aᵢ (Nat.paritySwap aᵢ)) ∧ Even (min aᵢ (Nat.paritySwap aᵢ) - 1) ∧
      Even (max aᵢ (Nat.paritySwap aᵢ)) ∧ ¬ Even (max aᵢ (Nat.paritySwap aᵢ) + 1) :=
  minmax_parity (T.mem_colList_bounds _ (List.getElem_mem _)).1

/-- **Prefix stability of the removal subword**: if $1 \le i \le l$ and no entry $a_j$ with $i
\le j \le l$ belongs to `T.rem`, then `T.rem = remCol (T.colList.take (i - 1))`. -/
theorem prop_rem_one {n l i : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hi1 : 1 ≤ i) (hil : i ≤ l)
    (hnot : ∀ j : ℕ, i ≤ j → (hj : j ≤ l) →
      T.colList[j - 1]'(by rw [BoundedSSYT.length_colList]; omega) ∉ T.rem) :
    T.rem = remCol (T.colList.take (i - 1)) := by
  rw [BoundedSSYT.rem_def]
  refine remCol_eq_take_of_forall_not_mem (by rw [BoundedSSYT.length_colList]; omega) ?_
  intro j hj hj_len
  rw [BoundedSSYT.length_colList] at hj_len
  exact hnot (j + 1) (by omega) hj_len

/-- **Entrywise characterization of the removal subword**: entrywise characterization of $a_i
\in \mathrm{rem}(T)$ for $1 \le i \le l$. -/
theorem prop_rem_two {n l i : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hi1 : 1 ≤ i) (hil : i ≤ l) :
    T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega) ∈ T.rem ↔
      (¬ Even (T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega)) ∧
        ∃ hi_lt : i < l,
          T.colList[i]'(by rw [BoundedSSYT.length_colList]; omega) =
            T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega) + 1 ∧
          T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega) <
            2 * i - (remCol (T.colList.take (i - 1))).length) ∨
      (Even (T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega)) ∧ 1 < i ∧
        T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega) =
          T.colList[i - 2]'(by rw [BoundedSSYT.length_colList]; omega) + 1 ∧
        T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega) <
          2 * i - (remCol (T.colList.take (i - 2))).length - 1) := by
  have hi₀ : i - 1 < T.colList.length := by rw [BoundedSSYT.length_colList]; omega
  rw [BoundedSSYT.rem_def, getElem_mem_remCol_iff T.pairwise_lt_colList hi₀]
  simp only [Nat.sub_add_cancel hi1, T.length_colList]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ Or.inl ⟨h1, h2, h3, h4⟩)
      (fun ⟨h1, h2, h3, h4⟩ ↦ Or.inr ⟨h1, by omega, h3, h4⟩),
    fun h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ Or.inl ⟨h1, h2, h3, h4⟩)
      (fun ⟨h1, h2, h3, h4⟩ ↦ Or.inr ⟨h1, by omega, h3, h4⟩)⟩

/-- **Parity-swap symmetry and even length of the removal subword**: $a_i \in \mathrm{rem}(T)$
if and only if $s(a_i) \in \mathrm{rem}(T)$, and `T.rem.length` is even. -/
theorem prop_rem_three {n l i : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (hi1 : 1 ≤ i) (hil : i ≤ l) :
    (T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega) ∈ T.rem ↔
        Nat.paritySwap (T.colList[i - 1]'(by rw [BoundedSSYT.length_colList]; omega)) ∈ T.rem) ∧
      Even T.rem.length :=
  ⟨T.mem_rem_iff_paritySwap_mem _, T.even_length_rem⟩

/-- For `l ≤ 2 * n`, the initial interval `List.range' 1 l` is a strict bounded column of length
`l` in `{1, ..., 2n}`. -/
theorem isStrictBoundedColumn_range'_one {n l : ℕ} (hl : l ≤ 2 * n) :
    IsStrictBoundedColumn n l (List.range' 1 l) := by
  refine ⟨List.length_range', ?_, fun x hx ↦ ?_⟩
  · exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega
  · rw [List.mem_range'] at hx; omega

/-- **Removal and reduction of an even initial interval** (column-list form): for even `l`,
`remCol (List.range' 1 l) = List.range' 1 l` and `redCol (List.range' 1 l) = []`. -/
theorem empty0_one {l : ℕ} (hl : Even l) :
    remCol (List.range' 1 l) = List.range' 1 l ∧ redCol (List.range' 1 l) = [] :=
  ⟨remCol_range'_one_even hl, redCol_range'_one_even hl⟩

/-- **Removal and reduction of an even initial interval** (tableau form): for `l ≤ 2 * n` and
even `l`, the initial column tableau `(1, 2, ..., l)` has `T.rem = List.range' 1 l` and
`T.red.1.colList = []`. -/
theorem empty0_one_tableau {n l : ℕ} (hl_le : l ≤ 2 * n) (hl_even : Even l) :
    let T := ofColList (isStrictBoundedColumn_range'_one hl_le)
    T.rem = List.range' 1 l ∧ T.red.1.colList = [] :=
  ⟨by rw [BoundedSSYT.rem_def, colList_ofColList]; exact remCol_range'_one_even hl_even,
   by rw [BoundedSSYT.colList_red, colList_ofColList]; exact redCol_range'_one_even hl_even⟩

/-- **Removal and reduction of an odd initial interval** (column-list form): for odd `l`,
`remCol (List.range' 1 l) = remCol (List.range' 1 (l - 1)) = List.range' 1 (l - 1)` and
`redCol (List.range' 1 l) = [l]`. -/
theorem empty0_two {l : ℕ} (hl : ¬ Even l) :
    remCol (List.range' 1 l) = remCol (List.range' 1 (l - 1)) ∧
      remCol (List.range' 1 (l - 1)) = List.range' 1 (l - 1) ∧
      redCol (List.range' 1 l) = [l] := by
  have heven_prev : Even (l - 1) := by
    rcases Nat.even_or_odd l with h | ⟨m, hm⟩
    · exact absurd h hl
    · exact ⟨m, by omega⟩
  have h1 := remCol_range'_one_odd hl
  have h2 := remCol_range'_one_even heven_prev
  exact ⟨h1.trans h2.symm, h2, redCol_range'_one_odd hl⟩

/-- **Removal and reduction of an odd initial interval** (tableau form): for `l ≤ 2 * n` and odd
`l`, the initial column tableau `(1, 2, ..., l)` satisfies `T.rem = remCol (List.range' 1 (l
- 1)) = List.range' 1 (l - 1)` and `T.red.1.colList = [l]`. -/
theorem empty0_two_tableau {n l : ℕ} (hl_le : l ≤ 2 * n) (hl_odd : ¬ Even l) :
    let T := ofColList (isStrictBoundedColumn_range'_one hl_le)
    T.rem = remCol (List.range' 1 (l - 1)) ∧
      remCol (List.range' 1 (l - 1)) = List.range' 1 (l - 1) ∧
      T.red.1.colList = [l] :=
  ⟨by rw [BoundedSSYT.rem_def, colList_ofColList]; exact (empty0_two hl_odd).1,
   (empty0_two hl_odd).2.1,
   by rw [BoundedSSYT.colList_red, colList_ofColList]; exact (empty0_two hl_odd).2.2⟩

/-- **Full-removal characterization** (column-list form): `remCol a = a` if and only if
`a.length` is even and `a = List.range' 1 a.length`. -/
theorem empty0_three_col {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    remCol a = a ↔ Even a.length ∧ a = List.range' 1 a.length :=
  remCol_eq_self_iff ha hpos

/-- **Full-removal characterization** (tableau form): `T.rem = T.colList` if and only if `l` is
even and `T.colList = List.range' 1 l`. -/
theorem empty0_three {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.rem = T.colList ↔ Even l ∧ T.colList = List.range' 1 l := by
  rw [BoundedSSYT.rem_def,
    remCol_eq_self_iff T.pairwise_lt_colList (fun x hx ↦ (T.mem_colList_bounds x hx).1),
    T.length_colList]

/-- **Empty-reduction characterization** (column-list form): `redCol a = []` if and only if
`a.length` is even and `a = List.range' 1 a.length`. -/
theorem empty0_four_col {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    redCol a = [] ↔ Even a.length ∧ a = List.range' 1 a.length :=
  redCol_eq_nil_iff ha hpos

/-- **Empty-reduction characterization** (tableau form): `T.red.1.colList = []` if and only if
`l` is even and `T.colList = List.range' 1 l`. -/
theorem empty0_four {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.1.colList = [] ↔ Even l ∧ T.colList = List.range' 1 l :=
  T.red_colList_eq_nil_iff

/-- Concrete removal and reduction evaluation: `remCol [6, 7, 8, 9, 10, 11, 12] = [11, 12]` and
`redCol [6, 7, 8, 9, 10, 11, 12] = [6, 7, 8, 9, 10]`. -/
theorem example_L353 :
    remCol [6, 7, 8, 9, 10, 11, 12] = [11, 12] ∧
      redCol [6, 7, 8, 9, 10, 11, 12] = [6, 7, 8, 9, 10] := by
  simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff]

/-- Tableau form of the concrete `[6, 7, 8, 9, 10, 11, 12]` reduction in `BoundedSSYT 12
(YoungDiagram.vertical 7)`. -/
theorem example_L353_tableau :
    let T : BoundedSSYT (2 * 6) (YoungDiagram.vertical 7) :=
      ofColList (n := 6) (l := 7) (a := [6, 7, 8, 9, 10, 11, 12]) (by decide)
    T.rem = [11, 12] ∧ T.red.1.colList = [6, 7, 8, 9, 10] :=
  ⟨by rw [BoundedSSYT.rem_def, colList_ofColList]; exact example_L353.1,
   by rw [BoundedSSYT.colList_red, colList_ofColList]; exact example_L353.2⟩

/-- Concrete removal and reduction evaluation: `remCol [1, 2, 3, 4, 5] = [1, 2, 3, 4]` and
`redCol [1, 2, 3, 4, 5] = [5]`. -/
theorem example_L355 :
    remCol [1, 2, 3, 4, 5] = [1, 2, 3, 4] ∧ redCol [1, 2, 3, 4, 5] = [5] := by
  simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff]

/-- Tableau form of the concrete `[1, 2, 3, 4, 5]` reduction in `BoundedSSYT 10
(YoungDiagram.vertical 5)`. -/
theorem example_L355_tableau :
    let T : BoundedSSYT (2 * 5) (YoungDiagram.vertical 5) :=
      ofColList (n := 5) (l := 5) (a := [1, 2, 3, 4, 5]) (by decide)
    T.rem = [1, 2, 3, 4] ∧ T.red.1.colList = [5] :=
  ⟨by rw [BoundedSSYT.rem_def, colList_ofColList]; exact example_L355.1,
   by rw [BoundedSSYT.colList_red, colList_ofColList]; exact example_L355.2⟩

/-- **Symplecticness of the reduced tableau**: for any `T : BoundedSSYT (2 * n)
(YoungDiagram.vertical l)`, the reduced tableau `T.red.1` is symplectic (and
`T.red.1.colList` satisfies `IsSymplecticCol`). -/
theorem prop_redu_one {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.1.IsKingSymplectic ∧ IsSymplecticCol T.red.1.colList :=
  ⟨T.red.isSymplectic, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp T.red.isSymplectic⟩

/-- **Fixed-point characterization of reduction**: `T.red.1.colList = T.colList` if and only if
`T` is symplectic. -/
theorem prop_redu_two {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.1.colList = T.colList ↔ T.IsKingSymplectic :=
  T.red_colList_eq_iff

/-- **Injectivity and image bounds of Watanabe's reduction map**: Watanabe's reduction map
`BoundedSSYT.redSigma` is an injective assignment from `BoundedSSYT (2 * n)
(YoungDiagram.vertical l)` into the disjoint union of `SymplecticTableau n
(YoungDiagram.vertical t)` over `t ≤ min l (2 * n - l)` with `Even (l - t)`, mapping `T` to
`T.red` with entries `T.colList.filter (fun x ↦ decide (x ∉ T.rem))`. -/
theorem prop_redu_three {n l : ℕ} :
    Function.Injective (BoundedSSYT.redSigma (n := n) (l := l)) ∧
      ∀ T : BoundedSSYT (2 * n) (YoungDiagram.vertical l),
        T.redSigma.1.1 = l - T.rem.length ∧ T.redSigma.1.1 ≤ min l (2 * n - l) ∧
        Even (l - T.redSigma.1.1) ∧
        T.redSigma.2.1.colList = T.colList.filter (fun x ↦ decide (x ∉ T.rem)) :=
  ⟨redSigma_injective, fun T ↦ ⟨rfl, T.redSigma.1.2.1, T.redSigma.1.2.2,
    by rw [BoundedSSYT.redSigma_snd]; exact red_eq_filter_sdiff T⟩⟩

end Papers.arxiv_2606_24840
