module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Rui Rao, "On the $\ell$-th
   largest degree of an intersecting family", arXiv:2602.01692,
   https://arxiv.org/abs/2602.01692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Cascade
public import PaperLib.Combinatorics.SetFamily.LexInitialSegment
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Definitions, Element Degrees, and Shifting Foundations for Intersecting Families

This module develops the foundational definitions, order-independent degree statistics, coordinate
shifting reductions, Kruskal–Katona upper-shadow bounds, and $\ell$-shifted prefix-trace properties
for `arXiv:2602.01692` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_01692.binom`: integer-lower-index binomial coefficient $\binom{n}{r}$ for
  $n \in \mathbb{N}$ and $r \in \mathbb{Z}$, vanishing when $r < 0$.
- `Papers.arxiv_2602_01692.elemDegree`, `Papers.arxiv_2602_01692.degreeList`,
  `Papers.arxiv_2602_01692.nthLargestDegree`: element degree $d_i(\mathcal{F})$, descending
  sorted degree list, and order-independent $\ell$-th largest degree $d_\ell(\mathcal{F})$.
- `Papers.arxiv_2602_01692.shiftSet`, `Papers.arxiv_2602_01692.shiftFamily`,
  `Papers.arxiv_2602_01692.IsTCrossIntersecting`: elementary $(i, j)$-shifting $A_{ij}$,
  $\mathcal{F}_{ij}$, bridge to `Finset.coordShift`, and $t$-cross-intersecting families.
- `Papers.arxiv_2602_01692.colexInitSeg`, `Papers.arxiv_2602_01692.card_upShadow_gt_of_card_gt`:
  co-lexicographic initial segments $\mathcal{C}(k, m)$ and upper-shadow bounds on
  `Finset.upShadow` ($\partial^+$).
- `Papers.arxiv_2602_01692.IsLShifted`, `Papers.arxiv_2602_01692.prefixTrace`: $\ell$-shifted
  families and prefix trace families $\{A \cap [\ell] \mid A \in \mathcal{F}\}$.

## Source correspondence

From `main.tex` (`arXiv:2602.01692`):

-  (lines 84–99): `sized_coe_iff_subset_powersetCard`, `elemDegree`,
  `degreeList`, `nthLargestDegree`, and permutation/threshold characterizations.
-  (lines 206–216): `shiftSet`, `shiftFamily`, `shiftFamily_eq_coordShift`.
-  (line 232): `isTIntersecting_shiftFamily`, `intersecting_shiftFamily`.
-  (line 238): `IsTCrossIntersecting`,
  `isTCrossIntersecting_shiftFamily`.
- Lexicographic and co-lexicographic order characterizations (lines 251–261):
  `lexLt_iff_min_sdiff`, `colexLt_iff_max_sdiff`.
-  (line 270): `colexInitSeg`, `card_shadow_colexInitSeg_le`.
-  (line 293): `card_upShadow_gt_of_binom_lt`,
  `card_upShadow_gt_of_card_gt`, `counterexample_upShadow_succ` (using Mathlib `Finset.upShadow`
  $\partial^+$).
-  (line 337): `IsLShifted`, `exists_isLShifted_of_antitone`,
  `exists_isLShifted_intersecting_reduction`.
-  (line 358): `insert_erase_mem_of_isLShifted`.
-  (lines 376–410): `prefixTrace`, `prefixTrace_upward_closed`,
  `intersecting_prefixTrace`, `le_card_inter_add_of_disjoint_prefix`.

## Formalization notes

-  (`arXiv:2602.01692`, Section 2, lines 293–313): the statement omits
  the boundary hypothesis $k + 2 \le n$ (equivalently $n - k \ge 2$). When $n = k + 1$ for any
  $k \ge 1$, the full family $\mathcal{F} = \binom{[k+1]}{k}$ satisfies
  $|\mathcal{F}| = k + 1 > k = \binom{n-1}{k-1}$ while
  $|\overline{\partial}\mathcal{F}| = |\binom{[k+1]}{k+1}| = 1 = \binom{n-1}{k}$ (formalized in
  `counterexample_upShadow_succ`), because the unique $(n - k)$-element complement containing $n$ is
  the singleton $\{n\}$, whose shadow $\{\emptyset\}$ contains no set containing $n$. Adding
  $k + 2 \le n$ yields the sharp repaired statements `card_upShadow_gt_of_card_gt` and
  `card_upShadow_gt_of_binom_lt`; at the sole downstream application (, line 492), the ground
  set $[n] \setminus \{i\}$ has size $n - 1$ with $n > 2k$ and
  uniformity $m - 1$ with $m + 1 \le k$, so $(m - 1) + 2 \le n - 1$ holds automatically.
-/

public section

open Finset
open scoped FinsetFamily symmDiff

namespace Papers.arxiv_2602_01692

/-! ### 1. Integer-lower-index binomial coefficients -/

section Binom

/-- Integer-lower-index binomial coefficient $\binom{n}{r}$ for $n \in \mathbb{N}$ and
$r \in \mathbb{Z}$, equal to `n.choose r.toNat` when $0 \le r$ and $0$ when $r < 0$. -/
@[expose] def binom (n : ℕ) (r : ℤ) : ℕ :=
  if 0 ≤ r then n.choose r.toNat else 0

/-- Definitional unfolding of `binom`. -/
theorem binom_def (n : ℕ) (r : ℤ) :
    binom n r = if 0 ≤ r then n.choose r.toNat else 0 := rfl

@[simp]
theorem binom_natCast (n k : ℕ) : binom n (k : ℤ) = n.choose k := by
  rw [binom_def, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]

@[simp]
theorem binom_of_neg {n : ℕ} {r : ℤ} (hr : r < 0) : binom n r = 0 := by
  rw [binom_def, ite_eq_right (not_le.mpr hr)]

@[simp]
theorem binom_zero_right (n : ℕ) : binom n 0 = 1 := by
  simp [binom_def]

/-- Subtraction of natural numbers in the lower index agrees with `Nat.choose` when `b ≤ k`. -/
theorem binom_sub_nat_of_le {n k b : ℕ} (h : b ≤ k) :
    binom n ((k : ℤ) - (b : ℤ)) = n.choose (k - b) := by
  have hcast : ((k : ℤ) - (b : ℤ)) = ((k - b : ℕ) : ℤ) := (Int.ofNat_sub h).symm
  rw [hcast, binom_natCast]

/-- Subtraction of natural numbers in the lower index vanishes when `k < b`. -/
theorem binom_sub_nat_of_lt {n k b : ℕ} (h : k < b) :
    binom n ((k : ℤ) - (b : ℤ)) = 0 :=
  binom_of_neg (by omega)

/-- `binom n r` vanishes whenever `(n : ℤ) < r`. -/
theorem binom_eq_zero_of_lt {n : ℕ} {r : ℤ} (h : (n : ℤ) < r) : binom n r = 0 := by
  have hr : 0 ≤ r := by omega
  rw [binom_def, ite_eq_left hr]
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- Pascal's identity for `binom` across all integer lower indices `r : ℤ`. -/
theorem binom_succ_succ (n : ℕ) (r : ℤ) :
    binom (n + 1) r = binom n (r - 1) + binom n r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [binom_of_neg hr, binom_of_neg (by omega), binom_of_neg hr]
  · simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
    rw [hk, show ((k : ℤ) + 1 - 1) = (k : ℤ) by ring,
      show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      binom_natCast, binom_natCast, binom_natCast, Nat.choose_succ_succ]

end Binom

/-! ### 2. Element degrees and the $\ell$-th largest degree -/

section Degrees

/-- Equivalence between `Set.Sized k` on `(ℱ : Set (Finset (Fin n)))` and inclusion in
`Finset.univ.powersetCard k`. -/
theorem sized_coe_iff_subset_powersetCard {n k : ℕ} {ℱ : Finset (Finset (Fin n))} :
    (ℱ : Set (Finset (Fin n))).Sized k ↔ ℱ ⊆ univ.powersetCard k :=
  ⟨fun h _A hA ↦ mem_powersetCard_univ.mpr (h hA),
    fun h _A hA ↦ mem_powersetCard_univ.mp (h hA)⟩

/-- The degree $d_i(\mathcal{F})$ of an element $i \in [n]$ in a finite set family $\mathcal{F}$,
defined as $|\{A \in \mathcal{F} \mid i \in A\}|$. -/
@[expose] def elemDegree {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  #{A ∈ ℱ | i ∈ A}

/-- Definitional unfolding of `elemDegree`. -/
theorem elemDegree_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n) :
    elemDegree ℱ i = #{A ∈ ℱ | i ∈ A} := rfl

@[simp]
theorem elemDegree_empty {n : ℕ} (i : Fin n) :
    elemDegree (∅ : Finset (Finset (Fin n))) i = 0 := by
  simp [elemDegree_def]

/-- Bridge between `elemDegree` and `Finset.starAt` at the singleton `{i}`. -/
theorem elemDegree_eq_card_starAt {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n) :
    elemDegree ℱ i = #(ℱ.starAt {i}) := by
  rw [elemDegree_def]
  congr 1
  ext A
  simp

/-- Every element degree in `ℱ` is at most `#ℱ`. -/
theorem elemDegree_le_card {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n) :
    elemDegree ℱ i ≤ #ℱ :=
  card_filter_le _ _

/-- Monotonicity of `elemDegree` with respect to family inclusion. -/
theorem elemDegree_mono {n : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))} (h : ℱ₁ ⊆ ℱ₂) (i : Fin n) :
    elemDegree ℱ₁ i ≤ elemDegree ℱ₂ i :=
  card_le_card (filter_subset_filter _ h)

/-- Equivariance of `elemDegree` under ground-set permutations `σ : Equiv.Perm (Fin n)`. -/
theorem elemDegree_map_equiv {n : ℕ} (ℱ : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    elemDegree (ℱ.map σ.finsetCongr.toEmbedding) (σ i) = elemDegree ℱ i := by
  rw [elemDegree_def, elemDegree_def]
  refine card_nbij' (fun B ↦ σ.finsetCongr.symm B) (fun A ↦ σ.finsetCongr A) ?_ ?_ ?_ ?_
  · intro B hB
    rcases mem_filter.mp (mem_coe.mp hB) with ⟨hBmap, hiB⟩
    rcases mem_map.mp hBmap with ⟨A, hA, rfl⟩
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, mem_coe, mem_filter]
    exact ⟨hA, by simpa [Equiv.finsetCongr_apply] using hiB⟩
  · intro A hA
    rcases mem_filter.mp (mem_coe.mp hA) with ⟨hAℱ, hiA⟩
    simp only [mem_coe, mem_filter, mem_map, Equiv.toEmbedding_apply]
    exact ⟨⟨A, hAℱ, rfl⟩, by simpa [Equiv.finsetCongr_apply] using hiA⟩
  · intro B _; exact σ.finsetCongr.apply_symm_apply B
  · intro A _; exact σ.finsetCongr.symm_apply_apply A

/-- Evaluation of `elemDegree` on a permuted family at an arbitrary index `j : Fin n`. -/
theorem elemDegree_map_equiv_symm {n : ℕ} (ℱ : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (j : Fin n) :
    elemDegree (ℱ.map σ.finsetCongr.toEmbedding) j = elemDegree ℱ (σ.symm j) := by
  simpa using elemDegree_map_equiv ℱ σ (σ.symm j)

/-- Double-counting identity $\sum_{i \in [n]} d_i(\mathcal{F}) = k |\mathcal{F}|$ for a
`k`-uniform family $\mathcal{F}$. -/
theorem sum_elemDegree_of_sized {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) :
    ∑ i : Fin n, elemDegree ℱ i = k * #ℱ := by
  simp only [elemDegree_def, card_filter]
  rw [sum_comm]
  calc
    ∑ A ∈ ℱ, ∑ i : Fin n, (if i ∈ A then 1 else 0)
        = ∑ A ∈ ℱ, #A := by
          refine sum_congr rfl fun A _ ↦ ?_
          rw [← card_filter, filter_mem_eq_inter, univ_inter]
    _ = ∑ _A ∈ ℱ, k := sum_congr rfl fun A hA ↦ hsz hA
    _ = k * #ℱ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Descending-sorted list of the `n` element degrees of `ℱ`. -/
@[expose] def degreeList {n : ℕ} (ℱ : Finset (Finset (Fin n))) : List ℕ :=
  ((univ : Finset (Fin n)).val.map (elemDegree ℱ)).sort (· ≥ ·)

/-- Definitional unfolding of `degreeList`. -/
theorem degreeList_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    degreeList ℱ = ((univ : Finset (Fin n)).val.map (elemDegree ℱ)).sort (· ≥ ·) := rfl

/-- `degreeList ℱ` has length `n`. -/
@[simp]
theorem length_degreeList {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (degreeList ℱ).length = n := by
  simp [degreeList_def]

/-- `degreeList ℱ` is sorted in non-increasing order. -/
theorem pairwise_ge_degreeList {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (degreeList ℱ).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- Multiset equality between `degreeList ℱ` and the multiset of element degrees on `Fin n`. -/
@[simp]
theorem coe_degreeList {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ((degreeList ℱ : List ℕ) : Multiset ℕ) =
      (univ : Finset (Fin n)).val.map (elemDegree ℱ) :=
  Multiset.sort_eq _ _

/-- The intrinsic order-independent $\ell$-th largest degree $d_\ell(\mathcal{F})$ of $\mathcal{F}$
for $1 \le \ell \le n$ (and $0$ outside $[1, n]$). -/
@[expose] def nthLargestDegree {n : ℕ} (ℱ : Finset (Finset (Fin n))) (ℓ : ℕ) : ℕ :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ n then
    (degreeList ℱ)[ℓ - 1]'(by rw [length_degreeList]; omega)
  else 0

/-- Definitional unfolding of `nthLargestDegree`. -/
theorem nthLargestDegree_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (ℓ : ℕ) :
    nthLargestDegree ℱ ℓ =
      if h : 1 ≤ ℓ ∧ ℓ ≤ n then
        (degreeList ℱ)[ℓ - 1]'(by rw [length_degreeList]; omega)
      else 0 := rfl

/-- `nthLargestDegree ℱ ℓ` vanishes when `ℓ < 1`. -/
theorem nthLargestDegree_of_lt_one {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n))) (h : ℓ < 1) :
    nthLargestDegree ℱ ℓ = 0 := by
  rw [nthLargestDegree_def, dite_eq_right_iff]; omega

/-- `nthLargestDegree ℱ ℓ` vanishes when `n < ℓ`. -/
theorem nthLargestDegree_of_gt {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n))) (h : n < ℓ) :
    nthLargestDegree ℱ ℓ = 0 := by
  rw [nthLargestDegree_def, dite_eq_right_iff]; omega

private lemma degreeList_eq_replicate_zero_of_all_zero {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (h0 : ∀ i : Fin n, elemDegree ℱ i = 0) :
    degreeList ℱ = List.replicate n 0 := by
  have hm : ((degreeList ℱ : List ℕ) : Multiset ℕ) = Multiset.replicate n 0 := by
    rw [coe_degreeList]
    have hmap : (univ : Finset (Fin n)).val.map (elemDegree ℱ) =
        (univ : Finset (Fin n)).val.map (Function.const (Fin n) 0) :=
      Multiset.map_congr rfl fun i _ ↦ h0 i
    rw [hmap, Multiset.map_const, card_val, card_univ, Fintype.card_fin]
  exact List.eq_replicate_iff.mpr ⟨length_degreeList ℱ, fun x hx ↦ by
    have hx' : x ∈ ((degreeList ℱ : List ℕ) : Multiset ℕ) := hx
    rw [hm] at hx'
    exact Multiset.eq_of_mem_replicate hx'⟩

@[simp]
theorem nthLargestDegree_empty {n : ℕ} (ℓ : ℕ) :
    nthLargestDegree (∅ : Finset (Finset (Fin n))) ℓ = 0 := by
  rw [nthLargestDegree_def]
  split_ifs with h
  · simp [degreeList_eq_replicate_zero_of_all_zero elemDegree_empty]
  · rfl

/-- Antitonicity of `nthLargestDegree ℱ` across $1 \le \ell_1 \le \ell_2 \le n$. -/
theorem nthLargestDegree_anti {n ℓ₁ ℓ₂ : ℕ} (ℱ : Finset (Finset (Fin n)))
    (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ ≤ n) :
    nthLargestDegree ℱ ℓ₂ ≤ nthLargestDegree ℱ ℓ₁ := by
  rw [nthLargestDegree_def, nthLargestDegree_def]
  split_ifs with hcond₂ hcond₁ hcond₁
  · rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (pairwise_ge_degreeList ℱ) (ℓ₁ - 1) (ℓ₂ - 1)
        (by rw [length_degreeList]; omega) (by rw [length_degreeList]; omega) (by omega)
  · omega
  · omega
  · exact le_rfl

private lemma countP_gt_list_of_pairwise_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    {idx M : ℕ} (hidx : idx < L.length) :
    L[idx] ≤ M ↔ L.countP (fun x ↦ decide (M < x)) ≤ idx := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases idx with _ | idx
    · simp only [List.getElem_cons_zero, List.countP_cons, Nat.le_zero]
      constructor
      · intro haM
        have h1 : decide (M < a) = false := decide_eq_false (by omega)
        have h2 : tl.countP (fun x ↦ decide (M < x)) = 0 :=
          List.countP_eq_zero.mpr fun x hx ↦ by
            have hxa : x ≤ a := hpw.1 x hx
            simp; omega
        rw [h1, h2]; rfl
      · intro hc
        by_contra! hlt
        have h1 : decide (M < a) = true := decide_eq_true hlt
        rw [h1] at hc; simp at hc
    · simp only [List.getElem_cons_succ, List.countP_cons]
      have hidx' : idx < tl.length := by simpa using hidx
      rw [ih hpw.2 hidx']
      by_cases ha : M < a
      · rw [decide_eq_true ha]; simp
      · rw [decide_eq_false ha]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have h0 : tl.countP (fun x ↦ decide (M < x)) = 0 :=
          List.countP_eq_zero.mpr fun x hx ↦ by
            have hxa : x ≤ a := hpw.1 x hx
            simp; omega
        rw [h0]; omega

private lemma countP_degreeList_eq_card_filter {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (p : ℕ → Bool) :
    (degreeList ℱ).countP p = #{i : Fin n | p (elemDegree ℱ i) = true} := by
  have hm : Multiset.countP (fun x ↦ p x = true) ((degreeList ℱ : List ℕ) : Multiset ℕ) =
      Multiset.countP (fun x ↦ p x = true)
        ((univ : Finset (Fin n)).val.map (elemDegree ℱ)) := by
    rw [coe_degreeList]
  rw [Multiset.coe_countP] at hm
  have hlhs : List.countP p (degreeList ℱ) =
      List.countP (fun x ↦ decide (p x = true)) (degreeList ℱ) := by simp
  rw [hlhs, hm, Multiset.countP_map, card_def, filter_val]

/-- Upper-bound threshold characterization of `nthLargestDegree`: for $1 \le \ell \le n$,
$d_\ell(\mathcal{F}) \le M$ holds iff fewer than $\ell$ elements have degree strictly above $M$. -/
theorem nthLargestDegree_le_iff_card_filter_lt {n ℓ M : ℕ} {ℱ : Finset (Finset (Fin n))}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n) :
    nthLargestDegree ℱ ℓ ≤ M ↔ #{i : Fin n | M < elemDegree ℱ i} < ℓ := by
  rw [nthLargestDegree_def]
  split_ifs with hcond
  · rw [countP_gt_list_of_pairwise_ge (pairwise_ge_degreeList ℱ)
        (by rw [length_degreeList]; omega),
      countP_degreeList_eq_card_filter]
    simp only [decide_eq_true_eq]
    omega
  · omega

/-- Lower-bound threshold characterization of `nthLargestDegree`: for $1 \le \ell \le n$,
$M \le d_\ell(\mathcal{F})$ holds iff at least $\ell$ elements have degree at least $M$. -/
theorem le_nthLargestDegree_iff_le_card_filter {n ℓ M : ℕ} {ℱ : Finset (Finset (Fin n))}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n) :
    M ≤ nthLargestDegree ℱ ℓ ↔ ℓ ≤ #{i : Fin n | M ≤ elemDegree ℱ i} := by
  rcases M with _ | M
  · simp [h2]
  · rw [← not_lt, Nat.lt_succ_iff, nthLargestDegree_le_iff_card_filter_lt h1 h2, not_lt]
    simp only [Nat.lt_iff_add_one_le]

/-- Pigeonhole upper bound on `nthLargestDegree`: if a set `S` of indices with `n + 1 ≤ #S + ℓ`
satisfies `elemDegree ℱ i ≤ M` for all `i ∈ S`, then `nthLargestDegree ℱ ℓ ≤ M`. -/
theorem nthLargestDegree_le_of_card_le {n ℓ M : ℕ} {ℱ : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : n + 1 ≤ #S + ℓ) (hle : ∀ i ∈ S, elemDegree ℱ i ≤ M) :
    nthLargestDegree ℱ ℓ ≤ M := by
  by_cases hℓ : 1 ≤ ℓ ∧ ℓ ≤ n
  · rw [nthLargestDegree_le_iff_card_filter_lt hℓ.1 hℓ.2]
    set T : Finset (Fin n) := {i ∈ univ | M < elemDegree ℱ i}
    have hdisj : Disjoint T S := by
      rw [disjoint_left]
      intro i hi hiS
      exact (mem_filter.mp hi).2.not_ge (hle i hiS)
    have hcard : #(T ∪ S) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [card_union_of_disjoint hdisj] at hcard
    omega
  · rw [nthLargestDegree_def, dite_eq_right_iff.mpr fun h ↦ (hℓ h).elim]
    exact Nat.zero_le M

/-- Evaluation of `nthLargestDegree` when `elemDegree ℱ` is already antitone on `Fin n`. -/
theorem nthLargestDegree_eq_of_antitone {n ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hant : Antitone (elemDegree ℱ)) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n) :
    nthLargestDegree ℱ ℓ = elemDegree ℱ ⟨ℓ - 1, by omega⟩ := by
  apply le_antisymm
  · rw [nthLargestDegree_le_iff_card_filter_lt h1 h2]
    have hsub : ({i ∈ univ | elemDegree ℱ ⟨ℓ - 1, by omega⟩ < elemDegree ℱ i} : Finset (Fin n)) ⊆
        finInitialSegment n (ℓ - 1) := by
      intro i hi
      rw [mem_finInitialSegment]
      by_contra! hle
      have hge : (⟨ℓ - 1, by omega⟩ : Fin n) ≤ i := hle
      exact (mem_filter.mp hi).2.not_ge (hant hge)
    have hc := (card_le_card hsub).trans_eq (card_finInitialSegment_of_le (by omega))
    omega
  · rw [le_nthLargestDegree_iff_le_card_filter h1 h2]
    have hsub : finInitialSegment n ℓ ⊆
        ({i ∈ univ | elemDegree ℱ ⟨ℓ - 1, by omega⟩ ≤ elemDegree ℱ i} : Finset (Fin n)) := by
      intro i hi
      rw [mem_filter]
      refine ⟨mem_univ i, hant ?_⟩
      have hilt : i.val < ℓ := mem_finInitialSegment.mp hi
      exact Nat.le_sub_one_of_lt hilt
    exact (card_finInitialSegment_of_le h2).symm.trans_le (card_le_card hsub)

/-- Permutation invariance of `nthLargestDegree` under `σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem nthLargestDegree_map_equiv {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    nthLargestDegree (ℱ.map σ.finsetCongr.toEmbedding) ℓ = nthLargestDegree ℱ ℓ := by
  have heq : degreeList (ℱ.map σ.finsetCongr.toEmbedding) = degreeList ℱ := by
    rw [degreeList_def, degreeList_def]
    congr 1
    have hmap : (univ : Finset (Fin n)).val.map
        (elemDegree (ℱ.map σ.finsetCongr.toEmbedding)) =
        ((univ : Finset (Fin n)).val.map σ.symm).map (elemDegree ℱ) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ ↦ elemDegree_map_equiv_symm ℱ σ i
    rw [hmap]
    congr 1
    have huniv : (univ : Finset (Fin n)).map σ.symm.toEmbedding = univ := by
      ext x; simp
    exact congrArg Finset.val huniv
  rw [nthLargestDegree_def, nthLargestDegree_def]
  split_ifs with h <;> simp [heq]

/-- Every finite set family on `Fin n` can be relabelled by a permutation `σ : Equiv.Perm (Fin n)`
so that its element degrees are in non-increasing (`Antitone`) order. -/
theorem exists_perm_antitone_elemDegree {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (elemDegree (ℱ.map σ.finsetCongr.toEmbedding)) := by
  let r : Fin n → Fin n → Prop := fun i j ↦
    elemDegree ℱ j < elemDegree ℱ i ∨ (elemDegree ℱ i = elemDegree ℱ j ∧ i ≤ j)
  have htrans : IsTrans (Fin n) r := ⟨by
    intro a b c hab hbc
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1.symm ▸ hbc)
    · exact Or.inr ⟨hab1.trans hbc1, hab2.trans hbc2⟩⟩
  have hanti : Std.Antisymm r := ⟨by
    intro a b hab hba
    rcases hab with hab | ⟨_, hab2⟩ <;> rcases hba with hba | ⟨_, hba2⟩
    · omega
    · omega
    · omega
    · exact le_antisymm hab2 hba2⟩
  have htot : Std.Total r := ⟨by
    intro a b
    rcases lt_trichotomy (elemDegree ℱ a) (elemDegree ℱ b) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inl (Or.inl hgt)⟩
  let L : List (Fin n) := (univ : Finset (Fin n)).sort r
  have hlen : L.length = n := by
    rw [length_sort, card_univ, Fintype.card_fin]
  have hnodup : L.Nodup := (univ : Finset (Fin n)).sort_nodup r
  have hpw : L.Pairwise r := (univ : Finset (Fin n)).pairwise_sort r
  let τFun : Fin n → Fin n := fun idx ↦ L[idx.val]'(by rw [hlen]; exact idx.isLt)
  have hτ_inj : Function.Injective τFun := fun i j hij ↦
    Fin.ext ((hnodup.getElem_inj_iff).mp hij)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun ((Finite.injective_iff_bijective).mp hτ_inj)
  refine ⟨τ.symm, fun i j hij ↦ ?_⟩
  rw [elemDegree_map_equiv_symm, elemDegree_map_equiv_symm, Equiv.symm_symm]
  change elemDegree ℱ (τFun j) ≤ elemDegree ℱ (τFun i)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hrel : r (τFun i) (τFun j) := List.pairwise_iff_getElem.mp hpw i.val j.val
      (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hlt
    rcases hrel with h1 | ⟨h2, _⟩ <;> omega

/-- The `n`-th largest degree of `ℱ` on `Fin n` is at most every element degree `elemDegree ℱ i`. -/
theorem nthLargestDegree_self_le_elemDegree {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n) :
    nthLargestDegree ℱ n ≤ elemDegree ℱ i := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [nthLargestDegree_le_iff_card_filter_lt hn le_rfl]
  have hssub : ({j ∈ univ | elemDegree ℱ i < elemDegree ℱ j} : Finset (Fin n)) ⊂ univ :=
    (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨i, mem_univ i, fun hi ↦ lt_irrefl _ (mem_filter.mp hi).2⟩
  exact (card_lt_card hssub).trans_eq (by rw [card_univ, Fintype.card_fin])

/-- When `1 ≤ n`, some element `i : Fin n` attains `elemDegree ℱ i = nthLargestDegree ℱ n`. -/
theorem exists_elemDegree_eq_nthLargestDegree_self {n : ℕ} (hn : 1 ≤ n)
    (ℱ : Finset (Finset (Fin n))) :
    ∃ i : Fin n, elemDegree ℱ i = nthLargestDegree ℱ n := by
  rw [nthLargestDegree_def]
  split_ifs with hcond
  · have hmem : (degreeList ℱ)[n - 1]'(by rw [length_degreeList]; omega) ∈ degreeList ℱ :=
      List.getElem_mem _
    have hmem' : (degreeList ℱ)[n - 1]'(by rw [length_degreeList]; omega) ∈
        ((degreeList ℱ : List ℕ) : Multiset ℕ) := hmem
    rw [coe_degreeList, Multiset.mem_map] at hmem'
    obtain ⟨i, _, hi⟩ := hmem'
    exact ⟨i, hi⟩
  · omega

end Degrees

/-! ### 3. Coordinate shifting, cross-shifting, orders, and Kruskal–Katona bounds -/

section ShiftingAndKruskalKatona

/-- The elementary $(i, j)$-shift $A_{ij}$ of a set $A$ with respect to a family $\mathcal{F}$,
equal to `insert j (A.erase i)` when `i ∈ A`, `j ∉ A`, and `insert j (A.erase i) ∉ ℱ`, and `A`
otherwise. -/
@[expose] def shiftSet {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  if i ∈ A ∧ j ∉ A ∧ insert j (A.erase i) ∉ ℱ then insert j (A.erase i) else A

/-- Definitional unfolding of `shiftSet`. -/
theorem shiftSet_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) (A : Finset (Fin n)) :
    shiftSet ℱ i j A =
      if i ∈ A ∧ j ∉ A ∧ insert j (A.erase i) ∉ ℱ then insert j (A.erase i) else A := rfl

private lemma insert_erase_eq_union_sdiff {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    (A : Finset α) :
    insert j (A.erase i) = (A ∪ {j}) \ {i} := by
  ext x
  simp only [mem_insert, mem_erase, mem_sdiff, mem_union, mem_singleton]
  exact ⟨fun hx ↦ hx.elim (fun hxj ↦ ⟨Or.inr hxj, hxj ▸ hij.symm⟩)
      fun ⟨hxi, hxA⟩ ↦ ⟨Or.inl hxA, hxi⟩,
    fun ⟨hx, hxi⟩ ↦ hx.elim (fun hxA ↦ Or.inr ⟨hxi, hxA⟩) Or.inl⟩

/-- Set-theoretic $(A \cup \{j\}) \setminus \{i\}$ presentation of `shiftSet` when `i ≠ j`. -/
theorem shiftSet_eq_sdiff_union {n : ℕ} (ℱ : Finset (Finset (Fin n))) {i j : Fin n} (hij : i ≠ j)
    (A : Finset (Fin n)) :
    shiftSet ℱ i j A =
      if i ∈ A ∧ j ∉ A ∧ (A ∪ {j}) \ {i} ∉ ℱ then (A ∪ {j}) \ {i} else A := by
  rw [shiftSet_def, insert_erase_eq_union_sdiff hij]

/-- The $(i, j)$-shifted family $\mathcal{F}_{ij} = \{A_{ij} \mid A \in \mathcal{F}\}$. -/
@[expose] def shiftFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) :
    Finset (Finset (Fin n)) :=
  ℱ.image (shiftSet ℱ i j)

/-- Definitional unfolding of `shiftFamily`. -/
theorem shiftFamily_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) :
    shiftFamily ℱ i j = ℱ.image (shiftSet ℱ i j) := rfl

private lemma shiftSet_injOn {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) :
    Set.InjOn (shiftSet ℱ i j) (ℱ : Set (Finset (Fin n))) := by
  intro A₁ hA₁ A₂ hA₂ heq
  rw [mem_coe] at hA₁ hA₂
  rw [shiftSet_def, shiftSet_def] at heq
  split_ifs at heq with h₁ h₂ h₂
  · have inv₁ : insert i ((insert j (A₁.erase i)).erase j) = A₁ := by
      rw [erase_insert (mt mem_of_mem_erase h₁.2.1), insert_erase h₁.1]
    have inv₂ : insert i ((insert j (A₂.erase i)).erase j) = A₂ := by
      rw [erase_insert (mt mem_of_mem_erase h₂.2.1), insert_erase h₂.1]
    rw [← inv₁, ← inv₂, heq]
  · exact (h₁.2.2 (heq ▸ hA₂)).elim
  · exact (h₂.2.2 (heq.symm ▸ hA₁)).elim
  · exact heq

/-- Exact correspondence between `shiftFamily ℱ i j` (moving $i$ to $j$) and
`Finset.coordShift j i ℱ`. -/
theorem shiftFamily_eq_coordShift {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) :
    shiftFamily ℱ i j = coordShift j i ℱ := by
  ext B
  rw [shiftFamily_def, mem_image, mem_coordShift]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [shiftSet_def]
    split_ifs with h
    · have hij : i ≠ j := fun heq ↦ h.2.1 (heq ▸ h.1)
      refine Or.inr ⟨h.2.2, mem_insert_self _ _, by simp [hij], ?_⟩
      rwa [erase_insert (mt mem_of_mem_erase h.2.1), insert_erase h.1]
    · refine Or.inl ⟨hA, fun hj hi ↦ ?_⟩
      by_contra hnot
      exact h ⟨hi, hj, hnot⟩
  · rintro (⟨hB, hfix⟩ | ⟨hBnot, hjB, hiB, hins⟩)
    · refine ⟨B, hB, ?_⟩
      rw [shiftSet_def, ite_eq_right_iff]
      rintro ⟨hi, hj, hnot⟩
      exact (hnot (hfix hj hi)).elim
    · have hij : i ≠ j := fun heq ↦ hiB (heq ▸ hjB)
      refine ⟨insert i (B.erase j), hins, ?_⟩
      have hinv : insert j ((insert i (B.erase j)).erase i) = B := by
        rw [erase_insert (mt mem_of_mem_erase hiB), insert_erase hjB]
      have hcond : i ∈ insert i (B.erase j) ∧ j ∉ insert i (B.erase j) ∧
          insert j ((insert i (B.erase j)).erase i) ∉ ℱ :=
        ⟨mem_insert_self _ _, by simp [hij.symm], hinv.symm ▸ hBnot⟩
      rw [shiftSet_def, ite_eq_left hcond, hinv]

@[simp]
theorem card_shiftFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) :
    #(shiftFamily ℱ i j) = #ℱ := by
  rw [shiftFamily_eq_coordShift, card_coordShift]

private lemma elemDegree_shiftFamily_eq_card_filter {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (i j x : Fin n) :
    elemDegree (shiftFamily ℱ i j) x = #{A ∈ ℱ | x ∈ shiftSet ℱ i j A} := by
  rw [elemDegree_def, shiftFamily_def]
  have heq : {B ∈ ℱ.image (shiftSet ℱ i j) | x ∈ B} =
      ({A ∈ ℱ | x ∈ shiftSet ℱ i j A}).image (shiftSet ℱ i j) := by
    ext B
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hx⟩
      exact ⟨A, ⟨hA, hx⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hx⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, hx⟩
  rw [heq, card_image_of_injOn ((shiftSet_injOn ℱ i j).mono (coe_subset.mpr (filter_subset _ _)))]

/-- Elements `x` distinct from `i` and `j` keep the same degree under `shiftFamily ℱ i j`. -/
theorem elemDegree_shiftFamily_of_ne {n : ℕ} (ℱ : Finset (Finset (Fin n))) {i j x : Fin n}
    (hxi : x ≠ i) (hxj : x ≠ j) :
    elemDegree (shiftFamily ℱ i j) x = elemDegree ℱ x := by
  rw [elemDegree_shiftFamily_eq_card_filter, elemDegree_def]
  congr 1
  refine filter_congr fun A _ ↦ ?_
  rw [shiftSet_def]
  split_ifs with h
  · simp [hxi, hxj]
  · rfl

/-- Shifting from `i` to `j` does not decrease the degree of `j`. -/
theorem elemDegree_le_elemDegree_shiftFamily_right {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (i j : Fin n) :
    elemDegree ℱ j ≤ elemDegree (shiftFamily ℱ i j) j := by
  rw [elemDegree_def, elemDegree_shiftFamily_eq_card_filter]
  refine card_le_card fun A hA ↦ ?_
  rcases mem_filter.mp hA with ⟨hAℱ, hjA⟩
  refine mem_filter.mpr ⟨hAℱ, ?_⟩
  rw [shiftSet_def]
  split_ifs with h
  · exact mem_insert_self _ _
  · exact hjA

/-- Whenever `shiftFamily ℱ i j ≠ ℱ`, the degree of `j` strictly increases. -/
theorem elemDegree_lt_elemDegree_shiftFamily_right_of_ne {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} {i j : Fin n} (hne : shiftFamily ℱ i j ≠ ℱ) :
    elemDegree ℱ j < elemDegree (shiftFamily ℱ i j) j := by
  rw [elemDegree_def, elemDegree_shiftFamily_eq_card_filter]
  refine card_lt_card ((ssubset_iff_of_subset fun A hA ↦ ?_).mpr ?_)
  · rcases mem_filter.mp hA with ⟨hAℱ, hjA⟩
    refine mem_filter.mpr ⟨hAℱ, ?_⟩
    rw [shiftSet_def]
    split_ifs <;> simp [hjA]
  · have hex : ∃ A ∈ ℱ, shiftSet ℱ i j A ≠ A := by
      by_contra! hall
      apply hne
      rw [shiftFamily_def]
      ext B
      simp only [mem_image]
      exact ⟨fun ⟨A, hA, hAB⟩ ↦ by rwa [← hAB, hall A hA], fun hB ↦ ⟨B, hB, hall B hB⟩⟩
    obtain ⟨A₀, hA₀, hmov⟩ := hex
    have hcond : i ∈ A₀ ∧ j ∉ A₀ ∧ insert j (A₀.erase i) ∉ ℱ := by
      by_contra hnot
      exact hmov (by rw [shiftSet_def, ite_eq_right hnot])
    exact ⟨A₀, mem_filter.mpr ⟨hA₀, by rw [shiftSet_def, ite_eq_left hcond]; simp⟩,
      fun hm ↦ hcond.2.1 (mem_filter.mp hm).2⟩

/-- Shifting from `i` to `j` does not increase the degree of `i`. -/
theorem elemDegree_shiftFamily_left_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : Fin n) :
    elemDegree (shiftFamily ℱ i j) i ≤ elemDegree ℱ i := by
  rw [elemDegree_shiftFamily_eq_card_filter, elemDegree_def]
  refine card_le_card fun A hA ↦ ?_
  rcases mem_filter.mp hA with ⟨hAℱ, hi_sh⟩
  refine mem_filter.mpr ⟨hAℱ, ?_⟩
  rw [shiftSet_def] at hi_sh
  split_ifs at hi_sh with h
  · exact h.1
  · exact hi_sh

/-- Preservation of `Set.IsTIntersecting t` under `shiftFamily ℱ i j` (`i ≠ j`). -/
theorem isTIntersecting_shiftFamily {n t : ℕ} {ℱ : Finset (Finset (Fin n))} {i j : Fin n}
    (hij : i ≠ j) (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    ((shiftFamily ℱ i j : Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsTIntersecting t := by
  rw [shiftFamily_eq_coordShift]
  exact hℱ.coordShift hij.symm

/-- Preservation of `Set.Intersecting` under `shiftFamily ℱ i j` (`i ≠ j`). -/
theorem intersecting_shiftFamily {n : ℕ} {ℱ : Finset (Finset (Fin n))} {i j : Fin n}
    (hij : i ≠ j) (hℱ : (ℱ : Set (Finset (Fin n))).Intersecting) :
    ((shiftFamily ℱ i j : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting := by
  rw [shiftFamily_eq_coordShift]
  exact hℱ.coordShift hij.symm

/-- Two families `ℱ₁` and `ℱ₂` of finite sets are *$t$-cross-intersecting* if `t ≤ #(A ∩ B)` for
all `A ∈ ℱ₁` and `B ∈ ℱ₂`. -/
@[expose]
def IsTCrossIntersecting {α : Type*} [DecidableEq α] (t : ℕ) (ℱ₁ ℱ₂ : Set (Finset α)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℱ₁ → ∀ ⦃B⦄, B ∈ ℱ₂ → t ≤ #(A ∩ B)

/-- Definitional unfolding of `IsTCrossIntersecting`. -/
theorem isTCrossIntersecting_def {α : Type*} [DecidableEq α] (t : ℕ) (ℱ₁ ℱ₂ : Set (Finset α)) :
    IsTCrossIntersecting t ℱ₁ ℱ₂ = (∀ ⦃A⦄, A ∈ ℱ₁ → ∀ ⦃B⦄, B ∈ ℱ₂ → t ≤ #(A ∩ B)) := rfl

@[simp, grind =]
theorem isTCrossIntersecting_iff {α : Type*} [DecidableEq α] {t : ℕ} {ℱ₁ ℱ₂ : Set (Finset α)} :
    IsTCrossIntersecting t ℱ₁ ℱ₂ ↔ ∀ ⦃A⦄, A ∈ ℱ₁ → ∀ ⦃B⦄, B ∈ ℱ₂ → t ≤ #(A ∩ B) := Iff.rfl

/-- `1`-cross-intersection coincides with `Set.CrossIntersecting`. -/
theorem isTCrossIntersecting_one_iff_crossIntersecting {α : Type*} [DecidableEq α]
    {ℱ₁ ℱ₂ : Set (Finset α)} :
    IsTCrossIntersecting 1 ℱ₁ ℱ₂ ↔ Set.CrossIntersecting ℱ₁ ℱ₂ :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    Nat.one_le_iff_ne_zero.trans (card_ne_zero.trans not_disjoint_iff_nonempty_inter.symm)

/-- Simultaneous $(i, j)$-shifting (`i ≠ j`) preserves `IsTCrossIntersecting t`. -/
theorem isTCrossIntersecting_shiftFamily {n t : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    {i j : Fin n} (hij : i ≠ j)
    (h : IsTCrossIntersecting t (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n)))) :
    IsTCrossIntersecting t ((shiftFamily ℱ₁ i j : Finset (Finset (Fin n))) : Set (Finset (Fin n)))
      ((shiftFamily ℱ₂ i j : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  rw [shiftFamily_eq_coordShift, shiftFamily_eq_coordShift]
  exact fun _A' hA' _B' hB' ↦ le_card_inter_of_mem_coordShift hij.symm h hA' hB'

/-- Set-difference minimum characterization of lexicographic order on distinct `k`-subsets of
`Fin n`: $A <_L B \iff \min(A \setminus B) < \min(B \setminus A)$. -/
theorem lexLt_iff_min_sdiff {n k : ℕ} {A B : Finset (Fin n)} (hA : #A = k) (hB : #B = k)
    (hne : A ≠ B) :
    lexLt A B ↔
      (A \ B).min' (sdiff_nonempty.mpr fun hsub ↦
          hne (eq_of_subset_of_card_le hsub (hA.trans hB.symm).ge)) <
        (B \ A).min' (sdiff_nonempty.mpr fun hsub ↦
          hne.symm (eq_of_subset_of_card_le hsub (hA.trans hB.symm).le)) :=
  lexLt_iff_min'_sdiff (hA.trans hB.symm) hne

/-- Set-difference maximum characterization of co-lexicographic order on distinct `k`-subsets of
`Fin n`: $A <_C B \iff \max(A \setminus B) < \max(B \setminus A)$. -/
theorem colexLt_iff_max_sdiff {n k : ℕ} {A B : Finset (Fin n)} (hA : #A = k) (hB : #B = k)
    (hne : A ≠ B) :
    toColex A < toColex B ↔
      (A \ B).max' (sdiff_nonempty.mpr fun hsub ↦
          hne (eq_of_subset_of_card_le hsub (hA.trans hB.symm).ge)) <
        (B \ A).max' (sdiff_nonempty.mpr fun hsub ↦
          hne.symm (eq_of_subset_of_card_le hsub (hA.trans hB.symm).le)) := by
  have hAB : (A \ B).Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hne (eq_of_subset_of_card_le hsub (hA.trans hB.symm).ge)
  have hBA : (B \ A).Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hne.symm (eq_of_subset_of_card_le hsub (hA.trans hB.symm).le)
  have hsymm : (A ∆ B).Nonempty := symmDiff_nonempty.mpr hne
  rw [Colex.toColex_lt_toColex_iff_max'_mem]
  set x := (A \ B).max' hAB
  set y := (B \ A).max' hBA
  have hx : x ∈ A \ B := max'_mem (A \ B) hAB
  have hy : y ∈ B \ A := max'_mem (B \ A) hBA
  have hxy_ne : x ≠ y := fun h ↦ (mem_sdiff.mp hx).2 (h ▸ (mem_sdiff.mp hy).1)
  constructor
  · rintro ⟨_, hmB⟩
    set m := (A ∆ B).max' hsymm
    have hmBA : m ∈ B \ A := by
      rcases mem_symmDiff.mp (max'_mem (A ∆ B) hsymm) with h1 | h2
      · exact (h1.2 hmB).elim
      · exact mem_sdiff.mpr h2
    have hxm : x ≤ m := le_max' (A ∆ B) x (symmDiff_subset_sdiff hx)
    have hym : y ≤ m := le_max' (A ∆ B) y (symmDiff_subset_sdiff' hy)
    have hmy : m ≤ y := le_max' (B \ A) m hmBA
    exact (le_antisymm hym hmy ▸ hxm).lt_of_ne hxy_ne
  · intro hlt
    refine ⟨hne, ?_⟩
    have hmax_eq : (A ∆ B).max' hsymm = y :=
      le_antisymm
        (max'_le (A ∆ B) hsymm y fun z hz ↦ (mem_symmDiff.mp hz).elim
          (fun hz1 ↦ (le_max' (A \ B) z (mem_sdiff.mpr hz1)).trans hlt.le)
          (fun hz2 ↦ le_max' (B \ A) z (mem_sdiff.mpr hz2)))
        (le_max' (A ∆ B) y (symmDiff_subset_sdiff' hy))
    exact hmax_eq ▸ (mem_sdiff.mp hy).1

/-- The co-lexicographic initial segment $\mathcal{C}(k, m)$ consisting of the first $m$
$k$-element subsets of `Fin n` in the co-lexicographic order, aliasing `Finset.colexInitSegCard`. -/
public abbrev colexInitSeg (n k m : ℕ) : Finset (Finset (Fin n)) :=
  colexInitSegCard n k m

/-- Definitional unfolding of `colexInitSeg`. -/
theorem colexInitSeg_def (n k m : ℕ) :
    colexInitSeg n k m =
      ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        #{B ∈ (univ : Finset (Fin n)).powersetCard k | toColex B < toColex A} < m :=
  colexInitSegCard_def n k m

/-- Membership characterization of `colexInitSeg`. -/
theorem mem_colexInitSeg {n k m : ℕ} {A : Finset (Fin n)} :
    A ∈ colexInitSeg n k m ↔
      #A = k ∧ #{B ∈ (univ : Finset (Fin n)).powersetCard k | toColex B < toColex A} < m :=
  mem_colexInitSegCard

/-- Every `colexInitSeg n k m` is `k`-uniform (`Set.Sized k`). -/
theorem sized_colexInitSeg (n k m : ℕ) :
    ((colexInitSeg n k m : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k :=
  sized_colexInitSegCard n k m

/-- Every `colexInitSeg n k m` is an initial segment in `Finset.Colex`. -/
theorem isInitSeg_colexInitSeg (n k m : ℕ) : Colex.IsInitSeg (colexInitSeg n k m) k :=
  isInitSeg_colexInitSegCard n k m

/-- When `m ≤ n.choose k`, `#(colexInitSeg n k m) = m`. -/
theorem card_colexInitSeg {n k m : ℕ} (hm : m ≤ n.choose k) :
    #(colexInitSeg n k m) = m :=
  card_colexInitSegCard hm

/-- **Kruskal–Katona Shadow Theorem**: for any `k`-uniform family `ℱ` on `Fin n` with `#ℱ = m`,
`#(∂ (colexInitSeg n k m)) ≤ #(∂ ℱ)`. -/
theorem card_shadow_colexInitSeg_le {n k m : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hm : #ℱ = m) :
    #(∂ (colexInitSeg n k m)) ≤ #(∂ ℱ) := by
  have hm_le : m ≤ n.choose k := by simpa [← hm, Fintype.card_fin] using hℱ.card_le
  exact kruskal_katona hℱ (by rw [card_colexInitSeg hm_le, hm]) (isInitSeg_colexInitSeg n k m)

/-- **Upper-Shadow Kruskal–Katona Corollary** with integer-lower-index `binom`: if `k + 2 ≤ n`,
`ℱ` is `k`-uniform on `Fin n`, and `binom (n - 1) ((k : ℤ) - 1) < #ℱ`, then
`(n - 1).choose k < #(∂⁺ ℱ)`. -/
theorem card_upShadow_gt_of_binom_lt {n k : ℕ} (hkn : k + 2 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hcard : binom (n - 1) ((k : ℤ) - 1) < #ℱ) :
    (n - 1).choose k < #(∂⁺ ℱ) := by
  rw [← card_compls (∂⁺ ℱ), ← Finset.shadow_compls]
  rcases k with _ | k
  · obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < #ℱ)
    have hB0 : B = ∅ := card_eq_zero.mp (hℱ hB)
    subst hB0
    have hsub : (univ : Finset (Fin n)).powersetCard (n - 1) ⊆ ∂ ℱᶜˢ := by
      intro E hE
      have hEk : #E = n - 1 := mem_powersetCard_univ.mp hE
      have hEn : #(univ \ E) = 1 := by
        rw [card_sdiff_of_subset (subset_univ E), card_univ, Fintype.card_fin, hEk]; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hEn
      have hx_not : x ∉ E := by
        have hmem : x ∈ univ \ E := hx ▸ mem_singleton_self x
        exact (mem_sdiff.mp hmem).2
      have hins : insert x E = univ := by
        ext y
        simp only [mem_insert, mem_univ, iff_true]
        by_cases hy : y ∈ E
        · exact Or.inr hy
        · have hy' : y ∈ univ \ E := mem_sdiff.mpr ⟨mem_univ y, hy⟩
          rw [hx, mem_singleton] at hy'
          exact Or.inl hy'
      exact mem_shadow_iff_insert_mem.mpr ⟨x, hx_not, hins ▸ mem_compls.mpr (by simpa using hB)⟩
    have hc : n.choose (n - 1) ≤ #(∂ ℱᶜˢ) := by
      simpa [Fintype.card_fin] using card_le_card hsub
    have hchoose : n.choose (n - 1) = n := by
      rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
    rw [Nat.choose_zero_right]
    omega
  · simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, binom_natCast] at hcard
    have hsymm : (n - 1).choose k = (n - 1).choose (n - (k + 1)) :=
      Nat.choose_symm_of_eq_add (by omega)
    set r := n - (k + 1)
    have hr2 : 2 ≤ r := by omega
    have hℱc_sz : (ℱᶜˢ : Set (Finset (Fin n))).Sized r := by
      simpa [r, Fintype.card_fin] using hℱ.compls
    have hm_le : (n - 1).choose r + 1 ≤ #ℱᶜˢ := by
      rw [card_compls, ← hsymm]; omega
    obtain ⟨𝒜, h𝒜sub, h𝒜card⟩ := exists_subset_card_eq hm_le
    have hkk : #(∂ (colexInitSeg n r ((n - 1).choose r + 1))) ≤ #(∂ ℱᶜˢ) :=
      (card_shadow_colexInitSeg_le (hℱc_sz.mono (coe_subset.mpr h𝒜sub)) h𝒜card).trans
        (card_le_card (shadow_mono h𝒜sub))
    set P := finInitialSegment n (n - 1)
    have hP_card : #P = n - 1 := card_finInitialSegment_of_le (by omega)
    set 𝒞 := colexInitSeg n r ((n - 1).choose r + 1)
    set 𝒮₀ := P.powersetCard r
    have h𝒮₀_card : #𝒮₀ = (n - 1).choose r := by rw [card_powersetCard, hP_card]
    have h𝒮₀_init : Colex.IsInitSeg 𝒮₀ r := by
      refine ⟨Set.sized_powersetCard P r, fun A B hA ⟨hlt, hBr⟩ ↦ ?_⟩
      rw [mem_powersetCard] at hA ⊢
      refine ⟨fun x hxB ↦ ?_, hBr⟩
      rw [mem_finInitialSegment]
      have hmax : ∀ y ∈ A, y < (⟨n - 1, by omega⟩ : Fin n) := fun y hy ↦
        mem_finInitialSegment.mp (hA.1 hy)
      exact Colex.forall_lt_mono hlt.le hmax x hxB
    have h𝒞_card : #𝒞 = (n - 1).choose r + 1 := by
      refine card_colexInitSeg ?_
      have := hℱc_sz.card_le
      rw [Fintype.card_fin] at this
      omega
    have h𝒮₀_sub : 𝒮₀ ⊆ 𝒞 := by
      rcases h𝒮₀_init.total (isInitSeg_colexInitSeg n r ((n - 1).choose r + 1)) with h1 | h2
      · exact h1
      · exfalso
        have hc_le := card_le_card h2
        rw [h𝒞_card, h𝒮₀_card] at hc_le
        omega
    have hdiff_ne : (𝒞 \ 𝒮₀).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset h𝒮₀_sub]
      omega
    obtain ⟨D₀, hD₀⟩ := hdiff_ne
    rcases mem_sdiff.mp hD₀ with ⟨hD₀𝒞, hD₀not⟩
    have hD₀r : #D₀ = r := sized_colexInitSeg n r _ hD₀𝒞
    have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ D₀ := by
      by_contra hnot
      apply hD₀not
      refine mem_powersetCard.mpr ⟨fun x hx ↦ mem_finInitialSegment.mpr ?_, hD₀r⟩
      have hne : x ≠ ⟨n - 1, by omega⟩ := fun h ↦ hnot (h ▸ hx)
      have := x.isLt
      have : x.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hD₀_er : (D₀.erase ⟨n - 1, by omega⟩).Nonempty := by
      rw [← card_pos, card_erase_of_mem hlast_mem, hD₀r]; omega
    obtain ⟨y, hy⟩ := hD₀_er
    have hy_ne : y ≠ ⟨n - 1, by omega⟩ := (mem_erase.mp hy).1
    have hy_mem : y ∈ D₀ := (mem_erase.mp hy).2
    have hE₀_shad : D₀.erase y ∈ ∂ 𝒞 := erase_mem_shadow hD₀𝒞 hy_mem
    have hlast_E₀ : (⟨n - 1, by omega⟩ : Fin n) ∈ D₀.erase y :=
      mem_erase.mpr ⟨hy_ne.symm, hlast_mem⟩
    set 𝒯₀ := P.powersetCard (r - 1)
    have h𝒯₀_sub : 𝒯₀ ⊆ ∂ 𝒞 := by
      intro E hE
      rw [mem_powersetCard] at hE
      have hPE : #(P \ E) = k + 1 := by
        rw [card_sdiff_of_subset hE.1, hP_card, hE.2]; omega
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #(P \ E))
      rcases mem_sdiff.mp hz with ⟨hzP, hzE⟩
      have hins : insert z E ∈ 𝒮₀ := mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hzP, hE.1⟩, by rw [card_insert_of_notMem hzE, hE.2]; omega⟩
      exact mem_shadow_iff_insert_mem.mpr ⟨z, hzE, h𝒮₀_sub hins⟩
    have hE₀_not : D₀.erase y ∉ 𝒯₀ := fun hm ↦ by
      have hlt := mem_finInitialSegment.mp ((mem_powersetCard.mp hm).1 hlast_E₀)
      exact lt_irrefl (n - 1) hlt
    have hins_sub : insert (D₀.erase y) 𝒯₀ ⊆ ∂ 𝒞 :=
      insert_subset_iff.mpr ⟨hE₀_shad, h𝒯₀_sub⟩
    have hcard_ins : #(insert (D₀.erase y) 𝒯₀) = (n - 1).choose (k + 1) + 1 := by
      rw [card_insert_of_notMem hE₀_not, card_powersetCard, hP_card]
      congr 1
      exact Nat.choose_symm_of_eq_add (by omega)
    have hle : #(insert (D₀.erase y) 𝒯₀) ≤ #(∂ ℱᶜˢ) := (card_le_card hins_sub).trans hkk
    omega

/-- **Upper-Shadow Kruskal–Katona Corollary** (repaired with $k + 2 \le n$): if `k + 2 ≤ n`, `ℱ` is
`k`-uniform on `Fin n`, and `(n - 1).choose (k - 1) < #ℱ`, then `(n - 1).choose k < #(∂⁺ ℱ)`. -/
theorem card_upShadow_gt_of_card_gt {n k : ℕ} (hkn : k + 2 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hcard : (n - 1).choose (k - 1) < #ℱ) :
    (n - 1).choose k < #(∂⁺ ℱ) := by
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · exfalso
      have hle : #ℱ ≤ n.choose 0 := by simpa [Fintype.card_fin] using hℱ.card_le
      simp at hcard hle
      omega
    · omega
  have hsub1 : (k : ℤ) - 1 = (k : ℤ) - ((1 : ℕ) : ℤ) := rfl
  exact card_upShadow_gt_of_binom_lt hkn hℱ (by rwa [hsub1, binom_sub_nat_of_le hk1])

/-- Boundary counterexample to the literal $n = k + 1$ case of the upper-shadow corollary: for
every $k \ge 1$, the full $k$-uniform family $\mathcal{F} = \binom{[k+1]}{k}$ on `Fin (k + 1)`
satisfies `(k + 1 - 1).choose (k - 1) < #ℱ` while `#(∂⁺ ℱ) = (k + 1 - 1).choose k = 1`. -/
theorem counterexample_upShadow_succ {k : ℕ} (hk : 1 ≤ k) :
    let ℱ : Finset (Finset (Fin (k + 1))) := (univ : Finset (Fin (k + 1))).powersetCard k
    (ℱ : Set (Finset (Fin (k + 1)))).Sized k ∧
      (k + 1 - 1).choose (k - 1) < #ℱ ∧
      #(∂⁺ ℱ) = (k + 1 - 1).choose k := by
  intro ℱ
  refine ⟨Set.sized_powersetCard _ _, ?_, ?_⟩
  · have hc1 : #ℱ = k + 1 := by
      rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_succ_self_right]
    have hc2 : (k + 1 - 1).choose (k - 1) = k := by
      rcases k with _ | k
      · omega
      · simp [Nat.choose_succ_self_right]
    omega
  · have heq : ∂⁺ ℱ = {univ} := by
      ext A
      simp only [mem_upShadow_iff, mem_singleton]
      constructor
      · rintro ⟨B, hB, x, hx, rfl⟩
        have hcardA : #(insert x B) = k + 1 := by
          rw [card_insert_of_notMem hx, mem_powersetCard_univ.mp hB]
        exact eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcardA)
      · rintro rfl
        have h0 : (0 : Fin (k + 1)) ∈ (univ : Finset (Fin (k + 1))) := mem_univ 0
        refine ⟨univ.erase 0, mem_powersetCard_univ.mpr ?_, 0, notMem_erase 0 univ,
          insert_erase h0⟩
        rw [card_erase_of_mem h0, card_univ, Fintype.card_fin]; omega
    rw [heq, card_singleton, Nat.add_sub_cancel, Nat.choose_self]

end ShiftingAndKruskalKatona

/-! ### 4. $\ell$-shifted families and prefix traces -/

section LShiftedAndPrefixTrace

/-- A family $\mathcal{F}$ on `Fin n` is *$\ell$-shifted* if $\mathcal{F}_{ij} = \mathcal{F}$ for
every $i \notin [\ell]$ and $j \in [\ell]$. -/
@[expose] def IsLShifted {n : ℕ} (ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ∉ finInitialSegment n ℓ → j ∈ finInitialSegment n ℓ →
    shiftFamily ℱ i j = ℱ

/-- Definitional unfolding of `IsLShifted`. -/
theorem isLShifted_def {n : ℕ} (ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsLShifted ℓ ℱ =
      (∀ ⦃i j : Fin n⦄, i ∉ finInitialSegment n ℓ → j ∈ finInitialSegment n ℓ →
        shiftFamily ℱ i j = ℱ) := rfl

@[simp, grind =]
theorem isLShifted_iff {n ℓ : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsLShifted ℓ ℱ ↔
      ∀ ⦃i j : Fin n⦄, i ∉ finInitialSegment n ℓ → j ∈ finInitialSegment n ℓ →
        shiftFamily ℱ i j = ℱ := Iff.rfl

private lemma elemDegree_le_shiftFamily_of_mem_prefix {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n)))
    {i₀ j₀ x : Fin n} (hi₀ : i₀ ∉ finInitialSegment n ℓ) (hx : x ∈ finInitialSegment n ℓ) :
    elemDegree ℱ x ≤ elemDegree (shiftFamily ℱ i₀ j₀) x := by
  have hxi₀ : x ≠ i₀ := fun h ↦ hi₀ (h ▸ hx)
  by_cases hxj₀ : x = j₀
  · subst hxj₀; exact elemDegree_le_elemDegree_shiftFamily_right ℱ i₀ x
  · exact (elemDegree_shiftFamily_of_ne ℱ hxi₀ hxj₀).symm.le

private lemma elemDegree_shiftFamily_le_of_notMem_prefix {n ℓ : ℕ}
    (ℱ : Finset (Finset (Fin n))) {i₀ j₀ y : Fin n} (hj₀ : j₀ ∈ finInitialSegment n ℓ)
    (hy : y ∉ finInitialSegment n ℓ) :
    elemDegree (shiftFamily ℱ i₀ j₀) y ≤ elemDegree ℱ y := by
  have hyj₀ : y ≠ j₀ := fun h ↦ hy (h ▸ hj₀)
  by_cases hyi₀ : y = i₀
  · subst hyi₀; exact elemDegree_shiftFamily_left_le ℱ y j₀
  · exact (elemDegree_shiftFamily_of_ne ℱ hyi₀ hyj₀).le

/-- **Shifted Family Reduction** (ordered degrees): from a `k`-uniform `t`-intersecting family
`ℱ` with antitone degrees, iterated $(i, j)$-shifting produces an `ℓ`-shifted `k`-uniform
`t`-intersecting family `ℱ'` of the same cardinality that does not decrease degrees on
`finInitialSegment n ℓ`, keeps `finInitialSegment n ℓ` as the `ℓ` largest-degree elements, and
satisfies `nthLargestDegree ℱ ℓ ≤ nthLargestDegree ℱ' ℓ`. -/
theorem exists_isLShifted_of_antitone {n k t ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (ht : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (hant : Antitone (elemDegree ℱ)) :
    ∃ ℱ' : Finset (Finset (Fin n)),
      IsLShifted ℓ ℱ' ∧
        (ℱ' : Set (Finset (Fin n))).Sized k ∧
        (ℱ' : Set (Finset (Fin n))).IsTIntersecting t ∧
        #ℱ' = #ℱ ∧
        (∀ i ∈ finInitialSegment n ℓ, elemDegree ℱ i ≤ elemDegree ℱ' i) ∧
        (∀ i ∈ finInitialSegment n ℓ, ∀ j ∉ finInitialSegment n ℓ,
          elemDegree ℱ' j ≤ elemDegree ℱ' i) ∧
        nthLargestDegree ℱ ℓ ≤ nthLargestDegree ℱ' ℓ := by
  have hsep₀ : ∀ i ∈ finInitialSegment n ℓ, ∀ j ∉ finInitialSegment n ℓ,
      elemDegree ℱ j ≤ elemDegree ℱ i := by
    intro i hi j hj
    rw [mem_finInitialSegment] at hi hj
    exact hant (by omega : i ≤ j)
  suffices hiter : ∀ (w : ℕ) (𝒜 : Finset (Finset (Fin n))),
      familyCoordSum 𝒜 = w →
      (𝒜 : Set (Finset (Fin n))).Sized k →
      (𝒜 : Set (Finset (Fin n))).IsTIntersecting t →
      (∀ i ∈ finInitialSegment n ℓ, ∀ j ∉ finInitialSegment n ℓ,
        elemDegree 𝒜 j ≤ elemDegree 𝒜 i) →
      ∃ ℱ' : Finset (Finset (Fin n)),
        IsLShifted ℓ ℱ' ∧
          (ℱ' : Set (Finset (Fin n))).Sized k ∧
          (ℱ' : Set (Finset (Fin n))).IsTIntersecting t ∧
          #ℱ' = #𝒜 ∧
          (∀ i ∈ finInitialSegment n ℓ, elemDegree 𝒜 i ≤ elemDegree ℱ' i) ∧
          (∀ i ∈ finInitialSegment n ℓ, ∀ j ∉ finInitialSegment n ℓ,
            elemDegree ℱ' j ≤ elemDegree ℱ' i) by
    obtain ⟨ℱ', hsh, hsz', ht', hcard, hdeg, hsep⟩ :=
      hiter (familyCoordSum ℱ) ℱ rfl hsz ht hsep₀
    refine ⟨ℱ', hsh, hsz', ht', hcard, hdeg, hsep, ?_⟩
    by_cases hℓ : 1 ≤ ℓ ∧ ℓ ≤ n
    · rw [nthLargestDegree_eq_of_antitone hant hℓ.1 hℓ.2,
        le_nthLargestDegree_iff_le_card_filter hℓ.1 hℓ.2]
      have hsub : finInitialSegment n ℓ ⊆
          ({i ∈ univ | elemDegree ℱ ⟨ℓ - 1, by omega⟩ ≤ elemDegree ℱ' i} : Finset (Fin n)) := by
        intro i hi
        rw [mem_filter]
        have hilt : i.val < ℓ := mem_finInitialSegment.mp hi
        exact ⟨mem_univ i, (hant (Nat.le_sub_one_of_lt hilt)).trans (hdeg i hi)⟩
      exact (card_finInitialSegment_of_le hℓ.2).symm.trans_le (card_le_card hsub)
    · rw [nthLargestDegree_def, dite_eq_right_iff.mpr fun h ↦ (hℓ h).elim]
      exact Nat.zero_le _
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro 𝒜 hw h𝒜sz h𝒜t h𝒜sep
    by_cases hsh : IsLShifted ℓ 𝒜
    · exact ⟨𝒜, hsh, h𝒜sz, h𝒜t, rfl, fun _ _ ↦ le_rfl, h𝒜sep⟩
    · rw [isLShifted_iff] at hsh
      push Not at hsh
      obtain ⟨i₀, j₀, hi₀, hj₀, hne⟩ := hsh
      have hij_lt : j₀ < i₀ := by
        have := mem_finInitialSegment.mp hj₀
        have := mt mem_finInitialSegment.mpr hi₀
        omega
      have hlt : familyCoordSum (shiftFamily 𝒜 i₀ j₀) < w := by
        rw [← hw, shiftFamily_eq_coordShift]
        exact (familyCoordSum_coordShift_lt_iff hij_lt).mpr
          (shiftFamily_eq_coordShift 𝒜 i₀ j₀ ▸ hne)
      have hsz₁ : ((shiftFamily 𝒜 i₀ j₀ : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))).Sized k := by
        rw [shiftFamily_eq_coordShift]; exact h𝒜sz.coordShift
      have ht₁ : ((shiftFamily 𝒜 i₀ j₀ : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))).IsTIntersecting t :=
        isTIntersecting_shiftFamily hij_lt.ne' h𝒜t
      have hsep₁ : ∀ i ∈ finInitialSegment n ℓ, ∀ j ∉ finInitialSegment n ℓ,
          elemDegree (shiftFamily 𝒜 i₀ j₀) j ≤ elemDegree (shiftFamily 𝒜 i₀ j₀) i := fun i hi j hj ↦
        (elemDegree_shiftFamily_le_of_notMem_prefix 𝒜 hj₀ hj).trans
          ((h𝒜sep i hi j hj).trans (elemDegree_le_shiftFamily_of_mem_prefix 𝒜 hi₀ hi))
      obtain ⟨ℱ', hsh', hsz', ht', hcard', hdeg', hsep'⟩ :=
        ih _ hlt (shiftFamily 𝒜 i₀ j₀) rfl hsz₁ ht₁ hsep₁
      exact ⟨ℱ', hsh', hsz', ht', hcard'.trans (card_shiftFamily 𝒜 i₀ j₀),
        fun i hi ↦ (elemDegree_le_shiftFamily_of_mem_prefix 𝒜 hi₀ hi).trans (hdeg' i hi),
        hsep'⟩

/-- **Order-Free Intersecting Shifted Reduction**: any `k`-uniform intersecting family `ℱ` on
`Fin n` can be relabelled and shifted to an `ℓ`-shifted `k`-uniform intersecting family `ℱ'` of
the same cardinality satisfying `nthLargestDegree ℱ ℓ ≤ elemDegree ℱ' i` for every
`i ∈ finInitialSegment n ℓ`. -/
theorem exists_isLShifted_intersecting_reduction {n k ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    ∃ ℱ' : Finset (Finset (Fin n)),
      IsLShifted ℓ ℱ' ∧
        (ℱ' : Set (Finset (Fin n))).Sized k ∧
        (ℱ' : Set (Finset (Fin n))).Intersecting ∧
        #ℱ' = #ℱ ∧
        (∀ i ∈ finInitialSegment n ℓ, nthLargestDegree ℱ ℓ ≤ elemDegree ℱ' i) ∧
        (∀ i ∈ finInitialSegment n ℓ, ∀ j ∉ finInitialSegment n ℓ,
          elemDegree ℱ' j ≤ elemDegree ℱ' i) ∧
        nthLargestDegree ℱ ℓ ≤ nthLargestDegree ℱ' ℓ := by
  obtain ⟨σ, hant⟩ := exists_perm_antitone_elemDegree ℱ
  set ℱ₀ := ℱ.map σ.finsetCongr.toEmbedding
  have hsz₀ : (ℱ₀ : Set (Finset (Fin n))).Sized k := by
    intro B hB
    rcases mem_map.mp (mem_coe.mp hB) with ⟨A, hA, rfl⟩
    simpa [Equiv.finsetCongr_apply] using hsz hA
  have ht₀ : (ℱ₀ : Set (Finset (Fin n))).IsTIntersecting 1 := by
    rw [Set.isTIntersecting_one_iff]
    intro B₁ hB₁ B₂ hB₂ hdisj
    rcases mem_map.mp (mem_coe.mp hB₁) with ⟨A₁, hA₁, rfl⟩
    rcases mem_map.mp (mem_coe.mp hB₂) with ⟨A₂, hA₂, rfl⟩
    apply hint hA₁ hA₂
    rw [disjoint_left] at hdisj ⊢
    intro x hx₁ hx₂
    exact @hdisj (σ x) (by simpa [Equiv.finsetCongr_apply] using hx₁)
      (by simpa [Equiv.finsetCongr_apply] using hx₂)
  obtain ⟨ℱ', hsh', hsz', ht', hcard', hdeg', hsep', hnth'⟩ :=
    exists_isLShifted_of_antitone (ℓ := ℓ) hsz₀ ht₀ hant
  rw [Set.isTIntersecting_one_iff] at ht'
  rw [card_map] at hcard'
  rw [nthLargestDegree_map_equiv] at hnth'
  refine ⟨ℱ', hsh', hsz', ht', hcard', fun i hi ↦ ?_, hsep', hnth'⟩
  by_cases hℓn : ℓ ≤ n
  · have hilt : i.val < ℓ := mem_finInitialSegment.mp hi
    have h1 : 1 ≤ ℓ := by omega
    calc
      nthLargestDegree ℱ ℓ = nthLargestDegree ℱ₀ ℓ := (nthLargestDegree_map_equiv ℱ σ).symm
      _ = elemDegree ℱ₀ ⟨ℓ - 1, by omega⟩ := nthLargestDegree_eq_of_antitone hant h1 hℓn
      _ ≤ elemDegree ℱ₀ i := hant (Nat.le_sub_one_of_lt hilt)
      _ ≤ elemDegree ℱ' i := hdeg' i hi
  · rw [nthLargestDegree_of_gt ℱ (by omega)]
    exact Nat.zero_le _

/-- Set-level membership rule for an `ℓ`-shifted family: if `A ∈ ℱ`, `j ∈ finInitialSegment n ℓ`,
`i ∉ finInitialSegment n ℓ`, `i ∈ A`, and `j ∉ A`, then `insert j (A.erase i) ∈ ℱ`. -/
theorem insert_erase_mem_of_isLShifted {n ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsh : IsLShifted ℓ ℱ) {A : Finset (Fin n)} (hA : A ∈ ℱ) {i j : Fin n}
    (hj : j ∈ finInitialSegment n ℓ) (hi : i ∉ finInitialSegment n ℓ)
    (hiA : i ∈ A) (hjA : j ∉ A) :
    insert j (A.erase i) ∈ ℱ := by
  by_contra hnot
  have hmem : shiftSet ℱ i j A ∈ shiftFamily ℱ i j := mem_image_of_mem _ hA
  rw [hsh hi hj, shiftSet_def, ite_eq_left ⟨hiA, hjA, hnot⟩] at hmem
  exact hnot hmem

private lemma sdiff_union_mem_of_isLShifted {n ℓ m : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsh : IsLShifted ℓ ℱ) {A C D : Finset (Fin n)} (hA : A ∈ ℱ)
    (hCA : C ⊆ A) (hCP : Disjoint C (finInitialSegment n ℓ))
    (hDP : D ⊆ finInitialSegment n ℓ) (hDA : Disjoint D A)
    (hCm : #C = m) (hDm : #D = m) :
    (A \ C) ∪ D ∈ ℱ := by
  induction m generalizing A C D with
  | zero =>
    rw [card_eq_zero.mp hCm, card_eq_zero.mp hDm, sdiff_empty, union_empty]
    exact hA
  | succ m ih =>
    obtain ⟨i, hiC⟩ := card_pos.mp (by omega : 0 < #C)
    obtain ⟨j, hjD⟩ := card_pos.mp (by omega : 0 < #D)
    have hiP : i ∉ finInitialSegment n ℓ := disjoint_left.mp hCP hiC
    have hjP : j ∈ finInitialSegment n ℓ := hDP hjD
    have hiA : i ∈ A := hCA hiC
    have hjA : j ∉ A := disjoint_left.mp hDA hjD
    have hA' : insert j (A.erase i) ∈ ℱ :=
      insert_erase_mem_of_isLShifted hsh hA hjP hiP hiA hjA
    set A₁ := insert j (A.erase i)
    set C₁ := C.erase i
    set D₁ := D.erase j
    have hC₁A₁ : C₁ ⊆ A₁ := fun x hx ↦
      mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1, hCA (mem_erase.mp hx).2⟩)
    have hD₁A₁ : Disjoint D₁ A₁ := by
      rw [disjoint_left]
      intro x hx hxA₁
      rcases mem_erase.mp hx with ⟨hxj, hxD⟩
      rcases mem_insert.mp hxA₁ with rfl | hx_er
      · exact hxj rfl
      · exact disjoint_left.mp hDA hxD (mem_of_mem_erase hx_er)
    have hmem := ih hA' hC₁A₁ (hCP.mono_left (erase_subset i C))
      ((erase_subset j D).trans hDP) hD₁A₁
      (by rw [card_erase_of_mem hiC, hCm]; omega)
      (by rw [card_erase_of_mem hjD, hDm]; omega)
    have heq : (A₁ \ C₁) ∪ D₁ = (A \ C) ∪ D := by
      have hjC : j ∉ C := fun h ↦ disjoint_left.mp hCP h hjP
      have hiD : i ∉ D := fun h ↦ hiP (hDP h)
      have hij_ne : i ≠ j := fun h ↦ hiP (h ▸ hjP)
      ext x
      simp only [A₁, C₁, D₁, mem_union, mem_sdiff, mem_insert, mem_erase]
      by_cases hxj : x = j
      · rw [hxj]; simp [hjD, hjA, hjC]
      · by_cases hxi : x = i
        · rw [hxi]; simp [hiC, hiD, hij_ne]
        · simp [hxj, hxi]
    rwa [← heq]

/-- The prefix trace family $\mathcal{G} = \{A \cap [\ell] \mid A \in \mathcal{F}\}$ on
`finInitialSegment n ℓ`. -/
@[expose]
def prefixTrace {n : ℕ} (ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ℱ.image fun A ↦ A ∩ finInitialSegment n ℓ

/-- Definitional unfolding of `prefixTrace`. -/
theorem prefixTrace_def {n : ℕ} (ℓ : ℕ) (ℱ : Finset (Finset (Fin n))) :
    prefixTrace ℓ ℱ = ℱ.image fun A ↦ A ∩ finInitialSegment n ℓ := rfl

@[simp, grind =]
theorem mem_prefixTrace {n ℓ : ℕ} {ℱ : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ prefixTrace ℓ ℱ ↔ ∃ A ∈ ℱ, A ∩ finInitialSegment n ℓ = X := by
  simp [prefixTrace_def]

/-- Every member of `prefixTrace ℓ ℱ` is a subset of `finInitialSegment n ℓ`. -/
theorem subset_finInitialSegment_of_mem_prefixTrace {n ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    {X : Finset (Fin n)} (hX : X ∈ prefixTrace ℓ ℱ) :
    X ⊆ finInitialSegment n ℓ := by
  rcases mem_prefixTrace.mp hX with ⟨A, _, rfl⟩
  exact inter_subset_right

/-- **Upward Closure of Prefix Traces**: for an `ℓ`-shifted `k`-uniform family `ℱ`,
`prefixTrace ℓ ℱ` is upward closed among subsets of `finInitialSegment n ℓ` of cardinality at most
`k`. -/
theorem prefixTrace_upward_closed {n k ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsh : IsLShifted ℓ ℱ) (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (hBℓ : B ⊆ finInitialSegment n ℓ)
    (hA : A ∈ prefixTrace ℓ ℱ) (hBk : #B ≤ k) :
    B ∈ prefixTrace ℓ ℱ := by
  rcases mem_prefixTrace.mp hA with ⟨A₀, hA₀, rfl⟩
  set P := finInitialSegment n ℓ
  set D := B \ (A₀ ∩ P)
  have hD_card : #D ≤ #(A₀ \ P) := by
    have hA₀k : #A₀ = k := hsz hA₀
    have hsplit : #(A₀ ∩ P) + #(A₀ \ P) = k := by rw [card_inter_add_card_sdiff, hA₀k]
    have hBsplit : #D + #(A₀ ∩ P) = #B := card_sdiff_add_card_eq_card hAB
    omega
  obtain ⟨C, hCA₀P, hCD⟩ := exists_subset_card_eq hD_card
  have hCA₀ : C ⊆ A₀ := hCA₀P.trans sdiff_subset
  have hCP : Disjoint C P := disjoint_sdiff_self_left.mono_left hCA₀P
  have hDP : D ⊆ P := sdiff_subset.trans hBℓ
  have hDA₀ : Disjoint D A₀ := by
    rw [disjoint_left]
    intro x hxD hxA₀
    rcases mem_sdiff.mp hxD with ⟨hxB, hxnot⟩
    exact hxnot (mem_inter.mpr ⟨hxA₀, hBℓ hxB⟩)
  have hmem := sdiff_union_mem_of_isLShifted hsh hA₀ hCA₀ hCP hDP hDA₀ hCD rfl
  refine mem_prefixTrace.mpr ⟨(A₀ \ C) ∪ D, hmem, ?_⟩
  ext x
  simp only [D, mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨⟨hxA₀, _⟩ | ⟨hxB, _⟩, hxP⟩
    · exact hAB (mem_inter.mpr ⟨hxA₀, hxP⟩)
    · exact hxB
  · intro hxB
    have hxP : x ∈ P := hBℓ hxB
    refine ⟨?_, hxP⟩
    by_cases hxA₀ : x ∈ A₀
    · exact Or.inl ⟨hxA₀, fun hxC ↦ disjoint_left.mp hCP hxC hxP⟩
    · exact Or.inr ⟨hxB, fun hxint ↦ hxA₀ hxint.1⟩

/-- **Disjoint-Prefix Intersection Inequality**: for an `ℓ`-shifted intersecting family `ℱ` on
`Fin n`, any `A, B ∈ ℱ` with `A ∩ B ∩ finInitialSegment n ℓ = ∅` satisfy
`ℓ + 1 ≤ #(A ∩ finInitialSegment n ℓ) + #(B ∩ finInitialSegment n ℓ) + #(A ∩ B)`. -/
theorem le_card_inter_add_of_disjoint_prefix {n ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsh : IsLShifted ℓ ℱ) (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    {A B : Finset (Fin n)} (hA : A ∈ ℱ) (hB : B ∈ ℱ)
    (hdisj : A ∩ B ∩ finInitialSegment n ℓ = ∅) :
    ℓ + 1 ≤ #(A ∩ finInitialSegment n ℓ) + #(B ∩ finInitialSegment n ℓ) + #(A ∩ B) := by
  set P := finInitialSegment n ℓ
  by_cases hℓn : n ≤ ℓ
  · exfalso
    have hP : P = univ := finInitialSegment_eq_univ hℓn
    rw [hP, inter_univ] at hdisj
    exact hint hA hB (disjoint_iff_inter_eq_empty.mpr hdisj)
  · have hP_card : #P = ℓ := card_finInitialSegment_of_le (by omega)
    by_contra! hlt
    set C := A ∩ B
    have hCP : Disjoint C P := disjoint_iff_inter_eq_empty.mpr hdisj
    have hdisj_AP_BP : Disjoint (A ∩ P) (B ∩ P) := by
      rw [disjoint_iff_inter_eq_empty]
      ext x
      have hx := Finset.ext_iff.mp hdisj x
      simp only [C, mem_inter, notMem_empty, iff_false] at hx ⊢
      tauto
    have hunion_P : ((A ∪ B) ∩ P) = (A ∩ P) ∪ (B ∩ P) := union_inter_distrib_right A B P
    have hcard_rem : #(P \ (A ∪ B)) = ℓ - #(A ∩ P) - #(B ∩ P) := by
      have heq : P \ (A ∪ B) = P \ ((A ∪ B) ∩ P) := by
        ext x; simp only [mem_sdiff, mem_inter]; tauto
      rw [heq, card_sdiff_of_subset inter_subset_right, hunion_P,
        card_union_of_disjoint hdisj_AP_BP, hP_card]
      omega
    have hC_le : #C ≤ #(P \ (A ∪ B)) := by omega
    obtain ⟨D, hDsub, hDC⟩ := exists_subset_card_eq hC_le
    have hDP : D ⊆ P := hDsub.trans sdiff_subset
    have hDA : Disjoint D A := by
      rw [disjoint_left]
      intro x hxD hxA
      exact (mem_sdiff.mp (hDsub hxD)).2 (mem_union_left B hxA)
    have hmem := sdiff_union_mem_of_isLShifted hsh hA inter_subset_left hCP hDP hDA rfl hDC
    refine hint hmem hB (disjoint_left.mpr fun x hxA' hxB ↦ ?_)
    rcases mem_union.mp hxA' with hxAC | hxD
    · rcases mem_sdiff.mp hxAC with ⟨hxA, hxnotC⟩
      exact hxnotC (mem_inter.mpr ⟨hxA, hxB⟩)
    · exact (mem_sdiff.mp (hDsub hxD)).2 (mem_union_right A hxB)

/-- **Intersecting Property of Prefix Traces**: when `2 * k ≤ ℓ` and `ℱ` is an `ℓ`-shifted
`k`-uniform intersecting family on `Fin n`, `prefixTrace ℓ ℱ` is intersecting. -/
theorem intersecting_prefixTrace {n k ℓ : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsh : IsLShifted ℓ ℱ) (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) (hℓ : 2 * k ≤ ℓ) :
    ((prefixTrace ℓ ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting := by
  intro X hX Y hY hXY
  rcases mem_prefixTrace.mp (mem_coe.mp hX) with ⟨A, hA, rfl⟩
  rcases mem_prefixTrace.mp (mem_coe.mp hY) with ⟨B, hB, rfl⟩
  set P := finInitialSegment n ℓ
  have hdisj : A ∩ B ∩ P = ∅ := by
    ext x
    have hx := disjoint_left.mp hXY
    simp only [mem_inter, notMem_empty, iff_false]
    rintro ⟨⟨hxA, hxB⟩, hxP⟩
    exact hx (mem_inter.mpr ⟨hxA, hxP⟩) (mem_inter.mpr ⟨hxB, hxP⟩)
  have hlow : ℓ + 1 ≤ #(A ∩ P) + #(B ∩ P) + #(A ∩ B) :=
    le_card_inter_add_of_disjoint_prefix hsh hint hA hB hdisj
  have hdisj_A : Disjoint (A ∩ P) (A ∩ B) := by
    rw [disjoint_iff_inter_eq_empty]
    ext x
    have hx := Finset.ext_iff.mp hdisj x
    simp only [mem_inter, notMem_empty, iff_false] at hx ⊢
    tauto
  have hA_le : #(A ∩ P) + #(A ∩ B) ≤ k := by
    rw [← card_union_of_disjoint hdisj_A]
    exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq (hsz hA)
  have hB_le : #(B ∩ P) ≤ k :=
    (card_le_card inter_subset_left).trans_eq (hsz hB)
  omega

end LShiftedAndPrefixTrace

end Papers.arxiv_2602_01692
