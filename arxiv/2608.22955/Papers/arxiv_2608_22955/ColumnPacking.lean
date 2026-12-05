module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22955.Defs
public import Papers.arxiv_2608_22955.SingleColumnPacking

import PaperLib.Combinatorics.BoardTiling.RectTiling
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_22955.StripPacking

/-!
# Column-and-Strip Lower-Bound Packing

This module formalizes the multi-column lower-bound packing construction and product cardinality
inequality for rectangle partitions of an $m \times n$ board ($m \ge 2$) under standard Lean axioms.
Given admissible area budgets $T_a$ and column widths $c_a$ fitting side by side in width $n$:
1. For each $a \in \{2, \dots, m\}$, a reserved column of width $c_a$ and height $m$ is packed via
   `packColumn` (from `SingleColumnPacking`) into $q_a = \lfloor m / a \rfloor$ horizontal strips
   of height $a$ and $m$ pairwise disjoint remainder strips of height $1$.
2. Together with the $m$ unit-height strips to the right of all reserved columns, the uncovered
   region decomposes into $m^2$ pairwise disjoint horizontal strips of height $1$; discarding those
   narrower than $\nu_{T_1}$ leaves enough total width to pack the $1 \times b$ rectangles from
   $\lambda_1 \in \mathcal{A}(2, T_1)$, after which all remaining uncovered cells are filled with
   $1 \times 1$ unit squares.
3. Injectivity of `lowerBoundMultiset` (from `SingleColumnPacking`) yields an injection
   `lowerBoundPack` into `{P : Multiset CanonRect // IsRectPartition m n P}` and the product lower
   bound $\prod_a |\mathcal{A}(A_a, T_a)| \le p(m, n)$.

## Main declarations

* `lowerBoundPack`, `lowerBoundPack_val`, `lowerBoundPack_injective`: explicit injective packing
  map into valid $m \times n$ rectangle partitions.
* `lowerBound_product_le_rectPartitionCount`: product lower bound
  $\prod_{a < m} |\mathcal{A}(A_a, T_a)| \le p(m, n)$.

## Source correspondence

* `main.tex` (`arXiv:2608.22955` (`v1`)):
  - Section 4 (`\label{sec: proof}`, lines 612--708): `lowerBoundPack`,
    `lowerBoundPack_injective`, `lowerBound_product_le_rectPartitionCount`.
  - Figure 1 (`\label{fig: columns}`, lines 750--789): column-and-strip decomposition into
    hatched height-$a$ strips, column-top unit-height strips, sliced strip suffixes, and the
    right-hand $m$ unit-height strips.
-/

public section

open scoped BigOperators Finset
open Combinatorics.Grid

namespace Papers.arxiv_2608_22955

/-! ### Auxiliary Sum and List Helpers -/

private lemma sigmaParam_le (K l : ℕ) : sigmaParam K l ≤ l := by
  rw [sigmaParam_def]
  rcases Nat.lt_trichotomy l 1 with hl0 | rfl | hl2
  · have : l = 0 := by omega
    subst this; simp
  · simp
  · have h1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg h1
    have hprod : 0 ≤ (2 * (K : ℝ) + 1) * Real.sqrt (l : ℝ) * Real.log (l : ℝ) := by
      positivity
    exact Nat.floor_le_of_le (by linarith)

private lemma sum_fin_eq_zero_add_succ {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → α) :
    ∑ a : Fin m, f a = f ⟨0, hm⟩ + ∑ j : Fin (m - 1), f ⟨j.1 + 1, by omega⟩ := by
  let g : Fin (m - 1) → Fin m := fun j ↦ ⟨j.1 + 1, by omega⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have himg : Finset.univ.image g = Finset.univ.erase ⟨0, hm⟩ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    constructor
    · rintro ⟨j, hj⟩; dsimp [g] at hj; exact ⟨by omega, trivial⟩
    · rintro ⟨hne, _⟩; exact ⟨⟨a.1 - 1, by omega⟩, by simp [g]; omega⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hm⟩), ← himg,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ hg_inj h)]

private lemma sum_fin_ite_succ_eq {m : ℕ} (hm : 1 ≤ m) (T : Fin m → ℕ) :
    (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) =
      ∑ j : Fin (m - 1), (j.1 + 2) * T ⟨j.1 + 1, by omega⟩ := by
  rw [sum_fin_eq_zero_add_succ hm]
  dsimp only
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

private lemma coe_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = (l.map fun x ↦ (f x : Multiset β)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ← Multiset.coe_add, ih]

private lemma sum_map_finRange {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h : (List.finRange n).map f = List.ofFn f := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [h, List.sum_ofFn]

private lemma sum_fin_length_eq_sum_map {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → β) :
    (∑ i : Fin l.length, f l[i.1]) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp

private lemma multiset_sum_map_finset_sum {α β ι : Type*} (s : Finset ι)
    (f : ι → Multiset α) (g : α → β) [AddCommMonoid β] :
    ((∑ i ∈ s, f i).map g).sum = ∑ i ∈ s, ((f i).map g).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Multiset.map_add, Multiset.sum_add, ih]

private lemma list_sum_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool)
    (w : α → ℕ) :
    ((l.filter p).map w).sum + ((l.filter fun x ↦ !p x).map w).sum = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, List.sum_cons]; omega
    · have hf : p a = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons]; omega

private lemma list_length_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.length_cons]; omega
    · have hf : p a = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.length_cons]; omega

/-! ### Column Offsets and Multi-Column Strip Decomposition -/

private def colStart {m : ℕ} (c : Fin m → ℕ) (a : Fin m) : ℕ :=
  ∑ a' ∈ Finset.univ.filter (fun a' : Fin m ↦ 1 ≤ a'.1 ∧ a'.1 < a.1), c a'

private def colTotal {m : ℕ} (c : Fin m → ℕ) : ℕ :=
  ∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a

private lemma colTotal_eq_sum_filter {m : ℕ} (c : Fin m → ℕ) :
    colTotal c = ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ 1 ≤ a.1), c a := by
  rw [colTotal]
  calc ∑ a : Fin m, (if (a : ℕ) = 0 then 0 else c a)
      = ∑ a : Fin m, (if 1 ≤ (a : ℕ) then c a else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs <;> omega
    _ = ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ 1 ≤ a.1), c a := by
          rw [Finset.sum_filter]

private lemma colStart_add_le_colTotal {m : ℕ} (c : Fin m → ℕ) {a : Fin m} (ha : 1 ≤ a.1) :
    colStart c a + c a ≤ colTotal c := by
  have hsub : insert a (Finset.univ.filter fun a' : Fin m ↦ 1 ≤ a'.1 ∧ a'.1 < a.1) ⊆
      Finset.univ.filter fun a' : Fin m ↦ 1 ≤ a'.1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.1⟩
  have hnot : a ∉ Finset.univ.filter fun a' : Fin m ↦ 1 ≤ a'.1 ∧ a'.1 < a.1 := by simp
  rw [colTotal_eq_sum_filter, colStart, add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset hsub

private lemma colStart_add_le_colStart {m : ℕ} (c : Fin m → ℕ) {a₁ a₂ : Fin m}
    (ha₁ : 1 ≤ a₁.1) (hlt : a₁.1 < a₂.1) :
    colStart c a₁ + c a₁ ≤ colStart c a₂ := by
  have hsub : insert a₁ (Finset.univ.filter fun a' : Fin m ↦ 1 ≤ a'.1 ∧ a'.1 < a₁.1) ⊆
      Finset.univ.filter fun a' : Fin m ↦ 1 ≤ a'.1 ∧ a'.1 < a₂.1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁, hlt⟩
    · have h := (Finset.mem_filter.mp hx').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.trans hlt⟩
  have hnot : a₁ ∉ Finset.univ.filter fun a' : Fin m ↦ 1 ≤ a'.1 ∧ a'.1 < a₁.1 := by simp
  rw [colStart, colStart, add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset hsub

private lemma exists_col_of_lt_colTotal {m : ℕ} (c : Fin m → ℕ) {x : ℕ} (hx : x < colTotal c) :
    ∃ a : Fin m, 1 ≤ a.1 ∧ colStart c a ≤ x ∧ x < colStart c a + c a := by
  by_contra! hall
  have hind : ∀ k ≤ m,
      (∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ 1 ≤ a.1 ∧ a.1 < k), c a) ≤ x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have heq : (Finset.univ.filter fun a : Fin m ↦ 1 ≤ a.1 ∧ a.1 < 1) = ∅ := by
          ext a; simp; omega
        rw [heq, Finset.sum_empty]
        exact Nat.zero_le _
      · have hsplit : (Finset.univ.filter fun a : Fin m ↦ 1 ≤ a.1 ∧ a.1 < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter fun a : Fin m ↦ 1 ≤ a.1 ∧ a.1 < k) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 : colStart c ⟨k, hk⟩ ≤ x := ih (by omega)
        have h2 := hall ⟨k, hk⟩ (Nat.pos_of_ne_zero hk0) h1
        dsimp only [colStart] at h2
        rw [add_comm]
        exact h2
  have hm_sum := hind m le_rfl
  have hcol : colTotal c =
      ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ 1 ≤ a.1 ∧ a.1 < m), c a := by
    rw [colTotal_eq_sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext a; simp
  rw [← hcol] at hm_sum
  omega

private def placedColsList {k : ℕ} (Mcol : Fin k → ℕ)
    (tcol : (j : Fin k) → Fin (Mcol j) → RectTile)
    (acol : (j : Fin k) → Fin (Mcol j) → ℤ × ℤ) : List (RectTile × (ℤ × ℤ)) :=
  (List.finRange k).flatMap fun j ↦
    List.ofFn fun i : Fin (Mcol j) ↦ (tcol j i, acol j i)

private def remColsList {k : ℕ} (rcol : Fin k → List ((ℤ × ℤ) × ℕ)) :
    List ((ℤ × ℤ) × ℕ) :=
  (List.finRange k).flatMap rcol

private def remRightList (m n colTot : ℕ) : List ((ℤ × ℤ) × ℕ) :=
  (List.finRange m).map fun y ↦ (((colTot : ℤ), (y.1 : ℤ)), n - colTot)

private def allStripsList {k : ℕ} (m n colTot : ℕ)
    (rcol : Fin k → List ((ℤ × ℤ) × ℕ)) : List ((ℤ × ℤ) × ℕ) :=
  remColsList rcol ++ remRightList m n colTot

private lemma exists_strip_decomposition {m n : ℕ} (hm : 2 ≤ m) (T c : Fin m → ℕ)
    (hc_sum : (∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a) ≤ n)
    (hcap_col : ∀ a : Fin m, 1 ≤ (a : ℕ) →
      sigmaParam (m ^ 2) (T a) + (m / (a.1 + 1)) * nuParam (m ^ 2) (T a) ≤
        (m / (a.1 + 1)) * c a)
    (hT_one_le : T ⟨0, by omega⟩ +
      (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ m * n)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)}) :
    ∃ (placedCols : List (RectTile × (ℤ × ℤ))) (allStrips : List ((ℤ × ℤ) × ℕ)),
      ((placedCols.map fun e ↦ CanonRect.ofRectTile e.1 : List CanonRect) :
          Multiset CanonRect) =
        ∑ j : Fin (m - 1), (lam ⟨j.1 + 1, by omega⟩).1.2.parts.map (mkCanon (j.1 + 2)) ∧
      (∀ e ∈ placedCols, e.1.cellsAt e.2 ⊆ rectBoard n m) ∧
      placedCols.Pairwise
        (fun e₁ e₂ ↦ Disjoint (e₁.1.cellsAt e₁.2) (e₂.1.cellsAt e₂.2)) ∧
      allStrips.length = m ^ 2 ∧
      (∀ s ∈ allStrips, rectCells s.1 s.2 1 ⊆ rectBoard n m) ∧
      allStrips.Pairwise
        (fun s₁ s₂ ↦ Disjoint (rectCells s₁.1 s₁.2 1) (rectCells s₂.1 s₂.2 1)) ∧
      (∀ e ∈ placedCols, ∀ s ∈ allStrips,
        Disjoint (e.1.cellsAt e.2) (rectCells s.1 s.2 1)) ∧
      T ⟨0, by omega⟩ ≤ (allStrips.map (·.2)).sum := by
  have hm_pos : 1 ≤ m := by omega
  have hcolTotal_le_n : colTotal c ≤ n := hc_sum
  have hcol_all : ∀ j : Fin (m - 1),
      ∃ (M : ℕ) (tiles : Fin M → RectTile) (anchors : Fin M → ℤ × ℤ)
        (remStrips : List ((ℤ × ℤ) × ℕ)),
        Multiset.ofList (List.ofFn fun i ↦ CanonRect.ofRectTile (tiles i)) =
          (lam ⟨j.1 + 1, by omega⟩).1.2.parts.map (mkCanon (j.1 + 2)) ∧
        (∀ i, (tiles i).cellsAt (anchors i) ⊆
          rectCells (colStart c ⟨j.1 + 1, by omega⟩, 0) (c ⟨j.1 + 1, by omega⟩) m) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ →
          Disjoint ((tiles i₁).cellsAt (anchors i₁)) ((tiles i₂).cellsAt (anchors i₂))) ∧
        remStrips.length = m ∧
        (∀ s ∈ remStrips, rectCells s.1 s.2 1 ⊆
          rectCells (colStart c ⟨j.1 + 1, by omega⟩, 0) (c ⟨j.1 + 1, by omega⟩) m) ∧
        remStrips.Pairwise (fun s₁ s₂ ↦ s₁.1.2 < s₂.1.2) ∧
        (∀ i, ∀ s ∈ remStrips,
          Disjoint ((tiles i).cellsAt (anchors i)) (rectCells s.1 s.2 1)) ∧
        (∀ p ∈ rectCells (colStart c ⟨j.1 + 1, by omega⟩, 0) (c ⟨j.1 + 1, by omega⟩) m,
          (∃ i, p ∈ (tiles i).cellsAt (anchors i)) ∨
            (∃ s ∈ remStrips, p ∈ rectCells s.1 s.2 1)) := fun j ↦
    packColumn m ⟨j.1 + 1, by omega⟩ (by simp) (colStart c ⟨j.1 + 1, by omega⟩ : ℤ)
      (c ⟨j.1 + 1, by omega⟩) (T ⟨j.1 + 1, by omega⟩) (hcap_col _ (by simp)) (lam _)
  choose Mcol tcol acol rcol hM_eq hsub_col hdisj_col hrlen hsub_rem hpair_rem hdisj_tr
    hcov_col using hcol_all
  have hcol_band_sub : ∀ j : Fin (m - 1),
      rectCells (colStart c ⟨j.1 + 1, by omega⟩, 0) (c ⟨j.1 + 1, by omega⟩) m ⊆ rectBoard n m := by
    intro j p hp
    rw [mem_rectCells] at hp; rw [mem_rectBoard]
    have hle := (colStart_add_le_colTotal c (a := ⟨j.1 + 1, by omega⟩) (by simp)).trans
      hcolTotal_le_n
    omega
  have hcol_band_disj : ∀ j₁ j₂ : Fin (m - 1), j₁ ≠ j₂ →
      Disjoint (rectCells (colStart c ⟨j₁.1 + 1, by omega⟩, 0) (c ⟨j₁.1 + 1, by omega⟩) m)
        (rectCells (colStart c ⟨j₂.1 + 1, by omega⟩, 0) (c ⟨j₂.1 + 1, by omega⟩) m) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_rectCells] at hp₁ hp₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := colStart_add_le_colStart c (a₁ := ⟨j₁.1 + 1, by omega⟩)
        (a₂ := ⟨j₂.1 + 1, by omega⟩) (by simp) (by simpa using hlt)
      omega
    · have := colStart_add_le_colStart c (a₁ := ⟨j₂.1 + 1, by omega⟩)
        (a₂ := ⟨j₁.1 + 1, by omega⟩) (by simp) (by simpa using hlt)
      omega
  have hplaced_pair : (placedColsList Mcol tcol acol).Pairwise
      (fun e₁ e₂ ↦ Disjoint (e₁.1.cellsAt e₁.2) (e₂.1.cellsAt e₂.2)) := by
    rw [placedColsList, List.pairwise_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      simp only [List.getElem_ofFn]
      exact hdisj_col j _ _ (Fin.ne_of_lt (by simpa using hlt))
    · rw [List.pairwise_iff_getElem]
      intro j₁ j₂ hj₁ hj₂ hlt e₁ he₁ e₂ he₂
      let k₁ : Fin (m - 1) := (List.finRange (m - 1))[j₁]
      let k₂ : Fin (m - 1) := (List.finRange (m - 1))[j₂]
      change e₁ ∈ List.ofFn (fun i : Fin (Mcol k₁) ↦ (tcol k₁ i, acol k₁ i)) at he₁
      change e₂ ∈ List.ofFn (fun i : Fin (Mcol k₂) ↦ (tcol k₂ i, acol k₂ i)) at he₂
      obtain ⟨i₁, rfl⟩ := List.mem_ofFn.mp he₁
      obtain ⟨i₂, rfl⟩ := List.mem_ofFn.mp he₂
      have hne : k₁ ≠ k₂ := by
        intro h
        have h1 : k₁.1 = j₁ := by simp [k₁]
        have h2 : k₂.1 = j₂ := by simp [k₂]
        have hv := congrArg Fin.val h
        omega
      exact (hcol_band_disj k₁ k₂ hne).mono (hsub_col k₁ i₁) (hsub_col k₂ i₂)
  have hplaced_sub : ∀ e ∈ placedColsList Mcol tcol acol, e.1.cellsAt e.2 ⊆ rectBoard n m := by
    intro e he
    rw [placedColsList] at he
    obtain ⟨j, _, hej⟩ := List.mem_flatMap.mp he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hej
    exact (hsub_col j i).trans (hcol_band_sub j)
  have hall_len : (allStripsList m n (colTotal c) rcol).length = m ^ 2 := by
    have hlen1 : (remColsList rcol).length = (m - 1) * m := by
      rw [remColsList, List.length_flatMap]
      have hmap : (List.finRange (m - 1)).map (fun j ↦ (rcol j).length) =
          List.replicate (m - 1) m := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
        exact hrlen ⟨i, by simpa using hi₁⟩
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hlen2 : (remRightList m n (colTotal c)).length = m := by simp [remRightList]
    rw [allStripsList, List.length_append, hlen1, hlen2]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    simp; ring
  have hall_sub : ∀ s ∈ allStripsList m n (colTotal c) rcol,
      rectCells s.1 s.2 1 ⊆ rectBoard n m := by
    intro s hs
    rw [allStripsList] at hs
    rcases List.mem_append.mp hs with hs₁ | hs₂
    · rw [remColsList] at hs₁
      obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs₁
      exact (hsub_rem j s hsj).trans (hcol_band_sub j)
    · rw [remRightList] at hs₂
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs₂
      intro p hp
      rw [mem_rectCells] at hp; rw [mem_rectBoard]
      dsimp at hp; have hy_lt : y.1 < m := y.2; omega
  have hall_pair : (allStripsList m n (colTotal c) rcol).Pairwise
      (fun s₁ s₂ ↦ Disjoint (rectCells s₁.1 s₁.2 1) (rectCells s₂.1 s₂.2 1)) := by
    have hp1 : (remColsList rcol).Pairwise
        (fun s₁ s₂ ↦ Disjoint (rectCells s₁.1 s₁.2 1) (rectCells s₂.1 s₂.2 1)) := by
      rw [remColsList, List.pairwise_flatMap]
      refine ⟨fun j _ ↦ ?_, ?_⟩
      · exact (hpair_rem j).imp fun hlt ↦ disjoint_rectCells_of_y_ne (ne_of_lt hlt)
      · rw [List.pairwise_iff_getElem]
        intro j₁ j₂ hj₁ hj₂ hlt s₁ hs₁ s₂ hs₂
        let k₁ : Fin (m - 1) := (List.finRange (m - 1))[j₁]
        let k₂ : Fin (m - 1) := (List.finRange (m - 1))[j₂]
        change s₁ ∈ rcol k₁ at hs₁
        change s₂ ∈ rcol k₂ at hs₂
        have hne : k₁ ≠ k₂ := by
          intro h
          have h1 : k₁.1 = j₁ := by simp [k₁]
          have h2 : k₂.1 = j₂ := by simp [k₂]
          have hv := congrArg Fin.val h
          omega
        exact (hcol_band_disj k₁ k₂ hne).mono (hsub_rem k₁ s₁ hs₁) (hsub_rem k₂ s₂ hs₂)
    have hp2 : (remRightList m n (colTotal c)).Pairwise
        (fun s₁ s₂ ↦ Disjoint (rectCells s₁.1 s₁.2 1) (rectCells s₂.1 s₂.2 1)) := by
      rw [remRightList]
      refine List.pairwise_map.mpr ?_
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      simp only [List.getElem_finRange]
      exact disjoint_rectCells_of_y_ne (by dsimp; exact_mod_cast (ne_of_lt hlt))
    rw [allStripsList]
    refine List.pairwise_append.mpr ⟨hp1, hp2, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    rw [remColsList] at hs₁; rw [remRightList] at hs₂
    obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs₁
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs₂
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := hsub_rem j s₁ hsj hp₁
    rw [mem_rectCells] at h1 hp₂; dsimp at hp₂
    have hle := colStart_add_le_colTotal c (a := ⟨j.1 + 1, by omega⟩) (by simp)
    omega
  have hdisj_cross : ∀ e ∈ placedColsList Mcol tcol acol,
      ∀ s ∈ allStripsList m n (colTotal c) rcol,
        Disjoint (e.1.cellsAt e.2) (rectCells s.1 s.2 1) := by
    intro e he s hs
    rw [placedColsList] at he; rw [allStripsList] at hs
    obtain ⟨j₁, _, hej⟩ := List.mem_flatMap.mp he
    obtain ⟨i₁, rfl⟩ := List.mem_ofFn.mp hej
    rcases List.mem_append.mp hs with hs₁ | hs₂
    · rw [remColsList] at hs₁
      obtain ⟨j₂, _, hsj⟩ := List.mem_flatMap.mp hs₁
      by_cases hj : j₁ = j₂
      · subst hj; exact hdisj_tr j₁ i₁ s hsj
      · exact (hcol_band_disj j₁ j₂ hj).mono (hsub_col j₁ i₁) (hsub_rem j₂ s hsj)
    · rw [remRightList] at hs₂
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs₂
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := hsub_col j₁ i₁ hp₁
      rw [mem_rectCells] at h1 hp₂; dsimp at hp₂
      have hle := colStart_add_le_colTotal c (a := ⟨j₁.1 + 1, by omega⟩) (by simp)
      omega
  have hplaced_canon :
      (((placedColsList Mcol tcol acol).map fun e ↦ CanonRect.ofRectTile e.1 :
          List CanonRect) : Multiset CanonRect) =
        ∑ j : Fin (m - 1), (lam ⟨j.1 + 1, by omega⟩).1.2.parts.map (mkCanon (j.1 + 2)) := by
    have hmap : (placedColsList Mcol tcol acol).map (fun e ↦ CanonRect.ofRectTile e.1) =
        (List.finRange (m - 1)).flatMap fun j ↦
          List.ofFn fun i : Fin (Mcol j) ↦ CanonRect.ofRectTile (tcol j i) := by
      simp [placedColsList, List.map_flatMap, Function.comp_def]
    rw [hmap, coe_flatMap]
    have hsum : (List.finRange (m - 1)).map
        (fun j ↦ ((List.ofFn fun i : Fin (Mcol j) ↦ CanonRect.ofRectTile (tcol j i) :
          List CanonRect) : Multiset CanonRect)) =
        (List.finRange (m - 1)).map fun j ↦
          (lam ⟨j.1 + 1, by omega⟩).1.2.parts.map (mkCanon (j.1 + 2)) :=
      List.map_congr_left fun j _ ↦ hM_eq j
    rw [hsum, sum_map_finRange]
  have hplaced_area :
      ((placedColsList Mcol tcol acol).map fun e ↦ e.1.width * e.1.height).sum =
        ∑ j : Fin (m - 1), (j.1 + 2) * (lam ⟨j.1 + 1, by omega⟩).1.1 := by
    have hmap : ((placedColsList Mcol tcol acol).map fun e ↦ e.1.width * e.1.height) =
        ((placedColsList Mcol tcol acol).map fun e ↦ CanonRect.ofRectTile e.1).map
          CanonRect.area := by
      rw [List.map_map]
      exact List.map_congr_left fun e _ ↦ (CanonRect.area_ofRectTile e.1).symm
    rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, hplaced_canon,
      multiset_sum_map_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Multiset.map_map]
    have hcongr : (lam ⟨j.1 + 1, by omega⟩).1.2.parts.map
        (CanonRect.area ∘ mkCanon (j.1 + 2)) =
        (lam ⟨j.1 + 1, by omega⟩).1.2.parts.map (fun b ↦ (j.1 + 2) * b) := by
      refine Multiset.map_congr rfl fun b hb ↦ ?_
      have hb_ge := (mem_familyA_iff.mp (lam ⟨j.1 + 1, by omega⟩).2).2 b hb
      rw [partA_def] at hb_ge
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hb_ge
      exact mkCanon_area (by omega) hb_ge.1
    rw [hcongr, Multiset.sum_map_mul_left, Multiset.map_id',
      (lam ⟨j.1 + 1, by omega⟩).1.2.parts_sum]
  have hboard_eq : rectBoard n m =
      (Finset.univ.biUnion fun i : Fin (placedColsList Mcol tcol acol).length ↦
        (placedColsList Mcol tcol acol)[i.1].1.cellsAt (placedColsList Mcol tcol acol)[i.1].2) ∪
      (Finset.univ.biUnion fun k : Fin (allStripsList m n (colTotal c) rcol).length ↦
        rectCells (allStripsList m n (colTotal c) rcol)[k.1].1
          (allStripsList m n (colTotal c) rcol)[k.1].2 1) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hp' := hp; rw [mem_rectBoard] at hp'
      by_cases hpx : p.1 < colTotal c
      · let x := Int.toNat p.1
        have hx_eq : (x : ℤ) = p.1 := Int.toNat_of_nonneg hp'.1
        have hx_lt : x < colTotal c := by omega
        obtain ⟨a, ha1, hax1, hax2⟩ := exists_col_of_lt_colTotal c hx_lt
        let j : Fin (m - 1) := ⟨a.1 - 1, by omega⟩
        have ha_eq : (⟨j.1 + 1, by omega⟩ : Fin m) = a := Fin.ext (by dsimp [j]; omega)
        have hp_col : p ∈ rectCells (colStart c ⟨j.1 + 1, by omega⟩, 0)
            (c ⟨j.1 + 1, by omega⟩) m := by
          rw [mem_rectCells, ha_eq]; omega
        rcases hcov_col j p hp_col with ⟨i, hi⟩ | ⟨s, hs, hps⟩
        · have hmem_e : (tcol j i, acol j i) ∈ placedColsList Mcol tcol acol := by
            rw [placedColsList]
            exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem_e
          exact Or.inl ⟨⟨idx, hidx⟩, by simpa [heq] using hi⟩
        · have hmem_s : s ∈ allStripsList m n (colTotal c) rcol := by
            rw [allStripsList, remColsList]
            exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, hs⟩)
          obtain ⟨idx, hidx, hseq⟩ := List.mem_iff_getElem.mp hmem_s
          exact Or.inr ⟨⟨idx, hidx⟩, by simpa [hseq] using hps⟩
      · let y := Int.toNat p.2
        have hy_eq : (y : ℤ) = p.2 := Int.toNat_of_nonneg hp'.2.2.1
        have hy_lt : y < m := by omega
        let s : (ℤ × ℤ) × ℕ := (((colTotal c : ℤ), (y : ℤ)), n - colTotal c)
        have hmem_s : s ∈ allStripsList m n (colTotal c) rcol := by
          rw [allStripsList, remRightList]
          exact List.mem_append_right _
            (List.mem_map.mpr ⟨⟨y, hy_lt⟩, List.mem_finRange _, rfl⟩)
        obtain ⟨idx, hidx, hseq⟩ := List.mem_iff_getElem.mp hmem_s
        refine Or.inr ⟨⟨idx, hidx⟩, ?_⟩
        rw [hseq, mem_rectCells]; dsimp [s]; omega
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact hplaced_sub _ (List.getElem_mem i.2) hi
      · exact hall_sub _ (List.getElem_mem k.2) hk
  have hboard_card : n * m =
      ((placedColsList Mcol tcol acol).map fun e ↦ e.1.width * e.1.height).sum +
        ((allStripsList m n (colTotal c) rcol).map (·.2)).sum := by
    have hc1 : ∀ i₁ i₂ : Fin (placedColsList Mcol tcol acol).length, i₁ ≠ i₂ →
        Disjoint
          ((placedColsList Mcol tcol acol)[i₁.1].1.cellsAt (placedColsList Mcol tcol acol)[i₁.1].2)
          ((placedColsList Mcol tcol acol)[i₂.1].1.cellsAt
            (placedColsList Mcol tcol acol)[i₂.1].2) := fun i₁ i₂ hne ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hplaced_pair i₁.1 i₂.1 i₁.2 i₂.2 hlt
      · exact (List.pairwise_iff_getElem.mp hplaced_pair i₂.1 i₁.1 i₂.2 i₁.2 hlt).symm
    have hc2 : ∀ k₁ k₂ : Fin (allStripsList m n (colTotal c) rcol).length, k₁ ≠ k₂ →
        Disjoint
          (rectCells (allStripsList m n (colTotal c) rcol)[k₁.1].1
            (allStripsList m n (colTotal c) rcol)[k₁.1].2 1)
          (rectCells (allStripsList m n (colTotal c) rcol)[k₂.1].1
            (allStripsList m n (colTotal c) rcol)[k₂.1].2 1) := fun k₁ k₂ hne ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hall_pair k₁.1 k₂.1 k₁.2 k₂.2 hlt
      · exact (List.pairwise_iff_getElem.mp hall_pair k₂.1 k₁.1 k₂.2 k₁.2 hlt).symm
    have hc12 : Disjoint
        (Finset.univ.biUnion fun i : Fin (placedColsList Mcol tcol acol).length ↦
          (placedColsList Mcol tcol acol)[i.1].1.cellsAt (placedColsList Mcol tcol acol)[i.1].2)
        (Finset.univ.biUnion fun k : Fin (allStripsList m n (colTotal c) rcol).length ↦
          rectCells (allStripsList m n (colTotal c) rcol)[k.1].1
            (allStripsList m n (colTotal c) rcol)[k.1].2 1) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp₁
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp₂
      exact (Finset.disjoint_left.mp (hdisj_cross _ (List.getElem_mem i.2) _
        (List.getElem_mem k.2))) hi hk
    have hcard := congrArg Finset.card hboard_eq
    rw [card_rectBoard, Finset.card_union_of_disjoint hc12,
      Finset.card_biUnion (fun i _ j _ hij ↦ hc1 i j hij),
      Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hc2 k₁ k₂ hne)] at hcard
    simp only [RectTile.card_cellsAt, card_rectCells, mul_one] at hcard
    have hsum1 : (∑ i : Fin (placedColsList Mcol tcol acol).length,
          (placedColsList Mcol tcol acol)[i.1].1.width *
            (placedColsList Mcol tcol acol)[i.1].1.height) =
        ((placedColsList Mcol tcol acol).map fun e ↦ e.1.width * e.1.height).sum :=
      sum_fin_length_eq_sum_map (placedColsList Mcol tcol acol) fun e ↦ e.1.width * e.1.height
    have hsum2 : (∑ k : Fin (allStripsList m n (colTotal c) rcol).length,
          (allStripsList m n (colTotal c) rcol)[k.1].2) =
        ((allStripsList m n (colTotal c) rcol).map (·.2)).sum :=
      sum_fin_length_eq_sum_map (allStripsList m n (colTotal c) rcol) (·.2)
    rw [hsum1, hsum2] at hcard
    exact hcard
  have hplaced_le_T : ((placedColsList Mcol tcol acol).map fun e ↦ e.1.width * e.1.height).sum ≤
      ∑ j : Fin (m - 1), (j.1 + 2) * T ⟨j.1 + 1, by omega⟩ := by
    rw [hplaced_area]
    refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
    exact (mem_familyA_iff.mp (lam ⟨j.1 + 1, by omega⟩).2).1.trans (sigmaParam_le _ _)
  have hT_cols : T ⟨0, hm_pos⟩ + ∑ j : Fin (m - 1), (j.1 + 2) * T ⟨j.1 + 1, by omega⟩ ≤ m * n := by
    rw [← sum_fin_ite_succ_eq hm_pos T]
    exact hT_one_le
  have hT0_le_sum : T ⟨0, hm_pos⟩ ≤ ((allStripsList m n (colTotal c) rcol).map (·.2)).sum := by
    rw [mul_comm] at hT_cols
    have h1 : ((placedColsList Mcol tcol acol).map fun e ↦ e.1.width * e.1.height).sum +
        T ⟨0, hm_pos⟩ ≤ n * m := by
      calc ((placedColsList Mcol tcol acol).map fun e ↦ e.1.width * e.1.height).sum +
            T ⟨0, hm_pos⟩
          ≤ (∑ j : Fin (m - 1), (j.1 + 2) * T ⟨j.1 + 1, by omega⟩) + T ⟨0, hm_pos⟩ :=
            Nat.add_le_add_right hplaced_le_T _
        _ = T ⟨0, hm_pos⟩ + ∑ j : Fin (m - 1), (j.1 + 2) * T ⟨j.1 + 1, by omega⟩ := add_comm _ _
        _ ≤ n * m := hT_cols
    rw [hboard_card] at h1
    exact Nat.le_of_add_le_add_left h1
  exact ⟨placedColsList Mcol tcol acol, allStripsList m n (colTotal c) rcol,
    hplaced_canon, hplaced_sub, hplaced_pair, hall_len, hall_sub, hall_pair, hdisj_cross,
    hT0_le_sum⟩

/-! ### Unit-Height Strip Packing and Unit-Square Completion -/

private def keptStrips (ν₁ : ℕ) (strips : List ((ℤ × ℤ) × ℕ)) : List ((ℤ × ℤ) × ℕ) :=
  strips.filter fun s ↦ decide (ν₁ ≤ s.2)

private def droppedStrips (ν₁ : ℕ) (strips : List ((ℤ × ℤ) × ℕ)) : List ((ℤ × ℤ) × ℕ) :=
  strips.filter fun s ↦ !decide (ν₁ ≤ s.2)

private def combinedTiles (placed : List (RectTile × (ℤ × ℤ))) {M₁ : ℕ}
    (tiles₁ : Fin M₁ → RectTile) (i : Fin (placed.length + M₁)) : RectTile :=
  if h : i.1 < placed.length then placed[i.1].1
  else tiles₁ ⟨i.1 - placed.length, by omega⟩

private def combinedAnchors (placed : List (RectTile × (ℤ × ℤ))) {M₁ : ℕ}
    (anchors₁ : Fin M₁ → ℤ × ℤ) (i : Fin (placed.length + M₁)) : ℤ × ℤ :=
  if h : i.1 < placed.length then placed[i.1].2
  else anchors₁ ⟨i.1 - placed.length, by omega⟩

private lemma combinedTiles_lt (placed : List (RectTile × (ℤ × ℤ))) {M₁ : ℕ}
    (tiles₁ : Fin M₁ → RectTile) {i : Fin (placed.length + M₁)} (h : i.1 < placed.length) :
    combinedTiles placed tiles₁ i = placed[i.1].1 := by
  simp [combinedTiles, h]

private lemma combinedTiles_ge (placed : List (RectTile × (ℤ × ℤ))) {M₁ : ℕ}
    (tiles₁ : Fin M₁ → RectTile) {i : Fin (placed.length + M₁)} (h : ¬ i.1 < placed.length) :
    combinedTiles placed tiles₁ i = tiles₁ ⟨i.1 - placed.length, by omega⟩ := by
  simp [combinedTiles, h]

private lemma combinedAnchors_lt (placed : List (RectTile × (ℤ × ℤ))) {M₁ : ℕ}
    (anchors₁ : Fin M₁ → ℤ × ℤ) {i : Fin (placed.length + M₁)} (h : i.1 < placed.length) :
    combinedAnchors placed anchors₁ i = placed[i.1].2 := by
  simp [combinedAnchors, h]

private lemma combinedAnchors_ge (placed : List (RectTile × (ℤ × ℤ))) {M₁ : ℕ}
    (anchors₁ : Fin M₁ → ℤ × ℤ) {i : Fin (placed.length + M₁)} (h : ¬ i.1 < placed.length) :
    combinedAnchors placed anchors₁ i = anchors₁ ⟨i.1 - placed.length, by omega⟩ := by
  simp [combinedAnchors, h]

private lemma pack_row_zero_and_complete {m n : ℕ} (hm : 2 ≤ m) (T : Fin m → ℕ)
    (hsigma_one : sigmaParam (m ^ 2) (T ⟨0, by omega⟩) +
      m ^ 2 * nuParam (m ^ 2) (T ⟨0, by omega⟩) ≤ T ⟨0, by omega⟩)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)})
    (placedCols : List (RectTile × (ℤ × ℤ)))
    (allStrips : List ((ℤ × ℤ) × ℕ))
    (hplaced_canon :
      ((placedCols.map fun e ↦ CanonRect.ofRectTile e.1 : List CanonRect) :
          Multiset CanonRect) =
        ∑ j : Fin (m - 1), (lam ⟨j.1 + 1, by omega⟩).1.2.parts.map (mkCanon (j.1 + 2)))
    (hplaced_sub : ∀ e ∈ placedCols, e.1.cellsAt e.2 ⊆ rectBoard n m)
    (hplaced_pair : placedCols.Pairwise
      (fun e₁ e₂ ↦ Disjoint (e₁.1.cellsAt e₁.2) (e₂.1.cellsAt e₂.2)))
    (hall_len : allStrips.length = m ^ 2)
    (hall_sub : ∀ s ∈ allStrips, rectCells s.1 s.2 1 ⊆ rectBoard n m)
    (hall_pair : allStrips.Pairwise
      (fun s₁ s₂ ↦ Disjoint (rectCells s₁.1 s₁.2 1) (rectCells s₂.1 s₂.2 1)))
    (hdisj_cross : ∀ e ∈ placedCols, ∀ s ∈ allStrips,
      Disjoint (e.1.cellsAt e.2) (rectCells s.1 s.2 1))
    (hT0_le_sum : T ⟨0, by omega⟩ ≤ (allStrips.map (·.2)).sum) :
    IsRectPartition m n (lowerBoundMultiset m n T lam) := by
  have hm_pos : 1 ≤ m := by omega
  have hsum_split :
      ((keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).map (·.2)).sum +
        ((droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).map (·.2)).sum =
      (allStrips.map (·.2)).sum :=
    list_sum_filter_add_filter_not allStrips
      (fun s ↦ decide (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) ≤ s.2)) (·.2)
  have hlen_split :
      (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length +
        (droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length = m ^ 2 :=
    (list_length_filter_add_filter_not allStrips
      (fun s ↦ decide (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) ≤ s.2))).trans hall_len
  have hdropped_lt : ∀ s ∈ droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips,
      s.2 ≤ nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1 := fun s hs ↦ by
    have := (List.mem_filter.mp hs).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
    omega
  have hdropped_sum_le :
      ((droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).map (·.2)).sum ≤
        (droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length *
          (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) := by
    have haux : ∀ l : List ((ℤ × ℤ) × ℕ),
        (∀ s ∈ l, s.2 ≤ nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) →
        (l.map (·.2)).sum ≤ l.length * (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons s l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have hs := hl s (by simp)
        have hih := ih (fun u hu ↦ hl u (by simp [hu]))
        omega
    exact haux _ hdropped_lt
  have hkept_pos : 1 ≤ (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length := by
    rcases Nat.eq_zero_or_pos (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) with hnu0 | hnu0
    · have hfilt : keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips = allStrips := by
        simp [keptStrips, hnu0]
      rw [hfilt, hall_len]
      nlinarith
    · by_contra hzero
      have hk0 :
          (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length = 0 := by omega
      have hkept_empty : keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips = [] :=
        List.eq_nil_of_length_eq_zero hk0
      have hsum_kept0 :
          ((keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).map (·.2)).sum = 0 := by
        simp [hkept_empty]
      have h1 : m ^ 2 * nuParam (m ^ 2) (T ⟨0, hm_pos⟩) ≤ T ⟨0, hm_pos⟩ :=
        Nat.le_trans (Nat.le_add_left _ _) hsigma_one
      have h2 : T ⟨0, hm_pos⟩ ≤ m ^ 2 * (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) := by
        have hd_le :
            (droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length ≤ m ^ 2 := by
          omega
        have hmul := Nat.mul_le_mul_right (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) hd_le
        omega
      have hm2_pos : 1 ≤ m ^ 2 := by nlinarith
      have hlt : m ^ 2 * (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) <
          m ^ 2 * nuParam (m ^ 2) (T ⟨0, hm_pos⟩) := by
        have : m ^ 2 * (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) + m ^ 2 =
            m ^ 2 * nuParam (m ^ 2) (T ⟨0, hm_pos⟩) := by
          calc m ^ 2 * (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1) + m ^ 2
              = m ^ 2 * (nuParam (m ^ 2) (T ⟨0, hm_pos⟩) - 1 + 1) := by ring
            _ = m ^ 2 * nuParam (m ^ 2) (T ⟨0, hm_pos⟩) := by congr 1; omega
        omega
      omega
  have hkept_cap :
      sigmaParam (m ^ 2) (T ⟨0, hm_pos⟩) +
        (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length *
          nuParam (m ^ 2) (T ⟨0, hm_pos⟩) ≤
      ((keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).map (·.2)).sum := by
    have hdropped_le_mul :
        ((droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).map (·.2)).sum ≤
          (droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length *
            nuParam (m ^ 2) (T ⟨0, hm_pos⟩) :=
      hdropped_sum_le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have htot :
        ((keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length +
          (droppedStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length) *
          nuParam (m ^ 2) (T ⟨0, hm_pos⟩) =
        m ^ 2 * nuParam (m ^ 2) (T ⟨0, hm_pos⟩) := by rw [hlen_split]
    rw [Nat.add_mul] at htot
    omega
  have hmem0 := mem_familyA_iff.mp (lam ⟨0, hm_pos⟩).2
  have hpartA0 : partA m ⟨0, hm_pos⟩ = 2 := by rw [partA_def]; simp
  have hws0 : ∀ w ∈ (lam ⟨0, hm_pos⟩).1.2.parts,
      1 ≤ w ∧ w ≤ nuParam (m ^ 2) (T ⟨0, hm_pos⟩) := fun w hw ↦ by
    have := hmem0.2 w hw; rw [hpartA0] at this; exact ⟨by omega, this.2⟩
  have hsum0 :
      (lam ⟨0, hm_pos⟩).1.2.parts.sum +
        (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length *
          nuParam (m ^ 2) (T ⟨0, hm_pos⟩) ≤
      ∑ j : Fin (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length,
        (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j.1].2 := by
    rw [(lam ⟨0, hm_pos⟩).1.2.parts_sum]
    have hsum_kept :
        ∑ j : Fin (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length,
          (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j.1].2 =
        ((keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).map (·.2)).sum :=
      sum_fin_length_eq_sum_map (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips) (·.2)
    rw [hsum_kept]
    exact (Nat.add_le_add_right hmem0.1 _).trans hkept_cap
  have hkept_pair :
      ∀ j₁ j₂ : Fin (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length, j₁ ≠ j₂ →
        Disjoint
          (rectCells (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j₁.1].1
            (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j₁.1].2 1)
          (rectCells (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j₂.1].1
            (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j₂.1].2 1) := by
    have hp : (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).Pairwise
        (fun s₁ s₂ ↦ Disjoint (rectCells s₁.1 s₁.2 1) (rectCells s₂.1 s₂.2 1)) := by
      rw [keptStrips]; exact hall_pair.filter _
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hp j₁.1 j₂.1 j₁.2 j₂.2 hlt
    · exact (List.pairwise_iff_getElem.mp hp j₂.1 j₁.1 j₂.2 j₁.2 hlt).symm
  have hkept_ge :
      ∀ j : Fin (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length,
        nuParam (m ^ 2) (T ⟨0, hm_pos⟩) ≤
          (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j.1].2 := fun j ↦ by
    have hmem_f := List.mem_filter.mp (by rw [← keptStrips]; exact List.getElem_mem j.2)
    simpa [decide_eq_true_eq] using hmem_f.2
  obtain ⟨used₁, M₁, tiles₁, anchors₁, stripOf₁, hused₁_le, hws₁_eq, hh₁_eq, hsub₁, hdisj₁,
    _, _, _, _⟩ :=
    exists_greedy_strip_packing hkept_pos le_rfl
      (fun j : Fin (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length ↦
        (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j.1].1)
      (fun j : Fin (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips).length ↦
        (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[j.1].2)
      hkept_ge hkept_pair (lam ⟨0, hm_pos⟩).1.2.parts hws0 hsum0
  have hsub₁_strip : ∀ k : Fin M₁, (tiles₁ k).cellsAt (anchors₁ k) ⊆
      rectCells (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[(stripOf₁ k).1].1
        (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[(stripOf₁ k).1].2 1 :=
    fun k p hp ↦ by
      have := hsub₁ k hp
      rw [mem_rectCells] at this ⊢
      have := hused₁_le (stripOf₁ k)
      omega
  have hall_tiles_sub : ∀ i : Fin (placedCols.length + M₁),
      (combinedTiles placedCols tiles₁ i).cellsAt
        (combinedAnchors placedCols anchors₁ i) ⊆ rectBoard n m := by
    intro i
    by_cases him : i.1 < placedCols.length
    · rw [combinedTiles_lt placedCols tiles₁ him, combinedAnchors_lt placedCols anchors₁ him]
      exact hplaced_sub placedCols[i.1] (List.getElem_mem him)
    · rw [combinedTiles_ge placedCols tiles₁ him, combinedAnchors_ge placedCols anchors₁ him]
      let k : Fin M₁ := ⟨i.1 - placedCols.length, by omega⟩
      have hmem_s :
          (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[(stripOf₁ k).1] ∈ allStrips :=
        (List.mem_filter.mp (by rw [← keptStrips]; exact List.getElem_mem (stripOf₁ k).2)).1
      exact (hsub₁_strip k).trans (hall_sub _ hmem_s)
  have hall_tiles_disj : ∀ i₁ i₂ : Fin (placedCols.length + M₁), i₁ ≠ i₂ →
      Disjoint
        ((combinedTiles placedCols tiles₁ i₁).cellsAt (combinedAnchors placedCols anchors₁ i₁))
        ((combinedTiles placedCols tiles₁ i₂).cellsAt
          (combinedAnchors placedCols anchors₁ i₂)) := by
    intro i₁ i₂ hne
    by_cases h1 : i₁.1 < placedCols.length <;> by_cases h2 : i₂.1 < placedCols.length
    · rw [combinedTiles_lt placedCols tiles₁ h1, combinedAnchors_lt placedCols anchors₁ h1,
        combinedTiles_lt placedCols tiles₁ h2, combinedAnchors_lt placedCols anchors₁ h2]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hplaced_pair i₁.1 i₂.1 h1 h2 hlt
      · exact (List.pairwise_iff_getElem.mp hplaced_pair i₂.1 i₁.1 h2 h1 hlt).symm
    · rw [combinedTiles_lt placedCols tiles₁ h1, combinedAnchors_lt placedCols anchors₁ h1,
        combinedTiles_ge placedCols tiles₁ h2, combinedAnchors_ge placedCols anchors₁ h2]
      let k₂ : Fin M₁ := ⟨i₂.1 - placedCols.length, by omega⟩
      have hs_mem :
          (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[(stripOf₁ k₂).1] ∈ allStrips :=
        (List.mem_filter.mp (by rw [← keptStrips]; exact List.getElem_mem (stripOf₁ k₂).2)).1
      exact (hdisj_cross placedCols[i₁.1] (List.getElem_mem h1) _ hs_mem).mono_right
        (hsub₁_strip k₂)
    · rw [combinedTiles_ge placedCols tiles₁ h1, combinedAnchors_ge placedCols anchors₁ h1,
        combinedTiles_lt placedCols tiles₁ h2, combinedAnchors_lt placedCols anchors₁ h2]
      let k₁ : Fin M₁ := ⟨i₁.1 - placedCols.length, by omega⟩
      have hs_mem :
          (keptStrips (nuParam (m ^ 2) (T ⟨0, hm_pos⟩)) allStrips)[(stripOf₁ k₁).1] ∈ allStrips :=
        (List.mem_filter.mp (by rw [← keptStrips]; exact List.getElem_mem (stripOf₁ k₁).2)).1
      exact (hdisj_cross placedCols[i₂.1] (List.getElem_mem h2) _
        hs_mem).symm.mono_left (hsub₁_strip k₁)
    · rw [combinedTiles_ge placedCols tiles₁ h1, combinedAnchors_ge placedCols anchors₁ h1,
        combinedTiles_ge placedCols tiles₁ h2, combinedAnchors_ge placedCols anchors₁ h2]
      exact hdisj₁ ⟨i₁.1 - placedCols.length, by omega⟩ ⟨i₂.1 - placedCols.length, by omega⟩
        (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  have hcomp := complete_tiling_with_unit_squares
    (combinedTiles placedCols tiles₁) (combinedAnchors placedCols anchors₁)
    hall_tiles_sub hall_tiles_disj
  have hcanon_all :
      Multiset.ofList
        (List.ofFn fun i : Fin (placedCols.length + M₁) ↦
          CanonRect.ofRectTile (combinedTiles placedCols tiles₁ i)) =
        ∑ a : Fin m, (lam a).1.2.parts.map
          (mkCanon (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1)) := by
    have hsplit :
        (List.ofFn fun i : Fin (placedCols.length + M₁) ↦
          CanonRect.ofRectTile (combinedTiles placedCols tiles₁ i)) =
        (placedCols.map fun e ↦ CanonRect.ofRectTile e.1) ++
          (List.ofFn fun i : Fin M₁ ↦ CanonRect.ofRectTile (tiles₁ i)) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      by_cases him : i < placedCols.length
      · rw [combinedTiles_lt placedCols tiles₁ him,
          List.getElem_append_left (by simp only [List.length_map]; exact him)]
        simp
      · rw [combinedTiles_ge placedCols tiles₁ him,
          List.getElem_append_right (by simp only [List.length_map]; omega)]
        simp
    have hcanon₁ :
        Multiset.ofList (List.ofFn fun i : Fin M₁ ↦ CanonRect.ofRectTile (tiles₁ i)) =
          (lam ⟨0, hm_pos⟩).1.2.parts.map (mkCanon 1) := by
      have hlist : (List.ofFn fun i : Fin M₁ ↦ CanonRect.ofRectTile (tiles₁ i)) =
          (List.ofFn fun i : Fin M₁ ↦ (tiles₁ i).width).map (mkCanon 1) := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        have hiM : i < M₁ := by simpa using hi₁
        simp only [List.getElem_ofFn, List.getElem_map]
        exact ofRectTile_eq_mkCanon (hh₁_eq ⟨i, hiM⟩) (tiles₁ ⟨i, hiM⟩).width_pos
      change ((List.ofFn fun i : Fin M₁ ↦ CanonRect.ofRectTile (tiles₁ i) :
          List CanonRect) : Multiset CanonRect) = _
      rw [hlist, ← Multiset.map_coe, hws₁_eq]
    change ((List.ofFn fun i : Fin (placedCols.length + M₁) ↦
        CanonRect.ofRectTile (combinedTiles placedCols tiles₁ i) :
        List CanonRect) : Multiset CanonRect) = _
    rw [hsplit, ← Multiset.coe_add, hplaced_canon, hcanon₁, add_comm]
    rw [sum_fin_eq_zero_add_succ hm_pos]
    congr 1
  have harea_all :
      (∑ i : Fin (placedCols.length + M₁),
        (combinedTiles placedCols tiles₁ i).width *
          (combinedTiles placedCols tiles₁ i).height) =
        ∑ a : Fin m, (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1) * (lam a).1.1 := by
    have hsum_eq :
        (∑ i : Fin (placedCols.length + M₁),
          (combinedTiles placedCols tiles₁ i).width *
            (combinedTiles placedCols tiles₁ i).height) =
        ((Multiset.ofList (List.ofFn fun i : Fin (placedCols.length + M₁) ↦
          CanonRect.ofRectTile (combinedTiles placedCols tiles₁ i))).map CanonRect.area).sum := by
      rw [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn]
      simp [CanonRect.area_ofRectTile]
    rw [hsum_eq, hcanon_all, multiset_sum_map_finset_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Multiset.map_map]
    by_cases ha0 : (a : ℕ) = 0
    · have hcongr : (lam a).1.2.parts.map
          (CanonRect.area ∘ mkCanon (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1)) =
          (lam a).1.2.parts.map (fun b ↦ 1 * b) := by
        refine Multiset.map_congr rfl fun b hb ↦ ?_
        have hb_ge := (mem_familyA_iff.mp (lam a).2).2 b hb
        rw [partA_def] at hb_ge
        simp only [ha0, ↓reduceIte] at hb_ge
        simp only [Function.comp_def, ha0, ↓reduceIte]
        exact mkCanon_area Nat.one_pos (by omega)
      rw [hcongr, Multiset.sum_map_mul_left, Multiset.map_id', (lam a).1.2.parts_sum]
      simp [ha0]
    · have hcongr : (lam a).1.2.parts.map
          (CanonRect.area ∘ mkCanon (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1)) =
          (lam a).1.2.parts.map (fun b ↦ (a.1 + 1) * b) := by
        refine Multiset.map_congr rfl fun b hb ↦ ?_
        have hb_ge := (mem_familyA_iff.mp (lam a).2).2 b hb
        rw [partA_def] at hb_ge
        simp only [ha0, ↓reduceIte] at hb_ge
        simp only [Function.comp_def, ha0, ↓reduceIte]
        exact mkCanon_area (by omega) hb_ge.1
      rw [hcongr, Multiset.sum_map_mul_left, Multiset.map_id', (lam a).1.2.parts_sum]
      simp [ha0]
  rw [hcanon_all, harea_all, mul_comm n m] at hcomp
  rw [lowerBoundMultiset_eq_mkCanon]
  exact isRectPartition_comm hcomp

private lemma isRectPartition_lowerBoundMultiset {m n : ℕ} (hm : 2 ≤ m)
    (T c : Fin m → ℕ)
    (hc_sum : (∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a) ≤ n)
    (hcap_col : ∀ a : Fin m, 1 ≤ (a : ℕ) →
      sigmaParam (m ^ 2) (T a) + (m / (a.1 + 1)) * nuParam (m ^ 2) (T a) ≤
        (m / (a.1 + 1)) * c a)
    (hT_one_le : T ⟨0, by omega⟩ +
      (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ m * n)
    (hsigma_one : sigmaParam (m ^ 2) (T ⟨0, by omega⟩) +
      m ^ 2 * nuParam (m ^ 2) (T ⟨0, by omega⟩) ≤ T ⟨0, by omega⟩)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)}) :
    IsRectPartition m n (lowerBoundMultiset m n T lam) := by
  obtain ⟨placedCols, allStrips, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_strip_decomposition hm T c hc_sum hcap_col hT_one_le lam
  exact pack_row_zero_and_complete hm T hsigma_one lam
    placedCols allStrips h1 h2 h3 h4 h5 h6 h7 h8

/-! ### Injective Lower-Bound Packing Map and Product Inequality -/

/-- Explicit injective packing map sending each tuple of restricted partitions
`lam a ∈ familyA (partA m a) (m ^ 2) (T a)` (`0 ≤ a < m`) to a rectangle partition of `m × n`. -/
noncomputable def lowerBoundPack {m n : ℕ} (hm : 2 ≤ m) (T c : Fin m → ℕ)
    (hc_sum : (∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a) ≤ n)
    (hcap_col : ∀ a : Fin m, 1 ≤ (a : ℕ) →
      sigmaParam (m ^ 2) (T a) + (m / (a.1 + 1)) * nuParam (m ^ 2) (T a) ≤
        (m / (a.1 + 1)) * c a)
    (hT_one_le : T ⟨0, by omega⟩ +
      (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ m * n)
    (hsigma_one : sigmaParam (m ^ 2) (T ⟨0, by omega⟩) +
      m ^ 2 * nuParam (m ^ 2) (T ⟨0, by omega⟩) ≤ T ⟨0, by omega⟩)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)}) :
    {P : Multiset CanonRect // IsRectPartition m n P} :=
  ⟨lowerBoundMultiset m n T lam,
    isRectPartition_lowerBoundMultiset hm T c hc_sum hcap_col hT_one_le hsigma_one lam⟩

/-- Underlying multiset of `lowerBoundPack`. -/
@[simp]
theorem lowerBoundPack_val {m n : ℕ} (hm : 2 ≤ m) (T c : Fin m → ℕ)
    (hc_sum : (∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a) ≤ n)
    (hcap_col : ∀ a : Fin m, 1 ≤ (a : ℕ) →
      sigmaParam (m ^ 2) (T a) + (m / (a.1 + 1)) * nuParam (m ^ 2) (T a) ≤
        (m / (a.1 + 1)) * c a)
    (hT_one_le : T ⟨0, by omega⟩ +
      (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ m * n)
    (hsigma_one : sigmaParam (m ^ 2) (T ⟨0, by omega⟩) +
      m ^ 2 * nuParam (m ^ 2) (T ⟨0, by omega⟩) ≤ T ⟨0, by omega⟩)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)}) :
    (lowerBoundPack hm T c hc_sum hcap_col hT_one_le hsigma_one lam).1 =
      lowerBoundMultiset m n T lam := by
  rw [lowerBoundPack]

/-- Injectivity of the lower-bound packing map `lowerBoundPack`. -/
theorem lowerBoundPack_injective {m n : ℕ} (hm : 2 ≤ m) (T c : Fin m → ℕ)
    (hc_sum : (∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a) ≤ n)
    (hcap_col : ∀ a : Fin m, 1 ≤ (a : ℕ) →
      sigmaParam (m ^ 2) (T a) + (m / (a.1 + 1)) * nuParam (m ^ 2) (T a) ≤
        (m / (a.1 + 1)) * c a)
    (hT_one_le : T ⟨0, by omega⟩ +
      (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ m * n)
    (hsigma_one : sigmaParam (m ^ 2) (T ⟨0, by omega⟩) +
      m ^ 2 * nuParam (m ^ 2) (T ⟨0, by omega⟩) ≤ T ⟨0, by omega⟩) :
    Function.Injective
      (lowerBoundPack hm T c hc_sum hcap_col hT_one_le hsigma_one) := by
  intro lam₁ lam₂ h
  have hval := congrArg Subtype.val h
  rw [lowerBoundPack_val, lowerBoundPack_val] at hval
  exact lowerBoundMultiset_injective m n T hval

/-- Product lower bound on `rectPartitionCount`: given admissible target area budgets `T` and
column widths `c` fitting inside an `m × n` board with `2 ≤ m`, the product
`∏ a : Fin m, (familyA (partA m a) (m ^ 2) (T a)).card` is at most `rectPartitionCount m n`. -/
theorem lowerBound_product_le_rectPartitionCount {m n : ℕ} (hm : 2 ≤ m)
    (T c : Fin m → ℕ)
    (hc_sum : (∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a) ≤ n)
    (hcap_col : ∀ a : Fin m, 1 ≤ (a : ℕ) →
      sigmaParam (m ^ 2) (T a) + (m / (a.1 + 1)) * nuParam (m ^ 2) (T a) ≤
        (m / (a.1 + 1)) * c a)
    (hT_one_le : T ⟨0, by omega⟩ +
      (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ m * n)
    (hsigma_one : sigmaParam (m ^ 2) (T ⟨0, by omega⟩) +
      m ^ 2 * nuParam (m ^ 2) (T ⟨0, by omega⟩) ≤ T ⟨0, by omega⟩) :
    ∏ a : Fin m, (familyA (partA m a) (m ^ 2) (T a)).card ≤ rectPartitionCount m n := by
  have hinj := lowerBoundPack_injective hm T c hc_sum hcap_col hT_one_le hsigma_one
  have : Finite {P : Multiset CanonRect // IsRectPartition m n P} :=
    (finite_isRectPartition m n).to_subtype
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_pi] at hle
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  rw [rectPartitionCount_def, Set.ncard_def]
  exact hle

end Papers.arxiv_2608_22955
