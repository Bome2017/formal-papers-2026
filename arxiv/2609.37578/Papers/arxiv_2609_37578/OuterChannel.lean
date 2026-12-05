module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37578.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Projected PID Outer Channel and Integer Moments

Formalizes the first half of the algebraic outer code construction (`subsec:pid-outer`) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`):
labeled-gap words $W_n(z)$ and interleaving $\mathrm{Int}_z(\mu)$ (`ex:marker`), coordinate
projection $\Theta_n$, masking/relabeling $\Lambda_{\delta,E}$, projected outer ball
$\mathcal{T}_{\le t}(z)$ (`lem:pid-projection`, `ex:projection`), and integer moments
$H_{r,t}(z)$ with the constant parent-list bound $P_{r,t}$ (`lem:outer-parent-list`).
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

/-! ### 0. Compact List and Finset Helpers -/

/-- Sum over `List.range k` rewritten as a `Finset.range k` sum. -/
lemma list_sum_map_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ a ∈ Finset.range k, f a := by
  induction k with | zero => simp | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma ofFn_subseq_eq_filter {α : Type*} {m : ℕ} (S : Finset (Fin m)) (f : Fin m → α) :
    List.ofFn (subseq f S) = ((List.finRange m).filter (fun i ↦ decide (i ∈ S))).map f := by
  have hsort : S.sort (· ≤ ·) = (List.finRange m).filter (fun i ↦ decide (i ∈ S)) :=
    ((List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·))
      ((List.nodup_finRange m).filter _)).mpr fun i ↦ by simp).eq_of_pairwise'
        (S.pairwise_sort (· ≤ ·)) (((List.pairwise_lt_finRange m).filter _).imp le_of_lt)
  rw [← hsort, List.ofFn_eq_map, ← Finset.listMap_orderEmbOfFin_finRange S rfl, List.map_map]; rfl

/-- Filter characterization of `delSIDList` over `List.finRange`. -/
lemma delSIDList_eq_filter {α : Type*} {m : ℕ} (I : Finset (Fin m)) (f : Fin m → α) :
    delSIDList I f = ((List.finRange m).filter (fun i ↦ decide (i ∉ I))).map f := by
  rw [delSIDList_eq_ofFn_subseq, ofFn_subseq_eq_filter]; simp

private lemma filterSeq_eq_ofFn_subseq {α : Type*} {m : ℕ} (f : Fin m → α) (P : α → Prop)
    [DecidablePred P] :
    filterSeq f P = List.ofFn (subseq f (Finset.univ.filter fun i : Fin m ↦ P (f i))) := by
  rw [ofFn_subseq_eq_filter, filterSeq_def, List.ofFn_eq_map, List.filter_map]; simp; rfl

/-- Cardinality of `{i : Fin m | i.val < k}` equals `k` for `k ≤ m`. -/
lemma card_fin_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val < k).card = k := by
  rw [show (Finset.univ.filter fun i : Fin m ↦ i.val < k) =
      (Finset.univ : Finset (Fin k)).image (Fin.castLE hk) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩,
    Finset.card_image_of_injective _ (Fin.castLE_injective hk),
    Finset.card_univ, Fintype.card_fin]

/-- Pulling back a `Finset.filter` along `orderEmbOfFin` preserves cardinality. -/
lemma card_filter_orderEmbOfFin {α : Type*} [LinearOrder α] {k : ℕ} (S : Finset α)
    (hS : S.card = k) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin k ↦ P (S.orderEmbOfFin hS i)).card = (S.filter P).card := by
  rw [← Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective]; congr 1; ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hi, h⟩ ↦ ⟨h ▸ Finset.orderEmbOfFin_mem S hS _, h ▸ hi⟩, fun ⟨ha, hP⟩ ↦ ?_⟩
  let i := (S.orderIsoOfFin hS).symm ⟨a, ha⟩
  have hi : S.orderEmbOfFin hS i = a :=
    congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply _)
  exact ⟨i, hi ▸ hP, hi⟩

/-- The number of elements of `S` strictly smaller than `a ∈ S` equals its `orderIsoOfFin` rank. -/
lemma card_filter_lt_eq_rank {α : Type*} [LinearOrder α] (S : Finset α) {a : α}
    (ha : a ∈ S) : (S.filter (· < a)).card = ((S.orderIsoOfFin rfl).symm ⟨a, ha⟩).val := by
  set i₀ := (S.orderIsoOfFin rfl).symm ⟨a, ha⟩
  have hi₀ : S.orderEmbOfFin rfl i₀ = a :=
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
  rw [← card_filter_orderEmbOfFin S rfl (· < a), ← card_fin_filter_lt (m := S.card) i₀.isLt.le]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hi₀, (S.orderEmbOfFin rfl).lt_iff_lt, Fin.lt_def]

private lemma card_filter_rank_lt {α : Type*} [LinearOrder α] (S : Finset α) {δ : ℕ}
    (hδ : δ ≤ S.card) : (S.filter fun a ↦ (S.filter (· < a)).card < δ).card = δ := by
  rw [← card_filter_orderEmbOfFin S rfl]
  refine (congrArg Finset.card ?_).trans (card_fin_filter_lt (m := S.card) hδ)
  ext i
  have hval : ((S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl i,
      Finset.orderEmbOfFin_mem S rfl i⟩).val = i.val :=
    congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    card_filter_lt_eq_rank S (Finset.orderEmbOfFin_mem S rfl i), hval]

/-! ### 1. Canonical Labeled-Gap Words and Systematic Interleaving (`ex:marker`) -/

/-- Outer alphabet: `none` for data placeholder $D$, `some j` for 0-indexed marker $j$. -/
abbrev OuterSym : Type := Option ℕ

/-- Count of an `OuterSym` in `List.ofFn f` equals the filtered cardinality. -/
lemma count_ofFn_outer {m : ℕ} (f : Fin m → OuterSym) (x : OuterSym) :
    (List.ofFn f).count x = (Finset.univ.filter fun i : Fin m ↦ f i = x).card := by
  have h1 : (List.ofFn f).count x = ((List.finRange m).filter fun i ↦ f i == x).length := by
    rw [List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]; rfl
  rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]; congr 1; ext i; simp

private lemma count_take_ofFn_outer {m : ℕ} (f : Fin m → OuterSym) (k : ℕ) (hk : k ≤ m)
    (x : OuterSym) : ((List.ofFn f).take k).count x =
      (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ f i = x).card := by
  rw [show (List.ofFn f).take k = List.ofFn fun i : Fin k ↦ f (Fin.castLE hk i) from
      List.ext_getElem (by simp [hk]) fun _ _ _ ↦ by simp,
    count_ofFn_outer, ← Finset.card_image_of_injective _ (Fin.castLE_injective hk)]
  congr 1; ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨h ▸ a.isLt, h ▸ ha⟩, fun ⟨hlt, hf⟩ ↦ ⟨⟨i.val, hlt⟩, hf, rfl⟩⟩

/-- Single gap-step block emitted at $a \in \{0, \dots, n\}$ in $W_n(z)$. -/
def gapBlock (n r : ℕ) (z : Fin r → Fin (n + 1)) (a : ℕ) : List OuterSym :=
  ((List.finRange r).filter (fun j : Fin r ↦ decide ((z j).val = a))).map
    (fun j : Fin r ↦ some j.val) ++ if a < n then [none] else []

/-- Canonical labeled-gap word $W_n(z)$ placing markers $j$ with $z_j = a$ before the $a$-th $D$. -/
def gapWord (n r : ℕ) (z : Fin r → Fin (n + 1)) : List OuterSym :=
  (List.range (n + 1)).flatMap (gapBlock n r z)

private lemma count_none_gapBlock (n r : ℕ) (z : Fin r → Fin (n + 1)) (a : ℕ) :
    (gapBlock n r z a).count none = if a < n then 1 else 0 := by
  rw [gapBlock, List.count_append, List.count_eq_zero.mpr (by simp), zero_add]; split_ifs <;> simp

private lemma count_some_gapBlock (n r : ℕ) (z : Fin r → Fin (n + 1)) (a m : ℕ) :
    (gapBlock n r z a).count (some m) =
      if hm : m < r then if (z ⟨m, hm⟩).val = a then 1 else 0 else 0 := by
  rw [gapBlock, List.count_append, show (if a < n then ([none] : List OuterSym) else []).count
    (some m) = 0 by split_ifs <;> simp, add_zero]
  have hnd : (((List.finRange r).filter (fun j : Fin r ↦ decide ((z j).val = a))).map
      (fun j : Fin r ↦ (some j.val : OuterSym))).Nodup :=
    ((List.nodup_finRange r).filter _).map fun _ _ h ↦ Fin.ext (Option.some.inj h)
  split_ifs with hm hz
  · exact List.count_eq_one_of_mem hnd (List.mem_map.mpr ⟨⟨m, hm⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hz]⟩, rfl⟩)
  · exact List.count_eq_zero.mpr fun hmem ↦ by
      rcases List.mem_map.mp hmem with ⟨j, hj, hjeq⟩
      exact hz ((Fin.ext (Option.some.inj hjeq) : j = ⟨m, hm⟩) ▸
        of_decide_eq_true (List.mem_filter.mp hj).2)
  · exact List.count_eq_zero.mpr fun hmem ↦ by
      rcases List.mem_map.mp hmem with ⟨j, _, hjeq⟩; exact hm (Option.some.inj hjeq ▸ j.isLt)

/-- The canonical labeled-gap word $W_n(z)$ has length $n + r$. -/
@[simp] theorem length_gapWord (n r : ℕ) (z : Fin r → Fin (n + 1)) :
    (gapWord n r z).length = n + r := by
  rw [gapWord, List.length_flatMap, list_sum_map_range]
  have hblk : ∀ a, (gapBlock n r z a).length =
      (Finset.univ.filter fun j : Fin r ↦ (z j).val = a).card + if a < n then 1 else 0 := fun a ↦ by
    simp only [gapBlock, List.length_append, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _),
      show ((List.finRange r).filter fun j : Fin r ↦ decide ((z j).val = a)).toFinset =
        Finset.univ.filter fun j : Fin r ↦ (z j).val = a by ext j; simp,
      show (if a < n then ([none] : List OuterSym) else []).length =
        if a < n then 1 else 0 by split_ifs <;> simp]
  simp_rw [hblk, Finset.sum_add_distrib]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin r ↦ (z j).val)
    (s := Finset.univ) (t := Finset.range (n + 1)) fun j _ ↦ Finset.mem_range.mpr (z j).isLt
  have hnone : ∑ a ∈ Finset.range (n + 1), (if a < n then 1 else 0) = n := by
    rw [Finset.sum_range_succ,
      Finset.sum_congr rfl (g := fun _ ↦ 1) fun a ha ↦ by simp [Finset.mem_range.mp ha]]; simp
  simp only [Finset.card_univ, Fintype.card_fin] at hpart; rw [← hpart, hnone, Nat.add_comm]

/-- The word $W_n(z)$ contains exactly $n$ copies of the data placeholder $D$ (`none`). -/
@[simp] theorem count_none_gapWord (n r : ℕ) (z : Fin r → Fin (n + 1)) :
    (gapWord n r z).count none = n := by
  rw [gapWord, List.count_flatMap, list_sum_map_range]
  simp only [Function.comp_apply, count_none_gapBlock]
  rw [Finset.sum_range_succ,
    Finset.sum_congr rfl (g := fun _ ↦ 1) fun a ha ↦ by simp [Finset.mem_range.mp ha]]; simp

/-- Each marker label `j < r` occurs once in $W_n(z)$, and labels `j ≥ r` do not occur. -/
@[simp] theorem count_some_gapWord (n r : ℕ) (z : Fin r → Fin (n + 1)) (m : ℕ) :
    (gapWord n r z).count (some m) = if m < r then 1 else 0 := by
  rw [gapWord, List.count_flatMap, list_sum_map_range]
  simp only [Function.comp_apply, count_some_gapBlock]
  by_cases hm : m < r
  · simp [hm, Finset.sum_ite_eq, (z ⟨m, hm⟩).isLt]
  · simp [hm]

/-- Functional view of $W_n(z)$ indexed by `Fin (n + r)`. -/
def gapWordFn {n r : ℕ} (z : Fin r → Fin (n + 1)) : Fin (n + r) → OuterSym :=
  fun p ↦ (gapWord n r z)[p.val]'(by rw [length_gapWord]; exact p.isLt)

/-- `List.ofFn (gapWordFn z)` recovers `gapWord n r z`. -/
lemma ofFn_gapWordFn {n r : ℕ} (z : Fin r → Fin (n + 1)) :
    List.ofFn (gapWordFn z) = gapWord n r z :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [gapWordFn]

/-- Every marker symbol appearing in `gapWordFn z` has label strictly less than `r`. -/
lemma gapWordFn_some_lt {n r : ℕ} (z : Fin r → Fin (n + 1)) {p : Fin (n + r)} {m : ℕ}
    (hp : gapWordFn z p = some m) : m < r := by
  have hpos : 0 < (gapWord n r z).count (some m) :=
    List.count_pos_iff.mpr (by rw [← ofFn_gapWordFn z]; exact List.mem_ofFn.mpr ⟨p, hp⟩)
  rw [count_some_gapWord] at hpos; split_ifs at hpos with hm
  · exact hm
  · exact absurd hpos (Nat.lt_irrefl 0)

/-- Each marker label appears at a unique position of `gapWordFn z`. -/
lemma gapWordFn_some_injective {n r : ℕ} (z : Fin r → Fin (n + 1)) {p q : Fin (n + r)} {m : ℕ}
    (hp : gapWordFn z p = some m) (hq : gapWordFn z q = some m) : p = q := by
  have hcard : (Finset.univ.filter fun i : Fin (n + r) ↦ gapWordFn z i = some m).card = 1 := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_some_gapWord]; simp [gapWordFn_some_lt z hp]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  exact (Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)).trans
    (Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).symm

/-- Unique position of marker `j` inside `gapWordFn z`. -/
def markerPos {n r : ℕ} (z : Fin r → Fin (n + 1)) (j : Fin r) : Fin (n + r) :=
  ⟨(gapWord n r z).idxOf (some j.val), by
    have hmem : some j.val ∈ gapWord n r z :=
      List.count_pos_iff.mp (by
        rw [count_some_gapWord, ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h]; exact Nat.one_pos)
    have hlt := List.idxOf_lt_length_of_mem hmem
    rwa [length_gapWord] at hlt⟩

/-- Evaluation of `gapWordFn z` at `markerPos z j` yields `some j.val`. -/
@[simp] lemma gapWordFn_markerPos {n r : ℕ} (z : Fin r → Fin (n + 1)) (j : Fin r) :
    gapWordFn z (markerPos z j) = some j.val :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem
    (List.count_pos_iff.mp (by
      rw [count_some_gapWord, ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h]; exact Nat.one_pos)))

/-- `gapWordFn z p = some j.val` iff `p = markerPos z j`. -/
lemma gapWordFn_eq_some_iff {n r : ℕ} (z : Fin r → Fin (n + 1)) (p : Fin (n + r))
    (j : Fin r) : gapWordFn z p = some j.val ↔ p = markerPos z j :=
  ⟨fun h ↦ gapWordFn_some_injective z h (gapWordFn_markerPos z j),
    fun h ↦ h ▸ gapWordFn_markerPos z j⟩

/-- `markerPos z` is injective on marker labels. -/
lemma markerPos_injective {n r : ℕ} (z : Fin r → Fin (n + 1)) :
    Function.Injective (markerPos z) := fun _ _ h ↦
  Fin.ext (Option.some.inj ((gapWordFn_markerPos z _).symm.trans (h ▸ gapWordFn_markerPos z _)))

/-- Exact preceding-placeholder count: the number of `none`s before marker `j` in $W_n(z)$
equals $z_j$. -/
theorem count_none_take_of_gapWord_getElem {n r : ℕ} (z : Fin r → Fin (n + 1)) (j : Fin r)
    {p : ℕ} (hp : p < (gapWord n r z).length) (hget : (gapWord n r z)[p] = some j.val) :
    ((gapWord n r z).take p).count none = (z j).val := by
  have hp_idx : p = (gapWord n r z).idxOf (some j.val) :=
    congrArg Fin.val ((gapWordFn_eq_some_iff z ⟨p, by rwa [length_gapWord] at hp⟩ j).mp hget)
  set a := (z j).val; have ha : a < n + 1 := (z j).isLt
  have hrange : List.range (n + 1) = List.range a ++ a :: (List.range (n - a)).map (a + 1 + ·) := by
    rw [show n + 1 = a + (n - a + 1) by omega, List.range_add, List.range_succ_eq_map,
      List.map_cons, List.map_map]; simp [Function.comp_def]; omega
  set pref := (List.range a).flatMap (gapBlock n r z)
  set mid := ((List.finRange r).filter (fun k : Fin r ↦ decide ((z k).val = a))).map
    (fun k : Fin r ↦ (some k.val : OuterSym))
  set tail := (if a < n then ([none] : List OuterSym) else []) ++
    ((List.range (n - a)).map (a + 1 + ·)).flatMap (gapBlock n r z)
  have hdecomp : gapWord n r z = pref ++ (mid ++ tail) := by
    rw [gapWord, hrange, List.flatMap_append, List.flatMap_cons]; simp [pref, mid, tail, gapBlock]
  have hnot : some j.val ∉ pref := fun hm ↦ by
    rcases List.mem_flatMap.mp hm with ⟨b, hb, hmb⟩
    have hpos := List.count_pos_iff.mpr hmb; rw [count_some_gapBlock] at hpos
    simp [j.isLt, show (z j).val ≠ b by have := List.mem_range.mp hb; omega] at hpos
  have hmem : some j.val ∈ mid :=
    List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [a]⟩, rfl⟩
  have hmid0 : (mid.take (mid.idxOf (some j.val))).count none = 0 :=
    List.count_eq_zero.mpr fun hm ↦ by have := List.mem_of_mem_take hm; simp [mid] at this
  rw [hp_idx, hdecomp, List.idxOf_append_of_notMem hnot, List.idxOf_append_of_mem hmem,
    List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.take_append_of_le_length (List.idxOf_lt_length_of_mem hmem).le, List.count_append,
    hmid0, add_zero, List.count_flatMap, list_sum_map_range]
  simp only [Function.comp_apply, count_none_gapBlock]
  rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun b hb ↦ by
    simp [show b < n by have := Finset.mem_range.mp hb; omega]]; simp

/-- Number of `none`s strictly preceding position `p` in `gapWord n r z`. -/
lemma count_none_take_gapWord {n r : ℕ} (z : Fin r → Fin (n + 1)) (p : Fin (n + r)) :
    ((gapWord n r z).take p.val).count none =
      ((Finset.univ.filter fun i : Fin (n + r) ↦ gapWordFn z i = none).filter (· < p)).card := by
  rw [← ofFn_gapWordFn z, count_take_ofFn_outer _ p.val (by omega)]; congr 1; ext i; simp [and_comm]

/-- A data-placeholder position `p` in $W_n(z)$ has strictly fewer than $n$ preceding `none`s. -/
lemma count_none_take_lt_of_eq_none {n r : ℕ} (z : Fin r → Fin (n + 1)) {p : Fin (n + r)}
    (hw : gapWordFn z p = none) : ((gapWord n r z).take p.val).count none < n := by
  have hScard : (Finset.univ.filter fun i : Fin (n + r) ↦ gapWordFn z i = none).card = n := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
  rw [count_none_take_gapWord]
  refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ by
      have hp : p ∈ Finset.univ.filter fun i : Fin (n + r) ↦ gapWordFn z i = none :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [← heq] at hp; exact (Finset.mem_filter.mp hp).2.ne rfl⟩)).trans_eq hScard

/-- Underlying function of $\mathrm{Int}_z(\mu)$: substitutes `μ` into `none`s and `n + j` into
`some j`. -/
def interleaveFun {n r : ℕ} (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n))
    (p : Fin (n + r)) : Fin (n + r) :=
  match hw : gapWordFn z p with
  | none =>
    (μ ⟨((gapWord n r z).take p.val).count none, count_none_take_lt_of_eq_none z hw⟩).castAdd r
  | some m => ⟨n + m, by have := gapWordFn_some_lt z hw; omega⟩

/-- Value of `interleaveFun z μ p` at a data-placeholder position (`gapWordFn z p = none`). -/
lemma interleaveFun_of_none {n r : ℕ} (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n))
    {p : Fin (n + r)} (hw : gapWordFn z p = none) :
    interleaveFun z μ p = (μ ⟨((gapWord n r z).take p.val).count none,
      count_none_take_lt_of_eq_none z hw⟩).castAdd r := by
  unfold interleaveFun; split
  · rfl
  · rename_i h; rw [hw] at h; cases h

/-- Value of `interleaveFun z μ p` at a marker position (`gapWordFn z p = some m`). -/
lemma interleaveFun_of_some {n r : ℕ} (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n))
    {p : Fin (n + r)} {m : ℕ} (hw : gapWordFn z p = some m) :
    (interleaveFun z μ p).val = n + m := by unfold interleaveFun; split <;> simp_all

/-- Injectivity of the systematic interleaving map `interleaveFun z μ`. -/
theorem interleaveFun_injective {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) : Function.Injective (interleaveFun z μ) := by
  intro p q hpq; cases hp : gapWordFn z p <;> cases hq : gapWordFn z q
  · rw [interleaveFun_of_none z μ hp, interleaveFun_of_none z μ hq] at hpq
    have heq := congrArg Fin.val (μ.injective (Fin.castAdd_injective n r hpq)); dsimp only at heq
    set S := Finset.univ.filter fun i : Fin (n + r) ↦ gapWordFn z i = none
    rw [count_none_take_gapWord, count_none_take_gapWord,
      card_filter_lt_eq_rank S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩),
      card_filter_lt_eq_rank S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)] at heq
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective (Fin.ext heq))
  · have h := congrArg Fin.val hpq
    rw [interleaveFun_of_none z μ hp, interleaveFun_of_some z μ hq] at h; simp at h; omega
  · have h := congrArg Fin.val hpq
    rw [interleaveFun_of_some z μ hp, interleaveFun_of_none z μ hq] at h; simp at h; omega
  · have h := congrArg Fin.val hpq
    rw [interleaveFun_of_some z μ hp, interleaveFun_of_some z μ hq] at h
    exact gapWordFn_some_injective z hp (Nat.add_left_cancel h ▸ hq)

/-- Systematic interleaving permutation $\mathrm{Int}_z(\mu) \in \mathcal{S}_{n+r}$. -/
noncomputable def interleavePerm {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + r)) :=
  Equiv.ofBijective (interleaveFun z μ)
    (Finite.injective_iff_bijective.mp (interleaveFun_injective z μ))

/-- Evaluation of `interleavePerm` agrees with `interleaveFun`. -/
@[simp] lemma interleavePerm_apply {n r : ℕ} (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n))
    (p : Fin (n + r)) : interleavePerm z μ p = interleaveFun z μ p := rfl

/-- Position `p` in `interleavePerm z μ` holds a data value `< n` iff `gapWordFn z p = none`. -/
lemma interleavePerm_lt_iff {n r : ℕ} (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n))
    (p : Fin (n + r)) : (interleavePerm z μ p).val < n ↔ gapWordFn z p = none := by
  rw [interleavePerm_apply]; cases hw : gapWordFn z p with
  | none => rw [interleaveFun_of_none z μ hw]; simp
  | some _ => rw [interleaveFun_of_some z μ hw]; simp

/-- Deleting markers $\{n, \dots, n+r-1\}$ from $\mathrm{Int}_z(\mu)$ recovers $\mu$. -/
theorem filterSeq_interleavePerm {n r : ℕ} (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n)) :
    filterSeq (interleavePerm z μ) (fun a : Fin (n + r) ↦ a.val < n) =
      (List.ofFn μ).map (Fin.castAdd r) := by
  rw [filterSeq_eq_ofFn_subseq]
  set S := Finset.univ.filter fun p : Fin (n + r) ↦ (interleavePerm z μ p).val < n
  have hS_eq : S = Finset.univ.filter fun p : Fin (n + r) ↦ gapWordFn z p = none := by
    ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, interleavePerm_lt_iff]
  have hScard : S.card = n := by rw [hS_eq, ← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
  refine List.ext_getElem (by simp [List.length_ofFn, hScard]) fun k hk₁ _ ↦ ?_
  have hkS : k < S.card := by simpa using hk₁
  rw [List.getElem_ofFn, subseq_apply, List.getElem_map, List.getElem_ofFn]
  set p := S.orderEmbOfFin rfl ⟨k, hkS⟩; have hpS := Finset.orderEmbOfFin_mem S rfl ⟨k, hkS⟩
  have hcnt : ((gapWord n r z).take p.val).count none = k := by
    rw [count_none_take_gapWord, ← hS_eq, card_filter_lt_eq_rank S hpS]
    exact congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply ⟨k, hkS⟩)
  rw [interleavePerm_apply,
    interleaveFun_of_none z μ ((interleavePerm_lt_iff z μ p).mp (Finset.mem_filter.mp hpS).2)]
  exact congrArg (Fin.castAdd r ∘ μ) (Fin.ext hcnt)

/-- Any encoder $\mu \mapsto \mathrm{Int}_{z(\mu)}(\mu)$ is full-systematic. -/
theorem isFullSystematic_interleavePerm {n r : ℕ}
    (zFn : Equiv.Perm (Fin n) → (Fin r → Fin (n + 1))) :
    IsFullSystematic (fun μ ↦ interleavePerm (zFn μ) μ) :=
  isFullSystematic_of_filterSeq fun μ ↦ filterSeq_interleavePerm (zFn μ) μ

/-! ### 2. Projected PID Outer Channel and Lemma `lem:pid-projection` -/

/-- Coordinate projection $\Theta_n(y)$ (`eq:theta-projection`). -/
def thetaProj (n : ℕ) {k : ℕ} (y : Equiv.Perm (Fin k)) : List OuterSym :=
  List.ofFn fun i : Fin k ↦ if (y i).val < n then none else some ((y i).val - n)

/-- Length of `thetaProj n y` equals the permutation length `k`. -/
@[simp] lemma length_thetaProj (n : ℕ) {k : ℕ} (y : Equiv.Perm (Fin k)) :
    (thetaProj n y).length = k := by simp [thetaProj]

/-- `thetaProj` is invariant under length-cast conjugation `finCongr`. -/
lemma thetaProj_permCongr (n : ℕ) {k₁ k₂ : ℕ} (h : k₁ = k₂) (y : Equiv.Perm (Fin k₁)) :
    thetaProj n ((finCongr h).permCongr y) = thetaProj n y := by
  subst h; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [thetaProj]

/-- Applying $\Theta_n$ to $\mathrm{Int}_z(\mu)$ recovers $W_n(z)$ identically. -/
theorem gapWord_of_interleavePerm {n r : ℕ} (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n)) :
    thetaProj n (interleavePerm z μ) = gapWord n r z := by
  rw [← ofFn_gapWordFn z]; refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [thetaProj, List.getElem_ofFn, interleavePerm_apply]
  cases hw : gapWordFn z ⟨i, by simpa using hi₁⟩ with
  | none =>
    have hlt : (interleaveFun z μ ⟨i, by simpa using hi₁⟩).val < n := by
      rw [interleaveFun_of_none z μ hw]; simp
    simp [hlt]
  | some m => simp [interleaveFun_of_some z μ hw]

/-- Example `ex:marker` (`pid.tex:140-142`): $W_4(z)$ and $\mathrm{Int}_z(\mu)$ for
$z = (0, 2, 2, 4)$ and $\mu = (3, 1, 4, 2)$. -/
theorem example_marker :
    let z : Fin 4 → Fin 5 := ![0, 2, 2, 4]
    let μ : Equiv.Perm (Fin 4) :=
      { toFun := ![2, 0, 3, 1], invFun := ![1, 3, 0, 2],
        left_inv := by decide, right_inv := by decide }
    gapWord 4 4 z = [some 0, none, none, some 1, some 2, none, none, some 3] ∧
      List.ofFn (interleavePerm z μ) = ([4, 2, 0, 5, 6, 3, 1, 7] : List (Fin 8)) ∧
      filterSeq (interleavePerm z μ) (fun a : Fin 8 ↦ a.val < 4) =
        (List.ofFn μ).map (Fin.castAdd 4) := by
  intro z μ
  exact ⟨by decide, by change List.ofFn (interleaveFun z μ) = _; decide,
    filterSeq_interleavePerm z μ⟩

/-- Symbol-level masking and relabeling map for $\Lambda_{\delta, E}$. -/
def maskAndRelabelSym {r : ℕ} (δ : ℕ) (E : Finset (Fin r)) : OuterSym → OuterSym
  | none => none
  | some m =>
    if hm : m < r then
      let j : Fin r := ⟨m, hm⟩
      if j ∈ Eᶜ then
        let k := (Eᶜ.filter (· < j)).card
        if k < δ then none else some (k - δ)
      else none
    else none

/-- Masking and relabeling operator $\Lambda_{\delta, E}$ on outer words, shared by the PID, SID,
and multipermutation outer reductions. -/
def maskAndRelabel {r : ℕ} (δ : ℕ) (E : Finset (Fin r)) (w : List OuterSym) : List OuterSym :=
  w.map (maskAndRelabelSym δ E)

/-- Definitional unfolding lemma for `maskAndRelabel`. -/
lemma maskAndRelabel_def {r : ℕ} (δ : ℕ) (E : Finset (Fin r)) (w : List OuterSym) :
    maskAndRelabel δ E w = w.map (maskAndRelabelSym δ E) := rfl

/-- `maskAndRelabel` preserves list length. -/
@[simp] lemma length_maskAndRelabel {r : ℕ} (δ : ℕ) (E : Finset (Fin r)) (w : List OuterSym) :
    (maskAndRelabel δ E w).length = w.length := by simp [maskAndRelabel]

/-- Set of marker labels deleted from $W_n(z)$ by removing index set $I$. -/
def deletedMarkers {n r : ℕ} (z : Fin r → Fin (n + 1)) (I : Finset (Fin (n + r))) :
    Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r ↦ ∃ p ∈ I, gapWordFn z p = some j.val

/-- Marker `j` is deleted by index set `I` iff its unique position `markerPos z j` lies in `I`. -/
lemma mem_deletedMarkers_iff {n r : ℕ} (z : Fin r → Fin (n + 1))
    (I : Finset (Fin (n + r))) (j : Fin r) : j ∈ deletedMarkers z I ↔ markerPos z j ∈ I := by
  simp only [deletedMarkers, Finset.mem_filter, Finset.mem_univ, true_and, gapWordFn_eq_some_iff]
  exact ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun h ↦ ⟨_, h, rfl⟩⟩

/-- Number of deleted marker labels equals the number of deleted marker positions in `I`. -/
lemma card_deletedMarkers_eq {n r : ℕ} (z : Fin r → Fin (n + 1))
    (I : Finset (Fin (n + r))) :
    (deletedMarkers z I).card = (I.filter fun p ↦ (gapWordFn z p).isSome).card := by
  rw [← Finset.card_image_of_injective (deletedMarkers z I) (markerPos_injective z)]
  congr 1; ext p; simp only [Finset.mem_image, mem_deletedMarkers_iff, Finset.mem_filter]
  refine ⟨fun ⟨j, hj, hp⟩ ↦ ⟨hp ▸ hj, by rw [← hp, gapWordFn_markerPos]; rfl⟩, fun ⟨hpI, hs⟩ ↦ ?_⟩
  cases hg : gapWordFn z p with
  | none => simp [hg] at hs
  | some m =>
    have hm := gapWordFn_some_lt z hg; have hp := (gapWordFn_eq_some_iff z p ⟨m, hm⟩).mp hg
    exact ⟨⟨m, hm⟩, hp ▸ hpI, hp.symm⟩

/-- Number of deleted data placeholders in `I` equals `I.card - (deletedMarkers z I).card`. -/
lemma card_deletedData_eq {n r : ℕ} (z : Fin r → Fin (n + 1)) (I : Finset (Fin (n + r))) :
    (I.filter fun p ↦ gapWordFn z p = none).card = I.card - (deletedMarkers z I).card := by
  rw [card_deletedMarkers_eq]
  have hs := Finset.card_filter_add_card_filter_not (s := I) (p := fun p ↦ gapWordFn z p = none)
  rw [show I.filter (fun p ↦ ¬ gapWordFn z p = none) = I.filter (fun p ↦ (gapWordFn z p).isSome)
    by ext p; simp [Option.isSome_iff_ne_none]] at hs; omega

/-- Count of surviving data placeholders in `Iᶜ` and bound `δ ≤ n`. -/
lemma card_survivingData_eq {n r : ℕ} (z : Fin r → Fin (n + 1))
    (I : Finset (Fin (n + r))) :
    (Iᶜ.filter fun p ↦ gapWordFn z p = none).card = n - (I.card - (deletedMarkers z I).card) ∧
      I.card - (deletedMarkers z I).card ≤ n := by
  have hs := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Fin (n + r) ↦ gapWordFn z p = none) (p := (· ∈ I))
  have hn : (Finset.univ.filter fun p : Fin (n + r) ↦ gapWordFn z p = none).card = n := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
  rw [show (Finset.univ.filter fun p : Fin (n + r) ↦ gapWordFn z p = none).filter (· ∈ I) =
      I.filter fun p ↦ gapWordFn z p = none by ext p; simp [and_comm],
    show (Finset.univ.filter fun p : Fin (n + r) ↦ gapWordFn z p = none).filter (· ∉ I) =
      Iᶜ.filter fun p ↦ gapWordFn z p = none by ext p; simp [and_comm],
    card_deletedData_eq, hn] at hs; omega

/-- Outer word produced from $W_n(z)$ by deleting $I$ and applying $\Lambda_{\delta, E}$. -/
def projectedOuterWord {n r : ℕ} (z : Fin r → Fin (n + 1)) (I : Finset (Fin (n + r))) :
    List OuterSym :=
  let E := deletedMarkers z I; maskAndRelabel (I.card - E.card) E (delSIDList I (gapWordFn z))

/-- Definitional unfolding lemma for `projectedOuterWord`. -/
lemma projectedOuterWord_def {n r : ℕ} (z : Fin r → Fin (n + 1)) (I : Finset (Fin (n + r))) :
    projectedOuterWord z I =
      maskAndRelabel (I.card - (deletedMarkers z I).card) (deletedMarkers z I)
        (delSIDList I (gapWordFn z)) := rfl

/-- Length of `projectedOuterWord z I` equals `n + r - I.card`. -/
@[simp] lemma length_projectedOuterWord {n r : ℕ} (z : Fin r → Fin (n + 1))
    (I : Finset (Fin (n + r))) : (projectedOuterWord z I).length = n + r - I.card := by
  simp [projectedOuterWord]

/-- Projected PID outer ball $\mathcal{T}_{\le t}(z)$ of words attainable via $\le t$ deletions. -/
def projectedOuterSet (n r t : ℕ) (z : Fin r → Fin (n + 1)) : Finset (List OuterSym) :=
  ((Finset.univ : Finset (Finset (Fin (n + r)))).filter fun I ↦ I.card ≤ t).image
    (projectedOuterWord z)

/-- Membership characterization for `projectedOuterSet`. -/
lemma mem_projectedOuterSet_iff {n r t : ℕ} {z : Fin r → Fin (n + 1)} {w : List OuterSym} :
    w ∈ projectedOuterSet n r t z ↔
      ∃ I : Finset (Fin (n + r)), I.card ≤ t ∧ projectedOuterWord z I = w := by
  simp [projectedOuterSet]

/-- Membership lemma for `maskAndRelabel` on surviving subwords of $W_n(z)$. -/
theorem maskAndRelabel_delSIDList_mem_projectedOuterSet {n r t : ℕ} (z : Fin r → Fin (n + 1))
    {I : Finset (Fin (n + r))} (hI : I.card ≤ t) :
    maskAndRelabel (I.card - (deletedMarkers z I).card) (deletedMarkers z I)
        (delSIDList I (gapWordFn z)) ∈ projectedOuterSet n r t z :=
  mem_projectedOuterSet_iff.mpr ⟨I, hI, rfl⟩

/-- Exact projection identity (`lem:pid-projection`): $\Theta_n(\mathrm{del}^{\mathrm{PID}}_I
(\mathrm{Int}_z(\mu)))$ equals `projectedOuterWord z I`, independent of $\mu$. -/
theorem thetaProj_delPID_interleavePerm {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (I : Finset (Fin (n + r))) :
    thetaProj n (delPID I (interleavePerm z μ)) = projectedOuterWord z I := by
  set π := interleavePerm z μ; set E := deletedMarkers z I; set δ := I.card - E.card
  obtain ⟨hsurvD, hδn⟩ := card_survivingData_eq z I
  change (Iᶜ.filter fun p ↦ gapWordFn z p = none).card = n - δ at hsurvD; change δ ≤ n at hδn
  have hIc : Iᶜ.card = n + r - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
  have hk : k < n + r - I.card := by simpa using hk₁
  let p := Iᶜ.orderEmbOfFin hIc ⟨k, hk⟩; have hpIc := Finset.orderEmbOfFin_mem Iᶜ hIc ⟨k, hk⟩
  have hrank : (delPID I π ⟨k, hk⟩).val = (Iᶜ.filter fun q ↦ π q < π p).card := by
    rw [delPID_def, std_val_eq_card_lt (delSID_injective I π.injective)]
    exact card_filter_orderEmbOfFin Iᶜ hIc (fun q ↦ π q < π p)
  simp only [thetaProj, projectedOuterWord, maskAndRelabel, delSIDList_def, List.getElem_ofFn,
    List.getElem_map, delSID_apply]
  change (if (delPID I π ⟨k, hk⟩).val < n then none else some ((delPID I π ⟨k, hk⟩).val - n)) =
    maskAndRelabelSym δ E (gapWordFn z p)
  rw [hrank]; cases hgp : gapWordFn z p with
  | none =>
    have hp_in : p ∈ Iᶜ.filter fun q ↦ gapWordFn z q = none := Finset.mem_filter.mpr ⟨hpIc, hgp⟩
    have hc := Finset.card_le_card (s := Iᶜ.filter fun q ↦ π q < π p)
      (t := (Iᶜ.filter fun q ↦ gapWordFn z q = none).erase p) fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqIc, hlt⟩
        exact Finset.mem_erase.mpr ⟨fun hqp ↦ hlt.ne (by rw [hqp]),
          Finset.mem_filter.mpr ⟨hqIc, (interleavePerm_lt_iff z μ q).mp
            (lt_trans hlt ((interleavePerm_lt_iff z μ p).mpr hgp))⟩⟩
    rw [Finset.card_erase_of_mem hp_in, hsurvD] at hc
    have hpos : 0 < n - δ := hsurvD ▸ Finset.card_pos.mpr ⟨p, hp_in⟩
    simp [maskAndRelabelSym, show (Iᶜ.filter fun q ↦ π q < π p).card < n by omega]
  | some m₀ =>
    have hm₀ := gapWordFn_some_lt z hgp; let j : Fin r := ⟨m₀, hm₀⟩
    have hjEc : j ∈ Eᶜ := by
      rw [Finset.mem_compl, mem_deletedMarkers_iff, ← (gapWordFn_eq_some_iff z p j).mp hgp]
      exact Finset.mem_compl.mp hpIc
    have hπp : (π p).val = n + m₀ := interleaveFun_of_some z μ hgp
    have hsplit : (Iᶜ.filter fun q ↦ π q < π p) =
        (Iᶜ.filter fun q ↦ gapWordFn z q = none) ∪ (Eᶜ.filter (· < j)).image (markerPos z) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_compl]
      cases hgq : gapWordFn z q with
      | none =>
        have hqn : (π q).val < n := (interleavePerm_lt_iff z μ q).mpr hgq
        refine ⟨fun ⟨hqIc, _⟩ ↦ Or.inl ⟨hqIc, rfl⟩, ?_⟩
        rintro (⟨hqIc, _⟩ | ⟨_, _, rfl⟩)
        · exact ⟨hqIc, show (π q).val < (π p).val by omega⟩
        · simp [gapWordFn_markerPos] at hgq
      | some m' =>
        have hm' := gapWordFn_some_lt z hgq
        have hπq : (π q).val = n + m' := interleaveFun_of_some z μ hgq
        have hqpos := (gapWordFn_eq_some_iff z q ⟨m', hm'⟩).mp hgq
        refine ⟨fun ⟨hqIc, hlt⟩ ↦ Or.inr ⟨⟨m', hm'⟩, ⟨by rwa [mem_deletedMarkers_iff, ← hqpos],
          show m' < m₀ by have : (π q).val < (π p).val := hlt; omega⟩, hqpos.symm⟩, ?_⟩
        rintro (⟨_, h⟩ | ⟨j', ⟨hj'E, hj'lt⟩, rfl⟩)
        · simp at h
        · have hπj' : (π (markerPos z j')).val = n + j'.val :=
            interleaveFun_of_some z μ (gapWordFn_markerPos z j')
          have : j'.val < m₀ := hj'lt
          exact ⟨(mem_deletedMarkers_iff z I j').not.mp hj'E,
            show (π (markerPos z j')).val < (π p).val by omega⟩
    have hdisj : Disjoint (Iᶜ.filter fun q ↦ gapWordFn z q = none)
        ((Eᶜ.filter (· < j)).image (markerPos z)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      have := (Finset.mem_filter.mp h1).2; simp [gapWordFn_markerPos] at this
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hsurvD,
      Finset.card_image_of_injective _ (markerPos_injective z)]
    simp only [maskAndRelabelSym, hm₀, ↓reduceDIte, hjEc, ↓reduceIte, j]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- **PID Projection** (`lem:pid-projection`): any $d$-PID descendant $y$ ($d \le t$) of
$\mathrm{Int}_z(\mu)$ satisfies $\Theta_n(y) \in \mathcal{T}_{\le t}(z)$. -/
theorem thetaProj_mem_projectedOuterSet {n r t d : ℕ} (hd : d ≤ t) (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) {y : Equiv.Perm (Fin (n + r - d))}
    (hy : y ∈ pidDescendantsExact d (interleavePerm z μ)) :
    thetaProj n y ∈ projectedOuterSet n r t z := by
  obtain ⟨I, hI, rfl⟩ := mem_pidDescendantsExact_iff.mp hy
  rw [thetaProj_permCongr, thetaProj_delPID_interleavePerm]
  exact mem_projectedOuterSet_iff.mpr ⟨I, hI ▸ hd, rfl⟩

/-- Example `ex:projection` (`pid.tex:170-177`): deleting indices 2 and 3 yields
$\Theta_4(y) = (D, D, 1, D, D, 2) \in \mathcal{T}_{\le 2}(z)$. -/
theorem example_projection :
    let z : Fin 4 → Fin 5 := ![0, 2, 2, 4]
    let μ : Equiv.Perm (Fin 4) :=
      { toFun := ![2, 0, 3, 1], invFun := ![1, 3, 0, 2],
        left_inv := by decide, right_inv := by decide }
    let I : Finset (Fin 8) := {2, 3}
    let y : Equiv.Perm (Fin 6) :=
      (finCongr (by decide : 8 - I.card = 6)).permCongr (delPID I (interleavePerm z μ))
    y ∈ pidDescendantsExact 2 (interleavePerm z μ) ∧
      thetaProj 4 y = [none, none, some 0, none, none, some 1] ∧
      [none, none, some 0, none, none, some 1] ∈ projectedOuterSet 4 4 2 z := by
  intro z μ I y
  have hmem : y ∈ pidDescendantsExact 2 (interleavePerm z μ) :=
    mem_pidDescendantsExact_iff.mpr ⟨I, by decide, rfl⟩
  have hproj : thetaProj 4 y = [none, none, some 0, none, none, some 1] := by
    change thetaProj 4 ((finCongr _).permCongr (delPID I (interleavePerm z μ))) = _
    rw [thetaProj_permCongr, thetaProj_delPID_interleavePerm z μ I, projectedOuterWord,
      delSIDList_eq_filter]; decide
  exact ⟨hmem, hproj, hproj ▸ thetaProj_mem_projectedOuterSet le_rfl z μ hmem⟩

/-! ### 3. Integer Moments and Constant Parent List (`lem:outer-parent-list`) -/

/-- The $\ell$-th integer moment $h_\ell(z) = \sum_{j=1}^r j^\ell z_j$. -/
def momentCoord {n r : ℕ} (ℓ : ℕ) (z : Fin r → Fin (n + 1)) : ℕ :=
  ∑ j : Fin r, (j.val + 1) ^ ℓ * (z j).val

/-- Definitional unfolding lemma for `momentCoord`. -/
lemma momentCoord_def {n r : ℕ} (ℓ : ℕ) (z : Fin r → Fin (n + 1)) :
    momentCoord ℓ z = ∑ j : Fin r, (j.val + 1) ^ ℓ * (z j).val := rfl

/-- Moment vector $H_{r,t}(z) = (h_0(z), \dots, h_{t-1}(z)) \in \mathbb{N}^t$. -/
def momentVec {n r : ℕ} (t : ℕ) (z : Fin r → Fin (n + 1)) : Fin t → ℕ :=
  fun ℓ ↦ momentCoord ℓ.val z

/-- Evaluation of `momentVec` at coordinate `ℓ`. -/
@[simp] lemma momentVec_apply {n r : ℕ} (t : ℕ) (z : Fin r → Fin (n + 1)) (ℓ : Fin t) :
    momentVec t z ℓ = momentCoord ℓ.val z := rfl

/-- Moment class $\mathcal{Z}_h(n, r, t) = \{z \in \{0, \dots, n\}^r : H_{r,t}(z) = h\}$. -/
def momentClass (n r t : ℕ) (h : Fin t → ℕ) : Finset (Fin r → Fin (n + 1)) :=
  Finset.univ.filter fun z ↦ momentVec t z = h

/-- Membership characterization for `momentClass`. -/
@[simp] lemma mem_momentClass_iff {n r t : ℕ} {h : Fin t → ℕ} {z : Fin r → Fin (n + 1)} :
    z ∈ momentClass n r t h ↔ momentVec t z = h := by
  simp [momentClass]

/-- Constant parent-list bound $P_{r,t} = \max_{0 \le d \le t} \sum_{\delta=0}^d
\binom{r}{d-\delta} (2\delta+1)^{r-d}$ (`eq:Prt`). -/
def outerParentBound (r t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup fun d ↦
    ∑ δ ∈ Finset.range (d + 1), r.choose (d - δ) * (2 * δ + 1) ^ (r - d)

private lemma vandermonde_unique_on_subset {n r t : ℕ} {h : Fin t → ℕ} {U : Finset (Fin r)}
    (hU : U.card ≤ t) {z z' : Fin r → Fin (n + 1)} (hz : z ∈ momentClass n r t h)
    (hz' : z' ∈ momentClass n r t h) (hagree : ∀ j ∈ Uᶜ, z j = z' j) : z = z' := by
  let u := U.orderEmbOfFin rfl
  let f : Fin U.card → ℤ := fun i ↦ ((u i).val + 1 : ℤ)
  let v : Fin U.card → ℤ := fun i ↦ ((z (u i)).val : ℤ) - ((z' (u i)).val : ℤ)
  have hf_inj : Function.Injective f := fun _ _ heq ↦
    u.injective (Fin.ext (Int.ofNat.inj (add_right_cancel heq)))
  have hzero : ∀ ℓ : Fin U.card, (∑ i : Fin U.card, v i * f i ^ (ℓ : ℕ)) = 0 := fun ℓ ↦ by
    have hmom : momentCoord ℓ.val z = momentCoord ℓ.val z' :=
      (congrFun (Finset.mem_filter.mp hz).2 ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hU⟩).trans
        (congrFun (Finset.mem_filter.mp hz').2 ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hU⟩).symm
    let term (j : Fin r) : ℤ := (((z j).val : ℤ) - ((z' j).val : ℤ)) * ((j.val + 1 : ℤ) ^ ℓ.val)
    have hZ : ∑ j : Fin r, term j = 0 := by
      have hc := congrArg (Nat.cast (R := ℤ)) hmom
      simp only [momentCoord, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one] at hc
      simp only [term, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]; simpa [mul_comm] using hc
    have hsp := Finset.sum_add_sum_compl U term
    have hcompl0 : ∑ j ∈ Uᶜ, term j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [term, hagree j hj]
    rw [hcompl0, add_zero] at hsp
    rw [← hZ, ← hsp]
    exact Finset.sum_bij (fun i _ ↦ u i) (fun i _ ↦ Finset.orderEmbOfFin_mem U rfl i)
      (fun _ _ _ _ h ↦ u.injective h)
      (fun j hj ↦ ⟨(U.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _,
        congrArg Subtype.val ((U.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)⟩) (fun _ _ ↦ rfl)
  have hv0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hzero
  funext j; by_cases hj : j ∈ U
  · have hvi : v ((U.orderIsoOfFin rfl).symm ⟨j, hj⟩) = 0 := congrFun hv0 _
    have hui : u ((U.orderIsoOfFin rfl).symm ⟨j, hj⟩) = j :=
      congrArg Subtype.val ((U.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    simp only [v, hui, sub_eq_zero] at hvi; exact Fin.ext (Int.ofNat.inj hvi)
  · exact hagree j (Finset.mem_compl.mpr hj)

private lemma coord_in_Icc_of_projectedOuterWord {n r d δ : ℕ} {z : Fin r → Fin (n + 1)}
    {I : Finset (Fin (n + r))} {E : Finset (Fin r)} (hIcard : I.card = d)
    (hE : deletedMarkers z I = E) (hδ : d - E.card = δ) (hδEc : δ ≤ Eᶜ.card)
    {j : Fin r} (hjEc : j ∈ Eᶜ) (hjG : δ ≤ (Eᶜ.filter (· < j)).card) :
    let w := projectedOuterWord z I
    let q := (w.take (w.idxOf (some ((Eᶜ.filter (· < j)).card - δ)))).count none
    (z j).val ∈ Finset.Icc (q - δ) (q + δ) := by
  intro w q; set k := (Eᶜ.filter (· < j)).card - δ
  have hIc : Iᶜ.card = n + r - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  let p₀ := markerPos z j; have hp₀ := gapWordFn_markerPos z j
  have hp₀Ic : p₀ ∈ Iᶜ := by
    rw [Finset.mem_compl, ← mem_deletedMarkers_iff, hE]; exact Finset.mem_compl.mp hjEc
  let p₁ := (Iᶜ.orderIsoOfFin hIc).symm ⟨p₀, hp₀Ic⟩
  have hp₁_eq : Iᶜ.orderEmbOfFin hIc p₁ = p₀ :=
    congrArg Subtype.val ((Iᶜ.orderIsoOfFin hIc).apply_symm_apply _)
  let wfn (i : Fin (n + r - I.card)) : OuterSym :=
    maskAndRelabelSym δ E (gapWordFn z (Iᶜ.orderEmbOfFin hIc i))
  have hw_ofFn : w = List.ofFn wfn := List.ext_getElem (by simp [w, wfn]) fun _ _ _ ↦ by
    simp [w, wfn, projectedOuterWord, maskAndRelabel, delSIDList_def, hE, hIcard, hδ]
  have hwp₁ : wfn p₁ = some k := by
    dsimp only [wfn]; rw [hp₁_eq, hp₀]
    simp [maskAndRelabelSym, j.isLt, hjEc, show ¬ (Eᶜ.filter (· < j)).card < δ by omega, k]
  have hidx : (List.ofFn wfn).idxOf (some k) = p₁.val := by
    have hmem : some k ∈ List.ofFn wfn := List.mem_ofFn.mpr ⟨p₁, hwp₁⟩
    set p₂ : Fin (n + r - I.card) :=
      ⟨(List.ofFn wfn).idxOf (some k), by simpa using List.idxOf_lt_length_of_mem hmem⟩
    have hwi : wfn p₂ = some k := by
      have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
      rwa [List.getElem_ofFn] at hg
    change p₂.val = p₁.val; dsimp only [wfn] at hwi
    cases hgi : gapWordFn z (Iᶜ.orderEmbOfFin hIc p₂) with
    | none => rw [hgi] at hwi; simp [maskAndRelabelSym] at hwi
    | some m =>
      have hm := gapWordFn_some_lt z hgi; rw [hgi] at hwi
      simp only [maskAndRelabelSym, hm, ↓reduceDIte] at hwi
      split_ifs at hwi with hmEc _
      · have hre : (Eᶜ.filter (· < (⟨m, hm⟩ : Fin r))).card = (Eᶜ.filter (· < j)).card := by
          have := Option.some.inj hwi; omega
        rw [card_filter_lt_eq_rank Eᶜ hmEc, card_filter_lt_eq_rank Eᶜ hjEc] at hre
        have hjm' : m = j.val :=
          congrArg (Fin.val ∘ Subtype.val) ((Eᶜ.orderIsoOfFin rfl).symm.injective (Fin.ext hre))
        exact congrArg Fin.val ((Iᶜ.orderEmbOfFin hIc).injective
          ((gapWordFn_some_injective z (hjm' ▸ hgi) hp₀).trans hp₁_eq.symm))
  have hq_eq : q = (Iᶜ.filter fun r_q ↦
      r_q < p₀ ∧ maskAndRelabelSym δ E (gapWordFn z r_q) = none).card := by
    change (w.take (w.idxOf (some k))).count none = _
    rw [hw_ofFn, hidx, count_take_ofFn_outer _ p₁.val (by omega),
      ← card_filter_orderEmbOfFin Iᶜ hIc]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, wfn]
    rw [← hp₁_eq, (Iᶜ.orderEmbOfFin hIc).lt_iff_lt, Fin.lt_def]
  let A := Iᶜ.filter fun r_q ↦ r_q < p₀ ∧ gapWordFn z r_q = none
  let B := Iᶜ.filter fun r_q ↦
    r_q < p₀ ∧ (gapWordFn z r_q).isSome ∧ maskAndRelabelSym δ E (gapWordFn z r_q) = none
  have hq_add : q = A.card + B.card := by
    rw [hq_eq, show (Iᶜ.filter fun r_q ↦ r_q < p₀ ∧
        maskAndRelabelSym δ E (gapWordFn z r_q) = none) = A ∪ B by
      ext r_q; simp only [Finset.mem_filter, Finset.mem_union, A, B]
      cases gapWordFn z r_q <;> simp [maskAndRelabelSym]]
    exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hA hB ↦ by
      have h1 := (Finset.mem_filter.mp hA).2.2; have h2 := (Finset.mem_filter.mp hB).2.2.1
      simp [h1] at h2)
  set D0 := Finset.univ.filter fun r_q : Fin (n + r) ↦ r_q < p₀ ∧ gapWordFn z r_q = none
  have hD0 : D0.card = (z j).val := by
    rw [← count_none_take_of_gapWord_getElem z j (p := p₀.val)
      (by rw [length_gapWord]; exact p₀.isLt) hp₀, count_none_take_gapWord]
    congr 1; ext r_q; simp [D0, and_comm]
  have hAa := Finset.card_filter_add_card_filter_not (s := D0) (p := (· ∈ I))
  rw [hD0, show D0.filter (· ∉ I) = A by
    ext r_q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, D0, A]
    tauto] at hAa
  have ha_le : (D0.filter (· ∈ I)).card ≤ δ := (Finset.card_le_card fun _ h ↦ by
    rcases Finset.mem_filter.mp h with ⟨hD, hI⟩
    exact Finset.mem_filter.mpr ⟨hI, (Finset.mem_filter.mp hD).2.2⟩).trans_eq
    (by rw [card_deletedData_eq, hIcard, hE, hδ])
  have hB_le : B.card ≤ δ := by
    let L : Finset (Fin r) := Eᶜ.filter fun j' ↦ (Eᶜ.filter (· < j')).card < δ
    have hBsub : B ⊆ L.image (markerPos z) := fun r_q hr_q ↦ by
      rcases Finset.mem_filter.mp hr_q with ⟨hrIc, _, hs, hm⟩
      cases hgr : gapWordFn z r_q with
      | none => simp [hgr] at hs
      | some m =>
        have hmr := gapWordFn_some_lt z hgr
        have hrpos := (gapWordFn_eq_some_iff z r_q ⟨m, hmr⟩).mp hgr
        have hmEc : (⟨m, hmr⟩ : Fin r) ∈ Eᶜ := by
          rw [Finset.mem_compl, ← hE, mem_deletedMarkers_iff, ← hrpos]
          exact Finset.mem_compl.mp hrIc
        simp only [hgr, maskAndRelabelSym, hmr, ↓reduceDIte, hmEc, ↓reduceIte] at hm
        split_ifs at hm with hlt
        exact Finset.mem_image.mpr ⟨⟨m, hmr⟩, Finset.mem_filter.mpr ⟨hmEc, hlt⟩, hrpos.symm⟩
    exact (Finset.card_le_card hBsub).trans ((Finset.card_image_of_injective L
      (markerPos_injective z)).trans_le (card_filter_rank_lt Eᶜ hδEc).le)
  exact Finset.mem_Icc.mpr (by omega)

/-- **Constant Parent List in a Moment Class** (`lem:outer-parent-list`): for $r \ge 2t$,
$d \le t$, moment $h$, and outer word $w$ of length $n + r - d$, at most $P_{r,t}$ vectors in
$\mathcal{Z}_h(n, r, t)$ produce $w$ under $\mathcal{T}_{\le t}$. -/
theorem card_momentClass_parents_le {n r t d : ℕ} (hr : 2 * t ≤ r) (hd : d ≤ t)
    (h : Fin t → ℕ) (w : List OuterSym) (hw : w.length = n + r - d) :
    ((momentClass n r t h).filter fun z ↦ w ∈ projectedOuterSet n r t z).card ≤
      outerParentBound r t := by
  let S (δ : ℕ) (E : Finset (Fin r)) : Finset (Fin r → Fin (n + 1)) :=
    (momentClass n r t h).filter fun z ↦
      ∃ I : Finset (Fin (n + r)), I.card = d ∧ deletedMarkers z I = E ∧ projectedOuterWord z I = w
  have hcover : ((momentClass n r t h).filter fun z ↦ w ∈ projectedOuterSet n r t z) ⊆
      (Finset.range (d + 1)).biUnion fun δ ↦
        (Finset.powersetCard (d - δ) (Finset.univ : Finset (Fin r))).biUnion fun E ↦ S δ E := by
    intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzM, hzw⟩
    rcases mem_projectedOuterSet_iff.mp hzw with ⟨I, _, hIw⟩
    have hIcard : I.card = d := by
      have hlen := congrArg List.length hIw; rw [length_projectedOuterWord, hw] at hlen; omega
    set E := deletedMarkers z I
    have hEd : E.card ≤ d := by
      rw [← hIcard, card_deletedMarkers_eq]; exact Finset.card_filter_le _ _
    exact Finset.mem_biUnion.mpr ⟨d - E.card, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, by omega⟩,
        Finset.mem_filter.mpr ⟨hzM, I, hIcard, rfl, hIw⟩⟩⟩
  have hS_bound : ∀ δ ∈ Finset.range (d + 1), ∀ E ∈ Finset.powersetCard (d - δ)
      (Finset.univ : Finset (Fin r)), (S δ E).card ≤ (2 * δ + 1) ^ (r - d) := by
    intro δ hδ E hE
    have hδd : δ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have hEcard : E.card = d - δ := (Finset.mem_powersetCard.mp hE).2
    have hδEc : δ ≤ Eᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hEcard]; omega
    let L : Finset (Fin r) := Eᶜ.filter fun j ↦ (Eᶜ.filter (· < j)).card < δ
    let G : Finset (Fin r) := Eᶜ.filter fun j ↦ δ ≤ (Eᶜ.filter (· < j)).card
    let U : Finset (Fin r) := E ∪ L
    have hUcard : U.card = d := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hjE hjL ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp hjL).1) hjE),
        hEcard, card_filter_rank_lt Eᶜ hδEc]; omega
    have hUc : Uᶜ = G := by
      ext j; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, U, L, G]
      by_cases hjE : j ∈ E <;> simp [hjE]
    have hGcard : G.card = r - d := by rw [← hUc, Finset.card_compl, Fintype.card_fin, hUcard]
    let box : Finset (∀ j : G, ℕ) := Fintype.piFinset fun j : G ↦
      let q := (w.take (w.idxOf (some ((Eᶜ.filter (· < j.1)).card - δ)))).count none
      Finset.Icc (q - δ) (q + δ)
    refine le_trans (Finset.card_le_card_of_injOn (t := box) (fun z (j : G) ↦ (z j.1).val)
      (fun z hz ↦ by
        rcases Finset.mem_filter.mp hz with ⟨_, I, hIcard, hEI, hIw⟩
        refine Fintype.mem_piFinset.mpr fun j ↦ ?_
        rcases Finset.mem_filter.mp j.2 with ⟨hjEc, hjG⟩
        simpa [hIw] using coord_in_Icc_of_projectedOuterWord hIcard hEI (by omega) hδEc hjEc hjG)
      (fun z₁ hz₁ z₂ hz₂ heq ↦ vandermonde_unique_on_subset (by omega) (Finset.mem_filter.mp hz₁).1
        (Finset.mem_filter.mp hz₂).1 fun j hj ↦ Fin.ext (congrFun heq ⟨j, hUc ▸ hj⟩))) ?_
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_prod (g := fun _ ↦ 2 * δ + 1) fun _ _ ↦ by
      rw [Nat.card_Icc]; omega).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hGcard]
  calc ((momentClass n r t h).filter fun z ↦ w ∈ projectedOuterSet n r t z).card
      ≤ ∑ δ ∈ Finset.range (d + 1),
          ∑ E ∈ Finset.powersetCard (d - δ) (Finset.univ : Finset (Fin r)), (S δ E).card :=
        (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    _ ≤ ∑ δ ∈ Finset.range (d + 1), r.choose (d - δ) * (2 * δ + 1) ^ (r - d) :=
        Finset.sum_le_sum fun δ hδ ↦ (Finset.sum_le_sum fun E hE ↦ hS_bound δ hδ E hE).trans_eq
          (by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul])
    _ ≤ outerParentBound r t := Finset.le_sup (f := fun d' ↦
          ∑ δ ∈ Finset.range (d' + 1), r.choose (d' - δ) * (2 * δ + 1) ^ (r - d'))
          (Finset.mem_range.mpr (by omega))

/-- Concrete moment-collision example (`pid.tex:227-248`): $z = (0, 2, 2, 4)$ and
$\tilde{z} = (0, 1, 4, 3)$ share moment $(8, 26)$ and projected word $(D, D, 1, D, D, 2)$. -/
theorem example_moments :
    let z : Fin 4 → Fin 5 := ![0, 2, 2, 4]
    let z' : Fin 4 → Fin 5 := ![0, 1, 4, 3]
    let w : List OuterSym := [none, none, some 0, none, none, some 1]
    z ≠ z' ∧ momentVec 2 z = ![8, 26] ∧ momentVec 2 z' = ![8, 26] ∧
      w ∈ projectedOuterSet 4 4 2 z ∧ w ∈ projectedOuterSet 4 4 2 z' := by
  intro z z' w
  exact ⟨by decide, by ext i; fin_cases i <;> decide, by ext i; fin_cases i <;> decide,
    mem_projectedOuterSet_iff.mpr ⟨{2, 3}, by decide,
      by rw [projectedOuterWord, delSIDList_eq_filter]; decide⟩,
    mem_projectedOuterSet_iff.mpr ⟨{6, 7}, by decide,
      by rw [projectedOuterWord, delSIDList_eq_filter]; decide⟩⟩

end Papers.arxiv_2609_37578
