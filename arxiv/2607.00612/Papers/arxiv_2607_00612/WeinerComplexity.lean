module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2607_00612.OnlineSuffixTreeInv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-!
# Space and Amortized Time Complexity of Online Suffix Tree Construction (Theorem 1)

This module proves **Theorem 1** (`thm:weiner`, Weiner 1973) of arXiv:2607.00612 for our
executable online reversed-prefix suffix tree + superimposed DAWG `OnlineSTree`:

* **Linear space (`O(n)`)**: for every string `T` of length `n` and every valid state
  `Inv st T`, we prove `st.nodes.size ≤ 2 * n + 1`, `totalChildren st.nodes ≤ 2 * n`,
  `totalTrans st.nodes ≤ 3 * n` (via the longest-path spanning tree and suffix injection of
  Blumer et al.), and `st.spaceSize ≤ 10 * n + 1`.
* **Alphabet/length branching bound**: `maxOutDeg st.nodes ≤ T.toFinset.card ≤ min σ n`.
* **Amortized `O(log min{σ, n})` update time**: using the nonnegative potential
  `weinerPotential st = parentDepth st st.last + (3 * st.text.size - totalTrans st.nodes)`,
  each online character append has amortized time `≤ 40 * Nat.log 2 (B + 2) + 70` for any
  `B ≥ maxOutDeg st.nodes` (in particular `B = min σ n` on a finite alphabet of size `σ` and
  `B = T.toFinset.card ≤ n` unconditionally), yielding total construction time
  `(buildOnline T).time ≤ n * (40 * Nat.log 2 (min σ n + 2) + 70)`.

## Main definitions

* `Papers.arxiv_2607_00612.OnlineSTree.weinerPotential`: nonnegative potential function
  combining suffix-link depth of `last` and DAWG transition budget `3 * n - totalTrans`.

## Main results

* `Papers.arxiv_2607_00612.OnlineSTree.Inv.nodes_size_le`: `st.nodes.size ≤ 2 * T.length + 1`.
* `Papers.arxiv_2607_00612.OnlineSTree.Inv.totalChildren_le`:
  `totalChildren st.nodes ≤ st.nodes.size - 1`.
* `Papers.arxiv_2607_00612.OnlineSTree.Inv.totalTrans_le`: `totalTrans st.nodes ≤ 3 * T.length`.
* `Papers.arxiv_2607_00612.OnlineSTree.Inv.spaceSize_le`: `st.spaceSize ≤ 10 * T.length + 1`.
* `Papers.arxiv_2607_00612.OnlineSTree.weiner_online_step_amortized`: single-step amortized
  `O(log min{σ, n})` update bound (Theorem 1).
* `Papers.arxiv_2607_00612.OnlineSTree.weiner_online_total_time`: total `O(n log min{σ, n})`
  online construction time and `O(n)` space (Theorem 1).
-/

public section

namespace Papers.arxiv_2607_00612

namespace OnlineSTree

open Cslib.Algorithms.Lean

section SpaceBounds

variable {α : Type*} [LinearOrder α]

/-- Express `(arr.toList.map f).sum` as a `Finset.range` sum via `Array.getD`. -/
private theorem sum_array_map_eq_range {β : Type*} (arr : Array β) (f : β → ℕ) (d : β) :
    (arr.toList.map f).sum = ∑ u ∈ Finset.range arr.size, f (arr.getD u d) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h1 : arr.toList = List.ofFn (fun i : Fin arr.size => arr[i.1]) := by
    apply List.ext_getElem <;> simp
  rw [h1, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Array.getD, i.2]

omit [LinearOrder α] in
/-- `totalTrans` equals the sum of `trans.size` over all valid node indices. -/
theorem totalTrans_eq_sum (nodes : Array (STNode α)) :
    totalTrans nodes = ∑ u ∈ Finset.range nodes.size, (getNode nodes u).trans.size :=
  sum_array_map_eq_range nodes (fun nd => nd.trans.size) ⟨0, none, 0, .nil, .nil⟩

omit [LinearOrder α] in
/-- `totalChildren` equals the sum of `children.size` over all valid node indices. -/
theorem totalChildren_eq_sum (nodes : Array (STNode α)) :
    totalChildren nodes = ∑ u ∈ Finset.range nodes.size, (getNode nodes u).children.size :=
  sum_array_map_eq_range nodes (fun nd => nd.children.size) ⟨0, none, 0, .nil, .nil⟩

/-- Every non-root node has strictly positive `len`. -/
private theorem Inv.len_pos_of_ne_zero {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v : ℕ} (hv : v < st.nodes.size) (hv0 : v ≠ 0) :
    0 < (getNode st.nodes v).len := by
  cases hp : (getNode st.nodes v).parent with
  | none => exact absurd ((h.parent_wf v hv).1.mpr hp) hv0
  | some p =>
    have := ((h.parent_wf v hv).2 p hp).2
    omega

/-- Walking up from any strict ancestor yields an immediate child of the ancestor. -/
private theorem isAncestor_exists_child {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {u v : ℕ} (huv : IsAncestor st.nodes u v) (hv : v < st.nodes.size) (hne : u ≠ v) :
    ∃ w < st.nodes.size, (getNode st.nodes w).parent = some u ∧ IsAncestor st.nodes w v := by
  induction huv with
  | refl => exact absurd rfl hne
  | @step p b hp hab ih =>
    have hp_lt := ((h.parent_wf b hv).2 p hp).1
    by_cases hap : u = p
    · subst u; exact ⟨b, hv, hp, .refl b⟩
    · obtain ⟨w, hw_lt, hwp, hwb⟩ := ih hp_lt hap
      exact ⟨w, hw_lt, hwp, .step hp hwb⟩

/-- Every valid node has `0` as an ancestor in `STree`. -/
private theorem Inv.isAncestor_zero {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v : ℕ} (hv : v < st.nodes.size) : IsAncestor st.nodes 0 v := by
  have haux : ∀ n v, v < st.nodes.size → (getNode st.nodes v).len ≤ n →
      IsAncestor st.nodes 0 v := by
    intro n
    induction n with
    | zero =>
      intro v hv hle
      by_cases hv0 : v = 0
      · subst v; exact .refl 0
      · have := h.len_pos_of_ne_zero hv hv0; omega
    | succ n ih =>
      intro v hv hle
      by_cases hv0 : v = 0
      · subst v; exact .refl 0
      · cases hp : (getNode st.nodes v).parent with
        | none => exact absurd ((h.parent_wf v hv).1.mpr hp) hv0
        | some p =>
          obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv).2 p hp
          exact .step hp (ih p hp_lt (by omega))
  exact haux (getNode st.nodes v).len v hv le_rfl

/-- Every node `v < st.nodes.size` has `firstEndPos ∈ endPos T (longestWord st v)`. -/
private theorem Inv.firstEndPos_mem_endPos {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v : ℕ} (hv : v < st.nodes.size) :
    (getNode st.nodes v).firstEndPos ∈ endPos T (longestWord st v) := by
  obtain ⟨h1, h2⟩ := h.bounds v hv
  rw [mem_endPos_iff]
  refine ⟨h2, ?_⟩
  simp only [longestWord_eq_drop_take, h.text_eq]
  exact List.drop_suffix _ _

/-- **Blumer et al. node count bound**: any valid `OnlineSTree` for `T` has at most
`2 * T.length + 1` nodes (and at most `2 * T.length` when `st.nodes.size ≥ 2`). -/
theorem Inv.nodes_size_le {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    st.nodes.size ≤ 2 * T.length + 1 := by
  classical
  set N := st.nodes.size
  by_cases hN1 : N ≤ 1
  · omega
  have hN2 : 2 ≤ N := by omega
  let chSet : ℕ → Finset ℕ := fun v =>
    (Finset.range N).filter (fun w => (getNode st.nodes w).parent = some v)
  let chCnt : ℕ → ℕ := fun v => (chSet v).card
  -- Sum of `chCnt` over `Finset.range N` equals `N - 1`.
  have hsum_ch : ∑ v ∈ Finset.range N, chCnt v = N - 1 := by
    let nonRoot := (Finset.range N).erase 0
    have hpar_mem : ∀ w ∈ nonRoot, (getNode st.nodes w).parent.getD 0 ∈ Finset.range N := by
      intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      have hwlt : w < N := Finset.mem_range.mp (Finset.mem_erase.mp hw).2
      cases hp : (getNode st.nodes w).parent with
      | none => exact absurd ((h.parent_wf w hwlt).1.mpr hp) hw0
      | some p => exact Finset.mem_range.mpr ((h.parent_wf w hwlt).2 p hp).1
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := nonRoot) (t := Finset.range N)
      (g := fun w => (getNode st.nodes w).parent.getD 0)
    have hcard_nr : (nonRoot.filter (fun w =>
        (getNode st.nodes w).parent.getD 0 ∈ Finset.range N)).card = N - 1 := by
      rw [Finset.filter_true_of_mem hpar_mem, Finset.card_erase_of_mem
        (Finset.mem_range.mpr h.root_pos), Finset.card_range]
    rw [hcard_nr] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    dsimp only [chCnt]
    congr 1; ext w
    simp only [chSet, nonRoot, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨hwlt, hpw⟩
      have hw0 : w ≠ 0 := by intro h0; subst w; rw [h.root_parent] at hpw; simp at hpw
      exact ⟨⟨hw0, hwlt⟩, by simp [hpw]⟩
    · rintro ⟨⟨hw0, hwlt⟩, hgd⟩
      cases hp : (getNode st.nodes w).parent with
      | none => exact absurd ((h.parent_wf w hwlt).1.mpr hp) hw0
      | some p => simp only [hp, Option.getD_some] at hgd; exact ⟨hwlt, by rw [hgd]⟩
  -- Root `0` has at least one child because `N ≥ 2`.
  have hch0_pos : 0 < chCnt 0 := by
    have h1lt : 1 < N := by omega
    obtain ⟨w, hw_lt, hwp, _⟩ := isAncestor_exists_child h (h.isAncestor_zero h1lt) h1lt (by omega)
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, hwp⟩⟩
  -- Every non-root node with `≤ 1` child owns a distinct position in `{1, ..., T.length}`.
  let S1 := (Finset.range N).filter (fun v => v ≠ 0 ∧ chCnt v ≤ 1)
  have hown_ex : ∀ v ∈ S1, ∃ k ∈ Finset.Icc 1 T.length,
      k ∈ endPos T (longestWord st v) ∧
      ∀ w < N, (getNode st.nodes w).parent = some v → k ∉ endPos T (longestWord st w) := by
    intro v hv
    obtain ⟨hvlt, hv0, hcle⟩ := Finset.mem_filter.mp hv
    have hvlt' : v < st.nodes.size := Finset.mem_range.mp hvlt
    have hv_len_pos := h.len_pos_of_ne_zero hvlt' hv0
    by_cases hc0 : chCnt v = 0
    · refine ⟨(getNode st.nodes v).firstEndPos, ?_, h.firstEndPos_mem_endPos hvlt', ?_⟩
      · have hb := h.bounds v hvlt'
        exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
      · intro w hwlt hwp _
        have hne : (chSet v).Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwlt, hwp⟩⟩
        have hpos : 0 < chCnt v := Finset.card_pos.mpr hne
        omega
    · have hc1 : chCnt v = 1 := by omega
      obtain ⟨w, hch_eq⟩ := Finset.card_eq_one.mp hc1
      have hw_mem : w ∈ chSet v := by rw [hch_eq]; exact Finset.mem_singleton_self w
      have hw_lt : w < N := Finset.mem_range.mp (Finset.mem_filter.mp hw_mem).1
      have hwp : (getNode st.nodes w).parent = some v := (Finset.mem_filter.mp hw_mem).2
      have hsub : endPos T (longestWord st w) ⊆ endPos T (longestWord st v) :=
        endPos_subset_of_suffix (h.parent_isSuffix w hw_lt v hwp)
      have hne_ep : endPos T (longestWord st w) ≠ endPos T (longestWord st v) := by
        intro heq
        have hw_eq := (h.endPos_iff _ _ (h.longest_mem w hw_lt).2.nonempty
          (h.longest_mem v hvlt').2.nonempty).mpr heq
        rw [(h.longest_mem w hw_lt).1, (h.longest_mem v hvlt').1] at hw_eq
        have hwv : w = v := Option.some.inj hw_eq
        have hlt := ((h.parent_wf w hw_lt).2 v hwp).2
        subst hwv; omega
      have hssub : endPos T (longestWord st w) ⊂ endPos T (longestWord st v) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_ep⟩
      obtain ⟨k, hk_v, hk_nw⟩ := Finset.exists_of_ssubset hssub
      have hk_Icc : k ∈ Finset.Icc 1 T.length := by
        obtain ⟨hk_le, hk_suf⟩ := mem_endPos_iff.mp hk_v
        have hlen := hk_suf.length_le
        rw [h.length_longestWord hvlt', List.length_take, min_eq_left hk_le] at hlen
        exact Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
      refine ⟨k, hk_Icc, hk_v, fun w' hw'lt hw'p => ?_⟩
      have hw'_mem : w' ∈ chSet v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw'lt, hw'p⟩
      rw [hch_eq, Finset.mem_singleton] at hw'_mem
      subst hw'_mem; exact hk_nw
  -- Map `S1` injectively into `Finset.Icc 1 T.length`.
  let f : ℕ → ℕ := fun v => if hv : v ∈ S1 then (hown_ex v hv).choose else 0
  have hS1_le : S1.card ≤ T.length := by
    have hmaps : Set.MapsTo f (S1 : Set ℕ) (Finset.Icc 1 T.length : Set ℕ) := by
      intro v hv
      have hv' : v ∈ S1 := hv
      simp only [Finset.mem_coe, f, hv', ↓reduceDIte]
      exact (hown_ex v hv').choose_spec.1
    have hinj : Set.InjOn f (S1 : Set ℕ) := by
      intro v₁ hv₁ v₂ hv₂ hfeq
      have h1 : v₁ ∈ S1 := hv₁
      have h2 : v₂ ∈ S1 := hv₂
      simp only [f, h1, h2, ↓reduceDIte] at hfeq
      set k := (hown_ex v₁ h1).choose
      have hk1 := (hown_ex v₁ h1).choose_spec
      have hk2 := (hown_ex v₂ h2).choose_spec
      rw [← hfeq] at hk2
      have hv1_lt : v₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hv2_lt : v₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      have hs1 := (mem_endPos_iff.mp hk1.2.1).2
      have hs2 := (mem_endPos_iff.mp hk2.2.1).2
      by_contra hne
      rcases le_total (longestWord st v₁).length (longestWord st v₂).length with hle | hle
      · have hsuf : longestWord st v₁ <:+ longestWord st v₂ :=
          List.suffix_of_suffix_length_le hs1 hs2 hle
        obtain ⟨r, hr_anc, hr_walk⟩ := h.isAncestor_of_suffix_longestWord hv2_lt hsuf
        have hr1 : r = v₁ := Option.some.inj (hr_walk.symm.trans (h.longest_mem v₁ hv1_lt).1)
        subst r
        obtain ⟨w, hw_lt, hwp, hw_anc⟩ := isAncestor_exists_child h hr_anc hv2_lt hne
        have hk_w : k ∈ endPos T (longestWord st w) :=
          endPos_subset_of_suffix (hw_anc.longestWord_isSuffix h hv2_lt) hk2.2.1
        exact hk1.2.2 w hw_lt hwp hk_w
      · have hsuf : longestWord st v₂ <:+ longestWord st v₁ :=
          List.suffix_of_suffix_length_le hs2 hs1 hle
        obtain ⟨r, hr_anc, hr_walk⟩ := h.isAncestor_of_suffix_longestWord hv1_lt hsuf
        have hr2 : r = v₂ := Option.some.inj (hr_walk.symm.trans (h.longest_mem v₂ hv2_lt).1)
        subst r
        obtain ⟨w, hw_lt, hwp, hw_anc⟩ := isAncestor_exists_child h hr_anc hv1_lt (Ne.symm hne)
        have hk_w : k ∈ endPos T (longestWord st w) :=
          endPos_subset_of_suffix (hw_anc.longestWord_isSuffix h hv1_lt) hk1.2.1
        exact hk2.2.2 w hw_lt hwp hk_w
    calc S1.card ≤ (Finset.Icc 1 T.length).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = T.length := by simp
  -- Partition `Finset.range N` by `chCnt v = 0`, `chCnt v = 1`, `chCnt v ≥ 2`.
  let A0 := (Finset.range N).filter (fun v => chCnt v = 0)
  let A1 := (Finset.range N).filter (fun v => chCnt v = 1)
  let A2 := (Finset.range N).filter (fun v => 2 ≤ chCnt v)
  have hpart : N = A0.card + A1.card + A2.card := by
    have hdisj01 : Disjoint A0 A1 :=
      Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
    have hdisj012 : Disjoint (A0 ∪ A1) A2 :=
      Finset.disjoint_left.mpr (fun v hv h2 => by
        have hge := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp hv with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega)
    have hunion : A0 ∪ A1 ∪ A2 = Finset.range N := by
      ext v
      simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
      · intro hv
        by_cases h0 : chCnt v = 0
        · exact Or.inl (Or.inl ⟨hv, h0⟩)
        · by_cases h1 : chCnt v = 1
          · exact Or.inl (Or.inr ⟨hv, h1⟩)
          · exact Or.inr ⟨hv, by omega⟩
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = (A0 ∪ A1 ∪ A2).card := by rw [hunion]
      _ = (A0 ∪ A1).card + A2.card := Finset.card_union_of_disjoint hdisj012
      _ = A0.card + A1.card + A2.card := by rw [Finset.card_union_of_disjoint hdisj01]
  have hsum_ge : A1.card + 2 * A2.card ≤ N - 1 := by
    rw [← hsum_ch]
    have hdisj12 : Disjoint A1 A2 :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hsub12 : A1 ∪ A2 ⊆ Finset.range N :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc A1.card + 2 * A2.card
        = ∑ _v ∈ A1, 1 + ∑ _v ∈ A2, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ A1, chCnt v + ∑ v ∈ A2, chCnt v :=
          Nat.add_le_add
            (Finset.sum_le_sum (fun v hv => by have := (Finset.mem_filter.mp hv).2; omega))
            (Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2))
      _ = ∑ v ∈ A1 ∪ A2, chCnt v := (Finset.sum_union hdisj12).symm
      _ ≤ ∑ v ∈ Finset.range N, chCnt v := Finset.sum_le_sum_of_subset hsub12
  have hA0_sub : A0 ⊆ S1 := by
    intro v hv
    obtain ⟨hvlt, hc0⟩ := Finset.mem_filter.mp hv
    have hv0 : v ≠ 0 := by intro h0; subst v; omega
    exact Finset.mem_filter.mpr ⟨hvlt, hv0, by omega⟩
  have hA0_le : A0.card ≤ T.length := (Finset.card_le_card hA0_sub).trans hS1_le
  have hA01_sub : (A0 ∪ A1).erase 0 ⊆ S1 := by
    intro v hv
    obtain ⟨hv0, hv01⟩ := Finset.mem_erase.mp hv
    rcases Finset.mem_union.mp hv01 with h0 | h1
    · exact hA0_sub h0
    · obtain ⟨hvlt, hc1⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_filter.mpr ⟨hvlt, hv0, by omega⟩
  have hA01_le : A0.card + A1.card ≤ T.length + 1 := by
    have hdisj01 : Disjoint A0 A1 :=
      Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
    have h1 := (Finset.card_le_card hA01_sub).trans hS1_le
    have h2 : (A0 ∪ A1).card - 1 ≤ ((A0 ∪ A1).erase 0).card := Finset.pred_card_le_card_erase
    rw [Finset.card_union_of_disjoint hdisj01] at h2
    omega
  omega

/-- Every suffix-tree child edge corresponds injectively to a non-root node `v`, so
`totalChildren st.nodes ≤ st.nodes.size - 1`. -/
theorem Inv.totalChildren_le {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    totalChildren st.nodes ≤ st.nodes.size - 1 := by
  classical
  let E : Finset (Σ _ : ℕ, α) :=
    (Finset.range st.nodes.size).sigma (fun u => (getNode st.nodes u).children.keys)
  have hcardE : E.card = totalChildren st.nodes := by
    rw [totalChildren_eq_sum, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    exact AVLMap.card_keys (h.valid_maps u (Finset.mem_range.mp hu)).2
  let target : (Σ _ : ℕ, α) → ℕ := fun e =>
    (AVLMap.lookup e.2 (getNode st.nodes e.1).children).getD 0
  have hmaps : Set.MapsTo target (E : Set (Σ _ : ℕ, α))
      (((Finset.range st.nodes.size).erase 0) : Set ℕ) := by
    intro e he
    obtain ⟨hu, ha⟩ := Finset.mem_sigma.mp he
    have hu_lt : e.1 < st.nodes.size := Finset.mem_range.mp hu
    obtain ⟨v, hv_look⟩ := Option.isSome_iff_exists.mp
      ((AVLMap.lookup_isSome_iff_mem_keys (h.valid_maps e.1 hu_lt).2 e.2).mpr ha)
    obtain ⟨hv_lt, hpv, _⟩ := (h.children_spec e.1 hu_lt e.2 v).mp hv_look
    have hv0 : v ≠ 0 := by intro h0; subst v; rw [h.root_parent] at hpv; simp at hpv
    simp only [Finset.mem_coe, target, hv_look, Option.getD_some, Finset.mem_erase,
      Finset.mem_range]
    exact ⟨hv0, hv_lt⟩
  have hinj : Set.InjOn target (E : Set (Σ _ : ℕ, α)) := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨hu₁, ha₁⟩ := Finset.mem_sigma.mp he₁
    obtain ⟨hu₂, ha₂⟩ := Finset.mem_sigma.mp he₂
    have hu1_lt : e₁.1 < st.nodes.size := Finset.mem_range.mp hu₁
    have hu2_lt : e₂.1 < st.nodes.size := Finset.mem_range.mp hu₂
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp
      ((AVLMap.lookup_isSome_iff_mem_keys (h.valid_maps e₁.1 hu1_lt).2 e₁.2).mpr ha₁)
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp
      ((AVLMap.lookup_isSome_iff_mem_keys (h.valid_maps e₂.1 hu2_lt).2 e₂.2).mpr ha₂)
    simp only [target, hv₁, hv₂, Option.getD_some] at heq
    subst heq
    obtain ⟨_, hp1, hc1⟩ := (h.children_spec e₁.1 hu1_lt e₁.2 v₁).mp hv₁
    obtain ⟨_, hp2, hc2⟩ := (h.children_spec e₂.1 hu2_lt e₂.2 v₁).mp hv₂
    have hu_eq : e₁.1 = e₂.1 := Option.some.inj (hp1.symm.trans hp2)
    rcases e₁ with ⟨u₁, a₁⟩; rcases e₂ with ⟨u₂, a₂⟩
    dsimp only at hu_eq hc1 hc2
    subst hu_eq
    have ha_eq : a₁ = a₂ := Option.some.inj (hc1.symm.trans hc2)
    subst ha_eq; rfl
  calc totalChildren st.nodes = E.card := hcardE.symm
    _ ≤ ((Finset.range st.nodes.size).erase 0).card :=
        Finset.card_le_card_of_injOn target hmaps hinj
    _ = st.nodes.size - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr h.root_pos), Finset.card_range]

/-- Every prefix transition along `longestWord st u` is a longest-path spanning-tree edge. -/
private theorem Inv.longestWord_prefix_isTreeTrans {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {u : ℕ} (hu : u < st.nodes.size) {k : ℕ} (hk : k < (longestWord st u).length) :
    ∃ w < st.nodes.size, ∃ w' < st.nodes.size,
      dawgWalk st.nodes 0 ((longestWord st u).take k) = some w ∧
      AVLMap.lookup ((longestWord st u)[k]) (getNode st.nodes w).trans = some w' ∧
      longestWord st w' = longestWord st w ++ [(longestWord st u)[k]] := by
  have haux : ∀ n u, u < st.nodes.size → (getNode st.nodes u).len ≤ n →
      ∀ k (hk : k < (longestWord st u).length),
      ∃ w < st.nodes.size, ∃ w' < st.nodes.size,
        dawgWalk st.nodes 0 ((longestWord st u).take k) = some w ∧
        AVLMap.lookup ((longestWord st u)[k]) (getNode st.nodes w).trans = some w' ∧
        longestWord st w' = longestWord st w ++ [(longestWord st u)[k]] := by
    intro n
    induction n with
    | zero =>
      intro u hu hle k hk
      rw [h.length_longestWord hu] at hk; omega
    | succ n ih =>
      intro u hu hle k hk
      have hne : longestWord st u ≠ [] := List.ne_nil_of_length_pos (by omega)
      set init := (longestWord st u).dropLast
      set b := (longestWord st u).getLast hne
      have hsplit : longestWord st u = init ++ [b] := (List.dropLast_append_getLast hne).symm
      have hwalk_u := (h.longest_mem u hu).1
      rw [hsplit] at hwalk_u
      have hinit_some : (dawgWalk st.nodes 0 init).isSome := by
        cases hwi : dawgWalk st.nodes 0 init with
        | none => rw [dawgWalk_append_singleton_of_none hwi] at hwalk_u; simp at hwalk_u
        | some _ => simp
      obtain ⟨u', hu'_walk⟩ := Option.isSome_iff_exists.mp hinit_some
      have hu'_lt := h.dawgWalk_lt h.root_pos hu'_walk
      have hlook_b : AVLMap.lookup b (getNode st.nodes u').trans = some u := by
        rwa [dawgWalk_append_singleton_of_some hu'_walk] at hwalk_u
      -- Show `longestWord st u' = init`.
      have hinit_suf : init <:+ longestWord st u' := ((h.state_class u' hu'_lt init).mp hu'_walk).1
      have hwalk_u'b : dawgWalk st.nodes 0 (longestWord st u' ++ [b]) = some u := by
        rw [dawgWalk_append_singleton_of_some (h.longest_mem u' hu'_lt).1, hlook_b]
      have hu'b_len : (longestWord st u' ++ [b]).length ≤ (longestWord st u).length :=
        ((h.state_class u hu _).mp hwalk_u'b).1.length_le
      have hlen_split : (longestWord st u).length = init.length + 1 := by
        rw [hsplit, List.length_append, List.length_singleton]
      have hinit_eq : longestWord st u' = init :=
        (hinit_suf.eq_of_length (by
          have h1 := hinit_suf.length_le
          simp only [List.length_append, List.length_singleton] at hu'b_len
          omega)).symm
      have hu'_len : (getNode st.nodes u').len ≤ n := by
        have h1 := h.length_longestWord hu'_lt
        have h2 := h.length_longestWord hu
        have h3 : (longestWord st u').length = init.length := congrArg List.length hinit_eq
        omega
      by_cases hkeq : k = init.length
      · have hget : (longestWord st u)[k] = b := by simp [hsplit, hkeq]
        refine ⟨u', hu'_lt, u, hu, ?_, ?_, ?_⟩
        · rw [hsplit, hkeq, List.take_left]; exact hu'_walk
        · rw [hget]; exact hlook_b
        · rw [hget, hinit_eq]; exact hsplit
      · have hk_lt : k < (longestWord st u').length := by rw [hinit_eq]; omega
        obtain ⟨w, hw_lt, w', hw'_lt, hwk, hlk, hlw⟩ := ih u' hu'_lt hu'_len k hk_lt
        have htake : (longestWord st u).take k = (longestWord st u').take k := by
          rw [hsplit, List.take_append_of_le_length (by omega), hinit_eq]
        have hget : (longestWord st u)[k] = (longestWord st u')[k] := by
          simp [hsplit, List.getElem_append_left (by omega : k < init.length), hinit_eq]
        exact ⟨w, hw_lt, w', hw'_lt, htake ▸ hwk, hget ▸ hlk, hget ▸ hlw⟩
  exact haux (getNode st.nodes u).len u hu le_rfl k hk

/-- **Blumer et al. transition count bound**: any valid `OnlineSTree` for `T` has at most
`3 * T.length` DAWG transitions. -/
theorem Inv.totalTrans_le {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    totalTrans st.nodes ≤ 3 * T.length := by
  classical
  let E : Finset (Σ _ : ℕ, α) :=
    (Finset.range st.nodes.size).sigma (fun u => (getNode st.nodes u).trans.keys)
  have hcardE : E.card = totalTrans st.nodes := by
    rw [totalTrans_eq_sum, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    exact AVLMap.card_keys (h.valid_maps u (Finset.mem_range.mp hu)).1
  let IsTree : (Σ _ : ℕ, α) → Prop := fun e =>
    ∃ v < st.nodes.size,
      AVLMap.lookup e.2 (getNode st.nodes e.1).trans = some v ∧
      longestWord st v = longestWord st e.1 ++ [e.2]
  let Etree := E.filter IsTree
  let Enon := E.filter (fun e => ¬ IsTree e)
  have hsplit_card : E.card = Etree.card + Enon.card :=
    (Finset.card_filter_add_card_filter_not IsTree).symm
  let target : (Σ _ : ℕ, α) → ℕ := fun e =>
    (AVLMap.lookup e.2 (getNode st.nodes e.1).trans).getD 0
  -- Helper: every `e ∈ E` has valid target `v < st.nodes.size` with `lookup = some v`.
  have htarget_spec : ∀ e ∈ E,
      e.1 < st.nodes.size ∧ target e < st.nodes.size ∧
      AVLMap.lookup e.2 (getNode st.nodes e.1).trans = some (target e) := by
    intro e he
    obtain ⟨hu, ha⟩ := Finset.mem_sigma.mp he
    have hu_lt : e.1 < st.nodes.size := Finset.mem_range.mp hu
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((AVLMap.lookup_isSome_iff_mem_keys (h.valid_maps e.1 hu_lt).1 e.2).mpr ha)
    have hv_lt := h.trans_lt e.1 hu_lt e.2 v hv
    refine ⟨hu_lt, ?_, ?_⟩
    · simpa [target, hv] using hv_lt
    · simp [target, hv]
  -- Part 1: `Etree.card ≤ st.nodes.size - 1 ≤ 2 * T.length`.
  have hEtree_le : Etree.card ≤ st.nodes.size - 1 := by
    have hmaps : Set.MapsTo target (Etree : Set (Σ _ : ℕ, α))
        (((Finset.range st.nodes.size).erase 0) : Set ℕ) := by
      intro e he
      obtain ⟨heE, v, hv_lt, hlk, hlw⟩ := Finset.mem_filter.mp he
      have ht : target e = v := by simp [target, hlk]
      have hv0 : v ≠ 0 := by
        intro h0
        have hlen := congrArg List.length hlw
        rw [h0, h.length_longestWord h.root_pos, h.root_len] at hlen; simp at hlen
      simp only [Finset.mem_coe, ht, Finset.mem_erase, Finset.mem_range]
      exact ⟨hv0, hv_lt⟩
    have hinj : Set.InjOn target (Etree : Set (Σ _ : ℕ, α)) := by
      intro e₁ he₁ e₂ he₂ heq
      obtain ⟨heE1, v₁, _, hlk1, hlw1⟩ := Finset.mem_filter.mp he₁
      obtain ⟨heE2, v₂, _, hlk2, hlw2⟩ := Finset.mem_filter.mp he₂
      have hu1 := (htarget_spec e₁ heE1).1
      have hu2 := (htarget_spec e₂ heE2).1
      simp only [target, hlk1, hlk2, Option.getD_some] at heq
      subst heq
      have hlw_eq : longestWord st e₁.1 ++ [e₁.2] = longestWord st e₂.1 ++ [e₂.2] :=
        hlw1.symm.trans hlw2
      have h1 : longestWord st e₁.1 = longestWord st e₂.1 :=
        List.append_inj_left' hlw_eq (by simp)
      have h2 : e₁.2 = e₂.2 := by simpa using List.append_inj_right' hlw_eq (by simp)
      have hw1 := (h.longest_mem e₁.1 hu1).1
      have hw2 := (h.longest_mem e₂.1 hu2).1
      rw [h1, hw2] at hw1
      have hu_eq : e₁.1 = e₂.1 := Option.some.inj hw1.symm
      rcases e₁ with ⟨u₁, a₁⟩; rcases e₂ with ⟨u₂, a₂⟩
      dsimp only at hu_eq h2; subst hu_eq; subst h2; rfl
    calc Etree.card ≤ ((Finset.range st.nodes.size).erase 0).card :=
          Finset.card_le_card_of_injOn target hmaps hinj
      _ = st.nodes.size - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr h.root_pos), Finset.card_range]
  -- Part 2: `Enon.card ≤ T.length` via length of proper suffix `s(e)`.
  let sufWord : (Σ _ : ℕ, α) → List α := fun e =>
    longestWord st e.1 ++ [e.2] ++ T.drop (getNode st.nodes (target e)).firstEndPos
  have hsuf_props : ∀ e ∈ Enon,
      sufWord e <:+ T ∧ (sufWord e).length < T.length := by
    intro e he
    obtain ⟨heE, hnot⟩ := Finset.mem_filter.mp he
    obtain ⟨hu_lt, hv_lt, hlk⟩ := htarget_spec e heE
    set v := target e
    have hwalk : dawgWalk st.nodes 0 (longestWord st e.1 ++ [e.2]) = some v := by
      rw [dawgWalk_append_singleton_of_some (h.longest_mem e.1 hu_lt).1, hlk]
    have hsuf_v : longestWord st e.1 ++ [e.2] <:+ longestWord st v :=
      ((h.state_class v hv_lt _).mp hwalk).1
    have hne_v : longestWord st e.1 ++ [e.2] ≠ longestWord st v := fun heq =>
      hnot ⟨v, hv_lt, hlk, heq.symm⟩
    have hlen_lt : (longestWord st e.1 ++ [e.2]).length < (longestWord st v).length := by
      have hle := hsuf_v.length_le
      by_contra hge
      exact hne_v (hsuf_v.eq_of_length (by omega))
    have hbv := h.bounds v hv_lt
    have hv_ep : longestWord st v <:+ T.take (getNode st.nodes v).firstEndPos :=
      (mem_endPos_iff.mp (h.firstEndPos_mem_endPos hv_lt)).2
    have hsuf_take : longestWord st e.1 ++ [e.2] <:+ T.take (getNode st.nodes v).firstEndPos :=
      hsuf_v.trans hv_ep
    have hsuf_T : sufWord e <:+ T := by
      have h1 : longestWord st e.1 ++ [e.2] ++ T.drop (getNode st.nodes v).firstEndPos <:+
          T.take (getNode st.nodes v).firstEndPos ++ T.drop (getNode st.nodes v).firstEndPos := by
        rcases hsuf_take with ⟨pre, hpre⟩
        refine ⟨pre, ?_⟩
        rw [← List.append_assoc, hpre]
      rwa [List.take_append_drop] at h1
    have hlen_T : (sufWord e).length < T.length := by
      simp only [sufWord, List.length_append, List.length_singleton, List.length_drop]
      simp only [List.length_append, List.length_singleton, h.length_longestWord hv_lt] at hlen_lt
      dsimp only [v] at hbv hlen_lt
      omega
    exact ⟨hsuf_T, hlen_T⟩
  have hEnon_le : Enon.card ≤ T.length := by
    let lenMap : (Σ _ : ℕ, α) → ℕ := fun e => (sufWord e).length
    have hmaps : Set.MapsTo lenMap (Enon : Set (Σ _ : ℕ, α)) (Finset.range T.length : Set ℕ) :=
      fun e he => Finset.mem_range.mpr (hsuf_props e he).2
    have hinj : Set.InjOn lenMap (Enon : Set (Σ _ : ℕ, α)) := by
      intro e₁ he₁ e₂ he₂ hleneq
      have h1 : e₁ ∈ Enon := he₁
      have h2 : e₂ ∈ Enon := he₂
      have hs1 := (hsuf_props e₁ h1).1
      have hs2 := (hsuf_props e₂ h2).1
      have hseq : sufWord e₁ = sufWord e₂ :=
        (List.suffix_of_suffix_length_le hs1 hs2 (le_of_eq hleneq)).eq_of_length hleneq
      -- Auxiliary: if `(longestWord e₁.1).length < (longestWord e₂.1).length`, contradiction.
      have hnot_lt : ∀ a b, a ∈ Enon → b ∈ Enon → sufWord a = sufWord b →
          ¬ (longestWord st a.1).length < (longestWord st b.1).length := by
        intro a b ha hb hab hlt
        obtain ⟨haE, hanot⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbE, _⟩ := Finset.mem_filter.mp hb
        obtain ⟨hau_lt, hav_lt, halk⟩ := htarget_spec a haE
        obtain ⟨hbu_lt, _, _⟩ := htarget_spec b hbE
        set k := (longestWord st a.1).length
        obtain ⟨w, hw_lt, w', hw'_lt, hwk, hlk, hlw⟩ :=
          h.longestWord_prefix_isTreeTrans hbu_lt hlt
        have hpre : (longestWord st b.1).take k = longestWord st a.1 := by
          have htake := congrArg (List.take k) hab
          simp only [sufWord, List.append_assoc] at htake
          rw [List.take_append_of_le_length (le_refl k), List.take_length,
            List.take_append_of_le_length (le_of_lt hlt)] at htake
          exact htake.symm
        have hchr : (longestWord st b.1)[k] = a.2 := by
          have hget := congrArg (fun l => l[k]?) hab
          simp only [sufWord, List.append_assoc, List.singleton_append] at hget
          rw [List.getElem?_append_right (le_refl k), Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_append_left hlt,
            List.getElem?_eq_getElem hlt] at hget
          exact (Option.some.inj hget).symm
        rw [hpre, (h.longest_mem a.1 hau_lt).1] at hwk
        have hwa : w = a.1 := Option.some.inj hwk.symm
        subst w; rw [hchr, halk] at hlk
        have hw'v : w' = target a := Option.some.inj hlk.symm
        subst w'; rw [hchr] at hlw
        exact hanot ⟨target a, hav_lt, halk, hlw⟩
      have hle1 : ¬ (longestWord st e₁.1).length < (longestWord st e₂.1).length :=
        hnot_lt e₁ e₂ h1 h2 hseq
      have hle2 : ¬ (longestWord st e₂.1).length < (longestWord st e₁.1).length :=
        hnot_lt e₂ e₁ h2 h1 hseq.symm
      have hL_eq : (longestWord st e₁.1).length = (longestWord st e₂.1).length := by omega
      have hlw_eq : longestWord st e₁.1 = longestWord st e₂.1 := by
        have htake := congrArg (List.take (longestWord st e₁.1).length) hseq
        simp only [sufWord, List.append_assoc] at htake
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          hL_eq, List.take_append_of_le_length le_rfl, List.take_length] at htake
        exact htake
      have ha_eq : e₁.2 = e₂.2 := by
        have hget := congrArg (fun l => l[(longestWord st e₁.1).length]?) hseq
        simp only [sufWord, List.append_assoc, List.singleton_append] at hget
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          hL_eq, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
        exact Option.some.inj hget
      have hu1 := (htarget_spec e₁ (Finset.mem_filter.mp h1).1).1
      have hu2 := (htarget_spec e₂ (Finset.mem_filter.mp h2).1).1
      have hw1 := (h.longest_mem e₁.1 hu1).1
      have hw2 := (h.longest_mem e₂.1 hu2).1
      rw [hlw_eq, hw2] at hw1
      have hu_eq : e₁.1 = e₂.1 := Option.some.inj hw1.symm
      rcases e₁ with ⟨u₁, a₁⟩; rcases e₂ with ⟨u₂, a₂⟩
      dsimp only at hu_eq ha_eq; subst hu_eq; subst ha_eq; rfl
    calc Enon.card ≤ (Finset.range T.length).card := Finset.card_le_card_of_injOn lenMap hmaps hinj
      _ = T.length := Finset.card_range _
  have hN := h.nodes_size_le
  omega

/-- **Linear space bound (`O(n)`)** for `OnlineSTree`:
`st.spaceSize ≤ 10 * T.length + 1`. -/
theorem Inv.spaceSize_le {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    st.spaceSize ≤ 10 * T.length + 1 := by
  rw [spaceSize_eq]
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  have h1 := h.nodes_size_le
  have h2 := h.totalChildren_le
  have h3 := h.totalTrans_le
  have h4 := h.leafNodes_size
  have h5 := h.insPoints_size
  omega

/-- Every node's DAWG out-degree and suffix-tree child out-degree is bounded by `T.toFinset.card`.
-/
theorem Inv.maxOutDeg_le_card_toFinset {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    maxOutDeg st.nodes ≤ T.toFinset.card := by
  have haux : ∀ l : List (STNode α),
      (∀ nd ∈ l, nd.trans.Valid ∧ nd.children.Valid ∧
        (∀ a ∈ nd.trans.keys, a ∈ T) ∧ (∀ a ∈ nd.children.keys, a ∈ T)) →
      l.foldl (fun acc nd => max acc (max nd.trans.size nd.children.size)) 0 ≤ T.toFinset.card := by
    have hfold : ∀ (l : List (STNode α)) (init : ℕ), init ≤ T.toFinset.card →
        (∀ nd ∈ l, nd.trans.Valid ∧ nd.children.Valid ∧
          (∀ a ∈ nd.trans.keys, a ∈ T) ∧ (∀ a ∈ nd.children.keys, a ∈ T)) →
        l.foldl (fun acc nd => max acc (max nd.trans.size nd.children.size)) init ≤
          T.toFinset.card := by
      intro l
      induction l with
      | nil => intro init hinit _; exact hinit
      | cons nd rest ih =>
        intro init hinit hall
        obtain ⟨hvt, hvc, hkt, hkc⟩ := hall nd (by simp)
        have hts : nd.trans.size ≤ T.toFinset.card := by
          rw [← AVLMap.card_keys hvt]
          exact Finset.card_le_card (fun a ha => List.mem_toFinset.mpr (hkt a ha))
        have hcs : nd.children.size ≤ T.toFinset.card := by
          rw [← AVLMap.card_keys hvc]
          exact Finset.card_le_card (fun a ha => List.mem_toFinset.mpr (hkc a ha))
        exact ih _ (max_le hinit (max_le hts hcs)) (fun m hm => hall m (by simp [hm]))
    exact fun l hall => hfold l 0 (Nat.zero_le _) hall
  rw [maxOutDeg_eq, ← Array.foldl_toList]
  apply haux st.nodes.toList
  intro nd hnd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnd
  have hi' : i < st.nodes.size := by simpa using hi
  have hget : st.nodes.toList[i] = getNode st.nodes i := by
    rw [getNode_eq hi']; rfl
  rw [hget]
  exact ⟨(h.valid_maps i hi').1, (h.valid_maps i hi').2,
    h.trans_keys_mem i hi', h.children_keys_mem i hi'⟩

/-- `maxOutDeg st.nodes ≤ T.length`. -/
theorem Inv.maxOutDeg_le_length {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    maxOutDeg st.nodes ≤ T.length :=
  h.maxOutDeg_le_card_toFinset.trans (List.toFinset_card_le T)

/-- On a finite alphabet of size `σ = Fintype.card α`,
`maxOutDeg st.nodes ≤ min (Fintype.card α) T.length`. -/
theorem Inv.maxOutDeg_le_min_card_length [Fintype α] {st : OnlineSTree α} {T : List α}
    (h : Inv st T) :
    maxOutDeg st.nodes ≤ min (Fintype.card α) T.length :=
  le_min (h.maxOutDeg_le_card_toFinset.trans (Finset.card_le_univ _)) h.maxOutDeg_le_length

end SpaceBounds

section PotentialAndAmortized

variable {α : Type*} [LinearOrder α]

/-- `parentDepthAux` is independent of the fuel as soon as `len v < fuel`. -/
private theorem parentDepthAux_eq_of_len_lt {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v fuel₁ fuel₂ : ℕ} (hv : v < st.nodes.size)
    (hf1 : (getNode st.nodes v).len < fuel₁) (hf2 : (getNode st.nodes v).len < fuel₂) :
    parentDepthAux st.nodes fuel₁ v = parentDepthAux st.nodes fuel₂ v := by
  have haux : ∀ n v fuel₁ fuel₂, v < st.nodes.size → (getNode st.nodes v).len ≤ n →
      (getNode st.nodes v).len < fuel₁ → (getNode st.nodes v).len < fuel₂ →
      parentDepthAux st.nodes fuel₁ v = parentDepthAux st.nodes fuel₂ v := by
    intro n
    induction n with
    | zero =>
      intro v fuel₁ fuel₂ hv hle hf1 hf2
      have hv0 : v = 0 := by
        by_contra hne; have := h.len_pos_of_ne_zero hv hne; omega
      subst v
      cases fuel₁ with
      | zero => omega
      | succ f1 =>
        cases fuel₂ with
        | zero => omega
        | succ f2 => simp [parentDepthAux_succ, h.root_parent]
    | succ n ih =>
      intro v fuel₁ fuel₂ hv hle hf1 hf2
      cases fuel₁ with
      | zero => omega
      | succ f1 =>
        cases fuel₂ with
        | zero => omega
        | succ f2 =>
          simp only [parentDepthAux_succ]
          cases hp : (getNode st.nodes v).parent with
          | none => rfl
          | some p =>
            obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv).2 p hp
            dsimp only
            rw [ih p f1 f2 hp_lt (by omega) (by omega) (by omega)]
  exact haux (getNode st.nodes v).len v fuel₁ fuel₂ hv le_rfl hf1 hf2

/-- `parentDepth` of root `0` is `0`. -/
theorem Inv.parentDepth_zero {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    parentDepth st 0 = 0 := by
  simp [parentDepth_eq, parentDepthAux_succ, h.root_parent]

/-- Recursive equation `parentDepth st v = 1 + parentDepth st p` for `parent v = some p`. -/
theorem Inv.parentDepth_of_parent {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v p : ℕ} (hv : v < st.nodes.size) (hp : (getNode st.nodes v).parent = some p) :
    parentDepth st v = 1 + parentDepth st p := by
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv).2 p hp
  have hbv := h.bounds v hv
  rw [parentDepth_eq, parentDepthAux_succ, hp]
  dsimp only
  congr 1
  exact parentDepthAux_eq_of_len_lt h hp_lt (by omega) (by omega)

/-- `parentDepth` is preserved across states whenever all ancestors of `v` retain their `parent`.
-/
private theorem parentDepth_eq_of_anc_parent_eq {st st' : OnlineSTree α} {T T' : List α}
    (h : Inv st T) (h' : Inv st' T') {v : ℕ} (hv : v < st.nodes.size)
    (hsize : st.nodes.size ≤ st'.nodes.size)
    (hpar : ∀ u, IsAncestor st.nodes u v →
      (getNode st'.nodes u).parent = (getNode st.nodes u).parent) :
    parentDepth st' v = parentDepth st v := by
  have haux : ∀ n v, v < st.nodes.size → (getNode st.nodes v).len ≤ n →
      (∀ u, IsAncestor st.nodes u v →
        (getNode st'.nodes u).parent = (getNode st.nodes u).parent) →
      parentDepth st' v = parentDepth st v := by
    intro n
    induction n with
    | zero =>
      intro v hv hle _
      have hv0 : v = 0 := by
        by_contra hne; have := h.len_pos_of_ne_zero hv hne; omega
      subst v; rw [h'.parentDepth_zero, h.parentDepth_zero]
    | succ n ih =>
      intro v hv hle hpar
      by_cases hv0 : v = 0
      · subst v; rw [h'.parentDepth_zero, h.parentDepth_zero]
      · cases hp : (getNode st.nodes v).parent with
        | none => exact absurd ((h.parent_wf v hv).1.mpr hp) hv0
        | some p =>
          obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv).2 p hp
          have hp' : (getNode st'.nodes v).parent = some p := by
            rw [hpar v (.refl v), hp]
          rw [h'.parentDepth_of_parent (by omega) hp', h.parentDepth_of_parent hv hp,
            ih p hp_lt (by omega) (fun u hu => hpar u (.step hp hu))]
  exact haux (getNode st.nodes v).len v hv le_rfl hpar

/-- The set of ancestors of `v` has cardinality `parentDepth st v + 1`. -/
private theorem Inv.card_ancestors_eq {st : OnlineSTree α} {T : List α} (h : Inv st T)
    [∀ u w, Decidable (IsAncestor st.nodes u w)]
    {v : ℕ} (hv : v < st.nodes.size) :
    ((Finset.range st.nodes.size).filter (fun u => IsAncestor st.nodes u v)).card =
      parentDepth st v + 1 := by
  have haux : ∀ n v, v < st.nodes.size → (getNode st.nodes v).len ≤ n →
      ((Finset.range st.nodes.size).filter (fun u => IsAncestor st.nodes u v)).card =
        parentDepth st v + 1 := by
    intro n
    induction n with
    | zero =>
      intro v hv hle
      have hv0 : v = 0 := by
        by_contra hne; have := h.len_pos_of_ne_zero hv hne; omega
      subst v
      rw [h.parentDepth_zero]
      have heq : (Finset.range st.nodes.size).filter (fun u => IsAncestor st.nodes u 0) = {0} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hua⟩
          cases hua with
          | refl => rfl
          | step hp _ => rw [h.root_parent] at hp; simp at hp
        · rintro rfl; exact ⟨h.root_pos, .refl 0⟩
      rw [heq, Finset.card_singleton]
    | succ n ih =>
      intro v hv hle
      by_cases hv0 : v = 0
      · subst v
        exact ih 0 hv (by rw [h.root_len]; omega)
      · cases hp : (getNode st.nodes v).parent with
        | none => exact absurd ((h.parent_wf v hv).1.mpr hp) hv0
        | some p =>
          obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv).2 p hp
          have heq : (Finset.range st.nodes.size).filter (fun u => IsAncestor st.nodes u v) =
              insert v ((Finset.range st.nodes.size).filter
                (fun u => IsAncestor st.nodes u p)) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hu, hua⟩
              cases hua with
              | refl => exact Or.inl rfl
              | step hp' hup =>
                rw [hp] at hp'; cases Option.some.inj hp'
                exact Or.inr ⟨hu, hup⟩
            · rintro (rfl | ⟨hu, hup⟩)
              · exact ⟨hv, .refl _⟩
              · exact ⟨hu, .step hp hup⟩
          have hv_not : v ∉ (Finset.range st.nodes.size).filter
              (fun u => IsAncestor st.nodes u p) := by
            simp only [Finset.mem_filter, Finset.mem_range, not_and]
            intro _ hva
            have := (hva.len_le h hp_lt).2; omega
          rw [heq, Finset.card_insert_of_notMem hv_not, ih p hp_lt (by omega),
            h.parentDepth_of_parent hv hp]
          omega
  exact haux (getNode st.nodes v).len v hv le_rfl

/-- The set of non-root ancestors of `v` has cardinality `parentDepth st v`. -/
private theorem Inv.card_nonRootAncestors_eq {st : OnlineSTree α} {T : List α} (h : Inv st T)
    [∀ u w, Decidable (IsAncestor st.nodes u w)]
    {v : ℕ} (hv : v < st.nodes.size) :
    ((Finset.range st.nodes.size).filter (fun u => u ≠ 0 ∧ IsAncestor st.nodes u v)).card =
      parentDepth st v := by
  have h1 := h.card_ancestors_eq hv
  have h0_mem : 0 ∈ (Finset.range st.nodes.size).filter (fun u => IsAncestor st.nodes u v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.root_pos, h.isAncestor_zero hv⟩
  have heq : ((Finset.range st.nodes.size).filter (fun u => IsAncestor st.nodes u v)).erase 0 =
      (Finset.range st.nodes.size).filter (fun u => u ≠ 0 ∧ IsAncestor st.nodes u v) := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    tauto
  rw [← heq, Finset.card_erase_of_mem h0_mem, h1]; omega

/-- Ancestor monotonicity: `IsAncestor st.nodes u v → parentDepth st u ≤ parentDepth st v`. -/
private theorem Inv.parentDepth_le_of_isAncestor {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {u v : ℕ} (huv : IsAncestor st.nodes u v) (hv : v < st.nodes.size) :
    parentDepth st u ≤ parentDepth st v := by
  classical
  have hu : u < st.nodes.size := (huv.len_le h hv).1
  have hsub : (Finset.range st.nodes.size).filter (fun w => IsAncestor st.nodes w u) ⊆
      (Finset.range st.nodes.size).filter (fun w => IsAncestor st.nodes w v) := by
    intro w hw
    obtain ⟨hwlt, hwu⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwlt, hwu.trans huv⟩
  have hle := Finset.card_le_card hsub
  rw [h.card_ancestors_eq hu, h.card_ancestors_eq hv] at hle
  omega

/-- Key injection for suffix-link depth potential: if
`longestWord st u <:+ longestWord st pid ++ [c]` and `S2` is a set of ancestors of `pid` whose
`c`-transition points to some `q` not an ancestor of `u`, then
`S2.card + parentDepth st u ≤ parentDepth st pid + 1`. -/
private theorem Inv.card_add_parentDepth_le {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {pid u q : ℕ} {c : α} {S2 : Finset ℕ}
    (hpid : pid < st.nodes.size) (hu : u < st.nodes.size)
    (hu_suf : longestWord st u <:+ longestWord st pid ++ [c])
    (hS2 : ∀ s ∈ S2,
      IsAncestor st.nodes s pid ∧ AVLMap.lookup c (getNode st.nodes s).trans = some q)
    (hq_not : ¬ IsAncestor st.nodes q u) :
    S2.card + parentDepth st u ≤ parentDepth st pid + 1 := by
  classical
  let A_u := (Finset.range st.nodes.size).filter (fun z => z ≠ 0 ∧ IsAncestor st.nodes z u)
  let A_pid := (Finset.range st.nodes.size).filter (fun s => IsAncestor st.nodes s pid)
  -- For every `z ∈ A_u`, find `pred(z) ∈ A_pid` with `lookup c pred(z).trans = some z`.
  have hpred_ex : ∀ z ∈ A_u, ∃ s ∈ A_pid, AVLMap.lookup c (getNode st.nodes s).trans = some z := by
    intro z hz
    obtain ⟨hzlt, hz0, hz_anc⟩ := Finset.mem_filter.mp hz
    have hzlt' : z < st.nodes.size := Finset.mem_range.mp hzlt
    have hz_pos := h.len_pos_of_ne_zero hzlt' hz0
    have hzne : longestWord st z ≠ [] :=
      List.ne_nil_of_length_pos (by rw [h.length_longestWord hzlt']; exact hz_pos)
    have hz_suf : longestWord st z <:+ longestWord st pid ++ [c] :=
      (hz_anc.longestWord_isSuffix h hu).trans hu_suf
    obtain ⟨init, heq, hinit_suf⟩ := suffix_append_singleton_cases hz_suf hzne
    obtain ⟨s, hs_anc, hs_walk⟩ := h.isAncestor_of_suffix_longestWord hpid hinit_suf
    have hs_lt := (hs_anc.len_le h hpid).1
    have hwalk_z := (h.longest_mem z hzlt').1
    rw [heq, dawgWalk_append_singleton_of_some hs_walk] at hwalk_z
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, hs_anc⟩, hwalk_z⟩
  let g : ℕ → ℕ := fun z => if hz : z ∈ A_u then (hpred_ex z hz).choose else 0
  let img := A_u.image g
  have himg_card : img.card = A_u.card := by
    apply Finset.card_image_of_injOn
    intro z₁ hz₁ z₂ hz₂ hgeq
    have h1 : z₁ ∈ A_u := hz₁
    have h2 : z₂ ∈ A_u := hz₂
    simp only [g, h1, h2, ↓reduceDIte] at hgeq
    have hl1 := (hpred_ex z₁ h1).choose_spec.2
    have hl2 := (hpred_ex z₂ h2).choose_spec.2
    rw [hgeq] at hl1
    exact Option.some.inj (hl1.symm.trans hl2)
  have himg_sub : img ⊆ A_pid := by
    intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    simp only [g, hz, ↓reduceDIte]
    exact (hpred_ex z hz).choose_spec.1
  have hS2_sub : S2 ⊆ A_pid := by
    intro s hs
    obtain ⟨hs_anc, _⟩ := hS2 s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hs_anc.len_le h hpid).1, hs_anc⟩
  have hdisj : Disjoint S2 img := by
    rw [Finset.disjoint_left]
    intro s hs himg
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp himg
    have hl_z : AVLMap.lookup c (getNode st.nodes (g z)).trans = some z := by
      simp only [g, hz, ↓reduceDIte]; exact (hpred_ex z hz).choose_spec.2
    have hl_q := (hS2 (g z) hs).2
    have hzq : z = q := Option.some.inj (hl_z.symm.trans hl_q)
    subst z
    exact hq_not (Finset.mem_filter.mp hz).2.2
  have hunion_le : (S2 ∪ img).card ≤ A_pid.card :=
    Finset.card_le_card (Finset.union_subset hS2_sub himg_sub)
  rw [Finset.card_union_of_disjoint hdisj, himg_card, h.card_nonRootAncestors_eq hu,
    h.card_ancestors_eq hpid] at hunion_le
  exact hunion_le

/-- **Unified `parentDepth` potential inequality** across all three cases of `stepAux`:
`k2 + parentDepth st' st'.last ≤ parentDepth st st.last + 3`. -/
theorem parentDepth_step_le {st st' : OnlineSTree α} {T : List α} {c : α} {k2 : ℕ}
    (h : Inv st T) (h' : Inv st' (T ++ [c]))
    (hsize : st.nodes.size ≤ st'.nodes.size)
    (hsum : StepParentSummary st st' c k2) :
    k2 + parentDepth st' st'.last ≤ parentDepth st st.last + 3 := by
  cases hsum with
  | rootAttach hk2 hpar_last _ =>
    rw [hk2, h'.parentDepth_of_parent h'.last_lt hpar_last, h'.parentDepth_zero]
    omega
  | explicitAttach pid q hk2 hpid hq hpid_anc _ hlw_q hpar_last hpar_old =>
    have hq_depth : parentDepth st q ≤ parentDepth st pid + 1 := by
      have h1 := h.card_add_parentDepth_le (S2 := ∅) (q := st.nodes.size) hpid hq
        (by rw [hlw_q]) (by simp) (fun hanc => by have := (hanc.len_le h hq).1; omega)
      simpa using h1
    have hpid_le : parentDepth st pid ≤ parentDepth st st.last :=
      h.parentDepth_le_of_isAncestor hpid_anc h.last_lt
    have hq_eq : parentDepth st' q = parentDepth st q :=
      parentDepth_eq_of_anc_parent_eq h h' hq hsize
        (fun u hu => hpar_old u (hu.len_le h hq).1)
    rw [hk2, h'.parentDepth_of_parent h'.last_lt hpar_last, hq_eq]
    omega
  | splitClone pid q x clone S2 hpid hq hx hclone hpid_anc _ hpar_q hx_suf
      hpar_clone hpar_last hpar_old hS2_card hS2_mem =>
    have hq_not : ¬ IsAncestor st.nodes q x := by
      intro hqx
      have := (hqx.len_le h hx).2
      have := ((h.parent_wf q hq).2 x hpar_q).2
      omega
    have hS2_x : S2.card + parentDepth st x ≤ parentDepth st pid + 1 :=
      h.card_add_parentDepth_le hpid hx hx_suf hS2_mem hq_not
    have hpid_le : parentDepth st pid ≤ parentDepth st st.last :=
      h.parentDepth_le_of_isAncestor hpid_anc h.last_lt
    have hx_eq : parentDepth st' x = parentDepth st x :=
      parentDepth_eq_of_anc_parent_eq h h' hx hsize (fun u hu => by
        have hu_lt := (hu.len_le h hx).1
        have huq : u ≠ q := by
          intro hEq; subst u; exact hq_not hu
        exact hpar_old u hu_lt huq)
    have hclone_lt : clone < st'.nodes.size :=
      ((h'.parent_wf st'.last h'.last_lt).2 clone hpar_last).1
    rw [h'.parentDepth_of_parent h'.last_lt hpar_last,
      h'.parentDepth_of_parent hclone_lt hpar_clone, hx_eq, ← hS2_card]
    omega

/-- Nonnegative potential function for Weiner's online suffix tree / DAWG construction:
`parentDepth st st.last + (3 * st.text.size - totalTrans st.nodes)`. -/
@[expose] def weinerPotential (st : OnlineSTree α) : ℕ :=
  parentDepth st st.last + (3 * st.text.size - totalTrans st.nodes)

omit [LinearOrder α] in
theorem weinerPotential_empty : weinerPotential (empty (α := α)) = 0 := by
  simp [weinerPotential, empty_last, empty_text_size, parentDepth_empty_zero, totalTrans_empty]

/-- **Theorem 1 (`thm:weiner`, single-step amortized update bound)**:
for any valid `OnlineSTree` state `st` for `T` and any out-degree upper bound
`B ≥ maxOutDeg st.nodes` (e.g. `B = min (Fintype.card α) T.length` on a finite alphabet of size
`σ = Fintype.card α`, or `B = T.toFinset.card ≤ T.length` unconditionally), appending character `c`
updates `STree(T)` to `STree(T ++ [c])` in amortized time at most `40 * Nat.log 2 (B + 2) + 70`
with potential `weinerPotential st * (4 * Nat.log 2 (B + 2) + 5)`. -/
theorem weiner_online_step_amortized {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    {B : ℕ} (hB : maxOutDeg st.nodes ≤ B) :
    let res := step st c
    let st' := res.ret.1
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv st' (T ++ [c]) ∧
    res.time + weinerPotential st' * L ≤
      weinerPotential st * L + (40 * Nat.log 2 (B + 2) + 70) := by
  obtain ⟨hInv, hMet⟩ := stepAux_spec h c
  set resAux := stepAux st c
  set st' := resAux.ret.1
  set k1 := resAux.ret.2.2.1
  set k2 := resAux.ret.2.2.2.1
  set copiedCnt := resAux.ret.2.2.2.2
  set L := 4 * Nat.log 2 (B + 2) + 5
  have hstep_st' : (step st c).ret.1 = st' := by simp [step_ret, resAux, st']
  have hstep_time : (step st c).time = resAux.time := by simp [step_time, resAux]
  refine ⟨by rwa [hstep_st'], ?_⟩
  rw [hstep_st', hstep_time]
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  have hn' : st'.text.size = T.length + 1 := by
    have h1 := congrArg List.length hInv.text_eq
    simpa using h1
  have htot_le : totalTrans st.nodes ≤ 3 * st.text.size := by rw [hn]; exact h.totalTrans_le
  have htot'_le : totalTrans st'.nodes ≤ 3 * st'.text.size := by
    rw [hn']; simpa using hInv.totalTrans_le
  have htot_eq := hMet.totalTrans_eq
  have hsz_le : st.nodes.size ≤ st'.nodes.size := by
    have hev := hMet.ev_leaf
    cases hEv : resAux.ret.2.1 with
    | attach u l => rw [hEv] at hev; omega
    | split x y u l => rw [hEv] at hev; omega
  have hdepth := parentDepth_step_le h hInv hsz_le hMet.parent_summary
  have hpot_step : k1 + k2 + copiedCnt + weinerPotential st' ≤ weinerPotential st + 6 := by
    unfold weinerPotential
    omega
  have hlog : Nat.log 2 (maxOutDeg st.nodes + 2) ≤ Nat.log 2 (B + 2) :=
    Nat.log_mono_right (by omega)
  have hL_ge : 4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5 ≤ L := by omega
  have h4_le_L : 4 ≤ L := by omega
  have htime_le : resAux.time ≤ (k1 + k2 + copiedCnt + 4) * L + 20 := by
    have h1 := hMet.time_le
    have h2 : (k1 + k2 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) ≤
        (k1 + k2 + 4) * L := Nat.mul_le_mul_left _ hL_ge
    have h3 : 4 * copiedCnt ≤ copiedCnt * L := by
      rw [Nat.mul_comm 4 copiedCnt]; exact Nat.mul_le_mul_left _ h4_le_L
    have h4 : (k1 + k2 + 4) * L + copiedCnt * L = (k1 + k2 + copiedCnt + 4) * L := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hmul := Nat.mul_le_mul_right L hpot_step
  have h5 : (k1 + k2 + copiedCnt + weinerPotential st') * L =
      (k1 + k2 + copiedCnt) * L + weinerPotential st' * L := Nat.add_mul _ _ _
  have h6 : (weinerPotential st + 6) * L = weinerPotential st * L + 6 * L := Nat.add_mul _ _ _
  have h7 : (k1 + k2 + copiedCnt + 4) * L = (k1 + k2 + copiedCnt) * L + 4 * L := Nat.add_mul _ _ _
  have h8 : 10 * L + 20 = 40 * Nat.log 2 (B + 2) + 70 := by omega
  omega

/-- Auxiliary telescoping bound for `buildOnlineFrom` under a uniform out-degree cap `B`. -/
theorem weiner_online_buildFrom_amortized {st : OnlineSTree α} {T S : List α} (h : Inv st T)
    {B : ℕ} (hB : (T ++ S).toFinset.card ≤ B) :
    let res := buildOnlineFrom st S
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv res.ret (T ++ S) ∧
    res.time + weinerPotential res.ret * L ≤
      weinerPotential st * L + S.length * (40 * Nat.log 2 (B + 2) + 70) := by
  induction S generalizing st T with
  | nil =>
    simpa [buildOnlineFrom_nil] using h
  | cons c cs ih =>
    have hT_sub : T.toFinset.card ≤ B :=
      (Finset.card_le_card (fun a ha =>
        List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp ha)))).trans hB
    have hmaxB : maxOutDeg st.nodes ≤ B := h.maxOutDeg_le_card_toFinset.trans hT_sub
    have hstep := weiner_online_step_amortized h c hmaxB
    have hB' : ((T ++ [c]) ++ cs).toFinset.card ≤ B := by
      simpa [List.append_assoc] using hB
    have hrest := ih hstep.1 hB'
    simp only [buildOnlineFrom_cons, TimeM.ret_bind, TimeM.time_bind]
    refine ⟨by simpa [List.append_assoc] using hrest.1, ?_⟩
    have hlen : (c :: cs).length * (40 * Nat.log 2 (B + 2) + 70) =
        (40 * Nat.log 2 (B + 2) + 70) + cs.length * (40 * Nat.log 2 (B + 2) + 70) := by
      simp [Nat.succ_mul, Nat.add_comm]
    have hstep_t := hstep.2
    have hrest_t := hrest.2
    omega

/-- **Theorem 1 (`thm:weiner`, Weiner 1973 — general alphabet)**:
`buildOnline T` constructs `STree(T)` (with superimposed DAWG) in `O(n)` working space
(`spaceSize ≤ 10 * T.length + 1`) and total time
`≤ T.length * (40 * Nat.log 2 (T.toFinset.card + 2) + 70)` (`O(n log min{σ, n})`). -/
theorem weiner_online_total_time (T : List α) :
    let res := buildOnline T
    Inv res.ret T ∧
    res.ret.spaceSize ≤ 10 * T.length + 1 ∧
    res.time ≤ T.length * (40 * Nat.log 2 (T.toFinset.card + 2) + 70) := by
  have h := weiner_online_buildFrom_amortized (inv_empty (α := α)) (S := T)
    (B := T.toFinset.card) (by simp)
  simp only [List.nil_append, weinerPotential_empty, Nat.zero_mul, Nat.zero_add] at h
  exact ⟨h.1, h.1.spaceSize_le, Nat.le_trans (Nat.le_add_right _ _) h.2⟩

/-- **Theorem 1 (`thm:weiner`, Weiner 1973 — finite alphabet of size `σ = Fintype.card α`)**:
`STree(T)` is represented in `O(n)` space (`≤ 10 * n + 1`) and built online in total time
`O(n log min{σ, n})`, i.e., amortized `O(log min{σ, n})` time per appended character. -/
theorem weiner_online_total_time_fintype [Fintype α] (T : List α) :
    let res := buildOnline T
    Inv res.ret T ∧
    res.ret.spaceSize ≤ 10 * T.length + 1 ∧
    res.time ≤ T.length * (40 * Nat.log 2 (min (Fintype.card α) T.length + 2) + 70) := by
  have h := weiner_online_total_time T
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have hcard : T.toFinset.card ≤ min (Fintype.card α) T.length :=
    le_min (Finset.card_le_univ _) (List.toFinset_card_le T)
  have hlog := Nat.log_mono_right (b := 2) (by omega : T.toFinset.card + 2 ≤
    min (Fintype.card α) T.length + 2)
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Theorem 1 (`thm:weiner`, single-step finite-alphabet amortized corollary)**:
given a valid state `st` for `T` over an alphabet of size `σ = Fintype.card α`,
appending `c` takes amortized time `≤ 40 * Nat.log 2 (min σ T.length + 2) + 70`. -/
theorem weiner_online_step_amortized_fintype [Fintype α] {st : OnlineSTree α} {T : List α}
    (h : Inv st T) (c : α) :
    let res := step st c
    let st' := res.ret.1
    let B := min (Fintype.card α) T.length
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv st' (T ++ [c]) ∧
    st'.spaceSize ≤ 10 * (T.length + 1) + 1 ∧
    res.time + weinerPotential st' * L ≤
      weinerPotential st * L + (40 * Nat.log 2 (B + 2) + 70) := by
  have hstep := weiner_online_step_amortized h c h.maxOutDeg_le_min_card_length
  refine ⟨hstep.1, ?_, hstep.2⟩
  simpa using hstep.1.spaceSize_le

end PotentialAndAmortized

end OnlineSTree

end Papers.arxiv_2607_00612
