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

public import Papers.arxiv_2607_00612.OnlineSuffixTreeAttach

import Mathlib.Data.List.Infix

/-!
# Edge-Split Subcase and Full Invariant Preservation of `OnlineSTree`

This module proves Subcase 2b (edge-split / clone) of `OnlineSTree.stepAux`, combines all three
branches into `OnlineSTree.stepAux_spec`, derives `inv_step`, `inv_buildOnline`,
`stepAux_metrics`, and proves `stepAux_event_spec` linking `StepEvent` to `SuffixTreeSpec`.

## Main results

* `Papers.arxiv_2607_00612.OnlineSTree.stepAux_spec`: full invariant preservation and metrics.
* `Papers.arxiv_2607_00612.OnlineSTree.inv_step`, `OnlineSTree.inv_buildOnline`: invariant
  preservation across single-character appends and full online construction.
* `Papers.arxiv_2607_00612.OnlineSTree.stepAux_event_spec`: exact correspondence between the
  emitted `StepEvent` and `SuffixTreeSpec` (`insertionPointStr`, `leafStr`, attach/split).

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Peter Weiner, *Linear pattern matching algorithms*, FOCS 1973, pp. 1–11.
-/

public section

namespace Papers.arxiv_2607_00612

namespace OnlineSTree

open Cslib.Algorithms.Lean

section SplitBuilder

variable {α : Type*} [LinearOrder α]

/-- Opaque-state builder proving `Inv st' (T ++ [c])` for Subcase 2b (edge split + clone). -/
theorem inv_of_split_spec {st st' : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    {pid q x : ℕ} (hpid : pid < st.nodes.size) (hq : q < st.nodes.size) (hx : x < st.nodes.size)
    (hpar_q : (getNode st.nodes q).parent = some x)
    (hpid_lt_q : (getNode st.nodes pid).len + 1 < (getNode st.nodes q).len)
    (hx_lt_clone : (getNode st.nodes x).len < (getNode st.nodes pid).len + 1)
    (hpid_walk_q : dawgWalk st.nodes 0 (longestWord st pid ++ [c]) = some q)
    (hpid_suf_q : longestWord st pid ++ [c] <:+ longestWord st q)
    (hpidc_suf_Tc : longestWord st pid ++ [c] <:+ T ++ [c])
    (hx_suf_clone : longestWord st x <:+ longestWord st pid ++ [c])
    (htext : st'.text = st.text.push c)
    (hsize : st'.nodes.size = st.nodes.size + 2)
    (hlast : st'.last = st.nodes.size)
    (hleaf : st'.leafNodes = st.leafNodes.push st.nodes.size)
    (hins_sz : st'.insPoints.size = st.insPoints.size + 1)
    (hcur : getNode st'.nodes st.nodes.size =
      ⟨T.length + 1, some (st.nodes.size + 1), T.length + 1, .nil, .nil⟩)
    (hclone_lpf :
      (getNode st'.nodes (st.nodes.size + 1)).len = (getNode st.nodes pid).len + 1 ∧
      (getNode st'.nodes (st.nodes.size + 1)).parent = some x ∧
      (getNode st'.nodes (st.nodes.size + 1)).firstEndPos = (getNode st.nodes q).firstEndPos)
    (hold_lpf : ∀ v < st.nodes.size,
      (getNode st'.nodes v).len = (getNode st.nodes v).len ∧
      (getNode st'.nodes v).firstEndPos = (getNode st.nodes v).firstEndPos ∧
      (v ≠ q → (getNode st'.nodes v).parent = (getNode st.nodes v).parent) ∧
      (getNode st'.nodes q).parent = some (st.nodes.size + 1))
    (hval : ∀ v < st'.nodes.size,
      (getNode st'.nodes v).trans.Valid ∧ (getNode st'.nodes v).children.Valid)
    (htrans_lt : ∀ v < st'.nodes.size, ∀ a u,
      AVLMap.lookup a (getNode st'.nodes v).trans = some u → u < st'.nodes.size)
    (htrans_keys : ∀ v < st'.nodes.size, ∀ a,
      a ∈ (getNode st'.nodes v).trans.keys → a ∈ T ++ [c])
    (hchild_keys : ∀ v < st'.nodes.size, ∀ a,
      a ∈ (getNode st'.nodes v).children.keys → a ∈ T ++ [c])
    (hchild_spec : ∀ u < st'.nodes.size, ∀ a v,
      AVLMap.lookup a (getNode st'.nodes u).children = some v ↔
        v < st'.nodes.size ∧ (getNode st'.nodes v).parent = some u ∧
        (T ++ [c])[(getNode st'.nodes v).firstEndPos - (getNode st'.nodes u).len - 1]? = some a)
    (hsuf_dich : ∀ w, w <:+ T ++ [c] →
      (w.length ≤ (getNode st.nodes pid).len + 1 →
        w <:+ longestWord st pid ++ [c] ∧ (endPos T w).Nonempty) ∧
      ((getNode st.nodes pid).len + 1 < w.length → ¬ (endPos T w).Nonempty))
    (hdawg : ∀ w,
      ((endPos T w).Nonempty →
        ((dawgWalk st.nodes 0 w = some q ∧ w.length ≤ (getNode st.nodes pid).len + 1) →
          dawgWalk st'.nodes 0 w = some (st.nodes.size + 1)) ∧
        (¬ (dawgWalk st.nodes 0 w = some q ∧ w.length ≤ (getNode st.nodes pid).len + 1) →
          dawgWalk st'.nodes 0 w = dawgWalk st.nodes 0 w)) ∧
      (w <:+ T ++ [c] → (getNode st.nodes pid).len + 1 < w.length →
        dawgWalk st'.nodes 0 w = some st.nodes.size) ∧
      (¬ (endPos T w).Nonempty → ¬ (w <:+ T ++ [c]) → dawgWalk st'.nodes 0 w = none)) :
    Inv st' (T ++ [c]) := by
  have hq_ne0 : q ≠ 0 := by intro h0; subst h0; rw [h.root_len] at hpid_lt_q; omega
  have hbq := h.bounds q hq
  have htext' : st'.text.toList = T ++ [c] := by rw [htext, Array.toList_push, h.text_eq]
  have hlw_old : ∀ v < st.nodes.size, longestWord st' v = longestWord st v := fun v hv =>
    longestWord_eq_of_push h c htext hv (hold_lpf v hv).1 (hold_lpf v hv).2.1
  have hlw_cur : longestWord st' st.nodes.size = T ++ [c] :=
    longestWord_cur h c htext (by rw [hcur]) (by rw [hcur])
  have hlw_clone : longestWord st' (st.nodes.size + 1) = longestWord st pid ++ [c] :=
    longestWord_clone h c htext hpid hq hpid_suf_q hclone_lpf.1 hclone_lpf.2.2
  have hsuf_T_iff : ∀ w, (endPos T w).Nonempty →
      (w <:+ T ++ [c] ↔ w <:+ longestWord st pid ++ [c]) := by
    intro w hwT
    constructor
    · intro hws
      have hle : w.length ≤ (getNode st.nodes pid).len + 1 := by
        by_contra hgt; exact (hsuf_dich w hws).2 (by omega) hwT
      exact ((hsuf_dich w hws).1 hle).1
    · intro hs; exact hs.trans hpidc_suf_Tc
  have hT_suf_char : ∀ w, (endPos T w).Nonempty →
      (w <:+ longestWord st pid ++ [c] ↔
        (dawgWalk st.nodes 0 w = some q ∧ w.length ≤ (getNode st.nodes pid).len + 1) ∨
        ∃ v, dawgWalk st.nodes 0 w = some v ∧ IsAncestor st.nodes v x) := by
    intro w hwT
    constructor
    · intro hs
      have hs_q : w <:+ longestWord st q := hs.trans hpid_suf_q
      have hle : w.length ≤ (getNode st.nodes pid).len + 1 := by
        have h1 := hs.length_le
        simp only [List.length_append, List.length_singleton, h.length_longestWord hpid] at h1
        exact h1
      by_cases hgt : (getNode st.nodes x).len < w.length
      · left; exact ⟨by rw [h.state_class q hq w, hpar_q]; exact ⟨hs_q, hgt⟩, hle⟩
      · right
        have hs_x : w <:+ longestWord st x :=
          List.suffix_of_suffix_length_le hs_q (h.parent_isSuffix q hq x hpar_q)
            (by rw [h.length_longestWord hx]; omega)
        obtain ⟨v, hv_anc, hv_walk⟩ := h.isAncestor_of_suffix_longestWord hx hs_x
        exact ⟨v, hv_walk, hv_anc⟩
    · rintro (⟨hqw, hle⟩ | ⟨v, hv_walk, hv_anc⟩)
      · have hs_q := ((h.state_class q hq w).mp hqw).1
        exact List.suffix_of_suffix_length_le hs_q hpid_suf_q
          (by simpa [h.length_longestWord hpid] using hle)
      · have hv_lt := (hv_anc.len_le h hx).1
        have hw_v := ((h.state_class v hv_lt w).mp hv_walk).1
        exact (hw_v.trans (hv_anc.longestWord_isSuffix h hx)).trans hx_suf_clone
  refine
    { text_eq := htext'
      root_pos := by omega
      root_len := by rw [(hold_lpf 0 h.root_pos).1, h.root_len]
      root_parent := by rw [(hold_lpf 0 h.root_pos).2.2.1 hq_ne0.symm, h.root_parent]
      root_firstEndPos := by rw [(hold_lpf 0 h.root_pos).2.1, h.root_firstEndPos]
      last_lt := by omega
      leafNodes_size := by rw [hleaf, Array.size_push, h.leafNodes_size]; simp
      insPoints_size := by rw [hins_sz, h.insPoints_size]; simp
      valid_maps := hval
      bounds := ?_
      parent_wf := ?_
      trans_lt := htrans_lt
      trans_keys_mem := htrans_keys
      children_keys_mem := hchild_keys
      lang := ?_
      endPos_iff := ?_
      longest_mem := ?_
      state_class := ?_
      parent_isSuffix := ?_
      last_walk := ?_
      leaf_spec := ?_
      children_spec := hchild_spec }
  · -- bounds
    intro v hv
    by_cases hvc : v = st.nodes.size + 1
    · subst hvc; rw [hclone_lpf.1, hclone_lpf.2.2]; simp; omega
    · by_cases hvcur : v = st.nodes.size
      · subst hvcur; rw [hcur]; simp
      · have hv_lt : v < st.nodes.size := by omega
        rw [(hold_lpf v hv_lt).1, (hold_lpf v hv_lt).2.1]
        have := h.bounds v hv_lt; simp; omega
  · -- parent_wf
    intro v hv
    by_cases hvc : v = st.nodes.size + 1
    · subst hvc; rw [hclone_lpf.1, hclone_lpf.2.1]
      refine ⟨⟨fun h0 => by omega, fun h1 => by simp at h1⟩, fun p hp => ?_⟩
      cases Option.some.inj hp
      rw [(hold_lpf x hx).1]; exact ⟨by omega, by omega⟩
    · by_cases hvcur : v = st.nodes.size
      · subst hvcur; rw [hcur]
        refine ⟨⟨fun h0 => by have := h.root_pos; omega, fun h1 => by simp at h1⟩, fun p hp => ?_⟩
        cases Option.some.inj hp
        simp only [hclone_lpf.1]; exact ⟨by omega, by omega⟩
      · have hv_lt : v < st.nodes.size := by omega
        rw [(hold_lpf v hv_lt).1]
        by_cases hvq : v = q
        · subst v; rw [(hold_lpf q hq).2.2.2]
          refine ⟨⟨fun h0 => absurd h0 hq_ne0, fun h1 => by simp at h1⟩, fun p hp => ?_⟩
          cases Option.some.inj hp
          rw [hclone_lpf.1]; exact ⟨by omega, by omega⟩
        · rw [(hold_lpf v hv_lt).2.2.1 hvq]
          refine ⟨(h.parent_wf v hv_lt).1, fun p hpp => ?_⟩
          obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv_lt).2 p hpp
          rw [(hold_lpf p hp_lt).1]; exact ⟨by omega, hp_len⟩
  · -- lang
    intro w
    constructor
    · intro hsome
      by_cases hwT : (endPos T w).Nonempty
      · rw [endPos_append_singleton]; exact hwT.mono Finset.subset_union_left
      · by_cases hws : w <:+ T ++ [c]
        · rw [endPos_append_singleton]; simp [hws]
        · rw [(hdawg w).2.2 hwT hws] at hsome; simp at hsome
    · intro hne
      rw [endPos_append_singleton] at hne
      by_cases hwT : (endPos T w).Nonempty
      · by_cases hwc : dawgWalk st.nodes 0 w = some q ∧ w.length ≤ (getNode st.nodes pid).len + 1
        · rw [(hdawg w).1 hwT |>.1 hwc]; simp
        · rw [(hdawg w).1 hwT |>.2 hwc]; exact (h.lang w).mpr hwT
      · have hws : w <:+ T ++ [c] := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hwT, Finset.empty_union] at hne
          by_contra hns; simp [hns] at hne
        have hgt : (getNode st.nodes pid).len + 1 < w.length := by
          by_contra hle; exact hwT ((hsuf_dich w hws).1 (by omega)).2
        rw [(hdawg w).2.1 hws hgt]; simp
  · -- endPos_iff
    intro w₁ w₂ h₁ h₂
    by_cases h1T : (endPos T w₁).Nonempty <;> by_cases h2T : (endPos T w₂).Nonempty
    · rw [endPos_append_eq_iff, ← h.endPos_iff w₁ w₂ h1T h2T,
        hsuf_T_iff w₁ h1T, hsuf_T_iff w₂ h2T, hT_suf_char w₁ h1T, hT_suf_char w₂ h2T]
      by_cases hc1 : dawgWalk st.nodes 0 w₁ = some q ∧
        w₁.length ≤ (getNode st.nodes pid).len + 1 <;>
      by_cases hc2 : dawgWalk st.nodes 0 w₂ = some q ∧ w₂.length ≤ (getNode st.nodes pid).len + 1
      · rw [(hdawg w₁).1 h1T |>.1 hc1, (hdawg w₂).1 h2T |>.1 hc2]
        simp [hc1, hc2]
      · rw [(hdawg w₁).1 h1T |>.1 hc1, (hdawg w₂).1 h2T |>.2 hc2]
        obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp ((h.lang w₂).mpr h2T)
        have hv2_lt := h.dawgWalk_lt h.root_pos hv2
        rw [hv2] at hc2 ⊢
        constructor
        · intro heq; have := Option.some.inj heq; omega
        · rintro ⟨heq, hsiff⟩
          rw [hc1.1] at heq
          rcases hsiff.mp (Or.inl hc1) with h2c | ⟨v, hv, hva⟩
          · exact absurd h2c hc2
          · have hvq : v = q := Option.some.inj (hv.symm.trans heq.symm)
            subst v; have := (hva.len_le h hx).2; omega
      · rw [(hdawg w₁).1 h1T |>.2 hc1, (hdawg w₂).1 h2T |>.1 hc2]
        obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp ((h.lang w₁).mpr h1T)
        have hv1_lt := h.dawgWalk_lt h.root_pos hv1
        rw [hv1] at hc1 ⊢
        constructor
        · intro heq; have := Option.some.inj heq; omega
        · rintro ⟨heq, hsiff⟩
          rw [hc2.1] at heq
          rcases hsiff.mpr (Or.inl hc2) with h1c | ⟨v, hv, hva⟩
          · exact absurd h1c hc1
          · have hvq : v = q := Option.some.inj (hv.symm.trans heq)
            subst v; have := (hva.len_le h hx).2; omega
      · rw [(hdawg w₁).1 h1T |>.2 hc1, (hdawg w₂).1 h2T |>.2 hc2]
        exact ⟨fun heq => ⟨heq, by simp only [hc1, hc2, false_or]; rw [heq]⟩, fun h1 => h1.1⟩
    · have h2s : w₂ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h2T,
          Finset.empty_union] at h₂
        by_contra hns; simp [hns] at h₂
      have h2gt : (getNode st.nodes pid).len + 1 < w₂.length := by
        by_contra hle; exact h2T ((hsuf_dich w₂ h2s).1 (by omega)).2
      rw [(hdawg w₂).2.1 h2s h2gt, endPos_append_eq_singleton h2T h2s]
      constructor
      · intro heq
        by_cases hc1 : dawgWalk st.nodes 0 w₁ = some q ∧ w₁.length ≤ (getNode st.nodes pid).len + 1
        · rw [(hdawg w₁).1 h1T |>.1 hc1] at heq; have := Option.some.inj heq; omega
        · rw [(hdawg w₁).1 h1T |>.2 hc1] at heq
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.lang w₁).mpr h1T)
          have hv_lt := h.dawgWalk_lt h.root_pos hv
          rw [hv] at heq; have := Option.some.inj heq; omega
      · intro heq; exact absurd heq (endPos_append_ne_singleton_of_mem h1T)
    · have h1s : w₁ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h1T,
          Finset.empty_union] at h₁
        by_contra hns; simp [hns] at h₁
      have h1gt : (getNode st.nodes pid).len + 1 < w₁.length := by
        by_contra hle; exact h1T ((hsuf_dich w₁ h1s).1 (by omega)).2
      rw [(hdawg w₁).2.1 h1s h1gt, endPos_append_eq_singleton h1T h1s]
      constructor
      · intro heq
        by_cases hc2 : dawgWalk st.nodes 0 w₂ = some q ∧ w₂.length ≤ (getNode st.nodes pid).len + 1
        · rw [(hdawg w₂).1 h2T |>.1 hc2] at heq; have := Option.some.inj heq; omega
        · rw [(hdawg w₂).1 h2T |>.2 hc2] at heq
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.lang w₂).mpr h2T)
          have hv_lt := h.dawgWalk_lt h.root_pos hv
          rw [hv] at heq; have := Option.some.inj heq; omega
      · intro heq; exact absurd heq.symm (endPos_append_ne_singleton_of_mem h2T)
    · have h1s : w₁ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h1T,
          Finset.empty_union] at h₁
        by_contra hns; simp [hns] at h₁
      have h2s : w₂ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h2T,
          Finset.empty_union] at h₂
        by_contra hns; simp [hns] at h₂
      have h1gt : (getNode st.nodes pid).len + 1 < w₁.length := by
        by_contra hle; exact h1T ((hsuf_dich w₁ h1s).1 (by omega)).2
      have h2gt : (getNode st.nodes pid).len + 1 < w₂.length := by
        by_contra hle; exact h2T ((hsuf_dich w₂ h2s).1 (by omega)).2
      rw [(hdawg w₁).2.1 h1s h1gt, (hdawg w₂).2.1 h2s h2gt,
        endPos_append_eq_singleton h1T h1s, endPos_append_eq_singleton h2T h2s]
      simp
  · -- longest_mem
    intro v hv
    by_cases hvcur : v = st.nodes.size
    · subst hvcur; rw [hlw_cur]
      have htake_all : (T ++ [c]).take (T.length + 1) = T ++ [c] := List.take_of_length_le (by simp)
      refine ⟨(hdawg (T ++ [c])).2.1 (List.suffix_refl _) (by simp; omega),
        ⟨⟨T.length + 1, mem_endPos_iff.mpr ⟨by simp, by rw [htake_all]⟩⟩, fun a heq => ?_⟩⟩
      have hm : T.length + 1 ∈ endPos (T ++ [c]) (a :: (T ++ [c])) := by
        rw [heq]; exact mem_endPos_iff.mpr ⟨by simp, by rw [htake_all]⟩
      have := (mem_endPos_iff.mp hm).2.length_le; simp at this
    · by_cases hvc : v = st.nodes.size + 1
      · subst hvc; rw [hlw_clone]
        have hpidc_ne : (endPos T (longestWord st pid ++ [c])).Nonempty :=
          (h.lang _).mp (by simp [hpid_walk_q])
        have hlen_pidc : (longestWord st pid ++ [c]).length = (getNode st.nodes pid).len + 1 := by
          simp [h.length_longestWord hpid]
        refine ⟨(hdawg _).1 hpidc_ne |>.1 ⟨hpid_walk_q, hlen_pidc.le⟩,
          ⟨by rw [endPos_append_singleton]; exact hpidc_ne.mono Finset.subset_union_left,
           fun a heq => ?_⟩⟩
        have h1 := (endPos_append_eq_iff.mp heq).2.mpr hpidc_suf_Tc
        have h2 := (hsuf_dich _ h1).2 (by simp [hlen_pidc])
        have h3 : (endPos T (a :: (longestWord st pid ++ [c]))).Nonempty := by
          rw [(endPos_append_eq_iff.mp heq).1]; exact hpidc_ne
        exact h2 h3
      · have hv_lt : v < st.nodes.size := by omega
        rw [hlw_old v hv_lt]
        have hlm := h.longest_mem v hv_lt
        have hnot_cl : ¬ (dawgWalk st.nodes 0 (longestWord st v) = some q ∧
            (longestWord st v).length ≤ (getNode st.nodes pid).len + 1) := by
          rintro ⟨hqw, hle⟩
          have hvq : v = q := Option.some.inj (hlm.1.symm.trans hqw)
          subst hvq; rw [h.length_longestWord hq] at hle; omega
        refine ⟨((hdawg _).1 hlm.2.nonempty |>.2 hnot_cl).trans hlm.1,
          ⟨by rw [endPos_append_singleton]; exact hlm.2.nonempty.mono Finset.subset_union_left,
           fun a heq => hlm.2.maximal a (endPos_append_eq_iff.mp heq).1⟩⟩
  · -- state_class
    intro v hv w
    by_cases hvcur : v = st.nodes.size
    · subst hvcur; simp only [hlw_cur, hcur, hclone_lpf.1]
      constructor
      · intro hw
        by_cases hwT : (endPos T w).Nonempty
        · by_cases hwc : dawgWalk st.nodes 0 w = some q ∧ w.length ≤ (getNode st.nodes pid).len + 1
          · rw [(hdawg w).1 hwT |>.1 hwc] at hw; have := Option.some.inj hw; omega
          · rw [(hdawg w).1 hwT |>.2 hwc] at hw
            have := h.dawgWalk_lt h.root_pos hw; omega
        · by_cases hws : w <:+ T ++ [c]
          · have hgt : (getNode st.nodes pid).len + 1 < w.length := by
              by_contra hle; exact hwT ((hsuf_dich w hws).1 (by omega)).2
            exact ⟨hws, hgt⟩
          · rw [(hdawg w).2.2 hwT hws] at hw; simp at hw
      · rintro ⟨hws, hgt⟩; exact (hdawg w).2.1 hws hgt
    · by_cases hvc : v = st.nodes.size + 1
      · subst hvc; simp only [hlw_clone, hclone_lpf.2.1, (hold_lpf x hx).1]
        constructor
        · intro hw
          by_cases hwT : (endPos T w).Nonempty
          · by_cases hwc : dawgWalk st.nodes 0 w = some q ∧
                w.length ≤ (getNode st.nodes pid).len + 1
            · have hcls := (h.state_class q hq w).mp hwc.1
              rw [hpar_q] at hcls
              exact ⟨List.suffix_of_suffix_length_le hcls.1 hpid_suf_q
                (by simpa [h.length_longestWord hpid] using hwc.2), hcls.2⟩
            · rw [(hdawg w).1 hwT |>.2 hwc] at hw
              have := h.dawgWalk_lt h.root_pos hw; omega
          · by_cases hws : w <:+ T ++ [c]
            · have hgt : (getNode st.nodes pid).len + 1 < w.length := by
                by_contra hle; exact hwT ((hsuf_dich w hws).1 (by omega)).2
              rw [(hdawg w).2.1 hws hgt] at hw; have := Option.some.inj hw; omega
            · rw [(hdawg w).2.2 hwT hws] at hw; simp at hw
        · rintro ⟨hws, hgt⟩
          have hw_q : dawgWalk st.nodes 0 w = some q := by
            rw [h.state_class q hq w, hpar_q]; exact ⟨hws.trans hpid_suf_q, hgt⟩
          have hwT : (endPos T w).Nonempty := (h.lang w).mp (by simp [hw_q])
          have hle : w.length ≤ (getNode st.nodes pid).len + 1 := by
            have h1 := hws.length_le
            simp only [List.length_append, List.length_singleton, h.length_longestWord hpid] at h1
            exact h1
          exact (hdawg w).1 hwT |>.1 ⟨hw_q, hle⟩
      · have hv_lt : v < st.nodes.size := by omega
        rw [hlw_old v hv_lt]
        by_cases hvq : v = q
        · subst v; simp only [(hold_lpf q hq).2.2.2, hclone_lpf.1]
          constructor
          · intro hw
            by_cases hwT : (endPos T w).Nonempty
            · by_cases hwc : dawgWalk st.nodes 0 w = some q ∧
                  w.length ≤ (getNode st.nodes pid).len + 1
              · rw [(hdawg w).1 hwT |>.1 hwc] at hw; have := Option.some.inj hw; omega
              · rw [(hdawg w).1 hwT |>.2 hwc] at hw
                have hcls := (h.state_class q hq w).mp hw
                exact ⟨hcls.1, by by_contra hle; exact hwc ⟨hw, by omega⟩⟩
            · by_cases hws : w <:+ T ++ [c]
              · have hgt : (getNode st.nodes pid).len + 1 < w.length := by
                  by_contra hle; exact hwT ((hsuf_dich w hws).1 (by omega)).2
                rw [(hdawg w).2.1 hws hgt] at hw; have := Option.some.inj hw; omega
              · rw [(hdawg w).2.2 hwT hws] at hw; simp at hw
          · rintro ⟨hws, hgt⟩
            have hw_q : dawgWalk st.nodes 0 w = some q := by
              rw [h.state_class q hq w, hpar_q]; exact ⟨hws, by omega⟩
            have hwT : (endPos T w).Nonempty := (h.lang w).mp (by simp [hw_q])
            rw [(hdawg w).1 hwT |>.2 (fun h1 => by omega), hw_q]
        · refine Iff.trans
              (?_ : dawgWalk st'.nodes 0 w = some v ↔ dawgWalk st.nodes 0 w = some v) (by
            rw [h.state_class v hv_lt w, (hold_lpf v hv_lt).2.2.1 hvq]
            cases hpp : (getNode st.nodes v).parent with
            | none => rfl
            | some p => simp only [(hold_lpf p ((h.parent_wf v hv_lt).2 p hpp).1).1])
          constructor
          · intro hw
            by_cases hwT : (endPos T w).Nonempty
            · by_cases hwc : dawgWalk st.nodes 0 w = some q ∧
                  w.length ≤ (getNode st.nodes pid).len + 1
              · rw [(hdawg w).1 hwT |>.1 hwc] at hw; have := Option.some.inj hw; omega
              · rwa [(hdawg w).1 hwT |>.2 hwc] at hw
            · by_cases hws : w <:+ T ++ [c]
              · have hgt : (getNode st.nodes pid).len + 1 < w.length := by
                  by_contra hle; exact hwT ((hsuf_dich w hws).1 (by omega)).2
                rw [(hdawg w).2.1 hws hgt] at hw; have := Option.some.inj hw; omega
              · rw [(hdawg w).2.2 hwT hws] at hw; simp at hw
          · intro hw
            have hwT : (endPos T w).Nonempty := (h.lang w).mp (by simp [hw])
            have hnot : ¬ (dawgWalk st.nodes 0 w = some q ∧
                w.length ≤ (getNode st.nodes pid).len + 1) := by
              rintro ⟨hqw, _⟩; exact hvq (Option.some.inj (hw.symm.trans hqw))
            rwa [(hdawg w).1 hwT |>.2 hnot]
  · -- parent_isSuffix
    intro v hv p hp
    by_cases hvcur : v = st.nodes.size
    · subst hvcur; rw [hcur] at hp; cases Option.some.inj hp
      rw [hlw_clone, hlw_cur]; exact hpidc_suf_Tc
    · by_cases hvc : v = st.nodes.size + 1
      · subst hvc; rw [hclone_lpf.2.1] at hp; cases Option.some.inj hp
        rw [hlw_old x hx, hlw_clone]; exact hx_suf_clone
      · have hv_lt : v < st.nodes.size := by omega
        by_cases hvq : v = q
        · subst v; rw [(hold_lpf q hq).2.2.2] at hp; cases Option.some.inj hp
          rw [hlw_clone, hlw_old q hq]; exact hpid_suf_q
        · rw [(hold_lpf v hv_lt).2.2.1 hvq] at hp
          have hp_lt := ((h.parent_wf v hv_lt).2 p hp).1
          rw [hlw_old p hp_lt, hlw_old v hv_lt]
          exact h.parent_isSuffix v hv_lt p hp
  · -- last_walk
    rw [hlast]; exact (hdawg (T ++ [c])).2.1 (List.suffix_refl _) (by simp; omega)
  · -- leaf_spec
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [hleaf]
    by_cases hilt : i < T.length
    · have hi_arr : i < st.leafNodes.size := by rw [h.leafNodes_size]; exact hilt
      have hget : (st.leafNodes.push st.nodes.size).getD i 0 = st.leafNodes.getD i 0 := by
        simp [Array.getD, hi_arr, Nat.lt_succ_of_lt hi_arr, Array.getElem_push_lt hi_arr]
      change (st.leafNodes.push st.nodes.size).getD i 0 < st'.nodes.size ∧
        dawgWalk st'.nodes 0 (prefixOf (T ++ [c]) i) =
          some ((st.leafNodes.push st.nodes.size).getD i 0) ∧
        (getNode st'.nodes ((st.leafNodes.push st.nodes.size).getD i 0)).len = i + 1
      rw [hget]
      obtain ⟨hlv_lt, hlv_walk, hlv_len⟩ := h.leaf_spec i hilt
      have hpre_eq : prefixOf (T ++ [c]) i = prefixOf T i := by
        simp only [prefixOf]; exact List.take_append_of_le_length (by omega)
      rw [hpre_eq]
      have hne : (endPos T (prefixOf T i)).Nonempty := (h.lang _).mp (by simp [hlv_walk])
      have hnot_cl : ¬ (dawgWalk st.nodes 0 (prefixOf T i) = some q ∧
          (prefixOf T i).length ≤ (getNode st.nodes pid).len + 1) := by
        rintro ⟨hqw, hle⟩
        have hlvq : st.leafNodes.getD i 0 = q := Option.some.inj (hlv_walk.symm.trans hqw)
        rw [hlvq] at hlv_len
        rw [length_prefixOf hilt] at hle
        omega
      exact ⟨by omega, ((hdawg _).1 hne |>.2 hnot_cl).trans hlv_walk,
        (hold_lpf _ hlv_lt).1.trans hlv_len⟩
    · have hi_eq : i = T.length := by omega
      subst hi_eq
      have hget : (st.leafNodes.push st.nodes.size).getD T.length 0 = st.nodes.size := by
        rw [← h.leafNodes_size]; simp [Array.getD]
      change (st.leafNodes.push st.nodes.size).getD T.length 0 < st'.nodes.size ∧
        dawgWalk st'.nodes 0 (prefixOf (T ++ [c]) T.length) =
          some ((st.leafNodes.push st.nodes.size).getD T.length 0) ∧
        (getNode st'.nodes ((st.leafNodes.push st.nodes.size).getD T.length 0)).len = T.length + 1
      rw [hget]
      have hpre_eq : prefixOf (T ++ [c]) T.length = T ++ [c] := by
        simp only [prefixOf]; exact List.take_of_length_le (by simp)
      rw [hpre_eq]
      exact ⟨by omega, (hdawg (T ++ [c])).2.1 (List.suffix_refl _) (by simp; omega),
        by rw [hcur]⟩

end SplitBuilder

section Case2b

variable {α : Type*} [LinearOrder α]

/-- Subcase 2b (`pOpt = some pid`, `q.len ≠ pid.len + 1`): edge-split / clone preservation and
metrics for `OnlineSTree.stepAux`. -/
theorem stepAux_case2b {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) {pid q : ℕ}
    (hpOpt : (loop1 c st.nodes.size (st.text.size + 2)
      (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
      (some st.last) 0).ret.2.1 = some pid)
    (hlook_st : AVLMap.lookup c (getNode st.nodes pid).trans = some q)
    (hqeq : (getNode st.nodes q).len ≠ (getNode st.nodes pid).len + 1) :
    let res := stepAux st c
    let st' := res.ret.1
    let ev := res.ret.2.1
    let k1 := res.ret.2.2.1
    let k2 := res.ret.2.2.2.1
    let copiedCnt := res.ret.2.2.2.2
    Inv st' (T ++ [c]) ∧ StepMetrics st st' c ev k1 k2 copiedCnt res.time := by
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  let curInit : STNode α := ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩
  let nodes0 := st.nodes.push curInit
  have hloop1 := loop1_step_spec h c
  dsimp only at hloop1
  generalize hl1_eq :
      loop1 c st.nodes.size (st.text.size + 2) nodes0 (some st.last) 0 = l1 at hloop1 hpOpt ⊢
  rcases hl1_ret : l1.ret with ⟨nodes1, pOpt, k1⟩
  simp only [hl1_ret] at hloop1 hpOpt
  subst hpOpt
  rcases hloop1 with ⟨hn1_size, hn1_cur, hn1_fields, hn1_stop, hn1_none, hn1_pos, hn1_neg,
    hn1_keys, hn1_szinc, hn1_tot, hn1_time⟩
  obtain ⟨hpid_lt, hpid_anc, _⟩ := hn1_stop pid rfl
  have hlook_n1 : AVLMap.lookup c (getNode nodes1 pid).trans = some q := by
    rw [hn1_neg pid hpid_lt c (fun h1 => by have := h1.2.2 pid rfl; omega), hlook_st]
  have hq_lt : q < st.nodes.size := h.trans_lt pid hpid_lt c q hlook_st
  have hpid_walk_q : dawgWalk st.nodes 0 (longestWord st pid ++ [c]) = some q := by
    rw [dawgWalk_append_singleton_of_some (h.longest_mem pid hpid_lt).1, hlook_st]
  have hpid_suf_q : longestWord st pid ++ [c] <:+ longestWord st q :=
    ((h.state_class q hq_lt _).mp hpid_walk_q).1
  have hpid_len_le_q : (getNode st.nodes pid).len + 1 ≤ (getNode st.nodes q).len := by
    have h1 := hpid_suf_q.length_le
    simp only [List.length_append, List.length_singleton, h.length_longestWord hpid_lt,
      h.length_longestWord hq_lt] at h1; exact h1
  have hpid_lt_q : (getNode st.nodes pid).len + 1 < (getNode st.nodes q).len := by omega
  have hq_len_le_T : (getNode st.nodes q).len ≤ T.length := h.len_le_length hq_lt
  have hq_ne0 : q ≠ 0 := by intro h0; subst h0; rw [h.root_len] at hpid_lt_q; omega
  obtain ⟨x, hpar_q⟩ : ∃ x, (getNode st.nodes q).parent = some x := by
    cases hp : (getNode st.nodes q).parent with
    | none => exact absurd ((h.parent_wf q hq_lt).1.mpr hp) hq_ne0
    | some x => exact ⟨x, rfl⟩
  obtain ⟨hx_lt, hx_len_lt_q⟩ := (h.parent_wf q hq_lt).2 x hpar_q
  have hx_lt_clone : (getNode st.nodes x).len < (getNode st.nodes pid).len + 1 := by
    have hcls := (h.state_class q hq_lt (longestWord st pid ++ [c])).mp hpid_walk_q
    rw [hpar_q] at hcls; simpa [h.length_longestWord hpid_lt] using hcls.2
  have hx_suf_clone : longestWord st x <:+ longestWord st pid ++ [c] :=
    List.suffix_of_suffix_length_le (h.parent_isSuffix q hq_lt x hpar_q) hpid_suf_q
      (by simp [h.length_longestWord hx_lt, h.length_longestWord hpid_lt]; omega)
  have hpid_suf_T : longestWord st pid <:+ T := by
    rw [← h.longestWord_last]; exact hpid_anc.longestWord_isSuffix h h.last_lt
  have hpidc_suf_Tc : longestWord st pid ++ [c] <:+ T ++ [c] := isSuffix_append_right hpid_suf_T
  have hpnd_len : (getNode nodes1 pid).len = (getNode st.nodes pid).len :=
    (hn1_fields pid hpid_lt).1
  have hqnd_f := hn1_fields q hq_lt
  have hxnd_f := hn1_fields x hx_lt
  have hbq := h.bounds q hq_lt
  have hxq_ne : x ≠ q := by intro hEq; subst hEq; omega
  have hqeq_n1 : (getNode nodes1 q).len ≠ (getNode nodes1 pid).len + 1 := by
    rw [hqnd_f.1, hpnd_len]; exact hqeq
  have hx_getD : (getNode nodes1 q).parent.getD 0 = x := by rw [hqnd_f.2.1, hpar_q]; rfl
  -- Generalize intermediate values of Subcase 2b so `whnf` never unfolds them!
  let clone := nodes1.size
  have hclone_eq : clone = st.nodes.size + 1 := hn1_size
  let cloneLen := (getNode nodes1 pid).len + 1
  have hcloneLen_eq : cloneLen = (getNode st.nodes pid).len + 1 := by simp [cloneLen, hpnd_len]
  generalize haQ_eq :
      (st.text.push c).getD ((getNode nodes1 q).firstEndPos - cloneLen - 1) c = aQ
  generalize haCur_eq : (st.text.push c).getD (st.text.size - cloneLen) c = aCur
  generalize haX_eq :
      (st.text.push c).getD ((getNode nodes1 q).firstEndPos - (getNode nodes1 x).len - 1) c = aX
  let cloneChildren0 := AVLMap.insert aQ q (.nil : AVLMap α ℕ)
  let cloneChildren := AVLMap.insert aCur st.nodes.size cloneChildren0
  let cloneNode : STNode α :=
    ⟨cloneLen, some x, (getNode nodes1 q).firstEndPos, cloneChildren, (getNode nodes1 q).trans⟩
  generalize hnodes2_eq : nodes1.push cloneNode = nodes2
  generalize hnodes3_eq : setNode nodes2 q { getNode nodes1 q with parent := some clone } = nodes3
  generalize hnodes4_eq :
      setNode nodes3 st.nodes.size { curInit with parent := some clone } = nodes4
  have hac := addChild_spec nodes4 x aX clone
  generalize hac_eq : addChild nodes4 x aX clone = acRes at hac
  generalize hnodes5_eq : acRes.ret = nodes5 at hac
  have hnodes5_def : nodes5 = setNode nodes4 x
      { getNode nodes4 x with children := AVLMap.insert aX clone (getNode nodes4 x).children } :=
    hnodes5_eq.symm.trans hac.1
  -- Sizes & node-field identities for `nodes2..nodes5`.
  have hnodes2_size : nodes2.size = st.nodes.size + 2 := by
    rw [← hnodes2_eq, Array.size_push, hn1_size]
  have hnodes3_size : nodes3.size = st.nodes.size + 2 := by
    rw [← hnodes3_eq, size_setNode, hnodes2_size]
  have hnodes4_size : nodes4.size = st.nodes.size + 2 := by
    rw [← hnodes4_eq, size_setNode, hnodes3_size]
  have hq_lt2 : q < nodes2.size := by omega
  have hcur_lt3 : st.nodes.size < nodes3.size := by omega
  have hx_lt4 : x < nodes4.size := by omega
  have hnodes5_size : nodes5.size = st.nodes.size + 2 := by
    rw [hnodes5_def, size_setNode, hnodes4_size]
  have hn5_clone : getNode nodes5 clone = cloneNode := by
    rw [hnodes5_def, getNode_setNode_ne (by omega : clone ≠ x), ← hnodes4_eq,
      getNode_setNode_ne (by omega : clone ≠ st.nodes.size), ← hnodes3_eq,
      getNode_setNode_ne (by omega : clone ≠ q), ← hnodes2_eq, getNode_push_self]
  have hn5_cur : getNode nodes5 st.nodes.size =
      ⟨T.length + 1, some clone, T.length + 1, .nil, .nil⟩ := by
    rw [hnodes5_def, getNode_setNode_ne (by omega : st.nodes.size ≠ x), ← hnodes4_eq,
      getNode_setNode_self hcur_lt3]
    simp [curInit, hn]
  have hn5_q : getNode nodes5 q = { getNode nodes1 q with parent := some clone } := by
    rw [hnodes5_def, getNode_setNode_ne hxq_ne.symm, ← hnodes4_eq,
      getNode_setNode_ne (by omega : q ≠ st.nodes.size), ← hnodes3_eq, getNode_setNode_self hq_lt2]
  have hn4_x : getNode nodes4 x = getNode nodes1 x := by
    rw [← hnodes4_eq, getNode_setNode_ne (by omega : x ≠ st.nodes.size), ← hnodes3_eq,
      getNode_setNode_ne hxq_ne, ← hnodes2_eq, getNode_push_lt (by omega : x < nodes1.size)]
  have hn5_x : getNode nodes5 x =
      { getNode nodes1 x with children := AVLMap.insert aX clone (getNode nodes1 x).children } := by
    rw [hnodes5_def, getNode_setNode_self hx_lt4, hn4_x]
  have hn5_other : ∀ v < st.nodes.size, v ≠ q → v ≠ x → getNode nodes5 v = getNode nodes1 v := by
    intro v hv hvq hvx
    rw [hnodes5_def, getNode_setNode_ne hvx, ← hnodes4_eq,
      getNode_setNode_ne (by omega : v ≠ st.nodes.size), ← hnodes3_eq,
      getNode_setNode_ne hvq, ← hnodes2_eq, getNode_push_lt (by omega : v < nodes1.size)]
  have hn5_trans_old : ∀ v < st.nodes.size, (getNode nodes5 v).trans =
    (getNode nodes1 v).trans := by
    intro v hv
    by_cases hvq : v = q
    · subst v; rw [hn5_q]
    · by_cases hvx : v = x
      · subst v; rw [hn5_x]
      · rw [hn5_other v hv hvq hvx]
  have hn5_len_old : ∀ v < st.nodes.size, (getNode nodes5 v).len = (getNode st.nodes v).len := by
    intro v hv
    by_cases hvq : v = q
    · subst v; rw [hn5_q]; exact hqnd_f.1
    · by_cases hvx : v = x
      · subst v; rw [hn5_x]; exact hxnd_f.1
      · rw [hn5_other v hv hvq hvx]; exact (hn1_fields v hv).1
  have hn5_par_old : ∀ v < st.nodes.size, v ≠ q →
      (getNode nodes5 v).parent = (getNode st.nodes v).parent := by
    intro v hv hvq
    by_cases hvx : v = x
    · subst v; rw [hn5_x]; exact hxnd_f.2.1
    · rw [hn5_other v hv hvq hvx]; exact (hn1_fields v hv).2.1
  -- Apply `loop2_spec` and generalize `l2`, `nodes6`, `k2`, `st'`!
  have hloop2 := loop2_spec h c q clone (st.text.size + 2) nodes5 (some pid) 0
    hnodes5_size hq_lt
    (fun v hv => by
      rw [hnodes5_size] at hv
      by_cases hvc : v = clone
      · subst hvc; rw [hn5_clone]; exact hqnd_f.2.2.2.2
      · by_cases hvcur : v = st.nodes.size
        · subst hvcur; rw [hn5_cur]; exact AVLMap.valid_nil
        · have hv_lt : v < st.nodes.size := by omega
          rw [hn5_trans_old v hv_lt]; exact (hn1_fields v hv_lt).2.2.2.2)
    hn5_par_old hn5_len_old
    (fun r hr => by cases Option.some.inj hr; exact ⟨hpid_lt, by omega, by omega⟩)
    (fun v hv => by
      rw [hn5_trans_old v hv]
      have h1 := hn1_szinc v hv; have h2 := (trans_size_le_maxOutDeg hv).1; omega)
  generalize hl2_eq : loop2 c q clone (st.text.size + 2) nodes5 (some pid) 0 = l2 at hloop2
  rcases hl2_ret : l2.ret with ⟨nodes6, k2⟩
  simp only [hl2_ret] at hloop2
  rcases hloop2 with ⟨hn6_size, hn6_tval, hn6_lpfch, hn6_tr_ge, hn6_tr_pos, hn6_tr_neg,
    ⟨S2, hS2_card, hS2_mem⟩, _, hn6_tot, hn6_time⟩
  simp only [Nat.sub_zero] at hS2_card hn6_time
  generalize hst'_eq :
      OnlineSTree.mk nodes6 (st.text.push c) st.nodes.size
        (st.leafNodes.push st.nodes.size) (st.insPoints.push clone) = st'
  have hst'_nodes : st'.nodes = nodes6 := by rw [← hst'_eq]
  have hst'_text : st'.text = st.text.push c := by rw [← hst'_eq]
  have hst'_last : st'.last = st.nodes.size := by rw [← hst'_eq]
  have hst'_leaf : st'.leafNodes = st.leafNodes.push st.nodes.size := by rw [← hst'_eq]
  have hst'_ins : st'.insPoints = st.insPoints.push clone := by rw [← hst'_eq]
  have hstep_ret :
      (stepAux st c).ret = (st', .split x q clone st.nodes.size, k1, k2,
        (getNode nodes1 q).trans.size) := by
    have hnodes4_eq' :
        setNode nodes3 st.nodes.size
          ⟨st.text.size + 1, some clone, st.text.size + 1, .nil, .nil⟩ = nodes4 := hnodes4_eq
    have hstep := (stepAux_of_loop1_some_split (hl1_eq.symm ▸ hl1_ret) hlook_n1 hqeq_n1).1
    simpa only [hx_getD, clone, cloneLen, haQ_eq, haCur_eq, haX_eq, cloneChildren0,
      cloneChildren, cloneNode, hnodes2_eq, hnodes3_eq, hnodes4_eq', hac_eq, hnodes5_eq,
      hl2_eq, hl2_ret, hst'_eq] using hstep
  have hstep_time : (stepAux st c).time =
      1 + l1.time + AVLMap.lookupCost c (getNode nodes1 pid).trans +
      (getNode nodes1 q).trans.size +
      (AVLMap.insertCost aQ (.nil : AVLMap α ℕ) + AVLMap.insertCost aCur cloneChildren0 + 2) +
      acRes.time + l2.time := by
    have hnodes4_eq' :
        setNode nodes3 st.nodes.size
          ⟨st.text.size + 1, some clone, st.text.size + 1, .nil, .nil⟩ = nodes4 := hnodes4_eq
    have hstep := (stepAux_of_loop1_some_split (hl1_eq.symm ▸ hl1_ret) hlook_n1 hqeq_n1).2
    simpa only [curInit, nodes0, hl1_eq, hx_getD, clone, cloneLen, haQ_eq, haCur_eq, haX_eq,
      cloneChildren0, cloneChildren, cloneNode, hnodes2_eq, hnodes3_eq, hnodes4_eq', hac_eq,
      hnodes5_eq, hl2_eq] using hstep
  -- Suffix dichotomy & character identities (`aQ`, `aCur`, `aX`, `aQ ≠ aCur`).
  have hsuf_dich : ∀ w, w <:+ T ++ [c] →
      (w.length ≤ (getNode st.nodes pid).len + 1 →
        w <:+ longestWord st pid ++ [c] ∧ (endPos T w).Nonempty) ∧
      ((getNode st.nodes pid).len + 1 < w.length → ¬ (endPos T w).Nonempty) := by
    intro w hws
    constructor
    · intro hle
      have hs : w <:+ longestWord st pid ++ [c] :=
        List.suffix_of_suffix_length_le hws hpidc_suf_Tc
          (by simpa [h.length_longestWord hpid_lt] using hle)
      exact ⟨hs, (h.longest_mem q hq_lt).2.nonempty.mono
        (endPos_subset_of_suffix (hs.trans hpid_suf_q))⟩
    · intro hgt hne
      have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨u, rfl, hu_suf⟩ := suffix_append_singleton_cases hws hwne
      obtain ⟨v, hv_anc, hv_walk⟩ := (h.isSuffix_iff_dawgWalk_ancestor u).mp hu_suf
      have hv_lt := (hv_anc.len_le h h.last_lt).1
      have hv_len : (getNode st.nodes pid).len < (getNode st.nodes v).len := by
        have hu_le : u.length ≤ (getNode st.nodes v).len := by
          have := ((h.state_class v hv_lt u).mp hv_walk).1.length_le
          rwa [h.length_longestWord hv_lt] at this
        simp only [List.length_append, List.length_singleton] at hgt; omega
      have hv_none := hn1_none v hv_anc (fun p' hp' => by cases Option.some.inj hp'; exact hv_len)
      have hsome := (h.lang (u ++ [c])).mpr hne
      rw [dawgWalk_append_singleton_of_some hv_walk, hv_none] at hsome; simp at hsome
  have htext_push : (st.text.push c).toList = T ++ [c] := by rw [Array.toList_push, h.text_eq]
  have haQ_getT : T[(getNode st.nodes q).firstEndPos - cloneLen - 1]? = some aQ := by
    have hidx : (getNode nodes1 q).firstEndPos - cloneLen - 1 < T.length := by
      have : (getNode nodes1 q).firstEndPos = (getNode st.nodes q).firstEndPos := hqnd_f.2.2.1
      omega
    have hidx' : (getNode nodes1 q).firstEndPos - cloneLen - 1 < (st.text.push c).size := by
      rw [Array.size_push]; omega
    have h1 : aQ = (st.text.push c)[(getNode nodes1 q).firstEndPos - cloneLen - 1]'hidx' := by
      rw [← haQ_eq]; simp only [Array.getD, hidx', ↓reduceDIte]; rfl
    have h2 : (st.text.push c).toList[(getNode nodes1 q).firstEndPos - cloneLen - 1]'(by
        simpa [htext_push] using hidx') =
        (st.text.push c)[(getNode nodes1 q).firstEndPos - cloneLen - 1]'hidx' := rfl
    have h3 : (T ++ [c])[(getNode nodes1 q).firstEndPos - cloneLen - 1]? = some aQ := by
      rw [List.getElem?_eq_getElem (by simp; omega), h1, ← h2]; simp only [htext_push]
    rw [List.getElem?_append_left hidx] at h3
    simpa [hqnd_f.2.2.1] using h3
  have haCur_get : (T ++ [c])[T.length - cloneLen]? = some aCur := by
    have hidx : st.text.size - cloneLen < (st.text.push c).size := by rw [Array.size_push]; omega
    have h1 : aCur = (st.text.push c)[st.text.size - cloneLen]'hidx := by
      rw [← haCur_eq]; simp only [Array.getD, hidx, ↓reduceDIte]; rfl
    have h2 : (st.text.push c).toList[st.text.size - cloneLen]'(by simpa [htext_push] using hidx) =
        (st.text.push c)[st.text.size - cloneLen]'hidx := rfl
    rw [List.getElem?_eq_getElem (by simp; omega), h1, ← h2]; simp only [htext_push, hn]
  have haX_getT :
      T[(getNode st.nodes q).firstEndPos - (getNode st.nodes x).len - 1]? = some aX := by
    have hidx : (getNode nodes1 q).firstEndPos - (getNode nodes1 x).len - 1 < T.length := by
      have h1 : (getNode nodes1 q).firstEndPos = (getNode st.nodes q).firstEndPos := hqnd_f.2.2.1
      have h2 : (getNode nodes1 x).len = (getNode st.nodes x).len := hxnd_f.1
      omega
    have hidx' : (getNode nodes1 q).firstEndPos - (getNode nodes1 x).len - 1 <
        (st.text.push c).size := by rw [Array.size_push]; omega
    have h1 : aX =
        (st.text.push c)[(getNode nodes1 q).firstEndPos - (getNode nodes1 x).len - 1]'hidx' := by
      rw [← haX_eq]; simp only [Array.getD, hidx', ↓reduceDIte]; rfl
    have h2 : (st.text.push c).toList[(getNode nodes1 q).firstEndPos - (getNode nodes1 x).len - 1]'(
        by simpa [htext_push] using hidx') =
        (st.text.push c)[(getNode nodes1 q).firstEndPos - (getNode nodes1 x).len - 1]'hidx' := rfl
    have h3 : (T ++ [c])[(getNode nodes1 q).firstEndPos - (getNode nodes1 x).len - 1]? =
      some aX := by
      rw [List.getElem?_eq_getElem (by simp; omega), h1, ← h2]; simp only [htext_push]
    rw [List.getElem?_append_left hidx] at h3
    simpa [hqnd_f.2.2.1, hxnd_f.1] using h3
  have haQ_ne_aCur : aQ ≠ aCur := by
    intro hEq
    have hpidc_eq : longestWord st pid ++ [c] =
        (T.take (getNode st.nodes q).firstEndPos).drop
          ((getNode st.nodes q).firstEndPos - cloneLen) := by
      have hq_suf : longestWord st q <:+ T.take (getNode st.nodes q).firstEndPos := by
        simp only [longestWord_eq_drop_take, h.text_eq]; exact List.drop_suffix _ _
      have h1 := List.suffix_iff_eq_drop.mp (hpid_suf_q.trans hq_suf)
      rw [List.length_take_of_le hbq.2, List.length_append, List.length_singleton,
        h.length_longestWord hpid_lt, ← hcloneLen_eq] at h1; exact h1
    have hcons := cons_suffix_of_getElem? (by omega) hbq.2 hpidc_eq haQ_getT
    have haQ_ne : (endPos T (aQ :: (longestWord st pid ++ [c]))).Nonempty :=
      ⟨(getNode st.nodes q).firstEndPos,
        mem_endPos_iff.mpr ⟨hbq.2, by rw [hcons]; exact List.drop_suffix _ _⟩⟩
    have hpidc_eq' : longestWord st pid ++ [c] =
        ((T ++ [c]).take (T.length + 1)).drop ((T.length + 1) - cloneLen) := by
      have h1 := List.suffix_iff_eq_drop.mp hpidc_suf_Tc
      have htake : (T ++ [c]).take (T.length + 1) = T ++ [c] := List.take_of_length_le (by simp)
      rw [htake]; simpa [h.length_longestWord hpid_lt, hcloneLen_eq] using h1
    have hsub : T.length + 1 - cloneLen - 1 = T.length - cloneLen := by omega
    have hcons' := cons_suffix_of_getElem? (by omega) (by simp) hpidc_eq' (hsub ▸ haCur_get)
    have haCur_suf : aCur :: (longestWord st pid ++ [c]) <:+ T ++ [c] := by
      have htake : (T ++ [c]).take (T.length + 1) = T ++ [c] := List.take_of_length_le (by simp)
      rw [hcons', htake]; exact List.drop_suffix _ _
    rw [hEq] at haQ_ne
    exact (hsuf_dich _ haCur_suf).2 (by simp [h.length_longestWord hpid_lt]) haQ_ne
  -- Simplify `loop2` condition using `loop2_contiguity`!
  have hanc_pid_trans5 : ∀ s, IsAncestor st.nodes s pid →
      ∀ a, AVLMap.lookup a (getNode nodes5 s).trans =
        AVLMap.lookup a (getNode st.nodes s).trans := by
    intro s hs a
    obtain ⟨hs_lt, hs_len⟩ := hs.len_le h hpid_lt
    rw [hn5_trans_old s hs_lt]
    exact hn1_neg s hs_lt a (fun h1 => by have := h1.2.2 pid rfl; omega)
  have hloop2_cond_iff : ∀ v,
      (∃ r, some pid = some r ∧ IsAncestor st.nodes v r ∧
        ∀ s, IsAncestor st.nodes s r → IsAncestor st.nodes v s →
          AVLMap.lookup c (getNode nodes5 s).trans = some q) ↔
      (IsAncestor st.nodes v pid ∧ AVLMap.lookup c (getNode st.nodes v).trans = some q) := by
    intro v
    constructor
    · rintro ⟨r, hr, hv, hall⟩
      cases Option.some.inj hr
      have h1 := hall v hv (IsAncestor.refl v)
      rw [hanc_pid_trans5 v hv c] at h1
      exact ⟨hv, h1⟩
    · rintro ⟨hv, hl⟩
      refine ⟨pid, rfl, hv, fun s hs hvs => ?_⟩
      rw [hanc_pid_trans5 s hs c]
      exact loop2_contiguity h c hpid_lt hq_lt hlook_st hv hs hvs hl
  -- Exact node fields in `nodes6`:
  have hn6_clone_f : (getNode nodes6 clone).len = cloneLen ∧
      (getNode nodes6 clone).parent = some x ∧
      (getNode nodes6 clone).firstEndPos = (getNode st.nodes q).firstEndPos ∧
      (getNode nodes6 clone).children = cloneChildren ∧
      (getNode nodes6 clone).trans = (getNode nodes1 q).trans := by
    have h1 := hn6_lpfch clone (by omega)
    have h2 := hn6_tr_ge clone (by omega)
    rw [hn5_clone] at h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1.trans hqnd_f.2.2.1, h1.2.2.2, h2⟩
  have hn6_cur_f : getNode nodes6 st.nodes.size =
      ⟨T.length + 1, some clone, T.length + 1, .nil, .nil⟩ := by
    have h1 := hn6_lpfch st.nodes.size (by omega)
    have h2 := hn6_tr_ge st.nodes.size (by omega)
    rw [hn5_cur] at h1 h2
    cases hnd : getNode nodes6 st.nodes.size
    simp only [hnd] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
    subst h2; rfl
  have hn6_old_lpf : ∀ v < st.nodes.size,
      (getNode nodes6 v).len = (getNode st.nodes v).len ∧
      (getNode nodes6 v).firstEndPos = (getNode st.nodes v).firstEndPos ∧
      (v ≠ q → (getNode nodes6 v).parent = (getNode st.nodes v).parent) ∧
      (getNode nodes6 q).parent = some clone := by
    intro v hv
    have h1 := hn6_lpfch v (by omega)
    have hq1 := hn6_lpfch q (by omega)
    rw [hn5_q] at hq1
    refine ⟨h1.1.trans (hn5_len_old v hv), ?_, fun hvq => h1.2.1.trans (hn5_par_old v hv hvq),
      hq1.2.1⟩
    rw [h1.2.2.1]
    by_cases hvq : v = q
    · subst v; rw [hn5_q]; exact hqnd_f.2.2.1
    · by_cases hvx : v = x
      · subst v; rw [hn5_x]; exact hxnd_f.2.2.1
      · rw [hn5_other v hv hvq hvx]; exact (hn1_fields v hv).2.2.1
  -- Master `dawgWalk` characterization for Subcase 2b:
  have hdawg : ∀ w,
      ((endPos T w).Nonempty →
        ((dawgWalk st.nodes 0 w = some q ∧ w.length ≤ (getNode st.nodes pid).len + 1) →
          dawgWalk nodes6 0 w = some clone) ∧
        (¬ (dawgWalk st.nodes 0 w = some q ∧ w.length ≤ (getNode st.nodes pid).len + 1) →
          dawgWalk nodes6 0 w = dawgWalk st.nodes 0 w)) ∧
      (w <:+ T ++ [c] → (getNode st.nodes pid).len + 1 < w.length →
        dawgWalk nodes6 0 w = some st.nodes.size) ∧
      (¬ (endPos T w).Nonempty → ¬ (w <:+ T ++ [c]) → dawgWalk nodes6 0 w = none) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => ⟨fun h1 => by
        have h0 : dawgWalk st.nodes 0 [] = some 0 := rfl
        rw [h0] at h1; exact absurd (Option.some.inj h1.1).symm hq_ne0, fun _ => rfl⟩,
        fun _ hgt => by simp at hgt, fun hne _ => absurd ⟨0, by simp [endPos_nil]⟩ hne⟩
    | append_singleton u a ih =>
      have hnot_nil : u ++ [a] ≠ [] := by simp
      refine ⟨?_, ?_, ?_⟩
      · intro hne
        have hu_ne : (endPos T u).Nonempty := endPos_nonempty_iff_isInfix.mpr
          ((List.prefix_append u [a]).isInfix.trans (endPos_nonempty_iff_isInfix.mp hne))
        obtain ⟨v, hv_walk⟩ := Option.isSome_iff_exists.mp ((h.lang u).mpr hu_ne)
        have hv_lt := h.dawgWalk_lt h.root_pos hv_walk
        obtain ⟨w_st, hw_st⟩ := Option.isSome_iff_exists.mp ((h.lang (u ++ [a])).mpr hne)
        have htr_va : AVLMap.lookup a (getNode st.nodes v).trans = some w_st := by
          rwa [dawgWalk_append_singleton_of_some hv_walk] at hw_st
        have hv_not_l1 : ¬ (a = c ∧ IsAncestor st.nodes v st.last ∧
            ∀ p', some pid = some p' → (getNode st.nodes p').len < (getNode st.nodes v).len) := by
          rintro ⟨rfl, hva, hall⟩
          have := hn1_none v hva hall; rw [htr_va] at this; simp at this
        constructor
        · rintro ⟨hua_q, hua_le⟩
          have hw_eq_q : w_st = q := Option.some.inj (hw_st.symm.trans hua_q)
          subst w_st
          have hua_suf_pidc : u ++ [a] <:+ longestWord st pid ++ [c] :=
            List.suffix_of_suffix_length_le ((h.state_class q hq_lt _).mp hua_q).1 hpid_suf_q
              (by simpa [h.length_longestWord hpid_lt] using hua_le)
          obtain ⟨u', heq, hu'_suf⟩ := suffix_append_singleton_cases hua_suf_pidc hnot_nil
          have hu_eq : u = u' := List.append_inj_left' heq (by simp)
          have ha_eq : a = c := by simpa using List.append_inj_right' heq (by simp)
          subst u'; subst a
          obtain ⟨r, hr_anc, hr_walk⟩ := h.isAncestor_of_suffix_longestWord hpid_lt hu'_suf
          have hvr : v = r := Option.some.inj (hv_walk.symm.trans hr_walk)
          subst r
          have hv_len_le := (hr_anc.len_le h hpid_lt).2
          have hv_ne_q : v ≠ q := by intro hEq; subst v; omega
          have hnot_u : ¬ (dawgWalk st.nodes 0 u = some q ∧
              u.length ≤ (getNode st.nodes pid).len + 1) := by
            rintro ⟨huq, _⟩; exact hv_ne_q (Option.some.inj (hv_walk.symm.trans huq))
          rw [dawgWalk_append_singleton_of_some (((ih.1 hu_ne).2 hnot_u).trans hv_walk)]
          exact hn6_tr_pos v hv_lt ((hloop2_cond_iff v).mpr ⟨hr_anc, htr_va⟩)
        · intro hnot_clone
          by_cases huc : dawgWalk st.nodes 0 u = some q ∧ u.length ≤ (getNode st.nodes pid).len + 1
          · have hvq : v = q := Option.some.inj (hv_walk.symm.trans huc.1)
            subst v
            rw [dawgWalk_append_singleton_of_some ((ih.1 hu_ne).1 huc), hn6_clone_f.2.2.2.2,
              hn1_neg q hq_lt a hv_not_l1, htr_va, hw_st]
          · rw [dawgWalk_append_singleton_of_some (((ih.1 hu_ne).2 huc).trans hv_walk), hw_st]
            have hnot_l2 : ¬ (a = c ∧ ∃ r, some pid = some r ∧ IsAncestor st.nodes v r ∧
                ∀ s, IsAncestor st.nodes s r → IsAncestor st.nodes v s →
                  AVLMap.lookup c (getNode nodes5 s).trans = some q) := by
              rintro ⟨rfl, hcond⟩
              obtain ⟨hv_pid, hv_q⟩ := (hloop2_cond_iff v).mp hcond
              apply hnot_clone
              have hw_q : w_st = q := Option.some.inj (htr_va.symm.trans hv_q)
              have hu_le : u.length ≤ (getNode st.nodes pid).len := by
                have h1 := ((h.state_class v hv_lt u).mp hv_walk).1.length_le
                have h2 := (hv_pid.len_le h hpid_lt).2
                rw [h.length_longestWord hv_lt] at h1; omega
              exact ⟨hw_q ▸ hw_st, by simp; omega⟩
            rw [hn6_tr_neg v hv_lt a hnot_l2, hn5_trans_old v hv_lt,
              hn1_neg v hv_lt a hv_not_l1, htr_va]
      · intro hsuf hgt
        obtain ⟨u', heq, hu'_suf⟩ := suffix_append_singleton_cases hsuf hnot_nil
        have hu_eq : u = u' := List.append_inj_left' heq (by simp)
        have ha_eq : a = c := by simpa using List.append_inj_right' heq (by simp)
        subst u'; subst a
        have hu_ne : (endPos T u).Nonempty :=
          ⟨T.length, mem_endPos_iff.mpr ⟨le_rfl, by rwa [List.take_length]⟩⟩
        obtain ⟨v, hv_anc, hv_walk⟩ := (h.isSuffix_iff_dawgWalk_ancestor u).mp hu'_suf
        have hv_lt := (hv_anc.len_le h h.last_lt).1
        have hv_len : (getNode st.nodes pid).len < (getNode st.nodes v).len := by
          have hu_le : u.length ≤ (getNode st.nodes v).len := by
            have := ((h.state_class v hv_lt u).mp hv_walk).1.length_le
            rwa [h.length_longestWord hv_lt] at this
          simp only [List.length_append, List.length_singleton] at hgt; omega
        have hv_l1 : AVLMap.lookup c (getNode nodes1 v).trans = some st.nodes.size :=
          hn1_pos v hv_lt hv_anc (fun p' hp' => by cases Option.some.inj hp'; exact hv_len)
        by_cases huc : dawgWalk st.nodes 0 u = some q ∧ u.length ≤ (getNode st.nodes pid).len + 1
        · have hvq : v = q := Option.some.inj (hv_walk.symm.trans huc.1)
          subst v
          rw [dawgWalk_append_singleton_of_some ((ih.1 hu_ne).1 huc), hn6_clone_f.2.2.2.2]
          exact hv_l1
        · rw [dawgWalk_append_singleton_of_some (((ih.1 hu_ne).2 huc).trans hv_walk)]
          have hnot_l2 : ¬ (c = c ∧ ∃ r, some pid = some r ∧ IsAncestor st.nodes v r ∧
              ∀ s, IsAncestor st.nodes s r → IsAncestor st.nodes v s →
                AVLMap.lookup c (getNode nodes5 s).trans = some q) := by
            rintro ⟨_, hcond⟩
            have := ((hloop2_cond_iff v).mp hcond).1.len_le h hpid_lt; omega
          rw [hn6_tr_neg v hv_lt c hnot_l2, hn5_trans_old v hv_lt, hv_l1]
      · intro hnot_T hnot_suf
        by_cases hu_T : (endPos T u).Nonempty
        · obtain ⟨v, hv_walk⟩ := Option.isSome_iff_exists.mp ((h.lang u).mpr hu_T)
          have hv_lt := h.dawgWalk_lt h.root_pos hv_walk
          have hst_none : AVLMap.lookup a (getNode st.nodes v).trans = none := by
            cases hl : AVLMap.lookup a (getNode st.nodes v).trans with
            | none => rfl
            | some z =>
              exfalso; apply hnot_T; apply (h.lang (u ++ [a])).mp
              rw [dawgWalk_append_singleton_of_some hv_walk, hl]; simp
          have hnot_l1 : ¬ (a = c ∧ IsAncestor st.nodes v st.last ∧
              ∀ p', some pid = some p' → (getNode st.nodes p').len < (getNode st.nodes v).len) := by
            rintro ⟨rfl, hva, _⟩
            exact hnot_suf
              (isSuffix_append_right ((h.isSuffix_iff_dawgWalk_ancestor u).mpr ⟨v, hva, hv_walk⟩))
          by_cases huc : dawgWalk st.nodes 0 u = some q ∧ u.length ≤ (getNode st.nodes pid).len + 1
          · have hvq : v = q := Option.some.inj (hv_walk.symm.trans huc.1)
            subst v
            rw [dawgWalk_append_singleton_of_some ((ih.1 hu_T).1 huc), hn6_clone_f.2.2.2.2,
              hn1_neg q hq_lt a hnot_l1, hst_none]
          · rw [dawgWalk_append_singleton_of_some (((ih.1 hu_T).2 huc).trans hv_walk)]
            have hnot_l2 : ¬ (a = c ∧ ∃ r, some pid = some r ∧ IsAncestor st.nodes v r ∧
                ∀ s, IsAncestor st.nodes s r → IsAncestor st.nodes v s →
                  AVLMap.lookup c (getNode nodes5 s).trans = some q) := by
              rintro ⟨rfl, hcond⟩
              have h1 := ((hloop2_cond_iff v).mp hcond).2; rw [hst_none] at h1; simp at h1
            rw [hn6_tr_neg v hv_lt a hnot_l2, hn5_trans_old v hv_lt,
              hn1_neg v hv_lt a hnot_l1, hst_none]
        · by_cases hu_suf : u <:+ T ++ [c]
          · have hu_gt : (getNode st.nodes pid).len + 1 < u.length := by
              by_contra hle; exact hu_T ((hsuf_dich u hu_suf).1 (by omega)).2
            rw [dawgWalk_append_singleton_of_some (ih.2.1 hu_suf hu_gt), hn6_cur_f]; rfl
          · exact dawgWalk_append_singleton_of_none (ih.2.2 hu_T hu_suf)
  -- Apply `inv_of_split_spec`!
  have hInv : Inv st' (T ++ [c]) := by
    apply inv_of_split_spec h c hpid_lt hq_lt hx_lt hpar_q hpid_lt_q hx_lt_clone hpid_walk_q
      hpid_suf_q hpidc_suf_Tc hx_suf_clone hst'_text (by rw [hst'_nodes, hn6_size]) hst'_last
      hst'_leaf (by rw [hst'_ins, Array.size_push])
      (by rw [hst'_nodes, hn6_cur_f, hclone_eq])
      ⟨by rw [hst'_nodes, ← hclone_eq, hn6_clone_f.1, hcloneLen_eq],
       by rw [hst'_nodes, ← hclone_eq, hn6_clone_f.2.1],
       by rw [hst'_nodes, ← hclone_eq, hn6_clone_f.2.2.1]⟩
      (by simpa [hst'_nodes, hclone_eq] using hn6_old_lpf)
    · -- valid_maps
      intro v hv; rw [hst'_nodes] at hv ⊢
      refine ⟨hn6_tval v hv, ?_⟩
      rw [(hn6_lpfch v hv).2.2.2]
      rw [hn6_size] at hv
      by_cases hvc : v = clone
      · subst hvc; rw [hn5_clone]
        exact AVLMap.valid_insert (AVLMap.valid_insert AVLMap.valid_nil aQ q) aCur st.nodes.size
      · by_cases hvcur : v = st.nodes.size
        · subst hvcur; rw [hn5_cur]; exact AVLMap.valid_nil
        · have hv_lt : v < st.nodes.size := by omega
          by_cases hvq : v = q
          · subst v; rw [hn5_q, hqnd_f.2.2.2.1]; exact (h.valid_maps q hq_lt).2
          · by_cases hvx : v = x
            · subst v; rw [hn5_x, hxnd_f.2.2.2.1]
              exact AVLMap.valid_insert (h.valid_maps x hx_lt).2 aX clone
            · rw [hn5_other v hv_lt hvq hvx, (hn1_fields v hv_lt).2.2.2.1]
              exact (h.valid_maps v hv_lt).2
    · -- trans_lt
      intro v hv a u hl; rw [hst'_nodes] at hv hl ⊢; rw [hn6_size] at hv ⊢
      by_cases hvcur : v = st.nodes.size
      · subst hvcur; rw [hn6_cur_f] at hl; simp at hl
      · by_cases hvc : v = clone
        · subst hvc; rw [hn6_clone_f.2.2.2.2] at hl
          by_cases hcond : a = c ∧ IsAncestor st.nodes q st.last ∧
              ∀ p', some pid = some p' → (getNode st.nodes p').len < (getNode st.nodes q).len
          · rcases hcond with ⟨rfl, hqa, hall⟩
            rw [hn1_pos q hq_lt hqa hall] at hl; cases Option.some.inj hl; omega
          · rw [hn1_neg q hq_lt a hcond] at hl; have := h.trans_lt q hq_lt a u hl; omega
        · have hv_lt : v < st.nodes.size := by omega
          by_cases hl2 : a = c ∧ ∃ r, some pid = some r ∧ IsAncestor st.nodes v r ∧
              ∀ s, IsAncestor st.nodes s r → IsAncestor st.nodes v s →
                AVLMap.lookup c (getNode nodes5 s).trans = some q
          · rcases hl2 with ⟨rfl, hcond⟩
            rw [hn6_tr_pos v hv_lt hcond] at hl; cases Option.some.inj hl; omega
          · rw [hn6_tr_neg v hv_lt a hl2, hn5_trans_old v hv_lt] at hl
            by_cases hcond : a = c ∧ IsAncestor st.nodes v st.last ∧
                ∀ p', some pid = some p' → (getNode st.nodes p').len < (getNode st.nodes v).len
            · rcases hcond with ⟨rfl, hva, hall⟩
              rw [hn1_pos v hv_lt hva hall] at hl; cases Option.some.inj hl; omega
            · rw [hn1_neg v hv_lt a hcond] at hl; have := h.trans_lt v hv_lt a u hl; omega
    · -- trans_keys_mem
      intro v hv a ha; rw [hst'_nodes] at hv ha; rw [hn6_size] at hv
      by_cases hvcur : v = st.nodes.size
      · subst hvcur; rw [hn6_cur_f] at ha; simp at ha
      · by_cases hvc : v = clone
        · subst hvc; rw [hn6_clone_f.2.2.2.2] at ha
          rcases hn1_keys q hq_lt a ha with rfl | hmem
          · simp
          · exact List.mem_append_left [c] hmem
        · have hv_lt : v < st.nodes.size := by omega
          have hsome := (AVLMap.lookup_isSome_iff_mem_keys (hn6_tval v (by omega)) a).mpr ha
          by_cases hac' : a = c
          · subst hac'; simp
          · rw [hn6_tr_neg v hv_lt a (fun h1 => hac' h1.1), hn5_trans_old v hv_lt] at hsome
            have ha1 := (AVLMap.lookup_isSome_iff_mem_keys
              (hn1_fields v hv_lt).2.2.2.2 a).mp hsome
            rcases hn1_keys v hv_lt a ha1 with rfl | hmem
            · simp
            · exact List.mem_append_left [c] hmem
    · -- children_keys_mem
      intro v hv a ha; rw [hst'_nodes] at hv ha
      rw [(hn6_lpfch v hv).2.2.2] at ha; rw [hn6_size] at hv
      by_cases hvc : v = clone
      · subst hvc; rw [hn5_clone] at ha
        have hval0 := AVLMap.valid_insert AVLMap.valid_nil aQ q
        have hsome := (AVLMap.lookup_isSome_iff_mem_keys
          (AVLMap.valid_insert hval0 aCur st.nodes.size) a).mpr ha
        rw [AVLMap.lookup_insert hval0 aCur st.nodes.size a,
          AVLMap.lookup_insert AVLMap.valid_nil aQ q a] at hsome
        by_cases h1 : a = aCur
        · subst h1; exact List.mem_of_getElem? haCur_get
        · by_cases h2 : a = aQ
          · subst h2; exact List.mem_append_left [c] (List.mem_of_getElem? haQ_getT)
          · simp [h1, h2] at hsome
      · by_cases hvcur : v = st.nodes.size
        · subst hvcur; rw [hn5_cur] at ha; simp at ha
        · have hv_lt : v < st.nodes.size := by omega
          by_cases hvq : v = q
          · subst v; rw [hn5_q, hqnd_f.2.2.2.1] at ha
            exact List.mem_append_left [c] (h.children_keys_mem q hq_lt a ha)
          · by_cases hvx : v = x
            · subst v; rw [hn5_x, hxnd_f.2.2.2.1] at ha
              have hvalx := (h.valid_maps x hx_lt).2
              have hsome := (AVLMap.lookup_isSome_iff_mem_keys
                (AVLMap.valid_insert hvalx aX clone) a).mpr ha
              rw [AVLMap.lookup_insert hvalx aX clone a] at hsome
              by_cases h1 : a = aX
              · subst h1; exact List.mem_append_left [c] (List.mem_of_getElem? haX_getT)
              · simp only [h1, ↓reduceIte] at hsome
                exact List.mem_append_left [c] (h.children_keys_mem x hx_lt a
                  ((AVLMap.lookup_isSome_iff_mem_keys hvalx a).mp hsome))
            · rw [hn5_other v hv_lt hvq hvx, (hn1_fields v hv_lt).2.2.2.1] at ha
              exact List.mem_append_left [c] (h.children_keys_mem v hv_lt a ha)
    · -- children_spec
      intro u hu a v; rw [hst'_nodes] at hu ⊢; rw [hn6_size] at hu ⊢
      by_cases hucur : u = st.nodes.size
      · subst hucur; rw [hn6_cur_f]
        simp only [AVLMap.lookup_nil, reduceCtorEq, false_iff, not_and]
        intro hv hpar
        by_cases hvc : v = clone
        · subst hvc; rw [hn6_clone_f.2.1] at hpar; have := Option.some.inj hpar; omega
        · by_cases hvcur : v = st.nodes.size
          · subst hvcur; rw [hn6_cur_f] at hpar; have := Option.some.inj hpar; omega
          · have hv_lt : v < st.nodes.size := by omega
            by_cases hvq : v = q
            · subst v; rw [(hn6_old_lpf q hq_lt).2.2.2] at hpar; have := Option.some.inj hpar; omega
            · rw [(hn6_old_lpf v hv_lt).2.2.1 hvq] at hpar
              have := ((h.parent_wf v hv_lt).2 st.nodes.size hpar).1; omega
      · by_cases hucl : u = clone
        · subst hucl
          have hval0 := AVLMap.valid_insert AVLMap.valid_nil aQ q
          rw [hn6_clone_f.2.2.2.1, hn6_clone_f.1,
            AVLMap.lookup_insert hval0 aCur st.nodes.size a,
            AVLMap.lookup_insert AVLMap.valid_nil aQ q a]
          have hpar_clone_iff : ∀ w < st.nodes.size + 2,
              (getNode nodes6 w).parent = some clone ↔ w = st.nodes.size ∨ w = q := by
            intro w hw
            by_cases hwcur : w = st.nodes.size
            · subst hwcur; simp [hn6_cur_f]
            · by_cases hwcl : w = clone
              · subst hwcl; simp [hn6_clone_f.2.1]; omega
              · have hw_lt : w < st.nodes.size := by omega
                by_cases hwq : w = q
                · subst w; simp [(hn6_old_lpf q hq_lt).2.2.2]
                · simp only [hwcur, hwq, or_self, iff_false]
                  rw [(hn6_old_lpf w hw_lt).2.2.1 hwq]
                  intro hp; have := ((h.parent_wf w hw_lt).2 clone hp).1; omega
          by_cases ha1 : a = aCur
          · subst a
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨by omega, by rw [hn6_cur_f], ?_⟩
              rw [hn6_cur_f]
              have hidx : T.length + 1 - cloneLen - 1 = T.length - cloneLen := by omega
              rw [hidx]; exact haCur_get
            · rintro ⟨hv, hpar, hchar⟩
              rcases (hpar_clone_iff v hv).mp hpar with hv_eq | hv_eq
              · exact hv_eq.symm
              · exfalso; subst v
                rw [(hn6_old_lpf q hq_lt).2.1] at hchar
                rw [List.getElem?_append_left (by omega), haQ_getT] at hchar
                exact haQ_ne_aCur (Option.some.inj hchar)
          · by_cases ha2 : a = aQ
            · subst a
              simp only [ha1, ↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨by omega, (hn6_old_lpf q hq_lt).2.2.2, ?_⟩
                rw [(hn6_old_lpf q hq_lt).2.1, List.getElem?_append_left (by omega)]
                exact haQ_getT
              · rintro ⟨hv, hpar, hchar⟩
                rcases (hpar_clone_iff v hv).mp hpar with hv_eq | hv_eq
                · exfalso; subst v
                  rw [hn6_cur_f] at hchar
                  have hidx : T.length + 1 - cloneLen - 1 = T.length - cloneLen := by omega
                  rw [hidx] at hchar
                  rw [haCur_get] at hchar; exact ha1 (Option.some.inj hchar).symm
                · exact hv_eq.symm
            · simp only [ha1, ha2, ↓reduceIte, AVLMap.lookup_nil, reduceCtorEq, false_iff, not_and]
              intro hv hpar hchar
              rcases (hpar_clone_iff v hv).mp hpar with hv_eq | hv_eq
              · subst v; rw [hn6_cur_f] at hchar
                have hidx : T.length + 1 - cloneLen - 1 = T.length - cloneLen := by omega
                rw [hidx] at hchar
                rw [haCur_get] at hchar; exact ha1 (Option.some.inj hchar).symm
              · subst v
                rw [(hn6_old_lpf q hq_lt).2.1, List.getElem?_append_left (by omega),
                  haQ_getT] at hchar
                exact ha2 (Option.some.inj hchar).symm
        · have hu_lt : u < st.nodes.size := by omega
          by_cases hux : u = x
          · subst u
            have hx_ch : (getNode nodes6 x).children =
                AVLMap.insert aX clone (getNode st.nodes x).children := by
              rw [(hn6_lpfch x (by omega)).2.2.2, hn5_x, hxnd_f.2.2.2.1]
            have hx_len6 : (getNode nodes6 x).len = (getNode st.nodes x).len :=
              (hn6_old_lpf x hx_lt).1
            rw [hx_ch, AVLMap.lookup_insert (h.valid_maps x hx_lt).2 aX clone a]
            by_cases ha1 : a = aX
            · subst a
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨by omega, hn6_clone_f.2.1, ?_⟩
                rw [hn6_clone_f.2.2.1, hx_len6, List.getElem?_append_left (by omega)]
                exact haX_getT
              · rintro ⟨hv, hpar, hchar⟩
                by_cases hvc : v = clone
                · exact hvc.symm
                · exfalso
                  by_cases hvcur : v = st.nodes.size
                  · subst v; rw [hn6_cur_f] at hpar; have := Option.some.inj hpar; omega
                  · have hv_lt : v < st.nodes.size := by omega
                    by_cases hvq : v = q
                    · subst v; rw [(hn6_old_lpf q hq_lt).2.2.2] at hpar
                      have := Option.some.inj hpar; omega
                    · rw [(hn6_old_lpf v hv_lt).2.2.1 hvq] at hpar
                      rw [(hn6_old_lpf v hv_lt).2.1, hx_len6] at hchar
                      have hbv := h.bounds v hv_lt
                      have hlt := ((h.parent_wf v hv_lt).2 x hpar).2
                      rw [List.getElem?_append_left (by omega)] at hchar
                      have h1 := (h.children_spec x hx_lt aX v).mpr ⟨hv_lt, hpar, hchar⟩
                      have h2 := (h.children_spec x hx_lt aX q).mpr ⟨hq_lt, hpar_q, haX_getT⟩
                      exact hvq (Option.some.inj (h1.symm.trans h2))
            · simp only [ha1, ↓reduceIte, h.children_spec x hx_lt a v]
              constructor
              · rintro ⟨hv_lt, hpv, hchar⟩
                have hvq : v ≠ q := by
                  intro hEq; subst v; rw [haX_getT] at hchar
                  exact ha1 (Option.some.inj hchar).symm
                refine ⟨by omega, by rw [(hn6_old_lpf v hv_lt).2.2.1 hvq]; exact hpv, ?_⟩
                rw [(hn6_old_lpf v hv_lt).2.1, hx_len6]
                have hbv := h.bounds v hv_lt; have hlt := ((h.parent_wf v hv_lt).2 x hpv).2
                rw [List.getElem?_append_left (by omega)]; exact hchar
              · rintro ⟨hv, hpar, hchar⟩
                have hvc : v ≠ clone := by
                  intro hEq; subst v
                  rw [hn6_clone_f.2.2.1, hx_len6, List.getElem?_append_left (by omega),
                    haX_getT] at hchar
                  exact ha1 (Option.some.inj hchar).symm
                have hvcur : v ≠ st.nodes.size := by
                  intro hEq; subst v; rw [hn6_cur_f] at hpar
                  have := Option.some.inj hpar; omega
                have hv_lt : v < st.nodes.size := by omega
                have hvq : v ≠ q := by
                  intro hEq; subst v; rw [(hn6_old_lpf q hq_lt).2.2.2] at hpar
                  have := Option.some.inj hpar; omega
                rw [(hn6_old_lpf v hv_lt).2.2.1 hvq] at hpar
                rw [(hn6_old_lpf v hv_lt).2.1, hx_len6] at hchar
                have hbv := h.bounds v hv_lt; have hlt := ((h.parent_wf v hv_lt).2 x hpar).2
                rw [List.getElem?_append_left (by omega)] at hchar
                exact ⟨hv_lt, hpar, hchar⟩
          · -- `u < st.nodes.size`, `u ≠ x`:
            have hu_ch : (getNode nodes6 u).children = (getNode st.nodes u).children := by
              rw [(hn6_lpfch u (by omega)).2.2.2]
              by_cases huq : u = q
              · subst u; rw [hn5_q, hqnd_f.2.2.2.1]
              · rw [hn5_other u hu_lt huq hux, (hn1_fields u hu_lt).2.2.2.1]
            simpa [hn6_size] using children_spec_of_unchanged h c hu_lt (by omega) hu_ch
              (hn6_old_lpf u hu_lt).1
              (fun w hw1 hw2 hpar => by
                by_cases hwcur : w = st.nodes.size
                · subst hwcur; rw [hn6_cur_f] at hpar; have := Option.some.inj hpar; omega
                · have hwcl : w = clone := by omega
                  subst hwcl; rw [hn6_clone_f.2.1] at hpar; exact hux (Option.some.inj hpar).symm)
              (fun w hw => by
                by_cases hwq : w = q
                · subst w; rw [(hn6_old_lpf q hq_lt).2.2.2, hpar_q]
                  exact ⟨fun hp => by have := Option.some.inj hp; omega,
                    fun hp => absurd (Option.some.inj hp).symm hux⟩
                · rw [(hn6_old_lpf w hw).2.2.1 hwq])
              (fun w hw => (hn6_old_lpf w hw).2.1) a v
    · exact hsuf_dich
    · simpa [hst'_nodes, hclone_eq] using hdawg
  -- Build `StepMetrics` for Subcase 2b!
  have hMet : StepMetrics st st' c (.split x q clone st.nodes.size) k1 k2
      (getNode nodes1 q).trans.size
      (1 + l1.time + AVLMap.lookupCost c (getNode nodes1 pid).trans +
        (getNode nodes1 q).trans.size +
        (AVLMap.insertCost aQ (.nil : AVLMap α ℕ) + AVLMap.insertCost aCur cloneChildren0 + 2) +
        acRes.time + l2.time) := by
    have htot6 : totalTrans nodes6 = totalTrans st.nodes + k1 + (getNode nodes1 q).trans.size := by
      have ht2 : totalTrans nodes2 = totalTrans nodes1 + (getNode nodes1 q).trans.size := by
        rw [← hnodes2_eq, totalTrans_push]
      have ht3 : totalTrans nodes3 = totalTrans nodes2 := by
        have h1 : totalTrans nodes3 + (getNode nodes2 q).trans.size =
            totalTrans nodes2 + ({ getNode nodes1 q with parent := some clone }).trans.size := by
          rw [← hnodes3_eq]; exact totalTrans_setNode hq_lt2 _
        have h2 : getNode nodes2 q = getNode nodes1 q := by
          rw [← hnodes2_eq]; exact getNode_push_lt (by omega)
        rw [h2] at h1; simp only at h1; omega
      have ht4 : totalTrans nodes4 = totalTrans nodes3 := by
        have h1 : totalTrans nodes4 + (getNode nodes3 st.nodes.size).trans.size =
            totalTrans nodes3 + ({ curInit with parent := some clone }).trans.size := by
          rw [← hnodes4_eq]; exact totalTrans_setNode hcur_lt3 _
        have h2 : getNode nodes3 st.nodes.size = getNode nodes1 st.nodes.size := by
          rw [← hnodes3_eq, getNode_setNode_ne (by omega : st.nodes.size ≠ q), ← hnodes2_eq,
            getNode_push_lt (by omega)]
        rw [h2, hn1_cur] at h1; simp [curInit] at h1; omega
      have ht5 : totalTrans nodes5 = totalTrans nodes4 := by
        have h1 : totalTrans nodes5 + (getNode nodes4 x).trans.size =
            totalTrans nodes4 + ({ getNode nodes4 x with
              children := AVLMap.insert aX clone (getNode nodes4 x).children }).trans.size := by
          rw [hnodes5_def]; exact totalTrans_setNode hx_lt4 _
        simp only at h1; omega
      omega
    have htime6 : 1 + l1.time + AVLMap.lookupCost c (getNode nodes1 pid).trans +
        (getNode nodes1 q).trans.size +
        (AVLMap.insertCost aQ (.nil : AVLMap α ℕ) + AVLMap.insertCost aCur cloneChildren0 + 2) +
        acRes.time + l2.time ≤
        (k1 + k2 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) +
          4 * (getNode nodes1 q).trans.size + 20 := by
      have hpnd_cost : AVLMap.lookupCost c (getNode nodes1 pid).trans ≤
          2 * Nat.log 2 (maxOutDeg st.nodes + 2) + 1 := by
        have h1 := AVLMap.lookupCost_le (hn1_fields pid hpid_lt).2.2.2.2 c
        have h2 := hn1_szinc pid hpid_lt
        have h3 := (trans_size_le_maxOutDeg hpid_lt).1
        have h4 : Nat.log 2 ((getNode nodes1 pid).trans.size + 1) ≤
            Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
        omega
      have hac_cost : acRes.time ≤ 2 * Nat.log 2 (maxOutDeg st.nodes + 2) + 2 := by
        rw [hac.2, hn4_x, hxnd_f.2.2.2.1]
        have h1 := AVLMap.insertCost_le (h.valid_maps x hx_lt).2 aX
        have h2 := (trans_size_le_maxOutDeg hx_lt).2
        have h3 : Nat.log 2 ((getNode st.nodes x).children.size + 1) ≤
            Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
        omega
      have hcc0_cost : AVLMap.insertCost aQ (.nil : AVLMap α ℕ) ≤ 1 := by
        simpa using AVLMap.insertCost_le (AVLMap.valid_nil (α := α) (β := ℕ)) aQ
      have hcc1_cost : AVLMap.insertCost aCur cloneChildren0 ≤ 3 := by
        have hv0 : cloneChildren0.Valid :=
          AVLMap.valid_insert (AVLMap.valid_nil (α := α) (β := ℕ)) aQ q
        have hsz0 : cloneChildren0.size = 1 :=
          AVLMap.size_insert_eq_of_lookup_none AVLMap.valid_nil q rfl
        have h1 : AVLMap.insertCost aCur cloneChildren0 ≤
            2 * Nat.log 2 (cloneChildren0.size + 1) + 1 :=
          AVLMap.insertCost_le hv0 aCur
        rw [hsz0] at h1
        have hlog2 : Nat.log 2 (1 + 1) = 1 := by decide
        omega
      have hlog_mono : Nat.log 2 (maxOutDeg st.nodes + 1) ≤
          Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
      have h1 : l1.time ≤ (k1 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) :=
        hn1_time.trans (Nat.mul_le_mul_left _ (by omega))
      have h2 : l2.time ≤ (k2 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) :=
        hn6_time.trans (Nat.mul_le_mul_left _ (by omega))
      have h3 : (k1 + k2 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) =
          (k1 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) +
          (k2 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) +
          2 * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) := by
        rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      omega
    refine
      { nodes_le := by rw [hst'_nodes, hn6_size]
        totalTrans_eq := by rw [hst'_nodes, htot6]
        time_le := htime6
        parent_summary := StepParentSummary.splitClone pid q x clone S2 hpid_lt hq_lt hx_lt
          hclone_eq hpid_anc hlook_st hpar_q hx_suf_clone
          (by rw [hst'_nodes, hn6_clone_f.2.1])
          (by rw [hst'_nodes, hst'_last, hn6_cur_f])
          (fun v hv hvq => by rw [hst'_nodes]; exact (hn6_old_lpf v hv).2.2.1 hvq)
          hS2_card (fun s hs => (hloop2_cond_iff s).mp ((hS2_mem s).mp hs))
        ev_leaf := ⟨rfl, hclone_eq, by rw [hst'_nodes, hn6_size], hx_lt, hq_lt, hpar_q,
          by rw [hst'_nodes]; exact (hn6_old_lpf q hq_lt).2.2.2,
          by rw [hst'_nodes, hn6_clone_f.2.1],
          by rw [hst'_nodes, hn6_cur_f],
          by rw [hst'_leaf, hn, ← h.leafNodes_size]; simp [Array.getD],
          by rw [hst'_ins, hn, ← h.insPoints_size]; simp [Array.getD],
          fun v hv hvq => by rw [hst'_nodes]; exact (hn6_old_lpf v hv).2.2.1 hvq,
          fun v hv => by
            simp only [nodeStr_eq_reverse_longestWord]
            rw [longestWord_eq_of_push h c hst'_text hv
              (by rw [hst'_nodes]; exact (hn6_old_lpf v hv).1)
              (by rw [hst'_nodes]; exact (hn6_old_lpf v hv).2.1)]⟩ }
  simpa [hstep_ret, hstep_time] using And.intro hInv hMet

end Case2b

section MainTheorems

variable {α : Type*} [LinearOrder α]

/-- Unified invariant preservation + metrics theorem for `OnlineSTree.stepAux`. -/
theorem stepAux_spec {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) :
    let res := stepAux st c
    let st' := res.ret.1
    let ev := res.ret.2.1
    let k1 := res.ret.2.2.1
    let k2 := res.ret.2.2.2.1
    let copiedCnt := res.ret.2.2.2.2
    Inv st' (T ++ [c]) ∧ StepMetrics st st' c ev k1 k2 copiedCnt res.time := by
  let curInit : STNode α := ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩
  let nodes0 := st.nodes.push curInit
  have hloop1 := loop1_step_spec h c
  dsimp only at hloop1
  cases hp : (loop1 c st.nodes.size (st.text.size + 2) nodes0 (some st.last) 0).ret.2.1 with
  | none => exact stepAux_case1 h c hp
  | some pid =>
    obtain ⟨_, _, hsome⟩ := hloop1.2.2.2.1 pid hp
    obtain ⟨q, hlook⟩ := Option.isSome_iff_exists.mp hsome
    by_cases hqeq : (getNode st.nodes q).len = (getNode st.nodes pid).len + 1
    · exact stepAux_case2a h c hp hlook hqeq
    · exact stepAux_case2b h c hp hlook hqeq

/-- `OnlineSTree.stepAux` preserves `Inv`. -/
theorem inv_stepAux {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) :
    Inv (stepAux st c).ret.1 (T ++ [c]) :=
  (stepAux_spec h c).1

/-- Per-step metrics extracted from `OnlineSTree.stepAux`. -/
theorem stepAux_metrics {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) :
    let res := stepAux st c
    StepMetrics st res.ret.1 c res.ret.2.1 res.ret.2.2.1 res.ret.2.2.2.1
      res.ret.2.2.2.2 res.time :=
  (stepAux_spec h c).2

/-- `OnlineSTree.step` preserves `Inv`. -/
theorem inv_step {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) :
    Inv (step st c).ret.1 (T ++ [c]) := by
  simpa [step_ret] using inv_stepAux h c

/-- `OnlineSTree.buildOnlineFrom` preserves `Inv`. -/
theorem inv_buildOnlineFrom {st : OnlineSTree α} {T S : List α} (h : Inv st T) :
    Inv (buildOnlineFrom st S).ret (T ++ S) := by
  induction S generalizing st T with
  | nil => simpa [buildOnlineFrom_nil] using h
  | cons c cs ih =>
    simp only [buildOnlineFrom_cons, TimeM.ret_bind]
    have h1 := inv_step h c
    simpa [List.append_assoc] using ih h1

/-- `OnlineSTree.buildOnline T` satisfies `Inv st T` for every string `T`. -/
theorem inv_buildOnline (T : List α) : Inv (buildOnline T).ret T := by
  simpa [buildOnline_eq] using inv_buildOnlineFrom (inv_empty (α := α)) (S := T)

/-- Under `HasLeadingSentinel (T ++ [c])` with `0 < T.length`, the insertion point `ins` reported
by `stepAux st c` represents exact string `insertionPointStr (T ++ [c]) T.length` and the new leaf
represents `leafStr (T ++ [c]) T.length`. -/
theorem stepAux_event_spec {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    (hS : HasLeadingSentinel (T ++ [c])) (hpos : 0 < T.length) :
    let res := stepAux st c
    let st' := res.ret.1
    let ev := res.ret.2.1
    let ins := match ev with | .attach u _ => u | .split _ _ u _ => u
    let leaf := match ev with | .attach _ l => l | .split _ _ _ l => l
    leaf = st.nodes.size ∧
    ins < st'.nodes.size ∧ leaf < st'.nodes.size ∧
    (getNode st'.nodes leaf).parent = some ins ∧
    nodeStr st' leaf = leafStr (T ++ [c]) T.length ∧
    nodeStr st' ins = insertionPointStr (T ++ [c]) T.length := by
  obtain ⟨hInv, hMet⟩ := stepAux_spec h c
  dsimp only at hInv hMet ⊢
  generalize hres_eq : stepAux st c = res at hInv hMet ⊢
  generalize hst'_eq : res.ret.1 = st' at hInv hMet ⊢
  generalize hev_eq0 : res.ret.2.1 = ev at hMet ⊢
  have hleaf_common : ∀ ins leaf, leaf = st.nodes.size → ins < st'.nodes.size →
      leaf < st'.nodes.size → (getNode st'.nodes leaf).parent = some ins →
      st'.leafNodes.getD T.length 0 = leaf →
      nodeStr st' leaf = leafStr (T ++ [c]) T.length ∧
      nodeStr st' ins = insertionPointStr (T ++ [c]) T.length := by
    intro ins leaf hlf hins hlt hpar hget
    have hiT : T.length < (T ++ [c]).length := by simp
    have hleaf_str : nodeStr st' leaf = leafStr (T ++ [c]) T.length := by
      rw [← hget]; exact hInv.leaf_nodeStr hS hiT
    have hedge1 : IsSTreeEdge (T ++ [c]) (nodeStr st' ins) (leafStr (T ++ [c]) T.length) := by
      rw [← hleaf_str]; exact (hInv.parent_iff_isSTreeEdge hS hins hlt).mp hpar
    have hpre_eq : prefixOf (T ++ [c]) T.length = T ++ [c] := by
      simp only [prefixOf]; exact List.take_of_length_le (by simp)
    have hedge2 : IsSTreeEdge (T ++ [c]) (insertionPointStr (T ++ [c]) T.length)
        (leafStr (T ++ [c]) T.length) := by
      simpa [hpre_eq] using isSTreeEdge_insertionPoint_leaf hS hpos hiT
    have hleaf_ne : leafStr (T ++ [c]) T.length ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [length_leafStr hiT] at this
    obtain ⟨_, _, huniq⟩ := existsUnique_streeParent hedge2.dst_explicit hleaf_ne
    exact ⟨hleaf_str, (huniq _ hedge1).trans (huniq _ hedge2).symm⟩
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  have hev := hMet.ev_leaf
  cases ev with
  | attach u leaf =>
    dsimp only
    rcases hev with ⟨hlf, hu_lt, hsz, hpar, hget, _, _⟩
    rw [hn] at hget
    have hres := hleaf_common u leaf hlf (by omega) (by omega) hpar hget
    exact ⟨hlf, by omega, by omega, hpar, hres.1, hres.2⟩
  | split x y u leaf =>
    dsimp only
    rcases hev with ⟨hlf, hu_eq, hsz, _, _, _, _, _, hpar, hget, _, _, _⟩
    rw [hn] at hget
    have hres := hleaf_common u leaf hlf (by omega) (by omega) hpar hget
    exact ⟨hlf, by omega, by omega, hpar, hres.1, hres.2⟩

end MainTheorems

end OnlineSTree

end Papers.arxiv_2607_00612
