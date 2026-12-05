module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15814.GreedyRC

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Approximation Analysis for `MGREEDY-RC` and `TGREEDY-RC` (`arXiv:2601.15814`)

Complete formalization of Section 1.1 and Section 3 of Ryosuke Yamano and Tetsuo Shibuya,
*"Improved Approximation Ratios for the Shortest Common Superstring Problem with Reverse
Complements"* (`arXiv:2601.15814`, `main.tex` lines 110–128 and 394–601).

## Main results

* `optLen_T_le_add_coverWeight`, `optLen_T_le_two_optLen`, `optLen_T_le_of_isMGreedyRun`:
  Lemma 10 (`lm:OPT(T) <= 2OPT(S)`, `main.tex` lines 403–423).
* `framework_approx_ratio`, `framework_approx_ratio_of_runs`, `framework_tgreedy_approx_ratio`:
  Theorem 1 (`thm:framework MGREEDY-RC to GREEDY-RC`, `main.tex` lines 110–113 & 425–448).
* `totalLen_T_le_totalLen_A`: Lemma 11 (`lm:||T|| <= ||A||`, `main.tex` lines 456–496).
* `optLen_A_le`: Lemma 12 (`lm:OPT(A) upperbound`, `main.tex` lines 512–529).
* `ovA_le_seven_fourths_coverWeight`, `ovA_le_seven_fourths_coverWeight_real`:
  Lemma 13 (`lm:OV(A) upperbound`, `main.tex` lines 541–588).
* `mgreedy_approx_375_nat`, `mgreedy_approx_375`, `isLengthApprox_mgreedyRC`:
  Theorem 2 (`thm:MGREEDY-RC 3.75-approx`, `main.tex` lines 120–122 & 449–600).
* `tgreedy_approx_2875_nat`, `tgreedy_approx_2875`, `isLengthApprox_tgreedyRC`:
  Theorem 3 (`thm:TGREEDY-RC 2.875 approx`, `main.tex` lines 126–128).
* `dna_instance_witness`: unconditional non-degenerate intended-domain witness on `DnaBase`
  jointly instantiating all headline results with nontrivial reverse-complement overlaps.
-/

namespace Papers.arxiv_2601_15814

public section

variable {α : Type*} [DecidableEq α]

/-! ### Shared cycle-expansion replacement bound (Lemmas 10 and 12) -/

private theorem ov_le_of_suffix_prefix {a b A B : List α}
    (hsuf : a <:+ A) (hpref : b <+: B) :
    ov a b ≤ ov A B := by
  by_cases ha : a = []
  · subst ha; simp
  · by_cases hb : b = []
    · subst hb; simp
    · set v := ovStr a b
      have hv_len : v.length = ov a b := ovStr_length a b
      have hv_suf_a : v <:+ a := ⟨pref a b, pref_append_ovStr a b⟩
      have hv_pref_b : v <+: b := ⟨suff a b, ovStr_append_suff a b⟩
      obtain ⟨u, hu⟩ := hv_suf_a.trans hsuf
      obtain ⟨w, hw⟩ := hv_pref_b.trans hpref
      have hv_lt_A : v.length < A.length :=
        lt_of_lt_of_le (hv_len ▸ ov_lt_left ha) hsuf.length_le
      have hv_lt_B : v.length < B.length :=
        lt_of_lt_of_le (hv_len ▸ ov_lt_right hb) hpref.length_le
      have hA_drop : A.drop (A.length - v.length) = v := by
        rw [← hu, List.length_append, Nat.add_sub_cancel]
        exact List.drop_left
      have hB_take : B.take v.length = v := by
        rw [← hw]
        exact List.take_left
      simpa only [hv_len] using le_ov_of_drop_take hv_lt_A hv_lt_B (hA_drop.trans hB_take.symm)

private theorem pathOverlap_map_le {β : Type*} (f g : β → List α) :
    ∀ (L : List β),
      (∀ x ∈ L, f x <+: g x) →
      (∀ x ∈ L, f x <:+ g x) →
      pathOverlap (L.map f) ≤ pathOverlap (L.map g)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | x :: y :: rest, hpref, hsuf => by
    simp only [List.map_cons, pathOverlap_cons_cons]
    have h1 : ov (f x) (f y) ≤ ov (g x) (g y) :=
      ov_le_of_suffix_prefix (hsuf x List.mem_cons_self)
        (hpref y (List.mem_cons_of_mem x List.mem_cons_self))
    have h2 : pathOverlap ((y :: rest).map f) ≤ pathOverlap ((y :: rest).map g) :=
      pathOverlap_map_le f g (y :: rest)
        (fun z hz ↦ hpref z (List.mem_cons_of_mem x hz))
        (fun z hz ↦ hsuf z (List.mem_cons_of_mem x hz))
    simp only [List.map_cons] at h2
    omega

private theorem cycleClosedMerge_prefix_suffix_length {c : List (List α)} (hc : c ≠ []) :
    c.head hc <+: cycleClosedMerge c ∧
    c.head hc <:+ cycleClosedMerge c ∧
    (cycleClosedMerge c).length = (c.head hc).length + cycleWeight c := by
  cases c with
  | nil => exact absurd rfl hc
  | cons x rest =>
    refine ⟨?_, ?_, ?_⟩
    · rw [cycleClosedMerge_cons]
      simpa only [List.cons_append, List.head_cons] using head_isPrefix_mergeList x (rest ++ [x])
    · rw [cycleClosedMerge_eq_cycleFactor_append]
      exact ⟨cycleFactor (x :: rest), rfl⟩
    · rw [cycleClosedMerge_eq_cycleFactor_append, List.length_append, cycleFactor_length]
      simp [Nat.add_comm]

private theorem sum_fin_eq_list_map_sum {β : Type*} (L : List β) (f : β → ℕ) :
    (∑ i : Fin L.length, f L[i.val]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have h := Fin.sum_univ_succ (fun i : Fin (tl.length + 1) ↦ f (hd :: tl)[i.val])
    simpa [ih] using h

private theorem coverWeight_eq_sum_fin (C : List (List (List α))) :
    coverWeight C = ∑ i : Fin C.length, cycleWeight C[i.val] := by
  have h1 : coverWeight C = (C.map cycleWeight).sum := by
    induction C with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [h1, sum_fin_eq_list_map_sum]

private theorem isValidInstance_subset {comp : α → α} {S' S : Finset (List α)}
    (hS : IsValidInstance comp S) (hsub : S' ⊆ S) :
    IsValidInstance comp S' := by
  have hrc_sub : rcSet comp S' ⊆ rcSet comp S := by
    intro x hx
    rw [mem_rcSet_iff] at hx ⊢
    rcases hx with h | ⟨s, hs, rfl⟩
    · exact Or.inl (hsub h)
    · exact Or.inr ⟨s, hsub hs, rfl⟩
  refine ⟨fun s hs ↦ hS.nonempty_mem s (hsub hs), ?_,
    fun s hs hrc ↦ hS.rcDisjoint s (hsub hs) (hsub hrc)⟩
  rw [isSubstringFree_iff]
  intro x hx y hy hxy
  exact hS.eq_of_infix (hrc_sub hx) (hrc_sub hy) hxy

private theorem optLen_le_of_pointwise_infix {comp : α → α} (hcomp : Function.Involutive comp)
    {ι : Type*} [Fintype ι] (f g : ι → List α) (hfg : ∀ i : ι, f i <:+: g i) :
    optLen comp (Finset.univ.image f) ≤ optLen comp (Finset.univ.image g) := by
  obtain ⟨w, hw, hlen⟩ := exists_optimal_superstring comp (Finset.univ.image g)
  rw [← hlen]
  apply optLen_le_length
  rw [isSuperstringRC_iff] at hw ⊢
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx
  rcases hw (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i)) with h1 | h2
  · exact Or.inl ((hfg i).trans h1)
  · exact Or.inr (((rc_isInfix_iff hcomp).mpr (hfg i)).trans h2)

/-- Shared replacement lemma underlying Lemma 10 and Lemma 12: given a cycle cover `C` of `S` and
for each cycle `C[i]` a representative `repOf i ∈ C[i]` expanded to `expOf i` with
`repOf i <+: expOf i`, `repOf i <:+ expOf i`, and `|expOf i| = |repOf i| + w(C[i])`, we have
`OPT({expOf i}) ≤ OPT(S) + w(C)`. -/
private theorem optLen_le_of_cycleCover_expansions {comp : α → α}
    (hcomp : Function.Involutive comp) {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsCycleCover comp S C)
    (repOf expOf : Fin C.length → List α)
    (hrep_mem : ∀ i : Fin C.length, repOf i ∈ C[i.val])
    (hpref : ∀ i : Fin C.length, repOf i <+: expOf i)
    (hsuf : ∀ i : Fin C.length, repOf i <:+ expOf i)
    (hlen : ∀ i : Fin C.length, (expOf i).length = (repOf i).length + cycleWeight C[i.val]) :
    optLen comp (Finset.univ.image expOf) ≤ optLen comp S + coverWeight C := by
  classical
  -- Distinct cycles have disjoint `rcClass`es, so `i ↦ rcClass comp (repOf i)` is injective.
  have hcls_inj : Function.Injective (fun i : Fin C.length ↦ rcClass comp (repOf i)) := by
    intro i j heq
    by_contra hij
    have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hnd := hC.oriented.nodup_rcClass
    have hdisj_cycles : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length), a ≠ b →
        ∀ u ∈ C[a], ∀ v ∈ C[b], rcClass comp u ≠ rcClass comp v := by
      intro a b ha hb hab u hu v hv huv
      have hpair : ∀ (x y : ℕ) (hx : x < C.length) (hy : y < C.length), x < y →
          ∀ p ∈ C[x], ∀ q ∈ C[y], rcClass comp p ≠ rcClass comp q := by
        intro x y hx hy hxy p hp q hq
        have hsplit : C = C.take x ++ C[x] :: (C.drop (x + 1)).take (y - x - 1) ++
            C[y] :: C.drop (y + 1) := by
          have h1 := List.take_append_drop x C
          have h2 : C.drop x = C[x] :: C.drop (x + 1) := List.drop_eq_getElem_cons hx
          have h3 := List.take_append_drop (y - x - 1) (C.drop (x + 1))
          have hlt' : y - x - 1 < (C.drop (x + 1)).length := by simp; omega
          have h4 : (C.drop (x + 1)).drop (y - x - 1) =
              (C.drop (x + 1))[y - x - 1] :: (C.drop (x + 1)).drop (y - x - 1 + 1) :=
            List.drop_eq_getElem_cons hlt'
          have h5 : (C.drop (x + 1))[y - x - 1]'hlt' = C[y] := by
            rw [List.getElem_drop]; congr 1; omega
          have h6 : (C.drop (x + 1)).drop (y - x - 1 + 1) = C.drop (y + 1) := by
            rw [List.drop_drop]; congr 1; omega
          rw [h5, h6] at h4
          rw [h4] at h3
          rw [← h3] at h2
          rw [h2] at h1
          simpa only [List.cons_append, List.append_assoc] using h1.symm
        have hnd' := hnd
        rw [hsplit] at hnd'
        simp only [List.flatten_append, List.flatten_cons, List.map_append,
          List.nodup_append] at hnd'
        exact hnd'.2.2 _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_map_of_mem hp))) _ (List.mem_append_left _ (List.mem_map_of_mem hq))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hpair a b ha hb hlt u hu v hv huv
      · exact hpair b a hb ha hgt v hv u hu huv.symm
    exact hdisj_cycles i.isLt j.isLt hne_val (repOf i) (hrep_mem i) (repOf j) (hrep_mem j) heq
  -- Choose the unique `sOf i ∈ S` in the same `rcClass` as `repOf i`.
  have hex_s : ∀ i : Fin C.length, ∃ s ∈ S, repOf i ∈ rcClass comp s := fun i ↦ by
    obtain ⟨s, hs, hcls, _⟩ := exists_unique_of_mem_rcSet hcomp hS
      (hC.mem_rcSet_of_mem_cycle (List.getElem_mem i.isLt) (hrep_mem i))
    have hcls' : rcClass comp (repOf i) = rcClass comp s :=
      ((rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hcls)).symm
    exact ⟨s, hs, mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp hcls')⟩
  let sOf : Fin C.length → List α := fun i ↦ Classical.choose (hex_s i)
  have hsOf_mem : ∀ i : Fin C.length, sOf i ∈ S := fun i ↦ (Classical.choose_spec (hex_s i)).1
  have hsOf_cls : ∀ i : Fin C.length, rcClass comp (sOf i) = rcClass comp (repOf i) := fun i ↦
    ((rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp (Classical.choose_spec (hex_s i)).2)).symm
  have hsOf_inj : Function.Injective sOf := fun i j h ↦
    hcls_inj (by dsimp only; rw [← hsOf_cls i, ← hsOf_cls j, h])
  let S' := Finset.univ.image sOf
  have hS'_sub : S' ⊆ S := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨i, _, rfl⟩ := hs
    exact hsOf_mem i
  have hS'_valid : IsValidInstance comp S' := isValidInstance_subset hS hS'_sub
  have hS'_card : S'.card = C.length := by
    rw [Finset.card_image_of_injective _ hsOf_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨H, hH, hH_opt⟩ := exists_optimal_superstring_mergeList hcomp hS'_valid
  -- Every `h ∈ H` belongs to `rcClass comp (repOf i)` for a unique `i : Fin C.length`.
  have hH_ex : ∀ h ∈ H, ∃ i : Fin C.length, h ∈ rcClass comp (repOf i) := by
    intro h hh
    have hm := hH.mem_rcSet h hh
    rw [mem_rcSet_iff] at hm
    rcases hm with hs | ⟨s, hs, rfl⟩
    · rw [Finset.mem_image] at hs
      obtain ⟨i, _, rfl⟩ := hs
      exact ⟨i, mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp (hsOf_cls i))⟩
    · rw [Finset.mem_image] at hs
      obtain ⟨i, _, rfl⟩ := hs
      refine ⟨i, mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp ?_)⟩
      rw [rcClass_rc hcomp, hsOf_cls i]
  let expand : List α → List α := fun h ↦
    if hi : ∃ i : Fin C.length, h = repOf i then
      expOf (Classical.choose hi)
    else if hi' : ∃ i : Fin C.length, h = rc comp (repOf i) then
      rc comp (expOf (Classical.choose hi'))
    else h
  have hexpand_spec : ∀ (h : List α) (i : Fin C.length), h ∈ rcClass comp (repOf i) →
      h <+: expand h ∧ h <:+ expand h ∧
      (expand h).length = h.length + cycleWeight C[i.val] ∧
      expand h ∈ rcClass comp (expOf i) := by
    intro h i hcls
    dsimp only [expand]
    by_cases hi : ∃ j : Fin C.length, h = repOf j
    · simp only [hi, ↓reduceDIte]
      set j := Classical.choose hi
      have hj : h = repOf j := Classical.choose_spec hi
      have hji : j = i := hcls_inj (by
        dsimp only
        rw [← hj]
        exact (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hcls))
      subst hji
      rw [hj]
      exact ⟨hpref j, hsuf j, hlen j, mem_rcClass_iff.mpr (Or.inl rfl)⟩
    · simp only [hi, ↓reduceDIte]
      have hi' : ∃ j : Fin C.length, h = rc comp (repOf j) := by
        rcases mem_rcClass_iff.mp hcls with h1 | h2
        · exact absurd ⟨i, h1⟩ hi
        · exact ⟨i, h2⟩
      simp only [hi', ↓reduceDIte]
      set j := Classical.choose hi'
      have hj : h = rc comp (repOf j) := Classical.choose_spec hi'
      have hji : j = i := hcls_inj (by
        have h1 : rcClass comp h = rcClass comp (repOf i) :=
          (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hcls)
        rw [hj, rcClass_rc hcomp] at h1
        exact h1)
      subst hji
      rw [hj]
      refine ⟨(rc_isPrefix_iff hcomp).mpr (hsuf j), (rc_isSuffix_iff hcomp).mpr (hpref j), ?_,
        mem_rcClass_iff.mpr (Or.inr rfl)⟩
      simp only [rc_length, hlen j]
  -- `mergeList (H.map expand)` is a valid SCS-RC superstring of `Finset.univ.image expOf`.
  have hsup : IsSuperstringRC comp (Finset.univ.image expOf) (mergeList (H.map expand)) := by
    rw [isSuperstringRC_iff]
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨i, _, rfl⟩ := he
    have hor := hH.mem_or_rc_mem hcomp hS'_valid (Finset.mem_image_of_mem sOf (Finset.mem_univ i))
    have hex_h : ∃ h ∈ H, h ∈ rcClass comp (repOf i) := by
      rcases hor with hm | hm
      · exact ⟨sOf i, hm, mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp (hsOf_cls i))⟩
      · refine ⟨rc comp (sOf i), hm, mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp ?_)⟩
        rw [rcClass_rc hcomp, hsOf_cls i]
    obtain ⟨h, hh, hcls⟩ := hex_h
    have hsp := hexpand_spec h i hcls
    have hinf : expand h <:+: mergeList (H.map expand) :=
      mem_isInfix_mergeList (List.mem_map_of_mem hh)
    rcases mem_rcClass_iff.mp hsp.2.2.2 with h1 | h2
    · exact Or.inl (h1 ▸ hinf)
    · exact Or.inr (h2 ▸ hinf)
  -- Handle `C = []` cleanly before indexing `Fin C.length` with a default.
  by_cases hC_empty : C = []
  · subst hC_empty
    have himg : (Finset.univ.image expOf : Finset (List α)) = ∅ := by simp
    rw [himg, optLen_empty]
    exact Nat.zero_le _
  · have hC_pos : 0 < C.length := List.length_pos_iff.mpr hC_empty
    let idx : List α → Fin C.length := fun h ↦
      if hex : ∃ i : Fin C.length, h ∈ rcClass comp (repOf i) then
        Classical.choose hex
      else ⟨0, hC_pos⟩
    have hidx_spec : ∀ h ∈ H, h ∈ rcClass comp (repOf (idx h)) := fun h hh ↦ by
      dsimp only [idx]
      simp only [hH_ex h hh, ↓reduceDIte]
      exact Classical.choose_spec (hH_ex h hh)
    have hidx_nodup : (H.map idx).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha : a.val < H.length := by simpa using a.isLt
      have hb : b.val < H.length := by simpa using b.isLt
      simp only [List.getElem_map] at hab
      have hca : rcClass comp H[a.val] = rcClass comp (repOf (idx H[a.val])) :=
        (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp (hidx_spec _ (List.getElem_mem ha)))
      have hcb : rcClass comp H[b.val] = rcClass comp (repOf (idx H[b.val])) :=
        (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp (hidx_spec _ (List.getElem_mem hb)))
      have heq_cls : rcClass comp H[a.val] = rcClass comp H[b.val] := by rw [hca, hcb, hab]
      have hinj := List.nodup_iff_injective_getElem.mp hH.nodup_rcClass
      have hfin : (⟨a.val, by simp [ha]⟩ : Fin (H.map (rcClass comp)).length) =
          ⟨b.val, by simp [hb]⟩ := hinj (by simp [heq_cls])
      exact Fin.ext (by simpa only [Fin.mk.injEq] using hfin)
    have hidx_toFinset : (H.map idx).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hidx_nodup, List.length_map, hH.length_eq, hS'_card,
        Fintype.card_fin]
    have hsum_wt : (H.map (fun h ↦ cycleWeight C[(idx h).val])).sum = coverWeight C := by
      have hmap : H.map (fun h ↦ cycleWeight C[(idx h).val]) =
          (H.map idx).map (fun i : Fin C.length ↦ cycleWeight C[i.val]) := by
        rw [List.map_map]; rfl
      rw [hmap]
      have hsum_nodup : ∀ (L : List (Fin C.length)) (f : Fin C.length → ℕ),
          L.Nodup → (L.map f).sum = ∑ i ∈ L.toFinset, f i := by
        intro L f hnd
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
      rw [hsum_nodup _ _ hidx_nodup, hidx_toFinset, coverWeight_eq_sum_fin]
    have hsum_exp : ((H.map expand).map List.length).sum =
        (H.map List.length).sum + coverWeight C := by
      rw [← hsum_wt, List.map_map]
      have hpoint : ∀ h ∈ H, (expand h).length = h.length + cycleWeight C[(idx h).val] :=
        fun h hh ↦ (hexpand_spec h (idx h) (hidx_spec h hh)).2.2.1
      have hsum_add : ∀ (L : List (List α)) (f g₁ g₂ : List α → ℕ),
          (∀ h ∈ L, f h = g₁ h + g₂ h) →
          (L.map f).sum = (L.map g₁).sum + (L.map g₂).sum := by
        intro L f g₁ g₂ hfg
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hfg x List.mem_cons_self
          have h2 := ih (fun h hh ↦ hfg h (List.mem_cons_of_mem x hh))
          omega
      exact hsum_add H (List.length ∘ expand) List.length
        (fun h ↦ cycleWeight C[(idx h).val]) hpoint
    have hpo_le : pathOverlap H ≤ pathOverlap (H.map expand) := by
      have h1 := pathOverlap_map_le id expand H
        (fun h hh ↦ (hexpand_spec h (idx h) (hidx_spec h hh)).1)
        (fun h hh ↦ (hexpand_spec h (idx h) (hidx_spec h hh)).2.1)
      simpa using h1
    have hm1 := mergeList_length_add_pathOverlap H
    have hm2 := mergeList_length_add_pathOverlap (H.map expand)
    have hopt_le_exp := optLen_le_length hsup
    have hopt_mono := optLen_mono (comp := comp) hS'_sub
    omega

/-! ### Lemma 10 and Theorem 1 (General Framework) -/

/-- **Lemma 10 (`lm:OPT(T) <= 2OPT(S)`, `main.tex` lines 403–423)**, cycle-cover form:
`OPT(T) ≤ OPT(S) + w(C)`. -/
theorem optLen_T_le_add_coverWeight {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsCycleCover comp S C) :
    optLen comp (C.map cycleMerge).toFinset ≤ optLen comp S + coverWeight C := by
  let repOf : Fin C.length → List α :=
    fun i ↦ C[i.val].head (hC.nonempty_cycles _ (List.getElem_mem i.isLt))
  let expOf : Fin C.length → List α := fun i ↦ cycleClosedMerge C[i.val]
  let cmOf : Fin C.length → List α := fun i ↦ cycleMerge C[i.val]
  have himg : (C.map cycleMerge).toFinset = Finset.univ.image cmOf := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and, cmOf]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨C[i.val], List.getElem_mem i.isLt, rfl⟩
  rw [himg]
  have h1 : optLen comp (Finset.univ.image cmOf) ≤ optLen comp (Finset.univ.image expOf) :=
    optLen_le_of_pointwise_infix hcomp cmOf expOf
      (fun i ↦ (cycleMerge_isPrefix_cycleClosedMerge C[i.val]).isInfix)
  have h2 := optLen_le_of_cycleCover_expansions hcomp hS hC repOf expOf
    (fun i ↦ List.head_mem _)
    (fun i ↦ (cycleClosedMerge_prefix_suffix_length
      (hC.nonempty_cycles _ (List.getElem_mem i.isLt))).1)
    (fun i ↦ (cycleClosedMerge_prefix_suffix_length
      (hC.nonempty_cycles _ (List.getElem_mem i.isLt))).2.1)
    (fun i ↦ (cycleClosedMerge_prefix_suffix_length
      (hC.nonempty_cycles _ (List.getElem_mem i.isLt))).2.2)
  exact le_trans h1 h2

/-- **Lemma 10 (`lm:OPT(T) <= 2OPT(S)`, `main.tex` lines 403–423)**, optimal-cycle-cover form:
`OPT(T) ≤ OPT(S) + w(CYC(G_S)) ≤ 2 * OPT(S)`. -/
theorem optLen_T_le_two_optLen {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C) :
    optLen comp (C.map cycleMerge).toFinset ≤ optLen comp S + coverWeight C ∧
    optLen comp S + coverWeight C ≤ 2 * optLen comp S := by
  have h1 := optLen_T_le_add_coverWeight hcomp hS hC.isCover
  have h2 : coverWeight C ≤ optLen comp S := by
    rw [hC.weight_eq hS]
    exact optCycleCoverWeight_le_optLen hcomp hS
  exact ⟨h1, by omega⟩

/-- **Lemma 10 (`lm:OPT(T) <= 2OPT(S)`, `main.tex` lines 403–423)** for any `MGREEDY-RC` run `T`:
`OPT(T) ≤ OPT(S) + w(CYC(G_S)) ≤ 2 * OPT(S)`. -/
theorem optLen_T_le_of_isMGreedyRun {comp : α → α} (hcomp : Function.Involutive comp)
    {S T : Finset (List α)} (hS : IsValidInstance comp S) (hrun : IsMGreedyRun comp S T) :
    optLen comp T ≤ optLen comp S + optCycleCoverWeight comp S ∧
    optLen comp S + optCycleCoverWeight comp S ≤ 2 * optLen comp S := by
  obtain ⟨C, hC_opt, hT, _, _⟩ := mgreedy_creates_optimal_cycle_cover hcomp hS hrun
  have h := optLen_T_le_two_optLen hcomp hS hC_opt
  rw [← hT, hC_opt.weight_eq hS] at h
  exact h

/-- **Theorem 1 (`thm:framework MGREEDY-RC to GREEDY-RC`, `main.tex` lines 110–113 & 425–448)**,
run-level form: for any `MGREEDY-RC` output `T` satisfying `‖T‖ ≤ (2 + α) OPT(S)` and any
superstring `out` of `T` achieving compression ratio `δ ∈ [0, 1]`, `out` is a valid superstring
of `S` with `|out| ≤ (2 + (1 - δ) * α) * OPT(S)`. -/
theorem framework_approx_ratio_of_runs {comp : α → α} (hcomp : Function.Involutive comp)
    {S T : Finset (List α)} {out : List α} {α_gap δ : ℝ}
    (hS : IsValidInstance comp S) (hmg_run : IsMGreedyRun comp S T)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmg_bound : (totalLen T : ℝ) ≤ (2 + α_gap) * (optLen comp S : ℝ))
    (hsup_T : IsSuperstringRC comp T out)
    (hcomp_T : δ * ((totalLen T : ℝ) - (optLen comp T : ℝ)) ≤
      (totalLen T : ℝ) - (out.length : ℝ)) :
    IsSuperstringRC comp S out ∧
    (out.length : ℝ) ≤ (2 + (1 - δ) * α_gap) * (optLen comp S : ℝ) := by
  obtain ⟨C, hC_opt, hT, _, _⟩ := mgreedy_creates_optimal_cycle_cover hcomp hS hmg_run
  refine ⟨isSuperstringRC_of_superstring_T hcomp hS hC_opt.isCover hT hsup_T, ?_⟩
  have hopt_T_nat : optLen comp T ≤ 2 * optLen comp S := by
    have h := optLen_T_le_of_isMGreedyRun hcomp hS hmg_run
    omega
  have hopt_T : (optLen comp T : ℝ) ≤ 2 * (optLen comp S : ℝ) := by
    exact_mod_cast hopt_T_nat
  nlinarith

/-- **Theorem 1 (`thm:framework MGREEDY-RC to GREEDY-RC`, `main.tex` lines 110–113 & 425–448)**:
if `MGREEDY-RC` is a `(2 + α)`-approximation algorithm for SCS-RC and `alg` achieves compression
ratio `δ ∈ [0, 1]` on valid SCS-RC instances, then `S ↦ alg (mgreedyRCSet comp S)` is a
`(2 + (1 - δ) * α)`-approximation algorithm for SCS-RC. -/
theorem framework_approx_ratio {comp : α → α} (hcomp : Function.Involutive comp)
    {α_gap δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmg : IsLengthApprox comp (mgreedyRC comp) (2 + α_gap))
    {alg : Finset (List α) → List α} (halg : IsCompressionApprox comp alg δ) :
    IsLengthApprox comp (fun S ↦ alg (mgreedyRCSet comp S)) (2 + (1 - δ) * α_gap) := by
  rw [isLengthApprox_iff] at hmg ⊢
  rw [isCompressionApprox_iff] at halg
  intro S hS
  have hrun := isMGreedyRun_mgreedyRCSet hcomp S hS
  obtain ⟨C, hC_opt, hT, _, _⟩ := mgreedy_creates_optimal_cycle_cover hcomp hS hrun
  have hT_valid : IsValidInstance comp (mgreedyRCSet comp S) := by
    rw [hT]
    exact (isValidInstance_and_totalLen_of_optimalCycleCover hcomp hS hC_opt).1
  have hmg_len : (mgreedyRC comp S).length = totalLen (mgreedyRCSet comp S) := by
    rw [mgreedyRC_eq]
    exact (concat_toList_spec comp (mgreedyRCSet comp S)).2
  have hmg_bound : (totalLen (mgreedyRCSet comp S) : ℝ) ≤ (2 + α_gap) * (optLen comp S : ℝ) := by
    rw [← hmg_len]
    exact (hmg S hS).2
  obtain ⟨hsup_T, hcomp_T⟩ := halg (mgreedyRCSet comp S) hT_valid
  exact framework_approx_ratio_of_runs hcomp hS hrun hδ0 hδ1 hmg_bound hsup_T hcomp_T

/-- Specialization of Theorem 1 (`main.tex` lines 112–113 & 445–447) to `TGREEDY-RC` (`δ = 1/2`):
if `MGREEDY-RC` is a `(2 + α)`-approximation algorithm, then `TGREEDY-RC` is a
`(2 + α / 2)`-approximation algorithm. -/
theorem framework_tgreedy_approx_ratio {comp : α → α} (hcomp : Function.Involutive comp)
    {α_gap : ℝ} (hmg : IsLengthApprox comp (mgreedyRC comp) (2 + α_gap)) :
    IsLengthApprox comp (tgreedyRC comp) (2 + α_gap / 2) := by
  have h := framework_approx_ratio hcomp (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    hmg (isCompressionApprox_greedyRC hcomp)
  have hratio : (2 : ℝ) + (1 - 1 / 2) * α_gap = 2 + α_gap / 2 := by linarith
  have hfun : (fun S ↦ greedyRC comp (mgreedyRCSet comp S)) = tgreedyRC comp :=
    funext fun S ↦ (tgreedyRC_eq comp S).symm
  rw [hratio, hfun] at h
  exact h

/-! ### Lemmas 11, 12, and 13 (Critical-Rotation Analysis of `MGREEDY-RC`) -/

/-- **Lemma 11 (`lm:||T|| <= ||A||`, `main.tex` lines 456–496)**:
for an optimal cycle cover `C` whose cycles have minimum closing-edge overlap and extracted
critical-rotation strings `A = {x_C | C ∈ CYC(G_S)}`, we have `‖T‖ ≤ ‖A‖`. -/
theorem totalLen_T_le_totalLen_A {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    (hmin : ∀ c ∈ C, HasMinClosingOverlap c)
    (xOf : Fin C.length → List α) (jOf : Fin C.length → ℕ)
    (hj_lt : ∀ i : Fin C.length, jOf i < C[i.val].length)
    (hx_ne : ∀ i : Fin C.length, xOf i ≠ [])
    (hx_suf : ∀ i : Fin C.length, cycleMerge (C[i.val].rotate (jOf i + 1)) <:+ xOf i)
    (hx_sub : ∀ i : Fin C.length, xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i)))
    (hx_eqv : ∀ i : Fin C.length,
      StringsEquiv (xOf i) (cycleMerge (C[i.val].rotate (jOf i + 1)))) :
    totalLen (C.map cycleMerge).toFinset ≤ totalLen (Finset.univ.image xOf) := by
  have hT_info := isValidInstance_and_totalLen_of_optimalCycleCover hcomp hS hC
  have hcrit := isValidInstance_criticalSet hcomp hS hC xOf jOf hx_ne hx_suf hx_sub hx_eqv
  have hinj : Function.Injective xOf := fun i j heq ↦ by
    by_contra hij
    exact (hcrit.1 i j hij).1 (heq ▸ stringsEquiv_refl (xOf j))
  rw [hT_info.2.2, ← sum_fin_eq_list_map_sum C (fun c ↦ (cycleMerge c).length),
    totalLen_eq, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set c := C[i.val]
  have hc_ne : c ≠ [] := hC.isCover.nonempty_cycles c (List.getElem_mem i.isLt)
  have hj : jOf i < c.length := hj_lt i
  have hstep_suf : (cycleMerge (c.rotate (jOf i + 1))).length ≤ (xOf i).length :=
    (hx_suf i).length_le
  suffices hcm_le : (cycleMerge c).length ≤ (cycleMerge (c.rotate (jOf i + 1))).length from
    le_trans hcm_le hstep_suf
  by_cases hj_end : jOf i + 1 = c.length
  · rw [hj_end, List.rotate_length]
  · have hj_lt' : jOf i + 1 < c.length := by omega
    have hcm_len_eq : ∀ {l : List (List α)} (hl : l ≠ []),
        (cycleMerge l).length = cycleWeight l + ov (l.getLast hl) (l.head hl) := by
      intro l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons a as => exact cycleMerge_length a as
    have hrot_ne : c.rotate (jOf i + 1) ≠ [] := by simpa using hc_ne
    rw [hcm_len_eq hc_ne, hcm_len_eq hrot_ne, cycleWeight_rotate]
    have hrot_head : (c.rotate (jOf i + 1)).head hrot_ne = c[jOf i + 1]'hj_lt' := by
      rw [List.head_eq_getElem_zero, List.getElem_rotate, Nat.zero_add]
      congr 1
      exact Nat.mod_eq_of_lt hj_lt'
    have hrot_last : (c.rotate (jOf i + 1)).getLast hrot_ne = c[jOf i]'hj := by
      rw [List.getLast_eq_getElem, List.getElem_rotate]
      congr 1
      rw [List.length_rotate]
      have hcalc : c.length - 1 + (jOf i + 1) = c.length + jOf i := by omega
      rw [hcalc, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    rw [hrot_head, hrot_last]
    have hmin_c := hasMinClosingOverlap_iff.mp (hmin c (List.getElem_mem i.isLt))
      hc_ne (jOf i) hj_lt'
    omega

/-- **Lemma 12 (`lm:OPT(A) upperbound`, `main.tex` lines 512–529)**:
`OPT(A) ≤ OPT(S) + w(CYC(G_S))`. -/
theorem optLen_A_le {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsCycleCover comp S C)
    (xOf : Fin C.length → List α) (jOf : Fin C.length → ℕ)
    (hx_sub : ∀ i : Fin C.length, xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i))) :
    optLen comp (Finset.univ.image xOf) ≤ optLen comp S + coverWeight C := by
  have hrot_ne : ∀ i : Fin C.length, C[i.val].rotate (jOf i) ≠ [] := fun i ↦ by
    simpa using hC.nonempty_cycles _ (List.getElem_mem i.isLt)
  let repOf : Fin C.length → List α := fun i ↦ (C[i.val].rotate (jOf i)).head (hrot_ne i)
  let expOf : Fin C.length → List α := fun i ↦ cycleClosedMerge (C[i.val].rotate (jOf i))
  have h1 : optLen comp (Finset.univ.image xOf) ≤ optLen comp (Finset.univ.image expOf) :=
    optLen_le_of_pointwise_infix hcomp xOf expOf hx_sub
  have h2 := optLen_le_of_cycleCover_expansions hcomp hS hC repOf expOf
    (fun i ↦ (List.rotate_perm C[i.val] (jOf i)).subset (List.head_mem (hrot_ne i)))
    (fun i ↦ (cycleClosedMerge_prefix_suffix_length (hrot_ne i)).1)
    (fun i ↦ (cycleClosedMerge_prefix_suffix_length (hrot_ne i)).2.1)
    (fun i ↦ by
      have h := (cycleClosedMerge_prefix_suffix_length (hrot_ne i)).2.2
      rwa [cycleWeight_rotate] at h)
  exact le_trans h1 h2

private theorem two_mul_pathOverlap_le_sum (f g : List α → ℕ) :
    ∀ (L : List (List α)),
      (∀ (t : ℕ) (ht : t + 1 < L.length),
        2 * ov (L[t]'(by omega)) (L[t + 1]'ht) ≤ f (L[t]'(by omega)) + g (L[t + 1]'ht)) →
      2 * pathOverlap L ≤
        match L with
        | [] => 0
        | u :: rest => f u + (rest.map (fun s ↦ f s + g s)).sum
  | [], _ => by simp
  | [_], _ => by simp
  | u :: v :: rest, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    have ih := two_mul_pathOverlap_le_sum f g (v :: rest) (fun t ht ↦ by
      have ht' := h (t + 1) (by simpa using ht)
      simpa only [List.getElem_cons_succ] using ht')
    simp only [pathOverlap_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **Lemma 13 (`lm:OV(A) upperbound`, `main.tex` lines 541–588)**, path-overlap form:
for any oriented selection `H` of the critical-rotation instance `A = {x_C | C ∈ CYC(G_S)}`,
`4 * pathOverlap H ≤ 7 * w(CYC(G_S))`. -/
theorem pathOverlap_A_le_seven_fourths_coverWeight {comp : α → α}
    (hcomp : Function.Involutive comp) {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    (xOf : Fin C.length → List α) (jOf : Fin C.length → ℕ)
    (hx_ne : ∀ i : Fin C.length, xOf i ≠ [])
    (hx_per : ∀ i : Fin C.length, period (xOf i) = cycleWeight C[i.val])
    (hx_suf : ∀ i : Fin C.length, cycleMerge (C[i.val].rotate (jOf i + 1)) <:+ xOf i)
    (hx_sub : ∀ i : Fin C.length, xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i)))
    (hx_eqv : ∀ i : Fin C.length,
      StringsEquiv (xOf i) (cycleMerge (C[i.val].rotate (jOf i + 1))))
    (hx_rot : ∀ i : Fin C.length, ∀ s : List α, s ≠ [] → ¬ StringsEquiv s (xOf i) →
      2 * ov s (xOf i) ≤ 2 * period s + cycleWeight C[i.val])
    {H : List (List α)} (hH : IsOrientedSelection comp (Finset.univ.image xOf) H) :
    4 * pathOverlap H ≤ 7 * coverWeight C := by
  classical
  by_cases hC_empty : C = []
  · subst hC_empty
    have hA0 : (Finset.univ.image xOf : Finset (List α)) = ∅ := by simp
    have hH0 : H.length = 0 := by simpa [hA0] using hH.length_eq
    have hHnil : H = [] := List.eq_nil_of_length_eq_zero hH0
    subst hHnil; simp
  have hC_pos : 0 < C.length := List.length_pos_iff.mpr hC_empty
  have hcrit := isValidInstance_criticalSet hcomp hS hC xOf jOf hx_ne hx_suf hx_sub hx_eqv
  have hcls_inj : Function.Injective (fun i : Fin C.length ↦ rcClass comp (xOf i)) := by
    intro i j heq
    by_contra hij
    rcases (rcClass_eq_iff hcomp).mp heq with h1 | h2
    · exact (hcrit.1 i j hij).1 (h1 ▸ stringsEquiv_refl (xOf j))
    · exact (hcrit.1 i j hij).2 (h2 ▸ stringsEquiv_refl (rc comp (xOf j)))
  have hA_card : (Finset.univ.image xOf).card = C.length := by
    have hinj : Function.Injective xOf := fun i j h ↦ hcls_inj (by dsimp only; rw [h])
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmem_ex : ∀ s ∈ rcSet comp (Finset.univ.image xOf),
      ∃ i : Fin C.length, s ∈ rcClass comp (xOf i) := by
    intro s hs
    rw [mem_rcSet_iff] at hs
    rcases hs with h1 | ⟨t, ht, rfl⟩
    · rw [Finset.mem_image] at h1
      obtain ⟨i, _, rfl⟩ := h1
      exact ⟨i, mem_rcClass_iff.mpr (Or.inl rfl)⟩
    · rw [Finset.mem_image] at ht
      obtain ⟨i, _, rfl⟩ := ht
      exact ⟨i, mem_rcClass_iff.mpr (Or.inr rfl)⟩
  let idx : List α → Fin C.length := fun s ↦
    if hex : ∃ i : Fin C.length, s ∈ rcClass comp (xOf i) then
      Classical.choose hex
    else ⟨0, hC_pos⟩
  have hidx_spec : ∀ s ∈ rcSet comp (Finset.univ.image xOf),
      s ∈ rcClass comp (xOf (idx s)) := fun s hs ↦ by
    dsimp only [idx]
    simp only [hmem_ex s hs, ↓reduceDIte]
    exact Classical.choose_spec (hmem_ex s hs)
  have hidx_rc : ∀ s ∈ rcSet comp (Finset.univ.image xOf), idx (rc comp s) = idx s := by
    intro s hs
    have h1 := hidx_spec s hs
    have h2 := hidx_spec (rc comp s) ((rc_mem_rcSet_iff hcomp).mpr hs)
    apply hcls_inj
    have hc1 : rcClass comp s = rcClass comp (xOf (idx s)) :=
      (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp h1)
    have hc2 : rcClass comp (rc comp s) = rcClass comp (xOf (idx (rc comp s))) :=
      (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp h2)
    rw [rcClass_rc hcomp] at hc2
    dsimp only
    rw [← hc2, hc1]
  let wOf : Fin C.length → ℕ := fun i ↦ cycleWeight C[i.val]
  let f : List α → ℕ := fun s ↦ 2 * wOf (idx s)
  let g : List α → ℕ := fun s ↦
    if s = xOf (idx s) then wOf (idx s) else 2 * wOf (idx s)
  -- For any oriented selection `L` of `A`, `2 * pathOverlap L ≤ (L.map (fun s ↦ f s + g s)).sum`.
  have hbound_sel : ∀ (L : List (List α)), IsOrientedSelection comp (Finset.univ.image xOf) L →
      2 * pathOverlap L ≤ (L.map (fun s ↦ f s + g s)).sum := by
    intro L hL
    have hstep := two_mul_pathOverlap_le_sum f g L (fun t ht ↦ ?_)
    · cases L with
      | nil => simp
      | cons u rest =>
        simp only [List.map_cons, List.sum_cons] at hstep ⊢
        omega
    · set u := L[t]'(by omega)
      set v := L[t + 1]'ht
      have hu_mem : u ∈ rcSet comp (Finset.univ.image xOf) :=
        hL.mem_rcSet u (List.getElem_mem (by omega))
      have hv_mem : v ∈ rcSet comp (Finset.univ.image xOf) :=
        hL.mem_rcSet v (List.getElem_mem ht)
      have hu_cls := hidx_spec u hu_mem
      have hv_cls := hidx_spec v hv_mem
      have hidx_ne : idx u ≠ idx v := by
        intro heq
        have hcls_uv : rcClass comp u = rcClass comp v := by
          have h1 : rcClass comp u = rcClass comp (xOf (idx u)) :=
            (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hu_cls)
          have h2 : rcClass comp v = rcClass comp (xOf (idx v)) :=
            (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hv_cls)
          rw [h1, h2, heq]
        have hinj := List.nodup_iff_injective_getElem.mp hL.nodup_rcClass
        have hfin : (⟨t, by simp; omega⟩ : Fin (L.map (rcClass comp)).length) =
            ⟨t + 1, by simp [ht]⟩ := hinj (by simp [hcls_uv, u, v])
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        omega
      have hu_ne : u ≠ [] := by
        rcases mem_rcClass_iff.mp hu_cls with h1 | h2
        · rw [h1]; exact hx_ne (idx u)
        · rw [h2]; exact (rc_ne_nil_iff comp _).mpr (hx_ne (idx u))
      have hv_ne : v ≠ [] := by
        rcases mem_rcClass_iff.mp hv_cls with h1 | h2
        · rw [h1]; exact hx_ne (idx v)
        · rw [h2]; exact (rc_ne_nil_iff comp _).mpr (hx_ne (idx v))
      have hu_per : period u = wOf (idx u) := by
        rcases mem_rcClass_iff.mp hu_cls with h1 | h2
        · rw [congrArg period h1]; exact hx_per (idx u)
        · rw [congrArg period h2, period_rc hcomp]; exact hx_per (idx u)
      have hv_per : period v = wOf (idx v) := by
        rcases mem_rcClass_iff.mp hv_cls with h1 | h2
        · rw [congrArg period h1]; exact hx_per (idx v)
        · rw [congrArg period h2, period_rc hcomp]; exact hx_per (idx v)
      have huv_ineq : ¬ StringsEquiv u v := by
        intro heqv
        rcases mem_rcClass_iff.mp hu_cls with h1 | h1 <;>
        rcases mem_rcClass_iff.mp hv_cls with h2 | h2
        · rw [h1, h2] at heqv
          exact (hcrit.1 (idx u) (idx v) hidx_ne).1 heqv
        · rw [h1, h2] at heqv
          exact (hcrit.1 (idx u) (idx v) hidx_ne).2 heqv
        · rw [h1, h2] at heqv
          have hrc := stringsEquiv_rc hcomp ((rc_ne_nil_iff comp _).mpr (hx_ne (idx u)))
            (hx_ne (idx v)) heqv
          rw [rc_rc hcomp] at hrc
          exact (hcrit.1 (idx u) (idx v) hidx_ne).2 hrc
        · rw [h1, h2] at heqv
          have hrc := stringsEquiv_rc hcomp ((rc_ne_nil_iff comp _).mpr (hx_ne (idx u)))
            ((rc_ne_nil_iff comp _).mpr (hx_ne (idx v))) heqv
          rw [rc_rc hcomp, rc_rc hcomp] at hrc
          exact (hcrit.1 (idx u) (idx v) hidx_ne).1 hrc
      dsimp only [f, g]
      split_ifs with hv_pos
      · have hrot := hx_rot (idx v) u hu_ne (hv_pos ▸ huv_ineq)
        rw [← hv_pos, hu_per] at hrot
        exact hrot
      · have hweak := ov_le_period_add_period hu_ne hv_ne huv_ineq
        rw [hu_per, hv_per] at hweak
        omega
  -- Apply `hbound_sel` to both `H` and its reverse complement `H_rev = H.reverse.map (rc comp)`.
  have hH_rev_sel : IsOrientedSelection comp (Finset.univ.image xOf) (H.reverse.map (rc comp)) := by
    have hperm : ((H.reverse.map (rc comp)).map (rcClass comp)).Perm (H.map (rcClass comp)) := by
      rw [List.map_map]
      have hfun : rcClass comp ∘ rc comp = rcClass comp := funext (rcClass_rc hcomp)
      rw [hfun, List.map_reverse]
      exact List.reverse_perm _
    refine ⟨by simp [hH.length_eq], hperm.nodup_iff.mpr hH.nodup_rcClass, fun w hw ↦ ?_⟩
    rw [List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact (rc_mem_rcSet_iff hcomp).mpr (hH.mem_rcSet u (List.mem_reverse.mp hu))
  have h1 := hbound_sel H hH
  have h2 := hbound_sel (H.reverse.map (rc comp)) hH_rev_sel
  rw [pathOverlap_reverse_rc hcomp H, List.map_map, List.map_reverse, List.sum_reverse] at h2
  dsimp only [Function.comp_def] at h2
  -- Combine `h1` and `h2` pointwise over `s ∈ H`.
  have hcomb : (H.map (fun s ↦ f s + g s)).sum +
      (H.map (fun s ↦ f (rc comp s) + g (rc comp s))).sum ≤
      7 * (H.map (fun s ↦ wOf (idx s))).sum := by
    have hpt : ∀ s ∈ H,
        (f s + g s) + (f (rc comp s) + g (rc comp s)) ≤ 7 * wOf (idx s) := by
      intro s hs
      have hs_mem := hH.mem_rcSet s hs
      have hrc_idx := hidx_rc s hs_mem
      have hs_cls := hidx_spec s hs_mem
      dsimp only [f, g]
      rw [hrc_idx]
      rcases mem_rcClass_iff.mp hs_cls with hpos | hneg
      · split_ifs <;> omega
      · have hrc_pos : rc comp s = xOf (idx s) := by
          have := congrArg (rc comp) hneg
          simpa [rc_rc hcomp] using this
        split_ifs <;> omega
    have hsum_le : ∀ (L : List (List α)) (p q r : List α → ℕ),
        (∀ s ∈ L, p s + q s ≤ 7 * r s) →
        (L.map p).sum + (L.map q).sum ≤ 7 * (L.map r).sum := by
      intro L p q r hpqr
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hpqr a List.mem_cons_self
        have has := ih (fun s hs ↦ hpqr s (List.mem_cons_of_mem a hs))
        omega
    exact hsum_le H (fun s ↦ f s + g s) (fun s ↦ f (rc comp s) + g (rc comp s))
      (fun s ↦ wOf (idx s)) hpt
  -- Show `(H.map (fun s ↦ wOf (idx s))).sum = coverWeight C`.
  have hidx_nodup : (H.map idx).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.val < H.length := by simpa using a.isLt
    have hb : b.val < H.length := by simpa using b.isLt
    simp only [List.getElem_map] at hab
    have hca : rcClass comp H[a.val] = rcClass comp (xOf (idx H[a.val])) :=
      (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp
        (hidx_spec _ (hH.mem_rcSet _ (List.getElem_mem ha))))
    have hcb : rcClass comp H[b.val] = rcClass comp (xOf (idx H[b.val])) :=
      (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp
        (hidx_spec _ (hH.mem_rcSet _ (List.getElem_mem hb))))
    have heq_cls : rcClass comp H[a.val] = rcClass comp H[b.val] := by rw [hca, hcb, hab]
    have hinj := List.nodup_iff_injective_getElem.mp hH.nodup_rcClass
    have hfin : (⟨a.val, by simp [ha]⟩ : Fin (H.map (rcClass comp)).length) =
        ⟨b.val, by simp [hb]⟩ := hinj (by simp [heq_cls])
    exact Fin.ext (by simpa only [Fin.mk.injEq] using hfin)
  have hidx_toFinset : (H.map idx).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hidx_nodup, List.length_map, hH.length_eq, hA_card,
      Fintype.card_fin]
  have hsum_wt : (H.map (fun s ↦ wOf (idx s))).sum = coverWeight C := by
    have hmap : H.map (fun s ↦ wOf (idx s)) = (H.map idx).map wOf := by
      rw [List.map_map]; rfl
    rw [hmap]
    have hsum_nodup : ∀ (L : List (Fin C.length)) (w : Fin C.length → ℕ),
        L.Nodup → (L.map w).sum = ∑ i ∈ L.toFinset, w i := by
      intro L w hnd
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
    rw [hsum_nodup _ _ hidx_nodup, hidx_toFinset]
    dsimp only [wOf]
    rw [coverWeight_eq_sum_fin]
  rw [hsum_wt] at hcomb
  omega

/-- **Lemma 13 (`lm:OV(A) upperbound`, `main.tex` lines 541–588)**, natural-number form:
`4 * (‖A‖ - OPT(A)) ≤ 7 * w(CYC(G_S))`. -/
theorem ovA_le_seven_fourths_coverWeight {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    (xOf : Fin C.length → List α) (jOf : Fin C.length → ℕ)
    (hx_ne : ∀ i : Fin C.length, xOf i ≠ [])
    (hx_per : ∀ i : Fin C.length, period (xOf i) = cycleWeight C[i.val])
    (hx_suf : ∀ i : Fin C.length, cycleMerge (C[i.val].rotate (jOf i + 1)) <:+ xOf i)
    (hx_sub : ∀ i : Fin C.length, xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i)))
    (hx_eqv : ∀ i : Fin C.length,
      StringsEquiv (xOf i) (cycleMerge (C[i.val].rotate (jOf i + 1))))
    (hx_rot : ∀ i : Fin C.length, ∀ s : List α, s ≠ [] → ¬ StringsEquiv s (xOf i) →
      2 * ov s (xOf i) ≤ 2 * period s + cycleWeight C[i.val]) :
    4 * (totalLen (Finset.univ.image xOf) - optLen comp (Finset.univ.image xOf)) ≤
      7 * coverWeight C := by
  have hA := (isValidInstance_criticalSet hcomp hS hC xOf jOf hx_ne hx_suf hx_sub hx_eqv).2
  obtain ⟨H, hH, hH_opt⟩ := exists_optimal_superstring_mergeList hcomp hA
  have h1 := mergeList_length_add_pathOverlap H
  have h2 := hH.sum_length hcomp hA
  have h3 := pathOverlap_A_le_seven_fourths_coverWeight hcomp hS hC xOf jOf
    hx_ne hx_per hx_suf hx_sub hx_eqv hx_rot hH
  omega

/-- **Lemma 13 (`lm:OV(A) upperbound`, `main.tex` lines 541–588)**, real-valued form:
`OV(A) = ‖A‖ - OPT(A) ≤ 1.75 * w(CYC(G_S))`. -/
theorem ovA_le_seven_fourths_coverWeight_real {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    (xOf : Fin C.length → List α) (jOf : Fin C.length → ℕ)
    (hx_ne : ∀ i : Fin C.length, xOf i ≠ [])
    (hx_per : ∀ i : Fin C.length, period (xOf i) = cycleWeight C[i.val])
    (hx_suf : ∀ i : Fin C.length, cycleMerge (C[i.val].rotate (jOf i + 1)) <:+ xOf i)
    (hx_sub : ∀ i : Fin C.length, xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i)))
    (hx_eqv : ∀ i : Fin C.length,
      StringsEquiv (xOf i) (cycleMerge (C[i.val].rotate (jOf i + 1))))
    (hx_rot : ∀ i : Fin C.length, ∀ s : List α, s ≠ [] → ¬ StringsEquiv s (xOf i) →
      2 * ov s (xOf i) ≤ 2 * period s + cycleWeight C[i.val]) :
    (totalLen (Finset.univ.image xOf) : ℝ) - (optLen comp (Finset.univ.image xOf) : ℝ) ≤
      (7 / 4 : ℝ) * (coverWeight C : ℝ) := by
  have hnat := ovA_le_seven_fourths_coverWeight hcomp hS hC xOf jOf
    hx_ne hx_per hx_suf hx_sub hx_eqv hx_rot
  have hle := optLen_le_totalLen comp (Finset.univ.image xOf)
  have hcast : ((4 * (totalLen (Finset.univ.image xOf) -
      optLen comp (Finset.univ.image xOf)) : ℕ) : ℝ) ≤ ((7 * coverWeight C : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast [Nat.cast_sub hle] at hcast
  linarith

/-! ### Theorem 2 (`MGREEDY-RC` is 3.75-approx.) and Theorem 3 (`TGREEDY-RC` is 2.875-approx.) -/

/-- **Theorem 2 (`thm:MGREEDY-RC 3.75-approx`, `main.tex` lines 120–122 & 449–600)**,
natural-number form: for every valid SCS-RC instance `S` and any `MGREEDY-RC` run `T`,
`4 * ‖T‖ ≤ 15 * OPT(S)` (i.e., `‖T‖ ≤ 3.75 * OPT(S)`). -/
theorem mgreedy_approx_375_nat {comp : α → α} (hcomp : Function.Involutive comp)
    {S T : Finset (List α)} (hS : IsValidInstance comp S) (hrun : IsMGreedyRun comp S T) :
    4 * totalLen T ≤ 15 * optLen comp S := by
  classical
  obtain ⟨C, hC_opt, hT, hmin, _⟩ := mgreedy_creates_optimal_cycle_cover hcomp hS hrun
  -- Extract a critical rotation `(x_C, j_C)` for each cycle `C[i]` via Lemma 9.
  have hex : ∀ i : Fin C.length,
      ∃ (xC : List α) (j : ℕ), j < C[i.val].length ∧ xC ≠ [] ∧ period xC = cycleWeight C[i.val] ∧
        cycleMerge (C[i.val].rotate (j + 1)) <:+ xC ∧
        xC <:+: cycleClosedMerge (C[i.val].rotate j) ∧
        StringsEquiv xC (cycleMerge (C[i.val].rotate (j + 1))) ∧
        ∀ s : List α, s ≠ [] → ¬ StringsEquiv s xC →
          2 * ov s xC ≤ 2 * period s + cycleWeight C[i.val] :=
    fun i ↦ extract_critical_rotation hS hC_opt (List.getElem_mem i.isLt)
  let xOf : Fin C.length → List α := fun i ↦ Classical.choose (hex i)
  let jOf : Fin C.length → ℕ := fun i ↦ Classical.choose (Classical.choose_spec (hex i))
  have hspec : ∀ i : Fin C.length,
      jOf i < C[i.val].length ∧ xOf i ≠ [] ∧ period (xOf i) = cycleWeight C[i.val] ∧
        cycleMerge (C[i.val].rotate (jOf i + 1)) <:+ xOf i ∧
        xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i)) ∧
        StringsEquiv (xOf i) (cycleMerge (C[i.val].rotate (jOf i + 1))) ∧
        ∀ s : List α, s ≠ [] → ¬ StringsEquiv s (xOf i) →
          2 * ov s (xOf i) ≤ 2 * period s + cycleWeight C[i.val] :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hex i))
  have h11 : totalLen T ≤ totalLen (Finset.univ.image xOf) := by
    rw [hT]
    exact totalLen_T_le_totalLen_A hcomp hS hC_opt hmin xOf jOf
      (fun i ↦ (hspec i).1) (fun i ↦ (hspec i).2.1)
      (fun i ↦ (hspec i).2.2.2.1) (fun i ↦ (hspec i).2.2.2.2.1)
      (fun i ↦ (hspec i).2.2.2.2.2.1)
  have h12 : optLen comp (Finset.univ.image xOf) ≤ optLen comp S + coverWeight C :=
    optLen_A_le hcomp hS hC_opt.isCover xOf jOf (fun i ↦ (hspec i).2.2.2.2.1)
  have h13 : 4 * (totalLen (Finset.univ.image xOf) - optLen comp (Finset.univ.image xOf)) ≤
      7 * coverWeight C :=
    ovA_le_seven_fourths_coverWeight hcomp hS hC_opt xOf jOf
      (fun i ↦ (hspec i).2.1) (fun i ↦ (hspec i).2.2.1)
      (fun i ↦ (hspec i).2.2.2.1) (fun i ↦ (hspec i).2.2.2.2.1)
      (fun i ↦ (hspec i).2.2.2.2.2.1) (fun i ↦ (hspec i).2.2.2.2.2.2)
  have hopt_A_le : optLen comp (Finset.univ.image xOf) ≤ totalLen (Finset.univ.image xOf) :=
    optLen_le_totalLen comp (Finset.univ.image xOf)
  have hwt_le : coverWeight C ≤ optLen comp S := by
    rw [hC_opt.weight_eq hS]
    exact optCycleCoverWeight_le_optLen hcomp hS
  omega

/-- **Theorem 2 (`thm:MGREEDY-RC 3.75-approx`, `main.tex` lines 120–122 & 449–600)**,
real-valued run form: `‖T‖ ≤ (15 / 4) * OPT(S) = 3.75 * OPT(S)`. -/
theorem mgreedy_approx_375 {comp : α → α} (hcomp : Function.Involutive comp)
    {S T : Finset (List α)} (hS : IsValidInstance comp S) (hrun : IsMGreedyRun comp S T) :
    (totalLen T : ℝ) ≤ (15 / 4 : ℝ) * (optLen comp S : ℝ) := by
  have hnat := mgreedy_approx_375_nat hcomp hS hrun
  have hcast : ((4 * totalLen T : ℕ) : ℝ) ≤ ((15 * optLen comp S : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast at hcast
  linarith

/-- **Theorem 2 (`thm:MGREEDY-RC 3.75-approx`, `main.tex` lines 120–122)**:
`MGREEDY-RC` is a `3.75`-approximate (`15 / 4`) algorithm for SCS-RC. -/
theorem isLengthApprox_mgreedyRC {comp : α → α} (hcomp : Function.Involutive comp) :
    IsLengthApprox comp (mgreedyRC comp) (15 / 4) := by
  rw [isLengthApprox_iff]
  intro S hS
  have hrun := isMGreedyRun_mgreedyRCSet hcomp S hS
  obtain ⟨C, hC_opt, hT, _, _⟩ := mgreedy_creates_optimal_cycle_cover hcomp hS hrun
  have hcat := concat_toList_spec comp (mgreedyRCSet comp S)
  rw [mgreedyRC_eq]
  refine ⟨isSuperstringRC_of_superstring_T hcomp hS hC_opt.isCover hT hcat.1, ?_⟩
  rw [hcat.2]
  exact mgreedy_approx_375 hcomp hS hrun

/-- **Theorem 3 (`thm:TGREEDY-RC 2.875 approx`, `main.tex` lines 126–128)**,
natural-number run form: for every valid SCS-RC instance `S` and any `TGREEDY-RC` output `out`,
`out` is a valid SCS-RC superstring of `S` and `8 * |out| ≤ 23 * OPT(S)`
(i.e., `|out| ≤ 2.875 * OPT(S)`). -/
theorem tgreedy_approx_2875_nat {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {out : List α} (hS : IsValidInstance comp S)
    (hrun : IsTGreedyRun comp S out) :
    IsSuperstringRC comp S out ∧ 8 * out.length ≤ 23 * optLen comp S := by
  rw [isTGreedyRun_iff] at hrun
  obtain ⟨T, hmg, hgr⟩ := hrun
  obtain ⟨C, hC_opt, hT, _, _⟩ := mgreedy_creates_optimal_cycle_cover hcomp hS hmg
  have hT_valid : IsValidInstance comp T := by
    rw [hT]
    exact (isValidInstance_and_totalLen_of_optimalCycleCover hcomp hS hC_opt).1
  obtain ⟨hsup_T, hlen_T, hcomp_T⟩ := greedy_half_compression_nat hcomp hT_valid hgr
  have hopt_T : optLen comp T ≤ 2 * optLen comp S := by
    have h := optLen_T_le_of_isMGreedyRun hcomp hS hmg
    omega
  have hopt_T_le : optLen comp T ≤ totalLen T := optLen_le_totalLen comp T
  have hmg_375 := mgreedy_approx_375_nat hcomp hS hmg
  refine ⟨isSuperstringRC_of_superstring_T hcomp hS hC_opt.isCover hT hsup_T, ?_⟩
  omega

/-- **Theorem 3 (`thm:TGREEDY-RC 2.875 approx`, `main.tex` lines 126–128)**,
real-valued run form: `|out| ≤ (23 / 8) * OPT(S) = 2.875 * OPT(S)`. -/
theorem tgreedy_approx_2875 {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {out : List α} (hS : IsValidInstance comp S)
    (hrun : IsTGreedyRun comp S out) :
    IsSuperstringRC comp S out ∧
    (out.length : ℝ) ≤ (23 / 8 : ℝ) * (optLen comp S : ℝ) := by
  obtain ⟨hsup, hnat⟩ := tgreedy_approx_2875_nat hcomp hS hrun
  refine ⟨hsup, ?_⟩
  have hcast : ((8 * out.length : ℕ) : ℝ) ≤ ((23 * optLen comp S : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast at hcast
  linarith

/-- **Theorem 3 (`thm:TGREEDY-RC 2.875 approx`, `main.tex` lines 126–128)**:
`TGREEDY-RC` is a `2.875`-approximate (`23 / 8`) algorithm for SCS-RC, obtained by combining
Theorem 1 (`framework_tgreedy_approx_ratio`) with Theorem 2 (`isLengthApprox_mgreedyRC`). -/
theorem isLengthApprox_tgreedyRC {comp : α → α} (hcomp : Function.Involutive comp) :
    IsLengthApprox comp (tgreedyRC comp) (23 / 8) := by
  have hmg : IsLengthApprox comp (mgreedyRC comp) (2 + 7 / 4) := by
    have heq : (2 : ℝ) + 7 / 4 = 15 / 4 := by norm_num
    rw [heq]
    exact isLengthApprox_mgreedyRC hcomp
  have htg := framework_tgreedy_approx_ratio hcomp hmg
  have heq : (2 : ℝ) + (7 / 4 : ℝ) / 2 = 23 / 8 := by norm_num
  rwa [heq] at htg

/-! ### Unconditional Non-Vacuity Witness on DNA Reads (`DnaBase`) -/

/-- Concrete 3-read DNA instance `{aag, agc, tgg}` over `DnaBase` (`Σ = {a, t, g, c}`) with
nontrivial forward overlap (`ov(aag, agc) = 2`) and reverse-complement overlap
(`ov(agc, cca) = 1`, where `cca = rc(tgg)`). -/
def dnaWitnessInstance : Finset (List DnaBase) :=
  {[DnaBase.a, DnaBase.a, DnaBase.g],
   [DnaBase.a, DnaBase.g, DnaBase.c],
   [DnaBase.t, DnaBase.g, DnaBase.g]}

/-- Unconditional non-degenerate intended-domain witness: `dnaWitnessInstance` is a valid 3-read
DNA SCS-RC instance with `OPT(S) ≥ 3`, nontrivial forward and reverse-complement overlaps, and
jointly satisfies Theorems 2 and 3 and Lemma 2 on `(DnaBase.comp, dnaWitnessInstance)`. -/
theorem dna_instance_witness :
    IsValidInstance DnaBase.comp dnaWitnessInstance ∧
    dnaWitnessInstance.card = 3 ∧
    3 ≤ optLen DnaBase.comp dnaWitnessInstance ∧
    ov [DnaBase.a, DnaBase.a, DnaBase.g] [DnaBase.a, DnaBase.g, DnaBase.c] = 2 ∧
    ov [DnaBase.a, DnaBase.g, DnaBase.c]
      (rc DnaBase.comp [DnaBase.t, DnaBase.g, DnaBase.g]) = 1 ∧
    IsSuperstringRC DnaBase.comp dnaWitnessInstance
      (mgreedyRC DnaBase.comp dnaWitnessInstance) ∧
    ((mgreedyRC DnaBase.comp dnaWitnessInstance).length : ℝ) ≤
      (15 / 4 : ℝ) * (optLen DnaBase.comp dnaWitnessInstance : ℝ) ∧
    IsSuperstringRC DnaBase.comp dnaWitnessInstance
      (tgreedyRC DnaBase.comp dnaWitnessInstance) ∧
    ((tgreedyRC DnaBase.comp dnaWitnessInstance).length : ℝ) ≤
      (23 / 8 : ℝ) * (optLen DnaBase.comp dnaWitnessInstance : ℝ) := by
  have hvalid : IsValidInstance DnaBase.comp dnaWitnessInstance := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      simp only [dnaWitnessInstance, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> exact List.cons_ne_nil _ _
    · rw [isSubstringFree_iff]
      intro x hx y hy ⟨u, v, huv⟩
      have hlen_all : ∀ z ∈ rcSet DnaBase.comp dnaWitnessInstance, z.length = 3 := by
        intro z hz
        rw [mem_rcSet_iff] at hz
        rcases hz with h1 | ⟨s, hs, rfl⟩
        · simp only [dnaWitnessInstance, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> rfl
        · simp only [dnaWitnessInstance, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> simp
      have hlx := hlen_all x hx
      have hly := hlen_all y hy
      have hl := congrArg List.length huv
      simp only [List.length_append] at hl
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [hu0, hv0, List.nil_append, List.append_nil] at huv
      exact huv
    · intro s hs hrc
      simp only [dnaWitnessInstance, Finset.mem_insert, Finset.mem_singleton] at hs hrc
      rcases hs with rfl | rfl | rfl <;>
        rcases hrc with h | h | h <;>
        simp at h
  have hcard : dnaWitnessInstance.card = 3 := by
    simp only [dnaWitnessInstance]
    decide
  have hopt_ge : 3 ≤ optLen DnaBase.comp dnaWitnessInstance := by
    obtain ⟨w, hw, hlen⟩ := exists_optimal_superstring DnaBase.comp dnaWitnessInstance
    rw [← hlen]
    have hm : [DnaBase.a, DnaBase.a, DnaBase.g] ∈ dnaWitnessInstance := by
      simp [dnaWitnessInstance]
    rw [isSuperstringRC_iff] at hw
    rcases hw _ hm with h1 | h2
    · exact h1.length_le
    · simpa [rc_length] using h2.length_le
  have hov1 : ov [DnaBase.a, DnaBase.a, DnaBase.g] [DnaBase.a, DnaBase.g, DnaBase.c] = 2 := by
    apply le_antisymm
    · have hlt := ov_lt_left (x := [DnaBase.a, DnaBase.a, DnaBase.g])
        (y := [DnaBase.a, DnaBase.g, DnaBase.c]) (List.cons_ne_nil _ _)
      simp only [List.length_cons, List.length_nil] at hlt
      omega
    · exact le_ov_of_drop_take (k := 2) (by decide) (by decide) (by decide)
  have hov2 : ov [DnaBase.a, DnaBase.g, DnaBase.c]
      (rc DnaBase.comp [DnaBase.t, DnaBase.g, DnaBase.g]) = 1 := by
    have hrc_eq : rc DnaBase.comp [DnaBase.t, DnaBase.g, DnaBase.g] =
        [DnaBase.c, DnaBase.c, DnaBase.a] := by simp
    rw [hrc_eq]
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hlt := ov_lt_left (x := [DnaBase.a, DnaBase.g, DnaBase.c])
        (y := [DnaBase.c, DnaBase.c, DnaBase.a]) (List.cons_ne_nil _ _)
      simp only [List.length_cons, List.length_nil] at hlt
      have h2 : ov [DnaBase.a, DnaBase.g, DnaBase.c] [DnaBase.c, DnaBase.c, DnaBase.a] = 2 := by
        omega
      have hdrop := drop_eq_ovStr [DnaBase.a, DnaBase.g, DnaBase.c]
        [DnaBase.c, DnaBase.c, DnaBase.a]
      rw [ovStr_eq_take, h2] at hdrop
      simp at hdrop
    · exact le_ov_of_drop_take (k := 1) (by decide) (by decide) (by decide)
  have hmg := (isLengthApprox_iff.mp (isLengthApprox_mgreedyRC DnaBase.comp_involutive))
    dnaWitnessInstance hvalid
  have htg := (isLengthApprox_iff.mp (isLengthApprox_tgreedyRC DnaBase.comp_involutive))
    dnaWitnessInstance hvalid
  exact ⟨hvalid, hcard, hopt_ge, hov1, hov2, hmg.1, hmg.2, htg.1, htg.2⟩

end

end Papers.arxiv_2601_15814
