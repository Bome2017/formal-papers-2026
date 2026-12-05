module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.SuffixSequences
import Mathlib.Data.List.Infix

/-!
# The Swap Lemma and Element Positions

This module formalizes element start and end positions (`sufSeqElemStart`, `sufSeqElemEnd`),
the intersection/unifix lemma for `{p, q}`-occurrences inside `Y.flatten` (`lem-tInsideYcc-v2`),
and the Swap Lemma (`lem-swap`): for compatible `{p, q}` and any `{p, q}`-suffix sequence `Y`,
`Y.flatten` and `(flipSufSeq p q Y).flatten` are `{p, q}`-swaps of each other, together with the
context-transfer helper `IsPqSwap.replace_middle` for Ramin Naimi, *Swapping compatible words*
(`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.sufSeqElemStart`, `Papers.arxiv_2610_31967.sufSeqElemEnd`: 0-based
  boundary positions of suffix-sequence
  entries inside `Y.flatten`.
- `Papers.arxiv_2610_31967.IsSufSeq.tInsideYcc_overlap`,
  `Papers.arxiv_2610_31967.IsSufSeq.tInsideYcc_inside`,
`Papers.arxiv_2610_31967.IsSufSeq.tInsideYcc_pairInside`: the three parts of
  `lem-tInsideYcc-v2`.
- `Papers.arxiv_2610_31967.IsPqSwap.replace_middle`, `Papers.arxiv_2610_31967.IsSufSeq.swap`:
  context transfer and the Swap Lemma.

## Source correspondence

- `lem-tInsideYcc-v2` -> `Papers.arxiv_2610_31967.IsSufSeq.tInsideYcc_overlap`,
`Papers.arxiv_2610_31967.IsSufSeq.tInsideYcc_inside`,
  `Papers.arxiv_2610_31967.IsSufSeq.tInsideYcc_pairInside`
- `lem-swap` -> `Papers.arxiv_2610_31967.IsSufSeq.swap`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967


section SufSeqPositions

variable {A : Type*}

private lemma isPrefix_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have htk := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at htk
  exact ha.trans htk.symm

private lemma isSuffix_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact isPrefix_of_le ha hb (by simpa using hlen)

private lemma eq_of_isSuffix_len {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop.mp ha, List.suffix_iff_eq_drop.mp hb, hlen]

private lemma take_flatten_succ {L : List (List A)} {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).flatten = (L.take k).flatten ++ L[k] := by
  have h := List.take_add_one (i := k) (l := L)
  rw [List.getElem?_eq_getElem hk] at h
  have hf := congrArg List.flatten h
  rwa [List.flatten_append, Option.toList_some, List.flatten_singleton] at hf

private lemma pickPair_flip_nil_mid {p q a b : List A} (hpq : p.length = q.length) {tag : Bool}
    (h : a ++ b = pickPair p q tag) :
    pflp p q a ++ sflp p q b = pickPair p q (!tag) := by
  have h1 := pickPair_eq_pflp_mflp_sflp hpq (α := a) (β := []) (γ := b) (by simpa using h)
  rw [mflp_nil_mid, List.append_nil] at h1
  exact h1.symm

/-- 0-based start index `(Y.take k).flatten.length` of the `k`-th entry of `Y` inside
`Y.flatten`. -/
def sufSeqElemStart (Y : List (List A)) (k : ℕ) : ℕ := (Y.take k).flatten.length

/-- 0-based end index `(Y.take (k + 1)).flatten.length` of the `k`-th entry of `Y` inside
`Y.flatten`. -/
def sufSeqElemEnd (Y : List (List A)) (k : ℕ) : ℕ := (Y.take (k + 1)).flatten.length

lemma sufSeqElemStart_def (Y : List (List A)) (k : ℕ) :
    sufSeqElemStart Y k = (Y.take k).flatten.length := rfl

lemma sufSeqElemEnd_def (Y : List (List A)) (k : ℕ) :
    sufSeqElemEnd Y k = (Y.take (k + 1)).flatten.length := rfl

@[simp, grind =] lemma sufSeqElemStart_zero (Y : List (List A)) : sufSeqElemStart Y 0 = 0 := by
  simp [sufSeqElemStart_def]

@[simp, grind =] lemma sufSeqElemStart_nil (k : ℕ) :
    sufSeqElemStart ([] : List (List A)) k = 0 := by simp [sufSeqElemStart_def]

@[simp, grind =] lemma sufSeqElemEnd_nil (k : ℕ) :
    sufSeqElemEnd ([] : List (List A)) k = 0 := by simp [sufSeqElemEnd_def]

@[simp, grind =] lemma sufSeqElemStart_succ (Y : List (List A)) (k : ℕ) :
    sufSeqElemStart Y (k + 1) = sufSeqElemEnd Y k := rfl

@[simp, grind =] lemma sufSeqElemEnd_eq_add {Y : List (List A)} {k : ℕ} (hk : k < Y.length) :
    sufSeqElemEnd Y k = sufSeqElemStart Y k + Y[k].length := by
  rw [sufSeqElemEnd_def, sufSeqElemStart_def, take_flatten_succ hk, List.length_append]

lemma sufSeqElemStart_le_end (Y : List (List A)) (k : ℕ) :
    sufSeqElemStart Y k ≤ sufSeqElemEnd Y k := by
  by_cases hk : k < Y.length
  · rw [sufSeqElemEnd_eq_add hk]; exact Nat.le_add_right _ _
  · have hle : Y.length ≤ k := Nat.le_of_not_lt hk
    rw [sufSeqElemStart_def, sufSeqElemEnd_def, List.take_of_length_le hle,
      List.take_of_length_le (Nat.le_succ_of_le hle)]

lemma sufSeqElemStart_mono {Y : List (List A)} {i j : ℕ} (h : i ≤ j) :
    sufSeqElemStart Y i ≤ sufSeqElemStart Y j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans (ih (Nat.le_add_right i d)) ?_
    rw [← Nat.add_assoc, sufSeqElemStart_succ]; exact sufSeqElemStart_le_end Y (i + d)

lemma sufSeqElemEnd_le_flatten (Y : List (List A)) (k : ℕ) :
    sufSeqElemEnd Y k ≤ Y.flatten.length := by
  rw [sufSeqElemEnd_def]
  have hsp : (Y.take (k + 1)).flatten ++ (Y.drop (k + 1)).flatten = Y.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  rw [← hsp, List.length_append]; exact Nat.le_add_right _ _

lemma sufSeqElemStart_le_flatten (Y : List (List A)) (k : ℕ) :
    sufSeqElemStart Y k ≤ Y.flatten.length := by
  cases k with | zero => simp | succ m => simpa using sufSeqElemEnd_le_flatten Y m

lemma wordSlice_zero_sufSeqElemStart (Y : List (List A)) (k : ℕ) :
    wordSlice Y.flatten 0 (sufSeqElemStart Y k) = (Y.take k).flatten := by
  rw [wordSlice_zero_left, sufSeqElemStart_def]
  have hsp : (Y.take k).flatten ++ (Y.drop k).flatten = Y.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  conv_lhs => rw [← hsp]; exact List.take_left

lemma isSliceAt_sufSeqElem (Y : List (List A)) {k : ℕ} (hk : k < Y.length) :
    IsSliceAt Y.flatten Y[k] (sufSeqElemStart Y k) (sufSeqElemEnd Y k) := by
  have hsp : (Y.take k).flatten ++ Y[k] ++ (Y.drop (k + 1)).flatten = Y.flatten := by
    have h1 := congrArg List.flatten (List.take_append_drop k Y)
    rwa [List.drop_eq_getElem_cons hk, List.flatten_append, List.flatten_cons,
      ← List.append_assoc] at h1
  have hsl := isSliceAt_of_eq_append hsp.symm
  rwa [← sufSeqElemStart_def Y k, ← sufSeqElemEnd_eq_add hk] at hsl

@[simp, grind =] lemma sufSeqElemStart_flipSufSeq {p q : List A} (hpq : p.length = q.length)
    (Y : List (List A)) (k : ℕ) : sufSeqElemStart (flipSufSeq p q Y) k = sufSeqElemStart Y k := by
  rw [sufSeqElemStart_def, sufSeqElemStart_def, flipSufSeq_take, length_flatten_flipSufSeq hpq]

@[simp, grind =] lemma sufSeqElemEnd_flipSufSeq {p q : List A} (hpq : p.length = q.length)
    (Y : List (List A)) (k : ℕ) : sufSeqElemEnd (flipSufSeq p q Y) k = sufSeqElemEnd Y k := by
  rw [← sufSeqElemStart_succ, ← sufSeqElemStart_succ, sufSeqElemStart_flipSufSeq hpq]

end SufSeqPositions

section SwapLemma

variable {A : Type*}

private lemma isSliceAt_flp_compWord {p q : List A} (hc : IsCompatible p q)
    {Y : List (List A)} (hY : IsSufSeq p q Y) {k : ℕ} (hk0 : 1 ≤ k) (hk : k < Y.length) :
    flp p q (compWord p q Y k) <:+ (Y.take k).flatten ∧
    (compWord p q Y k).length ≤ sufSeqElemStart Y k ∧
    IsSliceAt Y.flatten (flp p q (compWord p q Y k))
      (sufSeqElemStart Y k - (compWord p q Y k).length) (sufSeqElemStart Y k) := by
  have hfx_suf : flp p q (compWord p q Y k) <:+ (Y.take k).flatten := by
    have hab := (hY.about_compWord hc (isFlipChoice_refl p q Y) hk0 hk).1.2
    have htk : (Y.take k).flatten = (Y.take (k - 1)).flatten ++ Y[k - 1]'(by omega) := by
      simpa [show k - 1 + 1 = k by omega] using take_flatten_succ (L := Y) (k := k - 1) (by omega)
    rwa [htk]
  have hlen_fx : (flp p q (compWord p q Y k)).length = (compWord p q Y k).length :=
    length_flp hY.1
  have hle_sk : (compWord p q Y k).length ≤ sufSeqElemStart Y k := by
    rw [← hlen_fx, sufSeqElemStart_def]
    exact hfx_suf.length_le
  have hsl_take : IsSliceAt (Y.take k).flatten (flp p q (compWord p q Y k))
      (sufSeqElemStart Y k - (compWord p q Y k).length) (sufSeqElemStart Y k) := by
    rw [sufSeqElemStart_def, ← hlen_fx]
    exact isSliceAt_end_iff.mpr hfx_suf
  have hsl : IsSliceAt Y.flatten (flp p q (compWord p q Y k))
      (sufSeqElemStart Y k - (compWord p q Y k).length) (sufSeqElemStart Y k) := by
    have hsp : (Y.take k).flatten ++ (Y.drop k).flatten = Y.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [← hsp]
    exact hsl_take.of_append_left (Y.drop k).flatten
  exact ⟨hfx_suf, hle_sk, hsl⟩

/-- Part (a) of `lem-tInsideYcc-v2`: if `t ∈ {p, q}` inside `Y.flatten` overlaps `Y[k]`
(`1 ≤ k`), then `flp x_k = x_k`, the intersection of `x_k` and `t` is `x_k`, `x_k` is a suffix
of `(Y.take k).flatten`, and `x_k` lies inside `t`. -/
theorem IsSufSeq.tInsideYcc_overlap {p q : List A} (hc : IsCompatible p q)
    {Y : List (List A)} (hY : IsSufSeq p q Y) {t : List A} (ht : InPair p q t)
    {i k : ℕ} (hslice : IsSliceAt Y.flatten t i (i + t.length))
    (hk0 : 1 ≤ k) (hk : k < Y.length)
    (hov : SliceOverlap i (i + t.length) (sufSeqElemStart Y k) (sufSeqElemEnd Y k)) :
    flp p q (compWord p q Y k) = compWord p q Y k ∧
    spanInter Y.flatten (sufSeqElemStart Y k - (compWord p q Y k).length)
      (sufSeqElemStart Y k) i (i + t.length) = compWord p q Y k ∧
    compWord p q Y k <:+ (Y.take k).flatten ∧
    IsSliceAt Y.flatten (compWord p q Y k)
      (sufSeqElemStart Y k - (compWord p q Y k).length) (sufSeqElemStart Y k) ∧
    SliceInside (sufSeqElemStart Y k - (compWord p q Y k).length)
      (sufSeqElemStart Y k) i (i + t.length) := by
  have hpq : p.length = q.length := hY.1
  let sk := sufSeqElemStart Y k
  let L := (compWord p q Y k).length
  let u := flp p q (compWord p q Y k)
  obtain ⟨hu_suf, hL_le, hu_slice⟩ := isSliceAt_flp_compWord hc hY hk0 hk
  rw [sliceOverlap_iff] at hov
  rcases hov with ⟨hik, hki, hi_end⟩
  rw [sufSeqElemEnd_eq_add hk] at hi_end
  have ht_len : t.length = p.length := ht.length_eq hpq
  have hL_add : L + Y[k].length = p.length := by
    have := hY.get_lt_length hk0 hk; have := hY.length_compWord hk; omega
  have hi_le : i ≤ sk - L := by omega
  have hu_len : u.length = L := length_flp hpq
  have hspan_u : spanInter Y.flatten (sk - L) sk i (i + t.length) = u := by
    rw [spanInter_def, Nat.max_eq_left hi_le, Nat.min_eq_left hki.le]; exact hu_slice.2.2
  have hx_b : IsAnyBorder p q (compWord p q Y k) := hY.compWord_isAnyBorder hc hk0 hk
  have hx_two : IsTwoWayBorder p q (compWord p q Y k) := hc.isTwoWayBorder hx_b
  have hu_two : IsTwoWayBorder p q u := hx_two.flp_isTwoWayBorder hpq
  let x := wordSlice Y.flatten i (sk - L)
  let y := wordSlice Y.flatten sk (i + t.length)
  have hsplit_t : x ++ u ++ y = t := by
    have h1 := wordSlice_append_split Y.flatten hi_le (Nat.sub_le sk L)
    have h2 := wordSlice_append_split Y.flatten hik hki.le
    have hu_slice_eq : wordSlice Y.flatten (sk - L) sk = u := hu_slice.2.2
    rw [hu_slice_eq] at h1; rw [← h1] at h2; exact h2.trans hslice.2.2
  have hy_ne : y ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, length_wordSlice_of_le Y.flatten hslice.2.1]; omega
  have hxu_suf_take : x ++ u <:+ (Y.take k).flatten := by
    have h1 : x ++ u = wordSlice Y.flatten i sk := by
      have hu_slice_eq : wordSlice Y.flatten (sk - L) sk = u := hu_slice.2.2
      rw [← hu_slice_eq]; exact wordSlice_append_split Y.flatten hi_le (Nat.sub_le sk L)
    have hsp : (Y.take k).flatten ++ (Y.drop k).flatten = Y.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have h2 : wordSlice Y.flatten i sk = wordSlice (Y.take k).flatten i sk := by
      conv_lhs => rw [← hsp]
      exact wordSlice_append_right _ _ (by rw [sufSeqElemStart_def] at *; exact le_rfl)
    rw [h1, h2]
    refine ⟨(Y.take k).flatten.take i, ?_⟩
    have htk := take_append_wordSlice_append_drop (Y.take k).flatten (by omega : i ≤ sk)
    have hdrop : (Y.take k).flatten.drop sk = [] :=
      List.drop_eq_nil_of_le (by rw [← sufSeqElemStart_def])
    rwa [hdrop, List.append_nil] at htk
  have hxu_pre : x ++ u <+: p ∨ x ++ u <+: q := by
    have hxu_t : x ++ u <+: t := ⟨y, hsplit_t⟩
    rcases ht with rfl | rfl <;> [exact Or.inl hxu_t; exact Or.inr hxu_t]
  have hii : x ++ u <:+ p ∨ x ++ u <:+ q :=
    (isAnyBorder_iff_suffix_and_prefix.mp ((hY.take hk0).mutation hc hxu_pre hxu_suf_take).1).1
  have hiii : flp p q u ++ y <+: p ∨ flp p q u ++ y <+: q := by
    have hflp_u : flp p q u = compWord p q Y k := hx_two.flp_flp hpq
    have hy_pre_yk : y <+: Y[k] := by
      have hyk := (isSliceAt_sufSeqElem Y hk).2.2
      rw [sufSeqElemEnd_eq_add hk] at hyk
      have hsp := wordSlice_append_split Y.flatten hki.le
        (by omega : i + t.length ≤ sk + Y[k].length)
      rw [hyk] at hsp
      exact ⟨wordSlice Y.flatten (i + t.length) (sk + Y[k].length), hsp⟩
    have hpre_pair : flp p q u ++ y <+: compWord p q Y k ++ Y[k] := by
      rw [hflp_u]; rcases hy_pre_yk with ⟨r, hr⟩; exact ⟨r, by rw [← hr, List.append_assoc]⟩
    rcases hY.compWord_append_inPair hk with hp | hq
    · rcases hpre_pair with ⟨r, hr⟩; exact Or.inl ⟨r, hr.trans hp⟩
    · rcases hpre_pair with ⟨r, hr⟩; exact Or.inr ⟨r, hr.trans hq⟩
  have hu_unifix : IsUnifix p q u :=
    isUnifix_of_border hc hy_ne hu_two.1 (hsplit_t.symm ▸ ht) hii hiii
  have heq : compWord p q Y k = u := by
    have h1 : flp p q u = compWord p q Y k := hx_two.flp_flp hpq
    rw [hu_unifix.flp_eq] at h1; exact h1.symm
  refine ⟨heq.symm, ?_, ?_, ?_, ?_⟩
  · simpa [← heq] using hspan_u
  · rwa [heq]
  · have hfx_eq : flp p q (compWord p q Y k) = compWord p q Y k := heq.symm
    rwa [hfx_eq] at hu_slice
  · rw [sliceInside_iff]; exact ⟨hi_le, hki.le⟩

/-- Part (b) of `lem-tInsideYcc-v2`: if `Y[j]` (`1 ≤ j`) lies inside `t ∈ {p, q}` inside
`Y.flatten`, then `flp x_j ∩ t = y_0 ... y_{j-1} ∩ t` and this overlap is a `{p, q}`-unifix. -/
theorem IsSufSeq.tInsideYcc_inside {p q : List A} (hc : IsCompatible p q)
    {Y : List (List A)} (hY : IsSufSeq p q Y) {t : List A} (ht : InPair p q t)
    {i j : ℕ} (hslice : IsSliceAt Y.flatten t i (i + t.length))
    (hj0 : 1 ≤ j) (hj : j < Y.length)
    (hin : SliceInside (sufSeqElemStart Y j) (sufSeqElemEnd Y j) i (i + t.length)) :
    spanInter Y.flatten (sufSeqElemStart Y j - (compWord p q Y j).length)
      (sufSeqElemStart Y j) i (i + t.length) =
      spanInter Y.flatten 0 (sufSeqElemStart Y j) i (i + t.length) ∧
    IsUnifix p q (spanInter Y.flatten 0 (sufSeqElemStart Y j) i (i + t.length)) := by
  have hpq : p.length = q.length := hY.1
  let sj := sufSeqElemStart Y j
  let L := (compWord p q Y j).length
  let fxj := flp p q (compWord p q Y j)
  obtain ⟨hfx_suf, hL_le, hfx_slice⟩ := isSliceAt_flp_compWord hc hY hj0 hj
  rw [sliceInside_iff, sufSeqElemEnd_eq_add hj] at hin
  rcases hin with ⟨hij, hj_end⟩
  have ht_len : t.length = p.length := ht.length_eq hpq
  have hL_add : L + Y[j].length = p.length := by
    have := hY.get_lt_length hj0 hj
    have := hY.length_compWord hj
    omega
  have hsj_le_iL : sj - L ≤ i := by omega
  have hsj_le_end : sj ≤ i + t.length := by omega
  have hspan_eq :
      spanInter Y.flatten (sj - L) sj i (i + t.length) =
        spanInter Y.flatten 0 sj i (i + t.length) := by
    simp only [spanInter_def]
    rw [Nat.max_eq_right hsj_le_iL, Nat.zero_max]
  refine ⟨hspan_eq, ?_⟩
  let u := spanInter Y.flatten 0 sj i (i + t.length)
  have hu_eq : u = wordSlice Y.flatten i sj := by
    simp only [u, spanInter_def, Nat.zero_max, Nat.min_eq_left hsj_le_end]
  by_cases hu_nil : u = []
  · change IsUnifix p q u
    rw [hu_nil]; exact isUnifix_nil p q
  · let x := wordSlice Y.flatten (sj - L) i
    let y := sflp p q Y[j]
    have hfx_split : x ++ u = fxj := by
      have hfx_eq : wordSlice Y.flatten (sj - L) sj = fxj := hfx_slice.2.2
      rw [hu_eq, ← hfx_eq]
      exact wordSlice_append_split Y.flatten hsj_le_iL hij
    have hx_b := hY.compWord_isAnyBorder hc hj0 hj
    have hfx_two : IsTwoWayBorder p q fxj := (hc.isTwoWayBorder hx_b).flp_isTwoWayBorder hpq
    have hu_suf_fx : u <:+ fxj := ⟨x, hfx_split⟩
    have hu_pre_t : u <+: t := by
      rw [hu_eq, ← hslice.2.2]
      have hsp := wordSlice_append_split Y.flatten hij hsj_le_end
      exact ⟨wordSlice Y.flatten sj (i + t.length), hsp⟩
    have hu_b : IsAnyBorder p q u := by
      refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
      · rcases (isAnyBorder_iff_suffix_and_prefix.mp hfx_two.1).1 with hp | hq
        · exact Or.inl (hu_suf_fx.trans hp)
        · exact Or.inr (hu_suf_fx.trans hq)
      · rcases ht with rfl | rfl <;> [exact Or.inl hu_pre_t; exact Or.inr hu_pre_t]
    have hy_ne : y ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, length_sflp hpq]
      exact List.length_pos_of_ne_nil (hY.get_ne_nil hj)
    obtain ⟨bx, hbx⟩ := inPair_iff_exists_pickPair.mp (hY.compWord_append_inPair hj)
    have hfx_y : x ++ u ++ y = pickPair p q (!bx) := by
      rw [hfx_split]
      simpa [fxj, y, flp_def] using pickPair_flip_nil_mid hpq hbx
    have hii : x ++ u <:+ p ∨ x ++ u <:+ q := by
      rw [hfx_split]
      exact (isAnyBorder_iff_suffix_and_prefix.mp hfx_two.1).1
    have hiii : u ++ sflp p q y <+: p ∨ u ++ sflp p q y <+: q := by
      have hsyy : sflp p q y = Y[j] := sflp_sflp hpq (hY.get_isSuffix hj)
      rw [hsyy]
      have hyj := (isSliceAt_sufSeqElem Y hj).2.2
      rw [sufSeqElemEnd_eq_add hj] at hyj
      have huy_slice : u ++ Y[j] = wordSlice Y.flatten i (sj + Y[j].length) := by
        rw [hu_eq]
        have hsp := wordSlice_append_split Y.flatten hij (Nat.le_add_right sj Y[j].length)
        rwa [hyj] at hsp
      have huy_pre_t : u ++ Y[j] <+: t := by
        rw [huy_slice, ← hslice.2.2]
        exact ⟨wordSlice Y.flatten (sj + Y[j].length) (i + t.length),
          wordSlice_append_split Y.flatten (by omega) hj_end⟩
      rcases ht with rfl | rfl <;> [exact Or.inl huy_pre_t; exact Or.inr huy_pre_t]
    exact isUnifix_of_border_right hc hy_ne hu_b (hfx_y ▸ inPair_pickPair p q (!bx)) hii hiii

/-- Part (c) of `lem-tInsideYcc-v2`: if `Y[j - 1] ++ Y[j]` (`1 ≤ j`) lies inside `t ∈ {p, q}`
inside `Y.flatten`, then `Y[j - 1] = sflp p q Y[j - 1]` and `y_0 ... y_{j-1} ∩ t` is a
`{p, q}`-unifix. -/
theorem IsSufSeq.tInsideYcc_pairInside {p q : List A} (hc : IsCompatible p q)
    {Y : List (List A)} (hY : IsSufSeq p q Y) {t : List A} (ht : InPair p q t)
    {i j : ℕ} (hslice : IsSliceAt Y.flatten t i (i + t.length))
    (hj0 : 1 ≤ j) (hj : j < Y.length)
    (hin : SliceInside (sufSeqElemStart Y (j - 1)) (sufSeqElemEnd Y j) i (i + t.length)) :
    Y[j - 1]'(by omega) = sflp p q (Y[j - 1]'(by omega)) ∧
    IsUnifix p q (spanInter Y.flatten 0 (sufSeqElemStart Y j) i (i + t.length)) := by
  have hj1 : j - 1 < Y.length := by omega
  rw [sliceInside_iff] at hin
  have hin_j : SliceInside (sufSeqElemStart Y j) (sufSeqElemEnd Y j) i (i + t.length) := by
    rw [sliceInside_iff]
    exact ⟨hin.1.trans (sufSeqElemStart_mono (by omega)), hin.2⟩
  have hu_unifix := (hY.tInsideYcc_inside hc ht hslice hj0 hj hin_j).2
  let sj := sufSeqElemStart Y j
  have hsj_le : sj ≤ i + t.length := (sufSeqElemStart_le_end Y j).trans hin.2
  have hi_le : i ≤ sj := hin.1.trans (sufSeqElemStart_mono (by omega))
  have hu_eq : spanInter Y.flatten 0 sj i (i + t.length) = wordSlice Y.flatten i sj := by
    simp only [spanInter_def, Nat.zero_max, Nat.min_eq_left hsj_le]
  have hy_suf_u : Y[j - 1]'hj1 <:+ wordSlice Y.flatten i sj := by
    have hy1 := (isSliceAt_sufSeqElem Y hj1).2.2
    have hend : sufSeqElemEnd Y (j - 1) = sj := by
      rw [← sufSeqElemStart_succ, show j - 1 + 1 = j by omega]
    rw [hend] at hy1
    have hsp := wordSlice_append_split Y.flatten hin.1 (sufSeqElemStart_mono (by omega : j - 1 ≤ j))
    rw [hy1] at hsp
    exact ⟨wordSlice Y.flatten i (sufSeqElemStart Y (j - 1)), hsp⟩
  rw [hu_eq] at hu_unifix
  have hyp : Y[j - 1]'hj1 <:+ p := hy_suf_u.trans hu_unifix.2.2.1
  have hyq : Y[j - 1]'hj1 <:+ q := hy_suf_u.trans hu_unifix.2.2.2
  have hsflp : sflp p q (Y[j - 1]'hj1) = Y[j - 1]'hj1 := by
    rw [sflp_of_isSuffix_left hyp, ← List.suffix_iff_eq_drop.mp hyq]
  exact ⟨hsflp.symm, by rwa [hu_eq]⟩

/-- Context-transfer helper: if `IsPqSwap p q M M'` and `pickPair p q bt` sits inside `L ++ M ++ R`
at `[b, b + (pickPair p q bt).length)` wholly contained in `M`, then `pickPair p q (!bt)` sits at
`[b, b + (pickPair p q (!bt)).length)` inside `L ++ M' ++ R`. -/
lemma IsPqSwap.replace_middle {p q : List A} {L M M' R : List A}
    (hswap : IsPqSwap p q M M') {b : ℕ} {bt : Bool}
    (hs : IsSliceAt (L ++ M ++ R) (pickPair p q bt) b (b + (pickPair p q bt).length))
    (hin : SliceInside b (b + (pickPair p q bt).length) L.length (L.length + M.length)) :
    IsSliceAt (L ++ M' ++ R) (pickPair p q (!bt)) b (b + (pickPair p q (!bt)).length) := by
  rw [sliceInside_iff] at hin
  let b₀ := b - L.length
  have hb_eq : b = L.length + b₀ := by omega
  have hs_m : IsSliceAt M (pickPair p q bt) b₀ (b₀ + (pickPair p q bt).length) := by
    refine ⟨Nat.le_add_right _ _, by omega, ?_⟩
    have hsl := hs.2.2
    have hsl_len : b + (pickPair p q bt).length = L.length + (b₀ + (pickPair p q bt).length) := by
      omega
    rw [List.append_assoc, hsl_len] at hsl
    have hsp := wordSlice_append_right M R (i := b₀)
      (by omega : b₀ + (pickPair p q bt).length ≤ M.length)
    rw [← wordSlice_append_left L (M ++ R) b₀ (b₀ + (pickPair p q bt).length),
      ← hb_eq, hsl] at hsp
    exact hsp.symm
  have hs_m' := (hswap.2 b₀ bt).mp hs_m
  have hsl' := (hs_m'.of_append_left R).of_append_right L
  rw [← List.append_assoc] at hsl'
  have heq_end : L.length + (b₀ + (pickPair p q (!bt)).length) =
      b + (pickPair p q (!bt)).length := by omega
  rwa [← hb_eq, heq_end] at hsl'

private lemma sflp_prefix_eq_take_sflp {p q x c y : List A} (hc : IsCompatible p q)
    (hx_flp : flp p q x = x) (hxy : InPair p q (x ++ y)) (hc_pre : c <+: y)
    (hxc_suf : x ++ c <:+ p ∨ x ++ c <:+ q) :
    sflp p q c = (sflp p q y).take c.length := by
  have hpq : p.length = q.length := hc.length_eq
  obtain ⟨bx, hbx⟩ := inPair_iff_exists_pickPair.mp hxy
  have hxc_pre : x ++ c <+: pickPair p q bx := by
    rcases hc_pre with ⟨r, hr⟩
    exact ⟨r, by rw [← hbx, ← hr, List.append_assoc]⟩
  have hxc_b : IsAnyBorder p q (x ++ c) :=
    isAnyBorder_iff_suffix_and_prefix.mpr
      ⟨hxc_suf, by cases bx <;> [exact Or.inl hxc_pre; exact Or.inr hxc_pre]⟩
  have hxc_two : IsTwoWayBorder p q (x ++ c) := hc.isTwoWayBorder hxc_b
  have hpflp_xc : pflp p q (x ++ c) = x ++ (sflp p q y).take c.length := by
    have hflip_xy : flp p q x ++ sflp p q y = pickPair p q (!bx) := by
      simpa [flp_def] using pickPair_flip_nil_mid hpq hbx
    rw [hx_flp] at hflip_xy
    have htk : (x ++ sflp p q y).take (x.length + c.length) = x ++ (sflp p q y).take c.length := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        show x.length + c.length - x.length = c.length by omega]
    rw [pflp_of_isPrefix_pickPair hxc_pre, ← hflip_xy, List.length_append, htk]
  have hsflp_c_suf : sflp p q c <:+ sflp p q (x ++ c) := by
    have hc_suf_xc : c <:+ x ++ c := List.suffix_append x c
    rcases hxc_suf with hp | hq
    · have hc_p : c <:+ p := hc_suf_xc.trans hp
      have hs1 : sflp p q c <:+ q := isSuffix_sflp_of_isSuffix_pickPair (b := false) hc_p
      have hs2 : sflp p q (x ++ c) <:+ q := isSuffix_sflp_of_isSuffix_pickPair (b := false) hp
      exact isSuffix_of_le hs1 hs2 (by simp [length_sflp hpq])
    · have hc_q : c <:+ q := hc_suf_xc.trans hq
      have hs1 : sflp p q c <:+ p := isSuffix_sflp_of_isSuffix_pickPair (b := true) hc_q
      have hs2 : sflp p q (x ++ c) <:+ p := isSuffix_sflp_of_isSuffix_pickPair (b := true) hq
      exact isSuffix_of_le hs1 hs2 (by simp [length_sflp hpq])
  rw [← hxc_two.2, hpflp_xc] at hsflp_c_suf
  have htake_suf : (sflp p q y).take c.length <:+ x ++ (sflp p q y).take c.length :=
    List.suffix_append _ _
  have hlen_c : (sflp p q c).length = ((sflp p q y).take c.length).length := by
    rw [length_sflp hpq, List.length_take, Nat.min_eq_left (by
      rw [length_sflp hpq]; exact hc_pre.length_le)]
  exact eq_of_isSuffix_len hsflp_c_suf htake_suf hlen_c

private lemma exists_sufSeq_overlap_aux {p q : List A} {Y : List (List A)} (hY : IsSufSeq p q Y)
    {i : ℕ} {t : List A} (ht : InPair p q t) (hi0 : 0 < i) :
    ∀ m : ℕ, m < Y.length → i + t.length ≤ sufSeqElemEnd Y m →
      ∃ k : ℕ, 1 ≤ k ∧ k < Y.length ∧
        SliceOverlap i (i + t.length) (sufSeqElemStart Y k) (sufSeqElemEnd Y k) := by
  have hpq : p.length = q.length := hY.1
  have ht_len : t.length = p.length := ht.length_eq hpq
  intro m
  induction m with
  | zero =>
    intro hm h_end
    exfalso
    rw [sufSeqElemEnd_eq_add hm, sufSeqElemStart_zero,
      (hY.head_inPair hm).length_eq hpq] at h_end
    omega
  | succ m ih =>
    intro hm h_end
    by_cases hprev : i + t.length ≤ sufSeqElemEnd Y m
    · exact ih (by omega) hprev
    · have hsk_lt : sufSeqElemStart Y (m + 1) < i + t.length := by
        rw [sufSeqElemStart_succ]
        omega
      have hik : i ≤ sufSeqElemStart Y (m + 1) := by
        rw [sufSeqElemEnd_eq_add hm] at h_end
        have := hY.get_lt_length (Nat.le_add_left 1 m) hm
        omega
      exact ⟨m + 1, Nat.le_add_left 1 m, hm, hik, hsk_lt, h_end⟩

private lemma exists_sufSeq_overlap {p q : List A} {Y : List (List A)} (hY : IsSufSeq p q Y)
    {i : ℕ} {t : List A} (ht : InPair p q t) (hi0 : 0 < i)
    (hslice : IsSliceAt Y.flatten t i (i + t.length)) :
    ∃ k : ℕ, 1 ≤ k ∧ k < Y.length ∧
      SliceOverlap i (i + t.length) (sufSeqElemStart Y k) (sufSeqElemEnd Y k) := by
  have h_end_le : i + t.length ≤ sufSeqElemEnd Y (Y.length - 1) := by
    rw [sufSeqElemEnd_def, show Y.length - 1 + 1 = Y.length by have := hY.pos_length; omega,
      List.take_length]
    exact hslice.2.1
  exact exists_sufSeq_overlap_aux hY ht hi0 (Y.length - 1)
    (Nat.sub_lt hY.pos_length Nat.zero_lt_one) h_end_le

private lemma sufSeq_swap_mp_lt {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) {i k : ℕ} {bt : Bool}
    (hs : IsSliceAt Y.flatten (pickPair p q bt) i (i + (pickPair p q bt).length))
    (hk0 : 1 ≤ k) (hk : k < Y.length)
    (hov : SliceOverlap i (i + (pickPair p q bt).length)
      (sufSeqElemStart Y k) (sufSeqElemEnd Y k))
    (hcase : i < (Y.take (k - 1)).flatten.length)
    (hsflp_c : (sflp p q Y[k]).take (wordSlice Y.flatten (sufSeqElemStart Y k)
      (i + (pickPair p q bt).length)).length =
      sflp p q (wordSlice Y.flatten (sufSeqElemStart Y k) (i + (pickPair p q bt).length))) :
    wordSlice ((flipSufSeq p q (Y.take (k - 1))).flatten ++
      sflp p q (Y[k - 1]'(by omega)) ++ sflp p q Y[k]) i (i + (pickPair p q (!bt)).length) =
      pickPair p q (!bt) := by
  have hpq : p.length = q.length := hY.1
  have ht_len : (pickPair p q bt).length = p.length := (inPair_pickPair p q bt).length_eq hpq
  have ht'_len : (pickPair p q (!bt)).length = (pickPair p q bt).length := by
    rw [length_pickPair hpq (!bt), ht_len]
  rw [ht'_len]; rw [sliceOverlap_iff] at hov; rcases hov with ⟨hik, hki, hi_end⟩
  let z := (Y.take (k - 1)).flatten
  let z' := (flipSufSeq p q (Y.take (k - 1))).flatten
  let c := wordSlice Y.flatten (sufSeqElemStart Y k) (i + (pickPair p q bt).length)
  have hz_len : z'.length = z.length := length_flatten_flipSufSeq hpq _
  have htake_k_eq : (Y.take k).flatten = z ++ Y[k - 1]'(by omega) := by
    have hsub : k - 1 + 1 = k := by omega
    conv_lhs => rw [← hsub]
    exact take_flatten_succ (L := Y) (k := k - 1) (by omega)
  have hk2 : 2 ≤ k := by
    by_contra hk1
    have h0 : k - 1 = 0 := by omega
    have hzn : (Y.take (k - 1)).flatten.length = 0 := by simp [h0]
    omega
  have hj0 : 1 ≤ k - 1 := by omega
  have hj : k - 1 < Y.length := by omega
  have hsk1_eq : sufSeqElemStart Y (k - 1) = z.length := rfl
  have hsk_eq_sum : (Y.take (k - 1)).flatten.length + Y[k - 1].length = sufSeqElemStart Y k := by
    rw [← sufSeqElemStart_def, ← sufSeqElemEnd_eq_add hj, ← sufSeqElemStart_succ,
      show k - 1 + 1 = k by omega]
  have hin_pair : SliceInside (sufSeqElemStart Y (k - 1)) (sufSeqElemEnd Y (k - 1))
      i (i + (pickPair p q bt).length) := by
    rw [sliceInside_iff, hsk1_eq, sufSeqElemEnd_def, show k - 1 + 1 = k by omega]
    exact ⟨hcase.le, hki.le⟩
  have hu_unifix := (hY.tInsideYcc_inside hc (inPair_pickPair p q bt) hs hj0 hj hin_pair).2
  have hsk1_le : sufSeqElemStart Y (k - 1) ≤ i + (pickPair p q bt).length :=
    (sufSeqElemStart_le_end Y (k - 1)).trans hin_pair.2
  have hu_eq : spanInter Y.flatten 0 (sufSeqElemStart Y (k - 1)) i
      (i + (pickPair p q bt).length) = wordSlice Y.flatten i z.length := by
    simp only [spanInter_def, hsk1_eq, Nat.zero_max]
    rw [Nat.min_eq_left (by simpa [hsk1_eq] using hsk1_le)]
  rw [hu_eq] at hu_unifix
  let u := wordSlice Y.flatten i z.length
  have hu_len : u.length = (Y.take (k - 1)).flatten.length - i := by
    rw [length_wordSlice_of_le Y.flatten
      (by rw [← hsk1_eq]; exact sufSeqElemStart_le_flatten Y (k - 1))]
  have hz_split : z = z.take i ++ u := by
    have hsp : z ++ (Y.drop (k - 1)).flatten = Y.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have hu_z : u = wordSlice z i z.length := by
      dsimp only [u]; conv_lhs => rw [← hsp]; exact wordSlice_append_right _ _ le_rfl
    rw [hu_z]
    have h1 := take_append_wordSlice_append_drop z hcase.le
    rw [List.drop_length, List.append_nil] at h1; exact h1.symm
  have hu_suf_z : u <:+ z := ⟨z.take i, hz_split.symm⟩
  have hu_le_xprev : u.length ≤ (compWord p q Y (k - 1)).length := by
    have h2 := hY.length_compWord hj; omega
  have hu_suf_x : u <:+ compWord p q Y (k - 1) := by
    rcases (isAnyBorder_iff_suffix_and_prefix.mp (hY.compWord_isAnyBorder hc hj0 hj)).1 with
      hp | hq
    · exact isSuffix_of_le hu_unifix.2.2.1 hp hu_le_xprev
    · exact isSuffix_of_le hu_unifix.2.2.2 hq hu_le_xprev
  have hu_suf_z' : u <:+ z' :=
    hu_suf_x.trans (by simpa [z'] using hY.compWord_isSuffix_prefFlip hj)
  have ht_split : u ++ Y[k - 1]'hj ++ c = pickPair p q bt := by
    have hy_prev : Y[k - 1]'hj = wordSlice Y.flatten z.length (sufSeqElemStart Y k) := by
      have hsl := (isSliceAt_sufSeqElem Y hj).2.2
      rw [hsk1_eq, sufSeqElemEnd_def, show k - 1 + 1 = k by omega] at hsl; exact hsl.symm
    dsimp only [u]; rw [hy_prev, List.append_assoc]
    have hz_le_sk : z.length ≤ sufSeqElemStart Y k := by
      rw [← hsk1_eq]; exact sufSeqElemStart_mono (by omega)
    have h1 := wordSlice_append_split Y.flatten hcase.le hz_le_sk
    have h2 := wordSlice_append_split Y.flatten hik hki.le
    rw [← h1] at h2; rw [← List.append_assoc]; exact h2.trans hs.2.2
  have hflp_t : pickPair p q (!bt) = u ++ sflp p q (Y[k - 1]'hj) ++ sflp p q c := by
    have h1 := pickPair_flip_nil_mid hpq (a := u ++ Y[k - 1]'hj) (b := c)
      (by simpa [List.append_assoc] using ht_split)
    have hpre_t : u ++ Y[k - 1]'hj <+: p ∨ u ++ Y[k - 1]'hj <+: q := by
      have hpre : u ++ Y[k - 1]'hj <+: pickPair p q bt :=
        ⟨c, by simpa [List.append_assoc] using ht_split⟩
      cases bt <;> [exact Or.inl hpre; exact Or.inr hpre]
    have hu_yk1_b : IsAnyBorder p q (u ++ Y[k - 1]'hj) := by
      refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, hpre_t⟩
      have h_suf_take : u ++ Y[k - 1]'hj <:+ (Y.take k).flatten := by
        rw [htake_k_eq]; rcases hu_suf_z with ⟨l, hl⟩
        exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ Y[k - 1]'hj) hl⟩
      exact (isAnyBorder_iff_suffix_and_prefix.mp ((hY.take hk0).mutation hc hpre_t h_suf_take).1).1
    have htwo_uy := hc.isTwoWayBorder hu_yk1_b
    have hsflp_uy : sflp p q (u ++ Y[k - 1]'hj) = u ++ sflp p q (Y[k - 1]'hj) := by
      obtain ⟨b1, hb1⟩ := inPair_iff_exists_pickPair.mp (hY.compWord_append_inPair hj)
      have hflip1 : flp p q (compWord p q Y (k - 1)) ++ sflp p q (Y[k - 1]'hj) =
          pickPair p q (!b1) := by simpa [flp_def] using pickPair_flip_nil_mid hpq hb1
      have hu_suf_fx : u <:+ flp p q (compWord p q Y (k - 1)) := by
        have h_b1 := hY.compWord_isAnyBorder hc hj0 hj
        have h_le : u.length ≤ (flp p q (compWord p q Y (k - 1))).length := by
          rw [length_flp hpq]; exact hu_le_xprev
        rcases (isAnyBorder_iff_suffix_and_prefix.mp
          ((hc.isTwoWayBorder h_b1).flp_isTwoWayBorder hpq).1).1 with hp | hq
        · exact isSuffix_of_le hu_unifix.2.2.1 hp h_le
        · exact isSuffix_of_le hu_unifix.2.2.2 hq h_le
      have huy_suf_pair : u ++ Y[k - 1]'hj <:+ pickPair p q b1 := by
        rcases hu_suf_x with ⟨l, hl⟩; exact ⟨l, by rw [← hb1, ← hl, List.append_assoc]⟩
      rw [sflp_of_isSuffix_pickPair huy_suf_pair, ← hflip1]
      rcases hu_suf_fx with ⟨l, hl⟩
      have hdrop_len : (l ++ (u ++ sflp p q (Y[k - 1]'hj))).length -
          (u ++ Y[k - 1]'hj).length = l.length := by
        simp only [List.length_append, length_sflp hpq]; omega
      rw [← hl, List.append_assoc, hdrop_len, List.drop_left]
    rw [← htwo_uy.2] at hsflp_uy; rw [hsflp_uy] at h1; exact h1.symm
  rcases hu_suf_z' with ⟨l, hl⟩
  have hl_len : l.length = i := by
    have hlen_lu := congrArg List.length hl; rw [List.length_append] at hlen_lu
    have hzz : z'.length = (Y.take (k - 1)).flatten.length := hz_len; omega
  change wordSlice (z' ++ sflp p q (Y[k - 1]'hj) ++ sflp p q Y[k]) i
    (i + (pickPair p q bt).length) = pickPair p q (!bt)
  rw [← hl]
  have hslice_take := isSliceAt_of_eq_append (Ω := l ++ u ++ sflp p q (Y[k - 1]'hj) ++
      sflp p q Y[k]) (a := l) (w := u ++ sflp p q (Y[k - 1]'hj) ++
      (sflp p q Y[k]).take c.length) (c := (sflp p q Y[k]).drop c.length) (by
    simp only [List.append_assoc, List.take_append_drop])
  rw [hl_len, hsflp_c, ← hflp_t, ht'_len] at hslice_take
  simpa [List.append_assoc] using hslice_take.2.2

private lemma sufSeq_swap_mp_ge {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) {i k : ℕ} {bt : Bool}
    (hs : IsSliceAt Y.flatten (pickPair p q bt) i (i + (pickPair p q bt).length))
    (hk0 : 1 ≤ k) (hk : k < Y.length)
    (hov : SliceOverlap i (i + (pickPair p q bt).length)
      (sufSeqElemStart Y k) (sufSeqElemEnd Y k))
    (hzi : (Y.take (k - 1)).flatten.length ≤ i)
    (hsflp_c : (sflp p q Y[k]).take (wordSlice Y.flatten (sufSeqElemStart Y k)
      (i + (pickPair p q bt).length)).length =
      sflp p q (wordSlice Y.flatten (sufSeqElemStart Y k) (i + (pickPair p q bt).length))) :
    wordSlice ((flipSufSeq p q (Y.take (k - 1))).flatten ++
      sflp p q (Y[k - 1]'(by omega)) ++ sflp p q Y[k]) i (i + (pickPair p q (!bt)).length) =
      pickPair p q (!bt) := by
  have hpq : p.length = q.length := hY.1
  have ht_len : (pickPair p q bt).length = p.length := (inPair_pickPair p q bt).length_eq hpq
  have ht'_len : (pickPair p q (!bt)).length = (pickPair p q bt).length := by
    rw [length_pickPair hpq (!bt), ht_len]
  rw [ht'_len]; rw [sliceOverlap_iff] at hov; rcases hov with ⟨hik, hki, _⟩
  let z := (Y.take (k - 1)).flatten
  let z' := (flipSufSeq p q (Y.take (k - 1))).flatten
  let c := wordSlice Y.flatten (sufSeqElemStart Y k) (i + (pickPair p q bt).length)
  have hz_len : z'.length = z.length := length_flatten_flipSufSeq hpq _
  have hj1 : k - 1 < Y.length := by omega
  have hsk1_eq : sufSeqElemStart Y (k - 1) = z.length := rfl
  have hsk_eq_sum : (Y.take (k - 1)).flatten.length + Y[k - 1].length = sufSeqElemStart Y k := by
    rw [← sufSeqElemStart_def, ← sufSeqElemEnd_eq_add hj1, ← sufSeqElemStart_succ,
      show k - 1 + 1 = k by omega]
  let u := wordSlice Y.flatten i (sufSeqElemStart Y k)
  have hu_suf_yk1 : u <:+ Y[k - 1]'hj1 := by
    have hy1 := (isSliceAt_sufSeqElem Y hj1).2.2
    rw [sufSeqElemEnd_def, show k - 1 + 1 = k by omega] at hy1
    have hy1' : wordSlice Y.flatten (sufSeqElemStart Y (k - 1)) (sufSeqElemStart Y k) =
        Y[k - 1]'hj1 := hy1
    have hsp := wordSlice_append_split Y.flatten hzi hik
    rw [← hsk1_eq, hy1'] at hsp
    exact ⟨wordSlice Y.flatten (sufSeqElemStart Y (k - 1)) i, hsp⟩
  have ht_split : u ++ c = pickPair p q bt := by
    rw [← hs.2.2]; exact wordSlice_append_split Y.flatten hik hki.le
  have hu_b : IsAnyBorder p q u := by
    refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
    · rcases hY.get_isSuffix hj1 with hp | hq
      · exact Or.inl (hu_suf_yk1.trans hp)
      · exact Or.inr (hu_suf_yk1.trans hq)
    · have hpre : u <+: pickPair p q bt := ⟨c, ht_split⟩
      cases bt <;> [exact Or.inl hpre; exact Or.inr hpre]
  have hu_two : IsTwoWayBorder p q u := hc.isTwoWayBorder hu_b
  have hflp_t : pickPair p q (!bt) = flp p q u ++ sflp p q c := by
    simpa [flp_def] using (pickPair_flip_nil_mid hpq (a := u) (b := c) ht_split).symm
  have hfu_suf_sy : flp p q u <:+ sflp p q (Y[k - 1]'hj1) := by
    rw [hu_two.flp_eq_sflp]
    have hle_u : u.length ≤ (Y[k - 1]'hj1).length := hu_suf_yk1.length_le
    rcases hY.get_isSuffix hj1 with hp | hq
    · exact isSuffix_of_le (isSuffix_sflp_of_isSuffix_pickPair (b := false) (hu_suf_yk1.trans hp))
        (isSuffix_sflp_of_isSuffix_pickPair (b := false) hp) (by simp [length_sflp hpq, hle_u])
    · exact isSuffix_of_le (isSuffix_sflp_of_isSuffix_pickPair (b := true) (hu_suf_yk1.trans hq))
        (isSuffix_sflp_of_isSuffix_pickPair (b := true) hq) (by simp [length_sflp hpq, hle_u])
  rcases hfu_suf_sy with ⟨l, hl⟩
  have hl_len : z'.length + l.length = i := by
    have h1 := congrArg List.length hl
    rw [List.length_append, length_sflp hpq, length_flp hpq] at h1
    have h2 : u.length = sufSeqElemStart Y k - i :=
      length_wordSlice_of_le Y.flatten (sufSeqElemStart_le_flatten Y k)
    have hzz : z'.length = (Y.take (k - 1)).flatten.length := hz_len; omega
  change wordSlice (z' ++ sflp p q (Y[k - 1]'hj1) ++ sflp p q Y[k]) i
    (i + (pickPair p q bt).length) = pickPair p q (!bt)
  rw [← hl]
  have hslice_take := isSliceAt_of_eq_append (Ω := z' ++ l ++ flp p q u ++ sflp p q Y[k])
    (a := z' ++ l) (w := flp p q u ++ (sflp p q Y[k]).take c.length)
    (c := (sflp p q Y[k]).drop c.length) (by simp only [List.append_assoc, List.take_append_drop])
  rw [List.length_append, hl_len, hsflp_c, ← hflp_t, ht'_len] at hslice_take
  simpa [List.append_assoc] using hslice_take.2.2

private lemma sufSeq_swap_mp {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) (i : ℕ) (bt : Bool)
    (hs : IsSliceAt Y.flatten (pickPair p q bt) i (i + (pickPair p q bt).length)) :
    IsSliceAt (flipSufSeq p q Y).flatten (pickPair p q (!bt)) i
      (i + (pickPair p q (!bt)).length) := by
  have hpq : p.length = q.length := hY.1
  have ht : InPair p q (pickPair p q bt) := inPair_pickPair p q bt
  have ht_len : (pickPair p q bt).length = p.length := ht.length_eq hpq
  have ht'_len : (pickPair p q (!bt)).length = (pickPair p q bt).length :=
    (length_pickPair hpq (!bt)).trans ht_len.symm
  by_cases hi0 : i = 0
  · subst hi0
    have h0_lt : 0 < Y.length := hY.pos_length
    have hy0_eq : Y[0] = pickPair p q bt := by
      have hsl0 := (isSliceAt_sufSeqElem Y h0_lt).2.2
      rw [sufSeqElemStart_zero, sufSeqElemEnd_eq_add h0_lt, sufSeqElemStart_zero,
        (hY.head_inPair h0_lt).length_eq hpq, Nat.zero_add, ← ht_len] at hsl0
      have hs0 := hs.2.2; rw [Nat.zero_add] at hs0; exact hsl0.symm.trans hs0
    have hfs_0 : (flipSufSeq p q Y)[0]'(by rwa [length_flipSufSeq]) = pickPair p q (!bt) := by
      simp only [flipSufSeq_def, List.getElem_map, hy0_eq]; cases bt <;> simp [hpq]
    have hslice_0 := isSliceAt_sufSeqElem (flipSufSeq p q Y) (by rwa [length_flipSufSeq])
    rw [sufSeqElemStart_zero, sufSeqElemEnd_eq_add (by rwa [length_flipSufSeq]),
      sufSeqElemStart_zero, Nat.zero_add, hfs_0] at hslice_0
    simpa using hslice_0
  · obtain ⟨k, hk0, hk, hov⟩ := exists_sufSeq_overlap hY ht (Nat.pos_of_ne_zero hi0) hs
    have hov' := hov; rw [sliceOverlap_iff] at hov'; rcases hov' with ⟨hik, hki, hi_end⟩
    obtain ⟨hfxk_eq, _, _, hxk_slice, hxk_in⟩ := hY.tInsideYcc_overlap hc ht hs hk0 hk hov
    rw [sliceInside_iff] at hxk_in
    let c := wordSlice Y.flatten (sufSeqElemStart Y k) (i + (pickPair p q bt).length)
    have hc_pre_yk : c <+: Y[k] := by
      have hyk := (isSliceAt_sufSeqElem Y hk).2.2; rw [sufSeqElemEnd_eq_add hk] at hyk hi_end
      have hsp := wordSlice_append_split Y.flatten hki.le hi_end; rw [hyk] at hsp
      exact ⟨wordSlice Y.flatten (i + (pickPair p q bt).length)
        (sufSeqElemStart Y k + Y[k].length), hsp⟩
    have htake_k1_flip : (flipSufSeq p q (Y.take (k + 1))).flatten =
        (flipSufSeq p q (Y.take (k - 1))).flatten ++ sflp p q (Y[k - 1]'(by omega)) ++
          sflp p q Y[k] := by
      have hk_flip : k < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
      have hk1_flip : k - 1 < (flipSufSeq p q Y).length := by rw [length_flipSufSeq]; omega
      have hk_sub : k - 1 + 1 = k := by omega
      rw [← flipSufSeq_take, take_flatten_succ hk_flip]
      conv_lhs => arg 1; arg 1; arg 1; rw [← hk_sub]
      rw [take_flatten_succ hk1_flip]; simp only [flipSufSeq_def, List.getElem_map, ← List.map_take]
    have hflp_k1_len : (flipSufSeq p q (Y.take (k + 1))).flatten.length =
        (Y.take (k + 1)).flatten.length := length_flatten_flipSufSeq hpq _
    have hsflp_c : (sflp p q Y[k]).take c.length = sflp p q c := by
      refine (sflp_prefix_eq_take_sflp hc hfxk_eq (hY.compWord_append_inPair hk) hc_pre_yk ?_).symm
      have hsp2 := wordSlice_append_split Y.flatten hxk_in.1
        (Nat.sub_le (sufSeqElemStart Y k) (compWord p q Y k).length)
      rw [hxk_slice.2.2] at hsp2
      have htc : wordSlice Y.flatten i (sufSeqElemStart Y k) ++ c = pickPair p q bt := by
        rw [← hs.2.2]; exact wordSlice_append_split Y.flatten hik hki.le
      rw [← hsp2, List.append_assoc] at htc
      cases bt <;> [exact Or.inl ⟨_, htc⟩; exact Or.inr ⟨_, htc⟩]
    have hflip_sub : IsSliceAt (flipSufSeq p q (Y.take (k + 1))).flatten (pickPair p q (!bt))
        i (i + (pickPair p q (!bt)).length) := by
      refine ⟨Nat.le_add_right _ _,
        by rw [hflp_k1_len, ht'_len, ← sufSeqElemEnd_def]; exact hi_end, ?_⟩
      rw [htake_k1_flip]
      by_cases hcase : i < (Y.take (k - 1)).flatten.length
      · exact sufSeq_swap_mp_lt hc hY hs hk0 hk hov hcase hsflp_c
      · exact sufSeq_swap_mp_ge hc hY hs hk0 hk hov (Nat.le_of_not_lt hcase) hsflp_c
    have hsp_flip : (flipSufSeq p q (Y.take (k + 1))).flatten ++
        (flipSufSeq p q (Y.drop (k + 1))).flatten = (flipSufSeq p q Y).flatten := by
      rw [← List.flatten_append, ← flipSufSeq_append, List.take_append_drop]
    rw [← hsp_flip]; exact hflip_sub.of_append_left _

/-- Swap Lemma (`lem-swap`): for compatible `{p, q}` and any `{p, q}`-suffix sequence `Y`,
`Y.flatten` and `(flipSufSeq p q Y).flatten` are `{p, q}`-swaps of each other. -/
theorem IsSufSeq.swap {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) : IsPqSwap p q Y.flatten (flipSufSeq p q Y).flatten := by
  refine ⟨(length_flatten_flipSufSeq hY.1 Y).symm, fun i bt ↦ ?_⟩
  constructor
  · exact sufSeq_swap_mp hc hY i bt
  · intro hs
    have hY' := hY.flip hc; have hff := hY.flipSufSeq_flipSufSeq
    have hbb : (!(!bt)) = bt := by cases bt <;> rfl
    have hres := sufSeq_swap_mp hc hY' i (!bt) hs; rwa [hff, hbb] at hres

end SwapLemma

end Papers.arxiv_2610_31967
