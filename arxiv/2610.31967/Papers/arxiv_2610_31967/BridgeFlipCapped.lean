module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.Blocked
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Cappedness After Non-Dual Bridge-Flipping

This module proves Steps 1 and 2 of Lemma `lem-IsolatedAfterBridgeFlip` (`L5790–5888`) from
Section 6 of Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`):

- Non-extendability of `Y'` inside `Y'_C ++ mflp p q α β γ ++ Z'_C` for any tight capped-bridged
  pair `(Y, Z)` (`L5807–5823`).
- `capped_after_bridge_flip_nondual` (`L5828–5888`): when `(α, β, γ)` is a non-dual bridge,
  `Y'` and `Z'` remain capped inside `Y'_C ++ mflp p q α β γ ++ Z'_C`.

## Main declarations

- `Papers.arxiv_2610_31967.capped_after_bridge_flip_nondual`: non-dual case of
  `lem-IsolatedAfterBridgeFlip`.

## Source correspondence

- `lem-IsolatedAfterBridgeFlip` (Steps 1–2, `L5790–5888`) ->
  `Papers.arxiv_2610_31967.capped_after_bridge_flip_nondual`

## Formalization Notes

- As in `Blocked.lean`, `Y` and `Z` are required to be tight (`IsTightSufSeq p q Y`,
  `IsTightPreSeq p q Z`).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section BridgeFlipHelpers

variable {A : Type*}

private lemma wordSlice_mid_append3 (u v w : List A) :
    wordSlice (u ++ v ++ w) u.length (u.length + v.length) = v := by
  rw [List.append_assoc]
  have h1 := wordSlice_append_left u (v ++ w) 0 v.length
  rw [Nat.add_zero, wordSlice_append_right v w le_rfl, wordSlice_zero_left, List.take_length] at h1
  exact h1

private lemma wordSlice_left_append3 (u v w : List A) {i j : ℕ} (hj : j ≤ u.length) :
    wordSlice (u ++ v ++ w) i j = wordSlice u i j := by
  rw [List.append_assoc]; exact wordSlice_append_right u (v ++ w) hj

private lemma wordSlice_right_append3 (u v w : List A) (i j : ℕ) :
    wordSlice (u ++ v ++ w) (u.length + v.length + i) (u.length + v.length + j) =
      wordSlice w i j := by
  have h := wordSlice_append_left (u ++ v) w i j
  rwa [List.length_append] at h

private lemma isSliceAt_bridge_in_ambient {u m v α γ : List A}
    (ha : α <:+ u) (hg : γ <+: v) :
    IsSliceAt (u ++ m ++ v) (α ++ m ++ γ)
      (u.length - α.length) (u.length + m.length + γ.length) := by
  rcases ha with ⟨lu, hlu⟩
  rcases hg with ⟨rv, hrv⟩
  have hsp : u ++ m ++ v = lu ++ (α ++ m ++ γ) ++ rv := by
    rw [← hlu, ← hrv]; simp [List.append_assoc]
  have hsl := isSliceAt_of_eq_append hsp
  have hlu_len : lu.length = u.length - α.length := by
    have := congrArg List.length hlu; rw [List.length_append] at this; omega
  have hlen : (u.length - α.length) + (α ++ m ++ γ).length = u.length + m.length + γ.length := by
    have := congrArg List.length hlu; simp only [List.length_append] at this ⊢; omega
  rwa [hlu_len, hlen] at hsl

private lemma isSuffix_of_le_local {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  have hbl := hb.length_le
  rw [List.suffix_iff_eq_drop] at ha hb ⊢
  have hdr := congrArg (List.drop (b.length - a.length)) hb
  rw [List.drop_drop, show c.length - b.length + (b.length - a.length) =
      c.length - a.length by omega] at hdr
  exact ha.trans hdr.symm

private lemma isTightSufSeq_take {p q : List A} {S : List (List A)} {k : ℕ}
    (h : IsTightSufSeq p q S) (hk : 1 ≤ k) : IsTightSufSeq p q (S.take k) := by
  refine ⟨h.1.take hk, fun j hj hj0 i t ht hs ho ↦ ?_⟩
  have hj_lt_k : j < k := by rw [List.length_take] at hj; omega
  have hj_lt_S : j < S.length := by rw [List.length_take] at hj; omega
  rw [List.take_take, Nat.min_eq_left hj_lt_k.le, List.getElem_take] at hs ho
  exact h.2 j hj_lt_S hj0 i t ht hs ho

private lemma exists_sufSeqElem_of_lt_flatten' (S : List (List A)) {m : ℕ}
    (hm : m < S.flatten.length) :
    ∃ i : ℕ, ∃ _ : i < S.length, sufSeqElemStart S i ≤ m ∧ m < sufSeqElemEnd S i := by
  induction S generalizing m with
  | nil => simp at hm
  | cons w ws ih =>
    simp only [List.flatten_cons, List.length_append] at hm
    by_cases hmw : m < w.length
    · refine ⟨0, by simp, by simp, ?_⟩
      simpa [sufSeqElemEnd_eq_add (Y := w :: ws) (k := 0) (by simp)] using hmw
    · obtain ⟨i, hi, hs, he⟩ := ih (m := m - w.length) (by omega)
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_, ?_⟩
      · rw [sufSeqElemStart_def, List.take_succ_cons, List.flatten_cons, List.length_append]
        rw [sufSeqElemStart_def] at hs; omega
      · rw [sufSeqElemEnd_def, List.take_succ_cons, List.flatten_cons, List.length_append]
        rw [sufSeqElemEnd_def] at he; omega

private lemma exists_min_elem_past {S : List (List A)} {bS eS yLen : ℕ}
    (hS_ne : S ≠ []) (h_end : affixElemEnd bS S (S.length - 1) = eS) (hlt : yLen < eS) :
    ∃ k : ℕ, ∃ _ : k < S.length,
      yLen < affixElemEnd bS S k ∧
      ∀ i : ℕ, i < k → affixElemEnd bS S i ≤ yLen := by
  classical
  have hex : ∃ k : ℕ, k < S.length ∧ yLen < affixElemEnd bS S k :=
    ⟨S.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hS_ne) Nat.zero_lt_one, h_end ▸ hlt⟩
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_gt⟩ := Nat.find_spec hex
  refine ⟨k, hk_lt, hk_gt, fun i hi ↦ ?_⟩
  by_contra hnot
  exact Nat.find_min hex hi ⟨Nat.lt_trans hi hk_lt, Nat.lt_of_not_ge hnot⟩

private lemma flp_inPair_local {p q t : List A} (hpq : p.length = q.length) (ht : InPair p q t) :
    InPair p q (flp p q t) ∧ flp p q (flp p q t) = t := by
  obtain ⟨bt, rfl⟩ := inPair_iff_exists_pickPair.mp ht
  have hft : flp p q (pickPair p q bt) = pickPair p q (!bt) := by
    rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
      ← length_pickPair hpq (!bt), List.take_length]
  have hft2 : flp p q (pickPair p q (!bt)) = pickPair p q bt := by
    rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
      Bool.not_not, ← length_pickPair hpq bt, List.take_length]
  exact ⟨hft ▸ inPair_pickPair p q (!bt), by rw [hft, hft2]⟩

private lemma pflp_tripartition_left {p q α β γ : List A} (hpq : p.length = q.length)
    (htri : IsTripartition p q α β γ) :
    pflp p q (α ++ β) = flp p q α ++ mflp p q α β γ := by
  obtain ⟨bt, hbt⟩ := inPair_iff_exists_pickPair.mp htri.1
  have hab_pre : α ++ β <+: pickPair p q bt := ⟨γ, hbt⟩
  have hfl := pickPair_eq_pflp_mflp_sflp hpq hbt
  rw [← flp_def, ← htri.2.2.1.flp_eq_sflp] at hfl
  rw [pflp_of_isPrefix_pickPair hab_pre, hfl, List.length_append,
    List.take_left' (by simp [length_flp hpq, length_mflp hpq])]

private lemma sflp_tripartition_right {p q α β γ : List A} (hpq : p.length = q.length)
    (htri : IsTripartition p q α β γ) :
    sflp p q (β ++ γ) = mflp p q α β γ ++ flp p q γ := by
  obtain ⟨bt, hbt⟩ := inPair_iff_exists_pickPair.mp htri.1
  have hbg_suf : β ++ γ <:+ pickPair p q bt := ⟨α, by simpa [List.append_assoc] using hbt⟩
  have hfl := pickPair_eq_pflp_mflp_sflp hpq hbt
  rw [← flp_def, ← htri.2.2.1.flp_eq_sflp] at hfl
  have hsub : p.length - (β ++ γ).length = (flp p q α).length := by
    have := congrArg List.length hbt
    rw [length_pickPair hpq, List.length_append, List.length_append] at this
    rw [List.length_append, length_flp hpq]; omega
  rw [sflp_of_isSuffix_pickPair hbg_suf, length_pickPair hpq, hfl, hsub, List.append_assoc,
    List.drop_left]

/-- Tightness contradiction when `S[k]` (`1 ≤ k`) starts at `sufSeqElemStart Y m` (`1 ≤ m`) and
ends strictly after `Y.flatten.length`. -/
private lemma false_of_elem_start_eq_sufSeqElemStart {p q Ω' : List A} {Y S : List (List A)}
    {bS eS k m : ℕ} (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y)
    (hY'_sl : IsSliceAt Ω' (flipSufSeq p q Y).flatten 0 Y.flatten.length)
    (hSt : IsTightSufSeq p q S) (hS_sl : IsSliceAt Ω' S.flatten bS eS)
    (hk_pos : 1 ≤ k) (hk : k < S.length) (hm : m < Y.length)
    (hk_end_gt : Y.flatten.length < affixElemEnd bS S k)
    (hsm_eq : sufSeqElemStart Y m = affixElemStart bS S k) : False := by
  have hpq : p.length = q.length := hc.length_eq
  set yLen := Y.flatten.length
  set bSk := affixElemStart bS S k
  have hbSk_lt : bSk < yLen := by
    have h1 := sufSeqElemEnd_le_flatten Y m
    have h2 := List.length_pos_of_ne_nil (hYt.1.get_ne_nil hm)
    rw [sufSeqElemEnd_eq_add hm, hsm_eq] at h1
    dsimp only [yLen]; omega
  have hSk_take_sl : IsSliceAt Ω' (S.take k).flatten bS bSk := by
    refine ⟨by dsimp only [bSk]; rw [affixElemStart_def]; exact Nat.le_add_right _ _,
      hbSk_lt.le.trans hY'_sl.2.1, ?_⟩
    have hsp : (S.take k).flatten ++ (S.drop k).flatten = S.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := eS)
      (i := 0) (j := (S.take k).flatten.length)
      (by rw [hS_sl.end_eq, ← hsp, List.length_append]; omega)
    rw [hS_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
    simpa [bSk, affixElemStart_def, sufSeqElemStart_def] using hw.symm
  have hbSk_pos : p.length ≤ (S.take k).flatten.length := by
    have h0_lt : 0 < S.length := hSt.1.pos_length
    have hs0_len : S[0].length = p.length := (hSt.1.head_inPair h0_lt).length_eq hpq
    have hsp := List.take_append_drop 1 (S.take k)
    have h1 : (S.take k).take 1 = [S[0]] := by
      rcases S with _ | ⟨x, xs⟩
      · simp at h0_lt
      · cases k with | zero => omega | succ _ => simp
    have hf := congrArg List.flatten hsp
    rw [List.flatten_append, h1, List.flatten_singleton] at hf
    have hlen := congrArg List.length hf; rw [List.length_append, hs0_len] at hlen; omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_z : m = 0 := by omega
    rw [hm_z, sufSeqElemStart_zero] at hsm_eq
    have := hSk_take_sl.length_eq
    have := List.length_pos_of_ne_nil hYt.1.p_ne_nil
    omega
  have hYm_sl : IsSliceAt Ω' (flipSufSeq p q (Y.take m)).flatten 0 bSk := by
    refine ⟨Nat.zero_le _, hbSk_lt.le.trans hY'_sl.2.1, ?_⟩
    have hw := wordSlice_wordSlice (w := Ω') (a := 0) (b := yLen) (i := 0) (j := bSk) (by omega)
    rw [Nat.zero_add, Nat.zero_add, hY'_sl.2.2, wordSlice_zero_left] at hw
    have hsp : (flipSufSeq p q (Y.take m)).flatten ++
        (flipSufSeq p q (Y.drop m)).flatten = (flipSufSeq p q Y).flatten := by
      rw [← List.flatten_append, ← flipSufSeq_append, List.take_append_drop]
    have hlen_m : (flipSufSeq p q (Y.take m)).flatten.length = bSk := by
      rw [length_flatten_flipSufSeq hpq, ← sufSeqElemStart_def, hsm_eq]
    rw [← hsp, List.take_left' hlen_m] at hw
    exact hw.symm
  have hco := (sufSeqs_coflip hc ⟨(hYt.1.take hm_pos).flip hc, hYm_sl⟩
    ⟨hSt.1.take hk_pos, hSk_take_sl⟩).1
  rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_false,
    (hYt.1.take hm_pos).flipSufSeq_flipSufSeq, slicesCoflip_iff,
    Nat.max_eq_right (Nat.zero_le bS), Nat.min_self, Nat.sub_zero, Nat.sub_zero,
    Nat.sub_self, wordSlice_zero_left] at hco
  have hlen_fSk : (flipSufSeq p q (S.take k)).flatten.length = bSk - bS := by
    rw [length_flatten_flipSufSeq hpq, hSk_take_sl.length_eq]
  rw [List.take_of_length_le hlen_fSk.le] at hco
  have hfSk_suf_Ym : (flipSufSeq p q (S.take k)).flatten <:+ (Y.take m).flatten := by
    have hlen_Ym : (Y.take m).flatten.length = bSk := by rw [← sufSeqElemStart_def, hsm_eq]
    rw [← hco, ← hlen_Ym, wordSlice_length_right]; exact List.drop_suffix _ _
  have hm_f : m < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
  have hext_m := (hYt.1.flip hc).get_suffix_inPair hm_pos hm_f
  have hget_f : (flipSufSeq p q Y)[m] = sflp p q Y[m] := by simp [flipSufSeq_def]
  have htk_f : (flipSufSeq p q ((flipSufSeq p q Y).take m)).flatten = (Y.take m).flatten := by
    rw [← flipSufSeq_take, hYt.1.flipSufSeq_flipSufSeq]
  rw [htk_f, hget_f] at hext_m
  obtain ⟨tm, htm_in, htm_suf⟩ :
      ∃ tm, InPair p q tm ∧ tm <:+ (Y.take m).flatten ++ sflp p q Y[m] := by
    rcases hext_m with hp | hq <;> [exact ⟨p, Or.inl rfl, hp⟩; exact ⟨q, Or.inr rfl, hq⟩]
  have htm_len : tm.length = p.length := htm_in.length_eq hpq
  have hsym_len : (sflp p q Y[m]).length = Y[m].length := length_sflp hpq
  have hym_pos : 0 < Y[m].length := List.length_pos_of_ne_nil (hYt.1.get_ne_nil hm)
  have hym_lt_p : Y[m].length < p.length := hYt.1.get_lt_length hm_pos hm
  have htm_suf_Sk : tm <:+ (flipSufSeq p q (S.take k)).flatten ++ sflp p q Y[m] := by
    refine isSuffix_of_le_local htm_suf ?_ ?_
    · rcases hfSk_suf_Ym with ⟨l, hl⟩
      exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[m]) hl⟩
    · rw [List.length_append, length_flatten_flipSufSeq hpq, hsym_len, htm_len]; omega
  have hsym_pre_Sk : sflp p q Y[m] <+: S[k] := by
    have hs_ym : IsSliceAt Ω' (sflp p q Y[m]) bSk (sufSeqElemEnd Y m) := by
      have hs := isSliceAt_affixElem hY'_sl hm_f
      rwa [affixElemStart_def, Nat.zero_add, sufSeqElemStart_flipSufSeq hpq, hsm_eq,
        affixElemEnd_def, Nat.zero_add, sufSeqElemEnd_flipSufSeq hpq, hget_f] at hs
    have hs_sk := isSliceAt_affixElem hS_sl hk
    have hbm_lt : bSk < sufSeqElemEnd Y m := by rw [sufSeqElemEnd_eq_add hm, hsm_eq]; omega
    have hsp := wordSlice_append_split Ω' hbm_lt.le
      ((sufSeqElemEnd_le_flatten Y m).trans hk_end_gt.le)
    rw [hs_ym.2.2, hs_sk.2.2] at hsp
    exact ⟨_, hsp⟩
  have hym_lt_sk : Y[m].length < S[k].length := by
    have he_ym : sufSeqElemEnd Y m ≤ yLen := sufSeqElemEnd_le_flatten Y m
    rw [sufSeqElemEnd_eq_add hm, hsm_eq] at he_ym
    rw [affixElemEnd_eq_add hk] at hk_end_gt; omega
  rcases htm_suf_Sk with ⟨l1, hl1⟩
  rcases hsym_pre_Sk with ⟨r1, hr1⟩
  set fSk := (flipSufSeq p q (S.take k)).flatten
  have hfSk_len_ge : p.length ≤ fSk.length := by
    dsimp only [fSk]; rwa [length_flatten_flipSufSeq hpq]
  have hsp_wk : fSk ++ S[k] = l1 ++ tm ++ r1 := by
    rw [← hr1, ← List.append_assoc, ← hl1, List.append_assoc]
  have hsl_tm := isSliceAt_of_eq_append hsp_wk
  have hl1_len : l1.length = fSk.length + Y[m].length - p.length := by
    have := congrArg List.length hl1
    rw [List.length_append, List.length_append, htm_len, hsym_len] at this; omega
  dsimp only [fSk] at hl1_len hfSk_len_ge
  exact hSt.2 k hk hk_pos l1.length tm htm_in hsl_tm
    ⟨by rw [hl1_len]; omega, by rw [hl1_len]; omega,
      by rw [List.length_append, hl1_len]; omega⟩

/-- Step 1 of `lem-IsolatedAfterBridgeFlip` (`L5807–5823`): if `(Y, Z)` is tight and
capped-bridged inside `Y_C ++ β ++ Z_C` with bridge `(α, β, γ)`, then `Y'` is not extendable
inside `Y'_C ++ mflp p q α β γ ++ Z'_C`. -/
private lemma not_extendable_flip_mflp {p q α β γ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ) :
    let W_m := (flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten
    ¬ IsExtendableSufSeq p q W_m (flipSufSeq p q Y) 0 (flipSufSeq p q Y).flatten.length := by
  dsimp only
  rintro ⟨_, w, e', hw_sl, hY'w⟩
  have hpq : p.length = q.length := hc.length_eq
  have hbr := hcb.2.2.2.2
  have htri := hbr.2.2.1
  set mb := mflp p q α β γ
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω := Y.flatten ++ β ++ Z.flatten
  set W_m := Y' ++ mb ++ Z'
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hz_len : Z'.length = Z.flatten.length := length_flatten_flipPreSeq hpq Z
  have hm_len : mb.length = β.length := length_mflp hpq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have ha_pos : 0 < α.length := List.length_pos_of_ne_nil htri.alpha_ne_nil
  have hg_pos : 0 < γ.length := List.length_pos_of_ne_nil htri.gamma_ne_nil
  have hidx_w : (flipSufSeq p q Y).length < (flipSufSeq p q Y ++ [w]).length := by simp
  have hpos_fY : 1 ≤ (flipSufSeq p q Y).length := by rw [length_flipSufSeq]; exact hYt.1.pos_length
  have hw_ne : w ≠ [] := by simpa using hY'w.get_ne_nil hidx_w
  have hw_lt : w.length < p.length := by simpa using hY'w.get_lt_length hpos_fY hidx_w
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
  have hext_Y : p <:+ Y.flatten ++ w ∨ q <:+ Y.flatten ++ w := by
    have h := hY'w.get_suffix_inPair hpos_fY hidx_w
    have htk : (flipSufSeq p q Y ++ [w]).take (flipSufSeq p q Y).length = flipSufSeq p q Y :=
      List.take_left
    have hget : (flipSufSeq p q Y ++ [w])[(flipSufSeq p q Y).length] = w := by simp
    rwa [htk, hYt.1.flipSufSeq_flipSufSeq, hget] at h
  obtain ⟨t, ht_in, ht_suf⟩ : ∃ t, InPair p q t ∧ t <:+ Y.flatten ++ w := by
    rcases hext_Y with hp | hq <;> [exact ⟨p, Or.inl rfl, hp⟩; exact ⟨q, Or.inr rfl, hq⟩]
  have ht_len : t.length = p.length := ht_in.length_eq hpq
  have hy_ge_p : p.length ≤ Y.flatten.length := by
    have h0 := hYt.1.pos_length
    have hy0_len := (hYt.1.head_inPair h0).length_eq hpq
    rcases Y with _ | ⟨y0, ys⟩
    · simp at h0
    · simp at hy0_len ⊢; omega
  set U := Y.flatten ++ mb ++ Z'
  have hw_len_eq : e' = Y.flatten.length + w.length := by
    have := hw_sl.length_eq; omega
  have he'_le_U : e' ≤ U.length := by
    have := hw_sl.2.1; dsimp only [W_m] at this; dsimp only [U]
    rw [List.length_append, List.length_append, hy_len] at this
    rw [List.length_append, List.length_append]; exact this
  have hw_sl_U : IsSliceAt U w Y.flatten.length e' := by
    refine ⟨by omega, he'_le_U, ?_⟩
    have h1 : wordSlice W_m Y'.length e' = wordSlice (mb ++ Z') 0 (e' - Y'.length) := by
      dsimp only [W_m]; rw [List.append_assoc]
      have ha := wordSlice_append_left Y' (mb ++ Z') 0 (e' - Y'.length)
      rwa [Nat.add_zero, show Y'.length + (e' - Y'.length) = e' by omega] at ha
    have h2 : wordSlice U Y.flatten.length e' = wordSlice (mb ++ Z') 0 (e' - Y'.length) := by
      dsimp only [U]; rw [List.append_assoc]
      have ha := wordSlice_append_left Y.flatten (mb ++ Z') 0 (e' - Y'.length)
      rwa [Nat.add_zero, show Y.flatten.length + (e' - Y'.length) = e' by omega] at ha
    exact h2.trans (h1.symm.trans hw_sl.2.2)
  let bt := e' - p.length
  have ht_sl_U : IsSliceAt U t bt e' := by
    have hYW_pre : Y.flatten ++ w <+: U := by
      have hsp := wordSlice_append_split U (Nat.zero_le Y.flatten.length)
        (by omega : Y.flatten.length ≤ e')
      have hY_U : wordSlice U 0 Y.flatten.length = Y.flatten := by
        dsimp only [U]; rw [List.append_assoc, wordSlice_append_right _ _ le_rfl,
          wordSlice_zero_left, List.take_length]
      rw [hY_U, hw_sl_U.2.2, wordSlice_zero_left] at hsp
      exact ⟨U.drop e', by rw [hsp, List.take_append_drop]⟩
    rcases ht_suf with ⟨l, hl⟩
    rcases hYW_pre with ⟨r, hr⟩
    have hsp : U = l ++ t ++ r := by simp [← hr, ← hl, List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hl_len : l.length = bt := by
      have := congrArg List.length hl; rw [List.length_append, List.length_append, ht_len] at this
      omega
    rwa [hl_len, show bt + t.length = e' by omega] at hsl
  have hY_U : IsSufSeqAt p q U Y 0 Y.flatten.length := by
    refine ⟨hYt.1, Nat.zero_le _, by simp [U], ?_⟩
    dsimp only [U]; rw [List.append_assoc, wordSlice_append_right _ _ le_rfl, wordSlice_zero_left,
      List.take_length]
  have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ht_suf_U : IsSufSeqAt p q U [t] bt e' :=
    ⟨isSufSeq_singleton hpq ht_in ht_ne, by rw [List.flatten_singleton]; exact ht_sl_U⟩
  have ht_pre_U : IsPreSeqAt p q U [t] bt e' :=
    ⟨isPreSeq_singleton hpq ht_in ht_ne, by rw [List.flatten_singleton]; exact ht_sl_U⟩
  let P := (flp p q α ++ mb) :: flipPreSeq p q Z
  have hftri := htri.flip hpq
  have hft_in : InPair p q (flp p q α ++ mb ++ flp p q γ) := hftri.1
  have hP_pre : IsPreSeq p q P := by
    refine (hZt.1.flip hc).snoc_left
      (List.ne_nil_of_length_pos (by simp [length_flp hpq]; omega))
      (by simp [length_flp hpq, hm_len]; omega) ?_ ?_
    · rcases hft_in with hp | hq <;>
        [exact Or.inl ⟨flp p q γ, hp⟩; exact Or.inr ⟨flp p q γ, hq⟩]
    · rw [hZt.1.flipPreSeq_flipPreSeq]
      rcases hbr.2.2.2.2 with ⟨rZ, hrZ⟩
      have hpre : flp p q α ++ mb ++ flp p q γ <+: (flp p q α ++ mb) ++ Z.flatten :=
        ⟨rZ, by rw [← hrZ]; simp [List.append_assoc]⟩
      rcases hft_in with hp | hq
      · left; (conv_lhs => rw [← hp]); exact hpre
      · right; (conv_lhs => rw [← hq]); exact hpre
  have ha_le_Y : α.length ≤ Y.flatten.length := by
    have := hbr.2.2.2.1.length_le; rwa [length_flp hpq] at this
  have hP_sl_U : IsSliceAt U P.flatten (Y.flatten.length - α.length) U.length := by
    rcases hbr.2.2.2.1 with ⟨lY, hlY⟩
    have hsp : U = lY ++ P.flatten ++ [] := by
      dsimp only [U, P, Z']; rw [← hlY]; simp [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hlY_len : lY.length = Y.flatten.length - α.length := by
      have := congrArg List.length hlY; rw [List.length_append, length_flp hpq] at this; omega
    have hend_U : (Y.flatten.length - α.length) + P.flatten.length = U.length := by
      dsimp only [U, P, Z']
      simp only [List.flatten_cons, List.length_append, length_flp hpq]; omega
    rwa [hlY_len, hend_U] at hsl
  have hP_U : IsPreSeqAt p q U P (Y.flatten.length - α.length) U.length := ⟨hP_pre, hP_sl_U⟩
  have hco1 := (sufSeqs_coflip hc hY_U ht_suf_U).1
  have hco2 := (preSeqs_coflip hc ht_pre_U hP_U).1
  have htwo_t := hc.isTwoWayBorder (inPair_isAnyBorder ht_in)
  have hf1 : (flipAffixSeq p q false [t]).flatten = flp p q t := by
    simp [flipSufSeq_def, ← htwo_t.flp_eq_sflp]
  have hf2 : (flipAffixSeq p q true [t]).flatten = flp p q t := by
    simp [flipPreSeq_def, flp_def]
  have hfP : (flipAffixSeq p q true P).flatten = (α ++ β) ++ Z.flatten := by
    dsimp only [P]
    rw [flipAffixSeq_true, flipPreSeq_cons, hZt.1.flipPreSeq_flipPreSeq, List.flatten_cons,
      pflp_tripartition_left hpq hftri, htri.2.1.flp_flp hpq, htri.mflp_flip hpq]
  have hsub1 := hco1.eq_on_subinterval (b := bt) (e := Y.flatten.length)
    ⟨Nat.zero_le _, le_rfl⟩ (by omega) ⟨le_rfl, by omega⟩
  rw [flipAffixSeq_false, hf1, Nat.sub_zero, Nat.sub_zero, Nat.sub_self] at hsub1
  have hsub2 := hco2.eq_on_subinterval (b := Y.flatten.length) (e := e')
    ⟨by omega, by omega⟩ (by omega) ⟨le_rfl, he'_le_U⟩
  rw [hf2, hfP] at hsub2
  let u₀ := wordSlice (flp p q t) 0 (Y.flatten.length - bt)
  let w₀ := wordSlice (flp p q t) (Y.flatten.length - bt) (e' - bt)
  have hft_len : (flp p q t).length = e' - bt := by rw [length_flp hpq, ht_len]; omega
  have huw₀ : u₀ ++ w₀ = flp p q t := by
    have hsp := wordSlice_append_split (flp p q t) (Nat.zero_le (Y.flatten.length - bt))
      (by omega : Y.flatten.length - bt ≤ e' - bt)
    have hfull : wordSlice (flp p q t) 0 (e' - bt) = flp p q t := by
      rw [← hft_len, wordSlice_zero_left, List.take_length]
    rwa [hfull] at hsp
  have hu₀_suf : u₀ <:+ Y' := by
    dsimp only [u₀, Y']
    rw [← hsub1, ← length_flatten_flipSufSeq hpq Y, wordSlice_length_right]
    exact List.drop_suffix _ _
  have hw₀_eq : w₀ = wordSlice (β ++ Z.flatten) 0 w.length := by
    dsimp only [w₀]; rw [hsub2]
    have ha := wordSlice_append_left (α ++ β) Z.flatten
    have h1 : (α ++ β) ++ Z.flatten = α ++ (β ++ Z.flatten) := List.append_assoc _ _ _
    rw [h1]
    have hb := wordSlice_append_left α (β ++ Z.flatten) 0 w.length
    rw [Nat.add_zero] at hb
    convert hb using 2 <;> omega
  obtain ⟨hft_mem, _⟩ := flp_inPair_local hpq ht_in
  have hw₀_len : w₀.length = w.length := by
    dsimp only [w₀]; rw [length_wordSlice_of_le _ (by omega)]; omega
  have hw₀_suf_pq : w₀ <:+ p ∨ w₀ <:+ q := by
    rcases hft_mem with hp | hq <;>
      [exact Or.inl ⟨u₀, huw₀.trans hp⟩; exact Or.inr ⟨u₀, huw₀.trans hq⟩]
  have hYw₀ : IsSufSeq p q (Y ++ [w₀]) := by
    refine hYt.1.snoc (List.ne_nil_of_length_pos (by omega)) (by omega) hw₀_suf_pq ?_
    rcases hu₀_suf with ⟨l, hl⟩
    have hts : flp p q t <:+ Y' ++ w₀ := ⟨l, by rw [← huw₀, ← hl, List.append_assoc]⟩
    rcases hft_mem with hp | hq
    · left; (conv_lhs => rw [← hp]); exact hts
    · right; (conv_lhs => rw [← hq]); exact hts
  have hw₀_sl_Ω : IsSliceAt Ω w₀ Y.flatten.length e' := by
    refine ⟨by omega, by
        dsimp only [U] at he'_le_U; dsimp only [Ω]
        rw [List.length_append, List.length_append, hm_len, hz_len] at he'_le_U
        rw [List.length_append, List.length_append]; exact he'_le_U, ?_⟩
    dsimp only [Ω]; rw [List.append_assoc]
    have ha := wordSlice_append_left Y.flatten (β ++ Z.flatten) 0 w.length
    rw [Nat.add_zero, show Y.flatten.length + w.length = e' from hw_len_eq.symm] at ha
    exact ha.trans hw₀_eq.symm
  exact hcb.1.not_extendable hYt ⟨hcb.1.1, w₀, e', hw₀_sl_Ω, hYw₀⟩

end BridgeFlipHelpers

section NonDualBridgeFlip

variable {A : Type*}

private lemma nondual_no_short_tightSufSeq {p q α β γ : List A} {Y Z S : List (List A)}
    {bS eS : ℕ} (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hSt : IsTightSufSeq p q S)
    (hS_sl : IsSliceAt ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten)
      S.flatten bS eS)
    (hbS_lt : bS < Y.flatten.length) (heS_gt : Y.flatten.length < eS)
    (heS_le : eS ≤ Y.flatten.length + β.length) : False := by
  have hpq : p.length = q.length := hc.length_eq
  have hbn : β ≠ [] := hcb.beta_ne_nil
  have hbr := hcb.2.2.2.2
  have htri := hbr.2.2.1
  set mb := mflp p q α β γ
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω := Y.flatten ++ β ++ Z.flatten
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hm_len : mb.length = β.length := length_mflp hpq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have ha_pos : 0 < α.length := List.length_pos_of_ne_nil htri.alpha_ne_nil
  have hftri := htri.flip hpq
  let Q := flipSufSeq p q Y ++ [mb ++ flp p q γ]
  have hQ_suf : IsSufSeq p q Q := by
    refine (hYt.1.flip hc).snoc
      (List.ne_nil_of_length_pos (by
        have := List.length_pos_of_ne_nil hbn; simp [hm_len]; omega))
      (by simp [hm_len, length_flp hpq]; omega) ?_ ?_
    · have hs : mb ++ flp p q γ <:+ flp p q α ++ mb ++ flp p q γ :=
        ⟨flp p q α, by simp [List.append_assoc]⟩
      rcases hftri.1 with hp | hq
      · left; (conv_rhs => rw [← hp]); exact hs
      · right; (conv_rhs => rw [← hq]); exact hs
    · rw [hYt.1.flipSufSeq_flipSufSeq]
      rcases hbr.2.2.2.1 with ⟨lY, hlY⟩
      have hs : flp p q α ++ mb ++ flp p q γ <:+ Y.flatten ++ (mb ++ flp p q γ) :=
        ⟨lY, by rw [← hlY]; simp [List.append_assoc]⟩
      rcases hftri.1 with hp | hq
      · left; (conv_lhs => rw [← hp]); exact hs
      · right; (conv_lhs => rw [← hq]); exact hs
  set V := Y' ++ mb ++ flp p q γ
  have hQ_flat : Q.flatten = V := by simp [Q, V, Y', List.append_assoc]
  have hQ_V : IsSufSeqAt p q V Q 0 V.length :=
    ⟨hQ_suf, Nat.zero_le _, le_rfl, by rw [hQ_flat, wordSlice_zero_left, List.take_length]⟩
  have hS_V : IsSufSeqAt p q V S bS eS := by
    refine ⟨hSt.1, hS_sl.1,
      by dsimp only [V]; rw [List.length_append, List.length_append, hy_len, hm_len]; omega, ?_⟩
    have h1 := wordSlice_append_right (Y' ++ mb) Z'
      (i := bS) (j := eS) (by rw [List.length_append, hy_len, hm_len]; exact heS_le)
    have h2 := wordSlice_append_right (Y' ++ mb) (flp p q γ)
      (i := bS) (j := eS) (by rw [List.length_append, hy_len, hm_len]; exact heS_le)
    exact h2.trans (h1.symm.trans hS_sl.2.2)
  have hco := (sufSeqs_coflip hc hQ_V hS_V).1
  have hfQ : (flipAffixSeq p q false Q).flatten = Y.flatten ++ β ++ γ := by
    dsimp only [Q]
    rw [flipAffixSeq_false, flipSufSeq_append, hYt.1.flipSufSeq_flipSufSeq, List.flatten_append,
      flipSufSeq_cons, flipSufSeq_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      sflp_tripartition_right hpq hftri, htri.mflp_flip hpq, htri.2.2.1.flp_flp hpq,
      List.append_assoc]
  have hsub := hco.eq_on_subinterval (b := bS) (e := eS)
    ⟨Nat.zero_le _, le_rfl⟩ hS_sl.1 ⟨hS_V.2.2.1, le_rfl⟩
  rw [hfQ, flipAffixSeq_false, Nat.sub_zero, Nat.sub_self, wordSlice_zero_left] at hsub
  have hlen_fS : (flipSufSeq p q S).flatten.length = eS - bS := by
    rw [length_flatten_flipSufSeq hpq, hS_sl.length_eq]
  rw [List.take_of_length_le hlen_fS.le] at hsub
  have hfS_Ω : IsSliceAt Ω (flipSufSeq p q S).flatten bS eS := by
    refine ⟨hS_sl.1,
      by dsimp only [Ω]; rw [List.length_append, List.length_append]; omega, ?_⟩
    have h1 := wordSlice_append_right (Y.flatten ++ β) Z.flatten
      (i := bS) (j := eS) (by rw [List.length_append]; exact heS_le)
    have h2 := wordSlice_append_right (Y.flatten ++ β) γ
      (i := bS) (j := eS) (by rw [List.length_append]; exact heS_le)
    exact h1.trans (h2.symm.trans hsub)
  have hfS_tight : IsTightAffixSeqAt p q Ω false (flipSufSeq p q S) bS eS :=
    ⟨(isTightAffixSeq_false _ _ _).mpr (hSt.flip hc), hfS_Ω⟩
  have hle := hcb.1.2 false (flipSufSeq p q S) bS eS hfS_tight
    (by rw [sliceIntersect_iff]; omega)
  omega

private lemma nondual_no_tightSufSeq_past {p q α β γ : List A} {Y Z S : List (List A)}
    {bS eS : ℕ} (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hnot_dual : ¬ IsDualBridge p q Y Z α β γ)
    (hSt : IsTightSufSeq p q S)
    (hS_sl : IsSliceAt ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten)
      S.flatten bS eS)
    (hinter : SliceIntersect 0 Y.flatten.length bS eS) :
    eS ≤ Y.flatten.length := by
  by_contra h_gt
  have hpq : p.length = q.length := hc.length_eq
  have hbn : β ≠ [] := hcb.beta_ne_nil
  set mb := mflp p q α β γ
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω' := Y' ++ mb ++ Z'
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hm_len : mb.length = β.length := length_mflp hpq
  have hy_gt : Y.flatten.length < eS := Nat.lt_of_not_ge h_gt
  rw [sliceIntersect_iff] at hinter
  have hbS_lt : bS < Y.flatten.length := by omega
  have hY'_sl : IsSliceAt Ω' Y' 0 Y.flatten.length := by
    refine ⟨Nat.zero_le _, by simp [Ω', hy_len], ?_⟩
    rw [wordSlice_left_append3 Y' mb Z' (by omega), ← hy_len, wordSlice_zero_left,
      List.take_length]
  have hS_last_end : affixElemEnd bS S (S.length - 1) = eS := by
    rw [affixElemEnd_def, sufSeqElemEnd_def,
      show S.length - 1 + 1 = S.length by have := hSt.1.pos_length; omega, List.take_length]
    exact hS_sl.end_eq.symm
  obtain ⟨k, hk, hk_end_gt, hk_min⟩ := exists_min_elem_past hSt.1.ne_nil hS_last_end hy_gt
  have hSk1_sl : IsSliceAt Ω' (S.take (k + 1)).flatten bS (affixElemEnd bS S k) := by
    refine ⟨by rw [affixElemEnd_def]; omega, (affixElemEnd_le hS_sl k).trans hS_sl.2.1, ?_⟩
    have hsp : (S.take (k + 1)).flatten ++ (S.drop (k + 1)).flatten = S.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := eS)
      (i := 0) (j := (S.take (k + 1)).flatten.length)
      (by rw [hS_sl.end_eq, ← hsp, List.length_append]; omega)
    rw [hS_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
    simpa [affixElemEnd_def, sufSeqElemEnd_def] using hw.symm
  have hk_end_gt_mb : Y.flatten.length + β.length < affixElemEnd bS S k := by
    by_contra hle_mb
    exact nondual_no_short_tightSufSeq hc hYt hcb (isTightSufSeq_take hSt (by omega))
      hSk1_sl hbS_lt hk_end_gt (Nat.le_of_not_gt hle_mb)
  by_cases hk0 : k = 0
  · subst hk0
    have hs0_in : InPair p q S[0] := hSt.1.head_inPair hk
    have hs0_sl : IsSliceAt Ω' S[0] bS (bS + S[0].length) := by
      simpa [affixElemStart_zero, affixElemEnd_eq_add hk] using isSliceAt_affixElem hS_sl hk
    rw [affixElemEnd_eq_add hk, affixElemStart_zero] at hk_end_gt_mb
    exact hnot_dual ((dual_bridge_iff hc hcb.2.2.2.2 hbn).mp ⟨bS, S[0], hs0_in, hs0_sl,
      by dsimp only [Y', Z', mb, Ω'] at *; rw [sliceIntersect_iff]; omega,
      by
        have := hs0_sl.2.1
        dsimp only [Y', Z', mb, Ω'] at *; rw [sliceIntersect_iff]; omega⟩)
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hbSk_le : affixElemStart bS S k ≤ Y.flatten.length := by
      rw [show k = (k - 1) + 1 by omega, affixElemStart_succ]
      exact hk_min (k - 1) (by omega)
    set bSk := affixElemStart bS S k
    rcases eq_or_lt_of_le hbSk_le with hbSk_eq | hbSk_lt
    · have hSk_take_sl : IsSliceAt Ω' (S.take k).flatten bS Y.flatten.length := by
        refine ⟨by omega, by simp [Ω', hy_len], ?_⟩
        have hsp : (S.take k).flatten ++ (S.drop k).flatten = S.flatten := by
          rw [← List.flatten_append, List.take_append_drop]
        have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := eS)
          (i := 0) (j := (S.take k).flatten.length)
          (by rw [hS_sl.end_eq, ← hsp, List.length_append]; omega)
        rw [hS_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
        simpa [← hbSk_eq, bSk, affixElemStart_def, sufSeqElemStart_def] using hw.symm
      have hco := (sufSeqs_coflip hc ⟨hYt.1.flip hc, hY'_sl⟩
        ⟨hSt.1.take hk_pos, hSk_take_sl⟩).1
      rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_false,
        hYt.1.flipSufSeq_flipSufSeq, slicesCoflip_iff,
        Nat.max_eq_right (Nat.zero_le bS), Nat.min_self, Nat.sub_zero, Nat.sub_zero,
        Nat.sub_self, wordSlice_zero_left] at hco
      have hlen_fSk : (flipSufSeq p q (S.take k)).flatten.length = Y.flatten.length - bS := by
        rw [length_flatten_flipSufSeq hpq, hSk_take_sl.length_eq]
      rw [List.take_of_length_le hlen_fSk.le] at hco
      have hfSk_suf_Y : (flipSufSeq p q (S.take k)).flatten <:+ Y.flatten := by
        rw [← hco, wordSlice_length_right]; exact List.drop_suffix _ _
      have hY'Sk : IsSufSeq p q (flipSufSeq p q Y ++ [S[k]]) := by
        refine (hYt.1.flip hc).snoc (hSt.1.get_ne_nil hk) (hSt.1.get_lt_length hk_pos hk)
          (hSt.1.get_isSuffix hk) ?_
        rw [hYt.1.flipSufSeq_flipSufSeq]
        rcases hfSk_suf_Y with ⟨lY, hlY⟩
        rcases hSt.1.get_suffix_inPair hk_pos hk with ⟨ls, hls⟩ | ⟨ls, hls⟩
        · left; exact ⟨lY ++ ls, by simp [← hlY, ← hls, List.append_assoc]⟩
        · right; exact ⟨lY ++ ls, by simp [← hlY, ← hls, List.append_assoc]⟩
      have hsk_sl : IsSliceAt Ω' S[k] Y'.length (affixElemEnd bS S k) := by
        rw [hy_len, ← hbSk_eq]; exact isSliceAt_affixElem hS_sl hk
      exact not_extendable_flip_mflp hc hYt hZt hcb
        ⟨⟨hYt.1.flip hc, hy_len ▸ hY'_sl⟩, S[k], affixElemEnd bS S k, hsk_sl, hY'Sk⟩
    · obtain ⟨m, hm, hsm_le, hbm_lt⟩ := exists_sufSeqElem_of_lt_flatten' Y hbSk_lt
      rcases eq_or_lt_of_le hsm_le with hsm_eq | hsm_lt
      · exact false_of_elem_start_eq_sufSeqElemStart hc hYt hY'_sl hSt hS_sl hk_pos hk hm
          hk_end_gt hsm_eq
      · have hm_f : m < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
        have hov : SliceBeforeOverlap
            (affixElemStart 0 (flipSufSeq p q Y) m) (affixElemEnd 0 (flipSufSeq p q Y) m)
            (affixElemStart bS S k) (affixElemEnd bS S k) := by
          rw [sliceBeforeOverlap_iff, affixElemStart_flipSufSeq hpq, affixElemEnd_flipSufSeq hpq,
            affixElemStart_def, Nat.zero_add, affixElemEnd_def, Nat.zero_add]
          exact ⟨hsm_lt, hbm_lt, (sufSeqElemEnd_le_flatten Y m).trans hk_end_gt.le⟩
        obtain ⟨t, ht_in, ht_suf⟩ := (sufSeqs_coflip hc ⟨hYt.1.flip hc, hY'_sl⟩
          ⟨hSt.1, hS_sl⟩).2.1 m k hm_f hk hov
        have ht_len : t.length = p.length := ht_in.length_eq hpq
        rcases ht_suf with ⟨lt, hlt_eq⟩
        have ht_le : p.length ≤ affixElemEnd bS S k - bS := by
          have := hSk1_sl.length_eq
          have := congrArg List.length hlt_eq; rw [List.length_append, ht_len] at this; omega
        let bt := affixElemEnd bS S k - p.length
        have ht_sl : IsSliceAt Ω' t bt (bt + t.length) := by
          rw [ht_len, Nat.sub_add_cancel (by omega)]
          refine ⟨by omega, (affixElemEnd_le hS_sl k).trans hS_sl.2.1, ?_⟩
          have hlen_k1 := hSk1_sl.length_eq
          have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := affixElemEnd bS S k)
            (i := affixElemEnd bS S k - bS - p.length) (j := affixElemEnd bS S k - bS) (by omega)
          rw [hSk1_sl.2.2, ← hlen_k1, wordSlice_length_right, hlen_k1, ← hlt_eq,
            List.drop_left' (by
              have := congrArg List.length hlt_eq; rw [List.length_append, ht_len] at this; omega)]
            at hw
          simpa [bt, show bS + (affixElemEnd bS S k - bS - p.length) =
              affixElemEnd bS S k - p.length by omega,
            show bS + (affixElemEnd bS S k - bS) = affixElemEnd bS S k by omega] using hw.symm
        have hsk_lt_p : S[k].length < p.length := hSt.1.get_lt_length hk_pos hk
        have hsk_end_eq : affixElemEnd bS S k = bSk + S[k].length := affixElemEnd_eq_add hk
        exact hnot_dual ((dual_bridge_iff hc hcb.2.2.2.2 hbn).mp ⟨bt, t, ht_in, ht_sl,
          by dsimp only [Y', Z', mb, Ω'] at *; rw [sliceIntersect_iff, ht_len]; omega,
          by
            have := ht_sl.2.1; rw [ht_len] at this
            dsimp only [Y', Z', mb, Ω'] at *; rw [sliceIntersect_iff, ht_len]; omega⟩)

/-- Step 2 of `lem-IsolatedAfterBridgeFlip` (`L5828–5888`): when `(α, β, γ)` is a non-dual bridge
for tight capped-bridged `(Y, Z)` inside `Y_C ++ β ++ Z_C`, both `Y'` and `Z'` are capped inside
`Y'_C ++ mflp p q α β γ ++ Z'_C`. -/
theorem capped_after_bridge_flip_nondual {p q α β γ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hnot_dual : ¬ IsDualBridge p q Y Z α β γ) :
    let Ω' := (flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten
    IsCappedSufSeq p q Ω' (flipSufSeq p q Y) 0 (flipSufSeq p q Y).flatten.length ∧
    IsCappedPreSeq p q Ω' (flipPreSeq p q Z)
      ((flipSufSeq p q Y).flatten.length + (mflp p q α β γ).length) Ω'.length := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have hy_len : (flipSufSeq p q Y).flatten.length = Y.flatten.length :=
    length_flatten_flipSufSeq hpq Y
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  have hleft : ∀ {p' q' α' β' γ' : List A} {Y₀ Z₀ : List (List A)},
      IsCompatible p' q' → IsTightSufSeq p' q' Y₀ → IsTightPreSeq p' q' Z₀ →
      IsCappedBridgedWith p' q' (Y₀.flatten ++ β' ++ Z₀.flatten) Y₀ Z₀
        0 Y₀.flatten.length (Y₀.flatten.length + β'.length)
        (Y₀.flatten ++ β' ++ Z₀.flatten).length α' β' γ' →
      ¬ IsDualBridge p' q' Y₀ Z₀ α' β' γ' →
      IsCappedSufSeq p' q'
        ((flipSufSeq p' q' Y₀).flatten ++ mflp p' q' α' β' γ' ++ (flipPreSeq p' q' Z₀).flatten)
        (flipSufSeq p' q' Y₀) 0 (flipSufSeq p' q' Y₀).flatten.length := by
    intro p' q' α' β' γ' Y₀ Z₀ hc' hYt' hZt' hcb' hnd'
    have hpq' : p'.length = q'.length := hc'.length_eq
    set mb' := mflp p' q' α' β' γ'
    set W₀' := (flipSufSeq p' q' Y₀).flatten ++ mb' ++ (flipPreSeq p' q' Z₀).flatten
    have hy₀_len : (flipSufSeq p' q' Y₀).flatten.length = Y₀.flatten.length :=
      length_flatten_flipSufSeq hpq' Y₀
    have hz₀_len : (flipPreSeq p' q' Z₀).flatten.length = Z₀.flatten.length :=
      length_flatten_flipPreSeq hpq' Z₀
    have hm₀_len : mb'.length = β'.length := length_mflp hpq'
    have hβ'_lt : β'.length < p'.length := by
      have htri' := hcb'.2.2.2.2.2.2.1
      have hlen' := htri'.1.length_eq hpq'
      have ha' := List.length_pos_of_ne_nil htri'.alpha_ne_nil
      have hg' := List.length_pos_of_ne_nil htri'.gamma_ne_nil
      simp only [List.length_append] at hlen'; omega
    have hY₀'_sl : IsSliceAt W₀' (flipSufSeq p' q' Y₀).flatten
        0 (flipSufSeq p' q' Y₀).flatten.length := by
      refine ⟨Nat.zero_le _, by simp [W₀'], ?_⟩
      rw [wordSlice_left_append3 _ mb' _ le_rfl, wordSlice_zero_left, List.take_length]
    refine ⟨⟨hYt'.1.flip hc', hY₀'_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    rw [hy₀_len] at hinter ⊢
    cases isPre
    · exact nondual_no_tightSufSeq_past hc' hYt' hZt' hcb' hnd'
        ((isTightAffixSeq_false _ _ _).mp hR.1) hR.2 hinter
    · by_contra h_gt
      have hy_gt : Y₀.flatten.length < eR := Nat.lt_of_not_ge h_gt
      rw [sliceIntersect_iff] at hinter
      have hbR_lt : bR < Y₀.flatten.length := by omega
      have hRt := (isTightAffixSeq_true _ _ _).mp hR.1
      by_cases heR_le : eR ≤ Y₀.flatten.length + β'.length
      · let n := R.length - 1
        have hn_lt : n < R.length := Nat.sub_lt hRt.1.pos_length Nat.zero_lt_one
        have hrn_in := hRt.1.last_inPair hRt.1.pos_length
        have hrn_sl := isSliceAt_affixElem hR.2 hn_lt
        have hend_n : affixElemEnd bR R n = eR := by
          dsimp only [n]; rw [affixElemEnd_def, sufSeqElemEnd_def,
            show R.length - 1 + 1 = R.length by have := hRt.1.pos_length; omega, List.take_length]
          exact hR.2.end_eq.symm
        rw [hend_n] at hrn_sl
        have hrn_len : R[n].length = p'.length := hrn_in.length_eq hpq'
        have hbRn_lt : affixElemStart bR R n < Y₀.flatten.length := by
          have := hrn_sl.length_eq; omega
        exact nondual_no_short_tightSufSeq hc' hYt' hcb'
          (isTightSufSeq_singleton hpq' hrn_in (hRt.1.get_ne_nil hn_lt))
          ⟨hrn_sl.1, hrn_sl.2.1, by rw [List.flatten_singleton]; exact hrn_sl.2.2⟩
          hbRn_lt hy_gt heR_le
      · set U₀ := Y₀.flatten ++ β' ++ Z₀.flatten
        have hU₀_rev : U₀.reverse =
            (revWordSeq Z₀).flatten ++ β'.reverse ++ (revWordSeq Y₀).flatten := by
          simp [U₀, List.append_assoc]
        have hW₀'_rev : W₀'.reverse =
            (flipSufSeq p'.reverse q'.reverse (revWordSeq Z₀)).flatten ++
              mflp p'.reverse q'.reverse γ'.reverse β'.reverse α'.reverse ++
              (flipPreSeq p'.reverse q'.reverse (revWordSeq Y₀)).flatten := by
          dsimp only [W₀', mb']
          rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq,
            flatten_revWordSeq, ← mflp_reverse hpq' hcb'.2.2.2.2.2.2.1.1]
          simp [List.append_assoc]
        have hcb_r : IsCappedBridgedWith p'.reverse q'.reverse
            ((revWordSeq Z₀).flatten ++ β'.reverse ++ (revWordSeq Y₀).flatten)
            (revWordSeq Z₀) (revWordSeq Y₀) 0 (revWordSeq Z₀).flatten.length
            ((revWordSeq Z₀).flatten.length + β'.reverse.length)
            ((revWordSeq Z₀).flatten ++ β'.reverse ++ (revWordSeq Y₀).flatten).length
            γ'.reverse β'.reverse α'.reverse := by
          have hr := hcb'.reverse
          have hU₀_len : U₀.length = Y₀.flatten.length + β'.length + Z₀.flatten.length := by
            dsimp only [U₀]; rw [List.length_append, List.length_append]
          rwa [hU₀_rev, show U₀.length - U₀.length = 0 by omega,
            show U₀.length - (Y₀.flatten.length + β'.length) =
              (revWordSeq Z₀).flatten.length by
              rw [flatten_revWordSeq, List.length_reverse]; omega,
            show U₀.length - Y₀.flatten.length =
              (revWordSeq Z₀).flatten.length + β'.reverse.length by
              rw [flatten_revWordSeq, List.length_reverse, List.length_reverse]; omega,
            show U₀.length - 0 =
              ((revWordSeq Z₀).flatten ++ β'.reverse ++ (revWordSeq Y₀).flatten).length by
              rw [← hU₀_rev, List.length_reverse]; omega] at hr
        have hnd_r : ¬ IsDualBridge p'.reverse q'.reverse (revWordSeq Z₀) (revWordSeq Y₀)
            γ'.reverse β'.reverse α'.reverse :=
          fun hd ↦ hnd' (isDualBridge_reverse_iff.mp hd)
        have hRr_sl : IsSliceAt
            ((flipSufSeq p'.reverse q'.reverse (revWordSeq Z₀)).flatten ++
              mflp p'.reverse q'.reverse γ'.reverse β'.reverse α'.reverse ++
              (flipPreSeq p'.reverse q'.reverse (revWordSeq Y₀)).flatten)
            (revWordSeq R).flatten (W₀'.length - eR) (W₀'.length - bR) := by
          rw [← hW₀'_rev, flatten_revWordSeq]; exact hR.2.reverse
        have hW₀'_len : W₀'.length = Y₀.flatten.length + β'.length + Z₀.flatten.length := by
          dsimp only [W₀']
          rw [List.length_append, List.length_append, hy₀_len, hm₀_len, hz₀_len]
        have heR_le_W : eR ≤ W₀'.length := hR.2.2.1
        have hinter_r : SliceIntersect 0 (revWordSeq Z₀).flatten.length
            (W₀'.length - eR) (W₀'.length - bR) := by
          rw [sliceIntersect_iff, flatten_revWordSeq, List.length_reverse]; omega
        have hle_r := nondual_no_tightSufSeq_past hc'.reverse
          (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt')
          (isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt'))
          hcb_r hnd_r (isTightPreSeq_iff_isTightSufSeq_reverse.mp hRt) hRr_sl hinter_r
        rw [flatten_revWordSeq, List.length_reverse] at hle_r; omega
  refine ⟨hleft hc hYt hZt hcb hnot_dual, ?_⟩
  set Ω := Y.flatten ++ β ++ Z.flatten
  set Ω' := (flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten
  have hΩ_rev : Ω.reverse = (revWordSeq Z).flatten ++ β.reverse ++ (revWordSeq Y).flatten := by
    simp [Ω, List.append_assoc]
  have hΩ'_rev : Ω'.reverse =
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++
        mflp p.reverse q.reverse γ.reverse β.reverse α.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten := by
    dsimp only [Ω']
    rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq, flatten_revWordSeq,
      ← mflp_reverse hpq hcb.2.2.2.2.2.2.1.1]
    simp [List.append_assoc]
  have hcb_r : IsCappedBridgedWith p.reverse q.reverse
      ((revWordSeq Z).flatten ++ β.reverse ++ (revWordSeq Y).flatten)
      (revWordSeq Z) (revWordSeq Y) 0 (revWordSeq Z).flatten.length
      ((revWordSeq Z).flatten.length + β.reverse.length)
      ((revWordSeq Z).flatten ++ β.reverse ++ (revWordSeq Y).flatten).length
      γ.reverse β.reverse α.reverse := by
    have hr := hcb.reverse
    have hΩ_len : Ω.length = Y.flatten.length + β.length + Z.flatten.length := by
      dsimp only [Ω]; rw [List.length_append, List.length_append]
    rwa [hΩ_rev, show Ω.length - Ω.length = 0 by omega,
      show Ω.length - (Y.flatten.length + β.length) = (revWordSeq Z).flatten.length by
        rw [flatten_revWordSeq, List.length_reverse]; omega,
      show Ω.length - Y.flatten.length =
        (revWordSeq Z).flatten.length + β.reverse.length by
        rw [flatten_revWordSeq, List.length_reverse, List.length_reverse]; omega,
      show Ω.length - 0 =
        ((revWordSeq Z).flatten ++ β.reverse ++ (revWordSeq Y).flatten).length by
        rw [← hΩ_rev, List.length_reverse]; omega] at hr
  have hnd_r : ¬ IsDualBridge p.reverse q.reverse (revWordSeq Z) (revWordSeq Y)
      γ.reverse β.reverse α.reverse :=
    fun hd ↦ hnot_dual (isDualBridge_reverse_iff.mp hd)
  have hcap_r := hleft hc.reverse
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt)
    (isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt))
    hcb_r hnd_r
  have hΩ'_len : Ω'.length = Y.flatten.length + β.length + Z.flatten.length := by
    dsimp only [Ω']
    rw [List.length_append, List.length_append, hy_len, hm_len, hz_len]
  rw [← hΩ'_rev, ← revWordSeq_flipPreSeq, flatten_revWordSeq, List.length_reverse, hz_len,
    show Z.flatten.length =
      Ω'.length - ((flipSufSeq p q Y).flatten.length + (mflp p q α β γ).length) by
      rw [hy_len, hm_len]; omega,
    show (0 : ℕ) = Ω'.length - Ω'.length by omega] at hcap_r
  exact (isCappedPreSeq_reverse_iff (Ω := Ω') (by rw [hy_len, hm_len]; omega) le_rfl).mp hcap_r

end NonDualBridgeFlip

end Papers.arxiv_2610_31967
