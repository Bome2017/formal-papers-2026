module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.BridgeFlipCapped
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Dual Bridge-Flipping and Capped-Bridged Preservation

This module completes Section 6 (*Tight, Capped, and Bridged*) of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967`):

- Step 3 and the unified statement of Lemma `lem-IsolatedAfterBridgeFlip`
  (`capped_after_bridge_flip_dual`, `capped_after_bridge_flip`, lines 5894–5991).
- Lemma `lem-bridgeAfterbridgeflip` parts (a) and (b) and the unified involutive `bridgeFlipGap`
  formulation (`bridge_after_bridge_flip_nondual`, `bridge_after_bridge_flip_dual`,
  `bridge_after_bridgeFlipGap`, lines 6020–6128).

## Main declarations

- `Papers.arxiv_2610_31967.capped_after_bridge_flip_dual`,
  `Papers.arxiv_2610_31967.capped_after_bridge_flip`: `lem-IsolatedAfterBridgeFlip`.
- `Papers.arxiv_2610_31967.bridge_after_bridge_flip_nondual`: `lem-bridgeAfterbridgeflip`(a).
- `Papers.arxiv_2610_31967.bridge_after_bridge_flip_dual`: `lem-bridgeAfterbridgeflip`(b).
- `Papers.arxiv_2610_31967.bridge_after_bridgeFlipGap`: unified `bridgeFlipGap` preservation and
  round-trip involution.

## Source correspondence

- `lem-IsolatedAfterBridgeFlip` (Step 3, `L5894–5991`) ->
  `Papers.arxiv_2610_31967.capped_after_bridge_flip_dual`,
  `Papers.arxiv_2610_31967.capped_after_bridge_flip`
- `lem-bridgeAfterbridgeflip` (`L6020–6128`) ->
  `Papers.arxiv_2610_31967.bridge_after_bridge_flip_nondual`,
  `Papers.arxiv_2610_31967.bridge_after_bridge_flip_dual`,
  `Papers.arxiv_2610_31967.bridge_after_bridgeFlipGap`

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

end BridgeFlipHelpers

section DualBridgeFlip

variable {A : Type*}

private lemma dual_bridge_beta_ne_beta0 {p q α β γ γ₀ β₀ α₀ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) : β ≠ β₀ := by
  intro heq
  have hpq : p.length = q.length := hc.length_eq
  have hc_dual := hdb.2.1.counterpart hc
  have hg₀_suf : γ₀ <:+ Y.flatten := by
    have h1 := (hcb.1.1.1.flp_suffix_iff hc (hc_dual.1.2.1.flp_isTwoWayBorder hpq)).mp
      hdb.2.2.2.2.2.1
    rwa [hc_dual.1.2.1.flp_flp hpq] at h1
  have ha₀_pre : α₀ <+: Z.flatten := by
    have h1 := (hcb.2.1.1.1.flp_prefix_iff hc (hc_dual.1.2.2.1.flp_isTwoWayBorder hpq)).mp
      hdb.2.2.2.2.2.2
    rwa [hc_dual.1.2.2.1.flp_flp hpq] at h1
  let t₀ := γ₀ ++ β ++ α₀
  have ht₀_in : InPair p q t₀ := by dsimp only [t₀]; rw [heq]; exact hc_dual.1.1
  set Ω := Y.flatten ++ β ++ Z.flatten
  have ht₀_sl : IsSliceAt Ω [t₀].flatten
      (Y.flatten.length - γ₀.length) (Y.flatten.length + β.length + α₀.length) := by
    rw [List.flatten_singleton]; exact isSliceAt_bridge_in_ambient hg₀_suf ha₀_pre
  have hg₀_pos : 0 < γ₀.length := List.length_pos_of_ne_nil hc_dual.1.alpha_ne_nil
  have ha₀_pos : 0 < α₀.length := List.length_pos_of_ne_nil hc_dual.1.gamma_ne_nil
  have hg₀_le : γ₀.length ≤ Y.flatten.length := hg₀_suf.length_le
  have ht₀_tight : IsTightAffixSeqAt p q Ω false [t₀]
      (Y.flatten.length - γ₀.length) (Y.flatten.length + β.length + α₀.length) :=
    ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht₀_in
      (List.ne_nil_of_length_pos (by dsimp only [t₀]; simp; omega))), ht₀_sl⟩
  have hle := hcb.1.2 false [t₀] (Y.flatten.length - γ₀.length)
    (Y.flatten.length + β.length + α₀.length) ht₀_tight
    (by rw [sliceIntersect_iff]; omega)
  omega

private lemma dual_no_short_tightSufSeq {p q α β γ γ₀ β₀ α₀ : List A} {Y Z S : List (List A)}
    {bS eS : ℕ} (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀)
    (hSt : IsTightSufSeq p q S)
    (hS_sl : IsSliceAt ((flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten)
      S.flatten bS eS)
    (hbS_lt : bS < Y.flatten.length) (heS_gt : Y.flatten.length < eS)
    (heS_le : eS ≤ Y.flatten.length + β₀.length) : False := by
  have hpq : p.length = q.length := hc.length_eq
  have hbn : β ≠ [] := hcb.beta_ne_nil
  have hb₀_len : β₀.length = β.length := hdb.2.1.length_beta0 hpq
  have hbn₀ : β₀ ≠ [] := List.ne_nil_of_length_pos (hb₀_len ▸ List.length_pos_of_ne_nil hbn)
  have hbr := hcb.2.2.2.2
  have htri := hbr.2.2.1
  have hc_dual := hdb.2.1.counterpart hc
  set mb := mflp p q α β γ
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hm_len : mb.length = β.length := length_mflp hpq
  have hm₀_eq : mflp p q γ₀ β₀ α₀ = mb := hdb.2.1.2.2.2.2.1
  have hg₀_suf : γ₀ <:+ Y.flatten := by
    have h1 := (hYt.1.flp_suffix_iff hc (hc_dual.1.2.1.flp_isTwoWayBorder hpq)).mp
      hdb.2.2.2.2.2.1
    rwa [hc_dual.1.2.1.flp_flp hpq] at h1
  let Q₀ := flipSufSeq p q Y ++ [β₀ ++ α₀]
  have hcba_len : γ₀.length + β₀.length + α₀.length = p.length := by
    have := hc_dual.1.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hg₀_pos : 0 < γ₀.length := List.length_pos_of_ne_nil hc_dual.1.alpha_ne_nil
  have hQ₀_suf : IsSufSeq p q Q₀ := by
    refine (hYt.1.flip hc).snoc
      (List.ne_nil_of_length_pos (by have := List.length_pos_of_ne_nil hbn₀; simp; omega))
      (by simp; omega) ?_ ?_
    · have hs : β₀ ++ α₀ <:+ γ₀ ++ β₀ ++ α₀ := ⟨γ₀, by simp [List.append_assoc]⟩
      rcases hc_dual.1.1 with hp | hq
      · left; (conv_rhs => rw [← hp]); exact hs
      · right; (conv_rhs => rw [← hq]); exact hs
    · rw [hYt.1.flipSufSeq_flipSufSeq]
      rcases hg₀_suf with ⟨lY, hlY⟩
      have hs : γ₀ ++ β₀ ++ α₀ <:+ Y.flatten ++ (β₀ ++ α₀) :=
        ⟨lY, by rw [← hlY]; simp [List.append_assoc]⟩
      rcases hc_dual.1.1 with hp | hq
      · left; (conv_lhs => rw [← hp]); exact hs
      · right; (conv_lhs => rw [← hq]); exact hs
  set V₀ := Y' ++ β₀ ++ α₀
  have hQ₀_flat : Q₀.flatten = V₀ := by simp [Q₀, V₀, Y', List.append_assoc]
  have hQ₀_V₀ : IsSufSeqAt p q V₀ Q₀ 0 V₀.length :=
    ⟨hQ₀_suf, Nat.zero_le _, le_rfl, by rw [hQ₀_flat, wordSlice_zero_left, List.take_length]⟩
  have hS_V₀ : IsSufSeqAt p q V₀ S bS eS := by
    refine ⟨hSt.1, hS_sl.1,
      by dsimp only [V₀]; rw [List.length_append, List.length_append, hy_len]; omega, ?_⟩
    have h1 := wordSlice_append_right (Y' ++ β₀) Z'
      (i := bS) (j := eS) (by rw [List.length_append, hy_len]; exact heS_le)
    have h2 := wordSlice_append_right (Y' ++ β₀) α₀
      (i := bS) (j := eS) (by rw [List.length_append, hy_len]; exact heS_le)
    exact h2.trans (h1.symm.trans hS_sl.2.2)
  have hco₀ := (sufSeqs_coflip hc hQ₀_V₀ hS_V₀).1
  have hfQ₀ : (flipAffixSeq p q false Q₀).flatten = Y.flatten ++ mb ++ flp p q α₀ := by
    dsimp only [Q₀]
    rw [flipAffixSeq_false, flipSufSeq_append, hYt.1.flipSufSeq_flipSufSeq, List.flatten_append,
      flipSufSeq_cons, flipSufSeq_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      sflp_tripartition_right hpq hc_dual.1, hm₀_eq, List.append_assoc]
  have hsub₀ := hco₀.eq_on_subinterval (b := bS) (e := eS)
    ⟨Nat.zero_le _, le_rfl⟩ hS_sl.1 ⟨hS_V₀.2.2.1, le_rfl⟩
  rw [hfQ₀, flipAffixSeq_false, Nat.sub_zero, Nat.sub_self, wordSlice_zero_left] at hsub₀
  have hlen_fS : (flipSufSeq p q S).flatten.length = eS - bS := by
    rw [length_flatten_flipSufSeq hpq, hS_sl.length_eq]
  rw [List.take_of_length_le hlen_fS.le] at hsub₀
  set V₁ := Y.flatten ++ mb ++ flp p q γ
  have hfS_V₁ : IsSufSeqAt p q V₁ (flipSufSeq p q S) bS eS := by
    refine ⟨hSt.1.flip hc, hS_sl.1,
      by dsimp only [V₁]; rw [List.length_append, List.length_append, hm_len]; omega, ?_⟩
    have h1 := wordSlice_append_right (Y.flatten ++ mb) (flp p q γ)
      (i := bS) (j := eS) (by rw [List.length_append, hm_len, ← hb₀_len]; exact heS_le)
    have h2 := wordSlice_append_right (Y.flatten ++ mb) (flp p q α₀)
      (i := bS) (j := eS) (by rw [List.length_append, hm_len, ← hb₀_len]; exact heS_le)
    exact h1.trans (h2.symm.trans hsub₀)
  have hY_V₁ : IsSufSeqAt p q V₁ Y 0 Y.flatten.length := by
    refine ⟨hYt.1, Nat.zero_le _, by simp [V₁], ?_⟩
    dsimp only [V₁]; rw [List.append_assoc, wordSlice_append_right _ _ le_rfl,
      wordSlice_zero_left, List.take_length]
  let t₁ := flp p q α ++ mb ++ flp p q γ
  have hftri := htri.flip hpq
  have ht₁_in : InPair p q t₁ := hftri.1
  have ht₁_len : t₁.length = p.length := ht₁_in.length_eq hpq
  have ha_le_Y : α.length ≤ Y.flatten.length := by
    have := hbr.2.2.2.1.length_le; rwa [length_flp hpq] at this
  have ht₁_sl_V₁ : IsSliceAt V₁ [t₁].flatten (Y.flatten.length - α.length) V₁.length := by
    rw [List.flatten_singleton]
    rcases hbr.2.2.2.1 with ⟨lY, hlY⟩
    have hsp : V₁ = lY ++ t₁ ++ [] := by
      dsimp only [V₁, t₁]; rw [← hlY]; simp [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hlY_len : lY.length = Y.flatten.length - α.length := by
      have := congrArg List.length hlY; rw [List.length_append, length_flp hpq] at this; omega
    have hend_V₁ : (Y.flatten.length - α.length) + t₁.length = V₁.length := by
      dsimp only [V₁, t₁]; simp only [List.length_append, length_flp hpq]; omega
    rwa [hlY_len, hend_V₁] at hsl
  have ht₁_V₁ : IsSufSeqAt p q V₁ [t₁] (Y.flatten.length - α.length) V₁.length :=
    ⟨isSufSeq_singleton hpq ht₁_in (List.ne_nil_of_length_pos (by
      have := List.length_pos_of_ne_nil hYt.1.p_ne_nil; omega)), ht₁_sl_V₁⟩
  have hcoY := (sufSeqs_coflip hc hY_V₁ hfS_V₁).1
  have hcot₁ := (sufSeqs_coflip hc ht₁_V₁ hfS_V₁).1
  have hsubY := hcoY.eq_on_subinterval (b := bS) (e := Y.flatten.length)
    ⟨Nat.zero_le _, le_rfl⟩ hbS_lt.le ⟨le_rfl, heS_gt.le⟩
  rw [flipAffixSeq_false, flipAffixSeq_false, hSt.1.flipSufSeq_flipSufSeq,
    Nat.sub_zero, Nat.sub_zero, Nat.sub_self] at hsubY
  have hsubt₁ := hcot₁.eq_on_subinterval (b := Y.flatten.length) (e := eS)
    ⟨by omega, hbS_lt.le⟩ heS_gt.le ⟨hfS_V₁.2.2.1, le_rfl⟩
  have hft₁_eq : (flipAffixSeq p q false [t₁]).flatten = α ++ β ++ γ := by
    have htwo := hc.isTwoWayBorder (inPair_isAnyBorder ht₁_in)
    rw [flipAffixSeq_false, flipSufSeq_cons, flipSufSeq_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, ← htwo.flp_eq_sflp, hftri.flp_append3 hpq, htri.2.1.flp_flp hpq,
      htri.mflp_flip hpq, htri.2.2.1.flp_flp hpq]
  rw [hft₁_eq, flipAffixSeq_false, hSt.1.flipSufSeq_flipSufSeq] at hsubt₁
  have hS_Y'β : IsSliceAt (Y' ++ β) S.flatten bS eS := by
    refine ⟨hS_sl.1, by rw [List.length_append, hy_len, ← hb₀_len]; exact heS_le, ?_⟩
    have hsp1 := wordSlice_append_split (Y' ++ β) hbS_lt.le heS_gt.le
    have hsp2 := wordSlice_append_split S.flatten (Nat.zero_le (Y.flatten.length - bS))
      (by omega : Y.flatten.length - bS ≤ eS - bS)
    have hs_full : wordSlice S.flatten 0 (eS - bS) = S.flatten := by
      rw [← hS_sl.length_eq, wordSlice_zero_left, List.take_length]
    rw [hs_full] at hsp2
    have hl : wordSlice (Y' ++ β) bS Y.flatten.length =
        wordSlice S.flatten 0 (Y.flatten.length - bS) := by
      rw [wordSlice_append_right Y' β (by omega)]; exact hsubY
    have hr : wordSlice (Y' ++ β) Y.flatten.length eS =
        wordSlice S.flatten (Y.flatten.length - bS) (eS - bS) := by
      have ha := wordSlice_append_left Y' β 0 (eS - Y.flatten.length)
      rw [hy_len, Nat.add_zero, show Y.flatten.length + (eS - Y.flatten.length) = eS by omega] at ha
      have hb : wordSlice (α ++ β ++ γ)
          (Y.flatten.length - (Y.flatten.length - α.length))
          (eS - (Y.flatten.length - α.length)) = wordSlice β 0 (eS - Y.flatten.length) := by
        rw [show Y.flatten.length - (Y.flatten.length - α.length) = α.length by omega,
          show eS - (Y.flatten.length - α.length) = α.length + (eS - Y.flatten.length) by omega,
          List.append_assoc]
        have hc1 := wordSlice_append_left α (β ++ γ) 0 (eS - Y.flatten.length)
        rw [Nat.add_zero] at hc1
        exact hc1.trans (wordSlice_append_right β γ (by omega))
      rw [ha, ← hb, hsubt₁]
    rw [← hsp1, hl, hr, hsp2]
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hβ_lt_p : β.length < p.length := by
    have := List.length_pos_of_ne_nil htri.alpha_ne_nil
    have := List.length_pos_of_ne_nil htri.gamma_ne_nil; omega
  have hβ_no : HasNoAffixSeq p q β := by
    rw [hasNoAffixSeq_iff_no_inPair hpq hYt.1.p_ne_nil]
    intro b t ht hsl
    have := hsl.2.1; rw [ht.length_eq hpq] at this; omega
  have hY_blk_β : IsBlockedSufSeq p q (Y.flatten ++ β) Y 0 Y.flatten.length := by
    refine ⟨⟨⟨hYt.1, Nat.zero_le _, by simp,
        by rw [wordSlice_append_right _ _ le_rfl, wordSlice_zero_left, List.take_length]⟩,
        fun isPre R bR eR hR hinter ↦ ?_⟩, ?_⟩
    · have hR_Ω : IsTightAffixSeqAt p q (Y.flatten ++ β ++ Z.flatten) isPre R bR eR :=
        ⟨hR.1, hR.2.1, by have := hR.2.2.1; simp at this ⊢; omega,
          (wordSlice_append_right (Y.flatten ++ β) Z.flatten (i := bR) hR.2.2.1).trans hR.2.2.2⟩
      exact hcb.1.2 isPre R bR eR hR_Ω hinter
    · rintro ⟨R, bR, eR, _, _, _, hRt, hcbR⟩
      have hbR_ge : Y.flatten.length ≤ bR := hcbR.2.2.1
      have hbR_le_eR : bR ≤ eR := hcbR.2.1.1.2.1
      have heR_le_β : eR ≤ Y.flatten.length + β.length := by
        simpa using hcbR.2.1.1.2.2.1
      have hR_β : IsSliceAt β R.flatten (bR - Y.flatten.length) (eR - Y.flatten.length) := by
        refine ⟨by omega, by omega, ?_⟩
        have ha := wordSlice_append_left Y.flatten β
          (bR - Y.flatten.length) (eR - Y.flatten.length)
        rw [show Y.flatten.length + (bR - Y.flatten.length) = bR by omega,
          show Y.flatten.length + (eR - Y.flatten.length) = eR by omega,
          hcbR.2.1.1.2.2.2] at ha
        exact ha.symm
      exact hβ_no ⟨true, R, bR - Y.flatten.length, eR - Y.flatten.length,
        (isAffixSeq_true _ _ _).mpr hRt.1, hR_β⟩
  have hY'_blk_β := blocked_after_y_flip hc hYt hβ_no hY_blk_β
  have hle := hY'_blk_β.1.2 false S bS eS
    ⟨(isTightAffixSeq_false _ _ _).mpr hSt, hS_Y'β⟩
    (by rw [hy_len, sliceIntersect_iff]; omega)
  rw [hy_len] at hle; omega

private lemma dual_false_of_slice_intersect_both {p q α β γ γ₀ β₀ α₀ t : List A}
    {Y Z : List (List A)} {bt : ℕ} (hc : IsCompatible p q)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀)
    (ht : InPair p q t)
    (hs_t : IsSliceAt ((flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten)
      t bt (bt + t.length))
    (hinter_Y : SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length))
    (hinter_Z : SliceIntersect ((flipSufSeq p q Y).flatten.length + β₀.length)
      ((flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten).length
      bt (bt + t.length)) : False := by
  have hpq : p.length = q.length := hc.length_eq
  have hbn : β ≠ [] := hcb.beta_ne_nil
  have hb₀_len : β₀.length = β.length := hdb.2.1.length_beta0 hpq
  have hbn₀ : β₀ ≠ [] := List.ne_nil_of_length_pos (hb₀_len ▸ List.length_pos_of_ne_nil hbn)
  have hne : β₀ ≠ β := (dual_bridge_beta_ne_beta0 hc hcb hdb).symm
  have hc_dual := hdb.2.1.counterpart hc
  have hnot_dual_f := hc_dual.not_flip_isDualTripartition_of_ne hc hbn₀ hne
  have hbr_f : IsBridge p q Y Z (flp p q γ₀) (mflp p q γ₀ β₀ α₀) (flp p q α₀) := by
    have hf := hdb.2.2.flip hc
    rwa [hcb.1.1.1.flipSufSeq_flipSufSeq, hcb.2.1.1.1.flipPreSeq_flipPreSeq] at hf
  have hmb_f : mflp p q (flp p q γ₀) (mflp p q γ₀ β₀ α₀) (flp p q α₀) = β₀ :=
    hc_dual.1.mflp_flip hpq
  have hmb₀_ne : mflp p q γ₀ β₀ α₀ ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_mflp hpq]; exact List.length_pos_of_ne_nil hbn₀)
  have hd_f : IsDualBridge p q Y Z (flp p q γ₀) (mflp p q γ₀ β₀ α₀) (flp p q α₀) := by
    refine (dual_bridge_iff hc hbr_f hmb₀_ne).mp ⟨bt, t, ht, ?_, hinter_Y, ?_⟩
    · rwa [hmb_f]
    · rwa [hmb_f]
  rcases hd_f with ⟨g1, b1, a1, hdb1⟩
  exact hnot_dual_f ⟨g1, b1, a1, hdb1.2.1⟩

private lemma dual_case2_boundary {p q α β γ γ₀ β₀ α₀ : List A} {Y Z S : List (List A)}
    {bS eS k : ℕ} (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y)
    (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀)
    (hSt : IsTightSufSeq p q S)
    (hS_sl : IsSliceAt ((flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten)
      S.flatten bS eS)
    (hk_pos : 1 ≤ k) (hk : k < S.length)
    (hk_end_gt_b0 : Y.flatten.length + β₀.length < affixElemEnd bS S k)
    (hbSk_eq : affixElemStart bS S k = Y.flatten.length) : False := by
  have hpq : p.length = q.length := hc.length_eq
  have hbn : β ≠ [] := hcb.beta_ne_nil
  have hb₀_len : β₀.length = β.length := hdb.2.1.length_beta0 hpq
  have hbn₀ : β₀ ≠ [] := List.ne_nil_of_length_pos (hb₀_len ▸ List.length_pos_of_ne_nil hbn)
  have hne_β : β ≠ β₀ := dual_bridge_beta_ne_beta0 hc hcb hdb
  have hbr := hcb.2.2.2.2
  have htri := hbr.2.2.1
  have hc_dual := hdb.2.1.counterpart hc
  set mb := mflp p q α β γ
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω' := Y' ++ β₀ ++ Z'
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hz_len : Z'.length = Z.flatten.length := length_flatten_flipPreSeq hpq Z
  have hm_len : mb.length = β.length := length_mflp hpq
  have hm₀_eq : mflp p q γ₀ β₀ α₀ = mb := hdb.2.1.2.2.2.2.1
  have hY'_sl : IsSliceAt Ω' Y' 0 Y.flatten.length := by
    refine ⟨Nat.zero_le _, by simp [Ω', hy_len], ?_⟩
    rw [wordSlice_left_append3 Y' β₀ Z' (by omega), ← hy_len, wordSlice_zero_left,
      List.take_length]
  have hSk_take_sl : IsSliceAt Ω' (S.take k).flatten bS Y.flatten.length := by
    refine ⟨by rw [← hbSk_eq, affixElemStart_def]; omega, by simp [Ω', hy_len], ?_⟩
    have hsp : (S.take k).flatten ++ (S.drop k).flatten = S.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := eS)
      (i := 0) (j := (S.take k).flatten.length)
      (by rw [hS_sl.end_eq, ← hsp, List.length_append]; omega)
    rw [hS_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
    simpa [← hbSk_eq, affixElemStart_def, sufSeqElemStart_def] using hw.symm
  have hco_pre := (sufSeqs_coflip hc ⟨hYt.1.flip hc, hY'_sl⟩
    ⟨hSt.1.take hk_pos, hSk_take_sl⟩).1
  rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_false,
    hYt.1.flipSufSeq_flipSufSeq, slicesCoflip_iff,
    Nat.max_eq_right (Nat.zero_le bS), Nat.min_self, Nat.sub_zero, Nat.sub_zero,
    Nat.sub_self, wordSlice_zero_left] at hco_pre
  have hlen_fSk : (flipSufSeq p q (S.take k)).flatten.length = Y.flatten.length - bS := by
    rw [length_flatten_flipSufSeq hpq, hSk_take_sl.length_eq]
  rw [List.take_of_length_le hlen_fSk.le] at hco_pre
  have hfSk_suf_Y : (flipSufSeq p q (S.take k)).flatten <:+ Y.flatten := by
    rw [← hco_pre, wordSlice_length_right]; exact List.drop_suffix _ _
  have hext_Y : p <:+ Y.flatten ++ S[k] ∨ q <:+ Y.flatten ++ S[k] := by
    rcases hfSk_suf_Y with ⟨lY, hlY⟩
    rcases hSt.1.get_suffix_inPair hk_pos hk with ⟨ls, hls⟩ | ⟨ls, hls⟩
    · left; exact ⟨lY ++ ls, by simp [← hlY, ← hls, List.append_assoc]⟩
    · right; exact ⟨lY ++ ls, by simp [← hlY, ← hls, List.append_assoc]⟩
  obtain ⟨t, ht_in, ht_suf⟩ : ∃ t, InPair p q t ∧ t <:+ Y.flatten ++ S[k] := by
    rcases hext_Y with hp | hq <;> [exact ⟨p, Or.inl rfl, hp⟩; exact ⟨q, Or.inr rfl, hq⟩]
  have ht_len : t.length = p.length := ht_in.length_eq hpq
  have hsk_lt_p : S[k].length < p.length := hSt.1.get_lt_length hk_pos hk
  have hy_ge_p : p.length ≤ Y.flatten.length := by
    have h0 := hYt.1.pos_length
    have hy0_len := (hYt.1.head_inPair h0).length_eq hpq
    rcases Y with _ | ⟨y0, ys⟩
    · simp at h0
    · simp at hy0_len ⊢; omega
  set U₀ := Y.flatten ++ β₀ ++ Z'
  let eSk := affixElemEnd bS S k
  have heSk_eq : eSk = Y.flatten.length + S[k].length := by
    dsimp only [eSk]; rw [affixElemEnd_eq_add hk, hbSk_eq]
  have heSk_le_U₀ : eSk ≤ U₀.length := by
    have := (affixElemEnd_le hS_sl k).trans hS_sl.2.1
    dsimp only [Ω'] at this; dsimp only [U₀]
    rw [List.length_append, List.length_append, hy_len] at this
    rw [List.length_append, List.length_append]; exact this
  have hsk_sl_U₀ : IsSliceAt U₀ S[k] Y.flatten.length eSk := by
    have hs := isSliceAt_affixElem hS_sl hk
    rw [hbSk_eq] at hs
    refine ⟨hs.1, heSk_le_U₀, ?_⟩
    have h1 : wordSlice Ω' Y.flatten.length eSk = wordSlice (β₀ ++ Z') 0 S[k].length := by
      dsimp only [Ω']; rw [List.append_assoc]
      have ha := wordSlice_append_left Y' (β₀ ++ Z') 0 S[k].length
      rwa [hy_len, Nat.add_zero, ← heSk_eq] at ha
    have h2 : wordSlice U₀ Y.flatten.length eSk = wordSlice (β₀ ++ Z') 0 S[k].length := by
      dsimp only [U₀]; rw [List.append_assoc]
      have ha := wordSlice_append_left Y.flatten (β₀ ++ Z') 0 S[k].length
      rwa [Nat.add_zero, ← heSk_eq] at ha
    exact h2.trans (h1.symm.trans hs.2.2)
  let bt := eSk - p.length
  have ht_sl_U₀ : IsSliceAt U₀ t bt eSk := by
    have hYW_pre : Y.flatten ++ S[k] <+: U₀ := by
      have hsp := wordSlice_append_split U₀ (Nat.zero_le Y.flatten.length) hsk_sl_U₀.1
      have hY_U₀ : wordSlice U₀ 0 Y.flatten.length = Y.flatten := by
        dsimp only [U₀]; rw [List.append_assoc, wordSlice_append_right _ _ le_rfl,
          wordSlice_zero_left, List.take_length]
      rw [hY_U₀, hsk_sl_U₀.2.2, wordSlice_zero_left] at hsp
      exact ⟨U₀.drop eSk, by rw [hsp, List.take_append_drop]⟩
    rcases ht_suf with ⟨l, hl⟩
    rcases hYW_pre with ⟨r, hr⟩
    have hsp : U₀ = l ++ t ++ r := by simp [← hr, ← hl, List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hl_len : l.length = bt := by
      have := congrArg List.length hl; rw [List.length_append, List.length_append, ht_len] at this
      omega
    rwa [hl_len, show bt + t.length = eSk by omega] at hsl
  have ht_β₀ : wordSlice t (Y.flatten.length - bt) (Y.flatten.length + β₀.length - bt) = β₀ := by
    have hw := wordSlice_wordSlice (w := U₀) (a := bt) (b := eSk)
      (i := Y.flatten.length - bt) (j := Y.flatten.length + β₀.length - bt) (by omega)
    rw [ht_sl_U₀.2.2, show bt + (Y.flatten.length - bt) = Y.flatten.length by omega,
      show bt + (Y.flatten.length + β₀.length - bt) = Y.flatten.length + β₀.length by omega,
      wordSlice_mid_append3 Y.flatten β₀ Z'] at hw
    exact hw
  have hg₀_suf : γ₀ <:+ Y.flatten := by
    have h1 := (hYt.1.flp_suffix_iff hc (hc_dual.1.2.1.flp_isTwoWayBorder hpq)).mp
      hdb.2.2.2.2.2.1
    rwa [hc_dual.1.2.1.flp_flp hpq] at h1
  have ha₀_pre : α₀ <+: Z.flatten := by
    have h1 := (hZt.1.flp_prefix_iff hc (hc_dual.1.2.2.1.flp_isTwoWayBorder hpq)).mp
      hdb.2.2.2.2.2.2
    rwa [hc_dual.1.2.2.1.flp_flp hpq] at h1
  have hcba_len : γ₀.length + β₀.length + α₀.length = p.length := by
    have := hc_dual.1.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have ha₀_pos : 0 < α₀.length := List.length_pos_of_ne_nil hc_dual.1.gamma_ne_nil
  have hg₀_pos : 0 < γ₀.length := List.length_pos_of_ne_nil hc_dual.1.alpha_ne_nil
  let P₀ := (γ₀ ++ β₀) :: flipPreSeq p q Z
  have hP₀_pre : IsPreSeq p q P₀ := by
    refine (hZt.1.flip hc).snoc_left
      (List.ne_nil_of_length_pos (by simp; omega)) (by simp; omega) ?_ ?_
    · rcases hc_dual.1.1 with hp | hq <;>
        [exact Or.inl ⟨α₀, hp⟩; exact Or.inr ⟨α₀, hq⟩]
    · rw [hZt.1.flipPreSeq_flipPreSeq]
      rcases ha₀_pre with ⟨rZ, hrZ⟩
      have hpre : γ₀ ++ β₀ ++ α₀ <+: (γ₀ ++ β₀) ++ Z.flatten :=
        ⟨rZ, by rw [← hrZ]; simp [List.append_assoc]⟩
      rcases hc_dual.1.1 with hp | hq
      · left; (conv_lhs => rw [← hp]); exact hpre
      · right; (conv_lhs => rw [← hq]); exact hpre
  have hg₀_le : γ₀.length ≤ Y.flatten.length := hg₀_suf.length_le
  have hP₀_sl_U₀ : IsSliceAt U₀ P₀.flatten (Y.flatten.length - γ₀.length) U₀.length := by
    rcases hg₀_suf with ⟨lY, hlY⟩
    have hsp : U₀ = lY ++ P₀.flatten ++ [] := by
      dsimp only [U₀, P₀, Z']; rw [← hlY]; simp [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hlY_len : lY.length = Y.flatten.length - γ₀.length := by
      have := congrArg List.length hlY; rw [List.length_append] at this; omega
    have hend_U₀ : (Y.flatten.length - γ₀.length) + P₀.flatten.length = U₀.length := by
      dsimp only [U₀, P₀, Z']; simp only [List.flatten_cons, List.length_append]; omega
    rwa [hlY_len, hend_U₀] at hsl
  have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hY_U₀ : IsSufSeqAt p q U₀ Y 0 Y.flatten.length := by
    refine ⟨hYt.1, Nat.zero_le _, by simp [U₀], ?_⟩
    dsimp only [U₀]; rw [List.append_assoc, wordSlice_append_right _ _ le_rfl,
      wordSlice_zero_left, List.take_length]
  have hco1 := (sufSeqs_coflip hc hY_U₀
    ⟨isSufSeq_singleton hpq ht_in ht_ne, by rw [List.flatten_singleton]; exact ht_sl_U₀⟩).1
  have hco2 := (preSeqs_coflip hc
    ⟨isPreSeq_singleton hpq ht_in ht_ne, by rw [List.flatten_singleton]; exact ht_sl_U₀⟩
    ⟨hP₀_pre, hP₀_sl_U₀⟩).1
  have htwo_t := hc.isTwoWayBorder (inPair_isAnyBorder ht_in)
  have hf1 : (flipAffixSeq p q false [t]).flatten = flp p q t := by
    simp [flipSufSeq_def, ← htwo_t.flp_eq_sflp]
  have hf2 : (flipAffixSeq p q true [t]).flatten = flp p q t := by
    simp [flipPreSeq_def, flp_def]
  have hfP₀ : (flipAffixSeq p q true P₀).flatten = (flp p q γ₀ ++ mb) ++ Z.flatten := by
    dsimp only [P₀]
    rw [flipAffixSeq_true, flipPreSeq_cons, hZt.1.flipPreSeq_flipPreSeq, List.flatten_cons,
      pflp_tripartition_left hpq hc_dual.1, hm₀_eq]
  have hsub1 := hco1.eq_on_subinterval (b := bt) (e := Y.flatten.length)
    ⟨Nat.zero_le _, le_rfl⟩ (by omega) ⟨le_rfl, by omega⟩
  rw [flipAffixSeq_false, hf1, Nat.sub_zero, Nat.sub_zero, Nat.sub_self] at hsub1
  have hsub2 := hco2.eq_on_subinterval (b := Y.flatten.length) (e := eSk)
    ⟨by omega, by omega⟩ (by omega) ⟨le_rfl, heSk_le_U₀⟩
  rw [hf2, hfP₀] at hsub2
  set U₁ := Y' ++ mb ++ Z.flatten
  obtain ⟨hft_in, hft_flp⟩ := flp_inPair_local hpq ht_in
  have hft_sl_U₁ : IsSliceAt U₁ (flp p q t) bt eSk := by
    refine ⟨by omega, by
        dsimp only [U₀] at heSk_le_U₀; dsimp only [U₁]
        rw [List.length_append, List.length_append, hb₀_len, hz_len] at heSk_le_U₀
        rw [List.length_append, List.length_append, hy_len, hm_len]; exact heSk_le_U₀, ?_⟩
    have hsp1 := wordSlice_append_split U₁ (by omega : bt ≤ Y.flatten.length)
      (by omega : Y.flatten.length ≤ eSk)
    have hsp2 := wordSlice_append_split (flp p q t) (Nat.zero_le (Y.flatten.length - bt))
      (by omega : Y.flatten.length - bt ≤ eSk - bt)
    have hft_len : (flp p q t).length = eSk - bt := by rw [length_flp hpq, ht_len]; omega
    have hft_full : wordSlice (flp p q t) 0 (eSk - bt) = flp p q t := by
      rw [← hft_len, wordSlice_zero_left, List.take_length]
    rw [hft_full] at hsp2
    have hl : wordSlice U₁ bt Y.flatten.length =
        wordSlice (flp p q t) 0 (Y.flatten.length - bt) :=
      (wordSlice_left_append3 Y' mb Z.flatten (by omega)).trans hsub1
    have hr : wordSlice U₁ Y.flatten.length eSk =
        wordSlice (flp p q t) (Y.flatten.length - bt) (eSk - bt) := by
      dsimp only [U₁]; rw [List.append_assoc]
      have ha := wordSlice_append_left Y' (mb ++ Z.flatten) 0 (eSk - Y.flatten.length)
      rw [hy_len, Nat.add_zero, show Y.flatten.length + (eSk - Y.flatten.length) = eSk by omega]
        at ha
      have hb : wordSlice ((flp p q γ₀ ++ mb) ++ Z.flatten)
          (Y.flatten.length - (Y.flatten.length - γ₀.length))
          (eSk - (Y.flatten.length - γ₀.length)) =
          wordSlice (mb ++ Z.flatten) 0 (eSk - Y.flatten.length) := by
        rw [List.append_assoc]
        have hc1 := wordSlice_append_left (flp p q γ₀) (mb ++ Z.flatten)
          0 (eSk - Y.flatten.length)
        rw [length_flp hpq, Nat.add_zero] at hc1
        convert hc1 using 2 <;> omega
      rw [ha, ← hb, hsub2]
    rw [← hsp1, hl, hr, hsp2]
  let Q₁ := flipSufSeq p q Y ++ [mb ++ flp p q γ]
  have hftri := htri.flip hpq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have ha_pos : 0 < α.length := List.length_pos_of_ne_nil htri.alpha_ne_nil
  have hQ₁_suf : IsSufSeq p q Q₁ := by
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
  have hQ₁_sl_U₁ : IsSliceAt U₁ Q₁.flatten 0 (Y.flatten.length + mb.length + γ.length) := by
    rcases hbr.2.2.2.2 with ⟨rZ, hrZ⟩
    have hsp : U₁ = [] ++ Q₁.flatten ++ rZ := by
      dsimp only [U₁, Q₁, Y']; rw [← hrZ]; simp [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hlen_Q₁ : Q₁.flatten.length = Y.flatten.length + mb.length + γ.length := by
      dsimp only [Q₁]
      simp only [List.flatten_append, List.flatten_singleton, List.length_append,
        length_flatten_flipSufSeq hpq, length_flp hpq]
      omega
    simpa [hlen_Q₁] using hsl
  have hft_ne : flp p q t ≠ [] := List.ne_nil_of_length_pos (by rw [length_flp hpq]; omega)
  have hco3 := (sufSeqs_coflip hc ⟨hQ₁_suf, hQ₁_sl_U₁⟩
    ⟨isSufSeq_singleton hpq hft_in hft_ne, by rw [List.flatten_singleton]; exact hft_sl_U₁⟩).1
  have hsub3 := hco3.eq_on_subinterval (b := Y.flatten.length) (e := Y.flatten.length + mb.length)
    ⟨Nat.zero_le _, by omega⟩ (Nat.le_add_right _ _)
    ⟨Nat.le_add_right _ _, by omega⟩
  have hfQ₁ : (flipAffixSeq p q false Q₁).flatten = Y.flatten ++ β ++ γ := by
    dsimp only [Q₁]
    rw [flipAffixSeq_false, flipSufSeq_append, hYt.1.flipSufSeq_flipSufSeq, List.flatten_append,
      flipSufSeq_cons, flipSufSeq_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      sflp_tripartition_right hpq hftri, htri.mflp_flip hpq, htri.2.2.1.flp_flp hpq,
      List.append_assoc]
  have hff_t : (flipAffixSeq p q false [flp p q t]).flatten = t := by
    have htwo := hc.isTwoWayBorder (inPair_isAnyBorder hft_in)
    rw [flipAffixSeq_false, flipSufSeq_cons, flipSufSeq_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, ← htwo.flp_eq_sflp, hft_flp]
  rw [hfQ₁, hff_t, Nat.sub_zero, Nat.sub_zero, hm_len,
    wordSlice_mid_append3 Y.flatten β γ, ← hb₀_len, ht_β₀] at hsub3
  exact hne_β hsub3

private lemma dual_no_tightSufSeq_past {p q α β γ γ₀ β₀ α₀ : List A} {Y Z S : List (List A)}
    {bS eS : ℕ} (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀)
    (hSt : IsTightSufSeq p q S)
    (hS_sl : IsSliceAt ((flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten)
      S.flatten bS eS)
    (hinter : SliceIntersect 0 Y.flatten.length bS eS) :
    eS ≤ Y.flatten.length := by
  by_contra h_gt
  have hpq : p.length = q.length := hc.length_eq
  have hbn : β ≠ [] := hcb.beta_ne_nil
  have hb₀_len : β₀.length = β.length := hdb.2.1.length_beta0 hpq
  have hne_β : β ≠ β₀ := dual_bridge_beta_ne_beta0 hc hcb hdb
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω' := Y' ++ β₀ ++ Z'
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hz_len : Z'.length = Z.flatten.length := length_flatten_flipPreSeq hpq Z
  have hy_gt : Y.flatten.length < eS := Nat.lt_of_not_ge h_gt
  rw [sliceIntersect_iff] at hinter
  have hbS_lt : bS < Y.flatten.length := by omega
  have hY'_sl : IsSliceAt Ω' Y' 0 Y.flatten.length := by
    refine ⟨Nat.zero_le _, by simp [Ω', hy_len], ?_⟩
    rw [wordSlice_left_append3 Y' β₀ Z' (by omega), ← hy_len, wordSlice_zero_left,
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
  have hk_end_gt_b0 : Y.flatten.length + β₀.length < affixElemEnd bS S k := by
    by_contra hle_b0
    exact dual_no_short_tightSufSeq hc hYt hcb hdb (isTightSufSeq_take hSt (by omega))
      hSk1_sl hbS_lt hk_end_gt (Nat.le_of_not_gt hle_b0)
  by_cases hk0 : k = 0
  · subst hk0
    have hs0_in : InPair p q S[0] := hSt.1.head_inPair hk
    have hs0_sl : IsSliceAt Ω' S[0] bS (bS + S[0].length) := by
      simpa [affixElemStart_zero, affixElemEnd_eq_add hk] using isSliceAt_affixElem hS_sl hk
    rw [affixElemEnd_eq_add hk, affixElemStart_zero] at hk_end_gt_b0
    exact dual_false_of_slice_intersect_both hc hcb hdb hs0_in hs0_sl
      (by dsimp only [Y', Z', Ω'] at *; rw [sliceIntersect_iff]; omega)
      (by
        have := hs0_sl.2.1
        dsimp only [Y', Z', Ω'] at *; rw [sliceIntersect_iff]; omega)
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hbSk_le : affixElemStart bS S k ≤ Y.flatten.length := by
      rw [show k = (k - 1) + 1 by omega, affixElemStart_succ]
      exact hk_min (k - 1) (by omega)
    set bSk := affixElemStart bS S k
    rcases eq_or_lt_of_le hbSk_le with hbSk_eq | hbSk_lt
    · exact dual_case2_boundary hc hYt hZt hcb hdb hSt hS_sl hk_pos hk hk_end_gt_b0 hbSk_eq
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
        exact dual_false_of_slice_intersect_both hc hcb hdb ht_in ht_sl
          (by dsimp only [Y', Z', Ω'] at *; rw [sliceIntersect_iff, ht_len]; omega)
          (by
            have := ht_sl.2.1; rw [ht_len] at this
            dsimp only [Y', Z', Ω'] at *; rw [sliceIntersect_iff, ht_len]; omega)

/-- Step 3 of `lem-IsolatedAfterBridgeFlip` (`L5894–5991`): when `(α, β, γ)` is a dual bridge with
counterpart `(γ₀, β₀, α₀)` for tight capped-bridged `(Y, Z)` inside `Y_C ++ β ++ Z_C`, both `Y'`
and `Z'` are capped inside `Y'_C ++ β₀ ++ Z'_C`. -/
theorem capped_after_bridge_flip_dual {p q α β γ γ₀ β₀ α₀ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    let Ω' := (flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten
    IsCappedSufSeq p q Ω' (flipSufSeq p q Y) 0 (flipSufSeq p q Y).flatten.length ∧
    IsCappedPreSeq p q Ω' (flipPreSeq p q Z)
      ((flipSufSeq p q Y).flatten.length + β₀.length) Ω'.length := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have hy_len : (flipSufSeq p q Y).flatten.length = Y.flatten.length :=
    length_flatten_flipSufSeq hpq Y
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have hleft : ∀ {p' q' α' β' γ' γ₀' β₀' α₀' : List A} {Y₀ Z₀ : List (List A)},
      IsCompatible p' q' → IsTightSufSeq p' q' Y₀ → IsTightPreSeq p' q' Z₀ →
      IsCappedBridgedWith p' q' (Y₀.flatten ++ β' ++ Z₀.flatten) Y₀ Z₀
        0 Y₀.flatten.length (Y₀.flatten.length + β'.length)
        (Y₀.flatten ++ β' ++ Z₀.flatten).length α' β' γ' →
      IsDualBridgeWith p' q' Y₀ Z₀ α' β' γ' γ₀' β₀' α₀' →
      IsCappedSufSeq p' q'
        ((flipSufSeq p' q' Y₀).flatten ++ β₀' ++ (flipPreSeq p' q' Z₀).flatten)
        (flipSufSeq p' q' Y₀) 0 (flipSufSeq p' q' Y₀).flatten.length := by
    intro p' q' α' β' γ' γ₀' β₀' α₀' Y₀ Z₀ hc' hYt' hZt' hcb' hdb'
    have hpq' : p'.length = q'.length := hc'.length_eq
    set W₀' := (flipSufSeq p' q' Y₀).flatten ++ β₀' ++ (flipPreSeq p' q' Z₀).flatten
    have hy₀_len : (flipSufSeq p' q' Y₀).flatten.length = Y₀.flatten.length :=
      length_flatten_flipSufSeq hpq' Y₀
    have hz₀_len : (flipPreSeq p' q' Z₀).flatten.length = Z₀.flatten.length :=
      length_flatten_flipPreSeq hpq' Z₀
    have hb₀'_len : β₀'.length = β'.length := hdb'.2.1.length_beta0 hpq'
    have hβ'_lt : β'.length < p'.length := by
      have htri' := hcb'.2.2.2.2.2.2.1
      have hlen' := htri'.1.length_eq hpq'
      have ha' := List.length_pos_of_ne_nil htri'.alpha_ne_nil
      have hg' := List.length_pos_of_ne_nil htri'.gamma_ne_nil
      simp only [List.length_append] at hlen'; omega
    have hY₀'_sl : IsSliceAt W₀' (flipSufSeq p' q' Y₀).flatten
        0 (flipSufSeq p' q' Y₀).flatten.length := by
      refine ⟨Nat.zero_le _, by simp [W₀'], ?_⟩
      rw [wordSlice_left_append3 _ β₀' _ le_rfl, wordSlice_zero_left, List.take_length]
    refine ⟨⟨hYt'.1.flip hc', hY₀'_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    rw [hy₀_len] at hinter ⊢
    cases isPre
    · exact dual_no_tightSufSeq_past hc' hYt' hZt' hcb' hdb'
        ((isTightAffixSeq_false _ _ _).mp hR.1) hR.2 hinter
    · by_contra h_gt
      have hy_gt : Y₀.flatten.length < eR := Nat.lt_of_not_ge h_gt
      rw [sliceIntersect_iff] at hinter
      have hbR_lt : bR < Y₀.flatten.length := by omega
      have hRt := (isTightAffixSeq_true _ _ _).mp hR.1
      by_cases heR_le : eR ≤ Y₀.flatten.length + β₀'.length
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
        exact dual_no_short_tightSufSeq hc' hYt' hcb' hdb'
          (isTightSufSeq_singleton hpq' hrn_in (hRt.1.get_ne_nil hn_lt))
          ⟨hrn_sl.1, hrn_sl.2.1, by rw [List.flatten_singleton]; exact hrn_sl.2.2⟩
          hbRn_lt hy_gt heR_le
      · set U₀ := Y₀.flatten ++ β' ++ Z₀.flatten
        have hU₀_rev : U₀.reverse =
            (revWordSeq Z₀).flatten ++ β'.reverse ++ (revWordSeq Y₀).flatten := by
          simp [U₀, List.append_assoc]
        have hW₀'_rev : W₀'.reverse =
            (flipSufSeq p'.reverse q'.reverse (revWordSeq Z₀)).flatten ++ β₀'.reverse ++
              (flipPreSeq p'.reverse q'.reverse (revWordSeq Y₀)).flatten := by
          dsimp only [W₀']
          rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq,
            flatten_revWordSeq]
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
        have hRr_sl : IsSliceAt
            ((flipSufSeq p'.reverse q'.reverse (revWordSeq Z₀)).flatten ++ β₀'.reverse ++
              (flipPreSeq p'.reverse q'.reverse (revWordSeq Y₀)).flatten)
            (revWordSeq R).flatten (W₀'.length - eR) (W₀'.length - bR) := by
          rw [← hW₀'_rev, flatten_revWordSeq]; exact hR.2.reverse
        have hW₀'_len : W₀'.length = Y₀.flatten.length + β₀'.length + Z₀.flatten.length := by
          dsimp only [W₀']
          rw [List.length_append, List.length_append, hy₀_len, hz₀_len]
        have heR_le_W : eR ≤ W₀'.length := hR.2.2.1
        have hinter_r : SliceIntersect 0 (revWordSeq Z₀).flatten.length
            (W₀'.length - eR) (W₀'.length - bR) := by
          rw [sliceIntersect_iff, flatten_revWordSeq, List.length_reverse]; omega
        have hle_r := dual_no_tightSufSeq_past hc'.reverse
          (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt')
          (isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt'))
          hcb_r hdb'.reverse (isTightPreSeq_iff_isTightSufSeq_reverse.mp hRt) hRr_sl hinter_r
        rw [flatten_revWordSeq, List.length_reverse] at hle_r; omega
  refine ⟨hleft hc hYt hZt hcb hdb, ?_⟩
  set Ω := Y.flatten ++ β ++ Z.flatten
  set Ω' := (flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten
  have hΩ_rev : Ω.reverse = (revWordSeq Z).flatten ++ β.reverse ++ (revWordSeq Y).flatten := by
    simp [Ω, List.append_assoc]
  have hΩ'_rev : Ω'.reverse =
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ β₀.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten := by
    dsimp only [Ω']
    rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq, flatten_revWordSeq]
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
  have hcap_r := hleft hc.reverse
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt)
    (isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt))
    hcb_r hdb.reverse
  have hΩ'_len : Ω'.length = Y.flatten.length + β₀.length + Z.flatten.length := by
    dsimp only [Ω']
    rw [List.length_append, List.length_append, hy_len, hz_len]
  rw [← hΩ'_rev, ← revWordSeq_flipPreSeq, flatten_revWordSeq, List.length_reverse, hz_len,
    show Z.flatten.length =
      Ω'.length - ((flipSufSeq p q Y).flatten.length + β₀.length) by
      rw [hy_len]; omega,
    show (0 : ℕ) = Ω'.length - Ω'.length by omega] at hcap_r
  exact (isCappedPreSeq_reverse_iff (Ω := Ω') (by rw [hy_len]; omega) le_rfl).mp hcap_r

/-- Unified statement of Lemma `lem-IsolatedAfterBridgeFlip` (`L5790–5991`) in terms of
`bridgeFlipGap`: bridge-flipping a tight capped-bridged pair `(Y, Z)` keeps `Y'` and `Z'` capped
inside `Y'_C ++ bridgeFlipGap p q Y Z α β γ ++ Z'_C`. -/
theorem capped_after_bridge_flip {p q α β γ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ) :
    let β' := bridgeFlipGap p q Y Z α β γ
    let Ω' := (flipSufSeq p q Y).flatten ++ β' ++ (flipPreSeq p q Z).flatten
    IsCappedSufSeq p q Ω' (flipSufSeq p q Y) 0 (flipSufSeq p q Y).flatten.length ∧
    IsCappedPreSeq p q Ω' (flipPreSeq p q Z)
      ((flipSufSeq p q Y).flatten.length + β'.length) Ω'.length := by
  dsimp only
  by_cases hd : IsDualBridge p q Y Z α β γ
  · rcases hd with ⟨γ₀, β₀, α₀, hdb⟩
    rw [hdb.bridgeFlipGap_eq hc hcb.beta_ne_nil]
    exact capped_after_bridge_flip_dual hc hYt hZt hcb hdb
  · rw [bridgeFlipGap_of_not_dual hd]
    exact capped_after_bridge_flip_nondual hc hYt hZt hcb hd

end DualBridgeFlip

section BridgeAfterBridgeFlip

variable {A : Type*}

private lemma swap_dir_of_capped_gap {p q β₁ β₂ : List A} {Y Z : List (List A)} {i : ℕ}
    {tag : Bool} (hc : IsCompatible p q) (hβ_len : β₁.length = β₂.length)
    (hβ_lt : β₁.length < p.length)
    (hYcap : IsCappedSufSeq p q (Y.flatten ++ β₁ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZcap : IsCappedPreSeq p q (Y.flatten ++ β₁ ++ Z.flatten) Z
      (Y.flatten.length + β₁.length) (Y.flatten ++ β₁ ++ Z.flatten).length)
    (hs : IsSliceAt (Y.flatten ++ β₁ ++ Z.flatten) (pickPair p q tag)
      i (i + (pickPair p q tag).length)) :
    IsSliceAt ((flipSufSeq p q Y).flatten ++ β₂ ++ (flipPreSeq p q Z).flatten)
      (pickPair p q (!tag)) i (i + (pickPair p q (!tag)).length) := by
  have hpq : p.length = q.length := hc.length_eq
  set U := Y.flatten ++ β₁ ++ Z.flatten
  set U' := (flipSufSeq p q Y).flatten ++ β₂ ++ (flipPreSeq p q Z).flatten
  have hy_len : (flipSufSeq p q Y).flatten.length = Y.flatten.length :=
    length_flatten_flipSufSeq hpq Y
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have ht_len : (pickPair p q tag).length = p.length := length_pickPair hpq tag
  have ht'_len : (pickPair p q (!tag)).length = p.length := length_pickPair hpq (!tag)
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hYcap.1.1.p_ne_nil
  have ht_ne : pickPair p q tag ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases hi_lt : i < Y.flatten.length
  · have hi_end_le : i + p.length ≤ Y.flatten.length := by
      have ht_tight : IsTightAffixSeqAt p q U false [pickPair p q tag] i (i + p.length) :=
        ⟨(isTightAffixSeq_false _ _ _).mpr
          (isTightSufSeq_singleton hpq (inPair_pickPair p q tag) ht_ne),
          by rw [List.flatten_singleton, ← ht_len]; exact hs⟩
      exact hYcap.2 false [pickPair p q tag] i (i + p.length) ht_tight
        (by rw [sliceIntersect_iff]; omega)
    have hs_Y : IsSliceAt Y.flatten (pickPair p q tag) i (i + (pickPair p q tag).length) := by
      refine ⟨hs.1, by omega, ?_⟩
      exact (wordSlice_left_append3 Y.flatten β₁ Z.flatten (by omega)).symm.trans hs.2.2
    have hs_Y' := ((hYcap.1.1.swap hc).2 i tag).mp hs_Y
    refine ⟨hs_Y'.1, by
      rw [List.length_append, List.length_append, hy_len, ht'_len]; omega, ?_⟩
    exact (wordSlice_left_append3 (flipSufSeq p q Y).flatten β₂ (flipPreSeq p q Z).flatten
      (by omega)).trans hs_Y'.2.2
  · have hi_ge_z : Y.flatten.length + β₁.length ≤ i := by
      have ht_tight : IsTightAffixSeqAt p q U true [pickPair p q tag] i (i + p.length) :=
        ⟨(isTightAffixSeq_true _ _ _).mpr
          (isTightPreSeq_singleton hpq (inPair_pickPair p q tag) ht_ne),
          by rw [List.flatten_singleton, ← ht_len]; exact hs⟩
      have he_le_U : i + p.length ≤ U.length := by rw [← ht_len]; exact hs.2.1
      exact hZcap.2 true [pickPair p q tag] i (i + p.length) ht_tight
        (by rw [sliceIntersect_iff]; omega)
    let j := i - (Y.flatten.length + β₁.length)
    have hs_Z : IsSliceAt Z.flatten (pickPair p q tag) j (j + (pickPair p q tag).length) := by
      refine ⟨Nat.le_add_right _ _, by
          have := hs.2.1
          rw [List.length_append, List.length_append, ht_len] at this; rw [ht_len]; omega, ?_⟩
      have hr := wordSlice_right_append3 Y.flatten β₁ Z.flatten j (j + (pickPair p q tag).length)
      rw [show Y.flatten.length + β₁.length + j = i by omega,
        show Y.flatten.length + β₁.length + (j + (pickPair p q tag).length) =
          i + (pickPair p q tag).length by omega] at hr
      exact hr.symm.trans hs.2.2
    have hs_Z' := ((hZcap.1.1.swap hc).2 j tag).mp hs_Z
    refine ⟨Nat.le_add_right _ _, by
        have := hs_Z'.2.1
        rw [List.length_append, List.length_append, hy_len, ← hβ_len, hz_len, ht'_len]
        rw [ht'_len, hz_len] at this; omega, ?_⟩
    have hr := wordSlice_right_append3 (flipSufSeq p q Y).flatten β₂ (flipPreSeq p q Z).flatten
      j (j + (pickPair p q (!tag)).length)
    rw [hy_len, ← hβ_len, show Y.flatten.length + β₁.length + j = i by omega,
      show Y.flatten.length + β₁.length + (j + (pickPair p q (!tag)).length) =
        i + (pickPair p q (!tag)).length by omega] at hr
    exact hr.trans hs_Z'.2.2

private lemma swap_of_capped_gap {p q β₁ β₂ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hβ_len : β₁.length = β₂.length) (hβ_lt : β₁.length < p.length)
    (hYcap : IsCappedSufSeq p q (Y.flatten ++ β₁ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZcap : IsCappedPreSeq p q (Y.flatten ++ β₁ ++ Z.flatten) Z
      (Y.flatten.length + β₁.length) (Y.flatten ++ β₁ ++ Z.flatten).length)
    (hY'cap : IsCappedSufSeq p q
      ((flipSufSeq p q Y).flatten ++ β₂ ++ (flipPreSeq p q Z).flatten)
      (flipSufSeq p q Y) 0 (flipSufSeq p q Y).flatten.length)
    (hZ'cap : IsCappedPreSeq p q
      ((flipSufSeq p q Y).flatten ++ β₂ ++ (flipPreSeq p q Z).flatten)
      (flipPreSeq p q Z) ((flipSufSeq p q Y).flatten.length + β₂.length)
      ((flipSufSeq p q Y).flatten ++ β₂ ++ (flipPreSeq p q Z).flatten).length) :
    IsPqSwap p q (Y.flatten ++ β₁ ++ Z.flatten)
      ((flipSufSeq p q Y).flatten ++ β₂ ++ (flipPreSeq p q Z).flatten) := by
  have hpq : p.length = q.length := hc.length_eq
  refine ⟨by simp [length_flatten_flipSufSeq hpq, length_flatten_flipPreSeq hpq, hβ_len],
    fun i tag ↦ ⟨swap_dir_of_capped_gap hc hβ_len hβ_lt hYcap hZcap, fun hs' ↦ ?_⟩⟩
  have hres := swap_dir_of_capped_gap hc hβ_len.symm (hβ_len ▸ hβ_lt) hY'cap hZ'cap hs'
  rwa [hYcap.1.1.flipSufSeq_flipSufSeq, hZcap.1.1.flipPreSeq_flipPreSeq, Bool.not_not] at hres

/-- Part (a) of Lemma `lem-bridgeAfterbridgeflip` (`L6020–6035`, `L6055–6093`) for tight `Y, Z`:
if `(Y, Z)` is capped-bridged inside `Y_C ++ β ++ Z_C` via a non-dual bridge `(α, β, γ)`, then
`Y_C ++ β ++ Z_C` and `Y'_C ++ mflp β ++ Z'_C` are `{p, q}`-swaps of each other, `(flp α, mflp β,
flp γ)` is a non-dual bridge from `Y'` to `Z'`, and `(Y', Z')` is capped-bridged inside
`Y'_C ++ mflp β ++ Z'_C`. -/
theorem bridge_after_bridge_flip_nondual {p q α β γ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hnot_dual : ¬ IsDualBridge p q Y Z α β γ) :
    let mb := mflp p q α β γ
    let Ω := Y.flatten ++ β ++ Z.flatten
    let Ω' := (flipSufSeq p q Y).flatten ++ mb ++ (flipPreSeq p q Z).flatten
    IsPqSwap p q Ω Ω' ∧
    IsBridge p q (flipSufSeq p q Y) (flipPreSeq p q Z) (flp p q α) mb (flp p q γ) ∧
    ¬ IsDualBridge p q (flipSufSeq p q Y) (flipPreSeq p q Z) (flp p q α) mb (flp p q γ) ∧
    IsCappedBridgedWith p q Ω' (flipSufSeq p q Y) (flipPreSeq p q Z)
      0 (flipSufSeq p q Y).flatten.length
      ((flipSufSeq p q Y).flatten.length + mb.length) Ω'.length
      (flp p q α) mb (flp p q γ) := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have htri := hcb.2.2.2.2.2.2.1
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  have hβ_lt : β.length < p.length := by
    have hlen := htri.1.length_eq hpq
    have ha := List.length_pos_of_ne_nil htri.alpha_ne_nil
    have hg := List.length_pos_of_ne_nil htri.gamma_ne_nil
    simp only [List.length_append] at hlen; omega
  obtain ⟨hY'cap, hZ'cap⟩ := capped_after_bridge_flip_nondual hc hYt hZt hcb hnot_dual
  have hswap := swap_of_capped_gap hc hm_len.symm hβ_lt hcb.1 hcb.2.1 hY'cap hZ'cap
  have hbr' := hcb.2.2.2.2.flip hc
  have hnd' : ¬ IsDualBridge p q (flipSufSeq p q Y) (flipPreSeq p q Z)
      (flp p q α) (mflp p q α β γ) (flp p q γ) := by
    rintro ⟨γ₁, β₁, α₁, hdb'⟩
    have hm_ne : mflp p q α β γ ≠ [] :=
      List.ne_nil_of_length_pos (hm_len ▸ List.length_pos_of_ne_nil hcb.beta_ne_nil)
    obtain ⟨bt, t, ht_in, hs_t, hinter_Y, hinter_Z⟩ :=
      (dual_bridge_iff hc hbr' hm_ne).mpr ⟨γ₁, β₁, α₁, hdb'⟩
    rw [hYt.1.flipSufSeq_flipSufSeq] at hinter_Y
    rw [hYt.1.flipSufSeq_flipSufSeq, hZt.1.flipPreSeq_flipPreSeq, htri.mflp_flip hpq]
      at hs_t hinter_Z
    have ht_len : t.length = p.length := ht_in.length_eq hpq
    have ht_tight : IsTightAffixSeqAt p q (Y.flatten ++ β ++ Z.flatten) false [t]
        bt (bt + t.length) :=
      ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht_in
        (List.ne_nil_of_length_pos (ht_len ▸ List.length_pos_of_ne_nil hYt.1.p_ne_nil))),
        by rwa [List.flatten_singleton]⟩
    have hle := hcb.1.2 false [t] bt (bt + t.length) ht_tight hinter_Y
    rw [sliceIntersect_iff] at hinter_Z; omega
  have hsl_mb : IsSliceAt
      ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten)
      (mflp p q α β γ) (flipSufSeq p q Y).flatten.length
      ((flipSufSeq p q Y).flatten.length + (mflp p q α β γ).length) :=
    ⟨Nat.le_add_right _ _,
      by rw [List.length_append, List.length_append]; exact Nat.le_add_right _ _,
      wordSlice_mid_append3 _ _ _⟩
  exact ⟨hswap, hbr', hnd', hY'cap, hZ'cap, Nat.le_add_right _ _, hsl_mb, hbr'⟩

/-- Part (b) of Lemma `lem-bridgeAfterbridgeflip` (`L6039–6049`, `L6101–6128`) for tight `Y, Z`:
if `(Y, Z)` is capped-bridged inside `Y_C ++ β ++ Z_C` via a dual bridge `(α, β, γ)` with
counterpart `(γ₀, β₀, α₀)`, then `Y_C ++ β ++ Z_C` and `Y'_C ++ β₀ ++ Z'_C` are `{p, q}`-swaps of
each other, `(γ₀, β₀, α₀)` is a dual bridge from `Y'` to `Z'` with counterpart `(α, β, γ)`, and
`(Y', Z')` is capped-bridged inside `Y'_C ++ β₀ ++ Z'_C`. -/
theorem bridge_after_bridge_flip_dual {p q α β γ γ₀ β₀ α₀ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ)
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    let Ω := Y.flatten ++ β ++ Z.flatten
    let Ω' := (flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten
    IsPqSwap p q Ω Ω' ∧
    IsDualBridgeWith p q (flipSufSeq p q Y) (flipPreSeq p q Z) γ₀ β₀ α₀ α β γ ∧
    IsCappedBridgedWith p q Ω' (flipSufSeq p q Y) (flipPreSeq p q Z)
      0 (flipSufSeq p q Y).flatten.length
      ((flipSufSeq p q Y).flatten.length + β₀.length) Ω'.length
      γ₀ β₀ α₀ := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have htri := hcb.2.2.2.2.2.2.1
  have hb₀_len : β₀.length = β.length := hdb.2.1.length_beta0 hpq
  have hβ_lt : β.length < p.length := by
    have hlen := htri.1.length_eq hpq
    have ha := List.length_pos_of_ne_nil htri.alpha_ne_nil
    have hg := List.length_pos_of_ne_nil htri.gamma_ne_nil
    simp only [List.length_append] at hlen; omega
  obtain ⟨hY'cap, hZ'cap⟩ := capped_after_bridge_flip_dual hc hYt hZt hcb hdb
  have hswap := swap_of_capped_gap hc hb₀_len.symm hβ_lt hcb.1 hcb.2.1 hY'cap hZ'cap
  have hdb' := hdb.counterpart hc
  have hsl_b0 : IsSliceAt
      ((flipSufSeq p q Y).flatten ++ β₀ ++ (flipPreSeq p q Z).flatten)
      β₀ (flipSufSeq p q Y).flatten.length ((flipSufSeq p q Y).flatten.length + β₀.length) :=
    ⟨Nat.le_add_right _ _,
      by rw [List.length_append, List.length_append]; exact Nat.le_add_right _ _,
      wordSlice_mid_append3 _ _ _⟩
  exact ⟨hswap, hdb', hY'cap, hZ'cap, Nat.le_add_right _ _, hsl_b0, hdb'.1⟩

/-- Unified `bridgeFlipGap` formulation of `lem-bridgeAfterbridgeflip` and its involutive
round-trip (`L6462–6479`): bridge-flipping a tight capped-bridged pair `(Y, Z)` via
`β' := bridgeFlipGap p q Y Z α β γ` yields a `{p, q}`-swap `Ω' = Y'_C ++ β' ++ Z'_C` in which
`(Y', Z')` is capped-bridged via `(α', β', γ')` whose `bridgeFlipGap` returns `β`! -/
theorem bridge_after_bridgeFlipGap {p q α β γ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q (Y.flatten ++ β ++ Z.flatten) Y Z
      0 Y.flatten.length (Y.flatten.length + β.length)
      (Y.flatten ++ β ++ Z.flatten).length α β γ) :
    let β' := bridgeFlipGap p q Y Z α β γ
    let Ω := Y.flatten ++ β ++ Z.flatten
    let Ω' := (flipSufSeq p q Y).flatten ++ β' ++ (flipPreSeq p q Z).flatten
    IsPqSwap p q Ω Ω' ∧
    ∃ α' γ' : List A,
      IsCappedBridgedWith p q Ω' (flipSufSeq p q Y) (flipPreSeq p q Z)
        0 (flipSufSeq p q Y).flatten.length
        ((flipSufSeq p q Y).flatten.length + β'.length) Ω'.length
        α' β' γ' ∧
      bridgeFlipGap p q (flipSufSeq p q Y) (flipPreSeq p q Z) α' β' γ' = β := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have hbn : β ≠ [] := hcb.beta_ne_nil
  by_cases hd : IsDualBridge p q Y Z α β γ
  · rcases hd with ⟨γ₀, β₀, α₀, hdb⟩
    have hbg := hdb.bridgeFlipGap_eq hc hbn
    rw [hbg]
    obtain ⟨hswap, hdb', hcb'⟩ := bridge_after_bridge_flip_dual hc hYt hZt hcb hdb
    have hbn₀ : β₀ ≠ [] := hcb'.beta_ne_nil
    exact ⟨hswap, γ₀, α₀, hcb', hdb'.bridgeFlipGap_eq hc hbn₀⟩
  · have hbg := bridgeFlipGap_of_not_dual hd
    rw [hbg]
    obtain ⟨hswap, _, hnd', hcb'⟩ := bridge_after_bridge_flip_nondual hc hYt hZt hcb hd
    exact ⟨hswap, flp p q α, flp p q γ, hcb',
      (bridgeFlipGap_of_not_dual hnd').trans (hcb.2.2.2.2.2.2.1.mflp_flip hpq)⟩

end BridgeAfterBridgeFlip

end Papers.arxiv_2610_31967
