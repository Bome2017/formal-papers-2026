module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.OverlappingBridges
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Blocked Sequences After Flipping

This module formalizes `HasNoAffixSeq` and Lemma `lem-blockedAfterYZFlip` (parts (a) and (b) and
the right-to-left dual of (b)) from Section 6 of Ramin Naimi, *Swapping compatible words*
(`arXiv:2610.31967`), together with the non-tight counterexample
`blockedAfterFlip_counterexample_nonTight`.

## Main declarations

- `Papers.arxiv_2610_31967.HasNoAffixSeq`: word containing no `{p, q}`-affix sequence.
- `Papers.arxiv_2610_31967.blocked_after_yz_flip`: `lem-blockedAfterYZFlip`(a).
- `Papers.arxiv_2610_31967.blocked_after_y_flip`: `lem-blockedAfterYZFlip`(b).
- `Papers.arxiv_2610_31967.blocked_after_z_flip`: right-to-left dual of (b).
- `Papers.arxiv_2610_31967.blockedAfterFlip_counterexample_nonTight`: non-tight counterexample.

## Source correspondence

- `lem-blockedAfterYZFlip` (`L5598–5758`) -> `Papers.arxiv_2610_31967.blocked_after_yz_flip`,
  `Papers.arxiv_2610_31967.blocked_after_y_flip`,
  `Papers.arxiv_2610_31967.blocked_after_z_flip`

## Formalization Notes

- **Tightness of `Y, Z` in `lem-blockedAfterYZFlip` (`L5598–5606`)**: Without `IsTightSufSeq` and
  `IsTightPreSeq`, a non-tight `Y` can be blocked inside `Y_C ++ δ` while `Y'` fails to be capped
  inside `Y'_C ++ δ` (`blockedAfterFlip_counterexample_nonTight`).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section BlockedAfterFlip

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

/-- `δ` contains no `{p, q}`-affix sequence (`L5602`). -/
def HasNoAffixSeq (p q δ : List A) : Prop :=
  ¬ ∃ isPre S b e, IsAffixSeqAt p q δ isPre S b e

lemma hasNoAffixSeq_def (p q δ : List A) :
    HasNoAffixSeq p q δ = ¬ ∃ isPre S b e, IsAffixSeqAt p q δ isPre S b e := rfl

lemma HasNoAffixSeq.symm {p q δ : List A} (h : HasNoAffixSeq p q δ) : HasNoAffixSeq q p δ := by
  rintro ⟨isPre, S, b, e, hS, hsl⟩; exact h ⟨isPre, S, b, e, hS.symm, hsl⟩

lemma hasNoAffixSeq_reverse_iff {p q δ : List A} :
    HasNoAffixSeq p.reverse q.reverse δ.reverse ↔ HasNoAffixSeq p q δ := by
  constructor
  · intro hr ⟨isPre, S, b, e, hS⟩
    exact hr ⟨!isPre, revWordSeq S, δ.length - e, δ.length - b,
      (isAffixSeqAt_reverse_iff hS.2.1 hS.2.2.1).mpr hS⟩
  · intro h ⟨isPre, Sr, br, er, hSr⟩
    have h1 := (isAffixSeqAt_reverse_iff (p := p.reverse) (q := q.reverse) (Ω := δ.reverse)
      hSr.2.1 hSr.2.2.1).mpr hSr
    simp only [List.reverse_reverse, List.length_reverse] at h1
    exact h ⟨!isPre, revWordSeq Sr, δ.length - er, δ.length - br, h1⟩

/-- Equivalence between containing no `{p, q}`-affix sequence and containing no slice in `{p, q}`
(whenever `|p| = |q|` and `p ≠ []`). -/
lemma hasNoAffixSeq_iff_no_inPair {p q δ : List A} (hpq : p.length = q.length) (hp : p ≠ []) :
    HasNoAffixSeq p q δ ↔ ∀ b t, InPair p q t → ¬ IsSliceAt δ t b (b + t.length) := by
  constructor
  · intro h b t ht hsl
    have ht_ne : t ≠ [] :=
      List.ne_nil_of_length_pos (ht.length_eq hpq ▸ List.length_pos_of_ne_nil hp)
    exact h ⟨false, [t], b, b + t.length,
      (isAffixSeq_false _ _ _).mpr (isSufSeq_singleton hpq ht ht_ne),
      by simpa [List.flatten_singleton] using hsl⟩
  · rintro hno ⟨isPre, S, b, e, hS, hsl⟩
    cases isPre
    · have hS' := (isAffixSeq_false _ _ _).mp hS
      have h0 := hS'.pos_length
      have hs0 : IsSliceAt δ S[0] b (b + S[0].length) := by
        simpa [affixElemStart_zero, affixElemEnd_eq_add h0] using isSliceAt_affixElem hsl h0
      exact hno b S[0] (hS'.head_inPair h0) hs0
    · have hS' := (isAffixSeq_true _ _ _).mp hS
      have hlast : S.length - 1 < S.length := Nat.sub_lt hS'.pos_length Nat.zero_lt_one
      have hsl_l := isSliceAt_affixElem hsl hlast
      rw [affixElemEnd_eq_add hlast] at hsl_l
      exact hno (affixElemStart b S (S.length - 1)) S[S.length - 1]
        (hS'.last_inPair hS'.pos_length) hsl_l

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

private lemma isSuffix_of_le_local {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  have hbl := hb.length_le
  rw [List.suffix_iff_eq_drop] at ha hb ⊢
  have hdr := congrArg (List.drop (b.length - a.length)) hb
  rw [List.drop_drop, show c.length - b.length + (b.length - a.length) =
      c.length - a.length by omega] at hdr
  exact ha.trans hdr.symm

/-- Shared core for Step 1 Case 1 of `lem-blockedAfterYZFlip` (parts (a) and (b)): if `Ω'` begins
with `(flipSufSeq p q Y).flatten` of length `yLen` (`Y` tight), no `t ∈ {p, q}` inside `Ω'`
crosses `yLen`, and no nonempty proper `{p, q}`-suffix `w` starting at `yLen` in `Ω'` makes
`Y.flatten ++ w` end with `{p, q}`, then no tight `{p, q}`-suffix sequence `S` inside `Ω'`
intersects `[0, yLen)` and ends strictly after `yLen`. -/
private lemma no_tightSufSeq_past_flip {p q Ω' : List A} {Y S : List (List A)} {bS eS : ℕ}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y)
    (hY'_sl : IsSliceAt Ω' (flipSufSeq p q Y).flatten 0 Y.flatten.length)
    (hno_cross : ∀ bt t, InPair p q t → IsSliceAt Ω' t bt (bt + t.length) →
      ¬ (bt < Y.flatten.length ∧ Y.flatten.length < bt + t.length))
    (hno_after : ∀ w, w ≠ [] → w.length < p.length → (w <:+ p ∨ w <:+ q) →
      IsSliceAt Ω' w Y.flatten.length (Y.flatten.length + w.length) →
      (p <:+ Y.flatten ++ w ∨ q <:+ Y.flatten ++ w) → False)
    (hSt : IsTightSufSeq p q S) (hS_sl : IsSliceAt Ω' S.flatten bS eS)
    (hinter : SliceIntersect 0 Y.flatten.length bS eS) :
    eS ≤ Y.flatten.length := by
  by_contra h_gt
  have hpq : p.length = q.length := hc.length_eq
  set yLen := Y.flatten.length
  have hy_gt : yLen < eS := Nat.lt_of_not_ge h_gt
  rw [sliceIntersect_iff] at hinter
  have hbS_lt : bS < yLen := by omega
  have hS_last_end : affixElemEnd bS S (S.length - 1) = eS := by
    rw [affixElemEnd_def, sufSeqElemEnd_def,
      show S.length - 1 + 1 = S.length by have := hSt.1.pos_length; omega, List.take_length]
    exact hS_sl.end_eq.symm
  obtain ⟨k, hk, hk_end_gt, hk_min⟩ := exists_min_elem_past hSt.1.ne_nil hS_last_end hy_gt
  by_cases hk0 : k = 0
  · subst hk0
    have hs0_in : InPair p q S[0] := hSt.1.head_inPair hk
    have hs0_sl : IsSliceAt Ω' S[0] bS (bS + S[0].length) := by
      simpa [affixElemStart_zero, affixElemEnd_eq_add hk] using isSliceAt_affixElem hS_sl hk
    rw [affixElemEnd_eq_add hk, affixElemStart_zero] at hk_end_gt
    exact hno_cross bS S[0] hs0_in hs0_sl ⟨hbS_lt, hk_end_gt⟩
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hbSk_le : affixElemStart bS S k ≤ yLen := by
      rw [show k = (k - 1) + 1 by omega, affixElemStart_succ]
      exact hk_min (k - 1) (by omega)
    set bSk := affixElemStart bS S k
    have hSk_take_sl : IsSliceAt Ω' (S.take k).flatten bS bSk := by
      refine ⟨by dsimp only [bSk]; rw [affixElemStart_def]; exact Nat.le_add_right _ _,
        hbSk_le.trans hY'_sl.2.1, ?_⟩
      have hsp : (S.take k).flatten ++ (S.drop k).flatten = S.flatten := by
        rw [← List.flatten_append, List.take_append_drop]
      have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := eS)
        (i := 0) (j := (S.take k).flatten.length)
        (by rw [hS_sl.end_eq, ← hsp, List.length_append]; omega)
      rw [hS_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
      simpa [bSk, affixElemStart_def, sufSeqElemStart_def] using hw.symm
    rcases eq_or_lt_of_le hbSk_le with hbSk_eq | hbSk_lt
    · have hY'_at : IsSufSeqAt p q Ω' (flipSufSeq p q Y) 0 yLen := ⟨hYt.1.flip hc, hY'_sl⟩
      have hSk_at : IsSufSeqAt p q Ω' (S.take k) bS yLen :=
        ⟨hSt.1.take hk_pos, hbSk_eq ▸ hSk_take_sl⟩
      have hco := (sufSeqs_coflip hc hY'_at hSk_at).1
      rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_false,
        hYt.1.flipSufSeq_flipSufSeq, slicesCoflip_iff,
        Nat.max_eq_right (Nat.zero_le bS), Nat.min_self, Nat.sub_zero, Nat.sub_zero,
        Nat.sub_self, wordSlice_zero_left] at hco
      have hlen_fSk : (flipSufSeq p q (S.take k)).flatten.length = yLen - bS := by
        rw [length_flatten_flipSufSeq hpq, hSk_at.2.length_eq]
      rw [List.take_of_length_le hlen_fSk.le] at hco
      have hfSk_suf_Y : (flipSufSeq p q (S.take k)).flatten <:+ Y.flatten := by
        rw [← hco, wordSlice_length_right]; exact List.drop_suffix _ _
      have hs_k_sl : IsSliceAt Ω' S[k] yLen (yLen + S[k].length) := by
        have hs := isSliceAt_affixElem hS_sl hk
        rwa [affixElemEnd_eq_add hk, show affixElemStart bS S k = yLen from hbSk_eq] at hs
      have hext_Y : p <:+ Y.flatten ++ S[k] ∨ q <:+ Y.flatten ++ S[k] := by
        rcases hfSk_suf_Y with ⟨lY, hlY⟩
        rcases hSt.1.get_suffix_inPair hk_pos hk with ⟨ls, hls⟩ | ⟨ls, hls⟩
        · left; exact ⟨lY ++ ls, by simp [← hlY, ← hls, List.append_assoc]⟩
        · right; exact ⟨lY ++ ls, by simp [← hlY, ← hls, List.append_assoc]⟩
      exact hno_after S[k] (hSt.1.get_ne_nil hk) (hSt.1.get_lt_length hk_pos hk)
        (hSt.1.get_isSuffix hk) hs_k_sl hext_Y
    · have hy'_len_eq : (flipSufSeq p q Y).flatten.length = yLen := length_flatten_flipSufSeq hpq Y
      obtain ⟨m, hm, hsm_le, hbm_lt⟩ := exists_sufSeqElem_of_lt_flatten' Y hbSk_lt
      rcases eq_or_lt_of_le hsm_le with hsm_eq | hsm_lt
      · have hbSk_pos : p.length ≤ (S.take k).flatten.length := by
          have h0_lt : 0 < S.length := hSt.1.pos_length
          have hs0_len : S[0].length = p.length := (hSt.1.head_inPair h0_lt).length_eq hpq
          have hsp := List.take_append_drop 1 (S.take k)
          have h1 : (S.take k).take 1 = [S[0]] := by
            rcases S with _ | ⟨x, xs⟩
            · simp at h0_lt
            · cases k with
              | zero => omega
              | succ _ => simp
          have hf := congrArg List.flatten hsp
          rw [List.flatten_append, h1, List.flatten_singleton] at hf
          have hlen := congrArg List.length hf; rw [List.length_append, hs0_len] at hlen; omega
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hm_z : m = 0 := by omega
          rw [hm_z, sufSeqElemStart_zero] at hsm_eq
          have := List.length_pos_of_ne_nil hYt.1.p_ne_nil
          have := hSk_take_sl.length_eq; omega
        have hYm_sl : IsSliceAt Ω' (flipSufSeq p q (Y.take m)).flatten 0 bSk := by
          refine ⟨Nat.zero_le _, hbSk_lt.le.trans hY'_sl.2.1, ?_⟩
          have hw := wordSlice_wordSlice (w := Ω') (a := 0) (b := yLen) (i := 0) (j := bSk)
            (by omega)
          rw [Nat.zero_add, Nat.zero_add, hY'_sl.2.2, wordSlice_zero_left] at hw
          have hsp : (flipSufSeq p q (Y.take m)).flatten ++
              (flipSufSeq p q (Y.drop m)).flatten = (flipSufSeq p q Y).flatten := by
            rw [← List.flatten_append, ← flipSufSeq_append, List.take_append_drop]
          have hlen_m : (flipSufSeq p q (Y.take m)).flatten.length = bSk := by
            rw [length_flatten_flipSufSeq hpq, ← sufSeqElemStart_def, hsm_eq]
          rw [← hsp, List.take_left' hlen_m] at hw
          exact hw.symm
        have hYm_at : IsSufSeqAt p q Ω' (flipSufSeq p q (Y.take m)) 0 bSk :=
          ⟨(hYt.1.take hm_pos).flip hc, hYm_sl⟩
        have hSk_at : IsSufSeqAt p q Ω' (S.take k) bS bSk := ⟨hSt.1.take hk_pos, hSk_take_sl⟩
        have hco := (sufSeqs_coflip hc hYm_at hSk_at).1
        rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_false,
          (hYt.1.take hm_pos).flipSufSeq_flipSufSeq, slicesCoflip_iff,
          Nat.max_eq_right (Nat.zero_le bS), Nat.min_self, Nat.sub_zero, Nat.sub_zero,
          Nat.sub_self, wordSlice_zero_left] at hco
        have hlen_fSk : (flipSufSeq p q (S.take k)).flatten.length = bSk - bS := by
          rw [length_flatten_flipSufSeq hpq, hSk_take_sl.length_eq]
        rw [List.take_of_length_le hlen_fSk.le] at hco
        have hfSk_suf_Ym : (flipSufSeq p q (S.take k)).flatten <:+ (Y.take m).flatten := by
          have hlen_Ym : (Y.take m).flatten.length = bSk := by
            rw [← sufSeqElemStart_def, hsm_eq]
          rw [← hco, ← hlen_Ym, wordSlice_length_right]; exact List.drop_suffix _ _
        have hY'_suf := hYt.1.flip hc
        have hm_f : m < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
        have hext_m := hY'_suf.get_suffix_inPair hm_pos hm_f
        have hget_f : (flipSufSeq p q Y)[m] = sflp p q Y[m] := by simp [flipSufSeq_def]
        have htk_f : (flipSufSeq p q ((flipSufSeq p q Y).take m)).flatten =
            (Y.take m).flatten := by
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
          have he_le : sufSeqElemEnd Y m ≤ affixElemEnd bS S k :=
            (sufSeqElemEnd_le_flatten Y m).trans hk_end_gt.le
          have hsp := wordSlice_append_split Ω' hbm_lt.le he_le
          rw [hs_ym.2.2, hs_sk.2.2] at hsp
          exact ⟨_, hsp⟩
        have hym_lt_sk : Y[m].length < S[k].length := by
          have he_ym : sufSeqElemEnd Y m ≤ yLen := sufSeqElemEnd_le_flatten Y m
          rw [sufSeqElemEnd_eq_add hm, hsm_eq] at he_ym
          rw [affixElemEnd_eq_add hk] at hk_end_gt
          omega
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
      · have hY'_at : IsSufSeqAt p q Ω' (flipSufSeq p q Y) 0 yLen := ⟨hYt.1.flip hc, hY'_sl⟩
        have hS_at : IsSufSeqAt p q Ω' S bS eS := ⟨hSt.1, hS_sl⟩
        have hm_f : m < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
        have hov : SliceBeforeOverlap
            (affixElemStart 0 (flipSufSeq p q Y) m) (affixElemEnd 0 (flipSufSeq p q Y) m)
            (affixElemStart bS S k) (affixElemEnd bS S k) := by
          rw [sliceBeforeOverlap_iff, affixElemStart_flipSufSeq hpq, affixElemEnd_flipSufSeq hpq,
            affixElemStart_def, Nat.zero_add, affixElemEnd_def, Nat.zero_add]
          exact ⟨hsm_lt, hbm_lt, (sufSeqElemEnd_le_flatten Y m).trans hk_end_gt.le⟩
        obtain ⟨t, ht_in, ht_suf⟩ := (sufSeqs_coflip hc hY'_at hS_at).2.1 m k hm_f hk hov
        have ht_len : t.length = p.length := ht_in.length_eq hpq
        have hSk1_sl : IsSliceAt Ω' (S.take (k + 1)).flatten bS (affixElemEnd bS S k) := by
          refine ⟨by rw [affixElemEnd_def]; omega, (affixElemEnd_le hS_sl k).trans hS_sl.2.1, ?_⟩
          have hsp : (S.take (k + 1)).flatten ++ (S.drop (k + 1)).flatten = S.flatten := by
            rw [← List.flatten_append, List.take_append_drop]
          have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := eS)
            (i := 0) (j := (S.take (k + 1)).flatten.length)
            (by rw [hS_sl.end_eq, ← hsp, List.length_append]; omega)
          rw [hS_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
          simpa [affixElemEnd_def, sufSeqElemEnd_def] using hw.symm
        rcases ht_suf with ⟨lt, hlt_eq⟩
        have hlen_k1 := hSk1_sl.length_eq
        have ht_le : p.length ≤ affixElemEnd bS S k - bS := by
          have := congrArg List.length hlt_eq; rw [List.length_append, ht_len] at this; omega
        have ht_sl : IsSliceAt Ω' t (affixElemEnd bS S k - p.length) (affixElemEnd bS S k) := by
          refine ⟨by omega, (affixElemEnd_le hS_sl k).trans hS_sl.2.1, ?_⟩
          have hw := wordSlice_wordSlice (w := Ω') (a := bS) (b := affixElemEnd bS S k)
            (i := affixElemEnd bS S k - bS - p.length) (j := affixElemEnd bS S k - bS) (by omega)
          rw [hSk1_sl.2.2, ← hlen_k1, wordSlice_length_right, hlen_k1, ← hlt_eq,
            List.drop_left' (by
              have := congrArg List.length hlt_eq; rw [List.length_append, ht_len] at this; omega)]
            at hw
          simpa [show bS + (affixElemEnd bS S k - bS - p.length) =
              affixElemEnd bS S k - p.length by omega,
            show bS + (affixElemEnd bS S k - bS) = affixElemEnd bS S k by omega] using hw.symm
        have hsk_lt_p : S[k].length < p.length := hSt.1.get_lt_length hk_pos hk
        have hsk_end_eq : affixElemEnd bS S k = bSk + S[k].length := affixElemEnd_eq_add hk
        exact hno_cross (affixElemEnd bS S k - p.length) t ht_in
          (by rwa [ht_len, Nat.sub_add_cancel (by omega)])
          ⟨by omega, by rw [ht_len, Nat.sub_add_cancel (by omega)]; exact hk_end_gt⟩

private lemma capped_flip_left_of_blocked {p q δ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hδ : HasNoAffixSeq p q δ)
    (hYblk : IsBlockedSufSeq p q (Y.flatten ++ δ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZblk : IsBlockedPreSeq p q (Y.flatten ++ δ ++ Z.flatten) Z
      (Y.flatten.length + δ.length) (Y.flatten ++ δ ++ Z.flatten).length) :
    let Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
    ∀ S bS eS, IsTightSufSeq p q S → IsSliceAt Ω' S.flatten bS eS →
      SliceIntersect 0 Y.flatten.length bS eS → eS ≤ Y.flatten.length := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω := Y.flatten ++ δ ++ Z.flatten
  set Ω' := Y' ++ δ ++ Z'
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hz_len : Z'.length = Z.flatten.length := length_flatten_flipPreSeq hpq Z
  have hY'_sl : IsSliceAt Ω' Y' 0 Y.flatten.length := by
    refine ⟨Nat.zero_le _, by simp [Ω', hy_len], ?_⟩
    rw [wordSlice_left_append3 Y' δ Z' (by omega), ← hy_len, wordSlice_zero_left, List.take_length]
  have hno_cross : ∀ bt t, InPair p q t → IsSliceAt Ω' t bt (bt + t.length) →
      ¬ (bt < Y.flatten.length ∧ Y.flatten.length < bt + t.length) := by
    rintro bt t ht hs_t ⟨hbt_lt, hy_lt_end⟩
    have ht_len : t.length = p.length := ht.length_eq hpq
    by_cases hδ0 : δ = []
    · subst hδ0
      have hΩ'_eq : Ω' = Y' ++ Z' := by simp [Ω']
      have hΩ_eq : Ω = Y.flatten ++ Z.flatten := by simp [Ω]
      let α := wordSlice Ω' bt Y'.length
      let γ := wordSlice Ω' Y'.length (bt + t.length)
      have ht_sp : α ++ γ = t :=
        (wordSlice_append_split Ω' (by omega) (by omega)).trans hs_t.2.2
      have ha_suf : α <:+ Y' := by
        have h1 : α = wordSlice Y' bt Y'.length := by
          dsimp only [α]; rw [hΩ'_eq]; exact wordSlice_append_right Y' Z' le_rfl
        rw [h1, wordSlice_length_right]; exact List.drop_suffix _ _
      have hg_pre : γ <+: Z' := by
        have h1 : γ = wordSlice Z' 0 (bt + t.length - Y'.length) := by
          dsimp only [γ]; rw [hΩ'_eq]
          have ha := wordSlice_append_left Y' Z' 0 (bt + t.length - Y'.length)
          rw [Nat.add_zero, show Y'.length + (bt + t.length - Y'.length) =
            bt + t.length by omega] at ha
          exact ha
        rw [h1, wordSlice_zero_left]; exact List.take_prefix _ _
      have ha_pre_pq : α <+: p ∨ α <+: q := by
        rcases ht with rfl | rfl <;> [exact Or.inl ⟨γ, ht_sp⟩; exact Or.inr ⟨γ, ht_sp⟩]
      have hg_suf_pq : γ <:+ p ∨ γ <:+ q := by
        rcases ht with rfl | rfl <;> [exact Or.inl ⟨α, ht_sp⟩; exact Or.inr ⟨α, ht_sp⟩]
      have ha_two := (hYt.1.flip hc).isTwoWayBorder_of_isPrefix_suffix hc ha_pre_pq ha_suf
      have hg_two := (hZt.1.flip hc).isTwoWayBorder_of_isSuffix_prefix hc hg_suf_pq hg_pre
      have hfa_suf := (hYt.1.flp_suffix_iff hc ha_two).mp ha_suf
      have hfg_pre := (hZt.1.flp_prefix_iff hc hg_two).mp hg_pre
      obtain ⟨bt_p, hbt_p⟩ := inPair_iff_exists_pickPair.mp (ht_sp.symm ▸ ht)
      have hfl := pickPair_eq_pflp_mflp_sflp hpq (α := α) (β := []) (γ := γ) (by simpa using hbt_p)
      rw [← flp_def, ← hg_two.flp_eq_sflp, mflp_nil_mid, List.append_nil] at hfl
      let t' := flp p q α ++ flp p q γ
      have ht'_in : InPair p q t' := inPair_iff_exists_pickPair.mpr ⟨!bt_p, hfl.symm⟩
      have ht'_sl : IsSliceAt Ω [t'].flatten bt (bt + t'.length) := by
        rw [List.flatten_singleton, hΩ_eq]
        have hsl := isSliceAt_bridge_in_ambient (m := []) hfa_suf hfg_pre
        simp only [List.append_nil, List.length_nil, Nat.add_zero] at hsl
        have hb_eq : Y.flatten.length - (flp p q α).length = bt := by
          rw [length_flp hpq, show α.length = Y'.length - bt from
            length_wordSlice_of_le Ω' (by simp [Ω'])]; omega
        have he_eq : Y.flatten.length + (flp p q γ).length = bt + t'.length := by
          dsimp only [t']; rw [List.length_append, length_flp hpq, length_flp hpq,
            show α.length = Y'.length - bt from length_wordSlice_of_le Ω' (by simp [Ω']),
            show γ.length = bt + t.length - Y'.length from length_wordSlice_of_le Ω' hs_t.2.1]
          omega
        rwa [hb_eq, he_eq] at hsl
      have ht'_tight : IsTightAffixSeqAt p q Ω false [t'] bt (bt + t'.length) :=
        ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht'_in
          (List.ne_nil_of_length_pos (by rw [ht'_in.length_eq hpq]; omega))), ht'_sl⟩
      have hle := hYblk.1.2 false [t'] bt (bt + t'.length) ht'_tight
        (by rw [sliceIntersect_iff, ht'_in.length_eq hpq]; omega)
      rw [ht'_in.length_eq hpq] at hle; omega
    · have hδ_pos : 0 < δ.length := List.length_pos_of_ne_nil hδ0
      have hinter_δ : SliceIntersect Y'.length (Y'.length + δ.length) bt (bt + t.length) := by
        rw [sliceIntersect_iff]; omega
      have hinter_Y : SliceIntersect 0 Y'.length bt (bt + t.length) := by
        rw [sliceIntersect_iff]; omega
      have hbr := beta_clean_or_bridge hc hYt hZt hYblk.1 hZblk.1 ht hs_t hinter_δ
        (Or.inl hinter_Y)
      have hsl_δ : IsSliceAt Ω δ Y.flatten.length (Y.flatten.length + δ.length) :=
        ⟨Nat.le_add_right _ _, by simp [Ω], wordSlice_mid_append3 Y.flatten δ Z.flatten⟩
      exact hYblk.2 ⟨Z, Y.flatten.length + δ.length, Ω.length, _, δ, _, hZt,
        hYblk.1, hZblk.1, Nat.le_add_right _ _, hsl_δ, hbr⟩
  have hno_after : ∀ w, w ≠ [] → w.length < p.length → (w <:+ p ∨ w <:+ q) →
      IsSliceAt Ω' w Y.flatten.length (Y.flatten.length + w.length) →
      (p <:+ Y.flatten ++ w ∨ q <:+ Y.flatten ++ w) → False := by
    intro w hw_ne hw_lt _ hw_sl hext
    have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    obtain ⟨t, ht_in, ht_suf⟩ : ∃ t, InPair p q t ∧ t <:+ Y.flatten ++ w := by
      rcases hext with hp | hq <;> [exact ⟨p, Or.inl rfl, hp⟩; exact ⟨q, Or.inr rfl, hq⟩]
    have ht_len : t.length = p.length := ht_in.length_eq hpq
    have hy_ge_p : p.length ≤ Y.flatten.length := by
      have h0 := hYt.1.pos_length
      have hy0_len := (hYt.1.head_inPair h0).length_eq hpq
      have hsp := congrArg List.flatten (List.take_append_drop 1 Y)
      rcases Y with _ | ⟨y0, ys⟩
      · simp at h0
      · simp at hy0_len ⊢; omega
    set W := Y.flatten ++ δ ++ Z'
    have hw_sl_W : IsSliceAt W w Y.flatten.length (Y.flatten.length + w.length) := by
      refine ⟨Nat.le_add_right _ _, by
          have := hw_sl.2.1; dsimp only [Ω'] at this; dsimp only [W]
          rw [List.length_append, List.length_append, hy_len] at this
          rw [List.length_append, List.length_append]; exact this, ?_⟩
      have h1 : wordSlice Ω' Y.flatten.length (Y.flatten.length + w.length) =
          wordSlice (δ ++ Z') 0 w.length := by
        dsimp only [Ω']; rw [List.append_assoc]
        have ha := wordSlice_append_left Y' (δ ++ Z') 0 w.length
        rwa [hy_len, Nat.add_zero] at ha
      have h2 : wordSlice W Y.flatten.length (Y.flatten.length + w.length) =
          wordSlice (δ ++ Z') 0 w.length := by
        dsimp only [W]; rw [List.append_assoc]
        have ha := wordSlice_append_left Y.flatten (δ ++ Z') 0 w.length
        rwa [Nat.add_zero] at ha
      exact h2.trans (h1.symm.trans hw_sl.2.2)
    let bt := Y.flatten.length + w.length - p.length
    have ht_sl_W : IsSliceAt W t bt (bt + p.length) := by
      rcases ht_suf with ⟨l, hl⟩
      have hYW_pre : Y.flatten ++ w <+: W := by
        have hsp := wordSlice_append_split W (Nat.zero_le Y.flatten.length)
          (Nat.le_add_right Y.flatten.length w.length)
        have hY_W : wordSlice W 0 Y.flatten.length = Y.flatten := by
          dsimp only [W]; rw [List.append_assoc, wordSlice_append_right _ _ le_rfl,
            wordSlice_zero_left, List.take_length]
        rw [hY_W, hw_sl_W.2.2, wordSlice_zero_left] at hsp
        exact ⟨W.drop (Y.flatten.length + w.length),
          by rw [hsp, List.take_append_drop]⟩
      rcases hYW_pre with ⟨r, hr⟩
      have hsp : W = l ++ t ++ r := by simp [← hr, ← hl, List.append_assoc]
      have hsl := isSliceAt_of_eq_append hsp
      have hl_len : l.length = bt := by
        have := congrArg List.length hl
        rw [List.length_append, List.length_append, ht_len] at this; omega
      rwa [hl_len, ht_len] at hsl
    by_cases hz_gt : Y.flatten.length + w.length ≤ Y.flatten.length + δ.length
    · have ht_sl_Ω : IsSliceAt Ω [t].flatten bt (bt + t.length) := by
        rw [List.flatten_singleton, ht_len]
        refine ⟨Nat.le_add_right _ _,
          by dsimp only [Ω]; rw [List.length_append, List.length_append]; omega, ?_⟩
        have h1 : wordSlice W bt (bt + p.length) = wordSlice (Y.flatten ++ δ) bt (bt + p.length) :=
          wordSlice_append_right (Y.flatten ++ δ) Z' (by rw [List.length_append]; omega)
        have h2 : wordSlice Ω bt (bt + p.length) = wordSlice (Y.flatten ++ δ) bt (bt + p.length) :=
          wordSlice_append_right (Y.flatten ++ δ) Z.flatten (by rw [List.length_append]; omega)
        exact h2.trans (h1.symm.trans ht_sl_W.2.2)
      have ht_tight : IsTightAffixSeqAt p q Ω false [t] bt (bt + t.length) :=
        ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht_in
          (List.ne_nil_of_length_pos (by rw [ht_len]; omega))), ht_sl_Ω⟩
      have hle := hYblk.1.2 false [t] bt (bt + t.length) ht_tight
        (by rw [sliceIntersect_iff, ht_len]; omega)
      rw [ht_len] at hle; omega
    · let zStart := Y.flatten.length + δ.length
      let wZ := wordSlice W bt zStart
      let uZ := wordSlice W zStart (bt + p.length)
      have hwu : wZ ++ uZ = t :=
        (wordSlice_append_split W (by omega) (by omega)).trans ht_sl_W.2.2
      have huZ_pre : uZ <+: Z' := by
        have hr := wordSlice_right_append3 Y.flatten δ Z' 0 (bt + p.length - zStart)
        rw [Nat.add_zero, show Y.flatten.length + δ.length + (bt + p.length - zStart) =
          bt + p.length by omega] at hr
        dsimp only [uZ, zStart]
        rw [hr, wordSlice_zero_left]; exact List.take_prefix _ _
      have hz_le_W : zStart ≤ W.length := by
        dsimp only [W, zStart]; rw [List.length_append, List.length_append]; omega
      have hwZ_ne : wZ ≠ [] := List.ne_nil_of_length_pos (by
        rw [length_wordSlice_of_le W hz_le_W]; omega)
      have hwZ_lt : wZ.length < p.length := by
        rw [length_wordSlice_of_le W hz_le_W]; omega
      have hwZ_pre_pq : wZ <+: p ∨ wZ <+: q := by
        rcases ht_in with rfl | rfl <;> [exact Or.inl ⟨uZ, hwu⟩; exact Or.inr ⟨uZ, hwu⟩]
      have hwZ_seq : IsPreSeq p q (wZ :: Z) := by
        refine hZt.1.snoc_left hwZ_ne hwZ_lt hwZ_pre_pq ?_
        rcases huZ_pre with ⟨r, hr⟩
        have ht_pre : t <+: wZ ++ Z' := ⟨r, by rw [← hwu, ← hr, List.append_assoc]⟩
        rcases ht_in with rfl | rfl <;> [exact Or.inl ht_pre; exact Or.inr ht_pre]
      have hwZ_sl_Ω : IsSliceAt Ω wZ bt zStart := by
        refine ⟨by omega,
          by dsimp only [Ω, zStart]; rw [List.length_append, List.length_append]; omega, ?_⟩
        have h1 : wZ = wordSlice (Y.flatten ++ δ) bt zStart :=
          wordSlice_append_right (Y.flatten ++ δ) Z' (by rw [List.length_append])
        have h2 : wordSlice Ω bt zStart = wordSlice (Y.flatten ++ δ) bt zStart :=
          wordSlice_append_right (Y.flatten ++ δ) Z.flatten (by rw [List.length_append])
        exact h2.trans h1.symm
      exact hZblk.1.not_extendable hZt ⟨hZblk.1.1, wZ, bt, hwZ_sl_Ω, hwZ_seq⟩
  intro S bS eS hSt hS_sl hinter
  exact no_tightSufSeq_past_flip hc hYt hY'_sl hno_cross hno_after hSt hS_sl hinter

private lemma blocked_yz_reverse_setup {p q δ : List A} {Y Z : List (List A)}
    (hpq : p.length = q.length)
    (hYblk : IsBlockedSufSeq p q (Y.flatten ++ δ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZblk : IsBlockedPreSeq p q (Y.flatten ++ δ ++ Z.flatten) Z
      (Y.flatten.length + δ.length) (Y.flatten ++ δ ++ Z.flatten).length) :
    let Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
    Ω'.reverse =
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ δ.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten ∧
    Ω'.length = Y.flatten.length + δ.length + Z.flatten.length ∧
    IsBlockedSufSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten) (revWordSeq Z)
      0 (revWordSeq Z).flatten.length ∧
    IsBlockedPreSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten) (revWordSeq Y)
      ((revWordSeq Z).flatten.length + δ.reverse.length)
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten).length := by
  dsimp only
  set Ω := Y.flatten ++ δ ++ Z.flatten
  set Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
  have hy_len : (flipSufSeq p q Y).flatten.length = Y.flatten.length :=
    length_flatten_flipSufSeq hpq Y
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have hΩ_rev : Ω.reverse = (revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten := by
    simp [Ω, List.append_assoc]
  have hΩ'_rev : Ω'.reverse =
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ δ.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten := by
    dsimp only [Ω']
    rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq, flatten_revWordSeq]
    simp [List.append_assoc]
  have hΩ_len : Ω.length = Y.flatten.length + δ.length + Z.flatten.length := by
    change (Y.flatten ++ δ ++ Z.flatten).length = _; rw [List.length_append, List.length_append]
  have hΩ'_len : Ω'.length = Y.flatten.length + δ.length + Z.flatten.length := by
    dsimp only [Ω']
    rw [List.length_append, List.length_append, hy_len, hz_len]
  have hZr_blk : IsBlockedSufSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten) (revWordSeq Z)
      0 (revWordSeq Z).flatten.length := by
    have hr := (isBlockedPreSeq_reverse_iff (by omega) le_rfl).mpr hZblk
    rwa [hΩ_rev, show Ω.length - Ω.length = 0 by omega,
      show Ω.length - (Y.flatten.length + δ.length) = (revWordSeq Z).flatten.length by
        rw [flatten_revWordSeq, List.length_reverse]; omega] at hr
  have hYr_blk : IsBlockedPreSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten) (revWordSeq Y)
      ((revWordSeq Z).flatten.length + δ.reverse.length)
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten).length := by
    have hr := (isBlockedSufSeq_reverse_iff (Nat.zero_le _) (by omega)).mpr hYblk
    rwa [hΩ_rev, show Ω.length - Y.flatten.length =
        (revWordSeq Z).flatten.length + δ.reverse.length by
        rw [flatten_revWordSeq, List.length_reverse, List.length_reverse]; omega,
      show Ω.length - 0 =
        ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten).length by
        rw [← hΩ_rev, List.length_reverse]; omega] at hr
  exact ⟨hΩ'_rev, hΩ'_len, hZr_blk, hYr_blk⟩

private lemma capped_flip_right_of_blocked {p q δ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hδ : HasNoAffixSeq p q δ)
    (hYblk : IsBlockedSufSeq p q (Y.flatten ++ δ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZblk : IsBlockedPreSeq p q (Y.flatten ++ δ ++ Z.flatten) Z
      (Y.flatten.length + δ.length) (Y.flatten ++ δ ++ Z.flatten).length) :
    let Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
    let zStart := Y.flatten.length + δ.length
    ∀ S bS eS, IsTightPreSeq p q S → IsSliceAt Ω' S.flatten bS eS →
      SliceIntersect zStart Ω'.length bS eS → zStart ≤ bS := by
  dsimp only
  obtain ⟨hΩ'_rev, hΩ'_len, hZr_blk, hYr_blk⟩ :=
    blocked_yz_reverse_setup hc.length_eq hYblk hZblk
  set Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
  intro S bS eS hSt hS_sl hinter
  have hbS_le : bS ≤ eS := hS_sl.1
  have heS_le : eS ≤ Ω'.length := hS_sl.2.1
  have hSr_sl : IsSliceAt
      ((flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ δ.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten)
      (revWordSeq S).flatten (Ω'.length - eS) (Ω'.length - bS) := by
    rw [← hΩ'_rev, flatten_revWordSeq]
    exact hS_sl.reverse
  rw [sliceIntersect_iff] at hinter
  have hinter_r : SliceIntersect 0 (revWordSeq Z).flatten.length
      (Ω'.length - eS) (Ω'.length - bS) := by
    rw [sliceIntersect_iff, flatten_revWordSeq, List.length_reverse]; omega
  have hle := capped_flip_left_of_blocked hc.reverse
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt)
    (isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt))
    (hasNoAffixSeq_reverse_iff.mpr hδ) hZr_blk hYr_blk (revWordSeq S)
    (Ω'.length - eS) (Ω'.length - bS) (isTightPreSeq_iff_isTightSufSeq_reverse.mp hSt)
    hSr_sl hinter_r
  rw [flatten_revWordSeq, List.length_reverse] at hle
  omega

private lemma isCappedSufSeq_flip_of_blocked {p q δ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hδ : HasNoAffixSeq p q δ)
    (hYblk : IsBlockedSufSeq p q (Y.flatten ++ δ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZblk : IsBlockedPreSeq p q (Y.flatten ++ δ ++ Z.flatten) Z
      (Y.flatten.length + δ.length) (Y.flatten ++ δ ++ Z.flatten).length) :
    IsCappedSufSeq p q ((flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten)
      (flipSufSeq p q Y) 0 Y.flatten.length := by
  have hpq : p.length = q.length := hc.length_eq
  set Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
  have hy_len : (flipSufSeq p q Y).flatten.length = Y.flatten.length :=
    length_flatten_flipSufSeq hpq Y
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have hY'_sl : IsSliceAt Ω' (flipSufSeq p q Y).flatten 0 Y.flatten.length := by
    refine ⟨Nat.zero_le _, by simp [Ω', hy_len], ?_⟩
    rw [wordSlice_left_append3 _ δ _ (by omega), ← hy_len, wordSlice_zero_left, List.take_length]
  refine ⟨⟨hYt.1.flip hc, hY'_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
  cases isPre
  · exact capped_flip_left_of_blocked hc hYt hZt hδ hYblk hZblk R bR eR
      ((isTightAffixSeq_false _ _ _).mp hR.1) hR.2 hinter
  · by_contra h_gt
    have hy_gt : Y.flatten.length < eR := Nat.lt_of_not_ge h_gt
    have hRt := (isTightAffixSeq_true _ _ _).mp hR.1
    rw [sliceIntersect_iff] at hinter
    have hbR_lt : bR < Y.flatten.length := by omega
    let n := R.length - 1
    have hn_lt : n < R.length := Nat.sub_lt hRt.1.pos_length Nat.zero_lt_one
    have hrn_in := hRt.1.last_inPair hRt.1.pos_length
    have hrn_sl := isSliceAt_affixElem hR.2 hn_lt
    have hend_n : affixElemEnd bR R n = eR := by
      dsimp only [n]; rw [affixElemEnd_def, sufSeqElemEnd_def,
        show R.length - 1 + 1 = R.length by have := hRt.1.pos_length; omega, List.take_length]
      exact hR.2.end_eq.symm
    rw [hend_n] at hrn_sl
    set bRn := affixElemStart bR R n
    have hbRn_le_eR : bRn ≤ eR := hrn_sl.1
    have hbRn_ge : Y.flatten.length ≤ bRn := by
      by_contra hlt_n
      have hrn_tight : IsTightSufSeq p q [R[n]] :=
        isTightSufSeq_singleton hpq hrn_in (hRt.1.get_ne_nil hn_lt)
      have hle_n := capped_flip_left_of_blocked hc hYt hZt hδ hYblk hZblk [R[n]] bRn eR hrn_tight
        ⟨hrn_sl.1, hrn_sl.2.1, by rw [List.flatten_singleton]; exact hrn_sl.2.2⟩
        (by rw [sliceIntersect_iff]; omega)
      omega
    let zStart := Y.flatten.length + δ.length
    have heR_le_z : eR ≤ zStart := by
      by_contra hgt_z
      have hz_pos : 0 < Z.flatten.length :=
        List.length_pos_of_ne_nil ((isAffixSeq_true p q Z).mpr hZt.1).flatten_ne_nil
      have hΩ'_len : Ω'.length = zStart + Z.flatten.length := by
        dsimp only [Ω', zStart]
        rw [List.length_append, List.length_append, hy_len, hz_len]
      have hinter_Z : SliceIntersect zStart Ω'.length bR eR := by
        rw [sliceIntersect_iff]; omega
      have hle_z := capped_flip_right_of_blocked hc hYt hZt hδ hYblk hZblk R bR eR hRt hR.2
        hinter_Z
      omega
    have hδ_sl : IsSliceAt δ R[n] (bRn - Y.flatten.length) (eR - Y.flatten.length) := by
      refine ⟨by omega, by omega, ?_⟩
      have hmid := wordSlice_mid_append3 (flipSufSeq p q Y).flatten δ (flipPreSeq p q Z).flatten
      rw [hy_len] at hmid
      have hw := wordSlice_wordSlice (w := Ω') (a := Y.flatten.length) (b := zStart)
        (i := bRn - Y.flatten.length) (j := eR - Y.flatten.length) (by omega)
      rw [hmid, show Y.flatten.length + (bRn - Y.flatten.length) = bRn by omega,
        show Y.flatten.length + (eR - Y.flatten.length) = eR by omega, hrn_sl.2.2] at hw
      exact hw
    exact (hasNoAffixSeq_iff_no_inPair hpq hYt.1.p_ne_nil).mp hδ (bRn - Y.flatten.length) R[n]
      hrn_in (by rwa [show bRn - Y.flatten.length + R[n].length = eR - Y.flatten.length by
        have := hrn_sl.length_eq; omega])

private lemma isCappedPreSeq_flip_of_blocked {p q δ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hδ : HasNoAffixSeq p q δ)
    (hYblk : IsBlockedSufSeq p q (Y.flatten ++ δ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZblk : IsBlockedPreSeq p q (Y.flatten ++ δ ++ Z.flatten) Z
      (Y.flatten.length + δ.length) (Y.flatten ++ δ ++ Z.flatten).length) :
    let Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
    IsCappedPreSeq p q Ω' (flipPreSeq p q Z) (Y.flatten.length + δ.length) Ω'.length := by
  dsimp only
  obtain ⟨hΩ'_rev, hΩ'_len, hZr_blk, hYr_blk⟩ :=
    blocked_yz_reverse_setup hc.length_eq hYblk hZblk
  set Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
  have hcap_r := isCappedSufSeq_flip_of_blocked hc.reverse
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt)
    (isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt))
    (hasNoAffixSeq_reverse_iff.mpr hδ) hZr_blk hYr_blk
  rw [← hΩ'_rev, ← revWordSeq_flipPreSeq, flatten_revWordSeq, List.length_reverse,
    show Z.flatten.length = Ω'.length - (Y.flatten.length + δ.length) by omega,
    show (0 : ℕ) = Ω'.length - Ω'.length by omega] at hcap_r
  exact (isCappedPreSeq_reverse_iff (by omega) le_rfl).mp hcap_r

/-- Part (a) of Lemma `lem-blockedAfterYZFlip` (`L5598–5748`) for tight `Y, Z`: if `{p, q}` is
compatible, `δ` contains no `{p, q}`-affix sequence, and tight `Y, Z` are blocked inside
`Y_C ++ δ ++ Z_C`, then `Y'` and `Z'` are blocked inside `Y'_C ++ δ ++ Z'_C`. -/
theorem blocked_after_yz_flip {p q δ : List A} {Y Z : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hδ : HasNoAffixSeq p q δ)
    (hYblk : IsBlockedSufSeq p q (Y.flatten ++ δ ++ Z.flatten) Y 0 Y.flatten.length)
    (hZblk : IsBlockedPreSeq p q (Y.flatten ++ δ ++ Z.flatten) Z
      (Y.flatten.length + δ.length) (Y.flatten ++ δ ++ Z.flatten).length) :
    let Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
    IsBlockedSufSeq p q Ω' (flipSufSeq p q Y) 0 (flipSufSeq p q Y).flatten.length ∧
    IsBlockedPreSeq p q Ω' (flipPreSeq p q Z)
      ((flipSufSeq p q Y).flatten.length + δ.length) Ω'.length := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have hy_len : (flipSufSeq p q Y).flatten.length = Y.flatten.length :=
    length_flatten_flipSufSeq hpq Y
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have hleft : ∀ {p' q' δ' : List A} {Y₀ Z₀ : List (List A)},
      IsCompatible p' q' → IsTightSufSeq p' q' Y₀ → IsTightPreSeq p' q' Z₀ →
      HasNoAffixSeq p' q' δ' →
      IsBlockedSufSeq p' q' (Y₀.flatten ++ δ' ++ Z₀.flatten) Y₀ 0 Y₀.flatten.length →
      IsBlockedPreSeq p' q' (Y₀.flatten ++ δ' ++ Z₀.flatten) Z₀
        (Y₀.flatten.length + δ'.length) (Y₀.flatten ++ δ' ++ Z₀.flatten).length →
      IsBlockedSufSeq p' q'
        ((flipSufSeq p' q' Y₀).flatten ++ δ' ++ (flipPreSeq p' q' Z₀).flatten)
        (flipSufSeq p' q' Y₀) 0 Y₀.flatten.length := by
    intro p' q' δ' Y₀ Z₀ hc' hYt' hZt' hδ' hYblk' hZblk'
    have hpq' : p'.length = q'.length := hc'.length_eq
    set W₀ := Y₀.flatten ++ δ' ++ Z₀.flatten
    set W₀' := (flipSufSeq p' q' Y₀).flatten ++ δ' ++ (flipPreSeq p' q' Z₀).flatten
    have hy₀_len : (flipSufSeq p' q' Y₀).flatten.length = Y₀.flatten.length :=
      length_flatten_flipSufSeq hpq' Y₀
    have hz₀_len : (flipPreSeq p' q' Z₀).flatten.length = Z₀.flatten.length :=
      length_flatten_flipPreSeq hpq' Z₀
    have hY'cap := isCappedSufSeq_flip_of_blocked hc' hYt' hZt' hδ' hYblk' hZblk'
    have hZ'cap := isCappedPreSeq_flip_of_blocked hc' hYt' hZt' hδ' hYblk' hZblk'
    refine ⟨hY'cap, ?_⟩
    rintro ⟨S, bS, eS, α, β_br, γ, hSt, hcb⟩
    let zStart := Y₀.flatten.length + δ'.length
    have hy_le_bS : Y₀.flatten.length ≤ bS := hcb.2.2.1
    have hbS_lt_eS : bS < eS := by
      have := hcb.2.1.1.2.length_eq
      have hpos := List.length_pos_of_ne_nil ((isAffixSeq_true p' q' S).mpr hSt.1).flatten_ne_nil
      omega
    have heS_le : eS ≤ W₀'.length := hcb.2.1.1.2.2.1
    have hz_lt_eS : zStart < eS := by
      by_contra hle_z
      have hS_δ : IsSliceAt δ' S.flatten (bS - Y₀.flatten.length) (eS - Y₀.flatten.length) := by
        refine ⟨by omega, by omega, ?_⟩
        have hmid := wordSlice_mid_append3 (flipSufSeq p' q' Y₀).flatten δ'
          (flipPreSeq p' q' Z₀).flatten
        rw [hy₀_len] at hmid
        have hw := wordSlice_wordSlice (w := W₀') (a := Y₀.flatten.length) (b := zStart)
          (i := bS - Y₀.flatten.length) (j := eS - Y₀.flatten.length) (by omega)
        rw [hmid, show Y₀.flatten.length + (bS - Y₀.flatten.length) = bS by omega,
          show Y₀.flatten.length + (eS - Y₀.flatten.length) = eS by omega,
          hcb.2.1.1.2.2.2] at hw
        exact hw
      exact hδ' ⟨true, S, bS - Y₀.flatten.length, eS - Y₀.flatten.length,
        (isAffixSeq_true _ _ _).mpr hSt.1, hS_δ⟩
    have hinter_SZ' : SliceIntersect zStart W₀'.length bS eS := by
      rw [sliceIntersect_iff]; omega
    have hz_le_bS : zStart ≤ bS :=
      hZ'cap.2 true S bS eS ⟨(isTightAffixSeq_true _ _ _).mpr hSt, hcb.2.1.1.2⟩ hinter_SZ'
    have hZ'_tight : IsTightAffixSeqAt p' q' W₀' true (flipPreSeq p' q' Z₀) zStart W₀'.length :=
      ⟨(isTightAffixSeq_true _ _ _).mpr (hZt'.flip hc'), hZ'cap.1.2⟩
    have hbS_le_z : bS ≤ zStart :=
      hcb.2.1.2 true (flipPreSeq p' q' Z₀) zStart W₀'.length hZ'_tight
        (by rw [sliceIntersect_iff]; omega)
    have hbS_eq : bS = zStart := le_antisymm hbS_le_z hz_le_bS
    subst hbS_eq
    have hβ_eq : β_br = δ' := by
      have hmid := wordSlice_mid_append3 (flipSufSeq p' q' Y₀).flatten δ'
        (flipPreSeq p' q' Z₀).flatten
      rw [hy₀_len] at hmid
      exact hcb.2.2.2.1.2.2.symm.trans hmid
    subst β_br
    have hco := (preSeqs_coflip hc' hcb.2.1.1 hZ'cap.1).1
    rw [affixSeqsCoflip_def, flipAffixSeq_true, flipAffixSeq_true,
      hZt'.1.flipPreSeq_flipPreSeq, slicesCoflip_iff, Nat.max_self,
      Nat.min_eq_left heS_le, Nat.sub_self, wordSlice_zero_left] at hco
    have hlen_fS : (flipPreSeq p' q' S).flatten.length = eS - zStart := by
      rw [length_flatten_flipPreSeq hpq', hcb.2.1.1.2.length_eq]
    rw [List.take_of_length_le hlen_fS.le] at hco
    have hfS_pre_Z₀ : (flipPreSeq p' q' S).flatten <+: Z₀.flatten := by
      rw [hco, wordSlice_zero_left]; exact List.take_prefix _ _
    have hbr := hcb.2.2.2.2
    have ha_suf_Y₀ : α <:+ Y₀.flatten := by
      have h1 := (hYt'.1.flp_suffix_iff hc' (hbr.2.2.1.2.1.flp_isTwoWayBorder hpq')).mp
        hbr.2.2.2.1
      rwa [hbr.2.2.1.2.1.flp_flp hpq'] at h1
    have hg_pre_Z₀ : γ <+: Z₀.flatten := (hbr.gamma_prefix_flip hc').trans hfS_pre_Z₀
    let t := α ++ δ' ++ γ
    have ht_in : InPair p' q' t := hbr.2.2.1.1
    have ht_sl : IsSliceAt W₀ [t].flatten
        (Y₀.flatten.length - α.length) (zStart + γ.length) := by
      rw [List.flatten_singleton]
      exact isSliceAt_bridge_in_ambient ha_suf_Y₀ hg_pre_Z₀
    have ha_pos : 0 < α.length := List.length_pos_of_ne_nil hbr.2.2.1.alpha_ne_nil
    have hg_pos : 0 < γ.length := List.length_pos_of_ne_nil hbr.2.2.1.gamma_ne_nil
    have ha_le_Y₀ : α.length ≤ Y₀.flatten.length := ha_suf_Y₀.length_le
    have ht_tight : IsTightAffixSeqAt p' q' W₀ false [t]
        (Y₀.flatten.length - α.length) (zStart + γ.length) :=
      ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq' ht_in
        (List.ne_nil_of_length_pos (by dsimp only [t]; simp; omega))), ht_sl⟩
    have hle := hYblk'.1.2 false [t] (Y₀.flatten.length - α.length) (zStart + γ.length)
      ht_tight (by rw [sliceIntersect_iff]; omega)
    omega
  refine ⟨by rw [hy_len]; exact hleft hc hYt hZt hδ hYblk hZblk, ?_⟩
  set Ω := Y.flatten ++ δ ++ Z.flatten
  set Ω' := (flipSufSeq p q Y).flatten ++ δ ++ (flipPreSeq p q Z).flatten
  have hΩ_rev : Ω.reverse = (revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten := by
    simp [Ω, List.append_assoc]
  have hΩ'_rev : Ω'.reverse =
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ δ.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten := by
    dsimp only [Ω']
    rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq, flatten_revWordSeq]
    simp [List.append_assoc]
  have hΩ_len : Ω.length = Y.flatten.length + δ.length + Z.flatten.length := by
    change (Y.flatten ++ δ ++ Z.flatten).length = _; rw [List.length_append, List.length_append]
  have hΩ'_len : Ω'.length = Ω.length := by
    dsimp only [Ω']
    rw [List.length_append, List.length_append, hΩ_len, hy_len, hz_len]
  have hZr_blk : IsBlockedSufSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten) (revWordSeq Z)
      0 (revWordSeq Z).flatten.length := by
    have hr := (isBlockedPreSeq_reverse_iff (by omega) le_rfl).mpr hZblk
    rwa [hΩ_rev, show Ω.length - Ω.length = 0 by omega,
      show Ω.length - (Y.flatten.length + δ.length) = (revWordSeq Z).flatten.length by
        rw [flatten_revWordSeq, List.length_reverse]; omega] at hr
  have hYr_blk : IsBlockedPreSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten) (revWordSeq Y)
      ((revWordSeq Z).flatten.length + δ.reverse.length)
      ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten).length := by
    have hr := (isBlockedSufSeq_reverse_iff (Nat.zero_le _) (by omega)).mpr hYblk
    rwa [hΩ_rev, show Ω.length - Y.flatten.length =
        (revWordSeq Z).flatten.length + δ.reverse.length by
        rw [flatten_revWordSeq, List.length_reverse, List.length_reverse]; omega,
      show Ω.length - 0 =
        ((revWordSeq Z).flatten ++ δ.reverse ++ (revWordSeq Y).flatten).length by
        rw [← hΩ_rev, List.length_reverse]; omega] at hr
  have hres_r := hleft hc.reverse
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt)
    (isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt))
    (hasNoAffixSeq_reverse_iff.mpr hδ) hZr_blk hYr_blk
  rw [← hΩ'_rev, ← revWordSeq_flipPreSeq, flatten_revWordSeq, List.length_reverse,
    show Z.flatten.length = Ω'.length - (Y.flatten.length + δ.length) by omega,
    show (0 : ℕ) = Ω'.length - Ω'.length by omega] at hres_r
  rw [hy_len]
  exact (isBlockedPreSeq_reverse_iff (by omega) le_rfl).mp hres_r

/-- Part (b) of Lemma `lem-blockedAfterYZFlip` (`L5605–5606`, `L5751–5757`) for tight `Y`: if
`{p, q}` is compatible, `δ` contains no `{p, q}`-affix sequence, and tight `Y` is blocked inside
`Y_C ++ δ`, then `Y'` is blocked inside `Y'_C ++ δ`. -/
theorem blocked_after_y_flip {p q δ : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hδ : HasNoAffixSeq p q δ)
    (hYblk : IsBlockedSufSeq p q (Y.flatten ++ δ) Y 0 Y.flatten.length) :
    IsBlockedSufSeq p q ((flipSufSeq p q Y).flatten ++ δ) (flipSufSeq p q Y)
      0 (flipSufSeq p q Y).flatten.length := by
  have hpq : p.length = q.length := hc.length_eq
  set Y' := (flipSufSeq p q Y).flatten
  set Ω := Y.flatten ++ δ
  set Ω' := Y' ++ δ
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hY'_sl : IsSliceAt Ω' Y' 0 Y.flatten.length := by
    refine ⟨Nat.zero_le _, by simp [Ω', hy_len], ?_⟩
    rw [wordSlice_append_right Y' δ (by omega), ← hy_len, wordSlice_zero_left, List.take_length]
  have hno_cross : ∀ bt t, InPair p q t → IsSliceAt Ω' t bt (bt + t.length) →
      ¬ (bt < Y.flatten.length ∧ Y.flatten.length < bt + t.length) := by
    rintro bt t ht hs_t ⟨hbt_lt, hy_lt_end⟩
    have ht_len : t.length = p.length := ht.length_eq hpq
    let u := wordSlice Ω' bt Y'.length
    let w := wordSlice Ω' Y'.length (bt + t.length)
    have huw : u ++ w = t :=
      (wordSlice_append_split Ω' (by omega) (by omega)).trans hs_t.2.2
    have hu_suf : u <:+ Y' := by
      have h1 : u = wordSlice Y' bt Y'.length := wordSlice_append_right Y' δ le_rfl
      rw [h1, wordSlice_length_right]; exact List.drop_suffix _ _
    have hw_len : w.length = bt + t.length - Y'.length := length_wordSlice_of_le Ω' hs_t.2.1
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw_lt : w.length < p.length := by omega
    have hw_suf_pq : w <:+ p ∨ w <:+ q := by
      rcases ht with rfl | rfl <;> [exact Or.inl ⟨u, huw⟩; exact Or.inr ⟨u, huw⟩]
    have hYw : IsSufSeq p q (Y ++ [w]) := by
      refine hYt.1.snoc hw_ne hw_lt hw_suf_pq ?_
      rcases hu_suf with ⟨l, hl⟩
      have ht_suf : t <:+ Y' ++ w := ⟨l, by rw [← huw, ← hl, List.append_assoc]⟩
      rcases ht with rfl | rfl <;> [exact Or.inl ht_suf; exact Or.inr ht_suf]
    have hw_sl_Ω : IsSliceAt Ω w Y.flatten.length (bt + t.length) := by
      refine ⟨by omega, by
          have := hs_t.2.1; dsimp only [Ω'] at this; dsimp only [Ω]
          rw [List.length_append, hy_len] at this; rw [List.length_append]; exact this, ?_⟩
      have h1 : w = wordSlice δ 0 (bt + t.length - Y'.length) := by
        have ha := wordSlice_append_left Y' δ 0 (bt + t.length - Y'.length)
        rwa [Nat.add_zero, show Y'.length + (bt + t.length - Y'.length) = bt + t.length by omega]
          at ha
      have h2 : wordSlice Ω Y.flatten.length (bt + t.length) =
          wordSlice δ 0 (bt + t.length - Y'.length) := by
        have ha := wordSlice_append_left Y.flatten δ 0 (bt + t.length - Y'.length)
        rwa [Nat.add_zero,
          show Y.flatten.length + (bt + t.length - Y'.length) = bt + t.length by omega] at ha
      exact h2.trans h1.symm
    exact hYblk.1.not_extendable hYt ⟨hYblk.1.1, w, bt + t.length, hw_sl_Ω, hYw⟩
  have hno_after : ∀ w, w ≠ [] → w.length < p.length → (w <:+ p ∨ w <:+ q) →
      IsSliceAt Ω' w Y.flatten.length (Y.flatten.length + w.length) →
      (p <:+ Y.flatten ++ w ∨ q <:+ Y.flatten ++ w) → False := by
    intro w hw_ne hw_lt _ hw_sl hext
    have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    obtain ⟨t, ht_in, ht_suf⟩ : ∃ t, InPair p q t ∧ t <:+ Y.flatten ++ w := by
      rcases hext with hp | hq <;> [exact ⟨p, Or.inl rfl, hp⟩; exact ⟨q, Or.inr rfl, hq⟩]
    have ht_len : t.length = p.length := ht_in.length_eq hpq
    have hy_ge_p : p.length ≤ Y.flatten.length := by
      have h0 := hYt.1.pos_length
      have hy0_len := (hYt.1.head_inPair h0).length_eq hpq
      rcases Y with _ | ⟨y0, ys⟩
      · simp at h0
      · simp at hy0_len ⊢; omega
    have hw_sl_Ω : IsSliceAt Ω w Y.flatten.length (Y.flatten.length + w.length) := by
      refine ⟨Nat.le_add_right _ _, by
          have := hw_sl.2.1; dsimp only [Ω'] at this; dsimp only [Ω]
          rw [List.length_append, hy_len] at this; rw [List.length_append]; exact this, ?_⟩
      have h1 := wordSlice_append_left Y' δ 0 w.length
      have h2 := wordSlice_append_left Y.flatten δ 0 w.length
      rw [hy_len, Nat.add_zero] at h1; rw [Nat.add_zero] at h2
      exact h2.trans (h1.symm.trans hw_sl.2.2)
    have hYW_pre : Y.flatten ++ w <+: Ω := by
      have hsp := wordSlice_append_split Ω (Nat.zero_le Y.flatten.length)
        (Nat.le_add_right Y.flatten.length w.length)
      have hY_Ω : wordSlice Ω 0 Y.flatten.length = Y.flatten := by
        dsimp only [Ω]; rw [wordSlice_append_right _ _ le_rfl, wordSlice_zero_left,
          List.take_length]
      rw [hY_Ω, hw_sl_Ω.2.2, wordSlice_zero_left] at hsp
      exact ⟨Ω.drop (Y.flatten.length + w.length), by rw [hsp, List.take_append_drop]⟩
    rcases ht_suf with ⟨l, hl⟩
    rcases hYW_pre with ⟨r, hr⟩
    have hsp : Ω = l ++ t ++ r := by simp [← hr, ← hl, List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hl_len : l.length = Y.flatten.length + w.length - p.length := by
      have := congrArg List.length hl
      rw [List.length_append, List.length_append, ht_len] at this; omega
    have ht_tight : IsTightAffixSeqAt p q Ω false [t] l.length (l.length + t.length) :=
      ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht_in
        (List.ne_nil_of_length_pos (by rw [ht_len]; omega))),
        by rwa [List.flatten_singleton]⟩
    have hle := hYblk.1.2 false [t] l.length (l.length + t.length) ht_tight
      (by rw [sliceIntersect_iff, ht_len]; omega)
    rw [ht_len] at hle; omega
  have hY'cap : IsCappedSufSeq p q Ω' (flipSufSeq p q Y) 0 Y.flatten.length := by
    refine ⟨⟨hYt.1.flip hc, hY'_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    cases isPre
    · exact no_tightSufSeq_past_flip hc hYt hY'_sl hno_cross hno_after
        ((isTightAffixSeq_false _ _ _).mp hR.1) hR.2 hinter
    · by_contra h_gt
      have hy_gt : Y.flatten.length < eR := Nat.lt_of_not_ge h_gt
      have hRt := (isTightAffixSeq_true _ _ _).mp hR.1
      let n := R.length - 1
      have hn_lt : n < R.length := Nat.sub_lt hRt.1.pos_length Nat.zero_lt_one
      have hrn_in := hRt.1.last_inPair hRt.1.pos_length
      have hrn_sl := isSliceAt_affixElem hR.2 hn_lt
      have hend_n : affixElemEnd bR R n = eR := by
        dsimp only [n]; rw [affixElemEnd_def, sufSeqElemEnd_def,
          show R.length - 1 + 1 = R.length by have := hRt.1.pos_length; omega, List.take_length]
        exact hR.2.end_eq.symm
      rw [hend_n] at hrn_sl
      set bRn := affixElemStart bR R n
      have hbRn_le_eR : bRn ≤ eR := hrn_sl.1
      have hbRn_ge : Y.flatten.length ≤ bRn := by
        by_contra hlt_n
        have hrn_tight := isTightSufSeq_singleton hpq hrn_in (hRt.1.get_ne_nil hn_lt)
        have hle_n := no_tightSufSeq_past_flip hc hYt hY'_sl hno_cross hno_after hrn_tight
          ⟨hrn_sl.1, hrn_sl.2.1, by rw [List.flatten_singleton]; exact hrn_sl.2.2⟩
          (by rw [sliceIntersect_iff]; omega)
        omega
      have heR_le : eR ≤ Y.flatten.length + δ.length := by
        have := hR.2.2.1; dsimp only [Ω'] at this
        rwa [List.length_append, hy_len] at this
      have hδ_sl : IsSliceAt δ R[n] (bRn - Y.flatten.length) (eR - Y.flatten.length) := by
        refine ⟨by omega, by omega, ?_⟩
        have ha := wordSlice_append_left Y' δ (bRn - Y.flatten.length) (eR - Y.flatten.length)
        rw [hy_len, show Y.flatten.length + (bRn - Y.flatten.length) = bRn by omega,
          show Y.flatten.length + (eR - Y.flatten.length) = eR by omega, hrn_sl.2.2] at ha
        exact ha.symm
      exact (hasNoAffixSeq_iff_no_inPair hpq hYt.1.p_ne_nil).mp hδ (bRn - Y.flatten.length) R[n]
        hrn_in (by rwa [show bRn - Y.flatten.length + R[n].length = eR - Y.flatten.length by
          have := hrn_sl.length_eq; omega])
  rw [hy_len]
  refine ⟨hY'cap, ?_⟩
  rintro ⟨S, bS, eS, _, _, _, hSt, hcb⟩
  have hy_le_bS : Y.flatten.length ≤ bS := hcb.2.2.1
  have hbS_le_eS : bS ≤ eS := hcb.2.1.1.2.1
  have heS_le : eS ≤ Y.flatten.length + δ.length := by
    have := hcb.2.1.1.2.2.1; dsimp only [Ω'] at this
    rwa [List.length_append, hy_len] at this
  have hS_δ : IsSliceAt δ S.flatten (bS - Y.flatten.length) (eS - Y.flatten.length) := by
    refine ⟨by omega, by omega, ?_⟩
    have ha := wordSlice_append_left Y' δ (bS - Y.flatten.length) (eS - Y.flatten.length)
    rw [hy_len, show Y.flatten.length + (bS - Y.flatten.length) = bS by omega,
      show Y.flatten.length + (eS - Y.flatten.length) = eS by omega, hcb.2.1.1.2.2.2] at ha
    exact ha.symm
  exact hδ ⟨true, S, bS - Y.flatten.length, eS - Y.flatten.length,
    (isAffixSeq_true _ _ _).mpr hSt.1, hS_δ⟩

/-- Right-to-left dual of `blocked_after_y_flip`: if `{p, q}` is compatible, `δ` contains no
`{p, q}`-affix sequence, and tight `Z` is blocked inside `δ ++ Z_C`, then `Z'` is blocked inside
`δ ++ Z'_C`. -/
theorem blocked_after_z_flip {p q δ : List A} {Z : List (List A)}
    (hc : IsCompatible p q) (hZt : IsTightPreSeq p q Z) (hδ : HasNoAffixSeq p q δ)
    (hZblk : IsBlockedPreSeq p q (δ ++ Z.flatten) Z δ.length (δ ++ Z.flatten).length) :
    IsBlockedPreSeq p q (δ ++ (flipPreSeq p q Z).flatten) (flipPreSeq p q Z)
      δ.length (δ ++ (flipPreSeq p q Z).flatten).length := by
  have hpq : p.length = q.length := hc.length_eq
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have hΩ_rev : (δ ++ Z.flatten).reverse = (revWordSeq Z).flatten ++ δ.reverse := by simp
  have hΩ'_rev : (δ ++ (flipPreSeq p q Z).flatten).reverse =
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ δ.reverse := by
    rw [List.reverse_append, ← flatten_revWordSeq, revWordSeq_flipPreSeq]
  have hZr_blk : IsBlockedSufSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ δ.reverse) (revWordSeq Z) 0 (revWordSeq Z).flatten.length := by
    have hr := (isBlockedPreSeq_reverse_iff (Ω := δ ++ Z.flatten) (by simp) le_rfl).mpr hZblk
    rwa [hΩ_rev, Nat.sub_self, show (δ ++ Z.flatten).length - δ.length =
        (revWordSeq Z).flatten.length by simp] at hr
  have hres := blocked_after_y_flip hc.reverse
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt)
    (hasNoAffixSeq_reverse_iff.mpr hδ) hZr_blk
  rw [← hΩ'_rev, ← revWordSeq_flipPreSeq, flatten_revWordSeq, List.length_reverse, hz_len,
    show Z.flatten.length = (δ ++ (flipPreSeq p q Z).flatten).length - δ.length by
      simp [hz_len],
    show (0 : ℕ) = (δ ++ (flipPreSeq p q Z).flatten).length -
      (δ ++ (flipPreSeq p q Z).flatten).length by simp] at hres
  exact (isBlockedPreSeq_reverse_iff (Ω := δ ++ (flipPreSeq p q Z).flatten)
    (by simp) le_rfl).mp hres

/-- Non-tight counterexample to the literal statement of `lem-blockedAfterYZFlip` (`L5598–5606`):
for `p = [0, 0, 0]`, `q = [1, 1, 1]`, non-tight `Y = [[0, 0, 0], [1, 1]]`, and `δ = [0]`, `δ`
contains no `{p, q}`-affix sequence and `Y` is blocked inside `Y_C ++ δ = [0, 0, 0, 1, 1, 0]`,
yet `Y'` is NOT capped (hence not blocked) inside `Y'_C ++ δ = [1, 1, 1, 0, 0, 0]`. -/
theorem blockedAfterFlip_counterexample_nonTight :
    let p : List ℕ := [0, 0, 0]
    let q : List ℕ := [1, 1, 1]
    let Y : List (List ℕ) := [[0, 0, 0], [1, 1]]
    let δ : List ℕ := [0]
    IsCompatible p q ∧
    IsSufSeq p q Y ∧
    ¬ IsTightSufSeq p q Y ∧
    HasNoAffixSeq p q δ ∧
    IsBlockedSufSeq p q (Y.flatten ++ δ) Y 0 Y.flatten.length ∧
    ¬ IsCappedSufSeq p q ((flipSufSeq p q Y).flatten ++ δ) (flipSufSeq p q Y)
      0 (flipSufSeq p q Y).flatten.length := by
  dsimp only
  obtain ⟨hc, hY, hnot_Yt, _, hYcap_big, _, _, _, _, _⟩ :=
    betaCleanOrBridge_counterexample_nonTight
  have hδ : HasNoAffixSeq [0, 0, 0] [1, 1, 1] [0] := by
    rw [hasNoAffixSeq_iff_no_inPair (p := [0, 0, 0]) (q := [1, 1, 1]) rfl (by decide)]
    intro b t ht hsl
    have htl : t.length = 3 := by rcases ht with rfl | rfl <;> rfl
    have := hsl.2.1; simp [htl] at this
  have hYcap : IsCappedSufSeq [0, 0, 0] [1, 1, 1] ([0, 0, 0, 1, 1, 0]) [[0, 0, 0], [1, 1]] 0 5 := by
    refine ⟨⟨hY, by decide, by decide, by decide⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    have hR_big : IsTightAffixSeqAt [0, 0, 0] [1, 1, 1]
        ([[0, 0, 0], [1, 1]].flatten ++ [0, 2] ++ [[0, 0, 0]].flatten) isPre R bR eR := by
      refine ⟨hR.1, hR.2.1, by have := hR.2.2.1; simp at this ⊢; omega, ?_⟩
      have hw := wordSlice_append_right ([0, 0, 0, 1, 1, 0]) [2, 0, 0, 0] (i := bR) hR.2.2.1
      exact hw.trans hR.2.2.2
    exact hYcap_big.2 isPre R bR eR hR_big hinter
  have hYblk : IsBlockedSufSeq [0, 0, 0] [1, 1, 1] ([0, 0, 0, 1, 1, 0])
      [[0, 0, 0], [1, 1]] 0 5 := by
    refine ⟨hYcap, ?_⟩
    rintro ⟨Z, bZ, eZ, _, _, _, hZt, hcb⟩
    have hbZ_ge : 5 ≤ bZ := hcb.2.2.1
    have heZ_le : eZ ≤ 6 := hcb.2.1.1.2.2.1
    have hlast_lt : Z.length - 1 < Z.length := Nat.sub_lt hZt.1.pos_length Nat.zero_lt_one
    have hzl_len : Z[Z.length - 1].length = 3 := by
      rcases hZt.1.last_inPair hZt.1.pos_length with h | h <;> rw [h] <;> rfl
    have hsl_l := isSliceAt_affixElem hcb.2.1.1.2 hlast_lt
    have := hsl_l.length_eq
    have := affixElemEnd_le hcb.2.1.1.2 (Z.length - 1)
    have := le_affixElemStart bZ Z (Z.length - 1)
    omega
  have hnot_cap' : ¬ IsCappedSufSeq [0, 0, 0] [1, 1, 1]
      ((flipSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1, 1]]).flatten ++ [0])
      (flipSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1, 1]]) 0
      (flipSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1, 1]]).flatten.length := by
    have hY'_eq : (flipSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1, 1]]).flatten =
        [1, 1, 1, 0, 0] := by
      rw [flipSufSeq_def]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, sflp_def,
        pflp_def]
      decide
    intro hcap
    have ht : IsTightAffixSeqAt [0, 0, 0] [1, 1, 1] ([1, 1, 1, 0, 0] ++ [0]) false [[0, 0, 0]]
        3 6 :=
      ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton rfl (Or.inl rfl) (by decide)),
        by decide, by decide, by decide⟩
    have hle := hcap.2 false [[0, 0, 0]] 3 6 (by rwa [hY'_eq])
      (by rw [hY'_eq, sliceIntersect_iff]; decide)
    rw [hY'_eq] at hle; simp at hle
  exact ⟨hc, hY, hnot_Yt, hδ, hYblk, hnot_cap'⟩

end BlockedAfterFlip

end Papers.arxiv_2610_31967

