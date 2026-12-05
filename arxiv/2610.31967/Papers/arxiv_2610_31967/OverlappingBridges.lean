module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.Bridges
import Mathlib.Data.List.Infix

/-!
# Clean Gaps and Overlapping Bridges

This module formalizes Lemma `lem-betaCleanOrBridge` and the sharp repair of
Lemma `lem-overlappingBridges` from Section 6 of Ramin Naimi, *Swapping compatible words*
(`arXiv:2610.31967`), together with public counterexamples for both source discrepancies:

- `beta_clean_or_bridge` (`lem-betaCleanOrBridge`, lines 5361–5396) for tight capped `Y, Z`, and
  `betaCleanOrBridge_counterexample_nonTight`.
- `IsBridge.mflp_eq_of_beta_eq`, `IsBridge.isDualBridge_iff_of_beta_eq`,
  `IsDualBridgeWith.eq_bridge_of_beta_eq`, `bridgeFlipGap`, and
  `IsBridge.bridgeFlipGap_eq_of_beta_eq` (`lem-overlappingBridges`, lines 5541–5567), plus
  `overlappingBridges_counterexample`.

## Main declarations

- `Papers.arxiv_2610_31967.beta_clean_or_bridge`: `lem-betaCleanOrBridge`.
- `Papers.arxiv_2610_31967.betaCleanOrBridge_counterexample_nonTight`: non-tight counterexample.
- `Papers.arxiv_2610_31967.IsBridge.mflp_eq_of_beta_eq`,
  `Papers.arxiv_2610_31967.IsBridge.isDualBridge_iff_of_beta_eq`,
  `Papers.arxiv_2610_31967.IsDualBridgeWith.eq_bridge_of_beta_eq`: repaired
  `lem-overlappingBridges`.
- `Papers.arxiv_2610_31967.bridgeFlipGap`,
  `Papers.arxiv_2610_31967.IsBridge.bridgeFlipGap_eq_of_beta_eq`: canonical bridge-flipped gap
  word and its bridge-independence.
- `Papers.arxiv_2610_31967.overlappingBridges_counterexample`: counterexample to literal
  non-dual bridge uniqueness.

## Source correspondence

- `lem-betaCleanOrBridge` (`L5361–5396`) -> `Papers.arxiv_2610_31967.beta_clean_or_bridge`
- `lem-overlappingBridges` (`L5541–5567`) ->
  `Papers.arxiv_2610_31967.IsBridge.mflp_eq_of_beta_eq`,
  `Papers.arxiv_2610_31967.IsBridge.isDualBridge_iff_of_beta_eq`,
  `Papers.arxiv_2610_31967.IsDualBridgeWith.eq_bridge_of_beta_eq`,
  `Papers.arxiv_2610_31967.IsBridge.bridgeFlipGap_eq_of_beta_eq`

## Formalization Notes

- **Tightness of `Y, Z` in `lem-betaCleanOrBridge` (`L5361`)**: `IsCappedSufSeq` and
  `IsCappedPreSeq` only test against tight `{p, q}`-affix sequences (`L968`), so non-tight `Y` can
  be vacuously capped yet extendable (`betaCleanOrBridge_counterexample_nonTight`). Requiring
  `IsTightSufSeq p q Y` and `IsTightPreSeq p q Z` restores the lemma.
- **`lem-overlappingBridges` (`L5541–5567`)**: Non-dual bridges sharing `β ≠ []` need not have
  equal `(α, γ)` even when `(Y, Z)` is tight and capped-bridged inside `Y_C ++ β ++ Z_C`
  (`overlappingBridges_counterexample`), because `(Y, βγ)` and `(Y, βγ₁)` start their last entries
  at the same index `|Y_C|` rather than strictly before one another (`lem-SufSeqsCoflip`). However,
  any two bridges sharing `β` have identical `mflp`, equivalent `IsDualBridge` status (`β ≠ []`),
  and equal `(α, γ)` whenever dual (`β ≠ []`), so `bridgeFlipGap` is independent of the bridge.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section BetaCleanOrBridge

variable {A : Type*}

private lemma append3_eq_inj {a₁ b₁ c₁ a₂ b₂ c₂ : List A}
    (ha : a₁.length = a₂.length) (hb : b₁.length = b₂.length)
    (h : a₁ ++ b₁ ++ c₁ = a₂ ++ b₂ ++ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 := List.append_inj (by simpa [List.append_assoc] using h) ha
  have h2 := List.append_inj h1.2 hb
  exact ⟨h1.1, h2.1, h2.2⟩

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

private lemma not_only_left_intersect {p q β t : List A} {Y Z : List (List A)} {bt : ℕ}
    (hYt : IsTightSufSeq p q Y)
    (hYcap : IsCappedSufSeq p q (Y.flatten ++ β ++ Z.flatten) Y 0 Y.flatten.length)
    (ht : InPair p q t)
    (hs_t : IsSliceAt ((flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten)
      t bt (bt + t.length))
    (hinter_β : SliceIntersect (flipSufSeq p q Y).flatten.length
      ((flipSufSeq p q Y).flatten.length + β.length) bt (bt + t.length))
    (hinter_Y : SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length)) :
    SliceIntersect ((flipSufSeq p q Y).flatten.length + β.length)
      ((flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten).length
      bt (bt + t.length) := by
  by_contra hno_Z
  have hpq : p.length = q.length := hYt.1.1
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω := Y.flatten ++ β ++ Z.flatten
  set Ω' := Y' ++ β ++ Z'
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have ht_len : t.length = p.length := ht.length_eq hpq
  have hΩ'_len : Ω'.length = Y'.length + β.length + Z'.length := by
    change (Y' ++ β ++ Z').length = _; rw [List.length_append, List.length_append]
  have hbt_end_le : bt + t.length ≤ Ω'.length := hs_t.2.1
  rw [sliceIntersect_iff] at hinter_β hinter_Y hno_Z
  have hbt_lt : bt < Y'.length := by omega
  have hy_lt_end : Y'.length < bt + t.length := by omega
  have hend_le_z : bt + t.length ≤ Y'.length + β.length := by omega
  let u := wordSlice Ω' bt Y'.length
  let w := wordSlice Ω' Y'.length (bt + t.length)
  have huw : u ++ w = t :=
    (wordSlice_append_split Ω' hbt_lt.le hy_lt_end.le).trans hs_t.2.2
  have hu_suf : u <:+ Y' := by
    have h1 : u = wordSlice Y' bt Y'.length := wordSlice_left_append3 Y' β Z' le_rfl
    rw [h1, wordSlice_length_right]; exact List.drop_suffix _ _
  have hw_len : w.length = bt + t.length - Y'.length := length_wordSlice_of_le Ω' hbt_end_le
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
      change _ ≤ (Y.flatten ++ β ++ Z.flatten).length
      rw [List.length_append, List.length_append]; omega, ?_⟩
    have h1 : w = wordSlice β 0 (bt + t.length - Y'.length) := by
      dsimp only [w, Ω']; rw [List.append_assoc]
      have ha := wordSlice_append_left Y' (β ++ Z') 0 (bt + t.length - Y'.length)
      rw [Nat.add_zero, show Y'.length + (bt + t.length - Y'.length) = bt + t.length by omega] at ha
      exact ha.trans (wordSlice_append_right β Z' (by omega))
    have h2 : wordSlice Ω Y.flatten.length (bt + t.length) =
        wordSlice β 0 (bt + t.length - Y'.length) := by
      dsimp only [Ω]; rw [List.append_assoc]
      have ha := wordSlice_append_left Y.flatten (β ++ Z.flatten) 0 (bt + t.length - Y'.length)
      rw [Nat.add_zero,
        show Y.flatten.length + (bt + t.length - Y'.length) = bt + t.length by omega] at ha
      exact ha.trans (wordSlice_append_right β Z.flatten (by omega))
    exact h2.trans h1.symm
  exact hYcap.not_extendable hYt ⟨hYcap.1, w, bt + t.length, hw_sl_Ω, hYw⟩

private lemma not_only_right_intersect {p q β t : List A} {Y Z : List (List A)} {bt : ℕ}
    (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (_hYcap : IsCappedSufSeq p q (Y.flatten ++ β ++ Z.flatten) Y 0 Y.flatten.length)
    (hZcap : IsCappedPreSeq p q (Y.flatten ++ β ++ Z.flatten) Z
      (Y.flatten.length + β.length) (Y.flatten ++ β ++ Z.flatten).length)
    (ht : InPair p q t)
    (hs_t : IsSliceAt ((flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten)
      t bt (bt + t.length))
    (hinter_β : SliceIntersect (flipSufSeq p q Y).flatten.length
      ((flipSufSeq p q Y).flatten.length + β.length) bt (bt + t.length))
    (hinter_Z : SliceIntersect ((flipSufSeq p q Y).flatten.length + β.length)
      ((flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten).length
      bt (bt + t.length)) :
    SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length) := by
  have hpq : p.length = q.length := hYt.1.1
  set Ω := Y.flatten ++ β ++ Z.flatten
  set Ω' := (flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten
  have hy_len : (flipSufSeq p q Y).flatten.length = Y.flatten.length :=
    length_flatten_flipSufSeq hpq Y
  have hz_len : (flipPreSeq p q Z).flatten.length = Z.flatten.length :=
    length_flatten_flipPreSeq hpq Z
  have hΩ_len : Ω.length = Y.flatten.length + β.length + Z.flatten.length := by
    change (Y.flatten ++ β ++ Z.flatten).length = _; rw [List.length_append, List.length_append]
  have hΩ'_len : Ω'.length = Ω.length := by
    dsimp only [Ω']
    rw [List.length_append, List.length_append, hΩ_len, hy_len, hz_len]
  have hΩ_rev : Ω.reverse = (revWordSeq Z).flatten ++ β.reverse ++ (revWordSeq Y).flatten := by
    simp [Ω, List.append_assoc]
  have hΩ'_rev : Ω'.reverse =
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ β.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten := by
    dsimp only [Ω']
    rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq, flatten_revWordSeq]
    simp [List.append_assoc]
  have hZcap_r : IsCappedSufSeq p.reverse q.reverse
      ((revWordSeq Z).flatten ++ β.reverse ++ (revWordSeq Y).flatten) (revWordSeq Z)
      0 (revWordSeq Z).flatten.length := by
    have hr := (isCappedPreSeq_reverse_iff (by omega) le_rfl).mpr hZcap
    rwa [hΩ_rev, show Ω.length - Ω.length = 0 by omega,
      show Ω.length - (Y.flatten.length + β.length) = (revWordSeq Z).flatten.length by
        rw [flatten_revWordSeq, List.length_reverse]; omega] at hr
  let bt_r := Ω'.length - (bt + t.length)
  have hbt_end_le : bt + t.length ≤ Ω'.length := hs_t.2.1
  have hs_tr : IsSliceAt
      ((flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++ β.reverse ++
        (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten)
      t.reverse bt_r (bt_r + t.reverse.length) := by
    have hr := hs_t.reverse
    rwa [hΩ'_rev, show Ω'.length - bt = bt_r + t.reverse.length by
      rw [List.length_reverse]; omega] at hr
  have hZr_len : (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length =
      Z.flatten.length := by
    rw [← revWordSeq_flipPreSeq, flatten_revWordSeq, List.length_reverse, hz_len]
  rw [sliceIntersect_iff] at hinter_β hinter_Z ⊢
  have hinter_βr : SliceIntersect
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length
      ((flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length + β.reverse.length)
      bt_r (bt_r + t.reverse.length) := by
    rw [sliceIntersect_iff, hZr_len, List.length_reverse, List.length_reverse]; omega
  have hinter_Zr : SliceIntersect 0
      (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length
      bt_r (bt_r + t.reverse.length) := by
    rw [sliceIntersect_iff, hZr_len, List.length_reverse]; omega
  have hres := not_only_left_intersect (Y := revWordSeq Z) (Z := revWordSeq Y)
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt) hZcap_r (inPair_reverse.mpr ht)
    hs_tr hinter_βr hinter_Zr
  rw [sliceIntersect_iff, ← hΩ'_rev, List.length_reverse, hZr_len, List.length_reverse,
    List.length_reverse] at hres
  omega

/-- Lemma `lem-betaCleanOrBridge` (`L5361–5396`) for tight `Y, Z`: if `{p, q}` is compatible,
`Y` and `Z` are tight `{p, q}`-suffix and `{p, q}`-prefix sequences capped inside
`Y_C ++ β ++ Z_C`, and `t ∈ {p, q}` inside `Y'_C ++ β ++ Z'_C` intersects `β` and at least one of
`Y'_C` and `Z'_C`, then `(Y'_C ∩ t, β, t ∩ Z'_C)` is a bridge from `Y` to `Z`. -/
theorem beta_clean_or_bridge {p q β t : List A} {Y Z : List (List A)} {bt : ℕ}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hYcap : IsCappedSufSeq p q (Y.flatten ++ β ++ Z.flatten) Y 0 Y.flatten.length)
    (hZcap : IsCappedPreSeq p q (Y.flatten ++ β ++ Z.flatten) Z
      (Y.flatten.length + β.length) (Y.flatten ++ β ++ Z.flatten).length)
    (ht : InPair p q t)
    (hs_t : IsSliceAt ((flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten)
      t bt (bt + t.length))
    (hinter_β : SliceIntersect (flipSufSeq p q Y).flatten.length
      ((flipSufSeq p q Y).flatten.length + β.length) bt (bt + t.length))
    (hinter_YZ : SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length) ∨
      SliceIntersect ((flipSufSeq p q Y).flatten.length + β.length)
        ((flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten).length
        bt (bt + t.length)) :
    let Ω' := (flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten
    let yLen := (flipSufSeq p q Y).flatten.length
    IsBridge p q Y Z
      (spanInter Ω' 0 yLen bt (bt + t.length))
      β
      (spanInter Ω' bt (bt + t.length) (yLen + β.length) Ω'.length) := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have ht_len : t.length = p.length := ht.length_eq hpq
  have hinter_Y : SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length) := by
    rcases hinter_YZ with hY | hZ
    · exact hY
    · exact not_only_right_intersect hYt hZt hYcap hZcap ht hs_t hinter_β hZ
  have hinter_Z : SliceIntersect ((flipSufSeq p q Y).flatten.length + β.length)
      ((flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten).length
      bt (bt + t.length) :=
    not_only_left_intersect hYt hYcap ht hs_t hinter_β hinter_Y
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set Ω := Y.flatten ++ β ++ Z.flatten
  set Ω' := Y' ++ β ++ Z'
  have hy_len : Y'.length = Y.flatten.length := length_flatten_flipSufSeq hpq Y
  have hz_len : Z'.length = Z.flatten.length := length_flatten_flipPreSeq hpq Z
  have hΩ'_len : Ω'.length = Y'.length + β.length + Z'.length := by
    change (Y' ++ β ++ Z').length = _; rw [List.length_append, List.length_append]
  have hbt_end_le : bt + t.length ≤ Ω'.length := hs_t.2.1
  rw [sliceIntersect_iff] at hinter_β hinter_Y hinter_Z
  have hbt_lt : bt < Y'.length := by omega
  have hz_lt_end : Y'.length + β.length < bt + t.length := by omega
  have hb_pos : 0 < β.length := by omega
  let α := spanInter Ω' 0 Y'.length bt (bt + t.length)
  let γ := spanInter Ω' bt (bt + t.length) (Y'.length + β.length) Ω'.length
  have ha_eq : α = wordSlice Ω' bt Y'.length := by
    dsimp only [α]; rw [spanInter_def, Nat.max_eq_right (Nat.zero_le _),
      Nat.min_eq_left (by omega)]
  have hg_eq : γ = wordSlice Ω' (Y'.length + β.length) (bt + t.length) := by
    dsimp only [γ]; rw [spanInter_def, Nat.max_eq_right (by omega), Nat.min_eq_left hbt_end_le]
  have ht_split : α ++ β ++ γ = t := by
    rw [ha_eq, hg_eq]
    have h1 := wordSlice_append_split Ω' hbt_lt.le (Nat.le_add_right Y'.length β.length)
    have h2 := wordSlice_append_split Ω' (by omega : bt ≤ Y'.length + β.length) hz_lt_end.le
    rw [wordSlice_mid_append3 Y' β Z'] at h1
    rw [← h1] at h2; exact h2.trans hs_t.2.2
  have ha_len : α.length = Y'.length - bt := by
    rw [ha_eq]; exact length_wordSlice_of_le Ω' (by omega)
  have hg_len : γ.length = bt + t.length - (Y'.length + β.length) := by
    rw [hg_eq]; exact length_wordSlice_of_le Ω' hbt_end_le
  have ha_suf_Y' : α <:+ Y' := by
    rw [ha_eq, wordSlice_left_append3 Y' β Z' le_rfl, wordSlice_length_right]
    exact List.drop_suffix _ _
  have hg_pre_Z' : γ <+: Z' := by
    have hr := wordSlice_right_append3 Y' β Z' 0 (bt + t.length - (Y'.length + β.length))
    rw [Nat.add_zero,
      show Y'.length + β.length + (bt + t.length - (Y'.length + β.length)) =
        bt + t.length by omega] at hr
    rw [hg_eq, hr, wordSlice_zero_left]; exact List.take_prefix _ _
  have ha_pre_pq : α <+: p ∨ α <+: q := by
    have hpre : α <+: t := ⟨β ++ γ, by simpa [List.append_assoc] using ht_split⟩
    rcases ht with rfl | rfl <;> [exact Or.inl hpre; exact Or.inr hpre]
  have hg_suf_pq : γ <:+ p ∨ γ <:+ q := by
    have hsuf : γ <:+ t := ⟨α ++ β, ht_split⟩
    rcases ht with rfl | rfl <;> [exact Or.inl hsuf; exact Or.inr hsuf]
  have ha_two : IsTwoWayBorder p q α :=
    (hYt.1.flip hc).isTwoWayBorder_of_isPrefix_suffix hc ha_pre_pq ha_suf_Y'
  have hg_two : IsTwoWayBorder p q γ :=
    (hZt.1.flip hc).isTwoWayBorder_of_isSuffix_prefix hc hg_suf_pq hg_pre_Z'
  have hfa_suf_Y : flp p q α <:+ Y.flatten :=
    ((hYt.1.flp_suffix_iff hc ha_two).mp ha_suf_Y')
  have hfg_pre_Z : flp p q γ <+: Z.flatten :=
    ((hZt.1.flp_prefix_iff hc hg_two).mp hg_pre_Z')
  have hb_ne_mflp : β ≠ mflp p q α β γ := by
    intro hbm
    obtain ⟨bt_p, hbt_p⟩ := inPair_iff_exists_pickPair.mp (ht_split.symm ▸ ht)
    have hfl := pickPair_eq_pflp_mflp_sflp hpq hbt_p
    rw [← flp_def, ← hg_two.flp_eq_sflp, ← hbm] at hfl
    let t' := flp p q α ++ β ++ flp p q γ
    have ht'_in : InPair p q t' := inPair_iff_exists_pickPair.mpr ⟨!bt_p, hfl.symm⟩
    have ht'_sl : IsSliceAt Ω [t'].flatten bt (bt + t'.length) := by
      rw [List.flatten_singleton]
      have hsl := isSliceAt_bridge_in_ambient (m := β) hfa_suf_Y hfg_pre_Z
      have hb_eq : Y.flatten.length - (flp p q α).length = bt := by
        rw [length_flp hpq]; omega
      have he_eq : Y.flatten.length + β.length + (flp p q γ).length = bt + t'.length := by
        dsimp only [t']; simp only [List.length_append, length_flp hpq]; omega
      rwa [hb_eq, he_eq] at hsl
    have ht'_tight : IsTightAffixSeqAt p q Ω false [t'] bt (bt + t'.length) := by
      refine ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht'_in ?_), ht'_sl⟩
      exact List.ne_nil_of_length_pos (by rw [ht'_in.length_eq hpq]; omega)
    have hinter_t' : SliceIntersect 0 Y.flatten.length bt (bt + t'.length) := by
      rw [sliceIntersect_iff, ht'_in.length_eq hpq]; omega
    have hle := hYcap.2 false [t'] bt (bt + t'.length) ht'_tight hinter_t'
    rw [ht'_in.length_eq hpq] at hle; omega
  have ha_ne_flp : α ≠ flp p q α := by
    intro ha_eq_f
    have ha_suf_Y : α <:+ Y.flatten := ha_eq_f.symm ▸ hfa_suf_Y
    let w := α ++ β
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w]; omega)
    have hw_lt : w.length < p.length := by
      have := congrArg List.length ht_split; simp only [List.length_append] at this
      dsimp only [w]; rw [List.length_append]; omega
    have hw_pre_pq : w <+: p ∨ w <+: q := by
      rcases ht with rfl | rfl <;> [exact Or.inl ⟨γ, ht_split⟩; exact Or.inr ⟨γ, ht_split⟩]
    have hwZ : IsPreSeq p q (w :: Z) := by
      refine hZt.1.snoc_left hw_ne hw_lt hw_pre_pq ?_
      rcases hg_pre_Z' with ⟨r, hr⟩
      have ht_pre : t <+: w ++ Z' := ⟨r, by rw [← ht_split, ← hr]; simp [w, List.append_assoc]⟩
      rcases ht with rfl | rfl <;> [exact Or.inl ht_pre; exact Or.inr ht_pre]
    have hw_sl : IsSliceAt Ω w bt (Y.flatten.length + β.length) := by
      rcases ha_suf_Y with ⟨lY, hlY⟩
      have hsp : Ω = lY ++ w ++ Z.flatten := by
        dsimp only [Ω, w]; rw [← hlY]; simp [List.append_assoc]
      have hsl := isSliceAt_of_eq_append hsp
      have hlY_len : lY.length = bt := by
        have := congrArg List.length hlY; rw [List.length_append] at this; omega
      have hlen : bt + w.length = Y.flatten.length + β.length := by
        dsimp only [w]; rw [List.length_append]; omega
      rwa [hlY_len, hlen] at hsl
    exact hZcap.not_extendable hZt ⟨hZcap.1, w, bt, hw_sl, hwZ⟩
  have hg_ne_flp : γ ≠ flp p q γ := by
    intro hg_eq_f
    have hg_pre_Z : γ <+: Z.flatten := hg_eq_f.symm ▸ hfg_pre_Z
    let w := β ++ γ
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w]; omega)
    have hw_lt : w.length < p.length := by
      have := congrArg List.length ht_split; simp only [List.length_append] at this
      dsimp only [w]; rw [List.length_append]; omega
    have hw_suf_pq : w <:+ p ∨ w <:+ q := by
      have hs : w <:+ t := ⟨α, by simpa [w, List.append_assoc] using ht_split⟩
      rcases ht with rfl | rfl <;> [exact Or.inl hs; exact Or.inr hs]
    have hYw : IsSufSeq p q (Y ++ [w]) := by
      refine hYt.1.snoc hw_ne hw_lt hw_suf_pq ?_
      rcases ha_suf_Y' with ⟨l, hl⟩
      have ht_suf : t <:+ Y' ++ w :=
        ⟨l, by rw [← ht_split, ← hl]; simp [w, List.append_assoc]⟩
      rcases ht with rfl | rfl <;> [exact Or.inl ht_suf; exact Or.inr ht_suf]
    have hw_sl : IsSliceAt Ω w Y.flatten.length (bt + t.length) := by
      rcases hg_pre_Z with ⟨rZ, hrZ⟩
      have hsp : Ω = Y.flatten ++ w ++ rZ := by
        dsimp only [Ω, w]; rw [← hrZ]; simp [List.append_assoc]
      have hsl := isSliceAt_of_eq_append hsp
      have hlen : Y.flatten.length + w.length = bt + t.length := by
        dsimp only [w]; rw [List.length_append]; omega
      rwa [hlen] at hsl
    exact hYcap.not_extendable hYt ⟨hYcap.1, w, bt + t.length, hw_sl, hYw⟩
  exact ⟨hYt.1, hZt.1,
    ⟨ht_split.symm ▸ ht, ha_two, hg_two, ha_ne_flp, hg_ne_flp, Or.inl hb_ne_mflp⟩,
    hfa_suf_Y, hfg_pre_Z⟩

/-- Non-tight counterexample to the literal statement of `lem-betaCleanOrBridge` (`L5361–5370`):
for `p = [0, 0, 0]`, `q = [1, 1, 1]`, non-tight `Y = [[0, 0, 0], [1, 1]]`, `β = [0, 2]`, and
`Z = [[0, 0, 0]]`, both `Y` and `Z` are capped inside `Y_C ++ β ++ Z_C` (`IsCappedSufSeq` and
`IsCappedPreSeq`), and `t = [0, 0, 0]` at `[3, 6)` inside `Y'_C ++ β ++ Z'_C` intersects both
`Y'_C` and `β`, yet `(Y'_C ∩ t, β, t ∩ Z'_C) = ([0, 0], [0, 2], [])` is NOT a bridge from `Y` to
`Z`. -/
theorem betaCleanOrBridge_counterexample_nonTight :
    let p : List ℕ := [0, 0, 0]
    let q : List ℕ := [1, 1, 1]
    let Y : List (List ℕ) := [[0, 0, 0], [1, 1]]
    let Z : List (List ℕ) := [[0, 0, 0]]
    let β : List ℕ := [0, 2]
    let Ω := Y.flatten ++ β ++ Z.flatten
    let Ω' := (flipSufSeq p q Y).flatten ++ β ++ (flipPreSeq p q Z).flatten
    let yLen := (flipSufSeq p q Y).flatten.length
    IsCompatible p q ∧
    IsSufSeq p q Y ∧
    ¬ IsTightSufSeq p q Y ∧
    IsPreSeq p q Z ∧
    IsCappedSufSeq p q Ω Y 0 Y.flatten.length ∧
    IsCappedPreSeq p q Ω Z (Y.flatten.length + β.length) Ω.length ∧
    IsSliceAt Ω' [0, 0, 0] 3 6 ∧
    SliceIntersect yLen (yLen + β.length) 3 6 ∧
    SliceIntersect 0 yLen 3 6 ∧
    ¬ IsBridge p q Y Z (spanInter Ω' 0 yLen 3 6) β
      (spanInter Ω' 3 6 (yLen + β.length) Ω'.length) := by
  dsimp only
  have hc : IsCompatible [0, 0, 0] [1, 1, 1] := isCompatible_of_range rfl (by decide)
  have hflp0 : (flipSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0]]).flatten = [1, 1, 1] := by
    simp [flipSufSeq_def]
  have hY : IsSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1, 1]] := by
    have h0 : IsSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0]] :=
      isSufSeq_singleton rfl (Or.inl rfl) (by decide)
    exact h0.snoc (by decide) (by decide) (Or.inr ⟨[1], rfl⟩)
      (Or.inr (by rw [hflp0]; exact ⟨[1, 1], rfl⟩))
  have hnot_Yt : ¬ IsTightSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1, 1]] := by
    intro ht
    have hsl : IsSliceAt ([1, 1, 1] ++ [1, 1]) [1, 1, 1] 1 4 := ⟨by decide, by decide, by decide⟩
    have hno := ht.2 1 (by decide) le_rfl 1 [1, 1, 1] (Or.inr rfl)
    rw [show [[0, 0, 0], [1, 1]].take 1 = [[0, 0, 0]] from rfl, hflp0] at hno
    exact hno hsl ⟨by decide, by decide, by decide⟩
  have hZ : IsPreSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0]] :=
    isPreSeq_singleton rfl (Or.inl rfl) (by decide)
  set Ω : List ℕ := [0, 0, 0, 1, 1, 0, 2, 0, 0, 0]
  have hΩ_eq : ([[0, 0, 0], [1, 1]].flatten ++ [0, 2] ++ [[0, 0, 0]].flatten) = Ω := rfl
  have h_inPair_pos : ∀ (i : ℕ) (t : List ℕ), InPair [0, 0, 0] [1, 1, 1] t →
      IsSliceAt Ω t i (i + t.length) → (i = 0 ∨ i = 7) ∧ t = [0, 0, 0] := by
    intro i t ht hs
    have htl : t.length = 3 := by rcases ht with rfl | rfl <;> rfl
    have hle : i ≤ 7 := by have := hs.2.1; simp [Ω, htl] at this; omega
    have hw : wordSlice Ω i (i + 3) = t := by rw [← htl]; exact hs.2.2
    have hdec : ∀ k ∈ List.range 8,
        (wordSlice Ω k (k + 3) = [0, 0, 0] ∨ wordSlice Ω k (k + 3) = [1, 1, 1]) →
        (k = 0 ∨ k = 7) ∧ wordSlice Ω k (k + 3) = [0, 0, 0] := by decide
    have hres := hdec i (List.mem_range.mpr (by omega)) (hw.symm ▸ ht)
    exact ⟨hres.1, hw.symm.trans hres.2⟩
  have h_no_6 : ∀ w ∈ ([[0, 0, 0], [1, 1, 1]] : List (List ℕ)), (2 : ℕ) ∉ w := by decide
  have h_find_elem : ∀ (R : List (List ℕ)) (m : ℕ), m < R.flatten.length →
      ∃ k : ℕ, ∃ _ : k < R.length, sufSeqElemStart R k ≤ m ∧ m < sufSeqElemEnd R k := by
    intro R
    induction R with
    | nil => intro m hm; simp at hm
    | cons x xs ih =>
      intro m hm
      simp only [List.flatten_cons, List.length_append] at hm
      by_cases hx : m < x.length
      · refine ⟨0, by simp, Nat.zero_le _, ?_⟩
        rw [sufSeqElemEnd_def, List.take_succ_cons, List.take_zero,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        exact hx
      · obtain ⟨j, hj, hsj, hej⟩ := ih (m - x.length) (by omega)
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, ?_⟩
        · rw [sufSeqElemStart_def, List.take_succ_cons, List.flatten_cons, List.length_append]
          rw [sufSeqElemStart_def] at hsj; omega
        · rw [sufSeqElemEnd_def, List.take_succ_cons, List.flatten_cons, List.length_append]
          rw [sufSeqElemEnd_def] at hej; omega
  have h_not_6 : ∀ isPre (R : List (List ℕ)) bR eR,
      IsAffixSeqAt [0, 0, 0] [1, 1, 1] Ω isPre R bR eR → ¬ (bR ≤ 6 ∧ 6 < eR) := by
    rintro isPre R bR eR ⟨hR, hsR⟩ ⟨hb6, he6⟩
    have hm : 6 - bR < R.flatten.length := by rw [hsR.length_eq]; omega
    obtain ⟨k, hk, hst, hen⟩ := h_find_elem R (6 - bR) hm
    have hsl_k := isSliceAt_affixElem hsR hk
    have h2_in_Rk : (2 : ℕ) ∈ R[k] := by
      have hsub : wordSlice Ω 6 7 = [2] := by decide
      have hsp1 := wordSlice_append_split Ω (i := affixElemStart bR R k) (k := 6) (j := 7)
        (by rw [affixElemStart_def]; omega) (by omega)
      have hsp2 := wordSlice_append_split Ω (i := affixElemStart bR R k) (k := 7)
        (j := affixElemEnd bR R k) (by rw [affixElemStart_def]; omega)
        (by rw [affixElemEnd_def]; omega)
      rw [hsub] at hsp1; rw [← hsp1, hsl_k.2.2] at hsp2
      rw [← hsp2]; simp
    cases isPre
    · rcases ((isAffixSeq_false _ _ _).mp hR).get_isSuffix hk with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact h_no_6 [0, 0, 0] (by decide) (hl ▸ List.mem_append_right l h2_in_Rk)
      · exact h_no_6 [1, 1, 1] (by decide) (hl ▸ List.mem_append_right l h2_in_Rk)
    · rcases ((isAffixSeq_true _ _ _).mp hR).get_isPrefix hk with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact h_no_6 [0, 0, 0] (by decide) (hr ▸ List.mem_append_left r h2_in_Rk)
      · exact h_no_6 [1, 1, 1] (by decide) (hr ▸ List.mem_append_left r h2_in_Rk)
  have hYcap : IsCappedSufSeq [0, 0, 0] [1, 1, 1] Ω [[0, 0, 0], [1, 1]] 0 5 := by
    refine ⟨⟨hY, by decide, by decide, by decide⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    rw [sliceIntersect_iff] at hinter
    by_contra hgt
    have he6 : 6 ≤ eR := by omega
    rcases eq_or_lt_of_le he6 with rfl | hlt6
    · cases isPre
      · have hRt := (isTightAffixSeq_false _ _ _).mp hR.1
        have hpos_R : 0 < R.length := hRt.1.pos_length
        have hr0_in := hRt.1.head_inPair hpos_R
        have hr0_sl : IsSliceAt Ω R[0] bR (bR + R[0].length) := by
          simpa [affixElemStart_zero, affixElemEnd_eq_add hpos_R] using
            isSliceAt_affixElem hR.2 hpos_R
        obtain ⟨hbR_eq, hr0_eq⟩ := h_inPair_pos bR R[0] hr0_in hr0_sl
        have hbR0 : bR = 0 := by omega
        subst hbR0
        have hlen_gt1 : 1 < R.length := by
          by_contra hle1
          have h1 : R.length = 1 := by omega
          rcases List.length_eq_one_iff.mp h1 with ⟨x, hx⟩
          subst hx
          simp only [List.getElem_cons_zero] at hr0_eq
          have hf := hR.2.length_eq
          rw [List.flatten_cons, List.flatten_nil, List.append_nil, hr0_eq] at hf
          simp at hf
        have htk1_len : (R.take 1).flatten.length = 3 := by
          rcases R with _ | ⟨x, xs⟩
          · simp at hlen_gt1
          · simp only [List.getElem_cons_zero] at hr0_eq; subst hr0_eq; rfl
        have hr1_sl : IsSliceAt Ω R[1] 3 (3 + R[1].length) := by
          have hs := isSliceAt_affixElem hR.2 hlen_gt1
          rwa [affixElemEnd_eq_add hlen_gt1, affixElemStart_def, sufSeqElemStart_def,
            htk1_len, Nat.zero_add] at hs
        have hr1_lt : R[1].length < 3 := hRt.1.get_lt_length le_rfl hlen_gt1
        have hr1_pos : 0 < R[1].length := List.length_pos_of_ne_nil (hRt.1.get_ne_nil hlen_gt1)
        have hlen12 : R[1].length = 1 ∨ R[1].length = 2 := by omega
        have htk1 : (flipSufSeq [0, 0, 0] [1, 1, 1] (R.take 1)).flatten = [1, 1, 1] := by
          rcases R with _ | ⟨x, xs⟩
          · simp at hlen_gt1
          · simp only [List.getElem_cons_zero] at hr0_eq; subst hr0_eq
            rw [List.take_succ_cons, List.take_zero, flipSufSeq_def]
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              sflp_def, pflp_def]
            decide
        rcases hlen12 with hl1 | hl2
        · have hr1_eq : R[1] = [1] := by
            have := hr1_sl.2.2; rw [hl1] at this; exact this.symm.trans (by decide)
          have hlen_gt2 : 2 < R.length := by
            by_contra hle2
            have h2 : R.length = 2 := by omega
            rcases R with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
            · simp at h2
            · simp at h2
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hr0_eq hr1_eq
              have hf := hR.2.length_eq; simp [hr0_eq, hr1_eq] at hf
            · simp at h2
          have htk2_len : (R.take 2).flatten.length = 4 := by
            rcases R with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
            · simp at hlen_gt2
            · simp at hlen_gt2
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hr0_eq hr1_eq
              subst hr0_eq hr1_eq; rfl
          have hr2_sl : IsSliceAt Ω R[2] 4 (4 + R[2].length) := by
            have hs := isSliceAt_affixElem hR.2 hlen_gt2
            rwa [affixElemEnd_eq_add hlen_gt2, affixElemStart_def, sufSeqElemStart_def,
              htk2_len, Nat.zero_add] at hs
          have hr2_lt : R[2].length < 3 := hRt.1.get_lt_length (by decide) hlen_gt2
          have hr2_pos : 0 < R[2].length := List.length_pos_of_ne_nil (hRt.1.get_ne_nil hlen_gt2)
          have h2_le : 4 + R[2].length ≤ 6 := by
            have := affixElemEnd_le hR.2 2
            rwa [affixElemEnd_eq_add hlen_gt2, affixElemStart_def, sufSeqElemStart_def,
              htk2_len, Nat.zero_add] at this
          have hr2_eq : R[2] = [1, 0] ∨ R[2] = [1] := by
            have h12 : R[2].length = 2 ∨ R[2].length = 1 := by omega
            rcases h12 with h_2 | h_1
            · left; have := hr2_sl.2.2; rw [h_2] at this; exact this.symm.trans (by decide)
            · right; have := hr2_sl.2.2; rw [h_1] at this; exact this.symm.trans (by decide)
          rcases hr2_eq with hr2_10 | hr2_1
          · rcases hRt.1.get_isSuffix hlen_gt2 with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
              (rw [hr2_10] at hl; have := congrArg List.reverse hl; simp at this)
          · rcases R with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, xs⟩⟩⟩
            · simp at hlen_gt2
            · simp at hlen_gt2
            · simp at hlen_gt2
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hr0_eq hr1_eq hr2_1
              subst hr0_eq hr1_eq hr2_1
              have hext2 := hRt.1.get_suffix_inPair (j := 2) (by decide) (by simp)
              have htk2 : ([0, 0, 0] :: [1] :: [1] :: xs).take 2 = [[0, 0, 0], [1]] := rfl
              have hflp2 : (flipSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1]]).flatten =
                  [1, 1, 1, 0] := by
                rw [flipSufSeq_def]
                simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
                  sflp_def, pflp_def]
                decide
              change _ <:+ _ ++ [1] ∨ _ <:+ _ ++ [1] at hext2
              rw [htk2, hflp2] at hext2
              rcases hext2 with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
                (have := congrArg List.reverse hl; simp at this)
        · have hr1_eq : R[1] = [1, 1] := by
            have := hr1_sl.2.2; rw [hl2] at this; exact this.symm.trans (by decide)
          have hno1 := hRt.2 1 hlen_gt1 le_rfl 1 [1, 1, 1] (Or.inr rfl)
          rw [htk1, hr1_eq] at hno1
          exact hno1 ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      · have hRt := (isTightAffixSeq_true _ _ _).mp hR.1
        have hlast_lt : R.length - 1 < R.length := Nat.sub_lt hRt.1.pos_length Nat.zero_lt_one
        have hrl_in := hRt.1.last_inPair hRt.1.pos_length
        have hrl_sl := isSliceAt_affixElem hR.2 hlast_lt
        have hend_eq : affixElemEnd bR R (R.length - 1) = 6 := by
          rw [affixElemEnd_def, sufSeqElemEnd_def,
            show R.length - 1 + 1 = R.length by omega, List.take_length]
          exact hR.2.end_eq.symm
        have hlen_rl : R[R.length - 1].length = 3 := by
          rcases hrl_in with h | h <;> rw [h] <;> rfl
        have hst_eq : affixElemStart bR R (R.length - 1) = 3 := by
          have := affixElemEnd_eq_add (b := bR) hlast_lt; omega
        rw [hst_eq, hend_eq] at hrl_sl
        obtain ⟨hb3, _⟩ := h_inPair_pos 3 R[R.length - 1] hrl_in (by rwa [hlen_rl])
        omega
    · exact h_not_6 isPre R bR eR hR.isAffixSeqAt ⟨by omega, hlt6⟩
  have hZcap : IsCappedPreSeq [0, 0, 0] [1, 1, 1] Ω [[0, 0, 0]] 7 10 := by
    refine ⟨⟨hZ, by decide, by decide, by decide⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    rw [sliceIntersect_iff] at hinter
    by_contra hlt7
    exact h_not_6 isPre R bR eR hR.isAffixSeqAt ⟨by omega, by omega⟩
  have hY'_eq : (flipSufSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0], [1, 1]]).flatten =
      [1, 1, 1, 0, 0] := by
    rw [flipSufSeq_def]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, sflp_def, pflp_def]
    decide
  have hZ'_eq : (flipPreSeq [0, 0, 0] [1, 1, 1] [[0, 0, 0]]).flatten = [1, 1, 1] := by
    simp [flipPreSeq_def]
  refine ⟨hc, hY, hnot_Yt, hZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hΩ_eq] using hYcap
  · simpa [hΩ_eq] using hZcap
  · rw [hY'_eq, hZ'_eq]; exact ⟨by decide, by decide, by decide⟩
  · rw [hY'_eq, sliceIntersect_iff]; decide
  · rw [hY'_eq, sliceIntersect_iff]; decide
  · rw [hY'_eq, hZ'_eq]
    intro hbr
    rcases hbr.2.2.1.1 with h | h <;> exact absurd h (by decide)

end BetaCleanOrBridge

section OverlappingBridges

variable {A : Type*}

/-- First repair of `lem-overlappingBridges` (`L5541–5567`): any two bridges `(α₁, β, γ₁)` and
`(α₂, β, γ₂)` from `Y` to `Z` sharing the same middle word `β` have the exact same middle flip
`mflp p q α₁ β γ₁ = mflp p q α₂ β γ₂`. -/
theorem IsBridge.mflp_eq_of_beta_eq {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α₁ α₂ β γ₁ γ₂ : List A}
    (h₁ : IsBridge p q Y Z α₁ β γ₁) (h₂ : IsBridge p q Y Z α₂ β γ₂) :
    mflp p q α₁ β γ₁ = mflp p q α₂ β γ₂ := by
  by_cases hbn : β = []
  · subst hbn; simp
  · have hpq : p.length = q.length := hc.length_eq
    have hb_pos : 0 < β.length := List.length_pos_of_ne_nil hbn
    set Y' := (flipSufSeq p q Y).flatten
    set Z' := (flipPreSeq p q Z).flatten
    set U := Y' ++ β ++ Z'
    have hs₁ := isSliceAt_bridge_in_ambient (m := β) (h₁.alpha_suffix_flip hc)
      (h₁.gamma_prefix_flip hc)
    have hs₂ := isSliceAt_bridge_in_ambient (m := β) (h₂.alpha_suffix_flip hc)
      (h₂.gamma_prefix_flip hc)
    have ha₁_le : α₁.length ≤ Y'.length := (h₁.alpha_suffix_flip hc).length_le
    have ha₂_le : α₂.length ≤ Y'.length := (h₂.alpha_suffix_flip hc).length_le
    have ht₁_len : (α₁ ++ β ++ γ₁).length = p.length := h₁.2.2.1.1.length_eq hpq
    have ht₂_len : (α₂ ++ β ++ γ₂).length = p.length := h₂.2.2.1.1.length_eq hpq
    have hs₁' : IsSliceAt U (α₁ ++ β ++ γ₁) (Y'.length - α₁.length)
        (Y'.length - α₁.length + (α₁ ++ β ++ γ₁).length) := by
      have heq : Y'.length + β.length + γ₁.length =
          Y'.length - α₁.length + (α₁ ++ β ++ γ₁).length := by
        simp only [List.length_append]; omega
      exact heq ▸ hs₁
    have hs₂' : IsSliceAt U (α₂ ++ β ++ γ₂) (Y'.length - α₂.length)
        (Y'.length - α₂.length + (α₂ ++ β ++ γ₂).length) := by
      have heq : Y'.length + β.length + γ₂.length =
          Y'.length - α₂.length + (α₂ ++ β ++ γ₂).length := by
        simp only [List.length_append]; omega
      exact heq ▸ hs₂
    have hco := hc.inPair_coflip (isPre₁ := true) (isPre₂ := true) h₁.2.2.1.1 hs₁' h₂.2.2.1.1 hs₂'
    rw [wordsCoflipAt_def] at hco
    simp only [↓reduceIte, ← flp_def] at hco
    have hsub := hco.eq_on_subinterval (b := Y'.length) (e := Y'.length + β.length)
      ⟨by omega, by omega⟩ (by omega)
      ⟨by simp only [List.length_append] at *; omega,
       by simp only [List.length_append] at *; omega⟩
    have hf₁ : wordSlice (flp p q (α₁ ++ β ++ γ₁))
        (Y'.length - (Y'.length - α₁.length))
        (Y'.length + β.length - (Y'.length - α₁.length)) = mflp p q α₁ β γ₁ := by
      rw [h₁.2.2.1.flp_append3 hpq,
        show Y'.length - (Y'.length - α₁.length) = (flp p q α₁).length by
          rw [length_flp hpq]; omega,
        show Y'.length + β.length - (Y'.length - α₁.length) =
          (flp p q α₁).length + (mflp p q α₁ β γ₁).length by
          rw [length_flp hpq, length_mflp hpq]; omega]
      exact wordSlice_mid_append3 _ _ _
    have hf₂ : wordSlice (flp p q (α₂ ++ β ++ γ₂))
        (Y'.length - (Y'.length - α₂.length))
        (Y'.length + β.length - (Y'.length - α₂.length)) = mflp p q α₂ β γ₂ := by
      rw [h₂.2.2.1.flp_append3 hpq,
        show Y'.length - (Y'.length - α₂.length) = (flp p q α₂).length by
          rw [length_flp hpq]; omega,
        show Y'.length + β.length - (Y'.length - α₂.length) =
          (flp p q α₂).length + (mflp p q α₂ β γ₂).length by
          rw [length_flp hpq, length_mflp hpq]; omega]
      exact wordSlice_mid_append3 _ _ _
    exact hf₁.symm.trans (hsub.trans hf₂)

/-- Second repair of `lem-overlappingBridges`: for `β ≠ []`, any two bridges from `Y` to `Z`
sharing `β` are simultaneously dual or non-dual. -/
theorem IsBridge.isDualBridge_iff_of_beta_eq {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α₁ α₂ β γ₁ γ₂ : List A} (hbn : β ≠ [])
    (h₁ : IsBridge p q Y Z α₁ β γ₁) (h₂ : IsBridge p q Y Z α₂ β γ₂) :
    IsDualBridge p q Y Z α₁ β γ₁ ↔ IsDualBridge p q Y Z α₂ β γ₂ := by
  have hm := h₁.mflp_eq_of_beta_eq hc h₂
  have hd₁ := dual_bridge_iff hc h₁ hbn
  have hd₂ := dual_bridge_iff hc h₂ hbn
  dsimp only at hd₁ hd₂
  rw [hm] at hd₁
  exact hd₁.symm.trans hd₂

/-- Third repair of `lem-overlappingBridges`: when `β ≠ []` and `(α₁, β, γ₁)` is a *dual* bridge
from `Y` to `Z` with counterpart `(γ₀, β₀, α₀)`, `lem-overlappingBridges` holds literally — ANY
bridge `(α₂, β, γ₂)` from `Y` to `Z` sharing `β` satisfies `α₁ = α₂` and `γ₁ = γ₂`! -/
theorem IsDualBridgeWith.eq_bridge_of_beta_eq {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α₁ α₂ β γ₁ γ₂ γ₀ β₀ α₀ : List A} (hbn : β ≠ [])
    (hdb₁ : IsDualBridgeWith p q Y Z α₁ β γ₁ γ₀ β₀ α₀)
    (h₂ : IsBridge p q Y Z α₂ β γ₂) :
    α₁ = α₂ ∧ γ₁ = γ₂ := by
  have hpq : p.length = q.length := hc.length_eq
  have hm : mflp p q α₁ β γ₁ = mflp p q α₂ β γ₂ := hdb₁.1.mflp_eq_of_beta_eq hc h₂
  obtain ⟨ht_in, bt, hs_t, hinter_Y, hinter_Z, hsp_Y₁, hsp_Z₁⟩ := hdb₁.exists_slice hc
  rw [hm] at hs_t hinter_Z hsp_Y₁ hsp_Z₁
  obtain ⟨γ'₀, β'₀, α'₀, hdb₂, _, hsp_Y₂, hsp_Z₂⟩ :=
    dual_bridge_of_slice hc h₂ hbn ht_in hs_t hinter_Y hinter_Z
  have hfg_eq : flp p q γ₀ = flp p q γ'₀ := hsp_Y₁.symm.trans hsp_Y₂
  have hfa_eq : flp p q α₀ = flp p q α'₀ := hsp_Z₁.symm.trans hsp_Z₂
  obtain ⟨hg₀_two, hg₀_ne, _⟩ := hdb₁.2.1.gamma0_twoWay hpq
  obtain ⟨ha₀_two, _, _⟩ := hdb₁.2.1.alpha0_twoWay hpq
  obtain ⟨hg'₀_two, _, _⟩ := hdb₂.2.1.gamma0_twoWay hpq
  obtain ⟨ha'₀_two, _, _⟩ := hdb₂.2.1.alpha0_twoWay hpq
  have hg₀_eq : γ₀ = γ'₀ := by
    have := congrArg (flp p q) hfg_eq
    rwa [hg₀_two.flp_flp hpq, hg'₀_two.flp_flp hpq] at this
  have ha₀_eq : α₀ = α'₀ := by
    have := congrArg (flp p q) hfa_eq
    rwa [ha₀_two.flp_flp hpq, ha'₀_two.flp_flp hpq] at this
  subst hg₀_eq ha₀_eq
  have hb₀_len : β₀.length = β'₀.length :=
    (hdb₁.2.1.length_beta0 hpq).trans (hdb₂.2.1.length_beta0 hpq).symm
  have hb₀_eq : β₀ = β'₀ := by
    obtain ⟨b₁, hb₁⟩ := inPair_iff_exists_pickPair.mp hdb₁.2.1.2.2.2.1
    obtain ⟨b₂, hb₂⟩ := inPair_iff_exists_pickPair.mp hdb₂.2.1.2.2.2.1
    by_cases hbeq : b₁ = b₂
    · subst hbeq; exact (append3_eq_inj rfl hb₀_len (hb₁.trans hb₂.symm)).2.1
    · exfalso
      have hb₂_not : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp at hbeq ⊢
      rw [hb₂_not] at hb₂
      have hfl := pickPair_eq_pflp_mflp_sflp hpq hb₁
      rw [← flp_def, ← ha₀_two.flp_eq_sflp, ← hb₂] at hfl
      have hg_contra := (append3_eq_inj (length_flp hpq).symm
        (hb₀_len.symm.trans (length_mflp hpq).symm) hfl).1
      exact hg₀_ne hg_contra
  subst hb₀_eq
  have hbn₀ : β₀ ≠ [] := by
    intro h0; apply hbn
    exact List.length_eq_zero_iff.mp ((hdb₁.2.1.length_beta0 hpq).symm.trans (by simp [h0]))
  obtain ⟨ha₁₂, _, hg₁₂⟩ :=
    (hdb₁.counterpart hc).2.1.eq_of_beta_ne_nil hc hbn₀ (hdb₂.counterpart hc).2.1
  exact ⟨ha₁₂, hg₁₂⟩

/-- The canonical bridge-flipped gap word (`L1220–1226`): `β₀` when `(α, β, γ)` is a dual bridge
from `Y` to `Z` with counterpart `(γ₀, β₀, α₀)`, and `mflp p q α β γ` when `(α, β, γ)` is a
non-dual bridge. -/
noncomputable def bridgeFlipGap (p q : List A) (Y Z : List (List A))
    (α β γ : List A) : List A := by
  classical
  exact if h : IsDualBridge p q Y Z α β γ then
    h.choose_spec.choose
  else
    mflp p q α β γ

lemma bridgeFlipGap_of_not_dual {p q : List A} {Y Z : List (List A)} {α β γ : List A}
    (h : ¬ IsDualBridge p q Y Z α β γ) :
    bridgeFlipGap p q Y Z α β γ = mflp p q α β γ := by
  simp [bridgeFlipGap, h]

lemma IsDualBridgeWith.bridgeFlipGap_eq {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α β γ γ₀ β₀ α₀ : List A} (hbn : β ≠ [])
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    bridgeFlipGap p q Y Z α β γ = β₀ := by
  have hd : IsDualBridge p q Y Z α β γ := ⟨γ₀, β₀, α₀, hdb⟩
  have hspec : IsDualBridgeWith p q Y Z α β γ
      hd.choose hd.choose_spec.choose hd.choose_spec.choose_spec.choose :=
    hd.choose_spec.choose_spec.choose_spec
  have heq := (hspec.2.1.eq_of_beta_ne_nil hc hbn hdb.2.1).2.1
  simpa [bridgeFlipGap, hd] using heq

lemma length_bridgeFlipGap {p q : List A} (hpq : p.length = q.length)
    {Y Z : List (List A)} {α β γ : List A} :
    (bridgeFlipGap p q Y Z α β γ).length = β.length := by
  by_cases hd : IsDualBridge p q Y Z α β γ
  · have hspec : IsDualBridgeWith p q Y Z α β γ
        hd.choose hd.choose_spec.choose hd.choose_spec.choose_spec.choose :=
      hd.choose_spec.choose_spec.choose_spec
    have hlen := hspec.2.1.length_beta0 hpq
    simpa [bridgeFlipGap, hd] using hlen
  · simp [bridgeFlipGap, hd, length_mflp hpq]

/-- Uniqueness of bridge-flipping (`L1225–1226`, `L6269`): for any two bridges `(α₁, β, γ₁)` and
`(α₂, β, γ₂)` from `Y` to `Z` sharing `β ≠ []`, `bridgeFlipGap` produces the exact same word! -/
theorem IsBridge.bridgeFlipGap_eq_of_beta_eq {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α₁ α₂ β γ₁ γ₂ : List A} (hbn : β ≠ [])
    (h₁ : IsBridge p q Y Z α₁ β γ₁) (h₂ : IsBridge p q Y Z α₂ β γ₂) :
    bridgeFlipGap p q Y Z α₁ β γ₁ = bridgeFlipGap p q Y Z α₂ β γ₂ := by
  by_cases hd₁ : IsDualBridge p q Y Z α₁ β γ₁
  · rcases hd₁ with ⟨γ₀, β₀, α₀, hdb₁⟩
    obtain ⟨rfl, rfl⟩ := hdb₁.eq_bridge_of_beta_eq hc hbn h₂
    rfl
  · have hd₂ : ¬ IsDualBridge p q Y Z α₂ β γ₂ :=
      fun hd ↦ hd₁ ((h₁.isDualBridge_iff_of_beta_eq hc hbn h₂).mpr hd)
    rw [bridgeFlipGap_of_not_dual hd₁, bridgeFlipGap_of_not_dual hd₂]
    exact h₁.mflp_eq_of_beta_eq hc h₂

/-- Concrete counterexample to the literal uniqueness claim in `lem-overlappingBridges`
(`WS-arxiv-2026-10-22.tex`, lines 5541–5549): for compatible `p = [1, 1, 2, 2, 1]` and
`q = [2, 2, 1, 1, 2]`, tight `Y = [[2, 2, 1, 1, 2]]`, tight `Z = [[1, 1, 2, 2, 1]]`, and
`β = [1]`, `(Y, Z)` is capped-bridged inside `Ω = Y_C ++ β ++ Z_C` via BOTH
`([1], [1], [2, 2, 1])` and `([2, 2, 1], [1], [2])`, which share `β₁ = β = [1]` yet are distinct
tripartitions. -/
theorem overlappingBridges_counterexample :
    let p : List ℕ := [1, 1, 2, 2, 1]
    let q : List ℕ := [2, 2, 1, 1, 2]
    let Y : List (List ℕ) := [[2, 2, 1, 1, 2]]
    let Z : List (List ℕ) := [[1, 1, 2, 2, 1]]
    let β : List ℕ := [1]
    let Ω := Y.flatten ++ β ++ Z.flatten
    IsCompatible p q ∧
    IsTightSufSeq p q Y ∧
    IsTightPreSeq p q Z ∧
    IsCappedBridgedWith p q Ω Y Z 0 5 6 11 [1] β [2, 2, 1] ∧
    IsCappedBridgedWith p q Ω Y Z 0 5 6 11 [2, 2, 1] β [2] ∧
    ([1] : List ℕ) ≠ [2, 2, 1] := by
  dsimp only
  set p : List ℕ := [1, 1, 2, 2, 1]
  set q : List ℕ := [2, 2, 1, 1, 2]
  set Ω : List ℕ := [2, 2, 1, 1, 2, 1, 1, 1, 2, 2, 1]
  have hc : IsCompatible p q := isCompatible_of_range rfl (by decide)
  have hYt : IsTightSufSeq p q [q] := isTightSufSeq_singleton rfl (Or.inr rfl) (by decide)
  have hZt : IsTightPreSeq p q [p] := isTightPreSeq_singleton rfl (Or.inl rfl) (by decide)
  have h_inPair_pos : ∀ (i : ℕ) (t : List ℕ), InPair p q t →
      IsSliceAt Ω t i (i + t.length) → (i = 0 ∧ t = q) ∨ (i = 6 ∧ t = p) := by
    intro i t ht hs
    have htl : t.length = 5 := by rcases ht with rfl | rfl <;> rfl
    have hle : i ≤ 6 := by have := hs.2.1; simp [Ω, htl] at this; omega
    have hw : wordSlice Ω i (i + 5) = t := by rw [← htl]; exact hs.2.2
    have hdec : ∀ k ∈ List.range 7,
        (wordSlice Ω k (k + 5) = p ∨ wordSlice Ω k (k + 5) = q) →
        (k = 0 ∧ wordSlice Ω k (k + 5) = q) ∨ (k = 6 ∧ wordSlice Ω k (k + 5) = p) := by decide
    rcases hdec i (List.mem_range.mpr (by omega)) (hw.symm ▸ ht) with ⟨h0, hq0⟩ | ⟨h6, hp0⟩
    · exact Or.inl ⟨h0, hw.symm.trans hq0⟩
    · exact Or.inr ⟨h6, hw.symm.trans hp0⟩
  have h_no_suf_ext : ∀ k ∈ List.range 5, 1 ≤ k →
      ¬ (p <:+ p ++ wordSlice Ω 5 (5 + k) ∨ q <:+ p ++ wordSlice Ω 5 (5 + k)) := by
    intro k hk hk1 h_or
    have hdec : ∀ m ∈ List.range 5, 1 ≤ m →
        (p ++ wordSlice Ω 5 (5 + m)).drop m ≠ p ∧
        (p ++ wordSlice Ω 5 (5 + m)).drop m ≠ q := by decide
    obtain ⟨hnp, hnq⟩ := hdec k hk hk1
    have hk5 : k < 5 := List.mem_range.mp hk
    have hwl : (wordSlice Ω 5 (5 + k)).length = k := by
      rw [length_wordSlice_of_le Ω (by dsimp only [Ω]; change _ ≤ 11; omega)]; omega
    rcases h_or with hp1 | hq1
    · have hd := List.suffix_iff_eq_drop.mp hp1
      rw [List.length_append, hwl, show p.length + k - p.length = k by omega] at hd
      exact hnp hd.symm
    · have hd := List.suffix_iff_eq_drop.mp hq1
      rw [List.length_append, hwl,
        show p.length + k - q.length = k by dsimp only [p, q]; change 5 + k - 5 = k; omega] at hd
      exact hnq hd.symm
  have h_no_pre_ext : ∀ k ∈ List.range 5, 1 ≤ k →
      ¬ (p <+: wordSlice Ω (6 - k) 6 ++ q ∨ q <+: wordSlice Ω (6 - k) 6 ++ q) := by
    intro k hk hk1 h_or
    have hdec : ∀ m ∈ List.range 5, 1 ≤ m →
        (wordSlice Ω (6 - m) 6 ++ q).take 5 ≠ p ∧
        (wordSlice Ω (6 - m) 6 ++ q).take 5 ≠ q := by decide
    obtain ⟨hnp, hnq⟩ := hdec k hk hk1
    rcases h_or with hp1 | hq1
    · exact hnp (List.prefix_iff_eq_take.mp hp1).symm
    · exact hnq (List.prefix_iff_eq_take.mp hq1).symm
  have h_suf_bounds : ∀ R bR eR, IsSufSeqAt p q Ω R bR eR →
      (bR = 0 ∧ eR = 5) ∨ 6 ≤ bR := by
    rintro R bR eR ⟨hR, hsR⟩
    have hpos_R : 0 < R.length := hR.pos_length
    have hr0_in := hR.head_inPair hpos_R
    have hr0_sl : IsSliceAt Ω R[0] bR (bR + R[0].length) := by
      simpa [affixElemStart_zero, affixElemEnd_eq_add hpos_R] using
        isSliceAt_affixElem hsR hpos_R
    rcases h_inPair_pos bR R[0] hr0_in hr0_sl with ⟨rfl, hr0_eq⟩ | ⟨rfl, _⟩
    · left; refine ⟨rfl, ?_⟩
      by_cases hlen1 : R.length = 1
      · rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
        subst hx
        simp only [List.getElem_cons_zero] at hr0_eq
        subst hr0_eq
        simpa [q] using hsR.end_eq
      · exfalso
        have hgt1 : 1 < R.length := by omega
        rcases R with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
        · simp at hgt1
        · simp at hgt1
        simp only [List.getElem_cons_zero] at hr0_eq; subst hr0_eq
        have hs1 := isSliceAt_affixElem hsR (k := 1) (by simp)
        rw [affixElemEnd_eq_add (k := 1) (by simp)] at hs1
        have htk1_q : (q :: x1 :: xs).take 1 = [q] := rfl
        have hql : [q].flatten.length = 5 := by decide
        rw [affixElemStart_def, sufSeqElemStart_def, htk1_q, hql, Nat.zero_add] at hs1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs1
        have hx1_lt : x1.length < 5 := hR.get_lt_length (j := 1) le_rfl (by simp)
        have hx1_pos : 1 ≤ x1.length := List.length_pos_of_ne_nil (hR.get_ne_nil (j := 1) (by simp))
        have hext := hR.get_suffix_inPair (j := 1) le_rfl (by simp)
        have hflp_q : (flipSufSeq p q [q]).flatten = p := by
          rw [flipSufSeq_def]
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            sflp_def, pflp_def, p, q]
          decide
        simp only [List.take_succ_cons, List.take_zero, hflp_q, List.getElem_cons_succ,
          List.getElem_cons_zero] at hext
        have hx1_sl_eq : wordSlice Ω 5 (5 + x1.length) = x1 := hs1.2.2
        rw [← hx1_sl_eq] at hext
        exact h_no_suf_ext x1.length (List.mem_range.mpr hx1_lt) hx1_pos hext
    · exact Or.inr le_rfl
  have h_pre_bounds : ∀ R bR eR, IsPreSeqAt p q Ω R bR eR →
      eR ≤ 5 ∨ (bR = 6 ∧ eR = 11) := by
    rintro R bR eR ⟨hR, hsR⟩
    have hlast_lt : R.length - 1 < R.length := Nat.sub_lt hR.pos_length Nat.zero_lt_one
    have hrl_in := hR.last_inPair hR.pos_length
    have hrl_sl := isSliceAt_affixElem hsR hlast_lt
    have hend_eq : affixElemEnd bR R (R.length - 1) = eR := by
      rw [affixElemEnd_def, sufSeqElemEnd_def,
        show R.length - 1 + 1 = R.length by omega, List.take_length]
      exact hsR.end_eq.symm
    have hlen_rl : R[R.length - 1].length = 5 := by
      rcases hrl_in with h | h <;> rw [h] <;> rfl
    have hst_eq : affixElemEnd bR R (R.length - 1) =
        affixElemStart bR R (R.length - 1) + 5 := by
      rw [affixElemEnd_eq_add hlast_lt, hlen_rl]
    rw [hend_eq] at hrl_sl
    rcases h_inPair_pos (affixElemStart bR R (R.length - 1)) R[R.length - 1] hrl_in
        (by rwa [hlen_rl, ← hst_eq, hend_eq]) with ⟨hst0, _⟩ | ⟨hst6, hrl_eq⟩
    · left; omega
    · right; refine ⟨?_, by omega⟩
      by_cases hlen1 : R.length = 1
      · have h0 : R.length - 1 = 0 := by omega
        rw [h0, affixElemStart_zero] at hst6; exact hst6
      · exfalso
        have hgt1 : 1 < R.length := by have := hR.pos_length; omega
        let k := R.length - 2
        have hk1 : k + 1 < R.length := by omega
        have hk_end : affixElemEnd bR R k = 6 := by
          rw [← affixElemStart_succ, show k + 1 = R.length - 1 by omega, hst6]
        have hk_sl := isSliceAt_affixElem hsR (by omega : k < R.length)
        have hlen_k : R[k].length < 5 := hR.get_lt_length hk1
        have hpos_k : 1 ≤ R[k].length := List.length_pos_of_ne_nil (hR.get_ne_nil (by omega))
        have hst_k : affixElemStart bR R k = 6 - R[k].length := by
          have := affixElemEnd_eq_add (b := bR) (S := R) (k := k) (by omega)
          have := hk_sl.1; omega
        rw [hst_k, hk_end] at hk_sl
        have hdr_eq : R.drop (k + 1) = [p] := by
          rw [show k + 1 = R.length - 1 by omega, List.drop_eq_getElem_cons hlast_lt,
            List.drop_of_length_le (by omega), hrl_eq]
        have hflp_p : (flipPreSeq p q [p]).flatten = q := by
          rw [flipPreSeq_def]
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            pflp_def, p, q]
          decide
        have hext := hR.get_prefix_inPair hk1
        rw [hdr_eq, hflp_p] at hext
        exact h_no_pre_ext R[k].length (List.mem_range.mpr hlen_k) hpos_k (hk_sl.2.2.symm ▸ hext)
  have hYcap : IsCappedSufSeq p q Ω [q] 0 5 := by
    refine ⟨⟨hYt.1, by decide, by decide, by decide⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    rw [sliceIntersect_iff] at hinter
    cases isPre
    · rcases h_suf_bounds R bR eR ⟨(isTightAffixSeq_false _ _ _).mp hR.1 |>.1, hR.2⟩ with
        ⟨_, rfl⟩ | h6 <;> omega
    · rcases h_pre_bounds R bR eR ⟨(isTightAffixSeq_true _ _ _).mp hR.1 |>.1, hR.2⟩ with
        hle5 | ⟨_, _⟩ <;> omega
  have hZcap : IsCappedPreSeq p q Ω [p] 6 11 := by
    refine ⟨⟨hZt.1, by decide, by decide, by decide⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
    rw [sliceIntersect_iff] at hinter
    cases isPre
    · rcases h_suf_bounds R bR eR ⟨(isTightAffixSeq_false _ _ _).mp hR.1 |>.1, hR.2⟩ with
        ⟨_, _⟩ | h6 <;> omega
    · rcases h_pre_bounds R bR eR ⟨(isTightAffixSeq_true _ _ _).mp hR.1 |>.1, hR.2⟩ with
        hle5 | ⟨rfl, _⟩ <;> omega
  have ha1_b : IsAnyBorder p q [1] := Or.inl ⟨⟨[1, 1, 2, 2], rfl⟩, ⟨[1, 2, 2, 1], rfl⟩⟩
  have hg1_b : IsAnyBorder p q [2, 2, 1] := Or.inr (Or.inl ⟨⟨[1, 1], rfl⟩, ⟨[1, 2], rfl⟩⟩)
  have ha2_b : IsAnyBorder p q [2, 2, 1] := hg1_b
  have hg2_b : IsAnyBorder p q [2] :=
    Or.inr (Or.inr (Or.inr ⟨⟨[2, 2, 1, 1], rfl⟩, ⟨[2, 1, 1, 2], rfl⟩⟩))
  have hfa1 : flp p q [1] = [2] := by simp only [flp_def, pflp_def, p, q]; decide
  have hfg1 : flp p q [2, 2, 1] = [1, 1, 2] := by simp only [flp_def, pflp_def, p, q]; decide
  have hfg2 : flp p q [2] = [1] := by simp only [flp_def, pflp_def, p, q]; decide
  have hm1 : mflp p q [1] [1] [2, 2, 1] = [2] := by simp only [mflp_def, p, q]; decide
  have hm2 : mflp p q [2, 2, 1] [1] [2] = [2] := by simp only [mflp_def, p, q]; decide
  have hbr1 : IsBridge p q [q] [p] [1] [1] [2, 2, 1] :=
    ⟨hYt.1, hZt.1,
      ⟨Or.inl rfl, hc.isTwoWayBorder ha1_b, hc.isTwoWayBorder hg1_b,
        by rw [hfa1]; decide, by rw [hfg1]; decide, Or.inl (by rw [hm1]; decide)⟩,
      by rw [hfa1]; exact ⟨[2, 2, 1, 1], rfl⟩,
      by rw [hfg1]; exact ⟨[2, 1], rfl⟩⟩
  have hbr2 : IsBridge p q [q] [p] [2, 2, 1] [1] [2] :=
    ⟨hYt.1, hZt.1,
      ⟨Or.inr rfl, hc.isTwoWayBorder ha2_b, hc.isTwoWayBorder hg2_b,
        by rw [hfg1]; decide, by rw [hfg2]; decide, Or.inl (by rw [hm2]; decide)⟩,
      by rw [hfg1]; exact ⟨[2, 2], rfl⟩,
      by rw [hfg2]; exact ⟨[1, 2, 2, 1], rfl⟩⟩
  have hsl_β : IsSliceAt Ω [1] 5 6 := ⟨by decide, by decide, by decide⟩
  exact ⟨hc, hYt, hZt,
    ⟨hYcap, hZcap, by decide, hsl_β, hbr1⟩,
    ⟨hYcap, hZcap, by decide, hsl_β, hbr2⟩,
    by decide⟩

end OverlappingBridges

end Papers.arxiv_2610_31967
