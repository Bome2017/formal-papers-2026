module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.BetaFlipBounds
import Mathlib.Data.List.Infix

/-!
# Steps 2 and 3 of the `β`-Flip Lemma

This module formalizes Steps 2 and 3 of the `β`-Flip Lemma (`lem-betaflip`, Section 5,
lines 3863–4433) of Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`):

- Step 2 (`betaFlip_step2`, `L3863–4118`): `(wordSlice Ω b₂ (b₁ + α.length)).length ≤ γ.length`.
- Step 3 (`betaFlip_step3`, `L4127–4427`): `γ.length ≤ (wordSlice Ω b₂ (b₁ + α.length)).length`.
- Combined length equality (`betaFlip_length_gamma_eq`): `γ.length = lα.length` and
  `γ.length < α.length`.

## Main declarations

- `Papers.arxiv_2610_31967.betaFlip_step2`: Step 2 (`lα.length ≤ γ.length`) of `lem-betaflip`.
- `Papers.arxiv_2610_31967.betaFlip_step3`: Step 3 (`γ.length ≤ lα.length`) of `lem-betaflip`.
- `Papers.arxiv_2610_31967.betaFlip_length_gamma_eq`: combined equality `γ.length = lα.length`
  and `γ.length < α.length`.

## Source correspondence

- `lem-betaflip` Step 2 (`L3863–4118`) -> `Papers.arxiv_2610_31967.betaFlip_step2`
- `lem-betaflip` Step 3 (`L4127–4427`) -> `Papers.arxiv_2610_31967.betaFlip_step3`

## Formalization Notes

- None for the theorem statements (proof boundary case `γ.length = a.length` in Step 2 is handled
  explicitly).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section Step2

variable {A : Type*}

private lemma isPrefix_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have htk := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at htk; exact ha.trans htk.symm

private lemma isSuffix_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢; exact isPrefix_of_le ha hb (by simpa using hlen)

private lemma eq_of_isPrefix_len {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length = b.length) : a = b := by
  rw [List.prefix_iff_eq_take.mp ha, List.prefix_iff_eq_take.mp hb, hlen]

private lemma eq_of_isSuffix_len {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop.mp ha, List.suffix_iff_eq_drop.mp hb, hlen]


private lemma isTwoWayBorder_and_flp_of_pickPair {z z' x x' : List A} {b₁ b₂ : Bool}
    (hx : x.length = x'.length) (hbx : IsBorder (pickPair z z' b₁) (pickPair z z' b₂) x)
    (hbx' : IsBorder (pickPair z z' (!b₁)) (pickPair z z' (!b₂)) x') :
    IsTwoWayBorder z z' x ∧ flp z z' x = x' := by
  have hp : pflp z z' x = x' := by
    rw [pflp_of_isPrefix_pickPair hbx.isPrefix, hx, ← List.prefix_iff_eq_take.mp hbx'.isPrefix]
  have hs : sflp z z' x = x' := by
    rw [sflp_of_isSuffix_pickPair hbx.isSuffix, hx, ← List.suffix_iff_eq_drop.mp hbx'.isSuffix]
  exact ⟨isTwoWayBorder_iff.mpr ⟨isAnyBorder_iff_exists_pickPair.mpr ⟨b₁, b₂, hbx⟩,
    hp.trans hs.symm⟩, by rw [flp_def, hp]⟩


private lemma l23_slice_eq {Ω α β γ p : List A} {b₁ b₂ : ℕ}
    (habg : α.length + β.length + γ.length = p.length) (hb : b₁ ≤ b₂)
    (hs₁_g : wordSlice Ω (b₁ + α.length + β.length) (b₁ + p.length) = γ) :
    wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) =
      γ ++ wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length) := by
  have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length)
    (k := b₁ + α.length + β.length + γ.length) (j := b₂ + p.length)
    (Nat.le_add_right _ _) (by omega)
  have hs₁_g' : wordSlice Ω (b₁ + α.length + β.length)
      (b₁ + α.length + β.length + γ.length) = γ := by
    rwa [show b₁ + α.length + β.length + γ.length = b₁ + p.length by omega]
  rw [hs₁_g'] at hsp; exact hsp.symm

private lemma asuf2_split_eq {Ω α β γ α₂ β₂ γ₂ p l₂₃ : List A} {b₁ b₂ : ℕ}
    (habg : α.length + β.length + γ.length = p.length)
    (ht₂_len : (α₂ ++ β₂ ++ γ₂).length = p.length)
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hl₂₃_slice : wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) = l₂₃)
    (hb_lt : b₁ < b₂)
    (hg_lt_lα : γ.length < (wordSlice Ω b₂ (b₁ + α.length)).length)
    (hw_sub : (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length = b₂ - b₁)
    (hlα_add : (wordSlice Ω b₂ (b₁ + α.length)).length +
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length = α.length) :
    (α₂ ++ β₂ ++ γ₂).drop ((α₂ ++ β₂ ++ γ₂).length - α.length) =
      wordSlice Ω (b₂ + p.length - α.length) (b₁ + α.length + β.length) ++ l₂₃ := by
  have hasuf₂_slice : wordSlice Ω (b₂ + p.length - α.length) (b₂ + p.length) =
      (α₂ ++ β₂ ++ γ₂).drop ((α₂ ++ β₂ ++ γ₂).length - α.length) := by
    have hs := wordSlice_of_isSliceAt hs₂ (i := p.length - α.length) (j := p.length)
      (by rw [ht₂_len])
    rw [← ht₂_len, wordSlice_length_right] at hs
    rw [ht₂_len, show b₂ + (p.length - α.length) = b₂ + p.length - α.length by omega] at hs
    rw [ht₂_len]; exact hs
  have hsp := wordSlice_append_split Ω (i := b₂ + p.length - α.length)
    (k := b₁ + α.length + β.length) (j := b₂ + p.length) (by omega) (by omega)
  rw [hasuf₂_slice, hl₂₃_slice] at hsp; exact hsp.symm

private lemma l23_pre_a3 {Ω α β γ α₃ p l₂₃ : List A} {b₁ b₂ : ℕ}
    (habg : α.length + β.length + γ.length = p.length)
    (ha₃_len : α₃.length = α.length)
    (hl₂₃_len : l₂₃.length = γ.length +
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)
    (hl₂₃_slice : wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) = l₂₃)
    (hs₃_a : wordSlice Ω (b₁ + α.length + β.length) (b₁ + α.length + β.length + α.length) = α₃)
    (hb_lt : b₁ < b₂)
    (hg_lt_lα : γ.length < (wordSlice Ω b₂ (b₁ + α.length)).length)
    (hw_sub : (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length = b₂ - b₁)
    (hlα_add : (wordSlice Ω b₂ (b₁ + α.length)).length +
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length = α.length) :
    l₂₃ <+: α₃ := by
  refine isPrefix_of_wordSlice_same_start (Ω := Ω) (b := b₁ + α.length + β.length)
    ?_ ?_ (by rw [ha₃_len, hl₂₃_len]; omega)
  · rw [← hl₂₃_slice]; congr 1; rw [hl₂₃_slice, hl₂₃_len]; omega
  · rw [show b₁ + α.length + β.length + α₃.length =
      b₁ + α.length + β.length + α.length by rw [ha₃_len]]
    exact hs₃_a

private lemma step2_case1_sub {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω a₀ b₀ a₀' b₀' : List A}
    {b₁ b₂ : ℕ} (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂))
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (hg₂_len : γ₂.length = γ.length)
    (ht₃_mem : InPair p q (α₃ ++ β₃ ++ γ₃))
    (ha₃_len : α₃.length = α.length) (hb₃_len : β₃.length = β.length)
    (hg₃_len : γ₃.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hs₃ : IsSliceAt Ω (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length))
    (hb_lt : b₁ < b₂)
    (ha₀_len : a₀.length = a₀'.length) (hb₀_len : b₀.length = b₀'.length)
    (ha₀_ne : a₀ ≠ []) (ha₀'_ne : a₀' ≠ []) (hne_ab : ¬ (a₀ = a₀' ∧ b₀ = b₀'))
    (hg_lt_lα : γ.length < (wordSlice Ω b₂ (b₁ + α.length)).length)
    (hw_pos : 0 < (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)
    (hw_sub : (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length =
      b₂ - b₁)
    (hlα_add : (wordSlice Ω b₂ (b₁ + α.length)).length +
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length = α.length)
    (ht₂_same : β₂ = β ∧ γ₂ = γ)
    (hl23_alt : TwoPeriodAlt a₀ b₀
      (γ ++ wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)))
    (a_star : List A) (ha_star_in : a_star = α ∨ a_star = flp p q α)
    (ha_star_alt : TwoPeriodAlt a₀ b₀ a_star)
    (hfa_star_alt : TwoPeriodAlt a₀' b₀' (flp p q a_star))
    (hdvd_w : a₀.length + b₀.length ∣
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length) :
    False := by
  have hpq : p.length = q.length := hc.length_eq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  have hb_ne_mflp : β ≠ mflp p q α β γ := htri.2.2.2.2.2.resolve_right hbn
  have ha_star_len : a_star.length = α.length := by
    rcases ha_star_in with rfl | rfl <;> simp [length_flp hpq]
  set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
  set lα := wordSlice Ω b₂ (b₁ + α.length)
  set l₂₃ := γ ++ w
  set k₂₃ := wordSlice Ω (b₂ + p.length - α.length) (b₁ + α.length + β.length)
  set v₃ := wordSlice Ω (b₁ + α.length + β.length) (b₁ + α.length + β.length + w.length)
  set d := a₀.length + b₀.length; have hd_def : d = a₀.length + b₀.length := rfl
  have hl₂₃_len : l₂₃.length = γ.length + w.length := List.length_append
  have ha₀_pos : 0 < a₀.length := List.length_pos_of_ne_nil ha₀_ne
  obtain ⟨_, hs₁_mb, hs₁_g⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  obtain ⟨_, hs₂_b, hs₂_g⟩ := slice_parts_of_isSliceAt hs₂ ha₂_len hb₂_len hg₂_len habg_len
  obtain ⟨hs₃_a, _, _⟩ := slice_parts_of_isSliceAt hs₃ ha₃_len hb₃_len hg₃_len habg_len
  obtain ⟨kw, hkw_eq⟩ := hdvd_w; rw [Nat.mul_comm] at hkw_eq
  have hkw_pos : 1 ≤ kw := by rcases eq_or_ne kw 0 with rfl | _ <;> [omega; omega]
  have hw_ge_d : d ≤ w.length := by have := Nat.mul_le_mul_right d hkw_pos; omega
  have hl₂₃_slice : wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) = l₂₃ :=
    l23_slice_eq habg_len hb_lt.le hs₁_g
  have hg_pos : 0 < γ.length := List.length_pos_of_ne_nil htri.gamma_ne_nil
  obtain ⟨kl₂₃, hkl₂₃_eq⟩ := hl23_alt.length_eq; rw [← hd_def] at hkl₂₃_eq
  have hkl₂₃_pos : 1 ≤ kl₂₃ := by rcases eq_or_ne kl₂₃ 0 with rfl | _ <;> [omega; omega]
  have hab_pre_l₂₃ : a₀ ++ b₀ <+: l₂₃ := by
    have htk := hl23_alt.take_of_mul (m := 1) (by
      have := Nat.mul_le_mul_right d hkl₂₃_pos; omega)
    rw [Nat.one_mul, wordPow_one] at htk; exact ⟨_, htk ▸ List.take_append_drop _ _⟩
  have hba_suf_l₂₃ : b₀ ++ a₀ <:+ l₂₃ := by
    have hdr := hl23_alt.drop_of_mul (m := 1) (by
      have := Nat.mul_le_mul_right d hkl₂₃_pos; omega)
    rw [Nat.one_mul, wordPow_one] at hdr; exact ⟨_, hdr ▸ List.take_append_drop _ _⟩
  set asuf₂ := (α₂ ++ β₂ ++ γ₂).drop ((α₂ ++ β₂ ++ γ₂).length - α.length)
  have ht₂_len : (α₂ ++ β₂ ++ γ₂).length = p.length := ht₂_mem.length_eq hpq
  have hasuf₂_split : asuf₂ = k₂₃ ++ l₂₃ :=
    asuf2_split_eq habg_len ht₂_len hs₂ hl₂₃_slice hb_lt hg_lt_lα hw_sub hlα_add
  have hl₂₃_suf_asuf₂ : l₂₃ <:+ asuf₂ := ⟨k₂₃, hasuf₂_split.symm⟩
  have hl₂₃_pre_a₃ : l₂₃ <+: α₃ :=
    l23_pre_a3 habg_len ha₃_len hl₂₃_len hl₂₃_slice hs₃_a hb_lt hg_lt_lα hw_sub hlα_add
  have hv₃_len : v₃.length = w.length := by
    rw [length_wordSlice_of_le Ω (by have := hs₂.2.1; omega)]; omega
  have hl₂₃_eq_v₃g : l₂₃ = v₃ ++ γ := by
    have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length)
      (k := b₁ + α.length + β.length + w.length) (j := b₂ + p.length)
      (Nat.le_add_right _ _) (by omega)
    have hg₂_sl :
        wordSlice Ω (b₁ + α.length + β.length + w.length) (b₂ + p.length) = γ := by
      rw [← ht₂_same.2, ← hs₂_g]; congr 1; omega
    rw [hl₂₃_slice, hg₂_sl] at hsp; exact hsp.symm
  have hk₂₃_len : k₂₃.length = lα.length - γ.length := by
    rw [length_wordSlice_of_le Ω (by have := hs₁.2.1; omega)]; omega
  obtain ⟨ka, hka_eq⟩ := ha_star_alt.length_eq; rw [← hd_def] at hka_eq
  have hka_pos : 1 ≤ ka := by rcases eq_or_ne ka 0 with rfl | _ <;> [omega; omega]
  have hasuf₂_in_star : asuf₂ = a_star ∨ asuf₂ = flp p q a_star := by
    obtain ⟨u₂, hu₂, _, _⟩ := htri.2.1.drop_inPair hpq ht₂_mem
    have hff := htri.2.1.flp_flp hpq
    dsimp only [asuf₂]
    rcases ha_star_in with rfl | rfl <;> cases u₂ <;>
      simp only [Bool.cond_false, Bool.cond_true] at hu₂ <;> rw [hu₂] <;> simp [hff]
  have ha₃_in_star : α₃ = a_star ∨ α₃ = flp p q a_star := by
    obtain ⟨s₃, ha₃_s, _, _, _, _, _⟩ :=
      htri.exists_bool_of_inPair_append3 hpq ht₃_mem ha₃_len hb₃_len
    have hff := htri.2.1.flp_flp hpq
    rcases ha_star_in with rfl | rfl <;> cases s₃ <;>
      simp only [Bool.cond_false, Bool.cond_true] at ha₃_s <;> rw [ha₃_s] <;> simp [hff]
  have hasuf₂_eq : asuf₂ = a_star := by
    rcases hasuf₂_in_star with h | h
    · exact h
    · exfalso
      have hba_fa : b₀ ++ a₀ <:+ flp p q a_star := hba_suf_l₂₃.trans (h ▸ hl₂₃_suf_asuf₂)
      obtain ⟨kfa, hkfa_eq⟩ := hfa_star_alt.length_eq
      have hkfa_pos : 1 ≤ kfa := by
        rw [length_flp hpq] at hkfa_eq; rcases eq_or_ne kfa 0 with rfl | _ <;> [omega; omega]
      have hba'_fa : b₀' ++ a₀' <:+ flp p q a_star := by
        have hdr := hfa_star_alt.drop_of_mul (m := 1) (by
          have := Nat.mul_le_mul_right (a₀'.length + b₀'.length) hkfa_pos; omega)
        rw [Nat.one_mul, wordPow_one] at hdr; exact ⟨_, hdr ▸ List.take_append_drop _ _⟩
      obtain ⟨hb_eq, ha_eq⟩ := List.append_inj
        (eq_of_isSuffix_len hba_fa hba'_fa (by simp [ha₀_len, hb₀_len])) hb₀_len
      exact hne_ab ⟨ha_eq, hb_eq⟩
  have ha₃_eq : α₃ = a_star := by
    rcases ha₃_in_star with h | h
    · exact h
    · exfalso
      have hab_fa : a₀ ++ b₀ <+: flp p q a_star := hab_pre_l₂₃.trans (h ▸ hl₂₃_pre_a₃)
      obtain ⟨kfa, hkfa_eq⟩ := hfa_star_alt.length_eq
      have hkfa_pos : 1 ≤ kfa := by
        rw [length_flp hpq] at hkfa_eq; rcases eq_or_ne kfa 0 with rfl | _ <;> [omega; omega]
      have hab'_fa : a₀' ++ b₀' <+: flp p q a_star := by
        have htk := hfa_star_alt.take_of_mul (m := 1) (by
          have := Nat.mul_le_mul_right (a₀'.length + b₀'.length) hkfa_pos; omega)
        rw [Nat.one_mul, wordPow_one] at htk; exact ⟨_, htk ▸ List.take_append_drop _ _⟩
      obtain ⟨ha_eq, hb_eq⟩ := List.append_inj
        (eq_of_isPrefix_len hab_fa hab'_fa (by simp [ha₀_len, hb₀_len])) ha₀_len
      exact hne_ab ⟨ha_eq, hb_eq⟩
  obtain ⟨_, kk, hkk_eq, hkk_len⟩ := hl23_alt.isSuffix_of_length_le ha_star_alt ha₀_ne (by omega)
  rw [← hd_def] at hkk_len
  have hkk_pos : 1 ≤ kk := by rcases eq_or_ne kk 0 with rfl | _ <;> [omega; omega]
  have hk₂₃_pow : k₂₃ = wordPow (a₀ ++ b₀) kk :=
    List.append_cancel_right ((hasuf₂_split.symm.trans hasuf₂_eq).trans hkk_eq)
  have hab_suf_k₂₃ : a₀ ++ b₀ <:+ k₂₃ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk_pos
    rw [hk₂₃_pow, Nat.add_comm 1 m, wordPow_succ]; exact List.suffix_append _ _
  have hkw_le_ka : kw ≤ ka := by
    have hlt : kw * d < (ka + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  have hv₃_pow : v₃ = wordPow (a₀ ++ b₀) kw := by
    have hv₃_pre : v₃ <+: a_star :=
      (show v₃ <+: l₂₃ from ⟨γ, hl₂₃_eq_v₃g.symm⟩).trans (ha₃_eq ▸ hl₂₃_pre_a₃)
    rw [List.prefix_iff_eq_take.mp hv₃_pre, hv₃_len, hkw_eq]
    exact ha_star_alt.take_of_mul (by
      rw [← hd_def]; have := Nat.mul_le_mul_right d hkw_le_ka; omega)
  have hab_suf_v₃ : a₀ ++ b₀ <:+ v₃ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkw_pos
    rw [hv₃_pow, Nat.add_comm 1 m, wordPow_succ]; exact List.suffix_append _ _
  have hk₂₃_end : wordSlice Ω (b₁ + α.length + β.length - k₂₃.length)
      (b₁ + α.length + β.length) = k₂₃ := by
    change wordSlice Ω (b₁ + α.length + β.length - k₂₃.length) (b₁ + α.length + β.length) =
      wordSlice Ω (b₂ + p.length - α.length) (b₁ + α.length + β.length)
    rw [show b₁ + α.length + β.length - k₂₃.length = b₂ + p.length - α.length by omega]
  have hmb_end : wordSlice Ω (b₁ + α.length + β.length - (mflp p q α β γ).length)
      (b₁ + α.length + β.length) = mflp p q α β γ := by
    rw [hm_len, show b₁ + α.length + β.length - β.length = b₁ + α.length by omega]; exact hs₁_mb
  have hv₃_end : wordSlice Ω (b₂ + α.length + β.length - v₃.length)
      (b₂ + α.length + β.length) = v₃ := by
    change wordSlice Ω (b₂ + α.length + β.length - v₃.length) (b₂ + α.length + β.length) =
      wordSlice Ω (b₁ + α.length + β.length) (b₁ + α.length + β.length + w.length)
    rw [show b₂ + α.length + β.length - v₃.length = b₁ + α.length + β.length by omega,
      show b₂ + α.length + β.length = b₁ + α.length + β.length + w.length by omega]
  have hb₂_end_sl : wordSlice Ω (b₂ + α.length + β.length - β.length)
      (b₂ + α.length + β.length) = β := by
    rw [show b₂ + α.length + β.length - β.length = b₂ + α.length by omega]
    exact hs₂_b.trans ht₂_same.1
  have hk₂₃_ge_d : d ≤ k₂₃.length := by
    have := Nat.mul_le_mul_right d hkk_pos
    rw [hk₂₃_pow, length_wordPow, List.length_append, ← hd_def]; omega
  rcases le_or_gt β.length d with hle | hgt
  · have hmb_suf_k : mflp p q α β γ <:+ k₂₃ :=
      isSuffix_of_wordSlice_same_end hmb_end hk₂₃_end (by omega) (by rw [hm_len]; omega)
    have hb_suf_v : β <:+ v₃ :=
      isSuffix_of_wordSlice_same_end hb₂_end_sl hv₃_end (by omega) (by omega)
    exact hb_ne_mflp (eq_of_isSuffix_len
      (isSuffix_of_le hb_suf_v hab_suf_v₃ (by simp [← hd_def, hle]))
      (isSuffix_of_le hmb_suf_k hab_suf_k₂₃ (by simp [hm_len, ← hd_def, hle])) hm_len.symm)
  · have hab_len_d : (a₀ ++ b₀).length = d := List.length_append
    have hab_end_1 : wordSlice Ω (b₁ + α.length + β.length - (a₀ ++ b₀).length)
        (b₁ + α.length + β.length) = a₀ ++ b₀ := by
      have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length - k₂₃.length)
        (k := b₁ + α.length + β.length - (a₀ ++ b₀).length) (j := b₁ + α.length + β.length)
        (by omega) (Nat.sub_le _ _)
      rw [hk₂₃_end] at hsp
      have hlen_l : (wordSlice Ω (b₁ + α.length + β.length - k₂₃.length)
          (b₁ + α.length + β.length - (a₀ ++ b₀).length)).length =
          k₂₃.length - (a₀ ++ b₀).length := by
        rw [length_wordSlice_of_le Ω (by have := hs₁.2.1; omega)]; omega
      have hdr := congrArg (List.drop (k₂₃.length - (a₀ ++ b₀).length)) hsp
      rw [← hlen_l, List.drop_left, hlen_l, ← List.suffix_iff_eq_drop.mp hab_suf_k₂₃] at hdr
      exact hdr
    have hab_suf_mb : a₀ ++ b₀ <:+ mflp p q α β γ :=
      isSuffix_of_wordSlice_same_end hab_end_1 hmb_end
        (by omega) (by rw [hm_len, hab_len_d]; omega)
    have hg_alt : TwoPeriodAlt a₀ b₀ γ := by
      rw [twoPeriodAlt_iff] at hl23_alt ⊢
      rcases hl23_alt with ⟨k, hk⟩
      have hk_len := congrArg List.length hk
      rw [hl₂₃_len, List.length_append, length_wordPow, List.length_append, ← hd_def] at hk_len
      have hkw_le_k : kw ≤ k := by
        have hlt : kw * d < (k + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
      obtain ⟨kg, rfl⟩ := Nat.exists_eq_add_of_le hkw_le_k
      refine ⟨kg, List.append_cancel_left (as := v₃) ?_⟩
      rw [← hl₂₃_eq_v₃g, hk, hv₃_pow, wordPow_add, List.append_assoc]
    exact step2_case1_finish hc htri ha₀_len hb₀_len ha₀_ne ha₀'_ne hne_ab
      (by omega : γ.length < α.length) a_star ha_star_in ha_star_alt hfa_star_alt
      hab_suf_mb hg_alt
where
  step2_case1_finish {p q α β γ a₀ b₀ a₀' b₀' : List A}
      (hc : IsCompatible p q) (htri : IsTripartition p q α β γ)
      (ha₀_len : a₀.length = a₀'.length) (hb₀_len : b₀.length = b₀'.length)
      (ha₀_ne : a₀ ≠ []) (ha₀'_ne : a₀' ≠ []) (hne_ab : ¬ (a₀ = a₀' ∧ b₀ = b₀'))
      (hg_lt_a : γ.length < α.length)
      (a_star : List A) (ha_star_in : a_star = α ∨ a_star = flp p q α)
      (ha_star_alt : TwoPeriodAlt a₀ b₀ a_star)
      (hfa_star_alt : TwoPeriodAlt a₀' b₀' (flp p q a_star))
      (hab_suf_mb : a₀ ++ b₀ <:+ mflp p q α β γ)
      (hg_alt : TwoPeriodAlt a₀ b₀ γ) : False := by
    have hpq : p.length = q.length := hc.length_eq
    have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
    have ha_star_len : a_star.length = α.length := by
      rcases ha_star_in with rfl | rfl <;> simp [length_flp hpq]
    set asuf₁ := (α ++ β ++ γ).drop ((α ++ β ++ γ).length - α.length)
    have hasuf₁_in_star : asuf₁ = a_star ∨ asuf₁ = flp p q a_star := by
      obtain ⟨u₁, hu₁, _, _⟩ := htri.2.1.drop_inPair hpq htri.1
      have hff := htri.2.1.flp_flp hpq
      dsimp only [asuf₁]
      rcases ha_star_in with rfl | rfl <;> cases u₁ <;>
        simp only [Bool.cond_false, Bool.cond_true] at hu₁ <;> rw [hu₁] <;> simp [hff]
    have hg_suf_asuf₁ : γ <:+ asuf₁ := by
      have hasuf₁_len : asuf₁.length = α.length := by
        dsimp [asuf₁]; rw [List.length_drop]; simp only [List.length_append]; omega
      exact isSuffix_of_le ⟨α ++ β, rfl⟩ (List.drop_suffix _ _) (by omega)
    have ha_star_two : IsTwoWayBorder p q a_star := by
      rcases ha_star_in with rfl | rfl <;>
        [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
    rcases hasuf₁_in_star with hasuf₁_a | hasuf₁_fa
    · have hflp_t₁ : flp p q (α ++ β ++ γ) = (flp p q α ++ mflp p q α β γ) ++ flp p q γ := by
        rw [htri.flp_append3 hpq, List.append_assoc]
      have hfasuf₁_suf : flp p q a_star <:+ (flp p q α ++ mflp p q α β γ) ++ flp p q γ := by
        have hs := (sflp_of_isSuffix_twoWay hpq (hc.isTwoWayBorder (inPair_isAnyBorder htri.1))
          (List.drop_suffix ((α ++ β ++ γ).length - α.length) (α ++ β ++ γ))).2.2
        change sflp p q asuf₁ <:+ _ at hs
        rwa [hasuf₁_a, ← ha_star_two.flp_eq_sflp, hflp_t₁] at hs
      have hfg_suf_star : flp p q γ <:+ flp p q a_star :=
        isSuffix_of_le (List.suffix_append _ _) hfasuf₁_suf
          (by rw [length_flp hpq, length_flp hpq, ha_star_len]; exact hg_lt_a.le)
      have hfg_alt : TwoPeriodAlt a₀' b₀' (flp p q γ) := by
        obtain ⟨k, hgk⟩ := twoPeriodAlt_iff.mp hg_alt
        have hgk_len : γ.length = k * (a₀'.length + b₀'.length) + a₀'.length := by
          have := congrArg List.length hgk
          simp only [List.length_append, length_wordPow, ha₀_len, hb₀_len] at this; exact this
        rcases hfa_star_alt with ⟨kfa, hkfa_eq⟩
        have hkfa_len : (flp p q a_star).length = kfa * (a₀'.length + b₀'.length) + a₀'.length := by
          rw [hkfa_eq]; simp
        rw [length_flp hpq, ha_star_len] at hkfa_len
        have hk_le' : k ≤ kfa := by
          have hlt : k * (a₀'.length + b₀'.length) < (kfa + 1) * (a₀'.length + b₀'.length) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
        obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hk_le'
        rw [hkfa_eq, Nat.add_comm k d', wordPow_add, List.append_assoc] at hfg_suf_star
        refine ⟨k, eq_of_isSuffix_len hfg_suf_star ⟨wordPow (a₀' ++ b₀') d', rfl⟩ ?_⟩
        rw [length_flp hpq, hgk_len]; simp [length_wordPow]
      obtain ⟨_, d', hd'_eq, hd'_len⟩ := hfg_alt.isSuffix_of_length_le hfa_star_alt ha₀'_ne
        (by rw [length_flp hpq, length_flp hpq, ha_star_len]; exact hg_lt_a.le)
      have hd'_pos : 1 ≤ d' := by
        rw [length_flp hpq, length_flp hpq, ha_star_len] at hd'_len
        rcases eq_or_ne d' 0 with rfl | _ <;> [omega; omega]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hd'_pos
      have hflp_star_suf : (a₀' ++ b₀') ++ flp p q γ <:+ flp p q a_star := by
        rw [hd'_eq, Nat.add_comm 1 m', wordPow_succ]
        simpa only [List.append_assoc] using
          List.suffix_append (wordPow (a₀' ++ b₀') m') ((a₀' ++ b₀') ++ flp p q γ)
      have hba'_suf_fmb : a₀' ++ b₀' <:+ flp p q α ++ mflp p q α β γ := by
        rcases hflp_star_suf.trans hfasuf₁_suf with ⟨u, hu⟩
        exact ⟨u, List.append_cancel_right (by simpa [List.append_assoc] using hu)⟩
      have hba'_suf_mb : a₀' ++ b₀' <:+ mflp p q α β γ := by
        have hmb_ge := hab_suf_mb.length_le
        exact isSuffix_of_le hba'_suf_fmb (List.suffix_append _ _)
          (by simp only [List.length_append] at hmb_ge ⊢; omega)
      obtain ⟨ha_eq, hb_eq⟩ := List.append_inj
        (eq_of_isSuffix_len hab_suf_mb hba'_suf_mb (by simp [ha₀_len, hb₀_len])) ha₀_len
      exact hne_ab ⟨ha_eq, hb_eq⟩
    · have hg_suf_fa : γ <:+ flp p q a_star := hasuf₁_fa ▸ hg_suf_asuf₁
      have hg_suf_star : γ <:+ a_star :=
        (hg_alt.isSuffix_of_length_le ha_star_alt ha₀_ne (by rw [ha_star_len]; exact hg_lt_a.le)).1
      have hfg_suf_fa : flp p q γ <:+ flp p q a_star := by
        rw [htri.2.2.1.flp_eq_sflp]
        exact (sflp_of_isSuffix_twoWay hpq ha_star_two hg_suf_star).2.2
      exact htri.2.2.2.2.1 (eq_of_isSuffix_len hg_suf_fa hfg_suf_fa (length_flp hpq).symm)

private lemma decide_add_odd_eq_xor (m n : ℕ) :
    decide ((m + n) % 2 = 1) = (decide (m % 2 = 1) ^^ decide (n % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [Nat.add_mod, hm, hn]

private lemma xor_par_helper1 (sa s₂ el ea : Bool)
    (h : ((sa ^^ s₂) ^^ el) = (sa ^^ ea)) : (el ^^ ea) = s₂ := by
  decide +revert

private lemma xor_par_helper2 (sa s₃ u₂ el23 ea : Bool)
    (h : ((sa ^^ s₃) ^^ el23) = ((sa ^^ u₂) ^^ ea)) : (el23 ^^ ea) = (s₃ ^^ u₂) := by
  decide +revert

private lemma step2_case2_suf_fmb {p q α β γ α₂ β₂ γ₂ fasuf₂ s₂_blk' : List A}
    {d kk kw : ℕ} {s₂ : Bool}
    (hpq : p.length = q.length) (htri : IsTripartition p q α β γ)
    (habg_len : α.length + β.length + γ.length = p.length)
    (_hg_lt_a : γ.length < α.length) (_hd_pos : 0 < d)
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (ht₂_len : (α₂ ++ β₂ ++ γ₂).length = p.length)
    (ha₂_s : α₂ = cond s₂ (flp p q α) α)
    (hb₂_s : β₂ = cond s₂ (mflp p q α β γ) β)
    (hg₂_s : γ₂ = cond s₂ (flp p q γ) γ)
    (hkkw_pos : 1 ≤ kk + kw) (hkkw_mul : (kk + kw) * d = α.length - γ.length)
    (hfasuf₂_def : fasuf₂ =
      (flp p q (α₂ ++ β₂ ++ γ₂)).drop ((flp p q (α₂ ++ β₂ ++ γ₂)).length - α.length))
    (hs₂_blk'_def : s₂_blk' = (fasuf₂.take ((kk + kw) * d)).drop ((kk + kw - 1) * d)) :
    s₂_blk' <:+ flp p q α₂ ++ mflp p q α₂ β₂ γ₂ := by
  have hft₂_eq : flp p q (α₂ ++ β₂ ++ γ₂) =
      flp p q α₂ ++ mflp p q α₂ β₂ γ₂ ++ flp p q γ₂ := by
    have htri₂ : IsTripartition p q α₂ β₂ γ₂ := by
      rw [ha₂_s, hb₂_s, hg₂_s]; cases s₂ <;> [exact htri; exact htri.flip hpq]
    exact htri₂.flp_append3 hpq
  have hpre_len : (flp p q α₂ ++ mflp p q α₂ β₂ γ₂).length = α.length + β.length := by
    simp [length_flp hpq, length_mflp hpq, ha₂_len, hb₂_len]
  have htk_eq : fasuf₂.take ((kk + kw) * d) =
      (flp p q α₂ ++ mflp p q α₂ β₂ γ₂).drop (p.length - α.length) := by
    rw [hfasuf₂_def, length_flp hpq, ht₂_len, hft₂_eq, hkkw_mul]
    rw [List.drop_append_of_le_length (by rw [hpre_len]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, hpre_len]; omega),
      List.take_of_length_le (by rw [List.length_drop, hpre_len]; omega)]
  have hd_drop : s₂_blk' =
      (flp p q α₂ ++ mflp p q α₂ β₂ γ₂).drop (α.length + β.length - d) := by
    rw [hs₂_blk'_def, htk_eq, List.drop_drop]; congr 1
    have : (kk + kw - 1 + 1) * d = (kk + kw) * d := by rw [Nat.sub_add_cancel hkkw_pos]
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  rw [hd_drop]; exact List.drop_suffix _ _

private lemma step2_case2_finish
    {p q α β γ α₂ β₂ γ₂ Ω w lα l₂₃ k₂₃ v₃ asuf₂ s₁ s₂_blk s₂_blk' : List A}
    {b₁ b₂ d kw kk : ℕ}
    (hpq : p.length = q.length)
    (habg_len : α.length + β.length + γ.length = p.length)
    (hm_len : (mflp p q α β γ).length = β.length)
    (hb_ne_mflp : β ≠ mflp p q α β γ)
    (hb₂_len : β₂.length = β.length)
    (_hs₁_end_le : b₁ + p.length ≤ Ω.length)
    (_hs₂_end_le : b₂ + p.length ≤ Ω.length)
    (hb_lt : b₁ < b₂)
    (hs₁_mb : wordSlice Ω (b₁ + α.length) (b₁ + α.length + β.length) = mflp p q α β γ)
    (hs₂_b : wordSlice Ω (b₂ + α.length) (b₂ + α.length + β.length) = β₂)
    (hs₂_g : wordSlice Ω (b₂ + α.length + β.length) (b₂ + p.length) = γ₂)
    (hg_lt_lα' : γ.length < lα.length)
    (hw_sub' : w.length = b₂ - b₁)
    (hlα_add' : lα.length + w.length = α.length)
    (hl₂₃_len : l₂₃.length = γ.length + w.length)
    (hkw_eq : w.length = kw * d)
    (hkw_pos : 1 ≤ kw)
    (hkk_pos : 1 ≤ kk)
    (hk₂₃_len : k₂₃.length = kk * d)
    (hkkw_pos : 1 ≤ kk + kw)
    (hasuf₂_len : asuf₂.length = α.length)
    (hasuf₂_split : asuf₂ = k₂₃ ++ l₂₃)
    (hl₂₃_slice : wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) = l₂₃)
    (hk₂₃_def : k₂₃ = wordSlice Ω (b₂ + p.length - α.length) (b₁ + α.length + β.length))
    (hv₃_def : v₃ = wordSlice Ω (b₁ + α.length + β.length) (b₁ + α.length + β.length + w.length))
    (hs₁_def : s₁ = (asuf₂.take (kk * d)).drop ((kk - 1) * d))
    (hs₂_blk_def : s₂_blk = (asuf₂.take ((kk + kw) * d)).drop ((kk + kw - 1) * d))
    (hs₁_len : s₁.length = d)
    (hs₂_blk_len : s₂_blk.length = d)
    (hs₂_blk'_len : s₂_blk'.length = d)
    (hs₂_blk_ne : s₂_blk ≠ s₂_blk')
    (s₂ : Bool)
    (hb₂_s : β₂ = cond s₂ (mflp p q α β γ) β)
    (hm₂_s : mflp p q α₂ β₂ γ₂ = cond s₂ β (mflp p q α β γ))
    (hs₁_s₂_false : s₂ = false → s₁ = s₂_blk)
    (hs₁_s₂_true : s₂ = true → s₁ = s₂_blk')
    (hs₂'_suf_fmb : s₂_blk' <:+ flp p q α₂ ++ mflp p q α₂ β₂ γ₂) : False := by
  have hd_le_k₂₃ : d ≤ k₂₃.length := by
    have := Nat.mul_le_mul_right d hkk_pos; omega
  have hd_le_w : d ≤ w.length := by
    have := Nat.mul_le_mul_right d hkw_pos; omega
  have hs₁_k₂₃ : s₁ = k₂₃.drop ((kk - 1) * d) := by
    rw [hs₁_def, hasuf₂_split, List.take_left' hk₂₃_len]
  have hs₁_slice :
      wordSlice Ω (b₁ + α.length + β.length - d) (b₁ + α.length + β.length) = s₁ := by
    have hk₂₃_len_sub : k₂₃.length = lα.length - γ.length := by
      have := congrArg List.length hasuf₂_split
      rw [List.length_append] at this; omega
    have hk₂₃_end : wordSlice Ω (b₁ + α.length + β.length - k₂₃.length)
        (b₁ + α.length + β.length) = k₂₃ := by
      conv_rhs => rw [hk₂₃_def]
      congr 1; omega
    have hsub1 : k₂₃.length - d = (kk - 1) * d := by
      have : (kk - 1 + 1) * d = kk * d := by rw [Nat.sub_add_cancel hkk_pos]
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length - k₂₃.length)
      (k := b₁ + α.length + β.length - d) (j := b₁ + α.length + β.length)
      (by omega) (Nat.sub_le _ _)
    rw [hk₂₃_end] at hsp
    have hlen_l : (wordSlice Ω (b₁ + α.length + β.length - k₂₃.length)
        (b₁ + α.length + β.length - d)).length = (kk - 1) * d := by
      rw [length_wordSlice_of_le Ω (by omega)]; omega
    have hdr := congrArg (List.drop ((kk - 1) * d)) hsp
    rw [← hlen_l, List.drop_left, hlen_l] at hdr
    exact hdr.trans hs₁_k₂₃.symm
  have hv₃_len : v₃.length = w.length := by
    rw [hv₃_def, length_wordSlice_of_le Ω (by omega)]; omega
  have hl₂₃_eq_v₃g : l₂₃ = v₃ ++ γ₂ := by
    have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length)
      (k := b₁ + α.length + β.length + w.length) (j := b₂ + p.length)
      (Nat.le_add_right _ _) (by omega)
    have hg₂_sl :
        wordSlice Ω (b₁ + α.length + β.length + w.length) (b₂ + p.length) = γ₂ := by
      rw [← hs₂_g,
        show b₁ + α.length + β.length + w.length = b₂ + α.length + β.length by omega]
    rw [← hv₃_def, hl₂₃_slice, hg₂_sl] at hsp; exact hsp.symm
  have hs₂_v₃ : s₂_blk = v₃.drop ((kw - 1) * d) := by
    rw [hs₂_blk_def]
    have hkv_len : (k₂₃ ++ v₃).length = (kk + kw) * d := by
      rw [List.length_append, Nat.add_mul]; omega
    rw [hasuf₂_split, hl₂₃_eq_v₃g, ← List.append_assoc, List.take_left' hkv_len]
    have hsub2 : (kk + kw - 1) * d = k₂₃.length + (kw - 1) * d := by
      have : (kw - 1 + 1) * d = kw * d := by rw [Nat.sub_add_cancel hkw_pos]
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (kk + kw - 1 + 1) * d = (kk + kw) * d := by rw [Nat.sub_add_cancel hkkw_pos]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at this; omega
    rw [hsub2, ← List.drop_drop, List.drop_left]
  have hs₂_slice : wordSlice Ω (b₂ + α.length + β.length - d) (b₂ + α.length + β.length) =
      s₂_blk := by
    have hv₃_end : wordSlice Ω (b₂ + α.length + β.length - v₃.length)
        (b₂ + α.length + β.length) = v₃ := by
      conv_rhs => rw [hv₃_def]
      congr 1 <;> omega
    have hsub3 : v₃.length - d = (kw - 1) * d := by
      have : (kw - 1 + 1) * d = kw * d := by rw [Nat.sub_add_cancel hkw_pos]
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hsp := wordSlice_append_split Ω (i := b₂ + α.length + β.length - v₃.length)
      (k := b₂ + α.length + β.length - d) (j := b₂ + α.length + β.length)
      (by omega) (Nat.sub_le _ _)
    rw [hv₃_end] at hsp
    have hlen_l : (wordSlice Ω (b₂ + α.length + β.length - v₃.length)
        (b₂ + α.length + β.length - d)).length = (kw - 1) * d := by
      rw [length_wordSlice_of_le Ω (by omega)]; omega
    have hdr := congrArg (List.drop ((kw - 1) * d)) hsp
    rw [← hlen_l, List.drop_left, hlen_l] at hdr
    exact hdr.trans hs₂_v₃.symm
  have hmb_end : wordSlice Ω (b₁ + α.length + β.length - (mflp p q α β γ).length)
      (b₁ + α.length + β.length) = mflp p q α β γ := by
    rw [hm_len, show b₁ + α.length + β.length - β.length = b₁ + α.length by omega]; exact hs₁_mb
  have hb₂_end : wordSlice Ω (b₂ + α.length + β.length - β₂.length)
      (b₂ + α.length + β.length) = β₂ := by
    rw [hb₂_len, show b₂ + α.length + β.length - β.length = b₂ + α.length by omega]; exact hs₂_b
  rcases le_or_gt d β.length with hle | hgt
  · have hs₁_mb' : s₁ <:+ mflp p q α β γ :=
      isSuffix_of_wordSlice_same_end (by rwa [← hs₁_len] at hs₁_slice) hmb_end
        (by omega) (by rw [hs₁_len, hm_len]; exact hle)
    have hs₂_b₂ : s₂_blk <:+ β₂ :=
      isSuffix_of_wordSlice_same_end (by rwa [← hs₂_blk_len] at hs₂_slice) hb₂_end
        (by omega) (by rw [hs₂_blk_len, hb₂_len]; exact hle)
    have hs₂'_mb₂ : s₂_blk' <:+ mflp p q α₂ β₂ γ₂ :=
      isSuffix_of_le hs₂'_suf_fmb (List.suffix_append _ _)
        (by rw [hs₂_blk'_len, length_mflp hpq, hb₂_len]; exact hle)
    cases s₂
    · simp only [Bool.cond_false] at hb₂_s hm₂_s
      rw [hm₂_s] at hs₂'_mb₂
      have heq1 := eq_of_isSuffix_len hs₁_mb' hs₂'_mb₂ (hs₁_len.trans hs₂_blk'_len.symm)
      exact hs₂_blk_ne ((hs₁_s₂_false rfl).symm.trans heq1)
    · simp only [Bool.cond_true] at hb₂_s hm₂_s
      rw [hb₂_s] at hs₂_b₂
      have heq1 := eq_of_isSuffix_len hs₁_mb' hs₂_b₂ (hs₁_len.trans hs₂_blk_len.symm)
      exact hs₂_blk_ne (heq1.symm.trans (hs₁_s₂_true rfl))
  · have hmb_s₁ : mflp p q α β γ <:+ s₁ :=
      isSuffix_of_wordSlice_same_end hmb_end (by rwa [← hs₁_len] at hs₁_slice)
        (by omega) (by rw [hm_len, hs₁_len]; exact hgt.le)
    have hb₂_s₂ : β₂ <:+ s₂_blk :=
      isSuffix_of_wordSlice_same_end hb₂_end (by rwa [← hs₂_blk_len] at hs₂_slice)
        (by omega) (by rw [hb₂_len, hs₂_blk_len]; exact hgt.le)
    have hmb₂_s₂' : mflp p q α₂ β₂ γ₂ <:+ s₂_blk' :=
      isSuffix_of_le (List.suffix_append _ _) hs₂'_suf_fmb
        (by rw [length_mflp hpq, hb₂_len, hs₂_blk'_len]; exact hgt.le)
    cases s₂
    · simp only [Bool.cond_false] at hb₂_s hm₂_s
      rw [hb₂_s, ← hs₁_s₂_false rfl] at hb₂_s₂
      exact hb_ne_mflp (eq_of_isSuffix_len hb₂_s₂ hmb_s₁ hm_len.symm)
    · simp only [Bool.cond_true] at hb₂_s hm₂_s
      rw [hm₂_s, ← hs₁_s₂_true rfl] at hmb₂_s₂'
      exact hb_ne_mflp (eq_of_isSuffix_len hmb₂_s₂' hmb_s₁ hm_len.symm)

private lemma step2_case2 {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω a a' b b' : List A}
    {b₁ b₂ : ℕ} (hpq : p.length = q.length) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂))
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (hg₂_len : γ₂.length = γ.length)
    (ht₃_mem : InPair p q (α₃ ++ β₃ ++ γ₃))
    (ha₃_len : α₃.length = α.length) (hb₃_len : β₃.length = β.length)
    (hg₃_len : γ₃.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hs₃ : IsSliceAt Ω (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length))
    (hb_lt : b₁ < b₂)
    (ha : a.length = a'.length) (hb : b.length = b'.length) (ha_ne : a ≠ [])
    (hg_lt_lα : γ.length < (wordSlice Ω b₂ (b₁ + α.length)).length)
    (hw_pos : 0 < (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)
    (hw_sub : (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length =
      b₂ - b₁)
    (hlα_add : (wordSlice Ω b₂ (b₁ + α.length)).length +
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length = α.length)
    (ha_eq : α =
      α.take (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length ++
      wordSlice Ω b₂ (b₁ + α.length))
    (ha₂_eq : α₂ = wordSlice Ω b₂ (b₁ + α.length) ++
      wordSlice Ω (b₁ + α.length) (b₁ + α.length +
        (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length))
    (hfl : FourPeriodSwapSymm a a' b b' (wordSlice Ω b₂ (b₁ + α.length))
      (flp p q (wordSlice Ω b₂ (b₁ + α.length))))
    (hfl23 : FourPeriodSwapSymm a a' b b'
      (γ ++ wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length))
      (flp p q (γ ++ wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length))))
    (hfa : FourPeriodSwapSymm a a' b b' α (flp p q α)) :
    False := by
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  have hb_ne_mflp : β ≠ mflp p q α β γ := htri.2.2.2.2.2.resolve_right hbn
  obtain ⟨w, hw_def⟩ : ∃ x, x = wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length) :=
    ⟨_, rfl⟩
  obtain ⟨lα, hlα_def⟩ : ∃ x, x = wordSlice Ω b₂ (b₁ + α.length) := ⟨_, rfl⟩
  obtain ⟨l₂₃, hl₂₃_def⟩ : ∃ x, x = γ ++ w := ⟨_, rfl⟩
  obtain ⟨k₂₃, hk₂₃_def⟩ :
      ∃ x, x = wordSlice Ω (b₂ + p.length - α.length) (b₁ + α.length + β.length) := ⟨_, rfl⟩
  obtain ⟨v₃, hv₃_def⟩ :
      ∃ x, x = wordSlice Ω (b₁ + α.length + β.length) (b₁ + α.length + β.length + w.length) :=
    ⟨_, rfl⟩
  have hw_pos' : 0 < w.length := by rwa [hw_def]
  have hw_sub' : w.length = b₂ - b₁ := by rwa [hw_def]
  have hg_lt_lα' : γ.length < lα.length := by rwa [hlα_def]
  have hlα_add' : lα.length + w.length = α.length := by rwa [hlα_def, hw_def]
  rw [← hw_def] at ha_eq ha₂_eq hfl23
  rw [← hlα_def] at ha_eq ha₂_eq hfl
  rw [← hl₂₃_def] at hfl23
  set d := a.length + b.length; have hd_def : d = a.length + b.length := rfl
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
  have hg_pos : 0 < γ.length := List.length_pos_of_ne_nil htri.gamma_ne_nil
  have hne_ab := fourPeriodSwapSymm_ne_params ha_ne (length_flp hpq).symm htri.2.2.2.1 hfa
  rcases hfa with ⟨sa, ea, ha_fp, hfa_fp⟩
  obtain ⟨sl, el, hl_fp⟩ := hfl.left_mem
  obtain ⟨sl23, el23, hl23_fp⟩ := hfl23.left_mem
  have hl₂₃_len : l₂₃.length = γ.length + w.length := by rw [hl₂₃_def, List.length_append]
  obtain ⟨na, hea_par, hna_len⟩ := ha_fp.length_eq_alt ha hb
  obtain ⟨nl, hel_par, hnl_len⟩ := hl_fp.length_eq_alt ha hb
  obtain ⟨nl23, hel23_par, hnl23_len⟩ := hl23_fp.length_eq_alt ha hb
  rw [← hd_def] at hna_len hnl_len hnl23_len
  have hnl_le_na : nl ≤ na := by
    by_contra hgt
    have := Nat.mul_le_mul_right d (show na + 1 ≤ nl by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  obtain ⟨kw, hkw_def⟩ : ∃ x, x = na - nl := ⟨_, rfl⟩
  have hkw_eq : w.length = kw * d := by
    have : na * d - nl * d = kw * d := by rw [hkw_def, Nat.sub_mul]
    omega
  have hkw_pos : 1 ≤ kw := by
    by_contra h0; have hk0 : kw = 0 := by omega
    rw [hk0, Nat.zero_mul] at hkw_eq; omega
  have hw_ge_d : d ≤ w.length := by rw [hkw_eq]; exact Nat.le_mul_of_pos_left d hkw_pos
  have hnl_pos : 1 ≤ nl := by
    by_contra h0; have h0' : nl = 0 := by omega
    rw [h0', Nat.zero_mul, Nat.add_zero] at hnl_len
    by_cases hlt : nl23 < na
    · have := Nat.mul_le_mul_right d (show nl23 + 1 ≤ na by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have := Nat.mul_le_mul_right d (Nat.le_of_not_lt hlt); omega
  have hnl23_pos : 1 ≤ nl23 := by
    by_contra h0; have h0' : nl23 = 0 := by omega
    rw [h0', Nat.zero_mul, Nat.add_zero] at hnl23_len; omega
  have hnl23_lt_na : nl23 < na := by
    by_contra hge
    have := Nat.mul_le_mul_right d (show na ≤ nl23 by omega); omega
  have hl_long : 2 * a.length + b.length ≤ lα.length := by
    have := Nat.mul_le_mul_right d hnl_pos; omega
  have hl23_long : 2 * a.length + b.length ≤ l₂₃.length := by
    have := Nat.mul_le_mul_right d hnl23_pos; omega
  obtain ⟨s₂, ha₂_s, hb₂_s, hg₂_s, hm₂_s, _, hft₂_s⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₂_mem ha₂_len hb₂_len
  obtain ⟨s₃, ha₃_s, _, _, _, _, _⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₃_mem ha₃_len hb₃_len
  have ha₂_fp : FourPeriodAny a a' b b' (sa ^^ s₂) ea α₂ := by
    rw [ha₂_s]; cases s₂ <;> [simpa using ha_fp; simpa using hfa_fp]
  have hsl_end := fourPeriodAny_end_xor_eq_of_isSuffix ha hb hne_ab hl_fp ha_fp
    ⟨α.take w.length, ha_eq.symm⟩ hl_long
  have hsl_start := fourPeriodAny_startFlip_eq_of_isPrefix ha hb hne_ab hl_fp ha₂_fp
    ⟨wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length), ha₂_eq.symm⟩ hl_long
  have hkw_par : decide (kw % 2 = 1) = s₂ := by
    rw [hkw_def, decide_sub_odd_eq_xor hnl_le_na, hel_par, hea_par]; rw [hsl_start] at hsl_end
    exact xor_par_helper1 sa s₂ el ea hsl_end
  obtain ⟨_, hs₁_mb, hs₁_g⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  obtain ⟨_, hs₂_b, hs₂_g⟩ := slice_parts_of_isSliceAt hs₂ ha₂_len hb₂_len hg₂_len habg_len
  obtain ⟨hs₃_a, _, _⟩ := slice_parts_of_isSliceAt hs₃ ha₃_len hb₃_len hg₃_len habg_len
  have hl₂₃_slice : wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) = l₂₃ := by
    rw [hl₂₃_def, hw_def]; exact l23_slice_eq habg_len hb_lt.le hs₁_g
  obtain ⟨asuf₂, hasuf₂_def⟩ :
      ∃ x, x = (α₂ ++ β₂ ++ γ₂).drop ((α₂ ++ β₂ ++ γ₂).length - α.length) := ⟨_, rfl⟩
  have ht₂_len : (α₂ ++ β₂ ++ γ₂).length = p.length := ht₂_mem.length_eq hpq
  have hasuf₂_split : asuf₂ = k₂₃ ++ l₂₃ := by
    rw [hasuf₂_def, hk₂₃_def]
    exact asuf2_split_eq habg_len ht₂_len hs₂ hl₂₃_slice hb_lt hg_lt_lα hw_sub hlα_add
  have hl₂₃_pre_a₃ : l₂₃ <+: α₃ :=
    l23_pre_a3 habg_len ha₃_len (by rwa [← hw_def]) hl₂₃_slice hs₃_a hb_lt hg_lt_lα hw_sub hlα_add
  have ha₃_fp : FourPeriodAny a a' b b' (sa ^^ s₃) ea α₃ := by
    rw [ha₃_s]; cases s₃ <;> [simpa using ha_fp; simpa using hfa_fp]
  have hsl23_start : sl23 = (sa ^^ s₃) :=
    fourPeriodAny_startFlip_eq_of_isPrefix ha hb hne_ab hl23_fp ha₃_fp hl₂₃_pre_a₃ hl23_long
  obtain ⟨u₂, hasuf₂_s, hfasuf₂_s, _⟩ := htri.2.1.drop_inPair hpq ht₂_mem
  have hasuf₂_fp : FourPeriodAny a a' b b' (sa ^^ u₂) ea asuf₂ := by
    rw [hasuf₂_def, hasuf₂_s]; cases u₂ <;> [simpa using ha_fp; simpa using hfa_fp]
  obtain ⟨fasuf₂, hfasuf₂_def⟩ :
      ∃ x, x = (flp p q (α₂ ++ β₂ ++ γ₂)).drop ((flp p q (α₂ ++ β₂ ++ γ₂)).length - α.length) :=
    ⟨_, rfl⟩
  have hfasuf₂_fp : FourPeriodAny a a' b b' (!(sa ^^ u₂)) ea fasuf₂ := by
    rw [hfasuf₂_def, hfasuf₂_s]
    cases u₂
    · rw [Bool.xor_false]; exact hfa_fp
    · rw [Bool.xor_true, Bool.not_not]; exact ha_fp
  have hsl23_end : (sl23 ^^ el23) = ((sa ^^ u₂) ^^ ea) :=
    fourPeriodAny_end_xor_eq_of_isSuffix ha hb hne_ab hl23_fp hasuf₂_fp
      ⟨k₂₃, hasuf₂_split.symm⟩ hl23_long
  obtain ⟨kk, hkk_def⟩ : ∃ x, x = na - nl23 := ⟨_, rfl⟩
  have hkk_pos : 1 ≤ kk := by omega
  have hkk_par : decide (kk % 2 = 1) = (s₃ ^^ u₂) := by
    rw [hkk_def, decide_sub_odd_eq_xor hnl23_lt_na.le, hel23_par, hea_par]
    rw [hsl23_start] at hsl23_end
    exact xor_par_helper2 sa s₃ u₂ el23 ea hsl23_end
  have hasuf₂_len : asuf₂.length = α.length := by
    rw [hasuf₂_def, hasuf₂_s]; cases u₂ <;> simp [length_flp hpq]
  have hfasuf₂_len : fasuf₂.length = α.length := by
    rw [hfasuf₂_def, hfasuf₂_s]; cases u₂ <;> simp [length_flp hpq]
  have hk₂₃_len : k₂₃.length = kk * d := by
    have h1 : asuf₂.length = k₂₃.length + l₂₃.length := by rw [hasuf₂_split, List.length_append]
    have h2 : na * d - nl23 * d = kk * d := by rw [hkk_def, Nat.sub_mul]
    omega
  have hkk_mul_le : kk * d ≤ asuf₂.length - a.length := by
    have := Nat.mul_le_mul_right d (show kk ≤ na by omega); omega
  have hkkw_pos : 1 ≤ kk + kw := by omega
  have hkkw_mul : (kk + kw) * d = α.length - γ.length := by
    have : asuf₂.length = k₂₃.length + l₂₃.length := by rw [hasuf₂_split, List.length_append]
    rw [Nat.add_mul, ← hk₂₃_len, ← hkw_eq]; omega
  have hkkw_mul_le : (kk + kw) * d ≤ asuf₂.length - a.length := by
    have hle_na : kk + kw ≤ na := by
      by_contra hgt
      have := Nat.mul_le_mul_right d (show na + 1 ≤ kk + kw by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have := Nat.mul_le_mul_right d hle_na; omega
  obtain ⟨s₁, hs₁_def⟩ : ∃ x, x = (asuf₂.take (kk * d)).drop ((kk - 1) * d) := ⟨_, rfl⟩
  obtain ⟨s₂_blk, hs₂_blk_def⟩ :
      ∃ x, x = (asuf₂.take ((kk + kw) * d)).drop ((kk + kw - 1) * d) := ⟨_, rfl⟩
  obtain ⟨s₂_blk', hs₂_blk'_def⟩ :
      ∃ x, x = (fasuf₂.take ((kk + kw) * d)).drop ((kk + kw - 1) * d) := ⟨_, rfl⟩
  have hs₁_eq : s₁ = cond (sa ^^ s₃) (a ++ b') (a' ++ b) := by
    rw [hs₁_def, hasuf₂_fp.block_at ha hb hkk_pos hkk_mul_le,
      decide_pred_odd_eq_not hkk_pos, hkk_par]
    cases sa <;> cases s₃ <;> cases u₂ <;> rfl
  have hs₂_blk_eq : s₂_blk = cond (sa ^^ s₃ ^^ s₂) (a ++ b') (a' ++ b) := by
    rw [hs₂_blk_def, hasuf₂_fp.block_at ha hb hkkw_pos hkkw_mul_le,
      decide_pred_odd_eq_not hkkw_pos, decide_add_odd_eq_xor, hkk_par, hkw_par]
    cases sa <;> cases s₃ <;> cases u₂ <;> cases s₂ <;> rfl
  have hs₂_blk'_eq : s₂_blk' = cond (sa ^^ s₃ ^^ s₂) (a' ++ b) (a ++ b') := by
    rw [hs₂_blk'_def, hfasuf₂_fp.block_at ha hb hkkw_pos (by rwa [hfasuf₂_len, ← hasuf₂_len]),
      decide_pred_odd_eq_not hkkw_pos, decide_add_odd_eq_xor, hkk_par, hkw_par]
    cases sa <;> cases s₃ <;> cases u₂ <;> cases s₂ <;> rfl
  have hs₁_len : s₁.length = d := by
    rw [hs₁_eq]; cases (sa ^^ s₃) <;> simp [ha, hb, d]
  have hs₂_blk_len : s₂_blk.length = d := by
    rw [hs₂_blk_eq]; cases (sa ^^ s₃ ^^ s₂) <;> simp [ha, hb, d]
  have hs₂_blk'_len : s₂_blk'.length = d := by
    rw [hs₂_blk'_eq]; cases (sa ^^ s₃ ^^ s₂) <;> simp [ha, hb, d]
  have hs₂_blk_ne : s₂_blk ≠ s₂_blk' := by
    intro heq; rw [hs₂_blk_eq, hs₂_blk'_eq] at heq
    rcases Bool.eq_false_or_eq_true (sa ^^ s₃ ^^ s₂) with hbx | hbx <;>
      simp only [hbx, Bool.cond_false, Bool.cond_true] at heq
    · obtain ⟨ha_eq', hb_eq'⟩ := List.append_inj heq ha
      exact hne_ab ⟨ha_eq', hb_eq'.symm⟩
    · obtain ⟨ha_eq', hb_eq'⟩ := List.append_inj heq ha.symm
      exact hne_ab ⟨ha_eq'.symm, hb_eq'⟩
  have hs₁_s₂_false : s₂ = false → s₁ = s₂_blk := by
    rintro rfl; rw [hs₁_eq, hs₂_blk_eq]; cases sa <;> cases s₃ <;> rfl
  have hs₁_s₂_true : s₂ = true → s₁ = s₂_blk' := by
    rintro rfl; rw [hs₁_eq, hs₂_blk'_eq]; cases sa <;> cases s₃ <;> rfl
  have hs₂'_suf_fmb : s₂_blk' <:+ flp p q α₂ ++ mflp p q α₂ β₂ γ₂ :=
    step2_case2_suf_fmb hpq htri habg_len (by omega) (by omega) ha₂_len hb₂_len ht₂_len
      ha₂_s hb₂_s hg₂_s hkkw_pos hkkw_mul hfasuf₂_def hs₂_blk'_def
  exact step2_case2_finish hpq habg_len hm_len hb_ne_mflp hb₂_len hs₁.2.1 hs₂.2.1 hb_lt
    hs₁_mb hs₂_b hs₂_g hg_lt_lα' hw_sub' hlα_add' hl₂₃_len hkw_eq hkw_pos hkk_pos hk₂₃_len
    hkkw_pos hasuf₂_len hasuf₂_split hl₂₃_slice hk₂₃_def hv₃_def
    hs₁_def hs₂_blk_def hs₁_len hs₂_blk_len hs₂_blk'_len hs₂_blk_ne
    s₂ hb₂_s hm₂_s hs₁_s₂_false hs₁_s₂_true hs₂'_suf_fmb

/-- Step 2 of the `β`-Flip Lemma (`lem-betaflip`, lines 3863–4118): under the `β`-Flip Lemma
hypotheses, `(wordSlice Ω b₂ (b₁ + α.length)).length ≤ γ.length`. -/
theorem betaFlip_step2 {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω : List A} {b₁ b₂ : ℕ}
    (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂))
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (hg₂_len : γ₂.length = γ.length)
    (ht₃_mem : InPair p q (α₃ ++ β₃ ++ γ₃))
    (ha₃_len : α₃.length = α.length) (hb₃_len : β₃.length = β.length)
    (hg₃_len : γ₃.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hs₃ : IsSliceAt Ω (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length))
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length) :
    (wordSlice Ω b₂ (b₁ + α.length)).length ≤ γ.length := by
  by_contra h_not_le
  have hg_lt_lα : γ.length < (wordSlice Ω b₂ (b₁ + α.length)).length := Nat.lt_of_not_ge h_not_le
  have hpq : p.length = q.length := hc.length_eq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  obtain ⟨hb_lt, hw_pos, hw_lt_a, hw_sub, hlα_pos, hlα_lt_a, hlα_add, ha_eq, ha₂_eq, _, _, _⟩ :=
    betaFlip_shift_bounds hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂
  set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
  set lα := wordSlice Ω b₂ (b₁ + α.length)
  set l₂₃ := γ ++ w
  set k₂₃ := wordSlice Ω (b₂ + p.length - α.length) (b₁ + α.length + β.length)
  have hl₂₃_len : l₂₃.length = γ.length + w.length := List.length_append
  have hg_pos : 0 < γ.length := List.length_pos_of_ne_nil htri.gamma_ne_nil
  obtain ⟨_, _, hs₁_g⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  obtain ⟨hs₃_a, _, _⟩ := slice_parts_of_isSliceAt hs₃ ha₃_len hb₃_len hg₃_len habg_len
  obtain ⟨s₂, ha₂_s, hb₂_s, hg₂_s, _, _, _⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₂_mem ha₂_len hb₂_len
  obtain ⟨s₃, ha₃_s, _, _, _, _, _⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₃_mem ha₃_len hb₃_len
  have ha₂_two : IsTwoWayBorder p q α₂ := by
    rw [ha₂_s]; cases s₂ <;> [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  have ha₃_two : IsTwoWayBorder p q α₃ := by
    rw [ha₃_s]; cases s₃ <;> [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  have hlα_suf_a : lα <:+ α := ⟨α.take w.length, ha_eq.symm⟩
  have hlα_pre_a2 : lα <+: α₂ :=
    ⟨wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length), ha₂_eq.symm⟩
  have hlα_any : IsAnyBorder p q lα := by
    refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
    · rcases (isAnyBorder_iff_suffix_and_prefix.mp htri.2.1.1).1 with h | h <;>
        [exact Or.inl (hlα_suf_a.trans h); exact Or.inr (hlα_suf_a.trans h)]
    · rcases (isAnyBorder_iff_suffix_and_prefix.mp ha₂_two.1).2 with h | h <;>
        [exact Or.inl (hlα_pre_a2.trans h); exact Or.inr (hlα_pre_a2.trans h)]
  obtain ⟨hlα_two_a, hflp_lα⟩ := htri.2.1.of_isAnyBorder_of_le hc hlα_any hlα_lt_a.le
  have hl₂₃_slice : wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) = l₂₃ :=
    l23_slice_eq habg_len hb_lt.le hs₁_g
  set asuf₂ := (α₂ ++ β₂ ++ γ₂).drop ((α₂ ++ β₂ ++ γ₂).length - α.length)
  have ht₂_len : (α₂ ++ β₂ ++ γ₂).length = p.length := ht₂_mem.length_eq hpq
  have hasuf₂_split : asuf₂ = k₂₃ ++ l₂₃ :=
    asuf2_split_eq habg_len ht₂_len hs₂ hl₂₃_slice hb_lt hg_lt_lα hw_sub hlα_add
  have hl₂₃_suf_asuf₂ : l₂₃ <:+ asuf₂ := ⟨k₂₃, hasuf₂_split.symm⟩
  have hl₂₃_pre_a₃ : l₂₃ <+: α₃ :=
    l23_pre_a3 habg_len ha₃_len hl₂₃_len hl₂₃_slice hs₃_a hb_lt hg_lt_lα hw_sub hlα_add
  obtain ⟨u₂, hasuf₂_s, _, _⟩ := htri.2.1.drop_inPair hpq ht₂_mem
  have hasuf₂_two : IsTwoWayBorder p q asuf₂ := by
    dsimp only [asuf₂]; rw [hasuf₂_s]
    cases u₂ <;> [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  have hl₂₃_any : IsAnyBorder p q l₂₃ := by
    refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
    · rcases (isAnyBorder_iff_suffix_and_prefix.mp hasuf₂_two.1).1 with h | h <;>
        [exact Or.inl (hl₂₃_suf_asuf₂.trans h); exact Or.inr (hl₂₃_suf_asuf₂.trans h)]
    · rcases (isAnyBorder_iff_suffix_and_prefix.mp ha₃_two.1).2 with h | h <;>
        [exact Or.inl (hl₂₃_pre_a₃.trans h); exact Or.inr (hl₂₃_pre_a₃.trans h)]
  obtain ⟨hl₂₃_two_a, hflp_l₂₃⟩ := htri.2.1.of_isAnyBorder_of_le hc hl₂₃_any (by omega)
  have hlα_ne : lα ≠ [] := List.ne_nil_of_length_pos hlα_pos
  have hl₂₃_ne : l₂₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hover := overlap_twoWay_borders (length_flp hpq).symm hlα_ne hl₂₃_ne
    hlα_two_a hl₂₃_two_a (by omega)
  rw [hflp_lα, hflp_l₂₃] at hover
  rcases hover with ⟨a, a', b, b', ha, hb, ha_ne, htl, htl23, ha_alt, hfa_alt, _⟩ |
      ⟨a, a', b, b', ha, hb, ha_ne, hfl, hfl23, hfa, _⟩
  · have ha'_ne : a' ≠ [] :=
      List.length_pos_iff_ne_nil.mp (ha ▸ List.length_pos_of_ne_nil ha_ne)
    have hne_ab := twoPeriodAlt_ne_params ha_ne (length_flp hpq).symm htri.2.2.2.1 ha_alt hfa_alt
    have hlα_alt : TwoPeriodAlt a b lα := by
      rcases htl with ⟨h1, _⟩ | ⟨h2, h1'⟩
      · exact h1
      · have hfl_suf := (h2.isSuffix_of_length_le hfa_alt ha'_ne
          (by rw [length_flp hpq]; exact hlα_lt_a.le)).1
        have hsfl_suf : flp p q lα <:+ flp p q α := by
          rw [(hc.isTwoWayBorder hlα_any).flp_eq_sflp]
          exact (sflp_of_isSuffix_twoWay hpq htri.2.1 hlα_suf_a).2.2
        have heq_lα : flp p q lα = lα :=
          eq_of_isSuffix_len hsfl_suf hfl_suf (length_flp hpq)
        rwa [heq_lα] at h1'
    have hdvd_w : a.length + b.length ∣ w.length := by
      rw [show w.length = α.length - lα.length by omega]
      exact hlα_alt.dvd_sub_length ha_alt hlα_lt_a.le
    rcases hdvd_w with ⟨kw, hkw_eq'⟩
    have hkw_eq : w.length = kw * (a.length + b.length) := by rw [hkw_eq', Nat.mul_comm]
    have hdvd_w' : a.length + b.length ∣ w.length := ⟨kw, hkw_eq'⟩
    have hkw_pos : 1 ≤ kw := by rcases eq_or_ne kw 0 with rfl | _ <;> [omega; omega]
    have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
    obtain ⟨kl, hkl_eq⟩ := hlα_alt.length_eq
    obtain ⟨ka, hka_eq⟩ := ha_alt.length_eq
    have hkl_pos : 1 ≤ kl := by
      by_contra h0; have : kl = 0 := by omega
      rw [this, Nat.zero_mul, Nat.zero_add] at hkl_eq
      rcases htl23 with ⟨hl23, _⟩ | ⟨_, hl23⟩
      · obtain ⟨kl23, hkl23_eq⟩ := hl23.length_eq
        rw [hl₂₃_len] at hkl23_eq
        by_cases hlt : kl23 < ka
        · have := Nat.mul_le_mul_right (a.length + b.length) (show kl23 + 1 ≤ ka by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have := Nat.mul_le_mul_right (a.length + b.length) (Nat.le_of_not_lt hlt); omega
      · obtain ⟨kl23, hkl23_eq⟩ := hl23.length_eq
        rw [length_flp hpq, hl₂₃_len] at hkl23_eq
        by_cases hlt : kl23 < ka
        · have := Nat.mul_le_mul_right (a.length + b.length) (show kl23 + 1 ≤ ka by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have := Nat.mul_le_mul_right (a.length + b.length) (Nat.le_of_not_lt hlt); omega
    have hab_pre_lα : a ++ b <+: lα := by
      have htk := hlα_alt.take_of_mul (m := 1) (by
        have := Nat.mul_le_mul_right (a.length + b.length) hkl_pos; omega)
      rw [Nat.one_mul, wordPow_one] at htk; exact ⟨_, htk ▸ List.take_append_drop _ _⟩
    have hs₂_false : s₂ = false := by
      cases s₂
      · rfl
      · exfalso; simp only [Bool.cond_true] at ha₂_s
        have hab_pre_fa : a ++ b <+: flp p q α := hab_pre_lα.trans (ha₂_s ▸ hlα_pre_a2)
        obtain ⟨kfa, hkfa_eq⟩ := hfa_alt.length_eq
        have hkfa_pos : 1 ≤ kfa := by
          rw [length_flp hpq] at hkfa_eq; rcases eq_or_ne kfa 0 with rfl | _ <;> [omega; omega]
        have ha'b'_pre_fa : a' ++ b' <+: flp p q α := by
          have htk := hfa_alt.take_of_mul (m := 1) (by
            have := Nat.mul_le_mul_right (a'.length + b'.length) hkfa_pos; omega)
          rw [Nat.one_mul, wordPow_one] at htk; exact ⟨_, htk ▸ List.take_append_drop _ _⟩
        obtain ⟨ha_eq', hb_eq'⟩ := List.append_inj
          (eq_of_isPrefix_len hab_pre_fa ha'b'_pre_fa (by simp [ha, hb])) ha
        exact hne_ab ⟨ha_eq', hb_eq'⟩
    have ht₂_same : β₂ = β ∧ γ₂ = γ := by
      rw [hb₂_s, hg₂_s, hs₂_false]; exact ⟨rfl, rfl⟩
    rcases htl23 with ⟨hl23_a, _⟩ | ⟨hl23_a', _⟩
    · exact step2_case1_sub hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len
        hg₃_len hs₁ hs₂ hs₃ hb_lt ha hb ha_ne ha'_ne hne_ab hg_lt_lα hw_pos hw_sub hlα_add
        ht₂_same hl23_a α (Or.inl rfl) ha_alt hfa_alt hdvd_w'
    · exact step2_case1_sub hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len
        hg₃_len hs₁ hs₂ hs₃ hb_lt ha.symm hb.symm ha'_ne ha_ne
        (fun ⟨h1, h2⟩ ↦ hne_ab ⟨h1.symm, h2.symm⟩) hg_lt_lα hw_pos hw_sub hlα_add
        ht₂_same hl23_a' (flp p q α) (Or.inr rfl) hfa_alt
        (by rw [htri.2.1.flp_flp hpq]; exact ha_alt) (by rw [← ha, ← hb]; exact hdvd_w')
  · exact step2_case2 hpq htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len hg₃_len
      hs₁ hs₂ hs₃ hb_lt ha hb ha_ne hg_lt_lα hw_pos hw_sub hlα_add ha_eq ha₂_eq hfl hfl23 hfa

end Step2

section Step3

variable {A : Type*}

/-- Step 3 of the `β`-Flip Lemma (`lem-betaflip`, lines 4127–4427): under the `β`-Flip Lemma
hypotheses, `γ.length ≤ (wordSlice Ω b₂ (b₁ + α.length)).length`. -/
theorem betaFlip_step3 {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω : List A} {b₁ b₂ : ℕ}
    (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂))
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (hg₂_len : γ₂.length = γ.length)
    (ht₃_mem : InPair p q (α₃ ++ β₃ ++ γ₃))
    (ha₃_len : α₃.length = α.length) (hb₃_len : β₃.length = β.length)
    (hg₃_len : γ₃.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hs₃ : IsSliceAt Ω (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length))
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length) :
    γ.length ≤ (wordSlice Ω b₂ (b₁ + α.length)).length := by
  by_contra h_not_le
  have hlα_lt_g : (wordSlice Ω b₂ (b₁ + α.length)).length < γ.length := Nat.lt_of_not_ge h_not_le
  have hg_lt_a : γ.length < α.length :=
    betaFlip_step1 hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len hg₃_len
      hs₁ hs₂ hs₃ hb₁₂
  refine betaFlip_false_of_u1_ne_sflp hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len
    ht₃_mem ha₃_len hb₃_len hg₃_len hs₁ hs₂ hs₃ hb₁₂ hlα_lt_g hg_lt_a.le ?_
  intro hu₁_eq
  have hpq : p.length = q.length := hc.length_eq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  obtain ⟨_, hw_pos, hw_lt_a, hw_sub, hlα_pos, hlα_lt_a, hlα_add, _, ha₂_eq, hw₂_len, hw_suf, _⟩ :=
    betaFlip_shift_bounds hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂
  set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
  set lα := wordSlice Ω b₂ (b₁ + α.length)
  set w₂ := wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)
  set u₁ := w₂.take (γ.length - lα.length)
  set u₂ := w₂.drop (γ.length - lα.length)
  set u₃ := w.take (α.length - γ.length)
  set u₄ := w.drop (α.length - γ.length)
  set w' := sflp p q w
  have hu₁_len : u₁.length = γ.length - lα.length := List.length_take_of_le (by omega)
  have hu₂_len : u₂.length = α.length - γ.length := by dsimp [u₂]; rw [List.length_drop]; omega
  have hu₃_len : u₃.length = α.length - γ.length := List.length_take_of_le (by omega)
  have hu₄_len : u₄.length = γ.length - lα.length := by dsimp [u₄]; rw [List.length_drop]; omega
  have hw₂_split : w₂ = u₁ ++ u₂ := (List.take_append_drop _ _).symm
  have hw_split : w = u₃ ++ u₄ := (List.take_append_drop _ _).symm
  obtain ⟨s₂, ha₂_s, _, _, _, ht₂_eq_s, _⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₂_mem ha₂_len hb₂_len
  obtain ⟨s₃, ha₃_s, _, _, _, _, _⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₃_mem ha₃_len hb₃_len
  have ha₂_two : IsTwoWayBorder p q α₂ := by
    rw [ha₂_s]; cases s₂ <;> [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  have ha₃_two : IsTwoWayBorder p q α₃ := by
    rw [ha₃_s]; cases s₃ <;> [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  set asuf₂ := (α₂ ++ β₂ ++ γ₂).drop ((α₂ ++ β₂ ++ γ₂).length - α.length)
  have ht₂_len : (α₂ ++ β₂ ++ γ₂).length = p.length := ht₂_mem.length_eq hpq
  have ht₃_len : (α₃ ++ β₃ ++ γ₃).length = p.length := ht₃_mem.length_eq hpq
  obtain ⟨u_asuf, hasuf₂_s, _, _⟩ := htri.2.1.drop_inPair hpq ht₂_mem
  have hasuf₂_two : IsTwoWayBorder p q asuf₂ := by
    dsimp only [asuf₂]; rw [hasuf₂_s]
    cases u_asuf <;> [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  have hasuf₂_suf_t₂ : asuf₂ <:+ α₂ ++ β₂ ++ γ₂ := List.drop_suffix _ _
  have hw_suf_asuf₂ : w <:+ asuf₂ :=
    isSuffix_of_le hw_suf hasuf₂_suf_t₂ (by
      dsimp [asuf₂]; rw [List.length_drop, ht₂_len]; omega)
  have hw₂_suf_a₂ : w₂ <:+ α₂ := ⟨lα, ha₂_eq.symm⟩
  have hw_suf_pq : w <:+ p ∨ w <:+ q :=
    (sflp_of_isSuffix_twoWay hpq hasuf₂_two hw_suf_asuf₂).1
  have hw₂_suf_pq : w₂ <:+ p ∨ w₂ <:+ q :=
    (sflp_of_isSuffix_twoWay hpq ha₂_two hw₂_suf_a₂).1
  obtain ⟨cw, hw₂_pick, hfw₂_pick⟩ := suffix_pair_eq_pickPair hw₂_suf_pq hw_suf_pq hw₂_len
  set gpre₂ := (α₂ ++ β₂ ++ γ₂).take γ.length
  obtain ⟨sg₂, hgpre₂_s, _, _⟩ := htri.2.2.1.take_inPair hpq ht₂_mem
  have hgpre₂_two : IsTwoWayBorder p q gpre₂ := by
    dsimp [gpre₂]; rw [hgpre₂_s]
    cases sg₂ <;> [exact htri.2.2.1; exact htri.2.2.1.flp_isTwoWayBorder hpq]
  have hgpre₂_split : gpre₂ = lα ++ u₁ := by
    dsimp only [gpre₂, u₁]
    rw [List.append_assoc, List.take_append_of_le_length (by rw [ha₂_len]; exact hg_lt_a.le),
      ha₂_eq, show γ.length = lα.length + (γ.length - lα.length) by omega,
      List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hu₁_suf_gpre₂ : u₁ <:+ gpre₂ := ⟨lα, hgpre₂_split.symm⟩
  have hu₁_suf_pq : u₁ <:+ p ∨ u₁ <:+ q :=
    (sflp_of_isSuffix_twoWay hpq hgpre₂_two hu₁_suf_gpre₂).1
  have hu₂_suf_pq : u₂ <:+ p ∨ u₂ <:+ q :=
    (sflp_of_isSuffix_twoWay hpq ha₂_two ((List.drop_suffix _ w₂).trans hw₂_suf_a₂)).1
  have hu₄_suf_w : u₄ <:+ w := List.drop_suffix _ w
  have hu₄_suf_pq : u₄ <:+ p ∨ u₄ <:+ q :=
    (sflp_of_isSuffix_twoWay hpq hasuf₂_two (hu₄_suf_w.trans hw_suf_asuf₂)).1
  obtain ⟨_, _, hs₁_g⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  obtain ⟨hs₃_a, _, _⟩ := slice_parts_of_isSliceAt hs₃ ha₃_len hb₃_len hg₃_len habg_len
  have ha₃_split : α₃ = γ ++ u₃ := by
    have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length)
      (k := b₁ + α.length + β.length + γ.length)
      (j := b₁ + α.length + β.length + α.length) (Nat.le_add_right _ _) (by omega)
    have hg_sl : wordSlice Ω (b₁ + α.length + β.length)
        (b₁ + α.length + β.length + γ.length) = γ := by
      rw [show b₁ + α.length + β.length + γ.length = b₁ + p.length by omega]; exact hs₁_g
    have hu₃_sl : wordSlice Ω (b₁ + α.length + β.length + γ.length)
        (b₁ + α.length + β.length + α.length) = u₃ := by
      have hsp2 := wordSlice_append_split Ω (i := b₁ + α.length + β.length + γ.length)
        (k := b₁ + α.length + β.length + α.length) (j := b₂ + p.length) (by omega) (by omega)
      have htk := congrArg (List.take (α.length - γ.length)) hsp2
      rwa [List.take_left' (by rw [length_wordSlice_of_le Ω (by have := hs₂.2.1; omega)]; omega)]
        at htk
    rw [hs₃_a, hg_sl, hu₃_sl] at hsp; exact hsp.symm
  have hu₃_suf_a₃ : u₃ <:+ α₃ := ⟨γ, ha₃_split.symm⟩
  have hu₃_suf_pq : u₃ <:+ p ∨ u₃ <:+ q :=
    (sflp_of_isSuffix_twoWay hpq ha₃_two hu₃_suf_a₃).1
  have hfw₂_split : sflp p q w₂ = sflp p q u₁ ++ sflp p q u₂ := by
    have hf_a₂ : flp p q α₂ = flp p q lα ++ sflp p q w₂ := by
      have hs := (sflp_of_isSuffix_twoWay hpq ha₂_two hw₂_suf_a₂).2.1
      have hpre : flp p q lα <+: flp p q α₂ := by
        obtain ⟨ba₂, hba₂⟩ : ∃ b : Bool, α₂ <+: pickPair p q b := by
          rcases (isAnyBorder_iff_suffix_and_prefix.mp ha₂_two.1).2 with h | h <;>
            [exact ⟨false, h⟩; exact ⟨true, h⟩]
        exact isPrefix_of_le
          (flp_isPrefix_pickPair ((show lα <+: α₂ from ⟨w₂, ha₂_eq.symm⟩).trans hba₂))
          (flp_isPrefix_pickPair hba₂)
          (by rw [length_flp hpq, length_flp hpq, ha₂_len]; exact hlα_lt_a.le)
      rw [ha₂_len, show α.length - w₂.length = lα.length by omega] at hs
      rw [hs, List.prefix_iff_eq_take.mp hpre, length_flp hpq, List.take_append_drop]
    have hf_gpre₂ : flp p q gpre₂ = flp p q lα ++ sflp p q u₁ := by
      have hs := (sflp_of_isSuffix_twoWay hpq hgpre₂_two hu₁_suf_gpre₂).2.1
      have hpre : flp p q lα <+: flp p q gpre₂ := by
        obtain ⟨bg₂, hbg₂⟩ : ∃ b : Bool, gpre₂ <+: pickPair p q b := by
          rcases (isAnyBorder_iff_suffix_and_prefix.mp hgpre₂_two.1).2 with h | h <;>
            [exact ⟨false, h⟩; exact ⟨true, h⟩]
        exact isPrefix_of_le
          (flp_isPrefix_pickPair ((show lα <+: gpre₂ from ⟨u₁, hgpre₂_split.symm⟩).trans hbg₂))
          (flp_isPrefix_pickPair hbg₂)
          (by
            rw [length_flp hpq, length_flp hpq]; dsimp [gpre₂]
            rw [List.length_take_of_le (by omega)]; exact hlα_lt_g.le)
      have hgpre₂_len : gpre₂.length = lα.length + u₁.length := by
        rw [hgpre₂_split, List.length_append]
      rw [hgpre₂_len, show lα.length + u₁.length - u₁.length = lα.length by omega] at hs
      rw [hs, List.prefix_iff_eq_take.mp hpre, length_flp hpq, List.take_append_drop]
    have hf_pre : flp p q gpre₂ <+: flp p q α₂ := by
      obtain ⟨bt₂, hbt₂⟩ := inPair_iff_exists_pickPair.mp ht₂_mem
      have hg_p : gpre₂ <+: pickPair p q bt₂ := by
        rw [← hbt₂]; exact List.take_prefix _ _
      have ha_p : α₂ <+: pickPair p q bt₂ := by
        rw [← hbt₂, List.append_assoc]; exact List.prefix_append _ _
      exact isPrefix_of_le (flp_isPrefix_pickPair hg_p) (flp_isPrefix_pickPair ha_p)
        (by
          rw [length_flp hpq, length_flp hpq, ha₂_len]; dsimp [gpre₂]
          rw [List.length_take_of_le (by omega)]; exact hg_lt_a.le)
    rw [hf_gpre₂, hf_a₂] at hf_pre
    have hsu₁_pre : sflp p q u₁ <+: sflp p q w₂ :=
      (List.prefix_append_right_inj (flp p q lα)).mp hf_pre
    have hsu₂_suf : sflp p q u₂ <:+ sflp p q w₂ := by
      have h1 := (sflp_of_isSuffix_twoWay hpq ha₂_two
        ((List.drop_suffix (γ.length - lα.length) w₂).trans hw₂_suf_a₂)).2.1
      have h2 := (sflp_of_isSuffix_twoWay hpq ha₂_two hw₂_suf_a₂).2.1
      change sflp p q u₂ = (flp p q α₂).drop (α₂.length - u₂.length) at h1
      have hdr : ((flp p q α₂).drop (α₂.length - w₂.length)).drop (γ.length - lα.length) =
          (flp p q α₂).drop (α₂.length - u₂.length) := by
        rw [List.drop_drop]; congr 1; omega
      rw [h1, h2, ← hdr]
      exact List.drop_suffix _ _
    have hlen_sum : (sflp p q u₁).length + (sflp p q u₂).length = (sflp p q w₂).length := by
      simp [length_sflp hpq]; omega
    rw [List.prefix_iff_eq_take.mp hsu₁_pre, List.suffix_iff_eq_drop.mp hsu₂_suf,
      show (sflp p q w₂).length - (sflp p q u₂).length = (sflp p q u₁).length by omega,
      List.take_append_drop]
  have hsu₁_pre_fw₂ : sflp p q u₁ <+: sflp p q w₂ := ⟨sflp p q u₂, hfw₂_split.symm⟩
  have hsu₂_suf_fw₂ : sflp p q u₂ <:+ sflp p q w₂ := ⟨sflp p q u₁, hfw₂_split.symm⟩
  have hu₁_pre_w' : u₁ <+: pickPair w w' cw ∧ sflp p q u₁ <+: pickPair w w' (!cw) :=
    ⟨hw₂_pick ▸ List.take_prefix _ w₂, hfw₂_pick ▸ hsu₁_pre_fw₂⟩
  have hu₂_suf_w' : u₂ <:+ pickPair w w' cw ∧ sflp p q u₂ <:+ pickPair w w' (!cw) :=
    ⟨hw₂_pick ▸ List.drop_suffix _ w₂, hfw₂_pick ▸ hsu₂_suf_fw₂⟩
  have hsu₃_pre_w' : sflp p q u₃ <+: w' := by
    have hco := hc.inPair_coflip (isPre₁ := true) (isPre₂ := true)
      ht₂_mem (by rwa [ht₂_len]) ht₃_mem (by rwa [ht₃_len])
    rw [wordsCoflipAt_def] at hco; simp only [↓reduceIte, ← flp_def, ht₂_len, ht₃_len] at hco
    have hco_sub := hco.eq_on_subinterval (b := b₁ + p.length) (e := b₁ + p.length + u₃.length)
      ⟨by omega, by omega⟩ (Nat.le_add_right _ _) ⟨by omega, by omega⟩
    have hfw_eq :
        wordSlice (flp p q (α₂ ++ β₂ ++ γ₂)) (b₁ + p.length - b₂) (b₂ + p.length - b₂) = w' := by
      have hs := (sflp_of_isSuffix_twoWay hpq
        (hc.isTwoWayBorder (inPair_isAnyBorder ht₂_mem)) hw_suf).2.1
      rw [ht₂_len] at hs
      rw [show b₂ + p.length - b₂ = (flp p q (α₂ ++ β₂ ++ γ₂)).length by
          rw [length_flp hpq, ht₂_len]; omega,
        wordSlice_length_right,
        show b₁ + p.length - b₂ = (flp p q (α₂ ++ β₂ ++ γ₂)).length - w.length by
          rw [length_flp hpq, ht₂_len]; omega]
      rw [length_flp hpq, ht₂_len]; dsimp only [w']; exact hs.symm
    have hsub2 : wordSlice (flp p q (α₂ ++ β₂ ++ γ₂)) (b₁ + p.length - b₂)
        (b₁ + p.length + u₃.length - b₂) = w'.take u₃.length := by
      rw [← hfw_eq, ← wordSlice_zero_left, wordSlice_wordSlice (by omega), Nat.add_zero]
      congr 1; omega
    have hfa₃_eq : wordSlice (flp p q (α₃ ++ β₃ ++ γ₃)) 0 α.length = flp p q α₃ := by
      obtain ⟨bt₃, hbt₃⟩ := inPair_iff_exists_pickPair.mp ht₃_mem
      have ha₃_p : α₃ <+: pickPair p q bt₃ := by
        rw [← hbt₃, List.append_assoc]; exact List.prefix_append _ _
      have ht₃_p : α₃ ++ β₃ ++ γ₃ <+: pickPair p q bt₃ := ⟨[], by simp [hbt₃]⟩
      rw [wordSlice_zero_left, flp_def, flp_def, pflp_of_isPrefix_pickPair ha₃_p,
        pflp_of_isPrefix_pickPair ht₃_p, List.take_take,
        Nat.min_eq_left (by omega), ha₃_len]
    have hsub3 : wordSlice (flp p q (α₃ ++ β₃ ++ γ₃))
        (b₁ + p.length - (b₁ + α.length + β.length))
        (b₁ + p.length + u₃.length - (b₁ + α.length + β.length)) = sflp p q u₃ := by
      have hs := (sflp_of_isSuffix_twoWay hpq ha₃_two hu₃_suf_a₃).2.1
      change sflp p q u₃ = (flp p q α₃).drop (α₃.length - u₃.length) at hs
      rw [ha₃_len] at hs
      have hlen_fa₃ : (flp p q α₃).length = α.length := by rw [length_flp hpq, ha₃_len]
      have hws := wordSlice_wordSlice (w := flp p q (α₃ ++ β₃ ++ γ₃)) (a := 0) (b := α.length)
        (i := α.length - u₃.length) (j := α.length) (by omega)
      rw [Nat.zero_add, Nat.zero_add, hfa₃_eq, ← hlen_fa₃, wordSlice_length_right,
        hlen_fa₃, ← hs] at hws
      rw [show b₁ + p.length - (b₁ + α.length + β.length) = α.length - u₃.length by omega,
        show b₁ + p.length + u₃.length - (b₁ + α.length + β.length) = α.length by omega]
      exact hws.symm
    rw [hsub2, hsub3] at hco_sub
    exact ⟨w'.drop u₃.length, by rw [← hco_sub, List.take_append_drop]⟩
  obtain ⟨cu₂, hu₂_pick, hfu₂_pick⟩ :=
    suffix_pair_eq_pickPair hu₂_suf_pq hu₃_suf_pq (hu₂_len.trans hu₃_len.symm)
  obtain ⟨cu₁, hu₁_pick, hfu₁_pick⟩ :=
    suffix_pair_eq_pickPair hu₁_suf_pq hu₄_suf_pq (hu₁_len.trans hu₄_len.symm)
  have hu₂_pre_w' : u₂ <+: pickPair w w' cu₂ ∧ sflp p q u₂ <+: pickPair w w' (!cu₂) := by
    rw [hfu₂_pick, hu₂_pick]
    cases cu₂ <;> simp only [pickPair_false, pickPair_true, Bool.not_false, Bool.not_true]
    · exact ⟨List.take_prefix _ w, hsu₃_pre_w'⟩
    · exact ⟨hsu₃_pre_w', List.take_prefix _ w⟩
  have hsu₄_suf_w' : sflp p q u₄ <:+ w' := by
    obtain ⟨bw, hbw⟩ : ∃ b : Bool, w <:+ pickPair p q b := by
      rcases hw_suf_pq with h | h <;> [exact ⟨false, h⟩; exact ⟨true, h⟩]
    exact isSuffix_of_le (isSuffix_sflp_of_isSuffix_pickPair (hu₄_suf_w.trans hbw))
      (isSuffix_sflp_of_isSuffix_pickPair hbw)
      (by dsimp [w']; simp [length_sflp hpq, hu₄_suf_w.length_le])
  have hu₁_suf_w' : u₁ <:+ pickPair w w' cu₁ ∧ sflp p q u₁ <:+ pickPair w w' (!cu₁) := by
    rw [hfu₁_pick, hu₁_pick]
    cases cu₁ <;> simp only [pickPair_false, pickPair_true, Bool.not_false, Bool.not_true]
    · exact ⟨hu₄_suf_w, hsu₄_suf_w'⟩
    · exact ⟨hsu₄_suf_w', hu₄_suf_w⟩
  have hu₁_len_eq : u₁.length = (sflp p q u₁).length := (length_sflp hpq).symm
  have hu₂_len_eq : u₂.length = (sflp p q u₂).length := (length_sflp hpq).symm
  obtain ⟨hu₁_two_w, hflp_u1w⟩ := isTwoWayBorder_and_flp_of_pickPair hu₁_len_eq
    ⟨hu₁_suf_w'.1, hu₁_pre_w'.1⟩ ⟨hu₁_suf_w'.2, hu₁_pre_w'.2⟩
  obtain ⟨hu₂_two_w, hflp_u2w⟩ := isTwoWayBorder_and_flp_of_pickPair hu₂_len_eq
    ⟨hu₂_suf_w'.1, hu₂_pre_w'.1⟩ ⟨hu₂_suf_w'.2, hu₂_pre_w'.2⟩
  have hu₁_ne : u₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu₂_ne : u₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu_sum_eq : u₁.length + u₂.length = w.length := by omega
  have hover := overlap_twoWay_borders (length_sflp hpq).symm hu₁_ne hu₂_ne
    hu₁_two_w hu₂_two_w hu_sum_eq.ge
  rw [hflp_u1w, hflp_u2w] at hover
  have hw_eq_w' : w = w' := by
    rcases hover with ⟨c, c', d, d', hc_len, hd_len, hc_ne, htu₁, _, hw_alt, hw'_alt, hd0⟩ |
        ⟨c, c', d, d', hc_len, hd_len, hc_ne, hfu₁, _, hfw, hd0⟩
    · have hd_nil : d = [] := hd0 hu_sum_eq
      have hd'_nil : d' = [] := List.length_eq_zero_iff.mp (hd_len.symm.trans (by simp [hd_nil]))
      subst hd_nil hd'_nil
      have hc_eq : c = c' := by
        rcases htu₁ with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · rw [← hu₁_eq] at h2
          rw [twoPeriodAlt_iff_append_wordPow] at h1 h2
          rcases h1 with ⟨_, hk1⟩; rcases h2 with ⟨_, hk2⟩
          exact eq_of_isPrefix_len ⟨_, hk1.symm⟩ ⟨_, hk2.symm⟩ hc_len
        · rw [← hu₁_eq] at h1
          rw [twoPeriodAlt_iff_append_wordPow] at h1 h2
          rcases h1 with ⟨_, hk1⟩; rcases h2 with ⟨_, hk2⟩
          exact eq_of_isPrefix_len ⟨_, hk1.symm⟩ ⟨_, hk2.symm⟩ hc_len
      subst hc_eq
      exact hw_alt.eq_of_length_eq hw'_alt hc_ne (length_sflp hpq).symm
    · have hd_nil : d = [] := hd0 hu_sum_eq
      have hd'_nil : d' = [] := List.length_eq_zero_iff.mp (hd_len.symm.trans (by simp [hd_nil]))
      subst hd_nil hd'_nil
      have hc_eq : c = c' := by
        rcases hfu₁ with ⟨su, eu, h1, h2⟩
        rw [← hu₁_eq] at h2
        have hp1 : cond su c' c <+: u₁ := by
          cases su <;> [exact (fourPeriod_iff.mp h1 |> fun ⟨k, hk⟩ ↦
              by rw [hk, List.append_assoc]; exact List.prefix_append _ _);
            exact (fourPeriod_iff.mp h1 |> fun ⟨k, hk⟩ ↦
              by rw [hk, List.append_assoc]; exact List.prefix_append _ _)]
        have hp2 : cond (!su) c' c <+: u₁ := by
          cases su <;> [exact (fourPeriod_iff.mp h2 |> fun ⟨k, hk⟩ ↦
              by rw [hk, List.append_assoc]; exact List.prefix_append _ _);
            exact (fourPeriod_iff.mp h2 |> fun ⟨k, hk⟩ ↦
              by rw [hk, List.append_assoc]; exact List.prefix_append _ _)]
        cases su
        · exact eq_of_isPrefix_len hp1 hp2 hc_len
        · exact eq_of_isPrefix_len hp2 hp1 hc_len
      subst hc_eq
      rcases hfw with ⟨s, e, h1, h2⟩
      have h1' := (fourPeriodAny_eq_params_iff c [] false e w).mpr
        ((fourPeriodAny_eq_params_iff c [] s e w).mp h1)
      have h2' := (fourPeriodAny_eq_params_iff c [] false e w').mpr
        ((fourPeriodAny_eq_params_iff c [] (!s) e w').mp h2)
      exact h1'.eq_of_same_start_length_eq rfl rfl hc_ne h2' (length_sflp hpq).symm
  have hw₂_eq_fw₂ : w₂ = sflp p q w₂ := by
    have := hw₂_pick.trans (by rw [← hw_eq_w']; cases cw <;> [rfl; rfl] :
      pickPair w w' cw = pickPair w w' (!cw))
    exact this.trans hfw₂_pick.symm
  exact betaFlip_w2_ne_sflp hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂ hw₂_eq_fw₂

/-- Combined length conclusion of Steps 1–3 of `lem-betaflip` (`L3592–4427`):
`γ.length = (wordSlice Ω b₂ (b₁ + α.length)).length` and `γ.length < α.length`. -/
theorem betaFlip_length_gamma_eq {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω : List A} {b₁ b₂ : ℕ}
    (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂))
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (hg₂_len : γ₂.length = γ.length)
    (ht₃_mem : InPair p q (α₃ ++ β₃ ++ γ₃))
    (ha₃_len : α₃.length = α.length) (hb₃_len : β₃.length = β.length)
    (hg₃_len : γ₃.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hs₃ : IsSliceAt Ω (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length))
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length) :
    γ.length = (wordSlice Ω b₂ (b₁ + α.length)).length ∧ γ.length < α.length :=
  ⟨Nat.le_antisymm
      (betaFlip_step3 hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len hg₃_len
        hs₁ hs₂ hs₃ hb₁₂)
      (betaFlip_step2 hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len hg₃_len
        hs₁ hs₂ hs₃ hb₁₂),
    betaFlip_step1 hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len hg₃_len
      hs₁ hs₂ hs₃ hb₁₂⟩

end Step3

end Papers.arxiv_2610_31967
