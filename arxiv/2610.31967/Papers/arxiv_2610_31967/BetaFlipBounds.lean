module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.Tripartitions
public import Papers.arxiv_2610_31967.Overlaps
import Mathlib.Data.List.Infix

/-!
# Positional Shift Bounds and Step 1 of the `β`-Flip Lemma

This module formalizes the sub-border transfer, positional shift bounds, periodic parity helpers,
aligned-suffix contradiction, and Step 1 (`γ.length < α.length`) of the `β`-Flip Lemma
(`lem-betaflip`, Section 5, lines 3390–3792) of Ramin Naimi, *Swapping compatible words*
(`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.IsTwoWayBorder.of_isAnyBorder_of_le`: sub-border transfer to
  `{γ, flp p q γ}`.
- `Papers.arxiv_2610_31967.betaFlip_shift_bounds`: positional shift bounds and subword splits for
  `lem-betaflip`.
- `Papers.arxiv_2610_31967.betaFlip_step1`: Step 1 (`γ.length < α.length`) of `lem-betaflip`.

## Source correspondence

- `lem-betaflip` setup (`L3472–3576`) -> `Papers.arxiv_2610_31967.betaFlip_shift_bounds`
- `lem-betaflip` Step 1 (`L3592–3792`) -> `Papers.arxiv_2610_31967.betaFlip_step1`

## Formalization Notes

- None for the theorem statements (proof boundary case `α.length = γ.length` in Step 1 is handled
  explicitly).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section SubBordersAndSlices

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

private lemma append3_eq_inj {a₁ b₁ c₁ a₂ b₂ c₂ : List A}
    (ha : a₁.length = a₂.length) (hb : b₁.length = b₂.length)
    (h : a₁ ++ b₁ ++ c₁ = a₂ ++ b₂ ++ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 := List.append_inj (by simpa [List.append_assoc] using h) ha
  exact ⟨h1.1, (List.append_inj h1.2 hb).1, (List.append_inj h1.2 hb).2⟩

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

/-- If `{p, q}` is compatible, `γ` is a 2-way `{p, q}`-border, and `α` is a `{p, q}`-border with
`α.length ≤ γ.length`, then `α` is a 2-way `{γ, flp p q γ}`-border with
`flp γ (flp p q γ) α = flp p q α`. -/
theorem IsTwoWayBorder.of_isAnyBorder_of_le {p q γ α : List A}
    (hc : IsCompatible p q) (hg : IsTwoWayBorder p q γ) (ha : IsAnyBorder p q α)
    (hlen : α.length ≤ γ.length) :
    IsTwoWayBorder γ (flp p q γ) α ∧ flp γ (flp p q γ) α = flp p q α := by
  have hpq : p.length = q.length := hc.length_eq
  have ha_two : IsTwoWayBorder p q α := hc.isTwoWayBorder ha
  obtain ⟨ba₁, ba₂, hba⟩ := isAnyBorder_iff_exists_pickPair.mp ha
  obtain ⟨bg₁, bg₂, hbg⟩ := isAnyBorder_iff_exists_pickPair.mp hg.1
  have hfa := ha_two.flp_isBorder hba; have hfg := hg.flp_isBorder hbg
  have hg_len : γ.length = (flp p q γ).length := (length_flp hpq).symm
  have ha_len : α.length = (flp p q α).length := (length_flp hpq).symm
  have hsuf_g : pickPair γ (flp p q γ) (ba₁ != bg₁) <:+ pickPair p q ba₁ ∧
      pickPair γ (flp p q γ) (!(ba₁ != bg₁)) <:+ pickPair p q (!ba₁) := by
    cases ba₁ <;> cases bg₁ <;> [exact ⟨hbg.1, hfg.1⟩; exact ⟨hfg.1, hbg.1⟩;
      exact ⟨hfg.1, hbg.1⟩; exact ⟨hbg.1, hfg.1⟩]
  have hpre_g : pickPair γ (flp p q γ) (ba₂ != bg₂) <+: pickPair p q ba₂ ∧
      pickPair γ (flp p q γ) (!(ba₂ != bg₂)) <+: pickPair p q (!ba₂) := by
    cases ba₂ <;> cases bg₂ <;> [exact ⟨hbg.2, hfg.2⟩; exact ⟨hfg.2, hbg.2⟩;
      exact ⟨hfg.2, hbg.2⟩; exact ⟨hbg.2, hfg.2⟩]
  refine isTwoWayBorder_and_flp_of_pickPair ha_len
    ⟨isSuffix_of_le hba.1 hsuf_g.1 (by rw [length_pickPair hg_len]; exact hlen),
     isPrefix_of_le hba.2 hpre_g.1 (by rw [length_pickPair hg_len]; exact hlen)⟩
    ⟨isSuffix_of_le hfa.1 hsuf_g.2 (by rw [← ha_len, length_pickPair hg_len]; exact hlen),
     isPrefix_of_le hfa.2 hpre_g.2 (by rw [← ha_len, length_pickPair hg_len]; exact hlen)⟩

/-- Prefix extraction of length `γ.length` from any `t ∈ {p, q}` for a 2-way `{p, q}`-border
`γ`. -/
lemma IsTwoWayBorder.take_inPair {p q γ t : List A} (hpq : p.length = q.length)
    (hg : IsTwoWayBorder p q γ) (ht : InPair p q t) :
    ∃ s : Bool,
      t.take γ.length = cond s (flp p q γ) γ ∧
      (flp p q t).take γ.length = cond (!s) (flp p q γ) γ ∧
      flp p q (t.take γ.length) = (flp p q t).take γ.length := by
  obtain ⟨_, bg, hbg⟩ := isAnyBorder_iff_exists_pickPair.mp hg.1
  obtain ⟨bt, rfl⟩ := inPair_iff_exists_pickPair.mp ht
  have hfg : flp p q γ <+: pickPair p q (!bg) := flp_isPrefix_pickPair hbg.isPrefix
  have hft : flp p q (pickPair p q bt) = pickPair p q (!bt) := by
    rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
      ← length_pickPair hpq (!bt), List.take_length]
  have htk_g : (pickPair p q bg).take γ.length = γ := (List.prefix_iff_eq_take.mp hbg.isPrefix).symm
  have htk_fg : (pickPair p q (!bg)).take γ.length = flp p q γ := by
    have := (List.prefix_iff_eq_take.mp hfg).symm; rwa [length_flp hpq] at this
  have hff := hg.flp_flp hpq
  refine ⟨bt != bg, ?_, ?_, ?_⟩
  · cases bt <;> cases bg <;> simp only [Bool.bne_false, Bool.bne_true,
      Bool.cond_false, Bool.cond_true, pickPair_false, pickPair_true] at htk_g htk_fg ⊢ <;>
      assumption
  · rw [hft]; cases bt <;> cases bg <;> simp only [Bool.bne_false, Bool.bne_true,
      Bool.not_false, Bool.not_true, Bool.cond_false, Bool.cond_true,
      pickPair_false, pickPair_true] at htk_g htk_fg ⊢ <;> assumption
  · rw [hft]; cases bt <;> cases bg <;> simp only [Bool.not_false, Bool.not_true,
      pickPair_false, pickPair_true] at htk_g htk_fg ⊢ <;>
      simp [htk_g, htk_fg, hff]

/-- Suffix extraction of length `α.length` from any `t ∈ {p, q}` for a 2-way `{p, q}`-border
`α`. -/
lemma IsTwoWayBorder.drop_inPair {p q α t : List A} (hpq : p.length = q.length)
    (ha : IsTwoWayBorder p q α) (ht : InPair p q t) :
    ∃ s : Bool,
      t.drop (t.length - α.length) = cond s (flp p q α) α ∧
      (flp p q t).drop ((flp p q t).length - α.length) = cond (!s) (flp p q α) α ∧
      flp p q (t.drop (t.length - α.length)) =
        (flp p q t).drop ((flp p q t).length - α.length) := by
  obtain ⟨ba, _, hba⟩ := isAnyBorder_iff_exists_pickPair.mp ha.1
  obtain ⟨bt, rfl⟩ := inPair_iff_exists_pickPair.mp ht
  have hfa : flp p q α <:+ pickPair p q (!ba) := ha.flp_isSuffix_pickPair hba.isSuffix
  have hft : flp p q (pickPair p q bt) = pickPair p q (!bt) := by
    rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
      ← length_pickPair hpq (!bt), List.take_length]
  have hdr_a : (pickPair p q ba).drop ((pickPair p q ba).length - α.length) = α :=
    (List.suffix_iff_eq_drop.mp hba.isSuffix).symm
  have hdr_fa : (pickPair p q (!ba)).drop ((pickPair p q (!ba)).length - α.length) = flp p q α := by
    have := (List.suffix_iff_eq_drop.mp hfa).symm; rwa [length_flp hpq] at this
  have hff := ha.flp_flp hpq
  refine ⟨bt != ba, ?_, ?_, ?_⟩
  · cases bt <;> cases ba <;> simp only [Bool.bne_false, Bool.bne_true,
      Bool.cond_false, Bool.cond_true, pickPair_false, pickPair_true] at hdr_a hdr_fa ⊢ <;>
      assumption
  · rw [hft]; cases bt <;> cases ba <;> simp only [Bool.bne_false, Bool.bne_true,
      Bool.not_false, Bool.not_true, Bool.cond_false, Bool.cond_true,
      pickPair_false, pickPair_true] at hdr_a hdr_fa ⊢ <;> assumption
  · rw [hft]; cases bt <;> cases ba <;> simp only [Bool.not_false, Bool.not_true,
      pickPair_false, pickPair_true] at hdr_a hdr_fa ⊢ <;>
      simp [hdr_a, hdr_fa, hff]

lemma IsTripartition.flp_append3 {p q α β γ : List A}
    (hpq : p.length = q.length) (htri : IsTripartition p q α β γ) :
    flp p q (α ++ β ++ γ) = flp p q α ++ mflp p q α β γ ++ flp p q γ := by
  obtain ⟨bt₁, hbt₁⟩ := inPair_iff_exists_pickPair.mp htri.1
  rw [hbt₁, flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
    ← length_pickPair hpq (!bt₁), List.take_length, pickPair_eq_pflp_mflp_sflp hpq hbt₁,
    ← flp_def, ← htri.2.2.1.flp_eq_sflp]

/-- Dichotomy for any decomposition `α' ++ β' ++ γ' ∈ {p, q}` matching the component lengths of a
tripartition `(α, β, γ)`. -/
lemma IsTripartition.exists_bool_of_inPair_append3 {p q α β γ α' β' γ' : List A}
    (hpq : p.length = q.length) (htri : IsTripartition p q α β γ)
    (ht' : InPair p q (α' ++ β' ++ γ')) (ha' : α'.length = α.length)
    (hb' : β'.length = β.length) :
    ∃ s : Bool,
      α' = cond s (flp p q α) α ∧
      β' = cond s (mflp p q α β γ) β ∧
      γ' = cond s (flp p q γ) γ ∧
      mflp p q α' β' γ' = cond s β (mflp p q α β γ) ∧
      α' ++ β' ++ γ' =
        cond s (flp p q α ++ mflp p q α β γ ++ flp p q γ) (α ++ β ++ γ) ∧
      flp p q (α' ++ β' ++ γ') =
        cond s (α ++ β ++ γ) (flp p q α ++ mflp p q α β γ ++ flp p q γ) := by
  obtain ⟨bt₁, hbt₁⟩ := inPair_iff_exists_pickPair.mp htri.1
  obtain ⟨bt', hbt'⟩ := inPair_iff_exists_pickPair.mp ht'
  have hflip₁ : pickPair p q (!bt₁) = flp p q α ++ mflp p q α β γ ++ flp p q γ := by
    have hf := pickPair_eq_pflp_mflp_sflp hpq hbt₁
    rwa [← flp_def, ← htri.2.2.1.flp_eq_sflp] at hf
  have hflp_t' : flp p q (α' ++ β' ++ γ') = pickPair p q (!bt') := by
    rw [hbt', flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
      ← length_pickPair hpq (!bt'), List.take_length]
  by_cases hbeq : bt' = bt₁
  · subst hbeq
    obtain ⟨ha_e, hb_e, hg_e⟩ := append3_eq_inj ha' hb' (hbt'.trans hbt₁.symm)
    subst ha_e hb_e hg_e
    exact ⟨false, rfl, rfl, rfl, rfl, rfl, hflp_t'.trans hflip₁⟩
  · have hbt_not : bt' = !bt₁ := by cases bt' <;> cases bt₁ <;> simp at hbeq ⊢
    rw [hbt_not] at hbt' hflp_t'
    obtain ⟨ha_e, hb_e, hg_e⟩ := append3_eq_inj
      (ha'.trans (length_flp hpq).symm) (hb'.trans (length_mflp hpq).symm)
      (hbt'.trans hflip₁)
    subst ha_e hb_e hg_e
    have hm : mflp p q (flp p q α) (mflp p q α β γ) (flp p q γ) = β := htri.mflp_flip hpq
    have hbb : (!(!bt₁)) = bt₁ := by cases bt₁ <;> rfl
    exact ⟨true, rfl, rfl, rfl, hm, rfl, by rw [hflp_t', hbb, ← hbt₁, Bool.cond_true]⟩

lemma wordSlice_of_isSliceAt {Ω w : List A} {b e : ℕ}
    (hs : IsSliceAt Ω w b e) {i j : ℕ} (hj : j ≤ w.length) :
    wordSlice Ω (b + i) (b + j) = wordSlice w i j := by
  rw [← hs.2.2, wordSlice_wordSlice (by have := hs.end_eq; omega)]

lemma slice_parts_of_isSliceAt {Ω x y z : List A} {b lx ly lz L : ℕ}
    (hs : IsSliceAt Ω (x ++ y ++ z) b (b + L))
    (hx : x.length = lx) (hy : y.length = ly) (hz : z.length = lz)
    (hL : lx + ly + lz = L) :
    wordSlice Ω b (b + lx) = x ∧
    wordSlice Ω (b + lx) (b + lx + ly) = y ∧
    wordSlice Ω (b + lx + ly) (b + L) = z := by
  have hwlen : (x ++ y ++ z).length = L := by simp only [List.length_append, hx, hy, hz, hL]
  have hsx := wordSlice_of_isSliceAt hs (i := 0) (j := lx) (by omega)
  have hsy := wordSlice_of_isSliceAt hs (i := lx) (j := lx + ly) (by omega)
  have hsz := wordSlice_of_isSliceAt hs (i := lx + ly) (j := L) (by omega)
  refine ⟨by simpa [List.append_assoc, ← hx, List.take_left] using hsx, ?_, ?_⟩
  · rw [Nat.add_assoc, hsy, List.append_assoc, ← hx, ← hy]
    have h1 := wordSlice_append_left x (y ++ z) 0 y.length
    rw [Nat.add_zero, wordSlice_append_right y z (Nat.le_refl _), wordSlice_zero_left,
      List.take_length] at h1
    exact h1
  · rw [Nat.add_assoc, hsz, ← hwlen, wordSlice_length_right, ← hx, ← hy, ← List.length_append,
      List.drop_left]

lemma isPrefix_of_wordSlice_same_start {Ω u v : List A} {b : ℕ}
    (hu : wordSlice Ω b (b + u.length) = u) (hv : wordSlice Ω b (b + v.length) = v)
    (hlen : u.length ≤ v.length) : u <+: v := by
  have hsp := wordSlice_append_split Ω (Nat.le_add_right b u.length) (Nat.add_le_add_left hlen b)
  rw [hu, hv] at hsp; exact ⟨wordSlice Ω (b + u.length) (b + v.length), hsp⟩

lemma isSuffix_of_wordSlice_same_end {Ω u v : List A} {e : ℕ}
    (hu : wordSlice Ω (e - u.length) e = u) (hv : wordSlice Ω (e - v.length) e = v)
    (hve : v.length ≤ e) (hlen : u.length ≤ v.length) : u <:+ v := by
  have hsp := wordSlice_append_split Ω (i := e - v.length) (k := e - u.length) (j := e)
    (by omega) (Nat.sub_le e u.length)
  rw [hu, hv] at hsp; exact ⟨wordSlice Ω (e - v.length) (e - u.length), hsp⟩

lemma sflp_of_isSuffix_twoWay {p q z u : List A} (hpq : p.length = q.length)
    (hz : IsTwoWayBorder p q z) (hu : u <:+ z) :
    (u <:+ p ∨ u <:+ q) ∧ sflp p q u = (flp p q z).drop (z.length - u.length) ∧
      sflp p q u <:+ flp p q z := by
  obtain ⟨bz, _, hbz⟩ := isAnyBorder_iff_exists_pickPair.mp hz.1
  have hu_bz : u <:+ pickPair p q bz := hu.trans hbz.isSuffix
  have hfz : flp p q z = (pickPair p q (!bz)).drop ((pickPair p q (!bz)).length - z.length) := by
    rw [hz.flp_eq_sflp, sflp_of_isSuffix_pickPair hbz.isSuffix]
  have hsu : sflp p q u = (flp p q z).drop (z.length - u.length) := by
    rw [sflp_of_isSuffix_pickPair hu_bz, hfz, List.drop_drop]; congr 1
    have := length_pickPair hpq (!bz); have := hbz.length_le_left
    have := length_pickPair hpq bz; have := hu.length_le; omega
  exact ⟨by cases bz <;> [exact Or.inl hu_bz; exact Or.inr hu_bz], hsu,
    by rw [hsu]; exact List.drop_suffix _ _⟩

lemma suffix_pair_eq_pickPair {p q x y : List A}
    (hx : x <:+ p ∨ x <:+ q) (hy : y <:+ p ∨ y <:+ q) (hlen : x.length = y.length) :
    ∃ c : Bool, x = pickPair y (sflp p q y) c ∧ sflp p q x = pickPair y (sflp p q y) (!c) := by
  obtain ⟨bx, hbx⟩ : ∃ b : Bool, x <:+ pickPair p q b := by
    rcases hx with h | h <;> [exact ⟨false, h⟩; exact ⟨true, h⟩]
  obtain ⟨by_, hby⟩ : ∃ b : Bool, y <:+ pickPair p q b := by
    rcases hy with h | h <;> [exact ⟨false, h⟩; exact ⟨true, h⟩]
  have hx_eq := List.suffix_iff_eq_drop.mp hbx; have hy_eq := List.suffix_iff_eq_drop.mp hby
  have hsx := sflp_of_isSuffix_pickPair hbx; have hsy := sflp_of_isSuffix_pickPair hby
  refine ⟨bx != by_, ?_, ?_⟩
  · cases bx <;> cases by_ <;>
      simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false, Bool.not_true,
        pickPair_false, pickPair_true] at hx_eq hy_eq hsy ⊢ <;>
      rw [hx_eq, hlen] <;> first | exact hy_eq.symm | exact hsy.symm
  · cases bx <;> cases by_ <;>
      simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false, Bool.not_true,
        pickPair_false, pickPair_true] at hy_eq hsx hsy ⊢ <;>
      rw [hsx, hlen] <;> first | exact hsy.symm | exact hy_eq.symm

end SubBordersAndSlices

section ShiftBounds

variable {A : Type*}

private lemma tripartition_compat_facts {p q α β γ : List A}
    (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ []) :
    p.length = q.length ∧ α.length + β.length + γ.length = p.length ∧
      (mflp p q α β γ).length = β.length ∧ β ≠ mflp p q α β γ := by
  refine ⟨hc.length_eq, ?_, length_mflp hc.length_eq, htri.2.2.2.2.2.resolve_right hbn⟩
  have h := htri.1.length_eq hc.length_eq; simp only [List.length_append] at h; exact h

/-- Positional shift bounds and canonical subword decompositions for the `β`-Flip Lemma. -/
theorem betaFlip_shift_bounds {p q α β γ α₂ β₂ γ₂ Ω : List A} {b₁ b₂ : ℕ}
    (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂))
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (hg₂_len : γ₂.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length) :
    let w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
    let lα := wordSlice Ω b₂ (b₁ + α.length)
    let w₂ := wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)
    b₁ < b₂ ∧ 0 < w.length ∧ w.length < α.length ∧ w.length = b₂ - b₁ ∧
    0 < lα.length ∧ lα.length < α.length ∧ lα.length + w.length = α.length ∧
    α = α.take w.length ++ lα ∧ α₂ = lα ++ w₂ ∧ w₂.length = w.length ∧
    w <:+ α₂ ++ β₂ ++ γ₂ ∧
    γ₂ = wordSlice Ω (b₁ + α.length + β.length + w.length) (b₂ + p.length) := by
  dsimp only
  obtain ⟨hpq, habg_len, hm_len, hb_ne_mflp⟩ := tripartition_compat_facts hc htri hbn
  have hb_lt : b₁ < b₂ := by
    rcases Nat.eq_or_lt_of_le hb₁₂.1 with rfl | hlt
    · exfalso
      have heq := hs₁.eq_of_eq_pos hs₂
      obtain ⟨s₂, ha₂_s, hb₂_s, _, _, _, _⟩ :=
        htri.exists_bool_of_inPair_append3 hpq ht₂_mem ha₂_len hb₂_len
      obtain ⟨ha_eq, hb_eq, _⟩ := append3_eq_inj ha₂_len.symm (hm_len.trans hb₂_len.symm) heq
      cases s₂
      · exact hb_ne_mflp (hb₂_s.symm.trans hb_eq.symm)
      · exact htri.2.2.2.1 (ha_eq.trans ha₂_s)
    · exact hlt
  set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
  set lα := wordSlice Ω b₂ (b₁ + α.length)
  set w₂ := wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)
  have hb₁p : b₁ + α.length + β.length + γ.length = b₁ + p.length := by omega
  have hw_eq_p : w = wordSlice Ω (b₁ + p.length) (b₂ + p.length) := by dsimp [w]; rw [hb₁p]
  have hw_len : w.length = b₂ - b₁ := by
    rw [hw_eq_p, length_wordSlice_of_le Ω hs₂.2.1]; omega
  have hlα_len : lα.length = b₁ + α.length - b₂ :=
    length_wordSlice_of_le Ω (by have := hs₁.2.1; omega)
  have hw₂_len : w₂.length = w.length := by
    rw [length_wordSlice_of_le Ω (by have := hs₂.2.1; omega)]; omega
  obtain ⟨hs₁_a, _, _⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  obtain ⟨hs₂_a, _, hs₂_g⟩ := slice_parts_of_isSliceAt hs₂ ha₂_len hb₂_len hg₂_len habg_len
  have ha_split : α = α.take w.length ++ lα := by
    have hsp := wordSlice_append_split Ω hb₁₂.1 hb₁₂.2.le; rw [hs₁_a] at hsp
    have hpre : wordSlice Ω b₁ b₂ <+: α := ⟨lα, hsp⟩
    have htk : wordSlice Ω b₁ b₂ = α.take w.length := by
      rw [List.prefix_iff_eq_take.mp hpre, length_wordSlice_of_le Ω (by have := hs₁.2.1; omega),
        hw_len]
    rw [← htk, hsp]
  have ha₂_split : α₂ = lα ++ w₂ := by
    have hsp := wordSlice_append_split Ω hb₁₂.2.le (show b₁ + α.length ≤ b₂ + α.length by omega)
    rw [hs₂_a, show b₂ + α.length = b₁ + α.length + w.length by omega] at hsp
    exact hsp.symm
  have hw_suf : w <:+ α₂ ++ β₂ ++ γ₂ := by
    have hsp := wordSlice_append_split Ω (i := b₂) (k := b₁ + p.length) (j := b₂ + p.length)
      (by omega) (by omega)
    rw [hs₂.2.2, ← hw_eq_p] at hsp; exact ⟨_, hsp⟩
  have hg₂_eq : γ₂ = wordSlice Ω (b₁ + α.length + β.length + w.length) (b₂ + p.length) := by
    rw [← hs₂_g]; congr 1; omega
  exact ⟨hb_lt, by omega, by omega, hw_len, by omega, by omega, by omega,
    ha_split, ha₂_split, hw₂_len, hw_suf, hg₂_eq⟩

lemma betaFlip_w2_ne_sflp {p q α β γ α₂ β₂ γ₂ Ω : List A} {b₁ b₂ : ℕ}
    (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂))
    (ha₂_len : α₂.length = α.length) (hb₂_len : β₂.length = β.length)
    (hg₂_len : γ₂.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length) :
    let w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
    wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length) ≠
      sflp p q (wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)) := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  obtain ⟨_, hw_pos, _, _, _, hlα_lt, _, ha_eq, ha₂_eq, hw₂_len, _, _⟩ :=
    betaFlip_shift_bounds hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂
  set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
  set lα := wordSlice Ω b₂ (b₁ + α.length)
  set w₂ := wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)
  obtain ⟨s₂, ha₂_s, _, _, _, _, _⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₂_mem ha₂_len hb₂_len
  have ha₂_two : IsTwoWayBorder p q α₂ := by
    rw [ha₂_s]; cases s₂ <;> [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  have hlα_suf_a : lα <:+ α := ⟨α.take w.length, ha_eq.symm⟩
  have hlα_pre_a2 : lα <+: α₂ := ⟨w₂, ha₂_eq.symm⟩
  have hlα_any : IsAnyBorder p q lα := by
    refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
    · rcases (isAnyBorder_iff_suffix_and_prefix.mp htri.2.1.1).1 with h | h <;>
        [exact Or.inl (hlα_suf_a.trans h); exact Or.inr (hlα_suf_a.trans h)]
    · rcases (isAnyBorder_iff_suffix_and_prefix.mp ha₂_two.1).2 with h | h <;>
        [exact Or.inl (hlα_pre_a2.trans h); exact Or.inr (hlα_pre_a2.trans h)]
  obtain ⟨hlα_two_a, hflp_lα⟩ := htri.2.1.of_isAnyBorder_of_le hc hlα_any hlα_lt.le
  have hw₂_suf_a2 : w₂ <:+ α₂ := ⟨lα, ha₂_eq.symm⟩
  have hsflp_w₂_a : sflp α (flp p q α) w₂ = sflp p q w₂ := by
    have h1 := (sflp_of_isSuffix_twoWay hpq ha₂_two hw₂_suf_a2).2.1
    cases s₂
    · simp only [Bool.cond_false] at ha₂_s; rw [ha₂_s] at hw₂_suf_a2 h1
      rw [sflp_of_isSuffix_left hw₂_suf_a2, length_flp hpq, h1]
    · simp only [Bool.cond_true] at ha₂_s; rw [ha₂_s] at hw₂_suf_a2 h1
      rw [sflp_of_isSuffix_right hw₂_suf_a2, h1, htri.2.1.flp_flp hpq, length_flp hpq]
  intro hw₂_eq
  have hc_a : IsCompatible α (flp p q α) := hc.isCompatible_border htri.2.1.1
  have hw₂_ne : w₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ha₂_in : InPair α (flp p q α) α₂ := by rw [ha₂_s]; cases s₂ <;> simp
  have ha₂_pre : α₂ <+: α ∨ α₂ <+: flp p q α := by
    rcases ha₂_in with rfl | rfl <;> [exact Or.inl List.prefix_rfl; exact Or.inr List.prefix_rfl]
  have hunifix := isUnifix_of_border_right hc_a hw₂_ne hlα_two_a.1
    (x := []) (u := lα) (y := w₂)
    (by simpa [ha₂_eq] using ha₂_in) (Or.inl (by simpa using hlα_suf_a))
    (by rwa [hsflp_w₂_a, ← hw₂_eq, ← ha₂_eq])
  have hlα_flp_eq : flp p q lα = lα := hflp_lα.symm.trans hunifix.flp_eq
  have hfa₂_eq : flp p q α₂ = α₂ := by
    have hsplit : flp p q α₂ = pflp α₂ (flp p q α₂) lα ++ mflp α₂ (flp p q α₂) lα [] w₂ ++
        sflp α₂ (flp p q α₂) w₂ := by
      have h0 : lα ++ [] ++ w₂ = pickPair α₂ (flp p q α₂) false := by simp [ha₂_eq]
      exact pickPair_eq_pflp_mflp_sflp (length_flp hpq).symm h0
    have hp_lα : pflp α₂ (flp p q α₂) lα = lα := by
      rw [pflp_of_isPrefix_left hlα_pre_a2]
      obtain ⟨ba₂, hba₂⟩ : ∃ b : Bool, α₂ <+: pickPair p q b := by
        rcases (isAnyBorder_iff_suffix_and_prefix.mp ha₂_two.1).2 with h | h <;>
          [exact ⟨false, h⟩; exact ⟨true, h⟩]
      have hflα_pre : flp p q lα <+: flp p q α₂ :=
        isPrefix_of_le (flp_isPrefix_pickPair (hlα_pre_a2.trans hba₂))
          (flp_isPrefix_pickPair hba₂)
          (by rw [length_flp hpq, length_flp hpq]; exact hlα_pre_a2.length_le)
      rw [List.prefix_iff_eq_take.mp hflα_pre, length_flp hpq] at hlα_flp_eq
      exact hlα_flp_eq
    have hs_w₂ : sflp α₂ (flp p q α₂) w₂ = w₂ := by
      rw [sflp_of_isSuffix_left hw₂_suf_a2, length_flp hpq,
        ← (sflp_of_isSuffix_twoWay hpq ha₂_two hw₂_suf_a2).2.1, ← hw₂_eq]
    rw [hp_lα, mflp_nil_mid, List.append_nil, hs_w₂, ← ha₂_eq] at hsplit; exact hsplit
  apply htri.2.2.2.1; rw [ha₂_s] at hfa₂_eq
  cases s₂
  · exact hfa₂_eq.symm
  · simp only [Bool.cond_true] at hfa₂_eq; rwa [htri.2.1.flp_flp hpq] at hfa₂_eq

end ShiftBounds

section PeriodParityHelpers

variable {A : Type*}

lemma twoPeriodAlt_ne_params {a a' b b' z z' : List A}
    (ha_ne : a ≠ []) (hz_len : z.length = z'.length) (hz_ne : z ≠ z')
    (hz : TwoPeriodAlt a b z) (hz' : TwoPeriodAlt a' b' z') :
    ¬ (a = a' ∧ b = b') := by
  rintro ⟨rfl, rfl⟩; exact hz_ne (hz.eq_of_length_eq hz' ha_ne hz_len)

lemma fourPeriodSwapSymm_ne_params {a a' b b' z z' : List A}
    (ha_ne : a ≠ []) (hz_len : z.length = z'.length) (hz_ne : z ≠ z')
    (hfz : FourPeriodSwapSymm a a' b b' z z') :
    ¬ (a = a' ∧ b = b') := by
  rintro ⟨rfl, rfl⟩; rcases hfz with ⟨s, e, hz, hz'⟩
  have h1 := (fourPeriodAny_eq_params_iff a b false e z).mpr
    ((fourPeriodAny_eq_params_iff a b s e z).mp hz)
  have h2 := (fourPeriodAny_eq_params_iff a b false e z').mpr
    ((fourPeriodAny_eq_params_iff a b (!s) e z').mp hz')
  exact hz_ne (h1.eq_of_same_start_length_eq rfl rfl ha_ne h2 hz_len)

lemma fourPeriodAny_startFlip_eq_of_isPrefix {a a' b b' u v : List A}
    {su eu sv ev : Bool} (ha : a.length = a'.length) (hb : b.length = b'.length)
    (hne : ¬ (a = a' ∧ b = b'))
    (hu : FourPeriodAny a a' b b' su eu u) (hv : FourPeriodAny a a' b b' sv ev v)
    (hpre : u <+: v) (hlong : 2 * a.length + b.length ≤ u.length) :
    su = sv := by
  have hv_long : 2 * a.length + b.length ≤ v.length := hlong.trans hpre.length_le
  have htu : u.take (a.length + b.length) = cond su (a' ++ b) (a ++ b') := by
    simpa using hu.take_of_mul ha hb (m := 1) (by omega)
  have htv : v.take (a.length + b.length) = cond sv (a' ++ b) (a ++ b') := by
    simpa using hv.take_of_mul ha hb (m := 1) (by omega)
  have htk : u.take (a.length + b.length) = v.take (a.length + b.length) := by
    have h1 := congrArg (List.take (a.length + b.length)) (List.prefix_iff_eq_take.mp hpre)
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h1
  rw [htu, htv] at htk
  cases su <;> cases sv <;> simp only [Bool.cond_false, Bool.cond_true] at htk
  · rfl
  · obtain ⟨rfl, hb_eq⟩ := List.append_inj htk ha; exact (hne ⟨rfl, hb_eq.symm⟩).elim
  · obtain ⟨ha_eq, hb_eq⟩ := List.append_inj htk ha.symm; exact (hne ⟨ha_eq.symm, hb_eq⟩).elim
  · rfl

lemma fourPeriodAny_end_xor_eq_of_isSuffix {a a' b b' u v : List A}
    {su eu sv ev : Bool} (ha : a.length = a'.length) (hb : b.length = b'.length)
    (hne : ¬ (a = a' ∧ b = b'))
    (hu : FourPeriodAny a a' b b' su eu u) (hv : FourPeriodAny a a' b b' sv ev v)
    (hsuf : u <:+ v) (hlong : 2 * a.length + b.length ≤ u.length) :
    (su ^^ eu) = (sv ^^ ev) := by
  have hv_long : 2 * a.length + b.length ≤ v.length := hlong.trans hsuf.length_le
  have hdu : u.drop (u.length - (a.length + b.length)) =
      cond (su ^^ eu) (b' ++ a') (b ++ a) := by
    have hd := hu.drop_of_mul ha hb (m := 1) (by omega)
    cases h1 : (su ^^ eu) <;> simpa [h1] using hd
  have hdv : v.drop (v.length - (a.length + b.length)) =
      cond (sv ^^ ev) (b' ++ a') (b ++ a) := by
    have hd := hv.drop_of_mul ha hb (m := 1) (by omega)
    cases h2 : (sv ^^ ev) <;> simpa [h2] using hd
  have hdr : u.drop (u.length - (a.length + b.length)) =
      v.drop (v.length - (a.length + b.length)) := by
    have h2 := List.suffix_iff_eq_drop.mp
      ((List.drop_suffix (u.length - (a.length + b.length)) u).trans hsuf)
    rwa [List.length_drop, show u.length - (u.length - (a.length + b.length)) =
      a.length + b.length by omega] at h2
  rw [hdu, hdv] at hdr
  cases h1 : (su ^^ eu) <;> cases h2 : (sv ^^ ev) <;>
    simp only [h1, h2, Bool.cond_false, Bool.cond_true] at hdr
  · rfl
  · obtain ⟨rfl, ha_eq⟩ := List.append_inj hdr hb; exact (hne ⟨ha_eq, rfl⟩).elim
  · obtain ⟨hb_eq, ha_eq⟩ := List.append_inj hdr hb.symm; exact (hne ⟨ha_eq.symm, hb_eq.symm⟩).elim
  · rfl

lemma decide_sub_odd_eq_xor {m n : ℕ} (hmn : m ≤ n) :
    decide ((n - m) % 2 = 1) = (decide (m % 2 = 1) ^^ decide (n % 2 = 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [Nat.add_sub_cancel_left]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hm, hk]

lemma decide_pred_odd_eq_not {m : ℕ} (hm : 1 ≤ m) :
    decide ((m - 1) % 2 = 1) = !(decide (m % 2 = 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]

lemma FourPeriodAny.block_at {a a' b b' w : List A} {s e : Bool}
    (ha : a.length = a'.length) (hb : b.length = b'.length) (h : FourPeriodAny a a' b b' s e w)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm : m * (a.length + b.length) ≤ w.length - a.length) :
    (w.take (m * (a.length + b.length))).drop ((m - 1) * (a.length + b.length)) =
      cond (s ^^ decide ((m - 1) % 2 = 1)) (a' ++ b) (a ++ b') := by
  rw [h.take_of_mul ha hb hm]
  cases s
  · simp only [Bool.cond_false, Bool.false_xor]
    have h1 := altWordPow_drop_last_block (u := a ++ b') (v := a' ++ b)
      (by simp only [List.length_append, ha, hb]) hm_pos
    rwa [show (a ++ b').length = a.length + b.length by simp [hb]] at h1
  · simp only [Bool.cond_true, Bool.true_xor]
    have h1 := altWordPow_drop_last_block (u := a' ++ b) (v := a ++ b')
      (by simp only [List.length_append, ha, hb]) hm_pos
    rw [show (a' ++ b).length = a.length + b.length by simp [ha]] at h1
    rw [h1]; cases decide ((m - 1) % 2 = 1) <;> rfl

end PeriodParityHelpers

section AlignedSuffixContradiction

variable {A : Type*}

lemma betaFlip_false_of_u1_ne_sflp {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω : List A} {b₁ b₂ : ℕ}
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
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length)
    (hlα_lt_g : (wordSlice Ω b₂ (b₁ + α.length)).length < γ.length)
    (hg_le_a : γ.length ≤ α.length)
    (hu₁_ne : List.take (γ.length - (wordSlice Ω b₂ (b₁ + α.length)).length)
      (wordSlice Ω (b₁ + α.length)
        (b₁ + α.length +
          (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)) ≠
      sflp p q (List.take (γ.length - (wordSlice Ω b₂ (b₁ + α.length)).length)
        (wordSlice Ω (b₁ + α.length)
          (b₁ + α.length +
            (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)))) :
    False := by
  obtain ⟨hpq, habg_len, hm_len, hb_ne_mflp⟩ := tripartition_compat_facts hc htri hbn
  obtain ⟨_, _, _, hw_sub, _, _, hlα_add, _, ha₂_eq, hw₂_len, hw_suf, _⟩ :=
    betaFlip_shift_bounds hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂
  set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
  set lα := wordSlice Ω b₂ (b₁ + α.length)
  set w₂ := wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)
  set u₁ := w₂.take (γ.length - lα.length)
  set u₄ := w.drop (α.length - γ.length)
  have hu₁_len : u₁.length = γ.length - lα.length := List.length_take_of_le (by omega)
  have hu₄_len : u₄.length = u₁.length := by rw [List.length_drop, hu₁_len]; omega
  obtain ⟨s₂, _, _, hg₂_s, _, ht₂_eq_s, _⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₂_mem ha₂_len hb₂_len
  obtain ⟨s₃, _, hb₃_s, _, hm₃_s, ht₃_eq_s, hft₃_s⟩ :=
    htri.exists_bool_of_inPair_append3 hpq ht₃_mem ha₃_len hb₃_len
  obtain ⟨_, hs₁_mb, hs₁_g⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  obtain ⟨hs₃_a, hs₃_b, _⟩ := slice_parts_of_isSliceAt hs₃ ha₃_len hb₃_len hg₃_len habg_len
  obtain ⟨sg₁, hg_t₁, hfg_t₁, _⟩ := htri.2.2.1.take_inPair hpq htri.1
  have hflp_t₁_eq := htri.flp_append3 hpq
  have hg_pre_a₃ : γ <+: α₃ :=
    isPrefix_of_wordSlice_same_start
      (by rw [show b₁ + α.length + β.length + γ.length = b₁ + p.length by omega]; exact hs₁_g)
      (by rw [ha₃_len]; exact hs₃_a) (by rw [ha₃_len]; exact hg_le_a)
  have ht₃_take_g : (α₃ ++ β₃ ++ γ₃).take γ.length = γ := by
    rw [List.append_assoc, List.take_append_of_le_length (by rw [ha₃_len]; exact hg_le_a)]
    exact (List.prefix_iff_eq_take.mp hg_pre_a₃).symm
  have hsg₁_eq : sg₁ = s₃ := by
    have htk : (α₃ ++ β₃ ++ γ₃).take γ.length = cond (sg₁ ^^ s₃) (flp p q γ) γ := by
      rw [ht₃_eq_s]; cases s₃
      · simpa using hg_t₁
      · rw [Bool.cond_true, ← hflp_t₁_eq, hfg_t₁]; cases sg₁ <;> rfl
    rw [ht₃_take_g] at htk
    cases sg₁ <;> cases s₃
    · rfl
    · exact absurd htk htri.2.2.2.2.1
    · exact absurd htk htri.2.2.2.2.1
    · rfl
  subst sg₁
  set gpre₂ := (α₂ ++ β₂ ++ γ₂).take γ.length
  have hgpre₂_eq : gpre₂ = cond (s₃ ^^ s₂) (flp p q γ) γ := by
    dsimp only [gpre₂]; rw [ht₂_eq_s]; cases s₂
    · simpa using hg_t₁
    · rw [Bool.cond_true, ← hflp_t₁_eq, hfg_t₁]; cases s₃ <;> rfl
  have hgpre₂_split : gpre₂ = lα ++ u₁ := by
    dsimp only [gpre₂, u₁]
    rw [List.append_assoc, List.take_append_of_le_length (by rw [ha₂_len]; exact hg_le_a),
      ha₂_eq, show γ.length = lα.length + (γ.length - lα.length) by omega,
      List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hu₁_suf_gpre₂ : u₁ <:+ gpre₂ := ⟨lα, hgpre₂_split.symm⟩
  have hu₄_suf_t₂ : u₄ <:+ α₂ ++ β₂ ++ γ₂ := (List.drop_suffix _ w).trans hw_suf
  have hu₄_suf_g₂ : u₄ <:+ γ₂ :=
    isSuffix_of_le hu₄_suf_t₂ ⟨α₂ ++ β₂, rfl⟩ (by rw [hg₂_len, hu₄_len, hu₁_len]; omega)
  have hg₂_two : IsTwoWayBorder p q γ₂ := by
    rw [hg₂_s]; cases s₂ <;> [exact htri.2.2.1; exact htri.2.2.1.flp_isTwoWayBorder hpq]
  have hu₁₄_rel : (s₃ = false → u₁ = u₄) ∧ (s₃ = true → u₁ = sflp p q u₄) := by
    refine ⟨fun hs₃0 ↦ ?_, fun hs₃1 ↦ ?_⟩
    · subst hs₃0; simp only [Bool.false_xor] at hgpre₂_eq
      rw [hgpre₂_eq, ← hg₂_s] at hu₁_suf_gpre₂
      exact eq_of_isSuffix_len hu₁_suf_gpre₂ hu₄_suf_g₂ hu₄_len.symm
    · subst hs₃1
      have hgpre₂_flp : gpre₂ = flp p q γ₂ := by
        rw [hgpre₂_eq, hg₂_s]; cases s₂ <;> simp [htri.2.2.1.flp_flp hpq]
      rw [hgpre₂_flp] at hu₁_suf_gpre₂
      exact eq_of_isSuffix_len hu₁_suf_gpre₂ (sflp_of_isSuffix_twoWay hpq hg₂_two hu₄_suf_g₂).2.2
        (hu₄_len.symm.trans (length_sflp hpq).symm)
  have hu₁_slice : wordSlice Ω (b₁ + α.length) (b₁ + α.length + u₁.length) = u₁ := by
    have hsp := wordSlice_append_split Ω (i := b₁ + α.length) (k := b₁ + α.length + u₁.length)
      (j := b₁ + α.length + w.length) (Nat.le_add_right _ _) (by omega)
    have htk := congrArg (List.take u₁.length) hsp
    rw [List.take_left' (by rw [length_wordSlice_of_le Ω (by have := hs₂.2.1; omega)]; omega)]
      at htk
    rw [htk, hu₁_len]
  set pos₃ := b₁ + α.length + β.length + α.length
  have hpos₃_def : pos₃ = b₁ + α.length + β.length + α.length := rfl
  have hb₂_end : b₂ + p.length = pos₃ + u₁.length := by omega
  have hu₄_slice : wordSlice Ω pos₃ (pos₃ + u₁.length) = u₄ := by
    have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length + γ.length)
      (k := pos₃) (j := b₂ + p.length) (by omega) (by omega)
    have hdr := congrArg (List.drop (α.length - γ.length)) hsp
    rw [List.drop_left' (by rw [length_wordSlice_of_le Ω (by have := hs₂.2.1; omega)]; omega)]
      at hdr
    rw [← hb₂_end]; exact hdr
  have ht₂_len : (α₂ ++ β₂ ++ γ₂).length = p.length := ht₂_mem.length_eq hpq
  have ht₃_len : (α₃ ++ β₃ ++ γ₃).length = p.length := ht₃_mem.length_eq hpq
  have hco := hc.inPair_coflip (isPre₁ := true) (isPre₂ := true)
    ht₂_mem (by rwa [ht₂_len]) ht₃_mem (by rwa [ht₃_len])
  rw [wordsCoflipAt_def] at hco; simp only [↓reduceIte, ← flp_def, ht₂_len, ht₃_len] at hco
  have hft₂_u₄ : wordSlice (flp p q (α₂ ++ β₂ ++ γ₂)) (pos₃ - b₂) (pos₃ + u₁.length - b₂) =
      sflp p q u₄ := by
    have hs := (sflp_of_isSuffix_twoWay hpq (hc.isTwoWayBorder (inPair_isAnyBorder ht₂_mem))
      hu₄_suf_t₂).2.1
    rw [ht₂_len] at hs
    rw [show pos₃ + u₁.length - b₂ = (flp p q (α₂ ++ β₂ ++ γ₂)).length by
      rw [length_flp hpq, ht₂_len]; omega, wordSlice_length_right,
      show pos₃ - b₂ = p.length - u₄.length by omega, hs]
  have hft₃_mb₃ : wordSlice (flp p q (α₃ ++ β₃ ++ γ₃)) α.length (α.length + β.length) =
      mflp p q α₃ β₃ γ₃ := by
    rw [hft₃_s, hm₃_s]; cases s₃ <;> simp only [Bool.cond_false, Bool.cond_true]
    · rw [wordSlice_append_right _ _ (by simp [length_flp hpq, hm_len])]
      have h1 := wordSlice_append_left (flp p q α) (mflp p q α β γ) 0 β.length
      rw [length_flp hpq, Nat.add_zero, wordSlice_zero_left] at h1
      rw [h1, ← hm_len, List.take_length]
    · rw [wordSlice_append_right _ _ (by simp)]
      have h1 := wordSlice_append_left α β 0 β.length
      rwa [Nat.add_zero, wordSlice_zero_left, List.take_length] at h1
  rcases le_or_gt u₁.length β.length with hle | hgt
  · have hu₁_pre_mb : u₁ <+: mflp p q α β γ :=
      isPrefix_of_wordSlice_same_start hu₁_slice (by rwa [← hm_len] at hs₁_mb)
        (by rwa [hm_len])
    have hu₄_pre_b₃ : u₄ <+: β₃ :=
      isPrefix_of_wordSlice_same_start (by rw [hu₄_len]; exact hu₄_slice)
        (by rw [hb₃_len]; exact hs₃_b) (by omega)
    have hco_sub := hco.eq_on_subinterval (b := pos₃) (e := pos₃ + u₁.length)
      ⟨by omega, by omega⟩ (Nat.le_add_right _ _) ⟨by omega, by omega⟩
    rw [hft₂_u₄] at hco_sub
    have hsu₄_pre_mb₃ : sflp p q u₄ <+: mflp p q α₃ β₃ γ₃ := by
      have hsub3 : wordSlice (flp p q (α₃ ++ β₃ ++ γ₃)) (pos₃ - (b₁ + α.length + β.length))
          (pos₃ + u₁.length - (b₁ + α.length + β.length)) =
          (mflp p q α₃ β₃ γ₃).take u₁.length := by
        rw [show pos₃ - (b₁ + α.length + β.length) = α.length by omega,
          show pos₃ + u₁.length - (b₁ + α.length + β.length) = α.length + u₁.length by omega,
          ← wordSlice_zero_left, ← hft₃_mb₃,
          wordSlice_wordSlice (show α.length + u₁.length ≤ α.length + β.length by omega),
          Nat.add_zero]
      rw [hsub3] at hco_sub
      exact ⟨(mflp p q α₃ β₃ γ₃).drop u₁.length, by rw [hco_sub, List.take_append_drop]⟩
    cases s₃
    · rw [hm₃_s, Bool.cond_false, ← hu₁₄_rel.1 rfl] at hsu₄_pre_mb₃
      exact hu₁_ne (eq_of_isPrefix_len hu₁_pre_mb hsu₄_pre_mb₃ (length_sflp hpq).symm)
    · have hu₁_eq_su₄ := hu₁₄_rel.2 rfl
      have hsu₁_eq_u₄ : sflp p q u₁ = u₄ := by
        rw [hu₁_eq_su₄]
        exact sflp_sflp hpq (sflp_of_isSuffix_twoWay hpq hg₂_two hu₄_suf_g₂).1
      rw [hb₃_s, Bool.cond_true, ← hsu₁_eq_u₄] at hu₄_pre_b₃
      exact hu₁_ne (eq_of_isPrefix_len hu₁_pre_mb hu₄_pre_b₃ (length_sflp hpq).symm)
  · have hmb_pre_u₁ : mflp p q α β γ <+: u₁ :=
      isPrefix_of_wordSlice_same_start (by rwa [← hm_len] at hs₁_mb) hu₁_slice
        (by rw [hm_len]; exact hgt.le)
    have hb₃_pre_u₄ : β₃ <+: u₄ :=
      isPrefix_of_wordSlice_same_start (by rw [hb₃_len]; exact hs₃_b)
        (by rw [hu₄_len]; exact hu₄_slice) (by omega)
    have hco_sub := hco.eq_on_subinterval (b := pos₃) (e := pos₃ + β.length)
      ⟨by omega, by omega⟩ (Nat.le_add_right _ _) ⟨by omega, by omega⟩
    have hmb₃_pre_su₄ : mflp p q α₃ β₃ γ₃ <+: sflp p q u₄ := by
      rw [show pos₃ - (b₁ + α.length + β.length) = α.length by omega,
        show pos₃ + β.length - (b₁ + α.length + β.length) = α.length + β.length by omega,
        hft₃_mb₃] at hco_sub
      have hsub2 : wordSlice (flp p q (α₂ ++ β₂ ++ γ₂)) (pos₃ - b₂) (pos₃ + β.length - b₂) =
          (sflp p q u₄).take β.length := by
        rw [← wordSlice_zero_left, ← hft₂_u₄,
          wordSlice_wordSlice (show (pos₃ - b₂) + β.length ≤ pos₃ + u₁.length - b₂ by omega),
          Nat.add_zero]
        congr 1; omega
      rw [hsub2] at hco_sub
      exact ⟨(sflp p q u₄).drop β.length, by rw [← hco_sub, List.take_append_drop]⟩
    cases s₃
    · rw [hb₃_s, Bool.cond_false, ← hu₁₄_rel.1 rfl] at hb₃_pre_u₄
      exact hb_ne_mflp (eq_of_isPrefix_len hb₃_pre_u₄ hmb_pre_u₁ hm_len.symm)
    · rw [hm₃_s, Bool.cond_true, ← hu₁₄_rel.2 rfl] at hmb₃_pre_su₄
      exact hb_ne_mflp (eq_of_isPrefix_len hmb₃_pre_su₄ hmb_pre_u₁ hm_len.symm)

end AlignedSuffixContradiction

section Step1

variable {A : Type*}

private lemma step1_case1_sub {p q α β γ α₂ Ω a₀ b₀ a₀' b₀' : List A}
    {b₁ b₂ : ℕ} (hpq : p.length = q.length) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (ha₀_len : a₀.length = a₀'.length) (hb₀_len : b₀.length = b₀'.length)
    (ha₀_ne : a₀ ≠ []) (ha₀'_ne : a₀' ≠ []) (hne_ab : ¬ (a₀ = a₀' ∧ b₀ = b₀'))
    (hw_len_lt : (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length <
      α.length)
    (hw_pos : 0 < (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)
    (ha₂_eq : α₂ = wordSlice Ω b₂ (b₁ + α.length) ++
      wordSlice Ω (b₁ + α.length) (b₁ + α.length +
        (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length))
    (hw₂_len : (wordSlice Ω (b₁ + α.length) (b₁ + α.length +
        (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)).length =
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)
    (ha_lt_g : α.length < γ.length) (ht₂_same : α₂ = α)
    (hdvd_w : a₀.length + b₀.length ∣
      (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)
    (ha_alt : TwoPeriodAlt a₀ b₀ α) (hfa_alt : TwoPeriodAlt a₀' b₀' (flp p q α))
    (hg_pair : (TwoPeriodAlt a₀ b₀ γ ∧ TwoPeriodAlt a₀' b₀' (flp p q γ)) ∨
      (TwoPeriodAlt a₀ b₀ (flp p q γ) ∧ TwoPeriodAlt a₀' b₀' γ)) :
    False := by
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  have hb_ne_mflp : β ≠ mflp p q α β γ := htri.2.2.2.2.2.resolve_right hbn
  set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
  set w₂ := wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)
  obtain ⟨kw, hkw_eq⟩ := hdvd_w; rw [Nat.mul_comm] at hkw_eq
  have hkw_pos : 1 ≤ kw := by rcases eq_or_ne kw 0 with rfl | _ <;> [omega; omega]
  obtain ⟨ka, hka_eq⟩ := ha_alt.length_eq
  have ha₀_pos : 0 < a₀.length := List.length_pos_of_ne_nil ha₀_ne
  have hkw_le_ka : kw ≤ ka := by
    have hlt : kw * (a₀.length + b₀.length) < (ka + 1) * (a₀.length + b₀.length) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  have hw₂_pow : w₂ = wordPow (b₀ ++ a₀) kw := by
    have hsuf : w₂ <:+ α := ⟨wordSlice Ω b₂ (b₁ + α.length), ha₂_eq.symm.trans ht₂_same⟩
    rw [List.suffix_iff_eq_drop.mp hsuf, hw₂_len, hkw_eq]
    exact ha_alt.drop_of_mul (by
      have := Nat.mul_le_mul_right (a₀.length + b₀.length) hkw_le_ka; omega)
  have hba_pre_w₂ : b₀ ++ a₀ <+: w₂ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkw_pos
    rw [hw₂_pow, Nat.add_comm 1 m, wordPow_succ_left]; exact List.prefix_append _ _
  obtain ⟨sg₁, hg_t₁, hfg_t₁, _⟩ := htri.2.2.1.take_inPair hpq htri.1
  have hflp_t₁ := htri.flp_append3 hpq
  have ht₁_len : (α ++ β ++ γ).length = p.length := by simp only [List.length_append, habg_len]
  have hft₁_len : (flp p q (α ++ β ++ γ)).length = p.length := by rw [length_flp hpq, ht₁_len]
  have hg_pre_both : b₀ ++ a₀ <+: β ++ γ ∧ b₀' ++ a₀' <+: mflp p q α β γ ++ flp p q γ := by
    have ha_pre_t₁ : α <+: (α ++ β ++ γ).take γ.length :=
      isPrefix_of_le ⟨β ++ γ, by simp [List.append_assoc]⟩ (List.take_prefix _ _)
        (by rw [List.length_take_of_le (by omega)]; exact ha_lt_g.le)
    have hg_align : TwoPeriodAlt a₀ b₀ ((α ++ β ++ γ).take γ.length) ∧
        TwoPeriodAlt a₀' b₀' ((flp p q (α ++ β ++ γ)).take γ.length) := by
      rcases hg_pair with ⟨hg₀, hfg₀⟩ | ⟨hfg₀, hg₀⟩
      · cases sg₁
        · rw [hg_t₁, hfg_t₁]; exact ⟨hg₀, hfg₀⟩
        · exfalso; simp only [Bool.cond_true] at hg_t₁; rw [hg_t₁] at ha_pre_t₁
          have hfa_pre := (hfa_alt.isPrefix_of_length_le hfg₀ ha₀'_ne
            (by rw [length_flp hpq, length_flp hpq]; exact ha_lt_g.le)).1
          exact htri.2.2.2.1 (eq_of_isPrefix_len ha_pre_t₁ hfa_pre (length_flp hpq).symm)
      · cases sg₁
        · exfalso; simp only [Bool.cond_false] at hg_t₁; rw [hg_t₁] at ha_pre_t₁
          have hfa_pre := (hfa_alt.isPrefix_of_length_le hg₀ ha₀'_ne
            (by rw [length_flp hpq]; exact ha_lt_g.le)).1
          exact htri.2.2.2.1 (eq_of_isPrefix_len ha_pre_t₁ hfa_pre (length_flp hpq).symm)
        · rw [hg_t₁, hfg_t₁]; exact ⟨hfg₀, hg₀⟩
    have htk1_len : ((α ++ β ++ γ).take γ.length).length = γ.length :=
      List.length_take_of_le (by omega)
    have htk2_len : ((flp p q (α ++ β ++ γ)).take γ.length).length = γ.length :=
      List.length_take_of_le (by omega)
    obtain ⟨_, d₁, hd₁_eq, hd₁_len⟩ := ha_alt.isPrefix_of_length_le hg_align.1 ha₀_ne
      (by rw [htk1_len]; exact ha_lt_g.le)
    obtain ⟨_, d₂, hd₂_eq, hd₂_len⟩ := hfa_alt.isPrefix_of_length_le hg_align.2 ha₀'_ne
      (by rw [htk2_len, length_flp hpq]; exact ha_lt_g.le)
    have hd₁_pos : 1 ≤ d₁ := by
      rw [htk1_len] at hd₁_len; rcases eq_or_ne d₁ 0 with rfl | _ <;> [omega; omega]
    have hd₂_pos : 1 ≤ d₂ := by
      rw [htk2_len, length_flp hpq] at hd₂_len
      rcases eq_or_ne d₂ 0 with rfl | _ <;> [omega; omega]
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le hd₁_pos
    obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le hd₂_pos
    have hp1 : α ++ (b₀ ++ a₀) <+: α ++ (β ++ γ) := by
      refine (?_ : α ++ (b₀ ++ a₀) <+: (α ++ β ++ γ).take γ.length).trans
        (by simpa [List.append_assoc] using List.take_prefix γ.length (α ++ β ++ γ))
      rw [hd₁_eq, Nat.add_comm 1 m₁, wordPow_succ_left, ← List.append_assoc α (b₀ ++ a₀)]
      exact List.prefix_append _ _
    have hp2 : flp p q α ++ (b₀' ++ a₀') <+: flp p q α ++ (mflp p q α β γ ++ flp p q γ) := by
      refine (?_ : flp p q α ++ (b₀' ++ a₀') <+: (flp p q (α ++ β ++ γ)).take γ.length).trans
        (by rw [hflp_t₁, List.append_assoc]; exact List.take_prefix _ _)
      rw [hd₂_eq, Nat.add_comm 1 m₂, wordPow_succ_left,
        ← List.append_assoc (flp p q α) (b₀' ++ a₀')]
      exact List.prefix_append _ _
    exact ⟨(List.prefix_append_right_inj α).mp hp1,
      (List.prefix_append_right_inj (flp p q α)).mp hp2⟩
  obtain ⟨_, hs₁_mb, _⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  have hw₂_slice : wordSlice Ω (b₁ + α.length) (b₁ + α.length + w₂.length) = w₂ := by
    rw [hw₂_len]
  rcases le_or_gt (b₀ ++ a₀).length β.length with hle | hgt
  · have hmb_w₂ : wordSlice Ω (b₁ + α.length) (b₁ + α.length + (b₀ ++ a₀).length) = b₀ ++ a₀ := by
      have htk := congrArg (List.take (b₀ ++ a₀).length)
        (wordSlice_append_split Ω (i := b₁ + α.length)
          (k := b₁ + α.length + (b₀ ++ a₀).length) (j := b₁ + α.length + w₂.length)
          (Nat.le_add_right _ _) (by have := hba_pre_w₂.length_le; omega))
      rwa [hw₂_slice, List.take_left' (by
        have := hba_pre_w₂.length_le
        rw [length_wordSlice_of_le Ω (by have := hs₁.2.1; omega)]; omega),
        ← List.prefix_iff_eq_take.mp hba_pre_w₂] at htk
    have hba_mb : b₀ ++ a₀ <+: mflp p q α β γ :=
      isPrefix_of_wordSlice_same_start hmb_w₂ (by rwa [← hm_len] at hs₁_mb) (by rwa [hm_len])
    have hba'_mb : b₀' ++ a₀' <+: mflp p q α β γ :=
      isPrefix_of_le hg_pre_both.2 (List.prefix_append _ _)
        (by simp only [List.length_append] at hle ⊢; omega)
    have heq_ba := eq_of_isPrefix_len hba_mb hba'_mb (by simp [ha₀_len, hb₀_len])
    obtain ⟨hb_eq, ha_eq⟩ := List.append_inj heq_ba hb₀_len
    exact hne_ab ⟨ha_eq, hb_eq⟩
  · have hmb_pre_w₂ : mflp p q α β γ <+: w₂ :=
      isPrefix_of_wordSlice_same_start (by rwa [← hm_len] at hs₁_mb) hw₂_slice
        (by have := hba_pre_w₂.length_le; omega)
    have hmb_pre_ba : mflp p q α β γ <+: b₀ ++ a₀ :=
      isPrefix_of_le hmb_pre_w₂ hba_pre_w₂ (by rw [hm_len]; exact hgt.le)
    have hb_pre_ba : β <+: b₀ ++ a₀ :=
      isPrefix_of_le (List.prefix_append β γ) hg_pre_both.1 hgt.le
    exact hb_ne_mflp (eq_of_isPrefix_len hb_pre_ba hmb_pre_ba hm_len.symm)

/-- Step 1 of the `β`-Flip Lemma: under the `β`-Flip Lemma hypotheses, `γ.length < α.length`. -/
theorem betaFlip_step1 {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω : List A} {b₁ b₂ : ℕ}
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
    γ.length < α.length := by
  by_contra h_not_lt
  have ha_le_g : α.length ≤ γ.length := Nat.le_of_not_lt h_not_lt
  obtain ⟨hpq, habg_len, hm_len, hb_ne_mflp⟩ := tripartition_compat_facts hc htri hbn
  obtain ⟨_, hw_pos, hw_lt_a, _, _, hlα_lt_a, hlα_add, _, ha₂_eq, hw₂_len, _, hg₂_slice⟩ :=
    betaFlip_shift_bounds hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂
  rcases Nat.eq_or_lt_of_le ha_le_g with ha_eq_g | ha_lt_g
  · have hw₂_ne := betaFlip_w2_ne_sflp hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂
    dsimp only at hw₂_ne
    have htake_all : List.take (γ.length - (wordSlice Ω b₂ (b₁ + α.length)).length)
        (wordSlice Ω (b₁ + α.length)
          (b₁ + α.length +
            (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length)) =
        wordSlice Ω (b₁ + α.length) (b₁ + α.length +
          (wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)).length) :=
      List.take_of_length_le (by omega)
    exact betaFlip_false_of_u1_ne_sflp hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len
      ht₃_mem ha₃_len hb₃_len hg₃_len hs₁ hs₂ hs₃ hb₁₂ (ha_eq_g ▸ hlα_lt_a) ha_eq_g.symm.le
      (by rwa [htake_all])
  · set w := wordSlice Ω (b₁ + α.length + β.length + γ.length) (b₂ + p.length)
    set w₂ := wordSlice Ω (b₁ + α.length) (b₁ + α.length + w.length)
    set lγ := wordSlice Ω (b₁ + α.length + β.length + w.length) (b₁ + p.length)
    obtain ⟨_, hs₁_mb, hs₁_g⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
    obtain ⟨s₂, ha₂_s, _, hg₂_s, _, _, _⟩ :=
      htri.exists_bool_of_inPair_append3 hpq ht₂_mem ha₂_len hb₂_len
    have hlγ_len : lγ.length = γ.length - w.length := by
      rw [length_wordSlice_of_le Ω hs₁.2.1]; omega
    have hlγ_ne : lγ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlγ_suf_g : lγ <:+ γ := by
      have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length)
        (k := b₁ + α.length + β.length + w.length) (j := b₁ + p.length)
        (Nat.le_add_right _ _) (by omega)
      rw [hs₁_g] at hsp; exact ⟨_, hsp⟩
    have hg₂_split : γ₂ = lγ ++ w := by
      have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length + w.length)
        (k := b₁ + α.length + β.length + γ.length) (j := b₂ + p.length) (by omega)
        (by have := hs₂.1; omega)
      have hlγ_eq : wordSlice Ω (b₁ + α.length + β.length + w.length)
          (b₁ + α.length + β.length + γ.length) = lγ := by
        dsimp only [lγ]; congr 1; omega
      rw [← hg₂_slice, hlγ_eq] at hsp; exact hsp.symm
    have hlγ_pre_g2 : lγ <+: γ₂ := ⟨w, hg₂_split.symm⟩
    have hg₂_two : IsTwoWayBorder p q γ₂ := by
      rw [hg₂_s]; cases s₂ <;> [exact htri.2.2.1; exact htri.2.2.1.flp_isTwoWayBorder hpq]
    have hlγ_any : IsAnyBorder p q lγ := by
      refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
      · rcases (isAnyBorder_iff_suffix_and_prefix.mp htri.2.2.1.1).1 with h | h <;>
          [exact Or.inl (hlγ_suf_g.trans h); exact Or.inr (hlγ_suf_g.trans h)]
      · rcases (isAnyBorder_iff_suffix_and_prefix.mp hg₂_two.1).2 with h | h <;>
          [exact Or.inl (hlγ_pre_g2.trans h); exact Or.inr (hlγ_pre_g2.trans h)]
    obtain ⟨ha_two_g, hflp_ag⟩ := htri.2.2.1.of_isAnyBorder_of_le hc htri.2.1.1 ha_lt_g.le
    obtain ⟨hlγ_two_g, hflp_lg⟩ := htri.2.2.1.of_isAnyBorder_of_le hc hlγ_any (by omega)
    have hover := overlap_twoWay_borders (length_flp hpq).symm htri.alpha_ne_nil hlγ_ne
      ha_two_g hlγ_two_g (by omega)
    rw [hflp_ag, hflp_lg] at hover
    rcases hover with ⟨a, a', b, b', ha, hb, ha_ne, hta, htl, hg_alt, hfg_alt, _⟩ |
        ⟨a, a', b, b', ha, hb, ha_ne, hfa, hfl, hfg, _⟩
    · have ha'_ne : a' ≠ [] :=
        List.length_pos_iff_ne_nil.mp (ha ▸ List.length_pos_of_ne_nil ha_ne)
      have hne_ab := twoPeriodAlt_ne_params ha_ne (length_flp hpq).symm htri.2.2.2.2.1
        hg_alt hfg_alt
      have hlγ_alt : TwoPeriodAlt a b lγ := by
        rcases htl with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · have hfl_suf := (h2.isSuffix_of_length_le hg_alt ha_ne
            (by rw [length_flp hpq]; omega)).1
          rwa [eq_of_isSuffix_len hlγ_suf_g hfl_suf (length_flp hpq).symm]
      have hag_ge : a.length + b.length ≤ γ.length - α.length :=
        Nat.le_of_dvd (by omega) (hta.dvd_sub_length ha hb (Or.inl ⟨hg_alt, hfg_alt⟩) ha_lt_g.le)
      obtain ⟨kl, hkl_eq⟩ := hlγ_alt.length_eq
      have hkl_pos : 1 ≤ kl := by rcases eq_or_ne kl 0 with rfl | _ <;> [omega; omega]
      have hab_pre_lγ : a ++ b <+: lγ := by
        have htk := hlγ_alt.take_of_mul (m := 1) (by
          have := Nat.mul_le_mul_right (a.length + b.length) hkl_pos; omega)
        rw [Nat.one_mul, wordPow_one] at htk; exact ⟨_, htk ▸ List.take_append_drop _ _⟩
      have hs₂_false : s₂ = false := by
        cases s₂
        · rfl
        · exfalso; simp only [Bool.cond_true] at hg₂_s
          have hab_pre_fg : a ++ b <+: flp p q γ := hab_pre_lγ.trans (hg₂_s ▸ hlγ_pre_g2)
          obtain ⟨kg, hkg_eq⟩ := hfg_alt.length_eq
          have hkg_pos : 1 ≤ kg := by
            rw [length_flp hpq] at hkg_eq
            rcases eq_or_ne kg 0 with rfl | _ <;> [omega; omega]
          have ha'b'_pre_fg : a' ++ b' <+: flp p q γ := by
            have htk := hfg_alt.take_of_mul (m := 1) (by
              have := Nat.mul_le_mul_right (a'.length + b'.length) hkg_pos; omega)
            rw [Nat.one_mul, wordPow_one] at htk; exact ⟨_, htk ▸ List.take_append_drop _ _⟩
          obtain ⟨ha_eq, hb_eq⟩ := List.append_inj
            (eq_of_isPrefix_len hab_pre_fg ha'b'_pre_fg (by simp [ha, hb])) ha
          exact hne_ab ⟨ha_eq, hb_eq⟩
      subst hs₂_false
      have hdvd_w : a.length + b.length ∣ w.length := by
        rw [show w.length = γ.length - lγ.length by omega]
        exact hlγ_alt.dvd_sub_length hg_alt (by omega)
      rcases hta with ⟨ha_a, hfa_a⟩ | ⟨ha_a', hfa_a'⟩
      · exact step1_case1_sub hpq htri hbn hs₁ ha hb ha_ne ha'_ne hne_ab
          hw_lt_a hw_pos ha₂_eq hw₂_len ha_lt_g ha₂_s hdvd_w ha_a hfa_a (Or.inl ⟨hg_alt, hfg_alt⟩)
      · exact step1_case1_sub hpq htri hbn hs₁ ha.symm hb.symm ha'_ne ha_ne
          (fun ⟨h1, h2⟩ ↦ hne_ab ⟨h1.symm, h2.symm⟩) hw_lt_a hw_pos ha₂_eq hw₂_len ha_lt_g ha₂_s
          (by rwa [← ha, ← hb]) ha_a' hfa_a' (Or.inr ⟨hfg_alt, hg_alt⟩)
    · have hne_ab := fourPeriodSwapSymm_ne_params ha_ne (length_flp hpq).symm htri.2.2.2.2.1 hfg
      rcases hfa with ⟨sa, ea, ha_fp, hfa_fp⟩
      rcases hfg with ⟨sg, eg, hg_fp, hfg_fp⟩
      obtain ⟨sl, el, hl_fp⟩ := hfl.left_mem
      obtain ⟨na, _, hna_len⟩ := ha_fp.length_eq_alt ha hb
      obtain ⟨ng, heg_par, hng_len⟩ := hg_fp.length_eq_alt ha hb
      obtain ⟨nl, hel_par, hnl_len⟩ := hl_fp.length_eq_alt ha hb
      have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
      set d := a.length + b.length; have hd_def : d = a.length + b.length := rfl
      have hnl_le_ng : nl ≤ ng := by
        by_contra hgt
        have h1 : (ng + 1) * d ≤ nl * d := Nat.mul_le_mul_right d (Nat.lt_of_not_ge hgt)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      set kw := ng - nl; have hkw_def : kw = ng - nl := rfl
      have hkw_eq : w.length = kw * d := by
        have : ng * d - nl * d = kw * d := by rw [hkw_def, Nat.sub_mul]
        omega
      have hkw_pos : 1 ≤ kw := by
        rcases eq_or_ne kw 0 with h0 | _
        · rw [h0, Nat.zero_mul] at hkw_eq; omega
        · omega
      have hkw_le_na : kw ≤ na := by
        have hlt : kw * d < (na + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
      have hna_lt_ng : na < ng := by
        by_contra hge
        have h1 : ng * d ≤ na * d := Nat.mul_le_mul_right d (Nat.le_of_not_lt hge)
        omega
      have ha_long : 2 * a.length + b.length ≤ α.length := by
        have := Nat.mul_le_mul_right d (show 1 ≤ na by omega); omega
      have hl_long : 2 * a.length + b.length ≤ lγ.length := by
        have := Nat.mul_le_mul_right d (show 1 ≤ nl by omega); omega
      have hg₂_fp : FourPeriodAny a a' b b' (sg ^^ s₂) eg γ₂ := by
        rw [hg₂_s]; cases s₂ <;> [simpa using hg_fp; simpa using hfg_fp]
      have hsl_end := fourPeriodAny_end_xor_eq_of_isSuffix ha hb hne_ab hl_fp hg_fp
        hlγ_suf_g hl_long
      have hsl_start := fourPeriodAny_startFlip_eq_of_isPrefix ha hb hne_ab hl_fp hg₂_fp
        hlγ_pre_g2 hl_long
      have hkw_par : decide (kw % 2 = 1) = s₂ := by
        rw [hkw_def, decide_sub_odd_eq_xor hnl_le_ng, hel_par, heg_par]; rw [hsl_start] at hsl_end
        cases sg <;> cases s₂ <;> cases el <;> cases eg <;> simp at hsl_end ⊢
      obtain ⟨sg₁, hg_t₁, hfg_t₁, _⟩ := htri.2.2.1.take_inPair hpq htri.1
      have hflp_t₁ := htri.flp_append3 hpq
      have ht₁_len : (α ++ β ++ γ).length = p.length := by simp only [List.length_append, habg_len]
      have hft₁_len : (flp p q (α ++ β ++ γ)).length = p.length := by rw [length_flp hpq, ht₁_len]
      have hg_t₁_fp : FourPeriodAny a a' b b' (sg ^^ sg₁) eg ((α ++ β ++ γ).take γ.length) := by
        rw [hg_t₁]; cases sg₁ <;> [simpa using hg_fp; simpa using hfg_fp]
      have hfg_t₁_fp :
          FourPeriodAny a a' b b' (!(sg ^^ sg₁)) eg ((flp p q (α ++ β ++ γ)).take γ.length) := by
        rw [hfg_t₁]
        cases sg₁ <;> cases sg <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor,
            Bool.cond_false, Bool.cond_true] <;> assumption
      have ha_pre_gt₁ : α <+: (α ++ β ++ γ).take γ.length :=
        isPrefix_of_le ⟨β ++ γ, by simp [List.append_assoc]⟩ (List.take_prefix _ _)
          (by rw [List.length_take_of_le (by omega)]; exact ha_lt_g.le)
      have hsa_eq := fourPeriodAny_startFlip_eq_of_isPrefix ha hb hne_ab ha_fp hg_t₁_fp
        ha_pre_gt₁ ha_long
      rw [← hsa_eq] at hg_t₁_fp hfg_t₁_fp
      set r₁ := cond (sa ^^ ea) (b ++ a) (b' ++ a')
      set r₁' := cond ((!sa) ^^ ea) (b ++ a) (b' ++ a')
      have hr₁_len : r₁.length = d := by
        dsimp only [r₁, d]
        cases (sa ^^ ea) <;> simp only [Bool.cond_false, Bool.cond_true, List.length_append] <;>
          omega
      have hr₁'_len : r₁'.length = d := by
        dsimp only [r₁', d]
        cases ((!sa) ^^ ea) <;> simp only [Bool.cond_false, Bool.cond_true, List.length_append] <;>
          omega
      have hr₁_ne : r₁ ≠ r₁' := by
        intro heq; dsimp only [r₁, r₁'] at heq
        cases sa <;> cases ea <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor,
            Bool.cond_false, Bool.cond_true] at heq
        all_goals first
          | (obtain ⟨hb_eq, ha_eq⟩ := List.append_inj heq hb; exact hne_ab ⟨ha_eq, hb_eq⟩)
          | (obtain ⟨hb_eq, ha_eq⟩ := List.append_inj heq hb.symm
             exact hne_ab ⟨ha_eq.symm, hb_eq.symm⟩)
      have hr₁_pre : r₁ <+: β ++ γ := by
        have htk1_len : ((α ++ β ++ γ).take γ.length).length = γ.length :=
          List.length_take_of_le (by omega)
        obtain ⟨_, dg, _, hgt₁_eq⟩ := ha_fp.isPrefix_of_length_le ha hb ha_ne hg_t₁_fp
          (by rw [htk1_len]; exact ha_lt_g.le)
        have hdg_pos : 1 ≤ dg := by
          rcases eq_or_ne dg 0 with rfl | _
          · exfalso; have := congrArg List.length hgt₁_eq; rw [htk1_len, List.length_append] at this
            cases (sa ^^ ea) <;> simp at this <;> omega
          · omega
        obtain ⟨mg, rfl⟩ := Nat.exists_eq_add_of_le hdg_pos
        have hp1 : α ++ r₁ <+: α ++ (β ++ γ) := by
          refine (?_ : α ++ r₁ <+: (α ++ β ++ γ).take γ.length).trans
            (by simpa [List.append_assoc] using List.take_prefix γ.length (α ++ β ++ γ))
          rw [hgt₁_eq, Nat.add_comm 1 mg]
          cases hbit : (sa ^^ ea) <;>
            simp [hbit, r₁, altWordPow_succ, ← List.append_assoc, List.prefix_append]
        exact (List.prefix_append_right_inj α).mp hp1
      have hr₁'_pre : r₁' <+: mflp p q α β γ ++ flp p q γ := by
        have htk2_len : ((flp p q (α ++ β ++ γ)).take γ.length).length = γ.length :=
          List.length_take_of_le (by omega)
        obtain ⟨_, dg, _, hfgt₁_eq⟩ := hfa_fp.isPrefix_of_length_le ha hb ha_ne hfg_t₁_fp
          (by rw [htk2_len, length_flp hpq]; exact ha_lt_g.le)
        have hdg_pos : 1 ≤ dg := by
          rcases eq_or_ne dg 0 with rfl | _
          · exfalso; have := congrArg List.length hfgt₁_eq
            rw [htk2_len, List.length_append, length_flp hpq] at this
            cases ((!sa) ^^ ea) <;> simp at this <;> omega
          · omega
        obtain ⟨mg, rfl⟩ := Nat.exists_eq_add_of_le hdg_pos
        have hp2 : flp p q α ++ r₁' <+: flp p q α ++ (mflp p q α β γ ++ flp p q γ) := by
          refine (?_ : flp p q α ++ r₁' <+: (flp p q (α ++ β ++ γ)).take γ.length).trans
            (by rw [hflp_t₁, List.append_assoc]; exact List.take_prefix _ _)
          rw [hfgt₁_eq, Nat.add_comm 1 mg]
          cases hbit : ((!sa) ^^ ea) <;>
            simp [hbit, r₁', altWordPow_succ, ← List.append_assoc, List.prefix_append]
        exact (List.prefix_append_right_inj (flp p q α)).mp hp2
      have ha₂_fp : FourPeriodAny a a' b b' (sa ^^ s₂) ea α₂ := by
        rw [ha₂_s]; cases s₂ <;> [simpa using ha_fp; simpa using hfa_fp]
      have hr₁_pre_w₂ : r₁ <+: w₂ := by
        have hw₂_drop : w₂ = α₂.drop (α₂.length - kw * d) := by
          have hsuf : w₂ <:+ α₂ := ⟨wordSlice Ω b₂ (b₁ + α.length), ha₂_eq.symm⟩
          rw [List.suffix_iff_eq_drop.mp hsuf, hw₂_len, hkw_eq]
        have hdrop := ha₂_fp.drop_of_mul ha hb (m := kw) (by
          rw [← hd_def, ha₂_len]; have := Nat.mul_le_mul_right d hkw_le_na; omega)
        have hbit_eq : ((sa ^^ s₂) ^^ ea ^^ decide (kw % 2 = 1)) = (sa ^^ ea) := by
          rw [hkw_par]; cases sa <;> cases s₂ <;> cases ea <;> rfl
        rw [hbit_eq] at hdrop; rw [hw₂_drop, hdrop]
        obtain ⟨mw, hkw_mw⟩ := Nat.exists_eq_add_of_le hkw_pos
        rw [hkw_mw, Nat.add_comm 1 mw]
        cases hbit : (sa ^^ ea) <;> simp [hbit, r₁, altWordPow_succ, List.prefix_append]
      have hw₂_slice : wordSlice Ω (b₁ + α.length) (b₁ + α.length + w₂.length) = w₂ := by
        rw [hw₂_len]
      have hr₁_slice : wordSlice Ω (b₁ + α.length) (b₁ + α.length + r₁.length) = r₁ := by
        have htk := congrArg (List.take r₁.length)
          (wordSlice_append_split Ω (i := b₁ + α.length) (k := b₁ + α.length + r₁.length)
            (j := b₁ + α.length + w₂.length) (Nat.le_add_right _ _)
            (by have := hr₁_pre_w₂.length_le; omega))
        rwa [hw₂_slice, List.take_left' (by
          have := hr₁_pre_w₂.length_le
          rw [length_wordSlice_of_le Ω (by have := hs₂.2.1; omega)]; omega),
          ← List.prefix_iff_eq_take.mp hr₁_pre_w₂] at htk
      rcases le_or_gt d β.length with hle | hgt
      · have hr₁_mb : r₁ <+: mflp p q α β γ :=
          isPrefix_of_wordSlice_same_start hr₁_slice (by rwa [← hm_len] at hs₁_mb)
            (by rwa [hr₁_len, hm_len])
        have hr₁'_mb : r₁' <+: mflp p q α β γ :=
          isPrefix_of_le hr₁'_pre (List.prefix_append _ _) (by rwa [hr₁'_len, hm_len])
        exact hr₁_ne (eq_of_isPrefix_len hr₁_mb hr₁'_mb (hr₁_len.trans hr₁'_len.symm))
      · have hmb_r₁ : mflp p q α β γ <+: r₁ :=
          isPrefix_of_wordSlice_same_start (by rwa [← hm_len] at hs₁_mb) hr₁_slice
            (by rw [hm_len, hr₁_len]; exact hgt.le)
        have hb_r₁ : β <+: r₁ :=
          isPrefix_of_le (List.prefix_append β γ) hr₁_pre (by rw [hr₁_len]; exact hgt.le)
        exact hb_ne_mflp (eq_of_isPrefix_len hb_r₁ hmb_r₁ hm_len.symm)

end Step1

end Papers.arxiv_2610_31967
