module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.AlternatingPeriods
import Mathlib.Data.List.Infix

/-!
# Repaired Border Overlap Lemmas

This module proves the repaired self-border and cross-border overlap lemmas (`lem-OLOL-selfborder`
and `lem-OLOL-crossborder`) and their unified two-way border corollary `overlap_twoWay_borders`
from Section 5 of Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.overlap_self_border`: repaired self-border overlap lemma
  (`lem-OLOL-selfborder`).
- `Papers.arxiv_2610_31967.overlap_cross_border`: repaired cross-border overlap lemma
  (`lem-OLOL-crossborder`).
- `Papers.arxiv_2610_31967.overlap_twoWay_borders`: unified overlap corollary for nonempty 2-way
  borders.

## Source correspondence

- `lem-OLOL-selfborder` -> `Papers.arxiv_2610_31967.overlap_self_border`
- `lem-OLOL-crossborder` -> `Papers.arxiv_2610_31967.overlap_cross_border`

## Formalization Notes

- **`lem-OLOL-selfborder` (`WS-arxiv-2026-10-22.tex`, Section 5, lines 3134–3144)**:
  1. Omitted `a ≠ []` (`a = []`, `b = z` satisfies `x, y, z ∈ {a ·· ba}` trivially).
  2. Claimed `|b| = 0 ↔ |x| + |y| = |z|`; `b = [] → |x| + |y| = |z|` fails for `z = [0, 0, 0, 0]`,
     `z' = [1, 1, 1, 1]`, `x = [0, 0]`, `x' = [1, 1]`, `y = [0, 0, 0]`, `y' = [1, 1, 1]`
     (`|a| = 1`, `b = []`, `2 + 3 ≠ 4`). Only `x.length + y.length = z.length → b = []` holds.
- **`lem-OLOL-crossborder` (`WS-arxiv-2026-10-22.tex`, Section 5, lines 3271–3280)**:
  Claimed `b = [] ↔ |x| + |y| = |z|`; `b = [] → |x| + |y| = |z|` fails for `z = [0, 1, 0, 1]`,
  `z' = [1, 0, 1, 0]`, `x = [0, 1, 0]`, `x' = [1, 0, 1]`, `y = [0, 1]`, `y' = [1, 0]` (`|a| = 1`,
  `b = []`, `3 + 2 ≠ 4`). Only `x.length + y.length = z.length → b = []` holds.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section OverlapsPrivate

variable {A : Type*}

private lemma isPrefix_of_isPrefix_append_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have ht := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at ht; exact ha.trans ht.symm

private lemma isSuffix_of_isSuffix_append_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact isPrefix_of_isPrefix_append_of_le ha hb (by simpa using hlen)

private lemma eq_of_append_eq_take_drop {x y a b : List A}
    (h : x ++ y = a ++ b) (hx : x.length ≤ a.length) : ∃ m, a = x ++ m ∧ y = m ++ b := by
  have ha : x <+: a :=
    isPrefix_of_isPrefix_append_of_le (List.prefix_append x y) (h ▸ List.prefix_append a b) hx
  rcases ha with ⟨m, rfl⟩; rw [List.append_assoc] at h; exact ⟨m, rfl, List.append_cancel_left h⟩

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

private lemma border_overlap_split {p u u' : List A} (hu_pre : u <+: p) (hu'_suf : u' <:+ p)
    (hu_len : u.length = u'.length) (hu_lt : u.length < p.length)
    (hover : p.length < 2 * u.length) :
    ∃ w : List A, p = borderMerge u w u' ∧
      w.length = 2 * u.length - p.length ∧ w ≠ [] ∧ w <:+ u ∧ w <+: u' := by
  rcases hu_pre with ⟨r, hr⟩; rcases hu'_suf with ⟨s, hs⟩
  have hr_len : r.length = p.length - u.length := by
    have hl := congrArg List.length hr; simp only [List.length_append] at hl; omega
  have hs_len : s.length = p.length - u.length := by
    have hl := congrArg List.length hs; simp only [List.length_append] at hl; omega
  obtain ⟨w, hw1, hw2⟩ := eq_of_append_eq_take_drop (hs.trans hr.symm) (by omega)
  have hw_len : w.length = 2 * u.length - p.length := by
    have hl := congrArg List.length hw2; simp only [List.length_append, hr_len] at hl; omega
  exact ⟨w, by rw [borderMerge_def, hw2, List.drop_left, hr], hw_len,
    List.ne_nil_of_length_pos (by omega), ⟨s, hw1.symm⟩, ⟨r, hw2.symm⟩⟩

end OverlapsPrivate

section OverlapLemmas

variable {A : Type*}

private abbrev SelfBorderProp (A : Type*) (n : ℕ) : Prop :=
  ∀ x x' y y' z z' : List A,
    z.length ≤ n → z.length = z'.length → x.length = x'.length → y.length = y'.length →
    x ≠ [] → y ≠ [] → z.length ≤ x.length + y.length →
    IsBorder z z x → IsBorder z' z' x' → IsBorder z z y → IsBorder z' z' y' →
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodAlt a b x ∧ TwoPeriodAlt a b y ∧ TwoPeriodAlt a b z ∧
      TwoPeriodAlt a' b' x' ∧ TwoPeriodAlt a' b' y' ∧ TwoPeriodAlt a' b' z' ∧
      (x.length + y.length = z.length → b = [])

private abbrev CrossBorderProp (A : Type*) (n : ℕ) : Prop :=
  ∀ x x' y y' z z' : List A, ∀ bx₁ bx₂ by₁ by₂ : Bool,
    z.length ≤ n → z.length = z'.length → x.length = x'.length → y.length = y'.length →
    x ≠ [] → y ≠ [] → z.length ≤ x.length + y.length →
    IsBorder (pickPair z z' bx₁) (pickPair z z' bx₂) x →
    IsBorder (pickPair z z' (!bx₁)) (pickPair z z' (!bx₂)) x' →
    IsBorder (pickPair z z' by₁) (pickPair z z' by₂) y →
    IsBorder (pickPair z z' (!by₁)) (pickPair z z' (!by₂)) y' →
    bx₁ ≠ bx₂ ∨ by₁ ≠ by₂ →
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧ (x.length + y.length = z.length → b = [])

private lemma overlap_self_border_eq_right {x x' y y' z z' : List A}
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ []) (hbx : IsBorder z z x) (hbx' : IsBorder z' z' x')
    (hby : IsBorder z z y) (hby' : IsBorder z' z' y') (hyz : y.length = z.length) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodAlt a b x ∧ TwoPeriodAlt a b y ∧ TwoPeriodAlt a b z ∧
      TwoPeriodAlt a' b' x' ∧ TwoPeriodAlt a' b' y' ∧ TwoPeriodAlt a' b' z' ∧
      (x.length + y.length = z.length → b = []) := by
  have hy_eq : y = z := hby.isPrefix.eq_of_length hyz
  have hy'_eq : y' = z' := hby'.isPrefix.eq_of_length (hy.symm.trans (hyz.trans hz))
  obtain ⟨hx_two, hflp_x⟩ :=
    isTwoWayBorder_and_flp_of_pickPair hx (b₁ := false) (b₂ := false) hbx hbx'
  obtain ⟨a, a', b, b', ha, hb, ha_ne, hx_alt, hz_alt, hfx_alt, hz'_alt, _⟩ :=
    two_pattern_lemma hz hx_ne hbx hx_two
  rw [hflp_x] at hfx_alt
  exact ⟨a, a', b, b', ha, hb, ha_ne, hx_alt, hy_eq ▸ hz_alt, hz_alt,
    hfx_alt, hy'_eq ▸ hz'_alt, hz'_alt,
    fun hsum ↦ by exfalso; have := List.length_pos_of_ne_nil hx_ne; omega⟩

private lemma overlap_self_border_lt {n : ℕ} (ih : SelfBorderProp A n)
    {x x' y y' z z' : List A} (hzn : z.length ≤ n + 1)
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ []) (hsum : z.length ≤ x.length + y.length)
    (hbx : IsBorder z z x) (hbx' : IsBorder z' z' x')
    (hby : IsBorder z z y) (hby' : IsBorder z' z' y')
    (hxy : x.length < y.length) (hyz : y.length < z.length) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodAlt a b x ∧ TwoPeriodAlt a b y ∧ TwoPeriodAlt a b z ∧
      TwoPeriodAlt a' b' x' ∧ TwoPeriodAlt a' b' y' ∧ TwoPeriodAlt a' b' z' ∧
      (x.length + y.length = z.length → b = []) := by
  obtain ⟨w, hz_merge, hw_len, hw_ne, hw_suf, hw_pre⟩ :=
    border_overlap_split hby.isPrefix hby.isSuffix rfl hyz (by omega)
  obtain ⟨w', hz'_merge, hw'_len, _, hw'_suf, hw'_pre⟩ :=
    border_overlap_split hby'.isPrefix hby'.isSuffix rfl (by omega) (by omega)
  have hbx_y : IsBorder y y x :=
    ⟨isSuffix_of_isSuffix_append_of_le hbx.isSuffix hby.isSuffix hxy.le,
     isPrefix_of_isPrefix_append_of_le hbx.isPrefix hby.isPrefix hxy.le⟩
  have hbx'_y' : IsBorder y' y' x' :=
    ⟨isSuffix_of_isSuffix_append_of_le hbx'.isSuffix hby'.isSuffix (by omega),
     isPrefix_of_isPrefix_append_of_le hbx'.isPrefix hby'.isPrefix (by omega)⟩
  obtain ⟨a, a', b, b', ha, hb, ha_ne, hx_a, hw_a, hy_a, hx'_a, hw'_a, hy'_a, heq⟩ :=
    ih x x' w w' y y' (by omega) hy hx (by omega) hx_ne hw_ne (by omega)
      hbx_y hbx'_y' ⟨hw_suf, hw_pre⟩ ⟨hw'_suf, hw'_pre⟩
  have ha'_ne : a' ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, ← ha, List.length_pos_iff_ne_nil]; exact ha_ne
  exact ⟨a, a', b, b', ha, hb, ha_ne, hx_a, hy_a,
    by rw [hz_merge]; exact hw_a.borderMerge hy_a hy_a ha_ne (by omega),
    hx'_a, hy'_a, by rw [hz'_merge]; exact hw'_a.borderMerge hy'_a hy'_a ha'_ne (by omega),
    fun hsum_eq ↦ heq (by omega)⟩

private lemma overlap_self_border_aux (n : ℕ) : SelfBorderProp A n := by
  induction n with
  | zero =>
    intro x _ _ _ z _ hz0 _ _ _ hx_ne _ _ hbx _ _ _
    exfalso; have := hbx.length_le_left; have := List.length_pos_of_ne_nil hx_ne; omega
  | succ n ih =>
    intro x x' y y' z z' hzn hz hx hy hx_ne hy_ne hsum hbx hbx' hby hby'
    rcases Nat.lt_or_eq_of_le hbx.length_le_left with hx_lt | hx_eq
    · rcases Nat.lt_or_eq_of_le hby.length_le_left with hy_lt | hy_eq
      · rcases lt_trichotomy x.length y.length with hxy | hxy | hxy
        · exact overlap_self_border_lt ih hzn hz hx hy hx_ne hsum hbx hbx' hby hby' hxy hy_lt
        · have hyx : x = y := List.prefix_iff_eq_take.mp hbx.isPrefix |>.trans
            (by rw [hxy, ← List.prefix_iff_eq_take.mp hby.isPrefix])
          have hyx' : x' = y' := List.prefix_iff_eq_take.mp hbx'.isPrefix |>.trans
            (by rw [← hx, hxy, hy, ← List.prefix_iff_eq_take.mp hby'.isPrefix])
          obtain ⟨hx_two, hflp_x⟩ :=
            isTwoWayBorder_and_flp_of_pickPair hx (b₁ := false) (b₂ := false) hbx hbx'
          obtain ⟨a, a', b, b', ha, hb, ha_ne, hx_a, hz_a, hfx_a, hz'_a, hlt⟩ :=
            two_pattern_lemma hz hx_ne hbx hx_two
          rw [hflp_x] at hfx_a
          exact ⟨a, a', b, b', ha, hb, ha_ne, hx_a, hyx ▸ hx_a, hz_a,
            hfx_a, hyx' ▸ hfx_a, hz'_a, fun hsum_eq ↦ (hlt hx_lt).2.2.2.2.mpr ⟨2, by omega⟩⟩
        · obtain ⟨a, a', b, b', ha, hb, ha_ne, hy_a, hx_a, hz_a, hy'_a, hx'_a, hz'_a, heq⟩ :=
            overlap_self_border_lt ih hzn hz hy hx hy_ne (by omega) hby hby' hbx hbx' hxy hx_lt
          exact ⟨a, a', b, b', ha, hb, ha_ne, hx_a, hy_a, hz_a,
            hx'_a, hy'_a, hz'_a, fun hsum_eq ↦ heq (by omega)⟩
      · exact overlap_self_border_eq_right hz hx hy hx_ne hbx hbx' hby hby' hy_eq
    · obtain ⟨a, a', b, b', ha, hb, ha_ne, hy_a, hx_a, hz_a, hy'_a, hx'_a, hz'_a, heq⟩ :=
        overlap_self_border_eq_right hz hy hx hy_ne hby hby' hbx hbx' hx_eq
      exact ⟨a, a', b, b', ha, hb, ha_ne, hx_a, hy_a, hz_a,
        hx'_a, hy'_a, hz'_a, fun hsum_eq ↦ heq (by omega)⟩

/-- Repaired `lem-OLOL-selfborder`: if `x, y` are nonempty `zz`-borders and `x', y'` are
length-symmetric nonempty `z'z'`-borders with `z.length ≤ x.length + y.length`, then `x, y, z`
and `x', y', z'` admit alternating two-periodic decompositions `a, b` and `a', b'` with `a ≠ []`,
and `x.length + y.length = z.length → b = []`. -/
theorem overlap_self_border {x x' y y' z z' : List A}
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ []) (hy_ne : y ≠ []) (hsum : z.length ≤ x.length + y.length)
    (hbx : IsBorder z z x) (hbx' : IsBorder z' z' x')
    (hby : IsBorder z z y) (hby' : IsBorder z' z' y') :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodAlt a b x ∧ TwoPeriodAlt a b y ∧ TwoPeriodAlt a b z ∧
      TwoPeriodAlt a' b' x' ∧ TwoPeriodAlt a' b' y' ∧ TwoPeriodAlt a' b' z' ∧
      (x.length + y.length = z.length → b = []) :=
  overlap_self_border_aux z.length x x' y y' z z' le_rfl hz hx hy hx_ne hy_ne hsum
    hbx hbx' hby hby'

private lemma overlap_cross_border_eq_right {x x' y y' z z' : List A} {bx₁ bx₂ by₁ by₂ : Bool}
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ [])
    (hbx : IsBorder (pickPair z z' bx₁) (pickPair z z' bx₂) x)
    (hbx' : IsBorder (pickPair z z' (!bx₁)) (pickPair z z' (!bx₂)) x')
    (hby : IsBorder (pickPair z z' by₁) (pickPair z z' by₂) y)
    (hby' : IsBorder (pickPair z z' (!by₁)) (pickPair z z' (!by₂)) y')
    (hcross : bx₁ ≠ bx₂ ∨ by₁ ≠ by₂) (hyz : y.length = z.length) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧ (x.length + y.length = z.length → b = []) := by
  have hy_eq : y = pickPair z z' by₁ :=
    hby.isSuffix.eq_of_length (hyz.trans (length_pickPair hz by₁).symm)
  have hy_eq2 : y = pickPair z z' by₂ :=
    hby.isPrefix.eq_of_length (hyz.trans (length_pickPair hz by₂).symm)
  have hy'_eq : y' = pickPair z z' (!by₁) :=
    hby'.isSuffix.eq_of_length (hy.symm.trans (hyz.trans (length_pickPair hz (!by₁)).symm))
  have hzz'_of_by : by₁ ≠ by₂ → z = z' := fun hne ↦ by
    have heq := hy_eq.symm.trans hy_eq2
    cases by₁ <;> cases by₂ <;> simp only [pickPair_false, pickPair_true] at heq <;>
      first | exact absurd rfl hne | exact heq | exact heq.symm
  obtain ⟨hx_two, hflp_x⟩ := isTwoWayBorder_and_flp_of_pickPair hx hbx hbx'
  have hx'_two : IsTwoWayBorder z z' x' := by rw [← hflp_x]; exact hx_two.flp_isTwoWayBorder hz
  have hflp_x' : flp z z' x' = x := by rw [← hflp_x]; exact hx_two.flp_flp hz
  have hx'_ne : x' ≠ [] := List.length_pos_iff_ne_nil.mp (hx ▸ List.length_pos_of_ne_nil hx_ne)
  have hres : ∃ a a' b b' : List A, a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' z z' := by
    by_cases hbx_eq : bx₁ = bx₂
    · subst hbx_eq; have hz_eq : z = z' := hzz'_of_by (by rcases hcross with h | h <;> tauto)
      have hbx_zz' : IsBorder z z' x := by
        cases bx₁ <;> simp only [pickPair_false, pickPair_true] at hbx <;> simpa [hz_eq] using hbx
      obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz, _⟩ :=
        four_pattern_swapSymm hz hx_ne hbx_zz' hx_two
      rw [hflp_x] at hfx; exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz.symm⟩
    · cases bx₁ <;> cases bx₂ <;> simp only [pickPair_false, pickPair_true] at hbx hbx'
      · exact absurd rfl hbx_eq
      · obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz, _⟩ :=
          four_pattern_swapSymm hz hx_ne hbx hx_two
        rw [hflp_x] at hfx; exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz.symm⟩
      · obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx', hfz, _⟩ :=
          four_pattern_swapSymm hz hx'_ne hbx' hx'_two
        rw [hflp_x'] at hfx'; exact ⟨a, a', b, b', ha, hb, ha_ne, hfx'.symm, hfz.symm⟩
      · exact absurd rfl hbx_eq
  obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz⟩ := hres
  refine ⟨a, a', b, b', ha, hb, ha_ne, hfx, ?_, hfz,
    fun hsum_eq ↦ by exfalso; have := List.length_pos_of_ne_nil hx_ne; omega⟩
  cases by₁ <;>
    simp only [Bool.not_false, Bool.not_true, pickPair_false, pickPair_true] at hy_eq hy'_eq
  · rwa [hy_eq, hy'_eq]
  · rw [hy_eq, hy'_eq]; exact hfz.symm

private lemma overlap_cross_border_eq_len {x x' y y' z z' : List A} {bx₁ bx₂ by₁ by₂ : Bool}
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ [])
    (hbx : IsBorder (pickPair z z' bx₁) (pickPair z z' bx₂) x)
    (hbx' : IsBorder (pickPair z z' (!bx₁)) (pickPair z z' (!bx₂)) x')
    (hby : IsBorder (pickPair z z' by₁) (pickPair z z' by₂) y)
    (hby' : IsBorder (pickPair z z' (!by₁)) (pickPair z z' (!by₂)) y')
    (hcross : bx₁ ≠ bx₂) (hx_lt : x.length < z.length) (hxy : x.length = y.length) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧ (x.length + y.length = z.length → b = []) := by
  obtain ⟨hx_two, hflp_x⟩ := isTwoWayBorder_and_flp_of_pickPair hx hbx hbx'
  have hx'_two : IsTwoWayBorder z z' x' := by rw [← hflp_x]; exact hx_two.flp_isTwoWayBorder hz
  have hflp_x' : flp z z' x' = x := by rw [← hflp_x]; exact hx_two.flp_flp hz
  have hx'_ne : x' ≠ [] := List.length_pos_iff_ne_nil.mp (hx ▸ List.length_pos_of_ne_nil hx_ne)
  have hy_pair : (y = x ∧ y' = x') ∨ (y = x' ∧ y' = x) := by
    have hpx := List.prefix_iff_eq_take.mp hbx.isPrefix
    have hpx' := List.prefix_iff_eq_take.mp hbx'.isPrefix
    have hpy := List.prefix_iff_eq_take.mp hby.isPrefix
    have hpy' := List.prefix_iff_eq_take.mp hby'.isPrefix
    by_cases h2 : by₂ = bx₂
    · subst h2; exact Or.inl ⟨hpy.trans (by rw [← hxy, ← hpx]),
        hpy'.trans (by rw [← hy, ← hxy, hx, ← hpx'])⟩
    · have h2' : by₂ = (!bx₂) := by cases bx₂ <;> cases by₂ <;> simp at h2 ⊢
      have h2'' : (!by₂) = bx₂ := by cases bx₂ <;> cases by₂ <;> simp at h2 ⊢
      exact Or.inr ⟨hpy.trans (by rw [h2', ← hxy, hx, ← hpx']),
        hpy'.trans (by rw [h2'', ← hy, ← hxy, ← hpx])⟩
  have hcore : ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' z z' ∧
      (b = [] ↔ z.length - x.length ∣ z.length) := by
    cases bx₁ <;> cases bx₂ <;> simp only [pickPair_false, pickPair_true] at hbx hbx'
    · exact absurd rfl hcross
    · obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz, hlt⟩ :=
        four_pattern_swapSymm hz hx_ne hbx hx_two
      rw [hflp_x] at hfx; exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz.symm, hlt hx_lt⟩
    · obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx', hfz, hlt⟩ :=
        four_pattern_swapSymm hz hx'_ne hbx' hx'_two
      rw [hflp_x'] at hfx'; rw [← hx] at hlt
      exact ⟨a, a', b, b', ha, hb, ha_ne, hfx'.symm, hfz.symm, hlt hx_lt⟩
    · exact absurd rfl hcross
  obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfz, hb_dvd⟩ := hcore
  refine ⟨a, a', b, b', ha, hb, ha_ne, hfx, ?_, hfz, fun hsum_eq ↦ ?_⟩
  · rcases hy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfx
    · exact hfx.symm
  · refine hb_dvd.mpr ?_; rw [show z.length - x.length = x.length by omega]; exact ⟨2, by omega⟩

private lemma overlap_cross_border_lt_aligned {n : ℕ} (ih : CrossBorderProp A n)
    {x x' y y' z z' : List A} {bx₁ by₁ : Bool} (hzn : z.length ≤ n + 1)
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ []) (hsum : z.length ≤ x.length + y.length)
    (hbx : IsBorder (pickPair z z' bx₁) z x) (hbx' : IsBorder (pickPair z z' (!bx₁)) z' x')
    (hby : IsBorder (pickPair z z' by₁) z y) (hby' : IsBorder (pickPair z z' (!by₁)) z' y')
    (hcross : bx₁ ≠ false ∨ by₁ ≠ false) (hxy : x.length < y.length) (hyz : y.length < z.length) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧ (x.length + y.length = z.length → b = []) := by
  have hy_suf_z : pickPair y y' by₁ <:+ z := by
    cases by₁ <;> [exact hby.isSuffix; exact hby'.isSuffix]
  have hy'_suf_z' : pickPair y y' (!by₁) <:+ z' := by
    cases by₁ <;> [exact hby'.isSuffix; exact hby.isSuffix]
  obtain ⟨w, hz_merge, hw_len, hw_ne, hw_suf, hw_pre⟩ :=
    border_overlap_split hby.isPrefix hy_suf_z (length_pickPair hy by₁).symm hyz (by omega)
  obtain ⟨w', hz'_merge, hw'_len, _, hw'_suf, hw'_pre⟩ :=
    border_overlap_split hby'.isPrefix hy'_suf_z'
      (hy.symm.trans (length_pickPair hy (!by₁)).symm) (by omega) (by omega)
  have hpy_suf : pickPair y y' (bx₁ != by₁) <:+ pickPair z z' bx₁ := by
    cases bx₁ <;> cases by₁ <;>
      simp only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        pickPair_false, pickPair_true] <;>
      [exact hy_suf_z; exact hy_suf_z; exact hy'_suf_z'; exact hy'_suf_z']
  have hpy'_suf : pickPair y y' (!(bx₁ != by₁)) <:+ pickPair z z' (!bx₁) := by
    cases bx₁ <;> cases by₁ <;>
      simp only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        pickPair_false, pickPair_true] <;>
      [exact hy'_suf_z'; exact hy'_suf_z'; exact hy_suf_z; exact hy_suf_z]
  have hbx_y : IsBorder (pickPair y y' (bx₁ != by₁)) (pickPair y y' false) x :=
    ⟨isSuffix_of_isSuffix_append_of_le hbx.isSuffix hpy_suf
      (by rw [length_pickPair hy]; exact hxy.le),
     isPrefix_of_isPrefix_append_of_le hbx.isPrefix hby.isPrefix hxy.le⟩
  have hbx'_y' : IsBorder (pickPair y y' (!(bx₁ != by₁))) (pickPair y y' true) x' := by
    have hlen_py' : (pickPair y y' (!(bx₁ != by₁))).length = y.length := length_pickPair hy _
    rw [pickPair_true]
    exact ⟨isSuffix_of_isSuffix_append_of_le hbx'.isSuffix hpy'_suf (by omega),
      isPrefix_of_isPrefix_append_of_le hbx'.isPrefix hby'.isPrefix (by omega)⟩
  have hcross_y : (bx₁ != by₁) ≠ false ∨ false ≠ by₁ := by
    cases bx₁ <;> cases by₁ <;> simp at hcross ⊢
  obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfw, hfy, heq⟩ :=
    ih x x' w w' y y' (bx₁ != by₁) false false by₁ (by omega) hy hx (by omega)
      hx_ne hw_ne (by omega) hbx_y hbx'_y' ⟨hw_suf, hw_pre⟩ ⟨hw'_suf, hw'_pre⟩ hcross_y
  rcases hfw with ⟨sw, ew, hww, hww'⟩; rcases hfy with ⟨sy, ey, hyy, hyy'⟩
  have hlong : (b = [] ∧ b' = []) ∨ 2 * a.length + b.length ≤ w.length := by
    rcases lt_or_ge w.length (2 * a.length + b.length) with hlt | hle
    · left; obtain ⟨nw, _, hnw⟩ := hww.length_eq_alt ha hb
      have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
      have hnw0 : nw = 0 := by
        by_contra hne; have := Nat.mul_le_mul_right (a.length + b.length) (Nat.pos_of_ne_zero hne)
        omega
      have hwa : w.length = a.length := by rw [hnw0, Nat.zero_mul, Nat.add_zero] at hnw; exact hnw
      obtain ⟨sx, ex, hx_fp, _⟩ := hfx
      obtain ⟨nx, _, hnx⟩ := hx_fp.length_eq_alt ha hb
      obtain ⟨ny, _, hny⟩ := hyy.length_eq_alt ha hb
      have hnx_lt : nx < ny := by
        by_contra hge; have := Nat.mul_le_mul_right (a.length + b.length) (Nat.le_of_not_lt hge)
        omega
      have hle_b : a.length + (nx + 1) * (a.length + b.length) ≤ y.length := by
        rw [hny]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hnx_lt) _
      rw [Nat.add_mul, Nat.one_mul] at hle_b
      have hb0_len : b.length = 0 := by omega
      exact ⟨List.length_eq_zero_iff.mp hb0_len, List.length_eq_zero_iff.mp (hb.symm.trans hb0_len)⟩
    · exact Or.inr hle
  have hy_suf_fp : FourPeriodAny a a' b b' (cond by₁ (!sy) sy) ey (pickPair y y' by₁) := by
    cases by₁ <;> [exact hyy; exact hyy']
  have hy'_suf_fp : FourPeriodAny a a' b b' (cond by₁ sy (!sy)) ey (pickPair y y' (!by₁)) := by
    cases by₁ <;> [exact hyy'; exact hyy]
  have hx_e : (ey ^^ ey ^^ ew) = ew := by cases ey <;> cases ew <;> rfl
  have hz_fp : FourPeriodAny a a' b b' sy ew z := by
    have hm := hww.borderMerge ha hb ha_ne hyy hy_suf_fp hw_suf hw_pre hlong
    rw [hx_e] at hm; rwa [hz_merge]
  have hz'_fp : FourPeriodAny a a' b b' (!sy) ew z' := by
    have hm := hww'.borderMerge ha hb ha_ne hyy' hy'_suf_fp hw'_suf hw'_pre
      (hlong.imp_right (fun h ↦ by omega))
    rw [hx_e] at hm; rwa [hz'_merge]
  exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, ⟨sy, ey, hyy, hyy'⟩, ⟨sy, ew, hz_fp, hz'_fp⟩,
    fun hsum_eq ↦ heq (by omega)⟩

private lemma overlap_cross_border_lt_left {n : ℕ} (ih : CrossBorderProp A n)
    {x x' y y' z z' : List A} {bx₁ by₁ by₂ : Bool} (hzn : z.length ≤ n + 1)
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ []) (hsum : z.length ≤ x.length + y.length)
    (hbx : IsBorder (pickPair z z' bx₁) z x) (hbx' : IsBorder (pickPair z z' (!bx₁)) z' x')
    (hby : IsBorder (pickPair z z' by₁) (pickPair z z' by₂) y)
    (hby' : IsBorder (pickPair z z' (!by₁)) (pickPair z z' (!by₂)) y')
    (hcross : bx₁ ≠ false ∨ by₁ ≠ by₂) (hxy : x.length < y.length) (hyz : y.length < z.length) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧ (x.length + y.length = z.length → b = []) := by
  cases by₂
  · exact overlap_cross_border_lt_aligned ih hzn hz hx hy hx_ne hsum hbx hbx' hby hby'
      hcross hxy hyz
  · obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfy', hfz, heq⟩ :=
      overlap_cross_border_lt_aligned ih hzn hz hx hy.symm hx_ne (by omega) hbx hbx'
        (by simpa using hby') (by simpa using hby)
        (by cases bx₁ <;> cases by₁ <;> simp at hcross ⊢) (by omega) (by omega)
    exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfy'.symm, hfz, fun hsum_eq ↦ heq (by omega)⟩

private lemma overlap_cross_border_lt {n : ℕ} (ih : CrossBorderProp A n)
    {x x' y y' z z' : List A} {bx₁ bx₂ by₁ by₂ : Bool} (hzn : z.length ≤ n + 1)
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ []) (hsum : z.length ≤ x.length + y.length)
    (hbx : IsBorder (pickPair z z' bx₁) (pickPair z z' bx₂) x)
    (hbx' : IsBorder (pickPair z z' (!bx₁)) (pickPair z z' (!bx₂)) x')
    (hby : IsBorder (pickPair z z' by₁) (pickPair z z' by₂) y)
    (hby' : IsBorder (pickPair z z' (!by₁)) (pickPair z z' (!by₂)) y')
    (hcross : bx₁ ≠ bx₂ ∨ by₁ ≠ by₂) (hxy : x.length < y.length) (hyz : y.length < z.length) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧ (x.length + y.length = z.length → b = []) := by
  cases bx₂
  · exact overlap_cross_border_lt_left ih hzn hz hx hy hx_ne hsum hbx hbx' hby hby' hcross hxy hyz
  · have hx'_ne : x' ≠ [] := List.length_pos_iff_ne_nil.mp (hx ▸ List.length_pos_of_ne_nil hx_ne)
    obtain ⟨a, a', b, b', ha, hb, ha_ne, hfx', hfy, hfz, heq⟩ :=
      overlap_cross_border_lt_left ih hzn hz hx.symm hy hx'_ne (by omega)
        (by simpa using hbx') (by simpa using hbx) hby hby'
        (by cases bx₁ <;> cases by₁ <;> cases by₂ <;> simp at hcross ⊢) (by omega) hyz
    exact ⟨a, a', b, b', ha, hb, ha_ne, hfx'.symm, hfy, hfz, fun hsum_eq ↦ heq (by omega)⟩

private lemma overlap_cross_border_aux (n : ℕ) : CrossBorderProp A n := by
  induction n with
  | zero =>
    intro x _ _ _ z _ bx₁ _ _ _ hz0 hz _ _ hx_ne _ _ hbx _ _ _ _
    exfalso; have hle := hbx.length_le_left; rw [length_pickPair hz] at hle
    have := List.length_pos_of_ne_nil hx_ne; omega
  | succ n ih =>
    intro x x' y y' z z' bx₁ bx₂ by₁ by₂ hzn hz hx hy hx_ne hy_ne hsum hbx hbx' hby hby' hcross
    have hxz : x.length ≤ z.length := by
      have := hbx.length_le_left; rwa [length_pickPair hz] at this
    have hyz : y.length ≤ z.length := by
      have := hby.length_le_left; rwa [length_pickPair hz] at this
    rcases Nat.lt_or_eq_of_le hxz with hx_lt | hx_eq
    · rcases Nat.lt_or_eq_of_le hyz with hy_lt | hy_eq
      · rcases lt_trichotomy x.length y.length with hxy | hxy | hxy
        · exact overlap_cross_border_lt ih hzn hz hx hy hx_ne hsum
            hbx hbx' hby hby' hcross hxy hy_lt
        · by_cases hbx_ne : bx₁ = bx₂
          · have hby_ne : by₁ ≠ by₂ := by rcases hcross with h | h <;> tauto
            obtain ⟨a, a', b, b', ha, hb, ha_ne, hfy, hfx, hfz, heq⟩ :=
              overlap_cross_border_eq_len hz hy hx hy_ne hby hby' hbx hbx' hby_ne hy_lt hxy.symm
            exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfy, hfz, fun hsum_eq ↦ heq (by omega)⟩
          · exact overlap_cross_border_eq_len hz hx hy hx_ne hbx hbx' hby hby' hbx_ne hx_lt hxy
        · obtain ⟨a, a', b, b', ha, hb, ha_ne, hfy, hfx, hfz, heq⟩ :=
            overlap_cross_border_lt ih hzn hz hy hx hy_ne (by omega)
              hby hby' hbx hbx' hcross.symm hxy hx_lt
          exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfy, hfz, fun hsum_eq ↦ heq (by omega)⟩
      · exact overlap_cross_border_eq_right hz hx hy hx_ne hbx hbx' hby hby' hcross hy_eq
    · obtain ⟨a, a', b, b', ha, hb, ha_ne, hfy, hfx, hfz, heq⟩ :=
        overlap_cross_border_eq_right hz hy hx hy_ne hby hby' hbx hbx' hcross.symm hx_eq
      exact ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfy, hfz, fun hsum_eq ↦ heq (by omega)⟩

/-- Repaired `lem-OLOL-crossborder`: if `x, y` and `x', y'` are length-symmetric nonempty
`{z, z'}`-borders with swap symmetry, `z.length ≤ x.length + y.length`, and at least one is a
cross-border (`bx₁ ≠ bx₂ ∨ by₁ ≠ by₂`), then `(x, x')`, `(y, y')`, and `(z, z')` satisfy
`FourPeriodSwapSymm a a' b b'` with `a ≠ []`, and `x.length + y.length = z.length → b = []`. -/
theorem overlap_cross_border {x x' y y' z z' : List A} {bx₁ bx₂ by₁ by₂ : Bool}
    (hz : z.length = z'.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (hx_ne : x ≠ []) (hy_ne : y ≠ []) (hsum : z.length ≤ x.length + y.length)
    (hbx : IsBorder (pickPair z z' bx₁) (pickPair z z' bx₂) x)
    (hbx' : IsBorder (pickPair z z' (!bx₁)) (pickPair z z' (!bx₂)) x')
    (hby : IsBorder (pickPair z z' by₁) (pickPair z z' by₂) y)
    (hby' : IsBorder (pickPair z z' (!by₁)) (pickPair z z' (!by₂)) y')
    (hcross : bx₁ ≠ bx₂ ∨ by₁ ≠ by₂) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧ (x.length + y.length = z.length → b = []) :=
  overlap_cross_border_aux z.length x x' y y' z z' bx₁ bx₂ by₁ by₂ le_rfl hz hx hy
    hx_ne hy_ne hsum hbx hbx' hby hby' hcross

private lemma overlap_self_border_signed {x y z z' : List A} {bx by_ : Bool}
    (hz : z.length = z'.length) (hx_ne : x ≠ []) (hy_ne : y ≠ [])
    (hsum : z.length ≤ x.length + y.length)
    (hbx : IsBorder (pickPair z z' bx) (pickPair z z' bx) x)
    (hbx' : IsBorder (pickPair z z' (!bx)) (pickPair z z' (!bx)) (flp z z' x))
    (hby : IsBorder (pickPair z z' by_) (pickPair z z' by_) y)
    (hby' : IsBorder (pickPair z z' (!by_)) (pickPair z z' (!by_)) (flp z z' y)) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodSwapSymm a a' b b' x (flp z z' x) ∧
      TwoPeriodSwapSymm a a' b b' y (flp z z' y) ∧
      TwoPeriodAlt a b z ∧ TwoPeriodAlt a' b' z' ∧
      (x.length + y.length = z.length → b = []) := by
  have hfx_len : (flp z z' x).length = x.length := length_flp hz
  have hfy_len : (flp z z' y).length = y.length := length_flp hz
  have hux_len := length_pickPair hfx_len.symm bx
  have huy_len := length_pickPair hfy_len.symm by_
  have hux_eq := hux_len.trans (length_pickPair hfx_len.symm (!bx)).symm
  have huy_eq := huy_len.trans (length_pickPair hfy_len.symm (!by_)).symm
  have hux_ne := List.length_pos_iff_ne_nil.mp (hux_len ▸ List.length_pos_of_ne_nil hx_ne)
  have huy_ne := List.length_pos_iff_ne_nil.mp (huy_len ▸ List.length_pos_of_ne_nil hy_ne)
  have hbu : IsBorder z z (pickPair x (flp z z' x) bx) := by cases bx <;> [exact hbx; exact hbx']
  have hbu' : IsBorder z' z' (pickPair x (flp z z' x) (!bx)) := by
    cases bx <;> [exact hbx'; exact hbx]
  have hbv : IsBorder z z (pickPair y (flp z z' y) by_) := by cases by_ <;> [exact hby; exact hby']
  have hbv' : IsBorder z' z' (pickPair y (flp z z' y) (!by_)) := by
    cases by_ <;> [exact hby'; exact hby]
  obtain ⟨a, a', b, b', ha, hb, ha_ne, hux, huy, hz_a, hux', huy', hz'_a, heq⟩ :=
    overlap_self_border hz hux_eq huy_eq hux_ne huy_ne (by omega) hbu hbu' hbv hbv'
  exact ⟨a, a', b, b', ha, hb, ha_ne,
    by cases bx <;> [exact Or.inl ⟨hux, hux'⟩; exact Or.inr ⟨hux', hux⟩],
    by cases by_ <;> [exact Or.inl ⟨huy, huy'⟩; exact Or.inr ⟨huy', huy⟩],
    hz_a, hz'_a, fun h ↦ heq (by omega)⟩

/-- Unified overlap corollary for two nonempty 2-way `{z, z'}`-borders `x` and `y` with
`z.length ≤ x.length + y.length`: either `(x, flp z z' x)`, `(y, flp z z' y)`, and `(z, z')`
admit swap-symmetric alternating two-periodic decompositions (`TwoPeriodSwapSymm` for `x` and `y`,
`TwoPeriodAlt a b z` and `TwoPeriodAlt a' b' z'`), or they admit swap-symmetric alternating
four-periodic decompositions (`FourPeriodSwapSymm`), with `a ≠ []` and
`x.length + y.length = z.length → b = []` in both cases. -/
theorem overlap_twoWay_borders {x y z z' : List A}
    (hz : z.length = z'.length) (hx_ne : x ≠ []) (hy_ne : y ≠ [])
    (hx_two : IsTwoWayBorder z z' x) (hy_two : IsTwoWayBorder z z' y)
    (hsum : z.length ≤ x.length + y.length) :
    (∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodSwapSymm a a' b b' x (flp z z' x) ∧
      TwoPeriodSwapSymm a a' b b' y (flp z z' y) ∧
      TwoPeriodAlt a b z ∧ TwoPeriodAlt a' b' z' ∧
      (x.length + y.length = z.length → b = [])) ∨
    (∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x (flp z z' x) ∧
      FourPeriodSwapSymm a a' b b' y (flp z z' y) ∧
      FourPeriodSwapSymm a a' b b' z z' ∧
      (x.length + y.length = z.length → b = [])) := by
  obtain ⟨bx₁, bx₂, hbx⟩ := isAnyBorder_iff_exists_pickPair.mp hx_two.isAnyBorder
  obtain ⟨by₁, by₂, hby⟩ := isAnyBorder_iff_exists_pickPair.mp hy_two.isAnyBorder
  have hbx' := hx_two.flp_isBorder hbx; have hby' := hy_two.flp_isBorder hby
  by_cases hcross : bx₁ ≠ bx₂ ∨ by₁ ≠ by₂
  · exact Or.inr (overlap_cross_border hz (length_flp hz).symm (length_flp hz).symm hx_ne hy_ne
      hsum hbx hbx' hby hby' hcross)
  · rw [not_or, not_ne_iff, not_ne_iff] at hcross; rcases hcross with ⟨rfl, rfl⟩
    exact Or.inl (overlap_self_border_signed hz hx_ne hy_ne hsum hbx hbx' hby hby')

/-- Counterexample to the literal `|b| = 0 ↔ |x| + |y| = |z|` biconditional in
`lem-OLOL-selfborder` (`WS-arxiv-2026-10-22.tex`, lines 3133–3144): `z = [0, 0, 0, 0]`,
`z' = [1, 1, 1, 1]`, `x = [0, 0]`, `x' = [1, 1]`, `y = [0, 0, 0]`, `y' = [1, 1, 1]` satisfy all
hypotheses of `overlap_self_border` with `x.length + y.length ≠ z.length`, yet every valid
decomposition `(a, a', b, b')` with `a ≠ []` forces `b = []`. -/
theorem overlap_self_border_counterexample :
    let z : List ℕ := [0, 0, 0, 0]
    let z' : List ℕ := [1, 1, 1, 1]
    let x : List ℕ := [0, 0]
    let x' : List ℕ := [1, 1]
    let y : List ℕ := [0, 0, 0]
    let y' : List ℕ := [1, 1, 1]
    z.length = z'.length ∧ x.length = x'.length ∧ y.length = y'.length ∧
    x ≠ [] ∧ y ≠ [] ∧ z.length ≤ x.length + y.length ∧
    IsBorder z z x ∧ IsBorder z' z' x' ∧ IsBorder z z y ∧ IsBorder z' z' y' ∧
    x.length + y.length ≠ z.length ∧
    ¬ ∃ a a' b b' : List ℕ,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodAlt a b x ∧ TwoPeriodAlt a b y ∧ TwoPeriodAlt a b z ∧
      TwoPeriodAlt a' b' x' ∧ TwoPeriodAlt a' b' y' ∧ TwoPeriodAlt a' b' z' ∧
      (b = [] ↔ x.length + y.length = z.length) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide,
    ⟨⟨[0, 0], rfl⟩, ⟨[0, 0], rfl⟩⟩, ⟨⟨[1, 1], rfl⟩, ⟨[1, 1], rfl⟩⟩,
    ⟨⟨[0], rfl⟩, ⟨[0], rfl⟩⟩, ⟨⟨[1], rfl⟩, ⟨[1], rfl⟩⟩, by decide, ?_⟩
  rintro ⟨a, a', b, b', _, _, ha_ne, hx_alt, hy_alt, _, _, _, _, hb_iff⟩
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
  obtain ⟨kx, hkx⟩ := hx_alt.length_eq
  obtain ⟨ky, hky⟩ := hy_alt.length_eq
  simp only [List.length_cons, List.length_nil] at hkx hky
  have hlt : kx < ky := by
    by_contra hge
    have := Nat.mul_le_mul_right (a.length + b.length) (Nat.le_of_not_lt hge)
    omega
  have hle : (kx + 1) * (a.length + b.length) ≤ ky * (a.length + b.length) :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  have hb0 : b = [] := List.length_eq_zero_iff.mp (by omega)
  exact absurd (hb_iff.mp hb0) (by decide)

/-- Counterexample to the literal `b = [] ↔ |x| + |y| = |z|` biconditional in
`lem-OLOL-crossborder` (`WS-arxiv-2026-10-22.tex`, lines 3270–3280): `z = [0, 1, 0, 1]`,
`z' = [1, 0, 1, 0]`, `x = [0, 1, 0]`, `x' = [1, 0, 1]`, `y = [0, 1]`, `y' = [1, 0]` satisfy all
hypotheses of `overlap_cross_border` (`bx₁ = true`, `bx₂ = false`, `by₁ = false`, `by₂ = false`)
with `x.length + y.length ≠ z.length`, yet every valid decomposition `(a, a', b, b')` with `a ≠ []`
forces `b = []`. -/
theorem overlap_cross_border_counterexample :
    let z : List ℕ := [0, 1, 0, 1]
    let z' : List ℕ := [1, 0, 1, 0]
    let x : List ℕ := [0, 1, 0]
    let x' : List ℕ := [1, 0, 1]
    let y : List ℕ := [0, 1]
    let y' : List ℕ := [1, 0]
    z.length = z'.length ∧ x.length = x'.length ∧ y.length = y'.length ∧
    x ≠ [] ∧ y ≠ [] ∧ z.length ≤ x.length + y.length ∧
    IsBorder (pickPair z z' true) (pickPair z z' false) x ∧
    IsBorder (pickPair z z' (!true)) (pickPair z z' (!false)) x' ∧
    IsBorder (pickPair z z' false) (pickPair z z' false) y ∧
    IsBorder (pickPair z z' (!false)) (pickPair z z' (!false)) y' ∧
    x.length + y.length ≠ z.length ∧
    ¬ ∃ a a' b b' : List ℕ,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriodSwapSymm a a' b b' x x' ∧ FourPeriodSwapSymm a a' b b' y y' ∧
      FourPeriodSwapSymm a a' b b' z z' ∧
      (b = [] ↔ x.length + y.length = z.length) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide,
    ⟨⟨[1], rfl⟩, ⟨[1], rfl⟩⟩, ⟨⟨[0], rfl⟩, ⟨[0], rfl⟩⟩,
    ⟨⟨[0, 1], rfl⟩, ⟨[0, 1], rfl⟩⟩, ⟨⟨[1, 0], rfl⟩, ⟨[1, 0], rfl⟩⟩, by decide, ?_⟩
  rintro ⟨a, a', b, b', ha, hb, ha_ne, hfx, hfy, _, hb_iff⟩
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
  rcases hfx with ⟨_, _, hx_fp, _⟩
  rcases hfy with ⟨_, _, hy_fp, _⟩
  obtain ⟨nx, _, hnx⟩ := hx_fp.length_eq_alt ha hb
  obtain ⟨ny, _, hny⟩ := hy_fp.length_eq_alt ha hb
  simp only [List.length_cons, List.length_nil] at hnx hny
  have hlt : ny < nx := by
    by_contra hge
    have := Nat.mul_le_mul_right (a.length + b.length) (Nat.le_of_not_lt hge)
    omega
  have hle : (ny + 1) * (a.length + b.length) ≤ nx * (a.length + b.length) :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  have hb0 : b = [] := List.length_eq_zero_iff.mp (by omega)
  exact absurd (hb_iff.mp hb0) (by decide)

end OverlapLemmas


end Papers.arxiv_2610_31967
