module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2610_31967.Basic
import Mathlib.Data.List.Infix

/-!
# Pattern Lemmas and Unifix Lemmas

This module proves the structural pattern and unifix lemmas from Section 3 of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967`):

- Compatible pairs remain compatible when restricted to any `{p, q}`-border and its flip.
- Nonempty 2-way `pp`- and `pq`-borders satisfy alternating two-periodic (`TwoPeriodAlt`) and
  four-periodic (`FourPeriod`) decompositions.
- Sufficient containment and border conditions forcing a `{p, q}`-border to be a `{p, q}`-unifix.

## Main declarations

- `Papers.arxiv_2610_31967.IsCompatible.isCompatible_border`: compatibility of `{x, flp x}` for
  a
  `{p, q}`-border `x`.
- `Papers.arxiv_2610_31967.TwoPeriodAlt`, `Papers.arxiv_2610_31967.two_pattern_lemma`:
  alternating
  two-periodicity of nonempty 2-way `pp`-borders.
- `Papers.arxiv_2610_31967.FourPeriod`, `Papers.arxiv_2610_31967.fourPeriodTail`,
  `Papers.arxiv_2610_31967.four_pattern_lemma`: alternating four-periodicity of nonempty 2-way
  `pq`-borders.
- `Papers.arxiv_2610_31967.isUnifix_of_border`,
  `Papers.arxiv_2610_31967.isUnifix_of_border_right`: unifix
  criteria for `{p, q}`-borders.

## Source correspondence

- `lem-compatibleBorders` -> `Papers.arxiv_2610_31967.IsCompatible.isCompatible_border`
- `lem-2-pattern` -> `Papers.arxiv_2610_31967.two_pattern_lemma`
- `lem-4-pattern` -> `Papers.arxiv_2610_31967.four_pattern_lemma`
- `lem-unifix` -> `Papers.arxiv_2610_31967.isUnifix_of_border`
- `lem-2ndUnifix` -> `Papers.arxiv_2610_31967.isUnifix_of_border_right`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section CompatibleBordersAndPatterns

variable {A : Type*}

private lemma isPrefix_of_isPrefix_append_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at this
  exact ha.trans this.symm

private lemma isSuffix_of_isSuffix_append_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact isPrefix_of_isPrefix_append_of_le ha hb (by simpa using hlen)

private lemma eq_of_append_eq_take_drop {x y a b : List A}
    (h : x ++ y = a ++ b) (hx : x.length ≤ a.length) :
    ∃ m, a = x ++ m ∧ y = m ++ b := by
  have ha : x <+: a :=
    isPrefix_of_isPrefix_append_of_le (List.prefix_append x y) (h ▸ List.prefix_append a b) hx
  rcases ha with ⟨m, rfl⟩
  rw [List.append_assoc] at h
  exact ⟨m, rfl, List.append_cancel_left h⟩

private lemma length_eq_cancel_of_append_eq {a b a' b' : List A}
    (heq : a ++ b = a' ++ b') (ha : a.length = a'.length) : a = a' ∧ b = b' :=
  List.append_inj heq ha

private lemma nat_mul_eq_cancel_left {a m n : ℕ} (ha : 0 < a) (h : m * a = n * a) : m = n :=
  Nat.eq_of_mul_eq_mul_right ha h

private lemma nat_not_dvd_of_lt_two_mul {d p : ℕ} (hd : 0 < d) (h1 : d < p) (h2 : p < 2 * d) :
    ¬ d ∣ p := by
  rintro ⟨m, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    omega
  have hm1 : m ≠ 1 := by
    intro h1'
    subst h1'
    omega
  have hm2 : 2 ≤ m := by omega
  have : 2 * d ≤ d * m := by
    rw [Nat.mul_comm 2 d]
    exact Nat.mul_le_mul_left d hm2
  omega

/-- If `{p, q}` is compatible and `x` is a `{p, q}`-border, then `{x, flp p q x}` is compatible. -/
theorem IsCompatible.isCompatible_border {p q x : List A}
    (hc : IsCompatible p q) (hx : IsAnyBorder p q x) :
    IsCompatible x (flp p q x) := by
  have htwo_x : IsTwoWayBorder p q x := hc.isTwoWayBorder hx
  have hlen_x : x.length = (flp p q x).length := (length_flp hc.length_eq).symm
  rw [isCompatible_iff_forall_isTwoWayBorder]
  refine ⟨hlen_x, fun u hu ↦ ?_⟩
  obtain ⟨bx, by_, hx_border⟩ := isAnyBorder_iff_exists_pickPair.mp hx
  have h_all : ∀ b₁ b₂ : Bool,
      IsBorder (pickPair x (flp p q x) b₁) (pickPair x (flp p q x) b₂) u →
      ∃ v, IsBorder (pickPair x (flp p q x) (!b₁)) (pickPair x (flp p q x) (!b₂)) v ∧
        v.length = u.length := by
    intro b₁ b₂ hb_u
    let r_b : Bool := b₁ ^^ bx
    let s_b : Bool := b₂ ^^ by_
    have hr_sub : pickPair x (flp p q x) b₁ <:+ pickPair p q r_b := by
      cases b₁
      · simpa [r_b] using hx_border.isSuffix
      · simpa [r_b] using htwo_x.flp_isSuffix_pickPair hx_border.isSuffix
    have hs_sub : pickPair x (flp p q x) b₂ <+: pickPair p q s_b := by
      cases b₂
      · simpa [s_b] using hx_border.isPrefix
      · simpa [s_b] using flp_isPrefix_pickPair hx_border.isPrefix
    have hu_pq : IsBorder (pickPair p q r_b) (pickPair p q s_b) u :=
      ⟨hb_u.isSuffix.trans hr_sub, hb_u.isPrefix.trans hs_sub⟩
    have hlen_u : u.length ≤ x.length := by
      cases b₁
      · exact hb_u.length_le_left
      · simpa [← hlen_x] using hb_u.length_le_left
    obtain ⟨v, hv, hlen_v⟩ := hc.exists_border_flip r_b s_b hu_pq
    refine ⟨v, ⟨?_, ?_⟩, hlen_v⟩
    · have hr'_sub : pickPair x (flp p q x) (!b₁) <:+ pickPair p q (!r_b) := by
        cases b₁
        · simpa [r_b] using htwo_x.flp_isSuffix_pickPair hx_border.isSuffix
        · simpa [r_b] using hx_border.isSuffix
      have hlen_target : v.length ≤ (pickPair x (flp p q x) (!b₁)).length := by
        cases b₁ <;> simp [← hlen_x, hlen_v, hlen_u]
      exact isSuffix_of_isSuffix_append_of_le hv.isSuffix hr'_sub hlen_target
    · have hs'_sub : pickPair x (flp p q x) (!b₂) <+: pickPair p q (!s_b) := by
        cases b₂
        · simpa [s_b] using flp_isPrefix_pickPair hx_border.isPrefix
        · simpa [s_b] using hx_border.isPrefix
      have hlen_target : v.length ≤ (pickPair x (flp p q x) (!b₂)).length := by
        cases b₂ <;> simp [← hlen_x, hlen_v, hlen_u]
      exact isPrefix_of_isPrefix_append_of_le hv.isPrefix hs'_sub hlen_target
  exact (isTwoWayBorder_iff_forall_border_flipped hlen_x).mpr ⟨hu, h_all⟩

/-- Alternating two-periodic family `{a ·· ba} = {(a ++ b)^k ++ a | k ≥ 0}`. -/
def TwoPeriodAlt (a b w : List A) : Prop := ∃ k : ℕ, w = wordPow (a ++ b) k ++ a

lemma twoPeriodAlt_def (a b w : List A) :
    TwoPeriodAlt a b w = ∃ k : ℕ, w = wordPow (a ++ b) k ++ a := rfl

@[simp, grind =] lemma twoPeriodAlt_iff {a b w : List A} :
    TwoPeriodAlt a b w ↔ ∃ k : ℕ, w = wordPow (a ++ b) k ++ a := Iff.rfl

lemma twoPeriodAlt_self (a b : List A) : TwoPeriodAlt a b a := ⟨0, rfl⟩

lemma TwoPeriodAlt.append_left {a b w : List A} (h : TwoPeriodAlt a b w) :
    TwoPeriodAlt a b (a ++ b ++ w) := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k + 1, by rw [wordPow_succ_left, List.append_assoc, List.append_assoc, List.append_assoc]⟩

lemma TwoPeriodAlt.append_right {a b w : List A} (h : TwoPeriodAlt a b w) :
    TwoPeriodAlt a b (w ++ b ++ a) := by
  rcases h with ⟨k, rfl⟩
  refine ⟨k + 1, ?_⟩
  simp only [wordPow_succ, List.append_assoc]

private lemma append_eq_take_drop_split {p w : List A}
    (hw_lt : w.length < p.length) (hpre : w <+: p) (hsuf : w <:+ p)
    (hover : p.length < 2 * w.length) :
    ∃ s v r : List A, p = s ++ v ++ r ∧ w = v ++ r ∧ w = s ++ v ∧
      s.length = p.length - w.length ∧ r.length = p.length - w.length ∧
      v.length = 2 * w.length - p.length := by
  rcases hpre with ⟨r, hr⟩
  rcases hsuf with ⟨s, hs⟩
  have hr_len : r.length = p.length - w.length := by
    have := congrArg List.length hr; simp only [List.length_append] at this; omega
  have hs_len : s.length = p.length - w.length := by
    have := congrArg List.length hs; simp only [List.length_append] at this; omega
  obtain ⟨v, hv1, hv2⟩ := eq_of_append_eq_take_drop (hs.trans hr.symm) (by omega)
  refine ⟨s, v, r, ?_, hv2, hv1, hs_len, hr_len, ?_⟩
  · rw [← hs, hv2, List.append_assoc]
  · have := congrArg List.length hv2; simp only [List.length_append, hr_len] at this; omega

/-- If `w ≠ []` is a 2-way `{p, q}`-border that is a `pp`-border and `|p| = |q|`, then `w`, `p`,
`flp p q w`, and `q` admit alternating two-periodic decompositions `a, b` and `a', b'`. -/
theorem two_pattern_lemma {p q w : List A} (hpq : p.length = q.length)
    (hw_ne : w ≠ []) (hw_b : IsBorder p p w) (hw_two : IsTwoWayBorder p q w) :
    ∃ a a' b b' : List A,
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      TwoPeriodAlt a b w ∧ TwoPeriodAlt a b p ∧
      TwoPeriodAlt a' b' (flp p q w) ∧ TwoPeriodAlt a' b' q ∧
      (w.length < p.length →
        p = a ++ b ++ w ∧ p = w ++ b ++ a ∧
        q = a' ++ b' ++ flp p q w ∧ q = flp p q w ++ b' ++ a' ∧
        (b = [] ↔ p.length - w.length ∣ p.length)) := by
  have hmain : ∀ n : ℕ, ∀ p q w : List A,
      p.length ≤ n → p.length = q.length → w ≠ [] →
      IsBorder p p w → IsTwoWayBorder p q w →
      ∃ a a' b b' : List A,
        a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
        TwoPeriodAlt a b w ∧ TwoPeriodAlt a b p ∧
        TwoPeriodAlt a' b' (flp p q w) ∧ TwoPeriodAlt a' b' q ∧
        (w.length < p.length →
          p = a ++ b ++ w ∧ p = w ++ b ++ a ∧
          q = a' ++ b' ++ flp p q w ∧ q = flp p q w ++ b' ++ a' ∧
          (b = [] ↔ p.length - w.length ∣ p.length)) := by
    intro n
    induction n with
    | zero =>
      intro p q w hp0 _ hw_ne hw_b _
      exfalso
      have := hw_b.length_le_left
      have := List.length_pos_of_ne_nil hw_ne
      omega
    | succ n ih =>
      intro p q w hpn hpq hw_ne hw_b hw_two
      rcases Nat.lt_or_eq_of_le hw_b.length_le_left with hw_lt | hw_eq
      · have hflp_b : IsBorder q q (flp p q w) :=
          hw_two.flp_isBorder (b₁ := false) (b₂ := false) hw_b
        have hflp_len : (flp p q w).length = w.length := length_flp hpq
        by_cases hhalf : 2 * w.length ≤ p.length
        · have hp_s : w ++ wordSlice p w.length (p.length - w.length) ++ w = p := by
            have ht := take_append_wordSlice_append_drop p (i := w.length)
              (j := p.length - w.length) (by omega)
            rwa [← List.prefix_iff_eq_take.mp hw_b.isPrefix,
              ← List.suffix_iff_eq_drop.mp hw_b.isSuffix] at ht
          have hq_s : flp p q w ++ wordSlice q w.length (q.length - w.length) ++ flp p q w = q := by
            have ht := take_append_wordSlice_append_drop q (i := (flp p q w).length)
              (j := q.length - (flp p q w).length) (by omega)
            rw [← List.prefix_iff_eq_take.mp hflp_b.isPrefix,
              ← List.suffix_iff_eq_drop.mp hflp_b.isSuffix, hflp_len] at ht
            exact ht
          refine ⟨w, flp p q w, wordSlice p w.length (p.length - w.length),
            wordSlice q w.length (q.length - w.length), hflp_len.symm, ?_, hw_ne,
            twoPeriodAlt_self _ _, ?_, twoPeriodAlt_self _ _, ?_, fun _ ↦ ?_⟩
          · rw [length_wordSlice_of_le p (Nat.sub_le _ _),
              length_wordSlice_of_le q (Nat.sub_le _ _)]
            omega
          · exact ⟨1, by rw [wordPow_one, hp_s]⟩
          · exact ⟨1, by rw [wordPow_one, hq_s]⟩
          · refine ⟨hp_s.symm, hp_s.symm, hq_s.symm, hq_s.symm, ?_⟩
            have hblen : (wordSlice p w.length (p.length - w.length)).length =
                p.length - 2 * w.length := by
              rw [length_wordSlice_of_le p (Nat.sub_le _ _)]
              omega
            rw [← List.length_eq_zero_iff, hblen]
            constructor
            · intro h0
              exact ⟨2, by omega⟩
            · intro hdvd
              by_contra hne
              have hd_pos : 0 < p.length - w.length := by omega
              exact nat_not_dvd_of_lt_two_mul hd_pos (by
                have := List.length_pos_of_ne_nil hw_ne; omega) (by omega) hdvd
        · have hover : p.length < 2 * w.length := Nat.lt_of_not_ge hhalf
          obtain ⟨s, v, r, hp_eq, hw_vr, hw_sv, hs_len, hr_len, hv_len⟩ :=
            append_eq_take_drop_split hw_lt hw_b.isPrefix hw_b.isSuffix hover
          obtain ⟨s', v', r', hq_eq, hfw_vr, hfw_sv, hs'_len, hr'_len, hv'_len⟩ :=
            append_eq_take_drop_split (by omega) hflp_b.isPrefix hflp_b.isSuffix
              (by omega)
          have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hv_b : IsBorder w w v := ⟨⟨s, hw_sv.symm⟩, ⟨r, hw_vr.symm⟩⟩
          have hv_two : IsTwoWayBorder w (flp p q w) v := by
            refine ⟨Or.inl hv_b, ?_⟩
            rw [pflp_of_isPrefix_left hv_b.isPrefix, sflp_of_isSuffix_left hv_b.isSuffix]
            have hpre_v' : (flp p q w).take v.length = v' := by
              rw [hfw_vr, List.take_left' (by omega)]
            have hsuf_v' : (flp p q w).drop ((flp p q w).length - v.length) = v' := by
              rw [hfw_sv, show (s' ++ v').length - v.length = s'.length by simp; omega,
                List.drop_left]
            exact hpre_v'.trans hsuf_v'.symm
          have hflp_vw : flp w (flp p q w) v = v' := by
            rw [flp_def, pflp_of_isPrefix_left hv_b.isPrefix, hfw_vr, List.take_left' (by omega)]
          obtain ⟨a, a', b, b', ha, hb, ha_ne, hvw, hw_alt, hv'_alt, hfw_alt, hlt⟩ :=
            ih w (flp p q w) v (by omega) hflp_len.symm hv_ne hv_b hv_two
          obtain ⟨hw_abv, hw_vba, hfw_abv', hfw_vba', hb_dvd⟩ := hlt (by omega)
          rw [hflp_vw] at hv'_alt hfw_abv' hfw_vba'
          have hr_ba : r = b ++ a := by
            have := hw_vr.symm.trans hw_vba
            rw [List.append_assoc] at this
            exact List.append_cancel_left this
          have hs_ab : s = a ++ b := by
            have := hw_sv.symm.trans hw_abv
            exact List.append_cancel_right this
          have hr'_b'a' : r' = b' ++ a' := by
            have := hfw_vr.symm.trans hfw_vba'
            rw [List.append_assoc] at this
            exact List.append_cancel_left this
          have hs'_a'b' : s' = a' ++ b' := by
            have := hfw_sv.symm.trans hfw_abv'
            exact List.append_cancel_right this
          have hp_abw : p = a ++ b ++ w := by rw [hp_eq, List.append_assoc, hs_ab, hw_vr]
          have hp_wba : p = w ++ b ++ a := by
            rw [hp_eq, ← hw_sv, hr_ba, ← List.append_assoc]
          have hq_a'b'fw : q = a' ++ b' ++ flp p q w := by
            conv_lhs => rw [hq_eq, List.append_assoc, hs'_a'b', ← hfw_vr]
          have hq_fwb'a' : q = flp p q w ++ b' ++ a' := by
            conv_lhs => rw [hq_eq, ← hfw_sv, hr'_b'a', ← List.append_assoc]
          refine ⟨a, a', b, b', ha, hb, ha_ne, hw_alt, ?_, hfw_alt, ?_, fun _ ↦
            ⟨hp_abw, hp_wba, hq_a'b'fw, hq_fwb'a', ?_⟩⟩
          · rw [hp_wba]; exact hw_alt.append_right
          · rw [hq_fwb'a']; exact hfw_alt.append_right
          · rw [hb_dvd]
            have hsub : p.length - w.length = w.length - v.length := by omega
            rw [hsub]
            have hp_sum : p.length = w.length + (w.length - v.length) := by omega
            conv_rhs => rw [hp_sum]
            exact Nat.dvd_add_self_right.symm
      · have hw_p : w = p := hw_b.isPrefix.eq_of_length hw_eq
        rw [hw_p]
        have hfp : flp p q p = q := by
          rw [flp_def, pflp_self_left, hpq, List.take_length]
        refine ⟨p, q, [], [], hpq, rfl, hw_p ▸ hw_ne, twoPeriodAlt_self _ _, twoPeriodAlt_self _ _,
          ?_, twoPeriodAlt_self _ _, fun hlt ↦ (Nat.lt_irrefl _ hlt).elim⟩
        rw [hfp]
        exact twoPeriodAlt_self _ _
  exact hmain p.length p q w le_rfl hpq hw_ne hw_b hw_two

/-- Alternating four-periodic family `{a :: (ba)^ε}`: for `endAlt = false` (`ε = 1`),
`a ++ (b' ++ a' ++ b ++ a)^k`; for `endAlt = true` (`ε = -1`),
`a ++ (b' ++ a' ++ b ++ a)^k ++ (b' ++ a')`. -/
def FourPeriod (a a' b b' : List A) (endAlt : Bool) (w : List A) : Prop :=
  ∃ k : ℕ, w = a ++ wordPow (b' ++ a' ++ b ++ a) k ++ cond endAlt (b' ++ a') []

lemma fourPeriod_def (a a' b b' : List A) (endAlt : Bool) (w : List A) :
    FourPeriod a a' b b' endAlt w =
      ∃ k : ℕ, w = a ++ wordPow (b' ++ a' ++ b ++ a) k ++ cond endAlt (b' ++ a') [] := rfl

@[simp, grind =] lemma fourPeriod_iff {a a' b b' : List A} {endAlt : Bool} {w : List A} :
    FourPeriod a a' b b' endAlt w ↔
      ∃ k : ℕ, w = a ++ wordPow (b' ++ a' ++ b ++ a) k ++ cond endAlt (b' ++ a') [] := Iff.rfl

/-- Suffix block `(ba)^ε` for `endAlt = false` (`ε = 1`) and `(ba)^{-1} = b'a'` for
`endAlt = true` (`ε = -1`). -/
def fourPeriodTail (a a' b b' : List A) (endAlt : Bool) : List A :=
  cond endAlt (b' ++ a') (b ++ a)

lemma fourPeriodTail_def (a a' b b' : List A) (endAlt : Bool) :
    fourPeriodTail a a' b b' endAlt = cond endAlt (b' ++ a') (b ++ a) := rfl

@[simp, grind =] lemma fourPeriodTail_false (a a' b b' : List A) :
    fourPeriodTail a a' b b' false = b ++ a := rfl

@[simp, grind =] lemma fourPeriodTail_true (a a' b b' : List A) :
    fourPeriodTail a a' b b' true = b' ++ a' := rfl

lemma fourPeriodTail_not (a a' b b' : List A) (ε : Bool) :
    fourPeriodTail a' a b' b ε = fourPeriodTail a a' b b' (!ε) := by
  cases ε <;> rfl

lemma fourPeriod_self (a a' b b' : List A) : FourPeriod a a' b b' false a :=
  ⟨0, by simp⟩

lemma FourPeriod.append_tail {a a' b b' w : List A} {ε : Bool}
    (h : FourPeriod a a' b b' ε w) :
    FourPeriod a a' b b' (!ε) (w ++ fourPeriodTail a' a b' b ε) := by
  rcases h with ⟨k, rfl⟩
  cases ε
  · exact ⟨k, by simp [fourPeriodTail_false, List.append_assoc]⟩
  · refine ⟨k + 1, ?_⟩
    simp only [Bool.not_true, Bool.cond_true, Bool.cond_false, fourPeriodTail_true, wordPow_succ,
      List.append_assoc, List.append_nil]

private lemma four_pattern_lemma_aux (n : ℕ) : ∀ p q w : List A,
    p.length ≤ n → p.length = q.length → w ≠ [] →
    IsBorder p q w → IsTwoWayBorder p q w →
    ∃ (ε : Bool) (a a' b b' : List A),
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriod a a' b b' ε w ∧ FourPeriod a' a b' b ε (flp p q w) ∧
      (w.length < p.length →
        p = a' ++ b ++ w ∧ p = flp p q w ++ fourPeriodTail a a' b b' ε ∧
        q = a ++ b' ++ flp p q w ∧ q = w ++ fourPeriodTail a' a b' b ε ∧
        (b = [] ↔ p.length - w.length ∣ p.length)) := by
  induction n with
  | zero =>
    intro p q w hp0 _ hw_ne hw_b _
    exfalso
    have := hw_b.length_le_left
    have := List.length_pos_of_ne_nil hw_ne
    omega
  | succ n ih =>
    intro p q w hpn hpq hw_ne hw_b hw_two
    rcases Nat.lt_or_eq_of_le hw_b.length_le_left with hw_lt | hw_eq
    · have hflp_b : IsBorder q p (flp p q w) :=
        hw_two.flp_isBorder (b₁ := false) (b₂ := true) hw_b
      have hflp_len : (flp p q w).length = w.length := length_flp hpq
      by_cases hhalf : 2 * w.length ≤ p.length
      · have hp_s : flp p q w ++ wordSlice p w.length (p.length - w.length) ++ w = p := by
          have ht := take_append_wordSlice_append_drop p (i := w.length)
            (j := p.length - w.length) (by omega)
          rw [← hflp_len, ← List.prefix_iff_eq_take.mp hflp_b.isPrefix, hflp_len,
            ← List.suffix_iff_eq_drop.mp hw_b.isSuffix] at ht
          exact ht
        have hq_s : w ++ wordSlice q w.length (q.length - w.length) ++ flp p q w = q := by
          have ht := take_append_wordSlice_append_drop q (i := w.length)
            (j := q.length - w.length) (by omega)
          rw [← List.prefix_iff_eq_take.mp hw_b.isPrefix, ← hflp_len,
            ← List.suffix_iff_eq_drop.mp hflp_b.isSuffix, hflp_len] at ht
          exact ht
        refine ⟨false, w, flp p q w, wordSlice p w.length (p.length - w.length),
          wordSlice q w.length (q.length - w.length), hflp_len.symm, ?_, hw_ne,
          fourPeriod_self _ _ _ _, fourPeriod_self _ _ _ _, fun _ ↦ ?_⟩
        · rw [length_wordSlice_of_le p (Nat.sub_le _ _),
            length_wordSlice_of_le q (Nat.sub_le _ _)]
          omega
        · refine ⟨hp_s.symm, ?_, hq_s.symm, ?_, ?_⟩
          · rw [fourPeriodTail_false, ← List.append_assoc]; exact hp_s.symm
          · rw [fourPeriodTail_false, ← List.append_assoc]; exact hq_s.symm
          · have hblen : (wordSlice p w.length (p.length - w.length)).length =
                p.length - 2 * w.length := by
              rw [length_wordSlice_of_le p (Nat.sub_le _ _)]
              omega
            rw [← List.length_eq_zero_iff, hblen]
            constructor
            · intro h0
              exact ⟨2, by omega⟩
            · intro hdvd
              by_contra hne
              have hd_pos : 0 < p.length - w.length := by omega
              exact nat_not_dvd_of_lt_two_mul hd_pos (by
                have := List.length_pos_of_ne_nil hw_ne; omega) (by omega) hdvd
      · have hover : p.length < 2 * w.length := Nat.lt_of_not_ge hhalf
        have hfp_pre_p : flp p q w <+: p := hflp_b.isPrefix
        have hw_suf_p : w <:+ p := hw_b.isSuffix
        rcases hfp_pre_p with ⟨r, hr⟩
        rcases hw_suf_p with ⟨s, hs⟩
        have hr_len : r.length = p.length - w.length := by
          have := congrArg List.length hr; simp only [List.length_append, hflp_len] at this; omega
        have hs_len : s.length = p.length - w.length := by
          have := congrArg List.length hs; simp only [List.length_append] at this; omega
        obtain ⟨v, hv1, hv2⟩ := eq_of_append_eq_take_drop (hs.trans hr.symm)
          (by rw [hflp_len]; omega)
        have hv_len : v.length = 2 * w.length - p.length := by
          have := congrArg List.length hv2
          simp only [List.length_append, hr_len] at this
          omega
        have hw_pre_q : w <+: q := hw_b.isPrefix
        have hfp_suf_q : flp p q w <:+ q := hflp_b.isSuffix
        rcases hw_pre_q with ⟨r', hr'⟩
        rcases hfp_suf_q with ⟨s', hs'⟩
        have hr'_len : r'.length = p.length - w.length := by
          have := congrArg List.length hr'; simp only [List.length_append] at this; omega
        have hs'_len : s'.length = p.length - w.length := by
          have := congrArg List.length hs'
          simp only [List.length_append, hflp_len] at this
          omega
        obtain ⟨v', hv'1, hv'2⟩ := eq_of_append_eq_take_drop (hs'.trans hr'.symm) (by omega)
        have hv'_len : v'.length = 2 * w.length - p.length := by
          have := congrArg List.length hv'2
          simp only [List.length_append, hr'_len, hflp_len] at this
          omega
        have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hv_b : IsBorder (flp p q w) w v := ⟨⟨s, hv1.symm⟩, ⟨r, hv2.symm⟩⟩
        have hv_two : IsTwoWayBorder (flp p q w) w v := by
          refine ⟨Or.inr (Or.inl hv_b), ?_⟩
          rw [pflp_of_isPrefix_right hv_b.isPrefix, sflp_of_isSuffix_left hv_b.isSuffix]
          have ht1 : (flp p q w).take v.length = v' := by
            rw [hv'2, List.take_left' (by omega)]
          have hd1 : w.drop (w.length - v.length) = v' := by
            rw [hv'1, show (s' ++ v').length - v.length = s'.length by simp; omega,
              List.drop_left]
          exact ht1.trans hd1.symm
        have hflp_vw : flp (flp p q w) w v = v' := by
          rw [flp_def, pflp_of_isPrefix_right hv_b.isPrefix, hv'2, List.take_left' (by omega)]
        obtain ⟨δ, a, a', b, b', ha, hb, ha_ne, hv_alt, hv'_alt, hlt⟩ :=
          ih (flp p q w) w v (by omega) hflp_len hv_ne hv_b hv_two
        rw [hflp_vw] at hv'_alt hlt
        obtain ⟨hfw_a'bv, hfw_v'tail, hw_ab'v', hw_vtail, hb_dvd⟩ := hlt (by omega)
        have hr_tail : r = fourPeriodTail a' a b' b δ :=
          List.append_cancel_left (hv2.symm.trans hw_vtail)
        have hr'_tail : r' = fourPeriodTail a a' b b' δ :=
          List.append_cancel_left (hv'2.symm.trans hfw_v'tail)
        have hp_eq1 : p = a' ++ b ++ w := by
          calc p = flp p q w ++ r := hr.symm
            _ = (a' ++ b ++ v) ++ r := by rw [hfw_a'bv]
            _ = a' ++ b ++ (v ++ r) := by simp [List.append_assoc]
            _ = a' ++ b ++ w := by rw [← hv2]
        have hp_eq2 : p = flp p q w ++ fourPeriodTail a a' b b' (!δ) := by
          conv_lhs => rw [← hr, hr_tail, fourPeriodTail_not]
        have hq_eq1 : q = a ++ b' ++ flp p q w := by
          calc q = w ++ r' := hr'.symm
            _ = (a ++ b' ++ v') ++ r' := by rw [hw_ab'v']
            _ = a ++ b' ++ (v' ++ r') := by simp [List.append_assoc]
            _ = a ++ b' ++ flp p q w := by rw [← hv'2]
        have hq_eq2 : q = w ++ fourPeriodTail a' a b' b (!δ) := by
          conv_lhs => rw [← hr', hr'_tail, fourPeriodTail_not]
        have hw_alt : FourPeriod a a' b b' (!δ) w := by
          rw [hw_vtail]
          exact hv_alt.append_tail
        have hfw_alt : FourPeriod a' a b' b (!δ) (flp p q w) := by
          rw [hfw_v'tail]
          exact hv'_alt.append_tail
        refine ⟨!δ, a, a', b, b', ha, hb, ha_ne, hw_alt, hfw_alt, fun _ ↦
          ⟨hp_eq1, hp_eq2, hq_eq1, hq_eq2, ?_⟩⟩
        rw [hb_dvd, hflp_len]
        have hsub : p.length - w.length = w.length - v.length := by omega
        rw [← hsub]
        have hp_sum : w.length + (p.length - w.length) = p.length := by omega
        calc p.length - w.length ∣ w.length ↔
            p.length - w.length ∣ w.length + (p.length - w.length) :=
              Nat.dvd_add_self_right.symm
          _ ↔ p.length - w.length ∣ p.length := by rw [hp_sum]
    · have hw_p : w = p := hw_b.isSuffix.eq_of_length hw_eq
      have hw_q : w = q := hw_b.isPrefix.eq_of_length (hw_eq.trans hpq)
      have hpq_eq : p = q := hw_p.symm.trans hw_q
      rw [hw_p]
      have hfp : flp p q p = p := by
        rw [flp_def, pflp_self_left, hpq, List.take_length, ← hpq_eq]
      refine ⟨false, p, p, [], [], rfl, rfl, ?_, fourPeriod_self _ _ _ _,
        ?_, fun hlt ↦ (Nat.lt_irrefl _ hlt).elim⟩
      · rwa [← hw_p]
      · rw [hfp]; exact fourPeriod_self _ _ _ _

/-- If `w ≠ []` is a 2-way `{p, q}`-border that is a `pq`-border and `|p| = |q|`, then `w` and
`flp p q w` satisfy alternating four-periodic decompositions with parameters `a, a', b, b'` and
`ε : Bool`. -/
theorem four_pattern_lemma {p q w : List A} (hpq : p.length = q.length)
    (hw_ne : w ≠ []) (hw_b : IsBorder p q w) (hw_two : IsTwoWayBorder p q w) :
    ∃ (ε : Bool) (a a' b b' : List A),
      a.length = a'.length ∧ b.length = b'.length ∧ a ≠ [] ∧
      FourPeriod a a' b b' ε w ∧ FourPeriod a' a b' b ε (flp p q w) ∧
      (w.length < p.length →
        p = a' ++ b ++ w ∧ p = flp p q w ++ fourPeriodTail a a' b b' ε ∧
        q = a ++ b' ++ flp p q w ∧ q = w ++ fourPeriodTail a' a b' b ε ∧
        (b = [] ↔ p.length - w.length ∣ p.length)) :=
  four_pattern_lemma_aux p.length p q w le_rfl hpq hw_ne hw_b hw_two

private lemma cond_pflp_isPrefix_of_isPrefix {p q w z : List A} {d e : Bool}
    (hpq : p.length = q.length) (hwz : w <+: z) (hz : z <+: pickPair p q d) :
    cond e (pflp p q w) w <+: cond e (pflp p q z) z := by
  cases e
  · exact hwz
  · simp only [Bool.cond_true]
    have hw : w <+: pickPair p q d := hwz.trans hz
    rw [pflp_of_isPrefix_pickPair hw, pflp_of_isPrefix_pickPair hz, List.prefix_iff_eq_take,
      List.length_take, List.take_take]
    have h1 : min w.length (pickPair p q (!d)).length = w.length := by
      have := length_pickPair hpq (!d)
      have := length_pickPair hpq d
      have := hw.length_le
      exact Nat.min_eq_left (by omega)
    have h2 : min w.length z.length = w.length := Nat.min_eq_left hwz.length_le
    rw [h1, h2]

private lemma cond_sflp_isSuffix_of_isSuffix {p q w z : List A} {d e : Bool}
    (hpq : p.length = q.length) (hwz : w <:+ z) (hz : z <:+ pickPair p q d) :
    cond e (sflp p q w) w <:+ cond e (sflp p q z) z := by
  rw [← List.reverse_prefix]
  have h1 : (cond e (sflp p q w) w).reverse =
      cond e (pflp p.reverse q.reverse w.reverse) w.reverse := by
    cases e <;> simp
  have h2 : (cond e (sflp p q z) z).reverse =
      cond e (pflp p.reverse q.reverse z.reverse) z.reverse := by
    cases e <;> simp
  rw [h1, h2]
  have hz_rev : z.reverse <+: pickPair p.reverse q.reverse d := by
    rw [pickPair_reverse]
    exact List.reverse_prefix.mpr hz
  exact cond_pflp_isPrefix_of_isPrefix (by simp [hpq]) (List.reverse_prefix.mpr hwz) hz_rev

private lemma twoPeriodAlt_eq_of_length_eq {a b w₁ w₂ : List A}
    (hne : (a ++ b) ≠ []) (h₁ : TwoPeriodAlt a b w₁) (h₂ : TwoPeriodAlt a b w₂)
    (hlen : w₁.length = w₂.length) : w₁ = w₂ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  have hpos : 0 < (a ++ b).length := List.length_pos_of_ne_nil hne
  simp only [List.length_append, length_wordPow] at hlen ⊢
  have hk : k₁ = k₂ := nat_mul_eq_cancel_left (by simpa using hpos) (by omega)
  subst hk
  rfl

private lemma fourPeriod_eq_of_eq_params {a b w₁ w₂ : List A} {ε : Bool}
    (hne : (b ++ a) ≠ [])
    (h₁ : FourPeriod a a b b ε w₁) (h₂ : FourPeriod a a b b ε w₂)
    (hlen : w₁.length = w₂.length) : w₁ = w₂ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  have hpos : 0 < b.length + a.length + b.length + a.length := by
    have := List.length_pos_of_ne_nil hne
    simp only [List.length_append] at this
    omega
  simp only [List.length_append, length_wordPow] at hlen
  have hk : k₁ = k₂ := nat_mul_eq_cancel_left hpos (by omega)
  subst hk
  rfl

private theorem isUnifix_of_border_le {p q u y a_t w : List A}
    (hpq : p.length = q.length) (htwo_u : IsTwoWayBorder p q u)
    (br bs bt : Bool)
    (hflp_uy_w : flp p q u ++ y = a_t ++ w) (hlen_w : w.length = u.length)
    (hw_eq : w = cond (bs != br) u (flp p q u))
    (hy_suf_r : y <:+ pickPair p q br) (hu_suf_s : u <:+ pickPair p q bs)
    (hle : u.length ≤ y.length) : flp p q u = u := by
  have hw_suf_y : w <:+ y := by
    have h1 : w <:+ flp p q u ++ y := ⟨a_t, hflp_uy_w.symm⟩
    exact isSuffix_of_isSuffix_append_of_le h1 (List.suffix_append _ _) (by omega)
  have hy_suf_t : cond (br != bt) (sflp p q y) y <:+ pickPair p q bt := by
    have h1 := cond_sflp_isSuffix (b := br) (c := br != bt) hy_suf_r
    have hb_eq : (br != (br != bt)) = bt := by cases br <;> cases bt <;> rfl
    rwa [hb_eq] at h1
  have hu_suf_t : cond (bs != bt) (sflp p q u) u <:+ pickPair p q bt := by
    have h1 := cond_sflp_isSuffix (b := bs) (c := bs != bt) hu_suf_s
    have hb_eq : (bs != (bs != bt)) = bt := by cases bs <;> cases bt <;> rfl
    rwa [hb_eq] at h1
  have hu_suf_yt : cond (bs != bt) (sflp p q u) u <:+ cond (br != bt) (sflp p q y) y := by
    refine isSuffix_of_isSuffix_append_of_le hu_suf_t hy_suf_t ?_
    cases (bs != bt) <;> cases (br != bt) <;> simp [length_sflp hpq, hle]
  have hu_suf_y : cond (bs != br) (sflp p q u) u <:+ y := by
    have h1 := cond_sflp_isSuffix_of_isSuffix (e := br != bt) hpq hu_suf_yt hy_suf_t
    have h2 : cond (br != bt) (sflp p q (cond (bs != bt) (sflp p q u) u))
        (cond (bs != bt) (sflp p q u) u) = cond (bs != br) (sflp p q u) u := by
      rw [cond_sflp_cond_sflp hpq
        (by cases bs <;> [exact Or.inl hu_suf_s; exact Or.inr hu_suf_s]) (bs != bt) (br != bt)]
      have hx : ((bs != bt) != (br != bt)) = (bs != br) := by
        cases br <;> cases bs <;> cases bt <;> rfl
      rw [hx]
    have h3 : cond (br != bt) (sflp p q (cond (br != bt) (sflp p q y) y))
        (cond (br != bt) (sflp p q y) y) = y := by
      rw [cond_sflp_cond_sflp hpq
        (by cases br <;> [exact Or.inl hy_suf_r; exact Or.inr hy_suf_r]) (br != bt) (br != bt)]
      have hx : ((br != bt) != (br != bt)) = false := by cases (br != bt) <;> rfl
      rw [hx, Bool.cond_false]
    rwa [h2, h3] at h1
  have hsame : w = cond (bs != br) (sflp p q u) u := by
    rw [List.suffix_iff_eq_drop.mp hw_suf_y, List.suffix_iff_eq_drop.mp hu_suf_y, hlen_w]
    cases (bs != br) <;> simp [length_sflp hpq]
  rw [hw_eq] at hsame
  cases hbrs : (bs != br) <;> simp only [hbrs, Bool.cond_false, Bool.cond_true] at hsame
  · exact hsame
  · exact htwo_u.flp_eq_sflp.trans hsame.symm

private theorem isUnifix_of_border_gt_false {p q u y z : List A}
    (hc : IsCompatible p q) (hu_b : IsAnyBorder p q u) (bs : Bool)
    (hlen_u : (flp p q u).length = u.length) (hy_flp : y = sflp p q y)
    (hy_suf_u : y <:+ u) (hu_suf_s : u <:+ pickPair p q bs) (hz_suf_u : z <:+ u)
    (hz_ne : z ≠ []) (hz_lt : z.length < u.length) (hzy : u = z ++ y) :
    flp p q u = u := by
  have htwo_u : IsTwoWayBorder p q u := hc.isTwoWayBorder hu_b
  have hu_comp : IsCompatible u (flp p q u) := hc.isCompatible_border hu_b
  have hz_b : IsBorder u u z := ⟨hz_suf_u, ⟨y, hzy.symm⟩⟩
  have hfz_pre : flp u (flp p q u) z <+: flp p q u :=
    flp_isPrefix_pickPair (b := false) hz_b.isPrefix
  rcases hfz_pre with ⟨sy, hsy⟩
  have hsy_len : sy.length = y.length := by
    have := congrArg List.length hsy
    rw [List.length_append, length_flp hlen_u.symm, hlen_u] at this
    have := congrArg List.length hzy
    rw [List.length_append] at this
    omega
  have hsy_eq : sy = sflp p q y := by
    have hsy_suf : sy <:+ flp p q u := ⟨flp u (flp p q u) z, hsy⟩
    have hsy_suf_s' : sy <:+ pickPair p q (!bs) :=
      hsy_suf.trans (htwo_u.flp_isSuffix_pickPair hu_suf_s)
    have hys : y <:+ pickPair p q bs := hy_suf_u.trans hu_suf_s
    have hdrop : sy = (pickPair p q (!bs)).drop ((pickPair p q (!bs)).length - sy.length) :=
      List.suffix_iff_eq_drop.mp hsy_suf_s'
    rw [hdrop, hsy_len, sflp_of_isSuffix_pickPair hys]
  have hother_split : flp p q u = flp u (flp p q u) z ++ sflp p q y := by
    rw [← hsy_eq, hsy]
  have hz_two : IsTwoWayBorder u (flp p q u) z := hu_comp.isTwoWayBorder (Or.inl hz_b)
  obtain ⟨a, a', b, b', ha, hb, ha_ne, _, hu_alt, _, hfu_alt, hlt_fn⟩ :=
    two_pattern_lemma hlen_u.symm hz_ne hz_b hz_two
  obtain ⟨_, hu_zba, _, hfu_fzb'a', _⟩ := hlt_fn hz_lt
  have hy_ba : y = b ++ a := by
    have := hzy.symm.trans hu_zba
    rw [List.append_assoc] at this
    exact List.append_cancel_left this
  have hsy_b'a' : sflp p q y = b' ++ a' := by
    have := hother_split.symm.trans hfu_fzb'a'
    rw [List.append_assoc] at this
    exact List.append_cancel_left this
  have hba_eq : b ++ a = b' ++ a' := by rw [← hy_ba, ← hsy_b'a', ← hy_flp]
  obtain ⟨rfl, rfl⟩ := length_eq_cancel_of_append_eq hba_eq hb
  have hab_ne : a ++ b ≠ [] := by
    intro h
    have : a = [] := by
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      exact List.length_eq_zero_iff.mp (by omega)
    exact ha_ne this
  exact (twoPeriodAlt_eq_of_length_eq hab_ne hu_alt hfu_alt hlen_u.symm).symm

private theorem isUnifix_of_border_gt_true {p q u y z : List A}
    (hc : IsCompatible p q) (hu_b : IsAnyBorder p q u) (bs : Bool)
    (hlen_u : (flp p q u).length = u.length) (hy_flp : y = sflp p q y)
    (hy_suf_fu : y <:+ flp p q u) (hu_suf_s : u <:+ pickPair p q bs) (hz_suf_u : z <:+ u)
    (hz_ne : z ≠ []) (hz_lt : z.length < u.length) (hzy : flp p q u = z ++ y) :
    flp p q u = u := by
  have htwo_u : IsTwoWayBorder p q u := hc.isTwoWayBorder hu_b
  have hu_comp : IsCompatible u (flp p q u) := hc.isCompatible_border hu_b
  have hz_b : IsBorder u (flp p q u) z := ⟨hz_suf_u, ⟨y, hzy.symm⟩⟩
  have hfz_pre : flp u (flp p q u) z <+: u := flp_isPrefix_pickPair (b := true) hz_b.isPrefix
  rcases hfz_pre with ⟨sy, hsy⟩
  have hsy_len : sy.length = y.length := by
    have := congrArg List.length hsy
    rw [List.length_append, length_flp hlen_u.symm] at this
    have := congrArg List.length hzy
    rw [List.length_append, hlen_u] at this
    omega
  have hsy_eq : sy = sflp p q y := by
    have hsy_suf : sy <:+ u := ⟨flp u (flp p q u) z, hsy⟩
    have hsy_suf_s : sy <:+ pickPair p q bs := hsy_suf.trans hu_suf_s
    have hy_s' : y <:+ pickPair p q (!bs) := hy_suf_fu.trans (htwo_u.flp_isSuffix_pickPair hu_suf_s)
    rw [sflp_of_isSuffix_pickPair hy_s']
    have hb_not : (!(!bs)) = bs := by cases bs <;> rfl
    rw [hb_not, ← hsy_len]
    exact List.suffix_iff_eq_drop.mp hsy_suf_s
  have hother_split : u = flp u (flp p q u) z ++ sflp p q y := by
    rw [← hsy_eq, hsy]
  have hz_two : IsTwoWayBorder u (flp p q u) z := hu_comp.isTwoWayBorder (Or.inr (Or.inl hz_b))
  obtain ⟨ε, a, a', b, b', _, hb, ha_ne, hz_alt, hfz_alt, hlt_fn⟩ :=
    four_pattern_lemma hlen_u.symm hz_ne hz_b hz_two
  obtain ⟨_, hu_fz_tail, _, hfu_z_tail, _⟩ := hlt_fn hz_lt
  have hy_tail : y = fourPeriodTail a' a b' b ε :=
    List.append_cancel_left (hzy.symm.trans hfu_z_tail)
  have hsy_tail : sflp p q y = fourPeriodTail a a' b b' ε :=
    List.append_cancel_left (hother_split.symm.trans hu_fz_tail)
  have htail_eq : fourPeriodTail a a' b b' ε = fourPeriodTail a' a b' b ε := by
    rw [← hsy_tail, ← hy_tail, ← hy_flp]
  have heq_ab : a = a' ∧ b = b' := by
    cases ε <;> simp only [fourPeriodTail_false, fourPeriodTail_true] at htail_eq
    · exact ⟨(length_eq_cancel_of_append_eq htail_eq hb).2,
        (length_eq_cancel_of_append_eq htail_eq hb).1⟩
    · exact ⟨(length_eq_cancel_of_append_eq htail_eq hb.symm).2.symm,
        (length_eq_cancel_of_append_eq htail_eq hb.symm).1.symm⟩
  obtain ⟨rfl, rfl⟩ := heq_ab
  have hba_ne : b ++ a ≠ [] := by
    intro h
    have : a = [] := by
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      exact List.length_eq_zero_iff.mp (by omega)
    exact ha_ne this
  have hfz_eq : flp u (flp p q u) z = z :=
    fourPeriod_eq_of_eq_params hba_ne hfz_alt hz_alt (length_flp hlen_u.symm)
  calc flp p q u = z ++ fourPeriodTail a a b b ε := hfu_z_tail
    _ = flp u (flp p q u) z ++ fourPeriodTail a a b b ε := by rw [hfz_eq]
    _ = u := hu_fz_tail.symm

private theorem isUnifix_of_border_gt {p q u x y a_t w : List A}
    (hc : IsCompatible p q) (hy_ne : y ≠ []) (hu_b : IsAnyBorder p q u) (br bs : Bool)
    (hi : x ++ u ++ y = pickPair p q br)
    (hflp_uy_w : flp p q u ++ y = a_t ++ w) (hlen_w : w.length = u.length)
    (hw_eq : w = cond (bs != br) u (flp p q u))
    (hy_suf_r : y <:+ pickPair p q br) (hu_suf_s : u <:+ pickPair p q bs)
    (hlt : y.length < u.length) : flp p q u = u := by
  have hpq : p.length = q.length := hc.length_eq
  have htwo_u : IsTwoWayBorder p q u := hc.isTwoWayBorder hu_b
  have hlen_u : (flp p q u).length = u.length := length_flp hpq
  have hy_suf_w : y <:+ w := by
    have h1 : y <:+ flp p q u ++ y := List.suffix_append _ _
    have h2 : w <:+ flp p q u ++ y := ⟨a_t, hflp_uy_w.symm⟩
    exact isSuffix_of_isSuffix_append_of_le h1 h2 (by omega)
  have hu_suf_r : cond (bs != br) (flp p q u) u <:+ pickPair p q br := by
    rw [htwo_u.flp_eq_sflp]
    have h1 := cond_sflp_isSuffix (b := bs) (c := bs != br) hu_suf_s
    have hb_eq : (bs != (bs != br)) = br := by cases bs <;> cases br <;> rfl
    rwa [hb_eq] at h1
  have hy_suf_u_cond : y <:+ cond (bs != br) (flp p q u) u := by
    refine isSuffix_of_isSuffix_append_of_le hy_suf_r hu_suf_r ?_
    cases (bs != br) <;> simp [hlen_u, hlt.le]
  have hy_suf_u : y <:+ u ∧ y <:+ flp p q u := by
    rw [hw_eq] at hy_suf_w
    cases hbrs : (bs != br) <;>
      simp only [hbrs, Bool.cond_false, Bool.cond_true] at hy_suf_w hy_suf_u_cond
    · exact ⟨hy_suf_u_cond, hy_suf_w⟩
    · exact ⟨hy_suf_w, hy_suf_u_cond⟩
  have hy_flp : y = sflp p q y := by
    have hs1 : u <:+ pickPair p q bs := hu_suf_s
    have hs2 : flp p q u <:+ pickPair p q (!bs) := htwo_u.flp_isSuffix_pickPair hs1
    have hys1 : y <:+ pickPair p q bs := hy_suf_u.1.trans hs1
    have hys2 : y <:+ pickPair p q (!bs) := hy_suf_u.2.trans hs2
    have hyp : y <:+ p := by cases bs <;> assumption
    have hyq : y <:+ q := by cases bs <;> assumption
    rw [sflp_of_isSuffix_left hyp, ← List.suffix_iff_eq_drop.mp hyq]
  rcases hy_suf_u_cond with ⟨z, hz⟩
  have hcond_len : (cond (bs != br) (flp p q u) u).length = u.length := by
    cases (bs != br) <;> simp [hlen_u]
  have hz_len : z.length + y.length = u.length := by
    have := congrArg List.length hz
    rw [List.length_append] at this
    omega
  have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy_ne
  have hz_ne : z ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_lt : z.length < u.length := by omega
  have hzy_suf_r : z ++ y <:+ pickPair p q br := by rwa [hz]
  have huy_suf_r : u ++ y <:+ pickPair p q br := ⟨x, by simpa [List.append_assoc] using hi⟩
  have hzy_suf_uy : z ++ y <:+ u ++ y := by
    refine isSuffix_of_isSuffix_append_of_le hzy_suf_r huy_suf_r ?_
    simp only [List.length_append]; omega
  have hz_suf_u : z <:+ u := by
    rcases hzy_suf_uy with ⟨l, hl⟩
    rw [← List.append_assoc] at hl
    exact ⟨l, List.append_cancel_right hl⟩
  cases hbrs : (bs != br)
  · simp only [hbrs, Bool.cond_false] at hz
    exact isUnifix_of_border_gt_false hc hu_b bs hlen_u hy_flp hy_suf_u.1 hu_suf_s hz_suf_u
      hz_ne hz_lt hz.symm
  · simp only [hbrs, Bool.cond_true] at hz
    exact isUnifix_of_border_gt_true hc hu_b bs hlen_u hy_flp hy_suf_u.2 hu_suf_s hz_suf_u
      hz_ne hz_lt hz.symm

/-- Helper for `isUnifix_of_border` using boolean tags for membership in `{p, q}`. -/
private theorem isUnifix_of_border_aux {p q u x y : List A} (hc : IsCompatible p q)
    (hy_ne : y ≠ []) (hu_b : IsAnyBorder p q u) (br bs bt : Bool)
    (hi : x ++ u ++ y = pickPair p q br)
    (hii : x ++ u <:+ pickPair p q bs)
    (hiii : flp p q u ++ y <+: pickPair p q bt) :
    IsUnifix p q u := by
  by_cases hu_nil : u = []
  · subst hu_nil; exact isUnifix_nil p q
  have hpq : p.length = q.length := hc.length_eq
  have htwo_u : IsTwoWayBorder p q u := hc.isTwoWayBorder hu_b
  have hlen_u : (flp p q u).length = u.length := length_flp hpq
  have hlen_r : (x ++ u ++ y).length = p.length := by rw [hi, length_pickPair hpq]
  have hlen_t : (pickPair p q bt).length = p.length := length_pickPair hpq bt
  have hxu_pre_r : x ++ u <+: pickPair p q br := ⟨y, by simpa [List.append_assoc] using hi⟩
  have hxu_b : IsAnyBorder p q (x ++ u) :=
    isAnyBorder_iff_exists_pickPair.mpr ⟨bs, br, ⟨hii, hxu_pre_r⟩⟩
  have hxu_two : IsTwoWayBorder p q (x ++ u) := hc.isTwoWayBorder hxu_b
  have hflp_u_pre_t : flp p q u <+: pickPair p q bt :=
    (List.prefix_append (flp p q u) y).trans hiii
  have hxu_pre_t : cond (br != bt) (pflp p q (x ++ u)) (x ++ u) <+: pickPair p q bt := by
    have h1 := cond_pflp_isPrefix (b := br) (c := br != bt) hxu_pre_r
    have hb_eq : (br != (br != bt)) = bt := by cases br <;> cases bt <;> rfl
    rwa [hb_eq] at h1
  have hxu_len_t : (cond (br != bt) (pflp p q (x ++ u)) (x ++ u)).length = (x ++ u).length := by
    cases (br != bt) <;> simp [length_pflp hpq]
  have hflp_u_pre_xu_t : flp p q u <+: cond (br != bt) (pflp p q (x ++ u)) (x ++ u) :=
    isPrefix_of_isPrefix_append_of_le hflp_u_pre_t hxu_pre_t (by
      rw [hlen_u, hxu_len_t, List.length_append]; omega)
  have hxu_suf_t : cond (bs != bt) (sflp p q (x ++ u)) (x ++ u) <:+ pickPair p q bt := by
    have h1 := cond_sflp_isSuffix (b := bs) (c := bs != bt) hii
    have hb_eq : (bs != (bs != bt)) = bt := by cases bs <;> cases bt <;> rfl
    rwa [hb_eq] at h1
  have hxu_len_s : (cond (bs != bt) (sflp p q (x ++ u)) (x ++ u)).length = (x ++ u).length := by
    cases (bs != bt) <;> simp [length_sflp hpq]
  have h_ol : ∃ a c w : List A,
      flp p q u ++ y = a ++ w ∧
      cond (bs != bt) (sflp p q (x ++ u)) (x ++ u) = w ++ c ∧
      w.length = u.length := by
    rcases hiii with ⟨c, hc_eq⟩
    rcases hxu_suf_t with ⟨a, ha_eq⟩
    simp only [List.length_append] at hlen_r
    have hlen_a : a.length = p.length - (x.length + u.length) := by
      have := congrArg List.length ha_eq
      rw [List.length_append, hxu_len_s, hlen_t, List.length_append] at this
      omega
    have hle_a : a.length ≤ (flp p q u ++ y).length := by
      simp only [List.length_append, hlen_u]
      omega
    have ha_eq' : a ++ cond (bs != bt) (sflp p q (x ++ u)) (x ++ u) = (flp p q u ++ y) ++ c := by
      simpa [List.append_assoc] using ha_eq.trans hc_eq.symm
    obtain ⟨w, hw1, hw2⟩ := eq_of_append_eq_take_drop ha_eq' hle_a
    refine ⟨a, c, w, hw1, hw2, ?_⟩
    have := congrArg List.length hw1
    simp only [List.length_append, hlen_a, hlen_u] at this
    omega
  obtain ⟨a_t, c_t, w, hflp_uy_w, hxu_w, hlen_w⟩ := h_ol
  have hw_pre_z : w <+: cond (bs != bt) (pflp p q (x ++ u)) (x ++ u) := by
    rw [← hxu_two.2.symm]
    exact ⟨c_t, hxu_w.symm⟩
  have hz_pre_d : cond (bs != bt) (pflp p q (x ++ u)) (x ++ u) <+:
      pickPair p q (br != (bs != bt)) :=
    cond_pflp_isPrefix hxu_pre_r
  have hw_flip_pre : cond (bs != br) (pflp p q w) w <+:
      cond (br != bt) (pflp p q (x ++ u)) (x ++ u) := by
    have h1 := cond_pflp_isPrefix_of_isPrefix (e := bs != br) hpq hw_pre_z hz_pre_d
    have h2 : cond (bs != br) (pflp p q (cond (bs != bt) (pflp p q (x ++ u)) (x ++ u)))
        (cond (bs != bt) (pflp p q (x ++ u)) (x ++ u)) =
        cond (br != bt) (pflp p q (x ++ u)) (x ++ u) := by
      rw [cond_pflp_cond_pflp hpq (by cases br <;> [exact Or.inl hxu_pre_r; exact Or.inr hxu_pre_r])
        (bs != bt) (bs != br)]
      have hx : ((bs != bt) != (bs != br)) = (br != bt) := by
        cases br <;> cases bs <;> cases bt <;> rfl
      rw [hx]
    rwa [← h2]
  have hw_len_cond : (cond (bs != br) (pflp p q w) w).length = u.length := by
    cases (bs != br) <;> simp [length_pflp hpq, hlen_w]
  have hw_eq_flp_u : cond (bs != br) (pflp p q w) w = flp p q u := by
    have h1 := List.prefix_iff_eq_take.mp hw_flip_pre
    have h2 := List.prefix_iff_eq_take.mp hflp_u_pre_xu_t
    rw [hw_len_cond, ← hlen_u] at h1
    exact h1.trans h2.symm
  have hw_pre_d : w <+: pickPair p q (br != (bs != bt)) := hw_pre_z.trans hz_pre_d
  have hw_eq : w = cond (bs != br) (pflp p q (flp p q u)) (flp p q u) := by
    have hw_pq : w <+: p ∨ w <+: q := by
      cases hbit : (br != (bs != bt))
      · rw [hbit] at hw_pre_d; exact Or.inl hw_pre_d
      · rw [hbit] at hw_pre_d; exact Or.inr hw_pre_d
    have hself := cond_pflp_cond_pflp (u := w) hpq hw_pq (bs != br) (bs != br)
    have hxx : ((bs != br) != (bs != br)) = false := by cases (bs != br) <;> rfl
    rw [hxx, Bool.cond_false] at hself
    rw [← hw_eq_flp_u]
    exact hself.symm
  have hflp_flp_u : pflp p q (flp p q u) = u := htwo_u.flp_flp hpq
  rw [hflp_flp_u] at hw_eq
  have hy_suf_r : y <:+ pickPair p q br := ⟨x ++ u, hi⟩
  have hu_suf_s : u <:+ pickPair p q bs := by
    rcases hii with ⟨l, hl⟩
    exact ⟨l ++ x, by simpa [List.append_assoc] using hl⟩
  refine isUnifix_of_flp_eq hu_b htwo_u ?_
  rcases le_or_gt u.length y.length with hle | hlt
  · exact isUnifix_of_border_le hpq htwo_u br bs bt hflp_uy_w hlen_w hw_eq hy_suf_r hu_suf_s hle
  · exact isUnifix_of_border_gt hc hy_ne hu_b br bs hi hflp_uy_w hlen_w hw_eq hy_suf_r hu_suf_s hlt

/-- If `{p, q}` is compatible, `u` is a `{p, q}`-border, `y ≠ []`, `x ++ u ++ y ∈ {p, q}`,
`x ++ u` is a suffix of `p` or `q`, and `flp p q u ++ y` is a prefix of `p` or `q`, then `u` is a
`{p, q}`-unifix. -/
theorem isUnifix_of_border {p q u x y : List A} (hc : IsCompatible p q)
    (hy_ne : y ≠ []) (hu_b : IsAnyBorder p q u)
    (hi : InPair p q (x ++ u ++ y))
    (hii : x ++ u <:+ p ∨ x ++ u <:+ q)
    (hiii : flp p q u ++ y <+: p ∨ flp p q u ++ y <+: q) :
    IsUnifix p q u := by
  obtain ⟨br, hbr⟩ := inPair_iff_exists_pickPair.mp hi
  have hbs : ∃ bs : Bool, x ++ u <:+ pickPair p q bs := by
    rcases hii with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hbt : ∃ bt : Bool, flp p q u ++ y <+: pickPair p q bt := by
    rcases hiii with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨bs, hbs⟩ := hbs
  obtain ⟨bt, hbt⟩ := hbt
  exact isUnifix_of_border_aux hc hy_ne hu_b br bs bt hbr hbs hbt

/-- Right-handed variant: if `{p, q}` is compatible, `u` is a `{p, q}`-border, `y ≠ []`,
`x ++ u ++ y ∈ {p, q}`, `x ++ u` is a suffix of `p` or `q`, and `u ++ sflp p q y` is a prefix of
`p` or `q`, then `u` is a `{p, q}`-unifix. -/
theorem isUnifix_of_border_right {p q u x y : List A} (hc : IsCompatible p q)
    (hy_ne : y ≠ []) (hu_b : IsAnyBorder p q u)
    (hi : InPair p q (x ++ u ++ y))
    (hii : x ++ u <:+ p ∨ x ++ u <:+ q)
    (hiii : u ++ sflp p q y <+: p ∨ u ++ sflp p q y <+: q) :
    IsUnifix p q u := by
  by_cases hu_nil : u = []
  · subst hu_nil; exact isUnifix_nil p q
  have hpq : p.length = q.length := hc.length_eq
  have htwo_u : IsTwoWayBorder p q u := hc.isTwoWayBorder hu_b
  obtain ⟨br, hbr⟩ := inPair_iff_exists_pickPair.mp hi
  have hxu_pre_r : x ++ u <+: pickPair p q br := ⟨y, by simpa [List.append_assoc] using hbr⟩
  have hxu_b : IsAnyBorder p q (x ++ u) :=
    isAnyBorder_iff_suffix_and_prefix.mpr
      ⟨hii, by cases br <;> [exact Or.inl hxu_pre_r; exact Or.inr hxu_pre_r]⟩
  have hxu_two : IsTwoWayBorder p q (x ++ u) := hc.isTwoWayBorder hxu_b
  have hx_pre_r : x <+: pickPair p q br := (List.prefix_append x u).trans hxu_pre_r
  have hxu_len : (flp p q (x ++ u)).length = x.length + u.length := by
    rw [length_flp hpq, List.length_append]
  have hpx_pre : pflp p q x <+: flp p q (x ++ u) := by
    have hp1 : pflp p q x <+: pickPair p q (!br) := isPrefix_pflp_of_isPrefix_pickPair hx_pre_r
    have hp2 : flp p q (x ++ u) <+: pickPair p q (!br) := flp_isPrefix_pickPair hxu_pre_r
    exact isPrefix_of_isPrefix_append_of_le hp1 hp2 (by rw [length_pflp hpq, hxu_len]; omega)
  have hu_suf_xu : u <:+ x ++ u := List.suffix_append x u
  have hfu_suf : flp p q u <:+ flp p q (x ++ u) := by
    rcases hii with hp | hq
    · have hu_s : u <:+ p := hu_suf_xu.trans hp
      have hs1 : flp p q u <:+ q := htwo_u.flp_isSuffix_pickPair (b := false) hu_s
      have hs2 : flp p q (x ++ u) <:+ q := hxu_two.flp_isSuffix_pickPair (b := false) hp
      exact isSuffix_of_isSuffix_append_of_le hs1 hs2 (by rw [length_flp hpq, hxu_len]; omega)
    · have hu_s : u <:+ q := hu_suf_xu.trans hq
      have hs1 : flp p q u <:+ p := htwo_u.flp_isSuffix_pickPair (b := true) hu_s
      have hs2 : flp p q (x ++ u) <:+ p := hxu_two.flp_isSuffix_pickPair (b := true) hq
      exact isSuffix_of_isSuffix_append_of_le hs1 hs2 (by rw [length_flp hpq, hxu_len]; omega)
  have hfxu_split : flp p q (x ++ u) = pflp p q x ++ flp p q u := by
    rcases hpx_pre with ⟨suf, hsuf⟩
    have hsuf_len : suf.length = u.length := by
      have := congrArg List.length hsuf
      rw [List.length_append, length_pflp hpq, hxu_len] at this
      omega
    have hsuf_eq : suf = flp p q u := by
      have hsuf_suf : suf <:+ flp p q (x ++ u) := ⟨pflp p q x, hsuf⟩
      rw [List.suffix_iff_eq_drop.mp hsuf_suf, List.suffix_iff_eq_drop.mp hfu_suf, hsuf_len]
      simp only [length_flp hpq]
    rw [← hsuf, hsuf_eq]
  have hsy_ne : sflp p q y ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, length_sflp hpq]
    exact List.length_pos_of_ne_nil hy_ne
  have hfu_b : IsAnyBorder p q (flp p q u) := (htwo_u.flp_isTwoWayBorder hpq).1
  have hi' : InPair p q (pflp p q x ++ flp p q u ++ sflp p q y) := by
    have hr' : pickPair p q (!br) = flp p q (x ++ u) ++ sflp p q y := by
      have hr1 := pickPair_eq_pflp_mflp_sflp hpq (α := x ++ u) (β := []) (γ := y)
        (by simpa using hbr)
      rw [mflp_nil_mid, List.append_nil] at hr1
      exact hr1
    rw [hfxu_split] at hr'
    exact hr' ▸ inPair_pickPair p q (!br)
  have hii' : pflp p q x ++ flp p q u <:+ p ∨ pflp p q x ++ flp p q u <:+ q := by
    rw [← hfxu_split]
    rcases hii with hp | hq
    · exact Or.inr (hxu_two.flp_isSuffix_pickPair (b := false) hp)
    · exact Or.inl (hxu_two.flp_isSuffix_pickPair (b := true) hq)
  have hiii' : flp p q (flp p q u) ++ sflp p q y <+: p ∨
      flp p q (flp p q u) ++ sflp p q y <+: q := by
    simpa [htwo_u.flp_flp hpq] using hiii
  have hfu_unifix := isUnifix_of_border hc hsy_ne hfu_b hi' hii' hiii'
  have heq : flp p q u = u := by
    have := hfu_unifix.flp_eq
    rw [htwo_u.flp_flp hpq] at this
    exact this.symm
  rwa [heq] at hfu_unifix

end CompatibleBordersAndPatterns

end Papers.arxiv_2610_31967
