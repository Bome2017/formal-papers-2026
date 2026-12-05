module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Zone Theorem for Arbitrary Planar Line Arrangements

This module proves the 2D Zone Theorem (`de Berg et al., Theorem 8.5`; `main.tex:434`) for
arbitrary finite sets of distinct lines in `ℝ²`, without any general-position assumption (allowing
arbitrary concurrent and parallel lines):

* `zone_facet_sum_le`: for any finite set `L` of distinct lines in `ℝ²` and any non-vertical line
  `ℓ₀` not equal (as a point set) to any line in `L`, the number of `(cell, facet)` pairs over all
  cells of `𝒜(L)` in the zone of `ℓ₀` is at most `10 * L.card + 2`.

## Main definitions

* `lineSat`, `lineSatClosed`: strict and closed half-plane membership determined by a sign bit.
* `ArrCellNonempty`, `ArrIsFacet`, `ArrInZone`: pure algebraic characterizations of nonempty cells,
  1D facets, and zone membership in a line arrangement.

## Main results

* `zone_facet_sum_le`: 2D Zone Theorem `≤ 10 * L.card + 2`.
-/

public section

namespace Papers.arxiv_2604_23330

/-! ### Part 1: Normalized non-horizontal lines and upper-half-plane left-facet induction -/

/-- A non-horizontal line `x = x0 + mu * y` in `ℝ²`. -/
@[ext]
structure NonHorizLine where
  /-- `x`-intercept where the line crosses `{y = 0}`. -/
  x0 : ℝ
  /-- Inverse slope `dx / dy` (so `mu = 0` is a vertical line `x = x0`). -/
  mu : ℝ

/-- Signed horizontal offset `x - (x0 + mu * y)`. -/
@[expose] def NonHorizLine.eval (ℓ : NonHorizLine) (p : Pt) : ℝ :=
  p 0 - (ℓ.x0 + ℓ.mu * p 1)

/-- Strict side satisfaction (`true` = right `eval > 0`, `false` = left `eval < 0`). -/
@[expose] def nhSat (b : Bool) (ℓ : NonHorizLine) (p : Pt) : Prop :=
  if b then 0 < ℓ.eval p else ℓ.eval p < 0

/-- Closed side satisfaction (`true` = `eval ≥ 0`, `false` = `eval ≤ 0`). -/
@[expose] def nhSatClosed (b : Bool) (ℓ : NonHorizLine) (p : Pt) : Prop :=
  if b then 0 ≤ ℓ.eval p else ℓ.eval p ≤ 0

/-- Cell nonemptiness in the open upper half-plane `H⁺ = {y > 0}`. -/
private def NHCellNonempty (L : Finset NonHorizLine) (σ : L → Bool) : Prop :=
  ∃ p : Pt, 0 < p 1 ∧ ∀ ℓ : L, nhSat (σ ℓ) ℓ.1 p

/-- Cell closure touches the `x`-axis `{y = 0}`. -/
private def NHTouchesAxis (L : Finset NonHorizLine) (σ : L → Bool) : Prop :=
  ∃ x : ℝ, ∀ ℓ : L, nhSatClosed (σ ℓ) ℓ.1 (mkPt x 0)

/-- Line `ℓ ∈ L` is a left-bounding 1D facet of cell `σ` in `H⁺ = {y > 0}`. -/
private def NHIsLeftFacet (L : Finset NonHorizLine) (σ : L → Bool) (ℓ : L) : Prop :=
  σ ℓ = true ∧ ∃ p : Pt, 0 < p 1 ∧ ℓ.1.eval p = 0 ∧
    ∀ ℓ' : L, ℓ' ≠ ℓ → nhSat (σ ℓ') ℓ'.1 p

/-- Lexicographic order on `NonHorizLine`: `(x0, mu)`. -/
private def nhLexLe (a b : NonHorizLine) : Prop :=
  a.x0 < b.x0 ∨ (a.x0 = b.x0 ∧ a.mu ≤ b.mu)

private theorem nhLexLe_total (a b : NonHorizLine) : nhLexLe a b ∨ nhLexLe b a := by
  rcases lt_trichotomy a.x0 b.x0 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.mu b.mu with hm | hm
    · exact Or.inl (Or.inr ⟨h, hm⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hm⟩)
  · exact Or.inr (Or.inl h)

private theorem nhLexLe_trans {a b c : NonHorizLine} (h1 : nhLexLe a b) (h2 : nhLexLe b c) :
    nhLexLe a c := by
  rcases h1 with h1 | ⟨e1, m1⟩ <;> rcases h2 with h2 | ⟨e2, m2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, m1.trans m2⟩

private theorem exists_nhLexMax (L : Finset NonHorizLine) (hne : L.Nonempty) :
    ∃ ℓ ∈ L, ∀ ℓ' ∈ L, nhLexLe ℓ' ℓ := by
  induction L using Finset.cons_induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hmax⟩ := ih hs
      rcases nhLexLe_total a b with hab | hba
      · refine ⟨b, Finset.mem_cons_of_mem hb, fun x hx ↦ ?_⟩
        rcases Finset.mem_cons.1 hx with rfl | hxs
        · exact hab
        · exact hmax x hxs
      · refine ⟨a, Finset.mem_cons_self _ _, fun x hx ↦ ?_⟩
        rcases Finset.mem_cons.1 hx with rfl | hxs
        · exact Or.inr ⟨rfl, le_rfl⟩
        · exact nhLexLe_trans (hmax x hxs) hba
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, Finset.mem_cons_self _ _, fun x hx ↦ by
        simp only [Finset.mem_cons, Finset.notMem_empty, or_false] at hx
        subst hx; exact Or.inr ⟨rfl, le_rfl⟩⟩

/-- **Key Lemma (Claim B)**: If `ℓ* ∈ L` is lexicographically maximum in `L`, then any cell `σ`
of `L` in `H⁺` touching `{y = 0}` with `σ ℓ* = true` must be `true` on every line in `L`. -/
private theorem nh_eq_const_true_of_lexMax {L : Finset NonHorizLine} {ℓStar : NonHorizLine}
    (hmem : ℓStar ∈ L) (hmax : ∀ ℓ ∈ L, nhLexLe ℓ ℓStar)
    {σ : L → Bool} (hne : NHCellNonempty L σ) (htouch : NHTouchesAxis L σ)
    (hstar : σ ⟨ℓStar, hmem⟩ = true) :
    σ = fun _ ↦ true := by
  funext ⟨ℓ, hℓ⟩
  by_cases heq : ℓ = ℓStar
  · subst heq; exact hstar
  · obtain ⟨q, hqy, hq⟩ := hne
    obtain ⟨x0, hx0⟩ := htouch
    have hqStar : 0 < ℓStar.eval q := by
      have h1 := hq ⟨ℓStar, hmem⟩
      simp only [hstar, nhSat, ↓reduceIte] at h1; exact h1
    have hxStar : 0 ≤ ℓStar.eval (mkPt x0 0) := by
      have h1 := hx0 ⟨ℓStar, hmem⟩
      simp only [hstar, nhSatClosed, ↓reduceIte] at h1; exact h1
    simp only [NonHorizLine.eval, mkPt_zero, mkPt_one, mul_zero, add_zero, sub_nonneg] at hxStar
    rcases hmax ℓ hℓ with hlt | ⟨hx_eq, hmu_le⟩
    · have hpos : 0 < ℓ.eval (mkPt x0 0) := by
        simp only [NonHorizLine.eval, mkPt_zero, mkPt_one, mul_zero, add_zero]; linarith
      have hcl := hx0 ⟨ℓ, hℓ⟩
      cases hb : σ ⟨ℓ, hℓ⟩
      · simp only [hb, nhSatClosed, Bool.false_eq_true, ↓reduceIte] at hcl; linarith
      · rfl
    · have hmu_lt : ℓ.mu < ℓStar.mu :=
        lt_of_le_of_ne hmu_le fun hm ↦ heq (NonHorizLine.ext hx_eq hm)
      have hpos : 0 < ℓ.eval q := by
        simp only [NonHorizLine.eval] at hqStar ⊢; nlinarith
      have hqℓ := hq ⟨ℓ, hℓ⟩
      cases hb : σ ⟨ℓ, hℓ⟩
      · simp only [hb, nhSat, Bool.false_eq_true, ↓reduceIte] at hqℓ; linarith
      · rfl

/-- **Key Lemma (Collision Uniqueness)**: For `ℓStar` lex-maximum in `L`, at most one other line
`ℓ ∈ L \ {ℓStar}` can be a left-facet on both sides of `ℓStar` inside the unique cell
`σ₀ = const true` on `L \ {ℓStar}`. -/
private theorem nh_collision_unique {L : Finset NonHorizLine} {ℓStar : NonHorizLine}
    (hmem : ℓStar ∈ L) (hmax : ∀ ℓ ∈ L, nhLexLe ℓ ℓStar)
    {ℓ₁ ℓ₂ : L} (h₁ne : ℓ₁.1 ≠ ℓStar) (h₂ne : ℓ₂.1 ≠ ℓStar)
    {σ₁f σ₁t σ₂f σ₂t : L → Bool}
    (h1f_eq : ∀ x : L, x.1 ≠ ℓStar → σ₁f x = true) (h1f_s : σ₁f ⟨ℓStar, hmem⟩ = false)
    (h1t_eq : ∀ x : L, x.1 ≠ ℓStar → σ₁t x = true) (h1t_s : σ₁t ⟨ℓStar, hmem⟩ = true)
    (h2f_eq : ∀ x : L, x.1 ≠ ℓStar → σ₂f x = true) (h2f_s : σ₂f ⟨ℓStar, hmem⟩ = false)
    (h2t_eq : ∀ x : L, x.1 ≠ ℓStar → σ₂t x = true) (h2t_s : σ₂t ⟨ℓStar, hmem⟩ = true)
    (hf1f : NHIsLeftFacet L σ₁f ℓ₁) (hf1t : NHIsLeftFacet L σ₁t ℓ₁)
    (hf2f : NHIsLeftFacet L σ₂f ℓ₂) (hf2t : NHIsLeftFacet L σ₂t ℓ₂) :
    ℓ₁ = ℓ₂ := by
  by_contra h12
  have mkCross : ∀ (ℓ : L), ℓ.1 ≠ ℓStar →
      ∀ (σf σt : L → Bool),
        (∀ x : L, x.1 ≠ ℓStar → σf x = true) → σf ⟨ℓStar, hmem⟩ = false →
        (∀ x : L, x.1 ≠ ℓStar → σt x = true) → σt ⟨ℓStar, hmem⟩ = true →
        NHIsLeftFacet L σf ℓ → NHIsLeftFacet L σt ℓ →
        ∃ y : ℝ, 0 < y ∧ ℓ.1.eval (mkPt (ℓStar.x0 + ℓStar.mu * y) y) = 0 ∧
          ∀ x : L, x.1 ≠ ℓStar → x ≠ ℓ → 0 < x.1.eval (mkPt (ℓStar.x0 + ℓStar.mu * y) y) := by
    intro ℓ hℓne σf σt hfe hfs hte hts ⟨_, pf, hpfy, hpf0, hpf⟩ ⟨_, pt, hpty, hpt0, hpt⟩
    have hpfS : ℓStar.eval pf < 0 := by
      have h1 := hpf ⟨ℓStar, hmem⟩ (fun h ↦ hℓne (congrArg Subtype.val h).symm)
      simp only [hfs, nhSat, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
    have hptS : 0 < ℓStar.eval pt := by
      have h1 := hpt ⟨ℓStar, hmem⟩ (fun h ↦ hℓne (congrArg Subtype.val h).symm)
      simp only [hts, nhSat, ↓reduceIte] at h1; exact h1
    set denom := ℓStar.eval pt - ℓStar.eval pf
    have hdenom : 0 < denom := by linarith
    set t := (-ℓStar.eval pf) / denom
    have ht0 : 0 < t := div_pos (by linarith) hdenom
    have ht1 : t < 1 := (div_lt_one hdenom).2 (by linarith)
    set r : Pt := (1 - t) • pf + t • pt
    have hry : 0 < r 1 := by
      simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    have heval_lin : ∀ (m : NonHorizLine), m.eval r = (1 - t) * m.eval pf + t * m.eval pt := by
      intro m; simp only [NonHorizLine.eval, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hrS : ℓStar.eval r = 0 := by
      have hd0 : ℓStar.eval pt - ℓStar.eval pf ≠ 0 := hdenom.ne'
      rw [heval_lin]; dsimp only [t, denom]; field_simp [hd0]; ring
    have hr_eq : r = mkPt (ℓStar.x0 + ℓStar.mu * r 1) (r 1) := by
      apply pt_ext
      · simp only [mkPt_zero]; simp only [NonHorizLine.eval] at hrS; linarith
      · simp only [mkPt_one]
    refine ⟨r 1, hry, ?_, ?_⟩
    · rw [← hr_eq, heval_lin, hpf0, hpt0]; ring
    · intro x hxS hxℓ
      rw [← hr_eq, heval_lin]
      have h1 : 0 < x.1.eval pf := by
        have hx := hpf x hxℓ
        simp only [hfe x hxS, nhSat, ↓reduceIte] at hx; exact hx
      have h2 : 0 < x.1.eval pt := by
        have hx := hpt x hxℓ
        simp only [hte x hxS, nhSat, ↓reduceIte] at hx; exact hx
      nlinarith
  obtain ⟨y₁, hy₁, h1_at_1, h1_pos⟩ := mkCross ℓ₁ h₁ne σ₁f σ₁t h1f_eq h1f_s h1t_eq h1t_s hf1f hf1t
  obtain ⟨y₂, hy₂, h2_at_2, h2_pos⟩ := mkCross ℓ₂ h₂ne σ₂f σ₂t h2f_eq h2f_s h2t_eq h2t_s hf2f hf2t
  have h1_at_2 : 0 < ℓ₁.1.eval (mkPt (ℓStar.x0 + ℓStar.mu * y₂) y₂) := h2_pos ℓ₁ h₁ne h12
  have h2_at_1 : 0 < ℓ₂.1.eval (mkPt (ℓStar.x0 + ℓStar.mu * y₁) y₁) :=
    h1_pos ℓ₂ h₂ne (Ne.symm h12)
  have hlt_ord : ∀ (a : L), a.1 ≠ ℓStar → ∀ (ya yb : ℝ), 0 < ya → 0 < yb →
      a.1.eval (mkPt (ℓStar.x0 + ℓStar.mu * ya) ya) = 0 →
      0 < a.1.eval (mkPt (ℓStar.x0 + ℓStar.mu * yb) yb) → yb < ya := by
    intro a hane ya yb hya hyb h0 hpos
    simp only [NonHorizLine.eval, mkPt_zero, mkPt_one] at h0 hpos
    have hx_ge : a.1.x0 ≤ ℓStar.x0 := by
      rcases hmax a.1 a.2 with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hslope_neg : ℓStar.mu - a.1.mu < 0 := by
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hx_ge with hlt | heq
      · nlinarith
      · have hmu_lt : a.1.mu < ℓStar.mu := by
          rcases hmax a.1 a.2 with h | ⟨_, hm⟩
          · linarith
          · exact lt_of_le_of_ne hm fun hm' ↦ hane (NonHorizLine.ext heq hm')
        nlinarith
    have hdiff : (ℓStar.mu - a.1.mu) * (yb - ya) > 0 := by linarith
    nlinarith
  have h21 : y₂ < y₁ := hlt_ord ℓ₁ h₁ne y₁ y₂ hy₁ hy₂ h1_at_1 h1_at_2
  have h12' : y₁ < y₂ := hlt_ord ℓ₂ h₂ne y₂ y₁ hy₂ hy₁ h2_at_2 h2_at_1
  linarith

/-- **Upper-half-plane left-facet bound (pure non-horizontal lines)**:
For any finite set `L` of non-horizontal lines, at most `2 * L.card` pairs `(σ, ℓ)` satisfy
`NHCellNonempty`, `NHTouchesAxis`, and `NHIsLeftFacet`. -/
private theorem nh_leftFacet_card_le (L : Finset NonHorizLine)
    [DecidablePred fun p : (L → Bool) × L ↦
      NHCellNonempty L p.1 ∧ NHTouchesAxis L p.1 ∧ NHIsLeftFacet L p.1 p.2]
    [Fintype ((L → Bool) × L)] :
    (Finset.univ.filter fun p : (L → Bool) × L ↦
      NHCellNonempty L p.1 ∧ NHTouchesAxis L p.1 ∧ NHIsLeftFacet L p.1 p.2).card ≤ 2 * L.card := by
  classical
  suffices hmain : ∀ (M : Finset NonHorizLine),
      (Finset.univ.filter fun p : (M → Bool) × M ↦
        NHCellNonempty M p.1 ∧ NHTouchesAxis M p.1 ∧ NHIsLeftFacet M p.1 p.2).card ≤ 2 * M.card by
    convert hmain L using 2; ext x; simp
  intro L
  induction hn : L.card generalizing L with
  | zero =>
    have hL : L = ∅ := Finset.card_eq_zero.1 hn
    subst hL
    have hempty : (Finset.univ.filter fun p : ((∅ : Finset NonHorizLine) → Bool) ×
        (∅ : Finset NonHorizLine) ↦
        NHCellNonempty ∅ p.1 ∧ NHTouchesAxis ∅ p.1 ∧ NHIsLeftFacet ∅ p.1 p.2) = ∅ := by
      ext ⟨_, ⟨ℓ, hℓ⟩⟩; simp at hℓ
    rw [hempty]; simp
  | succ m ih =>
    have hne : L.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨ℓStar, hStar, hmax⟩ := exists_nhLexMax L hne
    set L' : Finset NonHorizLine := L.erase ℓStar
    have hL'card : L'.card = m := by rw [Finset.card_erase_of_mem hStar]; omega
    have hih := ih L' hL'card
    set S := Finset.univ.filter fun p : (L → Bool) × L ↦
      NHCellNonempty L p.1 ∧ NHTouchesAxis L p.1 ∧ NHIsLeftFacet L p.1 p.2
    set S' := Finset.univ.filter fun p : (L' → Bool) × L' ↦
      NHCellNonempty L' p.1 ∧ NHTouchesAxis L' p.1 ∧ NHIsLeftFacet L' p.1 p.2
    set S_star := S.filter fun p ↦ p.2.1 = ℓStar
    set S_false := S.filter fun p ↦ p.2.1 ≠ ℓStar ∧ p.1 ⟨ℓStar, hStar⟩ = false
    set S_true := S.filter fun p ↦ p.2.1 ≠ ℓStar ∧ p.1 ⟨ℓStar, hStar⟩ = true
    have hS_sub : S ⊆ S_star ∪ (S_false ∪ S_true) := by
      intro p hp
      simp only [Finset.mem_union, S_star, S_false, S_true, Finset.mem_filter]
      by_cases h2 : p.2.1 = ℓStar
      · exact Or.inl ⟨hp, h2⟩
      · cases hb : p.1 ⟨ℓStar, hStar⟩
        · exact Or.inr (Or.inl ⟨hp, h2, rfl⟩)
        · exact Or.inr (Or.inr ⟨hp, h2, rfl⟩)
    have hStar_card : S_star.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
      simp only [S_star, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha2 : a.2 = ⟨ℓStar, hStar⟩ := Subtype.ext ha.2
      have hb2 : b.2 = ⟨ℓStar, hStar⟩ := Subtype.ext hb.2
      have ha_s : a.1 ⟨ℓStar, hStar⟩ = true := ha2 ▸ ha.1.2.2.1
      have hb_s : b.1 ⟨ℓStar, hStar⟩ = true := hb2 ▸ hb.1.2.2.1
      have ha1 := nh_eq_const_true_of_lexMax hStar hmax ha.1.1 ha.1.2.1 ha_s
      have hb1 := nh_eq_const_true_of_lexMax hStar hmax hb.1.1 hb.1.2.1 hb_s
      exact Prod.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
    have mem_L'_of_ne : ∀ x : L, x.1 ≠ ℓStar → x.1 ∈ L' := fun x hx ↦
      Finset.mem_erase.2 ⟨hx, x.2⟩
    let restr : (L → Bool) → (L' → Bool) := fun σ x ↦ σ ⟨x.1, (Finset.mem_erase.1 x.2).2⟩
    have hrestr_mem : ∀ (p : (L → Bool) × L) (hp : p ∈ S) (hne2 : p.2.1 ≠ ℓStar),
        (restr p.1, (⟨p.2.1, mem_L'_of_ne p.2 hne2⟩ : L')) ∈ S' := by
      intro ⟨σ, ℓ⟩ hp hne2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨q, hqy, hq⟩ := hp.1
        exact ⟨q, hqy, fun x ↦ hq ⟨x.1, (Finset.mem_erase.1 x.2).2⟩⟩
      · obtain ⟨x0, hx0⟩ := hp.2.1
        exact ⟨x0, fun x ↦ hx0 ⟨x.1, (Finset.mem_erase.1 x.2).2⟩⟩
      · obtain ⟨hσℓ, q, hqy, hq0, hq⟩ := hp.2.2
        refine ⟨hσℓ, q, hqy, hq0, fun x hx ↦ hq ⟨x.1, (Finset.mem_erase.1 x.2).2⟩ ?_⟩
        intro heq
        have hval : x.1 = ℓ.1 := congrArg Subtype.val heq
        exact hx (Subtype.ext hval)
    set imgFalse : Finset ((L' → Bool) × L') :=
      S_false.attach.image fun ⟨p, hp⟩ ↦
        (restr p.1, ⟨p.2.1, mem_L'_of_ne p.2 (Finset.mem_filter.1 hp).2.1⟩)
    set S_true_coll := S_true.filter fun p ↦
      ∃ hp : p.2.1 ≠ ℓStar, (restr p.1, ⟨p.2.1, mem_L'_of_ne p.2 hp⟩) ∈ imgFalse
    set S_true_disj := S_true.filter fun p ↦
      ¬∃ hp : p.2.1 ≠ ℓStar, (restr p.1, ⟨p.2.1, mem_L'_of_ne p.2 hp⟩) ∈ imgFalse
    have htrue_sub : S_true ⊆ S_true_coll ∪ S_true_disj := by
      intro p hp
      simp only [Finset.mem_union, S_true_coll, S_true_disj, Finset.mem_filter]
      by_cases hc : ∃ h : p.2.1 ≠ ℓStar, (restr p.1, ⟨p.2.1, mem_L'_of_ne p.2 h⟩) ∈ imgFalse
      · exact Or.inl ⟨hp, hc⟩
      · exact Or.inr ⟨hp, hc⟩
    have hcoll_card : S_true_coll.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
      simp only [S_true_coll, S_true, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha1 := nh_eq_const_true_of_lexMax hStar hmax ha.1.1.1 ha.1.1.2.1 ha.1.2.2
      have hb1 := nh_eq_const_true_of_lexMax hStar hmax hb.1.1.1 hb.1.1.2.1 hb.1.2.2
      obtain ⟨ha_ne, ha_img⟩ := ha.2
      obtain ⟨hb_ne, hb_img⟩ := hb.2
      simp only [imgFalse, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at ha_img hb_img
      obtain ⟨af, haf_mem, haf_eq⟩ := ha_img
      obtain ⟨bf, hbf_mem, hbf_eq⟩ := hb_img
      simp only [S_false, S, Finset.mem_filter, Finset.mem_univ, true_and] at haf_mem hbf_mem
      have haf_r : restr af.1 = restr a.1 := congrArg Prod.fst haf_eq
      have hbf_r : restr bf.1 = restr b.1 := congrArg Prod.fst hbf_eq
      have haf_l : af.2 = a.2 := Subtype.ext (congrArg (fun p ↦ p.2.1) haf_eq)
      have hbf_l : bf.2 = b.2 := Subtype.ext (congrArg (fun p ↦ p.2.1) hbf_eq)
      have haf_true : ∀ x : L, x.1 ≠ ℓStar → af.1 x = true := by
        intro x hx
        have h1 := congrFun haf_r ⟨x.1, mem_L'_of_ne x hx⟩
        have h2 : a.1 x = true := congrFun ha1 x
        simpa [restr, h2] using h1
      have hbf_true : ∀ x : L, x.1 ≠ ℓStar → bf.1 x = true := by
        intro x hx
        have h1 := congrFun hbf_r ⟨x.1, mem_L'_of_ne x hx⟩
        have h2 : b.1 x = true := congrFun hb1 x
        simpa [restr, h2] using h1
      have ha2_eq : a.2 = b.2 :=
        nh_collision_unique hStar hmax ha_ne hb_ne
          haf_true haf_mem.2.2 (fun x _ ↦ congrFun ha1 x) ha.1.2.2
          hbf_true hbf_mem.2.2 (fun x _ ↦ congrFun hb1 x) hb.1.2.2
          (haf_l ▸ haf_mem.1.2.2) ha.1.1.2.2
          (hbf_l ▸ hbf_mem.1.2.2) hb.1.1.2.2
      exact Prod.ext (ha1.trans hb1.symm) ha2_eq
    have hfd_card : (S_false ∪ S_true_disj).card ≤ S'.card := by
      set U := S_false ∪ S_true_disj
      have hne_U : ∀ p ∈ U, p.2.1 ≠ ℓStar := by
        intro p hp
        rcases Finset.mem_union.1 hp with h | h
        · exact (Finset.mem_filter.1 h).2.1
        · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2.1
      have hS_U : ∀ p ∈ U, p ∈ S := by
        intro p hp
        rcases Finset.mem_union.1 hp with h | h
        · exact (Finset.mem_filter.1 h).1
        · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
      let f : {p // p ∈ U} → (L' → Bool) × L' := fun ⟨p, hp⟩ ↦
        (restr p.1, ⟨p.2.1, mem_L'_of_ne p.2 (hne_U p hp)⟩)
      have hf_inj : Function.Injective f := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
        apply Subtype.ext
        have h2 : a.2 = b.2 := Subtype.ext (congrArg (fun x ↦ x.2.1) heq)
        have hr : restr a.1 = restr b.1 := congrArg Prod.fst heq
        have hstar_eq : a.1 ⟨ℓStar, hStar⟩ = b.1 ⟨ℓStar, hStar⟩ := by
          rcases Finset.mem_union.1 ha with haF | haT <;>
            rcases Finset.mem_union.1 hb with hbF | hbT
          · rw [(Finset.mem_filter.1 haF).2.2, (Finset.mem_filter.1 hbF).2.2]
          · exfalso
            have hnot := (Finset.mem_filter.1 hbT).2
            exact hnot ⟨hne_U b hb,
              Finset.mem_image.2 ⟨⟨a, haF⟩, Finset.mem_attach _ _, heq⟩⟩
          · exfalso
            have hnot := (Finset.mem_filter.1 haT).2
            exact hnot ⟨hne_U a ha,
              Finset.mem_image.2 ⟨⟨b, hbF⟩, Finset.mem_attach _ _, heq.symm⟩⟩
          · rw [(Finset.mem_filter.1 (Finset.mem_filter.1 haT).1).2.2,
              (Finset.mem_filter.1 (Finset.mem_filter.1 hbT).1).2.2]
        have h1 : a.1 = b.1 := by
          funext x
          by_cases hx : x.1 = ℓStar
          · have : x = ⟨ℓStar, hStar⟩ := Subtype.ext hx
            rw [this, hstar_eq]
          · exact congrFun hr ⟨x.1, mem_L'_of_ne x hx⟩
        exact Prod.ext h1 h2
      have hsub_img : U.attach.image f ⊆ S' := by
        intro y hy
        obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact hrestr_mem p (hS_U p hp) (hne_U p hp)
      calc U.card = U.attach.card := Finset.card_attach.symm
        _ = (U.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ S'.card := Finset.card_le_card hsub_img
    have hS_sub2 : S ⊆ S_star ∪ (S_true_coll ∪ (S_false ∪ S_true_disj)) := by
      intro p hp
      rcases Finset.mem_union.1 (hS_sub hp) with h | h
      · exact Finset.mem_union_left _ h
      · rcases Finset.mem_union.1 h with hf | ht
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hf))
        · rcases Finset.mem_union.1 (htrue_sub ht) with hc | hd
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hc)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hd))
    have hc1 := Finset.card_le_card hS_sub2
    have hc2 := Finset.card_union_le S_star (S_true_coll ∪ (S_false ∪ S_true_disj))
    have hc3 := Finset.card_union_le S_true_coll (S_false ∪ S_true_disj)
    omega

/-- **Upper-half-plane cell count (pure non-horizontal lines)**:
At most `L.card + 1` cells of `L` in `H⁺ = {y > 0}` touch `{y = 0}`. -/
private theorem nh_touching_cells_card_le (L : Finset NonHorizLine)
    [DecidablePred fun σ : L → Bool ↦ NHCellNonempty L σ ∧ NHTouchesAxis L σ]
    [Fintype (L → Bool)] :
    (Finset.univ.filter fun σ : L → Bool ↦
      NHCellNonempty L σ ∧ NHTouchesAxis L σ).card ≤ L.card + 1 := by
  classical
  suffices hmain : ∀ (M : Finset NonHorizLine),
      (Finset.univ.filter fun σ : M → Bool ↦
        NHCellNonempty M σ ∧ NHTouchesAxis M σ).card ≤ M.card + 1 by
    convert hmain L using 2; ext x; simp
  intro L
  induction hn : L.card generalizing L with
  | zero =>
    have hL : L = ∅ := Finset.card_eq_zero.1 hn
    subst hL
    calc (Finset.univ.filter fun σ : ((∅ : Finset NonHorizLine) → Bool) ↦
            NHCellNonempty ∅ σ ∧ NHTouchesAxis ∅ σ).card
        ≤ (Finset.univ : Finset ((∅ : Finset NonHorizLine) → Bool)).card :=
          Finset.card_filter_le _ _
      _ = 1 := by simp
  | succ m ih =>
    have hne : L.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨ℓStar, hStar, hmax⟩ := exists_nhLexMax L hne
    set L' := L.erase ℓStar
    have hL'card : L'.card = m := by rw [Finset.card_erase_of_mem hStar]; omega
    have hih := ih L' hL'card
    set C := Finset.univ.filter fun σ : L → Bool ↦ NHCellNonempty L σ ∧ NHTouchesAxis L σ
    set C' := Finset.univ.filter fun σ : L' → Bool ↦ NHCellNonempty L' σ ∧ NHTouchesAxis L' σ
    set C_true := C.filter fun σ ↦ σ ⟨ℓStar, hStar⟩ = true
    set C_false := C.filter fun σ ↦ σ ⟨ℓStar, hStar⟩ = false
    have hsub : C ⊆ C_true ∪ C_false := by
      intro σ hσ
      simp only [Finset.mem_union, C_true, C_false, Finset.mem_filter]
      cases hb : σ ⟨ℓStar, hStar⟩
      · exact Or.inr ⟨hσ, rfl⟩
      · exact Or.inl ⟨hσ, rfl⟩
    have htrue : C_true.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
      simp only [C_true, C, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact (nh_eq_const_true_of_lexMax hStar hmax ha.1.1 ha.1.2 ha.2).trans
        (nh_eq_const_true_of_lexMax hStar hmax hb.1.1 hb.1.2 hb.2).symm
    let restr : (L → Bool) → (L' → Bool) := fun σ x ↦ σ ⟨x.1, (Finset.mem_erase.1 x.2).2⟩
    have hfalse : C_false.card ≤ C'.card := by
      have hinj : Set.InjOn restr (C_false : Set (L → Bool)) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, C_false, Finset.mem_filter] at ha hb
        funext x
        by_cases hx : x.1 = ℓStar
        · have : x = ⟨ℓStar, hStar⟩ := Subtype.ext hx
          rw [this, ha.2, hb.2]
        · exact congrFun heq ⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩
      have himg : C_false.image restr ⊆ C' := by
        intro σ' hσ'
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hσ'
        simp only [C_false, C, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨q, hqy, hq⟩ := hσ.1.1
        obtain ⟨x0, hx0⟩ := hσ.1.2
        exact ⟨⟨q, hqy, fun x ↦ hq ⟨x.1, (Finset.mem_erase.1 x.2).2⟩⟩,
          ⟨x0, fun x ↦ hx0 ⟨x.1, (Finset.mem_erase.1 x.2).2⟩⟩⟩
      calc C_false.card = (C_false.image restr).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ C'.card := Finset.card_le_card himg
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le C_true C_false
    omega

/-! ### Part 2: General `Line2D` arrangements and the 2D Zone Theorem -/

/-- Strict half-plane satisfaction for a general `Line2D`: `true` is `eval > 0`, `false` is
`eval < 0`. -/
@[expose] def lineSat (b : Bool) (ℓ : Line2D) (p : Pt) : Prop :=
  if b then 0 < ℓ.eval p else ℓ.eval p < 0

@[simp] theorem lineSat_true (ℓ : Line2D) (p : Pt) : lineSat true ℓ p ↔ 0 < ℓ.eval p := by
  simp [lineSat]

@[simp] theorem lineSat_false (ℓ : Line2D) (p : Pt) : lineSat false ℓ p ↔ ℓ.eval p < 0 := by
  simp [lineSat]

theorem lineSat_iff_eval (b : Bool) (ℓ : Line2D) (p : Pt) :
    lineSat b ℓ p ↔ if b then 0 < ℓ.eval p else ℓ.eval p < 0 := Iff.rfl

/-- Closed half-plane satisfaction for a general `Line2D`: `true` is `eval ≥ 0`, `false` is
`eval ≤ 0`. -/
@[expose] def lineSatClosed (b : Bool) (ℓ : Line2D) (p : Pt) : Prop :=
  if b then 0 ≤ ℓ.eval p else ℓ.eval p ≤ 0

@[simp] theorem lineSatClosed_true (ℓ : Line2D) (p : Pt) :
    lineSatClosed true ℓ p ↔ 0 ≤ ℓ.eval p := by
  simp [lineSatClosed]

@[simp] theorem lineSatClosed_false (ℓ : Line2D) (p : Pt) :
    lineSatClosed false ℓ p ↔ ℓ.eval p ≤ 0 := by
  simp [lineSatClosed]

theorem lineSatClosed_iff_eval (b : Bool) (ℓ : Line2D) (p : Pt) :
    lineSatClosed b ℓ p ↔ if b then 0 ≤ ℓ.eval p else ℓ.eval p ≤ 0 := Iff.rfl

/-- An open sign-vector cell of a finite set `L` of lines is nonempty. -/
@[expose] def ArrCellNonempty (L : Finset Line2D) (σ : L → Bool) : Prop :=
  ∃ p : Pt, ∀ ℓ : L, lineSat (σ ℓ) ℓ.1 p

/-- Line `ℓ ∈ L` is a 1D facet of cell `σ` of `𝒜(L)`: there exists a point on `ℓ` strictly inside
all other half-planes of `σ`. -/
@[expose] def ArrIsFacet (L : Finset Line2D) (σ : L → Bool) (ℓ : L) : Prop :=
  ∃ p : Pt, ℓ.1.eval p = 0 ∧ ∀ ℓ' : L, ℓ' ≠ ℓ → lineSat (σ ℓ') ℓ'.1 p

/-- Cell `σ` belongs to the zone of line `ℓ₀`: its closed cell meets `ℓ₀`. -/
@[expose] def ArrInZone (L : Finset Line2D) (ℓ₀ : Line2D) (σ : L → Bool) : Prop :=
  ArrCellNonempty L σ ∧ ∃ p : Pt, ℓ₀.eval p = 0 ∧ ∀ ℓ : L, lineSatClosed (σ ℓ) ℓ.1 p

theorem arrInZone_iff (L : Finset Line2D) (ℓ₀ : Line2D) (σ : L → Bool) :
    ArrInZone L ℓ₀ σ ↔
      ArrCellNonempty L σ ∧ ∃ p : Pt, ℓ₀.eval p = 0 ∧ ∀ ℓ : L, lineSatClosed (σ ℓ) ℓ.1 p :=
  Iff.rfl

/-- Reusable small-nudge lemma: if `q` strictly satisfies `s`, then `q + ε • v` still strictly
satisfies `s` for some `ε > 0`. -/
private theorem exists_nudge_lineSat {L : Finset Line2D} {σ : L → Bool}
    (s : Finset L) (q v : Pt) (hq : ∀ x ∈ s, lineSat (σ x) x.1 q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, lineSat (σ x) x.1 (q + ε • v) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
  | cons a s' ha ih =>
    obtain ⟨ε₁, hε₁, hs'⟩ := ih fun x hx ↦ hq x (Finset.mem_cons_of_mem hx)
    have hqa := hq a (Finset.mem_cons_self _ _)
    set M := |a.1.a * v 0 + a.1.b * v 1| + 1
    have hM : 0 < M := by positivity
    set δ := |a.1.eval q| / (2 * M)
    have hpos_q : 0 < |a.1.eval q| := by
      rw [abs_pos]; rw [lineSat] at hqa; split_ifs at hqa <;> linarith
    have hδ : 0 < δ := div_pos hpos_q (by positivity)
    set ε := min ε₁ δ
    have hε : 0 < ε := lt_min hε₁ hδ
    refine ⟨ε, hε, fun x hx ↦ ?_⟩
    rcases Finset.mem_cons.1 hx with rfl | hxs
    · have hev : x.1.eval (q + ε • v) = x.1.eval q + ε * (x.1.a * v 0 + x.1.b * v 1) := by
        simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hbound : |ε * (x.1.a * v 0 + x.1.b * v 1)| < |x.1.eval q| := by
        rw [abs_mul, abs_of_pos hε]
        calc ε * |x.1.a * v 0 + x.1.b * v 1|
            ≤ δ * |x.1.a * v 0 + x.1.b * v 1| := by gcongr; exact min_le_right _ _
          _ < δ * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hδ
          _ = |x.1.eval q| / 2 := by dsimp only [δ]; field_simp [hM.ne']
          _ < |x.1.eval q| := by linarith
      rw [lineSat, hev]; rw [lineSat] at hqa
      rcases abs_lt.1 hbound with ⟨hbl, hbu⟩
      split_ifs at hqa ⊢
      · rw [abs_of_pos hqa] at hbl; linarith
      · rw [abs_of_neg hqa] at hbu; linarith
    · have h1 := hq x (Finset.mem_cons_of_mem hxs)
      have h2 := hs' x hxs
      set t := ε / ε₁
      have ht0 : 0 < t := div_pos hε hε₁
      have ht1 : t ≤ 1 := (div_le_one hε₁).2 (min_le_left _ _)
      have hev : x.1.eval (q + ε • v) = (1 - t) * x.1.eval q + t * x.1.eval (q + ε₁ • v) := by
        simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hε₁.ne']; ring
      rw [lineSat, hev]; rw [lineSat] at h1 h2
      split_ifs at h1 h2 ⊢ <;> nlinarith

/-- Upper-half-plane (`y > 0`) cell nonemptiness for general `Line2D`. -/
private def GenHPosNonempty (L : Finset Line2D) (σ : L → Bool) : Prop :=
  ∃ p : Pt, 0 < p 1 ∧ ∀ ℓ : L, lineSat (σ ℓ) ℓ.1 p

/-- Upper-half-plane cell touching `{y = 0}` for general `Line2D`. -/
private def GenHTouches (L : Finset Line2D) (σ : L → Bool) : Prop :=
  ∃ x : ℝ, ∀ ℓ : L, lineSatClosed (σ ℓ) ℓ.1 (mkPt x 0)

/-- Line `ℓ ∈ L` is a facet of cell `σ` in `H⁺ = {y > 0}`. -/
private def GenHPosFacet (L : Finset Line2D) (σ : L → Bool) (ℓ : L) : Prop :=
  ∃ p : Pt, 0 < p 1 ∧ ℓ.1.eval p = 0 ∧ ∀ ℓ' : L, ℓ' ≠ ℓ → lineSat (σ ℓ') ℓ'.1 p

/-- From a facet witness in `H⁺ = {y > 0}`, nudge into the cell to get `GenHPosNonempty`. -/
private theorem genHPosNonempty_of_facet {L : Finset Line2D} {σ : L → Bool} {ℓ : L}
    (hfac : GenHPosFacet L σ ℓ) : GenHPosNonempty L σ := by
  classical
  obtain ⟨r, hry, hr0, hr⟩ := hfac
  let n : Pt := if σ ℓ then mkPt ℓ.1.a ℓ.1.b else mkPt (-ℓ.1.a) (-ℓ.1.b)
  obtain ⟨ε₁, hε₁, hsat⟩ := exists_nudge_lineSat (Finset.univ.erase ℓ) r n
    (fun x hx ↦ hr x (Finset.mem_erase.1 hx).1)
  set M := |n 1| + 1
  have hM : 0 < M := by positivity
  set δ := r 1 / (2 * M)
  have hδ : 0 < δ := div_pos hry (by positivity)
  set ε := min ε₁ δ
  have hε : 0 < ε := lt_min hε₁ hδ
  refine ⟨r + ε • n, ?_, fun x ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hle : |ε * n 1| < r 1 := by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |n 1| ≤ δ * |n 1| := by gcongr; exact min_le_right _ _
        _ < δ * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hδ
        _ = r 1 / 2 := by dsimp only [δ]; field_simp [hM.ne']
        _ < r 1 := by linarith
    linarith [(abs_lt.1 hle).1]
  · by_cases h : x = ℓ
    · subst h
      have hnorm : 0 < x.1.a ^ 2 + x.1.b ^ 2 := by
        rcases x.1.nondegenerate with ha | hb <;> positivity
      rw [lineSat]
      simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n]
      simp only [Line2D.eval_coords] at hr0
      cases hσ : σ x <;> simp only [Bool.false_eq_true, ↓reduceIte, mkPt_zero, mkPt_one]
      · nlinarith
      · nlinarith
    · have h1 := hr x h
      have h2 := hsat x (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
      set t := ε / ε₁
      have ht0 : 0 < t := div_pos hε hε₁
      have ht1 : t ≤ 1 := (div_le_one hε₁).2 (min_le_left _ _)
      have hev : x.1.eval (r + ε • n) = (1 - t) * x.1.eval r + t * x.1.eval (r + ε₁ • n) := by
        simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hε₁.ne']; ring
      rw [lineSat, hev]; rw [lineSat] at h1 h2
      split_ifs at h1 h2 ⊢ <;> nlinarith

private noncomputable def lineToNH (ℓ : Line2D) : NonHorizLine :=
  ⟨ℓ.c / ℓ.a, -ℓ.b / ℓ.a⟩

private theorem line_eval_eq_mul_nhEval {ℓ : Line2D} (ha : ℓ.a ≠ 0) (p : Pt) :
    ℓ.eval p = ℓ.a * (lineToNH ℓ).eval p := by
  simp only [Line2D.eval_coords, NonHorizLine.eval, lineToNH]
  field_simp [ha]; ring

private theorem lineToNH_injOn {L : Finset Line2D}
    (hdist : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂) :
    Set.InjOn lineToNH {ℓ ∈ (L : Set Line2D) | ℓ.a ≠ 0} := by
  rintro ℓ₁ ⟨h1, ha1⟩ ℓ₂ ⟨h2, ha2⟩ heq
  apply hdist ℓ₁ h1 ℓ₂ h2
  ext p
  rw [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval,
    line_eval_eq_mul_nhEval ha1, line_eval_eq_mul_nhEval ha2, heq]
  simp [ha1, ha2]

private noncomputable def orientBit (ℓ : Line2D) (b : Bool) : Bool :=
  if 0 < ℓ.a then b else !b

private theorem lineSat_iff_nhSat {ℓ : Line2D} (ha : ℓ.a ≠ 0) (b : Bool) (p : Pt) :
    lineSat b ℓ p ↔ nhSat (orientBit ℓ b) (lineToNH ℓ) p := by
  rw [lineSat, nhSat, orientBit, line_eval_eq_mul_nhEval ha]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hnot : ¬(0 < ℓ.a) := not_lt.2 hneg.le
    simp only [hnot, ↓reduceIte]
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h ↦ pos_of_mul_neg_right h hneg.le, fun h ↦ mul_neg_of_neg_of_pos hneg h⟩
    · exact ⟨fun h ↦ neg_of_mul_pos_right h hneg.le, fun h ↦ mul_pos_of_neg_of_neg hneg h⟩
  · simp only [hpos, ↓reduceIte]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h ↦ neg_of_mul_neg_right h hpos.le, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩
    · exact ⟨fun h ↦ pos_of_mul_pos_right h hpos.le, fun h ↦ mul_pos hpos h⟩

private theorem lineSatClosed_iff_nhSatClosed {ℓ : Line2D} (ha : ℓ.a ≠ 0) (b : Bool) (p : Pt) :
    lineSatClosed b ℓ p ↔ nhSatClosed (orientBit ℓ b) (lineToNH ℓ) p := by
  rw [lineSatClosed, nhSatClosed, orientBit, line_eval_eq_mul_nhEval ha]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hnot : ¬(0 < ℓ.a) := not_lt.2 hneg.le
    simp only [hnot, ↓reduceIte]
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h ↦ nonneg_of_mul_nonpos_right h hneg,
        fun h ↦ mul_nonpos_of_nonpos_of_nonneg hneg.le h⟩
    · exact ⟨fun h ↦ nonpos_of_mul_nonneg_right h hneg,
        fun h ↦ mul_nonneg_of_nonpos_of_nonpos hneg.le h⟩
  · simp only [hpos, ↓reduceIte]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hpos,
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩
    · exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hpos,
        fun h ↦ mul_nonneg hpos.le h⟩

private theorem horiz_sign_unique {L : Finset Line2D} {h : L}
    (hhor : h.1.a = 0) (hne0 : h.1.toSet ≠ (Line2D.horizontal 0).toSet)
    {σ₁ σ₂ : L → Bool} (ht₁ : GenHTouches L σ₁) (ht₂ : GenHTouches L σ₂) :
    σ₁ h = σ₂ h := by
  have hb : h.1.b ≠ 0 := h.1.nondegenerate.resolve_left (not_not.2 hhor)
  have hc : h.1.c ≠ 0 := by
    intro hc0; apply hne0; ext p
    rw [Line2D.mem_toSet_iff, Line2D.mem_horizontal_iff]
    simp only [hhor, hc0, zero_mul, zero_add, mul_eq_zero]
    exact ⟨fun h1 ↦ h1.resolve_left hb, fun h2 ↦ Or.inr h2⟩
  have hfix : ∀ (σ : L → Bool), GenHTouches L σ → σ h = decide (0 < -h.1.c) := by
    intro σ ⟨x0, hx0⟩
    have hcl := hx0 h
    have hev : h.1.eval (mkPt x0 0) = -h.1.c := by simp [hhor]
    rw [lineSatClosed, hev] at hcl
    rcases lt_or_gt_of_ne (neg_ne_zero.2 hc) with hneg | hpos
    · have hdec : decide (0 < -h.1.c) = false := decide_eq_false (not_lt.2 hneg.le)
      rw [hdec]
      cases hσ : σ h
      · rfl
      · simp only [hσ, ↓reduceIte] at hcl; linarith
    · have hdec : decide (0 < -h.1.c) = true := decide_eq_true hpos
      rw [hdec]
      cases hσ : σ h
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hcl; linarith
      · rfl
  exact (hfix σ₁ ht₁).trans (hfix σ₂ ht₂).symm

/-- **Upper-half-plane facet bound for general `Line2D` arrangements**:
at most `5 * L.card + 1` `(cell, facet)` pairs in `H⁺ = {y > 0}` touching `{y = 0}`. -/
private theorem gen_hPos_facet_card_le (L : Finset Line2D)
    (hdist : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂)
    (hne0 : ∀ ℓ ∈ L, ℓ.toSet ≠ (Line2D.horizontal 0).toSet)
    [DecidablePred fun p : (L → Bool) × L ↦
      GenHPosNonempty L p.1 ∧ GenHTouches L p.1 ∧ GenHPosFacet L p.1 p.2]
    [Fintype ((L → Bool) × L)] :
    (Finset.univ.filter fun p : (L → Bool) × L ↦
      GenHPosNonempty L p.1 ∧ GenHTouches L p.1 ∧ GenHPosFacet L p.1 p.2).card ≤
        5 * L.card + 1 := by
  classical
  suffices hmain : ∀ (M : Finset Line2D),
      (∀ ℓ₁ ∈ M, ∀ ℓ₂ ∈ M, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂) →
      (∀ ℓ ∈ M, ℓ.toSet ≠ (Line2D.horizontal 0).toSet) →
      (Finset.univ.filter fun p : (M → Bool) × M ↦
        GenHPosNonempty M p.1 ∧ GenHTouches M p.1 ∧ GenHPosFacet M p.1 p.2).card ≤
          5 * M.card + 1 by
    convert hmain L hdist hne0 using 2; ext x; simp
  intro L hdist hne0
  set Lnh : Finset Line2D := L.filter fun ℓ ↦ ℓ.a ≠ 0
  set N : Finset NonHorizLine := Lnh.image lineToNH
  have hN_card : N.card ≤ L.card := (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  have hinj_nh : Set.InjOn lineToNH (Lnh : Set Line2D) := by
    intro a ha b hb heq
    exact lineToNH_injOn hdist ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩
      ⟨(Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2⟩ heq
  have hex_pre : ∀ n : N, ∃ ℓ ∈ Lnh, lineToNH ℓ = n.1 := fun n ↦ Finset.mem_image.1 n.2
  let toNHSign : (L → Bool) → (N → Bool) := fun σ n ↦
    let ℓ := Classical.choose (hex_pre n)
    orientBit ℓ (σ ⟨ℓ, (Finset.mem_filter.1 (Classical.choose_spec (hex_pre n)).1).1⟩)
  have htoNHSign_eq : ∀ (σ : L → Bool) (ℓ : L) (ha : ℓ.1.a ≠ 0),
      toNHSign σ ⟨lineToNH ℓ.1, Finset.mem_image.2 ⟨ℓ.1, Finset.mem_filter.2 ⟨ℓ.2, ha⟩, rfl⟩⟩ =
        orientBit ℓ.1 (σ ℓ) := by
    intro σ ℓ ha
    dsimp only [toNHSign]
    set n : N := ⟨lineToNH ℓ.1, Finset.mem_image.2 ⟨ℓ.1, Finset.mem_filter.2 ⟨ℓ.2, ha⟩, rfl⟩⟩
    have hch_mem : Classical.choose (hex_pre n) ∈ Lnh := (Classical.choose_spec (hex_pre n)).1
    have hch_eq : lineToNH (Classical.choose (hex_pre n)) = lineToNH ℓ.1 :=
      (Classical.choose_spec (hex_pre n)).2
    have heq_l : Classical.choose (hex_pre n) = ℓ.1 :=
      hinj_nh hch_mem (Finset.mem_filter.2 ⟨ℓ.2, ha⟩) hch_eq
    simp only [heq_l]
  have htoNHSign_inj : ∀ {σ₁ σ₂ : L → Bool},
      GenHTouches L σ₁ → GenHTouches L σ₂ → toNHSign σ₁ = toNHSign σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ ht₁ ht₂ heq
    funext ℓ
    by_cases ha : ℓ.1.a = 0
    · exact horiz_sign_unique ha (hne0 ℓ.1 ℓ.2) ht₁ ht₂
    · have h1 := congrFun heq
        ⟨lineToNH ℓ.1, Finset.mem_image.2 ⟨ℓ.1, Finset.mem_filter.2 ⟨ℓ.2, ha⟩, rfl⟩⟩
      rw [htoNHSign_eq σ₁ ℓ ha, htoNHSign_eq σ₂ ℓ ha] at h1
      simp only [orientBit] at h1
      split_ifs at h1
      · exact h1
      · exact Bool.not_inj h1
  have htoNH_cell : ∀ {σ : L → Bool}, GenHPosNonempty L σ → GenHTouches L σ →
      NHCellNonempty N (toNHSign σ) ∧ NHTouchesAxis N (toNHSign σ) := by
    intro σ ⟨q, hqy, hq⟩ ⟨x0, hx0⟩
    refine ⟨⟨q, hqy, fun n ↦ ?_⟩, ⟨x0, fun n ↦ ?_⟩⟩
    · obtain ⟨ℓ, hℓ, hℓn⟩ := Finset.mem_image.1 n.2
      have hℓL : ℓ ∈ L := (Finset.mem_filter.1 hℓ).1
      have hℓa : ℓ.a ≠ 0 := (Finset.mem_filter.1 hℓ).2
      have hn_eq : n = ⟨lineToNH ℓ, Finset.mem_image.2 ⟨ℓ, hℓ, rfl⟩⟩ := Subtype.ext hℓn.symm
      rw [hn_eq, htoNHSign_eq σ ⟨ℓ, hℓL⟩ hℓa]
      exact (lineSat_iff_nhSat hℓa _ _).1 (hq ⟨ℓ, hℓL⟩)
    · obtain ⟨ℓ, hℓ, hℓn⟩ := Finset.mem_image.1 n.2
      have hℓL : ℓ ∈ L := (Finset.mem_filter.1 hℓ).1
      have hℓa : ℓ.a ≠ 0 := (Finset.mem_filter.1 hℓ).2
      have hn_eq : n = ⟨lineToNH ℓ, Finset.mem_image.2 ⟨ℓ, hℓ, rfl⟩⟩ := Subtype.ext hℓn.symm
      rw [hn_eq, htoNHSign_eq σ ⟨ℓ, hℓL⟩ hℓa]
      exact (lineSatClosed_iff_nhSatClosed hℓa _ _).1 (hx0 ⟨ℓ, hℓL⟩)
  set S := Finset.univ.filter fun p : (L → Bool) × L ↦
    GenHPosNonempty L p.1 ∧ GenHTouches L p.1 ∧ GenHPosFacet L p.1 p.2
  set S_hor := S.filter fun p ↦ p.2.1.a = 0
  set S_left := S.filter fun p ↦ p.2.1.a ≠ 0 ∧ orientBit p.2.1 (p.1 p.2) = true
  set S_right := S.filter fun p ↦ p.2.1.a ≠ 0 ∧ orientBit p.2.1 (p.1 p.2) = false
  have hS_sub : S ⊆ S_hor ∪ (S_left ∪ S_right) := by
    intro p hp
    simp only [Finset.mem_union, S_hor, S_left, S_right, Finset.mem_filter]
    by_cases ha : p.2.1.a = 0
    · exact Or.inl ⟨hp, ha⟩
    · cases hb : orientBit p.2.1 (p.1 p.2)
      · exact Or.inr (Or.inr ⟨hp, ha, rfl⟩)
      · exact Or.inr (Or.inl ⟨hp, ha, rfl⟩)
  have hHor_card : S_hor.card ≤ N.card + 1 := by
    set C_N := Finset.univ.filter fun σ : N → Bool ↦ NHCellNonempty N σ ∧ NHTouchesAxis N σ
    have hinj_hor : Set.InjOn (fun p : (L → Bool) × L ↦ toNHSign p.1) (S_hor : Set _) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S_hor, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hσ : a.1 = b.1 := htoNHSign_inj ha.1.2.1 hb.1.2.1 heq
      have h2 : a.2 = b.2 := by
        by_contra hne_ab
        obtain ⟨pa, hpay, hpa0, hpa⟩ := ha.1.2.2
        obtain ⟨pb, hpby, hpb0, hpb⟩ := hb.1.2.2
        obtain ⟨x0, hx0⟩ := ha.1.2.1
        have hlt_ab : ∀ (u v : L) (pu : Pt), u.1.a = 0 → v.1.a = 0 → u ≠ v →
            0 < pu 1 → u.1.eval pu = 0 → lineSat (a.1 v) v.1 pu →
            ∀ (pv : Pt), 0 < pv 1 → v.1.eval pv = 0 → pu 1 < pv 1 := by
          intro u v pu _ hva _ hpu_y _ hsat pv hpv_y hpv0
          have hvb : v.1.b ≠ 0 := v.1.nondegenerate.resolve_left (not_not.2 hva)
          have hvx := hx0 v
          have hvev_0 : v.1.eval (mkPt x0 0) = -v.1.c := by simp [hva]
          have hvev_u : v.1.eval pu = v.1.b * pu 1 - v.1.c := by
            simp [Line2D.eval_coords, hva]
          have hvev_v : v.1.b * pv 1 = v.1.c := by
            simp only [Line2D.eval_coords, hva, zero_mul, zero_add, sub_eq_zero] at hpv0; exact hpv0
          rw [lineSatClosed, hvev_0] at hvx
          rw [lineSat, hvev_u] at hsat
          cases hσv : a.1 v
          · simp only [hσv, Bool.false_eq_true, ↓reduceIte] at hvx hsat
            have hvb_pos : 0 < v.1.b := by
              rcases lt_or_gt_of_ne hvb with hlt | hgt
              · nlinarith
              · exact hgt
            nlinarith
          · simp only [hσv, ↓reduceIte] at hvx hsat
            have hvb_neg : v.1.b < 0 := by
              rcases lt_or_gt_of_ne hvb with hlt | hgt
              · exact hlt
              · nlinarith
            nlinarith
        have h1 : pa 1 < pb 1 :=
          hlt_ab a.2 b.2 pa ha.2 hb.2 hne_ab hpay hpa0 (hpa b.2 (Ne.symm hne_ab)) pb hpby hpb0
        have h2' : pb 1 < pa 1 :=
          hlt_ab b.2 a.2 pb hb.2 ha.2 (Ne.symm hne_ab) hpby hpb0
            (hσ ▸ hpb a.2 hne_ab) pa hpay hpa0
        linarith
      exact Prod.ext hσ h2
    have himg : S_hor.image (fun p ↦ toNHSign p.1) ⊆ C_N := by
      intro σN hσN
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσN
      simp only [S_hor, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [C_N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact htoNH_cell hp.1.1 hp.1.2.1
    calc S_hor.card = (S_hor.image (fun p ↦ toNHSign p.1)).card :=
          (Finset.card_image_of_injOn hinj_hor).symm
      _ ≤ C_N.card := Finset.card_le_card himg
      _ ≤ N.card + 1 := nh_touching_cells_card_le N
  have hLeft_card : S_left.card ≤ 2 * N.card := by
    set F_N := Finset.univ.filter fun p : (N → Bool) × N ↦
      NHCellNonempty N p.1 ∧ NHTouchesAxis N p.1 ∧ NHIsLeftFacet N p.1 p.2
    let fL : {p // p ∈ S_left} → (N → Bool) × N := fun ⟨p, hp⟩ ↦
      let ha : p.2.1.a ≠ 0 := (Finset.mem_filter.1 hp).2.1
      (toNHSign p.1,
        ⟨lineToNH p.2.1, Finset.mem_image.2 ⟨p.2.1, Finset.mem_filter.2 ⟨p.2.2, ha⟩, rfl⟩⟩)
    have hfL_inj : Function.Injective fL := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      apply Subtype.ext
      simp only [S_left, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 : a.1 = b.1 := htoNHSign_inj ha.1.2.1 hb.1.2.1 (congrArg Prod.fst heq)
      have h2 : a.2 = b.2 := Subtype.ext <| hinj_nh
        (Finset.mem_filter.2 ⟨a.2.2, ha.2.1⟩) (Finset.mem_filter.2 ⟨b.2.2, hb.2.1⟩)
        (congrArg (fun x ↦ x.2.1) heq)
      exact Prod.ext h1 h2
    have hfL_sub : S_left.attach.image fL ⊆ F_N := by
      intro y hy
      obtain ⟨⟨⟨σ, ℓ⟩, hp⟩, -, rfl⟩ := Finset.mem_image.1 hy
      have hp' := hp
      simp only [S_left, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      simp only [F_N, Finset.mem_filter, Finset.mem_univ, true_and, fL]
      refine ⟨(htoNH_cell hp'.1.1 hp'.1.2.1).1, (htoNH_cell hp'.1.1 hp'.1.2.1).2, ?_⟩
      rw [NHIsLeftFacet, htoNHSign_eq σ ℓ hp'.2.1]
      obtain ⟨q, hqy, hq0, hq⟩ := hp'.1.2.2
      refine ⟨hp'.2.2, q, hqy, ?_, fun n hn ↦ ?_⟩
      · rw [line_eval_eq_mul_nhEval hp'.2.1] at hq0
        exact (mul_eq_zero.1 hq0).resolve_left hp'.2.1
      · obtain ⟨ℓ', hℓ'nh, hℓ'eq⟩ := Finset.mem_image.1 n.2
        have hℓ'L : ℓ' ∈ L := (Finset.mem_filter.1 hℓ'nh).1
        have hℓ'a : ℓ'.a ≠ 0 := (Finset.mem_filter.1 hℓ'nh).2
        have hn_eq : n = ⟨lineToNH ℓ', Finset.mem_image.2 ⟨ℓ', hℓ'nh, rfl⟩⟩ :=
          Subtype.ext hℓ'eq.symm
        rw [hn_eq, htoNHSign_eq σ ⟨ℓ', hℓ'L⟩ hℓ'a]
        have hne_l : (⟨ℓ', hℓ'L⟩ : L) ≠ ℓ := by
          intro h; apply hn; rw [hn_eq]
          exact Subtype.ext (congrArg (fun x : L ↦ lineToNH x.1) h)
        exact (lineSat_iff_nhSat hℓ'a _ _).1 (hq ⟨ℓ', hℓ'L⟩ hne_l)
    calc S_left.card = S_left.attach.card := Finset.card_attach.symm
      _ = (S_left.attach.image fL).card := (Finset.card_image_of_injective _ hfL_inj).symm
      _ ≤ F_N.card := Finset.card_le_card hfL_sub
      _ ≤ 2 * N.card := nh_leftFacet_card_le N
  have hRight_card : S_right.card ≤ 2 * N.card := by
    let reflNH : NonHorizLine → NonHorizLine := fun m ↦ ⟨-m.x0, -m.mu⟩
    have hrefl_invol : ∀ m, reflNH (reflNH m) = m := fun m ↦ by ext <;> simp [reflNH]
    have hrefl_inj : Function.Injective reflNH := fun a b h ↦ by
      have := congrArg reflNH h; rwa [hrefl_invol, hrefl_invol] at this
    set Nr : Finset NonHorizLine := N.image reflNH
    have hNr_card : Nr.card = N.card := Finset.card_image_of_injective _ hrefl_inj
    set F_Nr := Finset.univ.filter fun p : (Nr → Bool) × Nr ↦
      NHCellNonempty Nr p.1 ∧ NHTouchesAxis Nr p.1 ∧ NHIsLeftFacet Nr p.1 p.2
    let reflPt : Pt → Pt := fun p ↦ mkPt (-p 0) (p 1)
    have hrefl_eval : ∀ (m : NonHorizLine) (p : Pt), (reflNH m).eval (reflPt p) = -(m.eval p) := by
      intro m p; simp only [NonHorizLine.eval, reflNH, reflPt, mkPt_zero, mkPt_one]; ring
    have hmem_N_of_Nr : ∀ nr : Nr, reflNH nr.1 ∈ N := fun nr ↦ by
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.1 nr.2
      rw [← hmeq, hrefl_invol]; exact hm
    let toNrSign : (L → Bool) → (Nr → Bool) := fun σ nr ↦
      !(toNHSign σ ⟨reflNH nr.1, hmem_N_of_Nr nr⟩)
    let fR : {p // p ∈ S_right} → (Nr → Bool) × Nr := fun ⟨p, hp⟩ ↦
      let ha : p.2.1.a ≠ 0 := (Finset.mem_filter.1 hp).2.1
      let hmemN : lineToNH p.2.1 ∈ N :=
        Finset.mem_image.2 ⟨p.2.1, Finset.mem_filter.2 ⟨p.2.2, ha⟩, rfl⟩
      (toNrSign p.1, ⟨reflNH (lineToNH p.2.1), Finset.mem_image.2 ⟨_, hmemN, rfl⟩⟩)
    have hfR_inj : Function.Injective fR := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      apply Subtype.ext
      simp only [S_right, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hnh_eq : toNHSign a.1 = toNHSign b.1 := by
        funext n
        have hnr := congrFun (congrArg Prod.fst heq)
          ⟨reflNH n.1, Finset.mem_image.2 ⟨n.1, n.2, rfl⟩⟩
        simp only [fR, toNrSign, hrefl_invol] at hnr
        exact Bool.not_inj hnr
      have h1 : a.1 = b.1 := htoNHSign_inj ha.1.2.1 hb.1.2.1 hnh_eq
      have h2 : a.2 = b.2 := Subtype.ext <| hinj_nh
        (Finset.mem_filter.2 ⟨a.2.2, ha.2.1⟩) (Finset.mem_filter.2 ⟨b.2.2, hb.2.1⟩)
        (hrefl_inj (congrArg (fun x ↦ x.2.1) heq))
      exact Prod.ext h1 h2
    have hsat_refl : ∀ (b : Bool) (m : NonHorizLine) (p : Pt),
        nhSat (!b) (reflNH m) (reflPt p) ↔ nhSat b m p := by
      intro b m p; rw [nhSat, nhSat, hrefl_eval]
      cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · exact neg_pos
      · exact neg_lt_zero
    have hsatCl_refl : ∀ (b : Bool) (m : NonHorizLine) (p : Pt),
        nhSatClosed (!b) (reflNH m) (reflPt p) ↔ nhSatClosed b m p := by
      intro b m p; rw [nhSatClosed, nhSatClosed, hrefl_eval]
      cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · exact neg_nonneg
      · exact neg_nonpos
    have hfR_sub : S_right.attach.image fR ⊆ F_Nr := by
      intro y hy
      obtain ⟨⟨⟨σ, ℓ⟩, hp⟩, -, rfl⟩ := Finset.mem_image.1 hy
      have hp' := hp
      simp only [S_right, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      have ⟨⟨q0, hq0y, hq0⟩, ⟨x0, hx0⟩⟩ := htoNH_cell hp'.1.1 hp'.1.2.1
      simp only [F_Nr, Finset.mem_filter, Finset.mem_univ, true_and, fR]
      refine ⟨⟨reflPt q0, by simpa [reflPt] using hq0y, fun nr ↦ ?_⟩,
        ⟨-x0, fun nr ↦ ?_⟩, ?_⟩
      · have h0 := hq0 ⟨reflNH nr.1, hmem_N_of_Nr nr⟩
        have hr_eq : reflNH (reflNH nr.1) = nr.1 := hrefl_invol nr.1
        simpa [toNrSign, hr_eq] using (hsat_refl _ (reflNH nr.1) q0).2 h0
      · have h0 := hx0 ⟨reflNH nr.1, hmem_N_of_Nr nr⟩
        have hr_eq : reflNH (reflNH nr.1) = nr.1 := hrefl_invol nr.1
        have hpt : mkPt (-x0) 0 = reflPt (mkPt x0 0) := by apply pt_ext <;> simp [reflPt]
        rw [hpt]
        simpa [toNrSign, hr_eq] using (hsatCl_refl _ (reflNH nr.1) (mkPt x0 0)).2 h0
      · rw [NHIsLeftFacet]
        have hsig_t : toNrSign σ ⟨reflNH (lineToNH ℓ.1),
            Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨ℓ.1, Finset.mem_filter.2 ⟨ℓ.2, hp'.2.1⟩,
              rfl⟩, rfl⟩⟩ = true := by
          simp only [toNrSign, hrefl_invol, htoNHSign_eq σ ℓ hp'.2.1, hp'.2.2, Bool.not_false]
        obtain ⟨q, hqy, hq0', hq'⟩ := hp'.1.2.2
        refine ⟨hsig_t, reflPt q, by simpa [reflPt] using hqy, ?_, fun nr hnr ↦ ?_⟩
        · rw [hrefl_eval, neg_eq_zero]
          rw [line_eval_eq_mul_nhEval hp'.2.1] at hq0'
          exact (mul_eq_zero.1 hq0').resolve_left hp'.2.1
        · obtain ⟨ℓ', hℓ'nh, hℓ'eq⟩ := Finset.mem_image.1 (hmem_N_of_Nr nr)
          have hℓ'L : ℓ' ∈ L := (Finset.mem_filter.1 hℓ'nh).1
          have hℓ'a : ℓ'.a ≠ 0 := (Finset.mem_filter.1 hℓ'nh).2
          have hne_l : (⟨ℓ', hℓ'L⟩ : L) ≠ ℓ := by
            intro h; apply hnr; apply Subtype.ext
            have h1 : reflNH nr.1 = lineToNH ℓ.1 := by
              rw [← hℓ'eq]; exact congrArg (fun x : L ↦ lineToNH x.1) h
            have h2 := congrArg reflNH h1
            rwa [hrefl_invol] at h2
          have hsat0 := (lineSat_iff_nhSat hℓ'a _ _).1 (hq' ⟨ℓ', hℓ'L⟩ hne_l)
          have hsub_eq : (⟨reflNH nr.1, hmem_N_of_Nr nr⟩ : N) =
              ⟨lineToNH ℓ', Finset.mem_image.2 ⟨ℓ', hℓ'nh, rfl⟩⟩ := Subtype.ext hℓ'eq.symm
          have hsig_eq : toNrSign σ nr = !(orientBit ℓ' (σ ⟨ℓ', hℓ'L⟩)) := by
            simp only [toNrSign, hsub_eq, htoNHSign_eq σ ⟨ℓ', hℓ'L⟩ hℓ'a]
          rw [hsig_eq]
          have hr_eq : nr.1 = reflNH (lineToNH ℓ') := by
            have := congrArg reflNH hℓ'eq; rw [hrefl_invol] at this; exact this.symm
          rw [hr_eq]
          exact (hsat_refl _ (lineToNH ℓ') q).2 hsat0
    calc S_right.card = S_right.attach.card := Finset.card_attach.symm
      _ = (S_right.attach.image fR).card := (Finset.card_image_of_injective _ hfR_inj).symm
      _ ≤ F_Nr.card := Finset.card_le_card hfR_sub
      _ ≤ 2 * Nr.card := nh_leftFacet_card_le Nr
      _ = 2 * N.card := by rw [hNr_card]
  have hc1 := Finset.card_le_card hS_sub
  have hc2 := Finset.card_union_le S_hor (S_left ∪ S_right)
  have hc3 := Finset.card_union_le S_left S_right
  omega

/-- **2D Zone Theorem for `{y = 0}`**: at most `10 * L.card + 2` `(cell, facet)` pairs in the
zone of `{y = 0}`. -/
private theorem zone_horiz0_facet_card_le (L : Finset Line2D)
    (hdist : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂)
    (hne0 : ∀ ℓ ∈ L, ℓ.toSet ≠ (Line2D.horizontal 0).toSet)
    [DecidablePred fun p : (L → Bool) × L ↦
      ArrInZone L (Line2D.horizontal 0) p.1 ∧ ArrIsFacet L p.1 p.2]
    [Fintype ((L → Bool) × L)] :
    (Finset.univ.filter fun p : (L → Bool) × L ↦
      ArrInZone L (Line2D.horizontal 0) p.1 ∧ ArrIsFacet L p.1 p.2).card ≤
        10 * L.card + 2 := by
  classical
  suffices hmain : ∀ (M : Finset Line2D),
      (∀ ℓ₁ ∈ M, ∀ ℓ₂ ∈ M, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂) →
      (∀ ℓ ∈ M, ℓ.toSet ≠ (Line2D.horizontal 0).toSet) →
      (Finset.univ.filter fun p : (M → Bool) × M ↦
        ArrInZone M (Line2D.horizontal 0) p.1 ∧ ArrIsFacet M p.1 p.2).card ≤
          10 * M.card + 2 by
    convert hmain L hdist hne0 using 2; ext x; simp
  intro L hdist hne0
  set S := Finset.univ.filter fun p : (L → Bool) × L ↦
    ArrInZone L (Line2D.horizontal 0) p.1 ∧ ArrIsFacet L p.1 p.2
  set S_pos := Finset.univ.filter fun p : (L → Bool) × L ↦
    GenHPosNonempty L p.1 ∧ GenHTouches L p.1 ∧ GenHPosFacet L p.1 p.2
  let flipYLine : Line2D → Line2D := fun ℓ ↦ ⟨ℓ.a, -ℓ.b, ℓ.c, by
    rcases ℓ.nondegenerate with h | h
    · exact Or.inl h
    · exact Or.inr (neg_ne_zero.2 h)⟩
  let flipYPt : Pt → Pt := fun p ↦ mkPt (p 0) (-p 1)
  have hflip_eval : ∀ (ℓ : Line2D) (p : Pt), (flipYLine ℓ).eval (flipYPt p) = ℓ.eval p := by
    intro ℓ p; simp only [Line2D.eval_coords, flipYLine, flipYPt, mkPt_zero, mkPt_one]; ring
  have hflip_invol : ∀ ℓ, flipYLine (flipYLine ℓ) = ℓ := fun ℓ ↦ by ext <;> simp [flipYLine]
  have hflip_inj : Function.Injective flipYLine := fun a b h ↦ by
    have := congrArg flipYLine h; rwa [hflip_invol, hflip_invol] at this
  set Lneg : Finset Line2D := L.image flipYLine
  have hLneg_card : Lneg.card = L.card := Finset.card_image_of_injective _ hflip_inj
  have hLneg_dist : ∀ ℓ₁ ∈ Lneg, ∀ ℓ₂ ∈ Lneg, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂ := by
    intro a ha b hb heq
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have hset : a'.toSet = b'.toSet := by
      ext p
      have hp : flipYPt p ∈ (flipYLine a').toSet ↔ flipYPt p ∈ (flipYLine b').toSet := by rw [heq]
      rwa [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval, hflip_eval, hflip_eval,
        ← Line2D.mem_toSet_iff_eval, ← Line2D.mem_toSet_iff_eval] at hp
    rw [hdist a' ha' b' hb' hset]
  have hLneg_ne0 : ∀ ℓ ∈ Lneg, ℓ.toSet ≠ (Line2D.horizontal 0).toSet := by
    intro a ha heq
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    apply hne0 a' ha'
    ext p
    have hp : flipYPt p ∈ (flipYLine a').toSet ↔ flipYPt p ∈ (Line2D.horizontal 0).toSet := by
      rw [heq]
    rw [Line2D.mem_toSet_iff_eval, hflip_eval, ← Line2D.mem_toSet_iff_eval] at hp
    simpa [Line2D.mem_horizontal_iff, flipYPt] using hp
  set S_neg := Finset.univ.filter fun p : (Lneg → Bool) × Lneg ↦
    GenHPosNonempty Lneg p.1 ∧ GenHTouches Lneg p.1 ∧ GenHPosFacet Lneg p.1 p.2
  have hpos_card : S_pos.card ≤ 5 * L.card + 1 := gen_hPos_facet_card_le L hdist hne0
  have hneg_card : S_neg.card ≤ 5 * L.card + 1 := by
    rw [← hLneg_card]; exact gen_hPos_facet_card_le Lneg hLneg_dist hLneg_ne0
  have hS_split : ∀ p ∈ S,
      (GenHPosNonempty L p.1 ∧ GenHTouches L p.1 ∧ GenHPosFacet L p.1 p.2) ∨
      (∃ q : Pt, q 1 < 0 ∧ p.2.1.eval q = 0 ∧ ∀ ℓ' : L, ℓ' ≠ p.2 → lineSat (p.1 ℓ') ℓ'.1 q) := by
    intro ⟨σ, ℓ⟩ hp
    have hp' := (Finset.mem_filter.1 hp).2
    obtain ⟨⟨_, ⟨p0, hp0y, hp0⟩⟩, ⟨q, hqℓ, hq_other⟩⟩ := hp'
    have hex_nz : ∃ q' : Pt, q' 1 ≠ 0 ∧ ℓ.1.eval q' = 0 ∧
        ∀ ℓ' : L, ℓ' ≠ ℓ → lineSat (σ ℓ') ℓ'.1 q' := by
      by_cases hqy : q 1 ≠ 0
      · exact ⟨q, hqy, hqℓ, hq_other⟩
      · push Not at hqy
        have hℓa : ℓ.1.a ≠ 0 := by
          intro ha0
          have hℓb : ℓ.1.b ≠ 0 := ℓ.1.nondegenerate.resolve_left (not_not.2 ha0)
          have hℓc : ℓ.1.c = 0 := by
            simp only [Line2D.eval_coords, ha0, hqy, zero_mul, mul_zero, add_zero, zero_sub,
              neg_eq_zero] at hqℓ
            exact hqℓ
          apply hne0 ℓ.1 ℓ.2; ext x
          rw [Line2D.mem_toSet_iff, Line2D.mem_horizontal_iff]
          simp only [ha0, hℓc, zero_mul, zero_add, mul_eq_zero]
          exact ⟨fun h ↦ h.resolve_left hℓb, fun h ↦ Or.inr h⟩
        let v : Pt := mkPt (-ℓ.1.b) ℓ.1.a
        obtain ⟨ε, hε, hsat⟩ := exists_nudge_lineSat (Finset.univ.erase ℓ) q v
          (fun x hx ↦ hq_other x (Finset.mem_erase.1 hx).1)
        refine ⟨q + ε • v, ?_, ?_, fun ℓ' hne ↦
          hsat ℓ' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqy, zero_add, v, mkPt_one]
          exact mul_ne_zero hε.ne' hℓa
        · simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, mkPt_zero,
            mkPt_one]
          simp only [Line2D.eval_coords] at hqℓ; linarith
    obtain ⟨q', hq'y, hq'0, hq'⟩ := hex_nz
    rcases lt_or_gt_of_ne hq'y with hneg | hpos
    · exact Or.inr ⟨q', hneg, hq'0, hq'⟩
    · left
      have hfac : GenHPosFacet L σ ℓ := ⟨q', hpos, hq'0, hq'⟩
      have hp0_y : p0 1 = 0 := by simpa using hp0y
      have hp0_eq : mkPt (p0 0) 0 = p0 := by apply pt_ext <;> simp [hp0_y]
      exact ⟨genHPosNonempty_of_facet hfac, ⟨p0 0, fun ℓ' ↦ hp0_eq.symm ▸ hp0 ℓ'⟩, hfac⟩
  set S1 := S.filter fun p ↦ p ∈ S_pos
  set S2 := S.filter fun p ↦ p ∉ S_pos
  have hS1 : S1.card ≤ S_pos.card := Finset.card_le_card (fun p hp ↦ (Finset.mem_filter.1 hp).2)
  have hmem_L_of_Lneg : ∀ x : Lneg, flipYLine x.1 ∈ L := fun x ↦ by
    obtain ⟨ℓ, hℓ, hℓeq⟩ := Finset.mem_image.1 x.2
    rw [← hℓeq, hflip_invol]; exact hℓ
  let mapNeg : (L → Bool) × L → (Lneg → Bool) × Lneg := fun ⟨σ, ℓ⟩ ↦
    (fun x ↦ σ ⟨flipYLine x.1, hmem_L_of_Lneg x⟩,
      ⟨flipYLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩)
  have hmapNeg_inj : Function.Injective mapNeg := by
    intro a b heq
    have h2 : a.2 = b.2 := Subtype.ext (hflip_inj (congrArg (fun x ↦ x.2.1) heq))
    have h1 : a.1 = b.1 := by
      funext ℓ
      have hval := congrFun (congrArg Prod.fst heq)
        ⟨flipYLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩
      dsimp only [mapNeg] at hval
      have hsub : (⟨flipYLine (flipYLine ℓ.1),
          hmem_L_of_Lneg ⟨flipYLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩⟩ : L) = ℓ :=
        Subtype.ext (hflip_invol ℓ.1)
      simpa only [hsub] using hval
    exact Prod.ext h1 h2
  have hS2_sub : S2.image mapNeg ⊆ S_neg := by
    intro y hy
    obtain ⟨⟨σ, ℓ⟩, hp2, rfl⟩ := Finset.mem_image.1 hy
    have hpS : (σ, ℓ) ∈ S := (Finset.mem_filter.1 hp2).1
    have hpNot : (σ, ℓ) ∉ S_pos := (Finset.mem_filter.1 hp2).2
    have hneg_wit : ∃ q : Pt, q 1 < 0 ∧ ℓ.1.eval q = 0 ∧
        ∀ ℓ' : L, ℓ' ≠ ℓ → lineSat (σ ℓ') ℓ'.1 q := by
      rcases hS_split (σ, ℓ) hpS with hpos | hneg
      · exfalso; exact hpNot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)
      · exact hneg
    obtain ⟨q, hqy, hq0, hq⟩ := hneg_wit
    obtain ⟨⟨_, ⟨p0, hp0y, hp0⟩⟩, -⟩ := (Finset.mem_filter.1 hpS).2
    have hp0_y : p0 1 = 0 := by simpa using hp0y
    have hp0_eq : flipYPt (mkPt (p0 0) 0) = p0 := by apply pt_ext <;> simp [flipYPt, hp0_y]
    simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and, mapNeg]
    have hfac : GenHPosFacet Lneg (fun x ↦ σ ⟨flipYLine x.1, hmem_L_of_Lneg x⟩)
        ⟨flipYLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩ := by
      refine ⟨flipYPt q, by simp [flipYPt, hqy], by rw [hflip_eval]; exact hq0, fun x hx ↦ ?_⟩
      have hne_l : (⟨flipYLine x.1, hmem_L_of_Lneg x⟩ : L) ≠ ℓ := by
        intro h; apply hx; apply Subtype.ext
        have := congrArg (fun z : L ↦ flipYLine z.1) h
        simpa [hflip_invol] using this
      have hsat := hq ⟨flipYLine x.1, hmem_L_of_Lneg x⟩ hne_l
      have hxeq : x.1.eval (flipYPt q) = (flipYLine x.1).eval q := by
        have h1 := hflip_eval (flipYLine x.1) q
        simpa [hflip_invol] using h1
      simpa only [lineSat, hxeq] using hsat
    have htouch : GenHTouches Lneg (fun x ↦ σ ⟨flipYLine x.1, hmem_L_of_Lneg x⟩) := by
      refine ⟨p0 0, fun x ↦ ?_⟩
      have hcl := hp0 ⟨flipYLine x.1, hmem_L_of_Lneg x⟩
      have hxeq : x.1.eval (mkPt (p0 0) 0) = (flipYLine x.1).eval p0 := by
        have h2 := hflip_eval x.1 (mkPt (p0 0) 0)
        rw [hp0_eq] at h2
        exact h2.symm
      simpa only [lineSatClosed, hxeq] using hcl
    exact ⟨genHPosNonempty_of_facet hfac, htouch, hfac⟩
  have hS2 : S2.card ≤ S_neg.card := by
    calc S2.card = (S2.image mapNeg).card := (Finset.card_image_of_injective _ hmapNeg_inj).symm
      _ ≤ S_neg.card := Finset.card_le_card hS2_sub
  have hS_sub : S ⊆ S1 ∪ S2 := by
    intro p hp
    by_cases h : p ∈ S_pos
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
  have hc1 := Finset.card_le_card hS_sub
  have hc2 := Finset.card_union_le S1 S2
  omega

/-- **2D Zone Theorem (`de Berg et al., Theorem 8.5`; `main.tex:434`)**:
For any finite set `L` of pairwise distinct lines in `ℝ²` and any non-vertical line `ℓ₀` distinct
(as a point set) from every line in `L`, the sum of facet counts across all cells in the zone of
`ℓ₀` is at most `10 * L.card + 2`. -/
theorem zone_facet_sum_le (L : Finset Line2D) (ℓ₀ : NonVerticalLine)
    (hdist : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂)
    (hne : ∀ ℓ ∈ L, ℓ.toSet ≠ ℓ₀.toLine2D.toSet)
    [DecidablePred fun p : (L → Bool) × L ↦ ArrInZone L ℓ₀.toLine2D p.1 ∧ ArrIsFacet L p.1 p.2]
    [Fintype ((L → Bool) × L)] :
    (Finset.univ.filter fun p : (L → Bool) × L ↦
      ArrInZone L ℓ₀.toLine2D p.1 ∧ ArrIsFacet L p.1 p.2).card ≤ 10 * L.card + 2 := by
  classical
  suffices hmain : ∀ (M : Finset Line2D),
      (∀ ℓ₁ ∈ M, ∀ ℓ₂ ∈ M, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂) →
      (∀ ℓ ∈ M, ℓ.toSet ≠ ℓ₀.toLine2D.toSet) →
      (Finset.univ.filter fun p : (M → Bool) × M ↦
        ArrInZone M ℓ₀.toLine2D p.1 ∧ ArrIsFacet M p.1 p.2).card ≤ 10 * M.card + 2 by
    convert hmain L hdist hne using 2; ext x; simp
  intro L hdist hne
  let shearLine : Line2D → Line2D := fun ℓ ↦
    ⟨ℓ.a + ℓ.b * ℓ₀.slope, ℓ.b, ℓ.c - ℓ.b * ℓ₀.intercept, by
      by_contra hc; push Not at hc
      have hb0 : ℓ.b = 0 := hc.2
      have ha0 : ℓ.a = 0 := by rw [hb0, zero_mul, add_zero] at hc; exact hc.1
      exact ℓ.nondegenerate.elim (not_not.2 ha0) (not_not.2 hb0)⟩
  let unshearLine : Line2D → Line2D := fun ℓ ↦
    ⟨ℓ.a - ℓ.b * ℓ₀.slope, ℓ.b, ℓ.c + ℓ.b * ℓ₀.intercept, by
      by_contra hc; push Not at hc
      have hb0 : ℓ.b = 0 := hc.2
      have ha0 : ℓ.a = 0 := by rw [hb0, zero_mul, sub_zero] at hc; exact hc.1
      exact ℓ.nondegenerate.elim (not_not.2 ha0) (not_not.2 hb0)⟩
  have hinv : ∀ ℓ, unshearLine (shearLine ℓ) = ℓ := fun ℓ ↦ by
    ext <;> simp [shearLine, unshearLine]
  have hsh_inj : Function.Injective shearLine := fun a b h ↦ by
    have := congrArg unshearLine h; rwa [hinv, hinv] at this
  let psi : Pt → Pt := fun p ↦ mkPt (p 0) (p 1 - (ℓ₀.slope * p 0 + ℓ₀.intercept))
  have hpsi_eval : ∀ (ℓ : Line2D) (p : Pt), (shearLine ℓ).eval (psi p) = ℓ.eval p := by
    intro ℓ p; simp only [Line2D.eval_coords, shearLine, psi, mkPt_zero, mkPt_one]; ring
  have hpsi_ℓ0 : ∀ p : Pt, (Line2D.horizontal 0).eval (psi p) = -(ℓ₀.toLine2D.eval p) := by
    intro p; simp only [Line2D.eval_horizontal, NonVerticalLine.eval_toLine2D, psi, mkPt_one]; ring
  set L' : Finset Line2D := L.image shearLine
  have hL'_card : L'.card = L.card := Finset.card_image_of_injective _ hsh_inj
  have hL'_dist : ∀ ℓ₁ ∈ L', ∀ ℓ₂ ∈ L', ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂ := by
    intro a ha b hb heq
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have hset : a'.toSet = b'.toSet := by
      ext p
      have hp : psi p ∈ (shearLine a').toSet ↔ psi p ∈ (shearLine b').toSet := by rw [heq]
      rwa [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval, hpsi_eval, hpsi_eval,
        ← Line2D.mem_toSet_iff_eval, ← Line2D.mem_toSet_iff_eval] at hp
    rw [hdist a' ha' b' hb' hset]
  have hL'_ne0 : ∀ ℓ ∈ L', ℓ.toSet ≠ (Line2D.horizontal 0).toSet := by
    intro a ha heq
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    apply hne a' ha'
    ext p
    have hp : psi p ∈ (shearLine a').toSet ↔ psi p ∈ (Line2D.horizontal 0).toSet := by rw [heq]
    rw [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval, hpsi_eval, hpsi_ℓ0, neg_eq_zero,
      ← Line2D.mem_toSet_iff_eval, ← Line2D.mem_toSet_iff_eval] at hp
    exact hp
  have hbound := zone_horiz0_facet_card_le L' hL'_dist hL'_ne0
  rw [hL'_card] at hbound
  have hmem_L : ∀ x : L', unshearLine x.1 ∈ L := fun x ↦ by
    obtain ⟨ℓ, hℓ, hℓeq⟩ := Finset.mem_image.1 x.2
    rw [← hℓeq, hinv]; exact hℓ
  let mapSh : (L → Bool) × L → (L' → Bool) × L' := fun ⟨σ, ℓ⟩ ↦
    (fun x ↦ σ ⟨unshearLine x.1, hmem_L x⟩,
      ⟨shearLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩)
  have hinj : Function.Injective mapSh := by
    intro a b heq
    have h2 : a.2 = b.2 := Subtype.ext (hsh_inj (congrArg (fun x ↦ x.2.1) heq))
    have h1 : a.1 = b.1 := by
      funext ℓ
      have hval := congrFun (congrArg Prod.fst heq)
        ⟨shearLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩
      dsimp only [mapSh] at hval
      have hsub : (⟨unshearLine (shearLine ℓ.1),
          hmem_L ⟨shearLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩⟩ : L) = ℓ :=
        Subtype.ext (hinv ℓ.1)
      simpa only [hsub] using hval
    exact Prod.ext h1 h2
  set S := Finset.univ.filter fun p : (L → Bool) × L ↦
    ArrInZone L ℓ₀.toLine2D p.1 ∧ ArrIsFacet L p.1 p.2
  set S' := Finset.univ.filter fun p : (L' → Bool) × L' ↦
    ArrInZone L' (Line2D.horizontal 0) p.1 ∧ ArrIsFacet L' p.1 p.2
  have hsub : S.image mapSh ⊆ S' := by
    intro y hy
    obtain ⟨⟨σ, ℓ⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨⟨⟨q0, hq0⟩, ⟨p0, hp0_0, hp0⟩⟩, ⟨qf, hqf0, hqf⟩⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hev_x : ∀ (x : L') (p : Pt), x.1.eval (psi p) = (unshearLine x.1).eval p := by
      intro x p
      obtain ⟨m, _, hm⟩ := Finset.mem_image.1 x.2
      rw [← hm, hinv, hpsi_eval]
    refine ⟨⟨⟨psi q0, fun x ↦ by simpa only [lineSat, hev_x] using hq0 ⟨unshearLine x.1, hmem_L x⟩⟩,
      ⟨psi p0, by rw [hpsi_ℓ0, hp0_0, neg_zero],
        fun x ↦ by simpa only [lineSatClosed, hev_x] using hp0 ⟨unshearLine x.1, hmem_L x⟩⟩⟩,
      ⟨psi qf, by rw [hpsi_eval]; exact hqf0, fun x hx ↦ ?_⟩⟩
    have hne_l : (⟨unshearLine x.1, hmem_L x⟩ : L) ≠ ℓ := by
      intro h; apply hx; apply Subtype.ext
      have hx_eq : unshearLine x.1 = ℓ.1 := congrArg Subtype.val h
      have hsh := congrArg shearLine hx_eq
      obtain ⟨m, _, hm⟩ := Finset.mem_image.1 x.2
      rw [← hm, hinv] at hsh; exact hm.symm.trans hsh
    simpa only [lineSat, hev_x] using hqf ⟨unshearLine x.1, hmem_L x⟩ hne_l
  calc S.card = (S.image mapSh).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S'.card := Finset.card_le_card hsub
    _ ≤ 10 * L.card + 2 := hbound

end Papers.arxiv_2604_23330

end
