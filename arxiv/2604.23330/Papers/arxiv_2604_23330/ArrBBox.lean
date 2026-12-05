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

public import Papers.arxiv_2604_23330.ZoneTheorem

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Arrangement Complexity and Bounding-Box Exactness

This module pairs with `ZoneTheorem.lean` to provide the remaining convex-geometric facts needed
by the incremental DCEL algorithm in `LineArrDCEL.lean` and `AlgoGeneral.lean`:

* `arr_facet_sum_le`: across all cells of a planar arrangement `𝒜(L)`, the total number of
  `(cell, facet)` pairs is at most `2 * L.card ^ 2`.
* `BBoxValid`, `bbox_abs_eval_lt`, `bbox_distinct_on_walls`, `bbox_facet_witness_in_box`:
  properties of a bounding box `(-X_M, X_M) × (-Y_M, Y_M)` enclosing all pairwise intersections.
* `closedCell_eq_nonBoxFacets`: every unbounded closed cell of `𝒜(Ls)` equals the intersection of
  the closed half-planes of its non-box facets inside `(-X_M, X_M) × (-Y_M, Y_M)`.

## Main definitions

* `BBoxValid`: bounding-box containment predicate for a list of non-vertical lines.

## Main results

* `arr_facet_sum_le`: global arrangement facet count `≤ 2 * L.card ^ 2`.
* `closedCell_eq_nonBoxFacets`: exact unbounded closed cell characterization from clipped facets.
-/

public section

namespace Papers.arxiv_2604_23330

/-- **Global arrangement facet sum**: across all cells of `𝒜(L)`, the total number of
`(cell, facet)` pairs is at most `2 * L.card ^ 2`. -/
theorem arr_facet_sum_le (L : Finset Line2D)
    [DecidablePred fun p : (L → Bool) × L ↦ ArrCellNonempty L p.1 ∧ ArrIsFacet L p.1 p.2]
    [Fintype ((L → Bool) × L)] :
    (Finset.univ.filter fun p : (L → Bool) × L ↦
      ArrCellNonempty L p.1 ∧ ArrIsFacet L p.1 p.2).card ≤ 2 * L.card ^ 2 := by
  classical
  suffices hmain : ∀ (M : Finset Line2D),
      (Finset.univ.filter fun p : (M → Bool) × M ↦
        ArrCellNonempty M p.1 ∧ ArrIsFacet M p.1 p.2).card ≤ 2 * M.card ^ 2 by
    convert hmain L using 2; ext x; simp
  intro L
  have hperLine : ∀ ℓ : L,
      (Finset.univ.filter fun σ : L → Bool ↦ ArrIsFacet L σ ℓ).card ≤ 2 * L.card := by
    intro ℓ
    have hex_p0 : ∃ p0 : Pt, ℓ.1.eval p0 = 0 := by
      rcases ℓ.1.nondegenerate with ha | hb
      · refine ⟨mkPt (ℓ.1.c / ℓ.1.a) 0, ?_⟩
        simp only [Line2D.eval_coords, mkPt_zero, mkPt_one, mul_zero,
          add_zero]; field_simp [ha]; ring
      · refine ⟨mkPt 0 (ℓ.1.c / ℓ.1.b), ?_⟩
        simp only [Line2D.eval_coords, mkPt_zero, mkPt_one, mul_zero,
          zero_add]; field_simp [hb]; ring
    obtain ⟨p0, hp0⟩ := hex_p0
    let v : Pt := mkPt (-ℓ.1.b) ℓ.1.a
    have hparam : ∀ p : Pt, ℓ.1.eval p = 0 → ∃ t : ℝ, p = p0 + t • v := by
      intro p hp
      have hnorm : ℓ.1.a ^ 2 + ℓ.1.b ^ 2 ≠ 0 := by
        rcases ℓ.1.nondegenerate with ha | hb <;> positivity
      have hdiff : ℓ.1.a * (p 0 - p0 0) + ℓ.1.b * (p 1 - p0 1) = 0 := by
        simp only [Line2D.eval_coords] at hp hp0; linarith
      refine ⟨((p 1 - p0 1) * ℓ.1.a - (p 0 - p0 0) * ℓ.1.b) / (ℓ.1.a ^ 2 + ℓ.1.b ^ 2), ?_⟩
      apply pt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, mkPt_zero,
        mkPt_one] <;> field_simp [hnorm]
      · have h1 : ℓ.1.a * (ℓ.1.a * (p 0 - p0 0) + ℓ.1.b * (p 1 - p0 1)) = 0 := by
          rw [hdiff, mul_zero]
        linarith
      · have h2 : ℓ.1.b * (ℓ.1.a * (p 0 - p0 0) + ℓ.1.b * (p 1 - p0 1)) = 0 := by
          rw [hdiff, mul_zero]
        linarith
    let crossT : L → Finset ℝ := fun ℓ' ↦
      let slope := ℓ'.1.a * v 0 + ℓ'.1.b * v 1
      if slope = 0 then ∅ else {-(ℓ'.1.eval p0) / slope}
    set cuts : Finset ℝ := (Finset.univ.erase ℓ).biUnion crossT
    have hcuts_card : cuts.card ≤ L.card - 1 := by
      calc cuts.card ≤ ∑ x ∈ Finset.univ.erase ℓ, (crossT x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Finset.univ.erase ℓ, 1 := Finset.sum_le_sum fun x _ ↦ by
            dsimp only [crossT]; split_ifs <;> simp
        _ = (Finset.univ.erase ℓ).card := by simp
        _ = L.card - 1 := by simp [Finset.card_erase_of_mem]
    let rank : ℝ → Fin (cuts.card + 1) := fun t ↦
      ⟨(cuts.filter (· < t)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
    set Sℓ := Finset.univ.filter fun σ : L → Bool ↦ ArrIsFacet L σ ℓ
    let f : {σ // σ ∈ Sℓ} → Bool × Fin (cuts.card + 1) := fun ⟨σ, hσ⟩ ↦
      let hp : ArrIsFacet L σ ℓ := (Finset.mem_filter.1 hσ).2
      let p := Classical.choose hp
      let ht := hparam p (Classical.choose_spec hp).1
      (σ ℓ, rank (Classical.choose ht))
    have hf_inj : Function.Injective f := by
      rintro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq
      apply Subtype.ext
      dsimp only
      have hℓ_eq : σ₁ ℓ = σ₂ ℓ := congrArg Prod.fst heq
      set p₁ := Classical.choose (Finset.mem_filter.1 hσ₁).2
      set p₂ := Classical.choose (Finset.mem_filter.1 hσ₂).2
      set t₁ := Classical.choose (hparam p₁ (Classical.choose_spec (Finset.mem_filter.1 hσ₁).2).1)
      set t₂ := Classical.choose (hparam p₂ (Classical.choose_spec (Finset.mem_filter.1 hσ₂).2).1)
      have hrk_eq : (rank t₁).val = (rank t₂).val := congrArg (fun z ↦ z.2.val) heq
      have hp₁_eq : p₁ = p0 + t₁ • v :=
        Classical.choose_spec (hparam p₁ (Classical.choose_spec (Finset.mem_filter.1 hσ₁).2).1)
      have hp₂_eq : p₂ = p0 + t₂ • v :=
        Classical.choose_spec (hparam p₂ (Classical.choose_spec (Finset.mem_filter.1 hσ₂).2).1)
      have hsat₁ : ∀ ℓ' : L, ℓ' ≠ ℓ → lineSat (σ₁ ℓ') ℓ'.1 p₁ :=
        (Classical.choose_spec (Finset.mem_filter.1 hσ₁).2).2
      have hsat₂ : ∀ ℓ' : L, ℓ' ≠ ℓ → lineSat (σ₂ ℓ') ℓ'.1 p₂ :=
        (Classical.choose_spec (Finset.mem_filter.1 hσ₂).2).2
      have hno_cut : ∀ c ∈ cuts, ¬(min t₁ t₂ ≤ c ∧ c ≤ max t₁ t₂) := by
        intro c hc ⟨hlo, hhi⟩
        have hc_ne1 : c ≠ t₁ := by
          intro hct
          obtain ⟨x, hx, hxc⟩ := Finset.mem_biUnion.1 hc
          have hx_ne : x ≠ ℓ := (Finset.mem_erase.1 hx).1
          dsimp only [crossT] at hxc
          split_ifs at hxc with hs0
          · simp at hxc
          · rw [Finset.mem_singleton] at hxc
            have hev : x.1.eval p₁ = 0 := by
              rw [hp₁_eq]; simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply,
                smul_eq_mul]
              rw [← hct, hxc]; simp only [Line2D.eval_coords] at hs0 ⊢; field_simp [hs0]; ring
            have h1 := hsat₁ x hx_ne
            rw [lineSat_iff_eval, hev] at h1; split_ifs at h1 <;> linarith
        have hc_ne2 : c ≠ t₂ := by
          intro hct
          obtain ⟨x, hx, hxc⟩ := Finset.mem_biUnion.1 hc
          have hx_ne : x ≠ ℓ := (Finset.mem_erase.1 hx).1
          dsimp only [crossT] at hxc
          split_ifs at hxc with hs0
          · simp at hxc
          · rw [Finset.mem_singleton] at hxc
            have hev : x.1.eval p₂ = 0 := by
              rw [hp₂_eq]; simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply,
                smul_eq_mul]
              rw [← hct, hxc]; simp only [Line2D.eval_coords] at hs0 ⊢; field_simp [hs0]; ring
            have h2 := hsat₂ x hx_ne
            rw [lineSat_iff_eval, hev] at h2; split_ifs at h2 <;> linarith
        rcases le_total t₁ t₂ with hle | hle
        · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
          have hlt1 : t₁ < c := lt_of_le_of_ne hlo hc_ne1.symm
          have hlt2 : c < t₂ := lt_of_le_of_ne hhi hc_ne2
          have hss : cuts.filter (· < t₁) ⊂ cuts.filter (· < t₂) := by
            rw [Finset.ssubset_iff_of_subset (fun z hz ↦ by
              simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le hle⟩)]
            exact ⟨c, Finset.mem_filter.2 ⟨hc, hlt2⟩, fun h ↦ by
              simp only [Finset.mem_filter] at h; linarith⟩
          have := Finset.card_lt_card hss
          dsimp only [rank] at hrk_eq; omega
        · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
          have hlt1 : t₂ < c := lt_of_le_of_ne hlo hc_ne2.symm
          have hlt2 : c < t₁ := lt_of_le_of_ne hhi hc_ne1
          have hss : cuts.filter (· < t₂) ⊂ cuts.filter (· < t₁) := by
            rw [Finset.ssubset_iff_of_subset (fun z hz ↦ by
              simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le hle⟩)]
            exact ⟨c, Finset.mem_filter.2 ⟨hc, hlt2⟩, fun h ↦ by
              simp only [Finset.mem_filter] at h; linarith⟩
          have := Finset.card_lt_card hss
          dsimp only [rank] at hrk_eq; omega
      funext x
      by_cases hx : x = ℓ
      · rw [hx, hℓ_eq]
      · have h1 := hsat₁ x hx
        have h2 := hsat₂ x hx
        rw [hp₁_eq] at h1; rw [hp₂_eq] at h2
        have hmul : 0 < x.1.eval (p0 + t₁ • v) * x.1.eval (p0 + t₂ • v) := by
          set s := x.1.a * v 0 + x.1.b * v 1
          have hev : ∀ t : ℝ, x.1.eval (p0 + t • v) = x.1.eval p0 + t * s := by
            intro t; simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              s]; ring
          rw [hev t₁, hev t₂]
          by_cases hs : s = 0
          · simp only [hs, mul_zero, add_zero]
            have hne0 : x.1.eval p0 ≠ 0 := by
              rw [lineSat_iff_eval, hev t₁, hs, mul_zero, add_zero] at h1
              split_ifs at h1 <;> linarith
            exact mul_self_pos.2 hne0
          · set c := -(x.1.eval p0) / s
            have hc_mem : c ∈ cuts := Finset.mem_biUnion.2
              ⟨x, Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩, by simp [crossT, hs, c, s]⟩
            have hnot := hno_cut c hc_mem
            have hfac : ∀ t : ℝ, x.1.eval p0 + t * s = s * (t - c) := by
              intro t; dsimp only [c]; field_simp [hs]; ring
            rw [hfac t₁, hfac t₂]
            have hs2 : 0 < s * s := mul_self_pos.2 hs
            have hne_c1 : c ≠ t₁ := fun h ↦
              hnot ⟨by rw [h]; exact min_le_left _ _, by rw [h]; exact le_max_left _ _⟩
            have hne_c2 : c ≠ t₂ := fun h ↦
              hnot ⟨by rw [h]; exact min_le_right _ _, by rw [h]; exact le_max_right _ _⟩
            have hprod : 0 < (t₁ - c) * (t₂ - c) := by
              rcases lt_or_gt_of_ne hne_c1 with h1 | h1 <;>
                rcases lt_or_gt_of_ne hne_c2 with h2 | h2
              · nlinarith
              · exact absurd ⟨(min_le_right _ _).trans h2.le, h1.le.trans (le_max_left _ _)⟩ hnot
              · exact absurd ⟨(min_le_left _ _).trans h1.le, h2.le.trans (le_max_right _ _)⟩ hnot
              · nlinarith
            nlinarith
        rw [lineSat_iff_eval] at h1 h2
        cases h1b : σ₁ x <;> cases h2b : σ₂ x <;>
          simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · rfl
        · nlinarith
        · nlinarith
        · rfl
    have hcard : Sℓ.card ≤ Fintype.card (Bool × Fin (cuts.card + 1)) := by
      calc Sℓ.card = Sℓ.attach.card := Finset.card_attach.symm
        _ = (Sℓ.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (Finset.univ : Finset (Bool × Fin (cuts.card + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (Bool × Fin (cuts.card + 1)) := rfl
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
    have hLpos : 1 ≤ L.card := Finset.card_pos.2 ⟨ℓ.1, ℓ.2⟩
    omega
  set S := Finset.univ.filter fun p : (L → Bool) × L ↦ ArrCellNonempty L p.1 ∧ ArrIsFacet L p.1 p.2
  have hS_le : S.card ≤ ∑ ℓ : L, (Finset.univ.filter fun σ : L → Bool ↦ ArrIsFacet L σ ℓ).card := by
    have hsub : S ⊆ Finset.univ.biUnion fun ℓ : L ↦
        (Finset.univ.filter fun σ : L → Bool ↦ ArrIsFacet L σ ℓ).image (fun σ ↦ (σ, ℓ)) := by
      intro ⟨σ, ℓ⟩ hp
      exact Finset.mem_biUnion.2 ⟨ℓ, Finset.mem_univ _,
        Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hp).2.2⟩, rfl⟩⟩
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ ℓ : L, ((Finset.univ.filter fun σ : L → Bool ↦ ArrIsFacet L σ ℓ).image
            (fun σ ↦ (σ, ℓ))).card := Finset.card_biUnion_le
      _ ≤ ∑ ℓ : L, (Finset.univ.filter fun σ : L → Bool ↦ ArrIsFacet L σ ℓ).card :=
        Finset.sum_le_sum fun ℓ _ ↦ Finset.card_image_le
  calc S.card ≤ ∑ ℓ : L, (Finset.univ.filter fun σ : L → Bool ↦ ArrIsFacet L σ ℓ).card := hS_le
    _ ≤ ∑ _ℓ : L, 2 * L.card := Finset.sum_le_sum fun ℓ _ ↦ hperLine ℓ
    _ = L.card * (2 * L.card) := by simp
    _ = 2 * L.card ^ 2 := by ring

/-! ### Bounding-box exactness for unbounded closed cells -/

/-- Bounding-box validity predicate for a finite list `Ls` of non-vertical lines:
`XM > 0`, `YM > 0`, every pairwise intersection of two lines with distinct slopes lies strictly in
`(-XM, XM)`, and every line hits `x = ±XM` strictly inside `(-YM, YM)`. -/
@[expose] def BBoxValid (Ls : List NonVerticalLine) (XM YM : ℝ) : Prop :=
  0 < XM ∧ 0 < YM ∧
  (∀ ℓ₁ ∈ Ls, ∀ ℓ₂ ∈ Ls, ℓ₁.slope ≠ ℓ₂.slope →
    |(ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)| < XM) ∧
  (∀ ℓ ∈ Ls, |ℓ.slope| * XM + |ℓ.intercept| < YM)

/-- Every point on a line `ℓ ∈ Ls` with `|x| ≤ XM` automatically has `|y| < YM`. -/
theorem bbox_abs_eval_lt {Ls : List NonVerticalLine} {XM YM : ℝ} (hB : BBoxValid Ls XM YM)
    {ℓ : NonVerticalLine} (hℓ : ℓ ∈ Ls) {x : ℝ} (hx : |x| ≤ XM) :
    |ℓ.eval x| < YM := by
  have h1 := hB.2.2.2 ℓ hℓ
  have h2 : |ℓ.slope * x + ℓ.intercept| ≤ |ℓ.slope| * XM + |ℓ.intercept| := by
    calc |ℓ.slope * x + ℓ.intercept|
        ≤ |ℓ.slope * x| + |ℓ.intercept| := abs_add_le _ _
      _ = |ℓ.slope| * |x| + |ℓ.intercept| := by rw [abs_mul]
      _ ≤ |ℓ.slope| * XM + |ℓ.intercept| := by gcongr
  exact lt_of_le_of_lt h2 h1

/-- Two distinct non-vertical lines in `Ls` have distinct values at `x = ±XM`. -/
theorem bbox_distinct_on_walls {Ls : List NonVerticalLine} {XM YM : ℝ} (hB : BBoxValid Ls XM YM)
    {ℓ₁ ℓ₂ : NonVerticalLine} (h1 : ℓ₁ ∈ Ls) (h2 : ℓ₂ ∈ Ls) (hne : ℓ₁ ≠ ℓ₂) :
    ℓ₁.eval (-XM) ≠ ℓ₂.eval (-XM) ∧ ℓ₁.eval XM ≠ ℓ₂.eval XM := by
  constructor <;> intro heq <;> simp only [NonVerticalLine.eval_coords] at heq
  · by_cases hs : ℓ₁.slope = ℓ₂.slope
    · rw [hs] at heq; exact hne (NonVerticalLine.ext hs (by linarith))
    · have hsub : ℓ₁.slope - ℓ₂.slope ≠ 0 := sub_ne_zero.2 hs
      have hcross : (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope) = -XM := by
        field_simp [hsub]; linarith
      have hlt := hB.2.2.1 ℓ₁ h1 ℓ₂ h2 hs
      rw [hcross, abs_neg, abs_of_pos hB.1] at hlt; linarith
  · by_cases hs : ℓ₁.slope = ℓ₂.slope
    · rw [hs] at heq; exact hne (NonVerticalLine.ext hs (by linarith))
    · have hsub : ℓ₁.slope - ℓ₂.slope ≠ 0 := sub_ne_zero.2 hs
      have hcross : (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope) = XM := by
        field_simp [hsub]; linarith
      have hlt := hB.2.2.1 ℓ₁ h1 ℓ₂ h2 hs
      rw [hcross, abs_of_pos hB.1] at hlt; linarith

/-- **Every facet of an unbounded cell of `Ls` hits the open bounding box
`(-XM, XM) × (-YM, YM)`**. -/
theorem bbox_facet_witness_in_box {Ls : List NonVerticalLine} {XM YM : ℝ}
    (hB : BBoxValid Ls XM YM) {ℓ : NonVerticalLine} (hℓ : ℓ ∈ Ls) {σ : NonVerticalLine → Bool}
    {p : Pt} (hpℓ : p 1 = ℓ.eval (p 0))
    (hp : ∀ ℓ' ∈ Ls, ℓ' ≠ ℓ → lineSat (σ ℓ') ℓ'.toLine2D p) :
    ∃ p' : Pt, |p' 0| < XM ∧ |p' 1| < YM ∧ p' 1 = ℓ.eval (p' 0) ∧
      ∀ ℓ' ∈ Ls, ℓ' ≠ ℓ → lineSat (σ ℓ') ℓ'.toLine2D p' := by
  by_cases hin : |p 0| < XM
  · exact ⟨p, hin, hpℓ ▸ bbox_abs_eval_lt hB hℓ hin.le, hpℓ, hp⟩
  · have hex_bound : ∃ M : ℝ, 0 ≤ M ∧ M < XM ∧
        ∀ ℓ' ∈ Ls, ℓ'.slope ≠ ℓ.slope →
          |(ℓ'.intercept - ℓ.intercept) / (ℓ.slope - ℓ'.slope)| ≤ M := by
      clear hpℓ hp hin
      have haux : ∀ s : List NonVerticalLine, (∀ ℓ' ∈ s, ℓ' ∈ Ls) →
          ∃ M : ℝ, 0 ≤ M ∧ M < XM ∧
            ∀ ℓ' ∈ s, ℓ'.slope ≠ ℓ.slope →
              |(ℓ'.intercept - ℓ.intercept) / (ℓ.slope - ℓ'.slope)| ≤ M := by
        intro s
        induction s with
        | nil => intro _; exact ⟨0, le_rfl, hB.1, fun _ h ↦ by cases h⟩
        | cons a as ih =>
          intro hall
          obtain ⟨M, hM0, hMX, hM⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
          by_cases hs : a.slope = ℓ.slope
          · refine ⟨M, hM0, hMX, fun ℓ' hℓ' hne ↦ ?_⟩
            rcases List.mem_cons.1 hℓ' with rfl | hmem
            · exact absurd hs hne
            · exact hM ℓ' hmem hne
          · have hlt := hB.2.2.1 ℓ hℓ a (hall a List.mem_cons_self) (Ne.symm hs)
            refine ⟨max M |(a.intercept - ℓ.intercept) / (ℓ.slope - a.slope)|,
              le_max_of_le_left hM0, max_lt hMX hlt, fun ℓ' hℓ' hne ↦ ?_⟩
            rcases List.mem_cons.1 hℓ' with rfl | hmem
            · exact le_max_right _ _
            · exact (hM ℓ' hmem hne).trans (le_max_left _ _)
      exact haux Ls fun _ h ↦ h
    obtain ⟨M, hM0, hMX, hM⟩ := hex_bound
    set x' : ℝ := if 0 ≤ p 0 then (M + XM) / 2 else -(M + XM) / 2
    have hx'_abs : |x'| < XM := by
      dsimp only [x']; split_ifs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    refine ⟨mkPt x' (ℓ.eval x'), by simpa using hx'_abs,
      by simpa using bbox_abs_eval_lt hB hℓ hx'_abs.le, by simp, fun ℓ' hℓ' hne ↦ ?_⟩
    have hsat := hp ℓ' hℓ' hne
    have hev : ∀ x : ℝ, ℓ'.toLine2D.eval (mkPt x (ℓ.eval x)) =
        (ℓ'.slope - ℓ.slope) * x + (ℓ'.intercept - ℓ.intercept) := by
      intro x; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords, NonVerticalLine.eval_coords, mkPt_zero,
          mkPt_one]; ring
    have hp_eq : p = mkPt (p 0) (ℓ.eval (p 0)) := by apply pt_ext <;> simp [hpℓ]
    rw [hp_eq, lineSat_iff_eval, hev] at hsat
    rw [lineSat_iff_eval, hev]
    by_cases hs : ℓ'.slope = ℓ.slope
    · rw [hs, sub_self, zero_mul, zero_add] at hsat ⊢; exact hsat
    · set xc := (ℓ'.intercept - ℓ.intercept) / (ℓ.slope - ℓ'.slope)
      have hxc : |xc| ≤ M := hM ℓ' hℓ' hs
      have hsub : ℓ'.slope - ℓ.slope ≠ 0 := sub_ne_zero.2 hs
      have hfac : ∀ x : ℝ, (ℓ'.slope - ℓ.slope) * x + (ℓ'.intercept - ℓ.intercept) =
          (ℓ'.slope - ℓ.slope) * (x - xc) := by
        intro x; dsimp only [xc]
        have hsub' : ℓ.slope - ℓ'.slope ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
        field_simp [hsub']; ring
      rw [hfac] at hsat ⊢
      have hsame_sign : 0 < (x' - xc) * (p 0 - xc) := by
        rcases abs_le.1 hxc with ⟨hxc_l, hxc_u⟩
        dsimp only [x']
        split_ifs with h0
        · have hp_ge : XM ≤ p 0 := by rw [abs_of_nonneg h0] at hin; linarith
          nlinarith
        · push Not at h0
          have hp_le : p 0 ≤ -XM := by rw [abs_of_neg h0] at hin; linarith
          nlinarith
      have hs2 : 0 < (ℓ'.slope - ℓ.slope) * (ℓ'.slope - ℓ.slope) := mul_self_pos.2 hsub
      split_ifs at hsat ⊢
      · have hprod : 0 < ((ℓ'.slope - ℓ.slope) * (x' - xc)) *
            ((ℓ'.slope - ℓ.slope) * (p 0 - xc)) := by nlinarith
        exact pos_of_mul_pos_left hprod hsat.le
      · have hprod : 0 < ((ℓ'.slope - ℓ.slope) * (x' - xc)) *
            ((ℓ'.slope - ℓ.slope) * (p 0 - xc)) := by nlinarith
        exact neg_of_mul_pos_left hprod hsat.le

/-- **Exact Unbounded Closed Cell Theorem**:
If `F ⊆ Ls` contains every line `ℓ ∈ Ls` that has a facet witness strictly inside
`(-XM, XM) × (-YM, YM)` for a nonempty cell `C_σ`, then a point `p ∈ ℝ²` satisfies all closed
half-planes of `Ls` iff it satisfies those of `F`. -/
theorem closedCell_eq_nonBoxFacets {Ls F : List NonVerticalLine} {XM YM : ℝ}
    (hB : BBoxValid Ls XM YM) (hFsub : ∀ ℓ ∈ F, ℓ ∈ Ls)
    {σ : NonVerticalLine → Bool}
    (hne : ∃ q : Pt, ∀ ℓ ∈ Ls, lineSat (σ ℓ) ℓ.toLine2D q)
    (hFcov : ∀ ℓ ∈ Ls,
      (∃ p : Pt, |p 0| < XM ∧ |p 1| < YM ∧ p 1 = ℓ.eval (p 0) ∧
        ∀ ℓ' ∈ Ls, ℓ' ≠ ℓ → lineSat (σ ℓ') ℓ'.toLine2D p) → ℓ ∈ F)
    (p : Pt) :
    (∀ ℓ ∈ Ls, lineSatClosed (σ ℓ) ℓ.toLine2D p) ↔
    (∀ ℓ ∈ F, lineSatClosed (σ ℓ) ℓ.toLine2D p) := by
  classical
  constructor
  · exact fun hall ℓ hℓ ↦ hall ℓ (hFsub ℓ hℓ)
  · intro hF
    by_contra hnot
    push Not at hnot
    obtain ⟨q0, hq0⟩ := hne
    have hex_q : ∃ q : Pt, (∀ ℓ ∈ Ls, lineSat (σ ℓ) ℓ.toLine2D q) ∧
        ∀ ℓ₁ ∈ Ls, ∀ ℓ₂ ∈ Ls, ℓ₁ ≠ ℓ₂ → ∀ t : ℝ, 0 < t → t < 1 →
          ¬(ℓ₁.toLine2D.eval ((1 - t) • q + t • p) = 0 ∧
            ℓ₂.toLine2D.eval ((1 - t) • q + t • p) = 0) := by
      have hex_rad : ∃ δ : ℝ, 0 < δ ∧ ∀ r : Pt, |r 0 - q0 0| < δ → |r 1 - q0 1| < δ →
          ∀ ℓ ∈ Ls, lineSat (σ ℓ) ℓ.toLine2D r := by
        have haux : ∀ s : List NonVerticalLine, (∀ ℓ ∈ s, ℓ ∈ Ls) →
            ∃ δ : ℝ, 0 < δ ∧ ∀ r : Pt, |r 0 - q0 0| < δ → |r 1 - q0 1| < δ →
              ∀ ℓ ∈ s, lineSat (σ ℓ) ℓ.toLine2D r := by
          intro s
          induction s with
          | nil => intro _; exact ⟨1, one_pos, fun _ _ _ _ h ↦ by cases h⟩
          | cons a as ih =>
            intro hall
            obtain ⟨δ₁, hδ₁, h1⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
            have hqa := hq0 a (hall a List.mem_cons_self)
            set M := |a.slope| + 2
            set δ₂ := |a.toLine2D.eval q0| / (2 * M)
            have hδ₂ : 0 < δ₂ := by
              apply div_pos _ (by positivity)
              rw [abs_pos]; rw [lineSat_iff_eval] at hqa; split_ifs at hqa <;> linarith
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr0 hr1 ℓ hℓ ↦ ?_⟩
            rcases List.mem_cons.1 hℓ with rfl | hmem
            · have hdiff : ℓ.toLine2D.eval r - ℓ.toLine2D.eval q0 =
                  ℓ.slope * (r 0 - q0 0) - (r 1 - q0 1) := by
                simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
                  NonVerticalLine.toLine2D_c, Line2D.eval_coords]; ring
              have habs : |ℓ.toLine2D.eval r - ℓ.toLine2D.eval q0| < |ℓ.toLine2D.eval q0| := by
                rw [hdiff]
                have hM : 0 < M := by positivity
                have hpos_q : 0 < |ℓ.toLine2D.eval q0| := by
                  rw [abs_pos]; rw [lineSat_iff_eval] at hqa; split_ifs at hqa <;> linarith
                have hr0' : |r 0 - q0 0| < δ₂ := lt_of_lt_of_le hr0 (min_le_right _ _)
                have hr1' : |r 1 - q0 1| < δ₂ := lt_of_lt_of_le hr1 (min_le_right _ _)
                calc |ℓ.slope * (r 0 - q0 0) - (r 1 - q0 1)|
                    ≤ |ℓ.slope * (r 0 - q0 0)| + |r 1 - q0 1| := abs_sub _ _
                  _ = |ℓ.slope| * |r 0 - q0 0| + |r 1 - q0 1| := by rw [abs_mul]
                  _ ≤ |ℓ.slope| * δ₂ + δ₂ := by nlinarith [abs_nonneg ℓ.slope]
                  _ < M * δ₂ := by dsimp [M]; nlinarith
                  _ = |ℓ.toLine2D.eval q0| / 2 := by dsimp only [δ₂]; field_simp [hM.ne']
                  _ < |ℓ.toLine2D.eval q0| := by linarith
              rw [lineSat_iff_eval] at hqa ⊢
              rcases abs_lt.1 habs with ⟨hl, hu⟩
              split_ifs at hqa ⊢
              · rw [abs_of_pos hqa] at hl; linarith
              · rw [abs_of_neg hqa] at hu; linarith
            · exact h1 r (lt_of_lt_of_le hr0 (min_le_left _ _))
                (lt_of_lt_of_le hr1 (min_le_left _ _)) ℓ hmem
        exact haux Ls fun _ h ↦ h
      obtain ⟨δ, hδ, hrad⟩ := hex_rad
      have hpq0 : p ≠ q0 := by
        obtain ⟨ℓ, hℓ, hbad⟩ := hnot
        intro heq; subst heq
        have h1 := hq0 ℓ hℓ
        rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval] at hbad
        split_ifs at h1 hbad <;> linarith
      let u : Pt := if p 1 ≠ q0 1 then mkPt 1 0 else mkPt 0 1
      have hdet_ne : ∀ (v : Pt), (v 0 - p 0) * u 1 - (v 1 - p 1) * u 0 = 0 →
          v 1 = p 1 ∧ u = mkPt 1 0 ∨ v 0 = p 0 ∧ u = mkPt 0 1 := by
        intro v h0
        dsimp only [u] at h0 ⊢
        split_ifs at h0 ⊢
        · left; simp only [mkPt_zero, mkPt_one, mul_zero, mul_one, zero_sub, neg_eq_zero] at h0
          exact ⟨sub_eq_zero.1 h0, rfl⟩
        · right; simp only [mkPt_zero, mkPt_one, mul_zero, mul_one, sub_zero] at h0
          exact ⟨sub_eq_zero.1 h0, rfl⟩
      have hex_s : ∃ s : ℝ, |s| < δ ∧
          ∀ ℓ₁ ∈ Ls, ∀ ℓ₂ ∈ Ls, ℓ₁ ≠ ℓ₂ → ∀ t : ℝ, 0 < t → t < 1 →
            ¬(ℓ₁.toLine2D.eval ((1 - t) • (q0 + s • u) + t • p) = 0 ∧
              ℓ₂.toLine2D.eval ((1 - t) • (q0 + s • u) + t • p) = 0) := by
        let badFor : NonVerticalLine × NonVerticalLine → List ℝ := fun ⟨ℓ₁, ℓ₂⟩ ↦
          if ℓ₁.slope = ℓ₂.slope then []
          else
            let vx := (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)
            let vy := ℓ₁.eval vx
            let denom := (vx - p 0) * u 1 - (vy - p 1) * u 0
            if denom = 0 then []
            else [-((vx - p 0) * (q0 1 - p 1) - (vy - p 1) * (q0 0 - p 0)) / denom]
        let bad : List ℝ := Ls.flatMap fun ℓ₁ ↦ Ls.flatMap fun ℓ₂ ↦ badFor (ℓ₁, ℓ₂)
        have hex_miss : ∃ s : ℝ, |s| < δ ∧ s ∉ bad := by
          let f : Fin (bad.length + 1) → ℝ := fun k ↦ δ / ((k.val : ℝ) + 2)
          have hf_inj : Function.Injective f := by
            intro i j hij
            dsimp only [f] at hij
            have hi : (0 : ℝ) < (i.val : ℝ) + 2 := by positivity
            have hj : (0 : ℝ) < (j.val : ℝ) + 2 := by positivity
            have h1 : (i.val : ℝ) = (j.val : ℝ) := by
              field_simp [hδ.ne', hi.ne', hj.ne'] at hij
              linarith
            exact Fin.ext (by exact_mod_cast h1)
          have hex_k : ∃ k : Fin (bad.length + 1), f k ∉ bad := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ.image f) ⊆ bad.toFinset := by
              intro x hx
              obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
              exact List.mem_toFinset.2 (hall k)
            have hc1 : (Finset.univ.image f).card = bad.length + 1 := by
              rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
            have hc2 : bad.toFinset.card ≤ bad.length := List.toFinset_card_le bad
            have hc3 := Finset.card_le_card hsub
            omega
          obtain ⟨k, hk⟩ := hex_k
          refine ⟨f k, ?_, hk⟩
          have hkpos : (0 : ℝ) < (k.val : ℝ) + 2 := by positivity
          rw [abs_of_pos (div_pos hδ hkpos)]
          exact (div_lt_iff₀ hkpos).2 (by nlinarith)
        obtain ⟨s, hs_abs, hs_not⟩ := hex_miss
        refine ⟨s, hs_abs, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne12 t ht0 ht1 ⟨he1, he2⟩ ↦ ?_⟩
        set r := (1 - t) • (q0 + s • u) + t • p
        have hs12 : ℓ₁.slope ≠ ℓ₂.slope := by
          intro hseq
          simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at he1 he2
          rw [hseq] at he1
          exact hne12 (NonVerticalLine.ext hseq (by linarith))
        have hsub : ℓ₁.slope - ℓ₂.slope ≠ 0 := sub_ne_zero.2 hs12
        set vx := (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)
        set vy := ℓ₁.eval vx
        have hrx : r 0 = vx := by
          simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at he1 he2
          dsimp only [vx]; field_simp [hsub]; linarith
        have hry : r 1 = vy := by
          simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at he1
          simp only [vy, NonVerticalLine.eval_coords, ← hrx]; linarith
        have hdet0 : (vx - p 0) * ((q0 1 + s * u 1) - p 1) -
            (vy - p 1) * ((q0 0 + s * u 0) - p 0) = 0 := by
          have hx_eq : vx - p 0 = (1 - t) * (q0 0 + s * u 0 - p 0) := by
            rw [← hrx]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hy_eq : vy - p 1 = (1 - t) * (q0 1 + s * u 1 - p 1) := by
            rw [← hry]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hx_eq, hy_eq]; ring
        set denom := (vx - p 0) * u 1 - (vy - p 1) * u 0
        have hdenom : denom ≠ 0 := by
          intro hd0
          rcases hdet_ne (mkPt vx vy) (by simpa [denom] using hd0) with ⟨hvy, hu⟩ | ⟨hvx, hu⟩
          · simp only [mkPt_one] at hvy
            have hp1 : p 1 ≠ q0 1 := by
              by_contra heq
              have : u = mkPt 0 1 := by simp [u, heq]
              rw [this] at hu; exact absurd (congrArg (fun z : Pt ↦ z 0) hu) (by simp)
            have hry' : r 1 = (1 - t) * q0 1 + t * p 1 := by
              simp only [r, hu, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one,
                mul_zero, add_zero]
            have : (1 - t) * (q0 1 - p 1) = 0 := by linarith
            exact hp1 (by nlinarith)
          · simp only [mkPt_zero] at hvx
            have hp1 : p 1 = q0 1 := by
              by_contra hne
              have : u = mkPt 1 0 := by simp [u, hne]
              rw [this] at hu; exact absurd (congrArg (fun z : Pt ↦ z 0) hu) (by simp)
            have hp0 : p 0 ≠ q0 0 := fun h ↦ hpq0 (pt_ext h hp1)
            have hrx' : r 0 = (1 - t) * q0 0 + t * p 0 := by
              simp only [r, hu, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero,
                mul_zero, add_zero]
            have : (1 - t) * (q0 0 - p 0) = 0 := by linarith
            exact hp0 (by nlinarith)
        have hs_eq : s = -((vx - p 0) * (q0 1 - p 1) - (vy - p 1) * (q0 0 - p 0)) / denom := by
          field_simp [hdenom]; dsimp only [denom]; linarith
        apply hs_not
        refine List.mem_flatMap.2 ⟨ℓ₁, hℓ₁, List.mem_flatMap.2 ⟨ℓ₂, hℓ₂, ?_⟩⟩
        simp only [badFor, hs12, ↓reduceIte]
        have hdenom' : (vx - p 0) * u 1 - (vy - p 1) * u 0 ≠ 0 := hdenom
        simp only [vx, vy] at hdenom' hs_eq
        simp only [hdenom', ↓reduceIte, List.mem_singleton]
        exact hs_eq
      obtain ⟨s, hs_abs, hs_avoid⟩ := hex_s
      refine ⟨q0 + s • u, ?_, hs_avoid⟩
      apply hrad
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
        have hu0 : |u 0| ≤ 1 := by dsimp only [u]; split_ifs <;> simp
        rw [abs_mul]; nlinarith [abs_nonneg s]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
        have hu1 : |u 1| ≤ 1 := by dsimp only [u]; split_ifs <;> simp
        rw [abs_mul]; nlinarith [abs_nonneg s]
    obtain ⟨q, hq, havoid⟩ := hex_q
    let crossParam : NonVerticalLine → ℝ := fun ℓ ↦
      ℓ.toLine2D.eval q / (ℓ.toLine2D.eval q - ℓ.toLine2D.eval p)
    have hbad_param : ∀ ℓ ∈ Ls, ¬lineSatClosed (σ ℓ) ℓ.toLine2D p →
        0 < crossParam ℓ ∧ crossParam ℓ < 1 ∧
        ℓ.toLine2D.eval ((1 - crossParam ℓ) • q + crossParam ℓ • p) = 0 := by
      intro ℓ hℓ hbad
      have h1 := hq ℓ hℓ
      rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval] at hbad
      dsimp only [crossParam]
      split_ifs at h1 hbad
      · push Not at hbad
        have hd : 0 < ℓ.toLine2D.eval q - ℓ.toLine2D.eval p := by linarith
        refine ⟨div_pos h1 hd, (div_lt_one hd).2 (by linarith), ?_⟩
        rw [Line2D.eval_affine_comb]
        have hd0 : ℓ.toLine2D.eval q - ℓ.toLine2D.eval p ≠ 0 := hd.ne'
        field_simp [hd0]; ring
      · push Not at hbad
        have hd : ℓ.toLine2D.eval q - ℓ.toLine2D.eval p < 0 := by linarith
        refine ⟨div_pos_of_neg_of_neg h1 hd, (div_lt_one_of_neg hd).2 (by linarith), ?_⟩
        rw [Line2D.eval_affine_comb]
        have hd0 : ℓ.toLine2D.eval q - ℓ.toLine2D.eval p ≠ 0 := hd.ne
        field_simp [hd0]; ring
    have hex_min : ∃ ℓMin ∈ Ls, ¬lineSatClosed (σ ℓMin) ℓMin.toLine2D p ∧
        ∀ ℓ' ∈ Ls, ¬lineSatClosed (σ ℓ') ℓ'.toLine2D p → crossParam ℓMin ≤ crossParam ℓ' := by
      have haux : ∀ s : List NonVerticalLine, (∃ ℓ ∈ s, ¬lineSatClosed (σ ℓ) ℓ.toLine2D p) →
          ∃ ℓMin ∈ s, ¬lineSatClosed (σ ℓMin) ℓMin.toLine2D p ∧
            ∀ ℓ' ∈ s, ¬lineSatClosed (σ ℓ') ℓ'.toLine2D p → crossParam ℓMin ≤ crossParam ℓ' := by
        intro s
        induction s with
        | nil => rintro ⟨_, h, _⟩; cases h
        | cons a as ih =>
          intro hex
          by_cases has : ∃ ℓ ∈ as, ¬lineSatClosed (σ ℓ) ℓ.toLine2D p
          · obtain ⟨m, hm_mem, hm_bad, hm_min⟩ := ih has
            by_cases ha_bad : ¬lineSatClosed (σ a) a.toLine2D p
            · rcases le_total (crossParam a) (crossParam m) with hle | hle
              · refine ⟨a, List.mem_cons_self, ha_bad, fun ℓ' hℓ' hb' ↦ ?_⟩
                rcases List.mem_cons.1 hℓ' with rfl | hmem
                · exact le_rfl
                · exact hle.trans (hm_min ℓ' hmem hb')
              · refine ⟨m, List.mem_cons_of_mem a hm_mem, hm_bad, fun ℓ' hℓ' hb' ↦ ?_⟩
                rcases List.mem_cons.1 hℓ' with rfl | hmem
                · exact hle
                · exact hm_min ℓ' hmem hb'
            · refine ⟨m, List.mem_cons_of_mem a hm_mem, hm_bad, fun ℓ' hℓ' hb' ↦ ?_⟩
              rcases List.mem_cons.1 hℓ' with rfl | hmem
              · exact absurd hb' ha_bad
              · exact hm_min ℓ' hmem hb'
          · obtain ⟨x, hx, hxb⟩ := hex
            rcases List.mem_cons.1 hx with rfl | hmem
            · refine ⟨x, List.mem_cons_self, hxb, fun ℓ' hℓ' hb' ↦ ?_⟩
              rcases List.mem_cons.1 hℓ' with rfl | hmem'
              · exact le_rfl
              · exact absurd ⟨ℓ', hmem', hb'⟩ has
            · exact absurd ⟨x, hmem, hxb⟩ has
      exact haux Ls hnot
    obtain ⟨ℓMin, hMin_mem, hMin_bad, hMin_le⟩ := hex_min
    obtain ⟨ht0, ht1, ht_eq⟩ := hbad_param ℓMin hMin_mem hMin_bad
    set t := crossParam ℓMin
    set r := (1 - t) • q + t • p
    have hr_fac : ∀ ℓ' ∈ Ls, ℓ' ≠ ℓMin → lineSat (σ ℓ') ℓ'.toLine2D r := by
      intro ℓ' hℓ' hne'
      have hne0 : ℓ'.toLine2D.eval r ≠ 0 := fun h0 ↦
        havoid ℓ' hℓ' ℓMin hMin_mem hne' t ht0 ht1 ⟨h0, ht_eq⟩
      have hq' := hq ℓ' hℓ'
      by_cases hcl : lineSatClosed (σ ℓ') ℓ'.toLine2D p
      · rw [lineSat_iff_eval, Line2D.eval_affine_comb]
        rw [lineSat_iff_eval] at hq'; rw [lineSatClosed_iff_eval] at hcl
        split_ifs at hq' hcl ⊢ <;> nlinarith
      · have hle := hMin_le ℓ' hℓ' hcl
        obtain ⟨ht'0, ht'1, ht'_eq⟩ := hbad_param ℓ' hℓ' hcl
        have hlt : t < crossParam ℓ' := lt_of_le_of_ne hle fun heq ↦
          hne0 (by simpa [r, heq] using ht'_eq)
        have hev : ℓ'.toLine2D.eval r = (1 - t / crossParam ℓ') * ℓ'.toLine2D.eval q := by
          rw [Line2D.eval_affine_comb]
          rw [Line2D.eval_affine_comb] at ht'_eq
          field_simp [ht'0.ne']; nlinarith
        have hfrac : 0 < 1 - t / crossParam ℓ' := by
          rw [sub_pos, div_lt_one ht'0]; exact hlt
        rw [lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at hq'
        split_ifs at hq' ⊢
        · exact mul_pos hfrac hq'
        · exact mul_neg_of_pos_of_neg hfrac hq'
    have hr_y : r 1 = ℓMin.eval (r 0) := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at ht_eq
      simp only [NonVerticalLine.eval_coords]; linarith
    obtain ⟨p', hp'x, hp'y, hp'eq, hp'sat⟩ :=
      bbox_facet_witness_in_box hB hMin_mem hr_y hr_fac
    have hMin_in_F : ℓMin ∈ F := hFcov ℓMin hMin_mem ⟨p', hp'x, hp'y, hp'eq, hp'sat⟩
    exact hMin_bad (hF ℓMin hMin_in_F)

end Papers.arxiv_2604_23330

end
