module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczBanach
public import Papers.arxiv_2609_17143.SequenceSpaces

import PaperLib.Data.EReal.ENNReal
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Count
import Papers.arxiv_2609_17143.AssociateDuality

/-!
# Orlicz Sequence Spaces, Complementary Functions, and Embedding Characterizations

Formalizes Section 4 (`body.tex:288-421`, with density integral representations in
`Papers/arxiv_2609_17143/YoungDensity.lean`) of Hanuš Kameník, *On certain fine properties of
sequence spaces* (`arXiv:2609.17143`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.isYoungFunction_iff_not_const_Ioi`,
  `Papers.arxiv_2609_17143.IsYoungFunction.continuousAt_of_lt_top`,
  `Papers.arxiv_2609_17143.IsYoungFunction.continuousWithinAt_of_lt_top`,
  `Papers.arxiv_2609_17143.barrierYoung_one_lt_top`,
  `Papers.arxiv_2609_17143.not_continuousAt_barrierYoung_one`,
  `Papers.arxiv_2609_17143.exists_isYoungFunction_not_continuousAt_of_lt_top`:
  Young function axioms, interior continuity where finite, and endpoint discontinuity refutation.
* `Papers.arxiv_2609_17143.youngRightInv_eq_youngInv`,
  `Papers.arxiv_2609_17143.youngZeroSup_eq_youngInv_zero`: generalized inverse identification.
* `Papers.arxiv_2609_17143.IsYoungFunction.youngComplement_youngComplement`: Fenchel–Moreau
  biconjugation `youngComplement (youngComplement A) = A`.
* `Papers.arxiv_2609_17143.seqLuxemburgNorm_eq_eLuxemburgNorm`,
  `Papers.arxiv_2609_17143.seqLuxemburgNorm_le_coe_iff`,
  `Papers.arxiv_2609_17143.seqLuxemburgNorm_lt_top_iff_exists_tsum_lt_top`,
  `Papers.arxiv_2609_17143.seqLuxemburgNorm_isBanachSeqNorm`,
  `Papers.arxiv_2609_17143.seqLuxemburgNorm_isRearrangementInvariant`:
  `ℓ^A` membership equivalence and r.i. BSS axioms.
* `Papers.arxiv_2609_17143.seqLuxemburgNorm_associateNorm_coincides`,
  `Papers.arxiv_2609_17143.seqLuxemburgNorm_youngComplement_associateNorm_coincides`:
  `(ℓ^A)' = ℓ^{Ã}` and `(ℓ^{Ã})' = ℓ^A`.
* `Papers.arxiv_2609_17143.orlicz_embeds_top`,
  `Papers.arxiv_2609_17143.orlicz_coincides_top_of_zeroSup_pos`,
  `Papers.arxiv_2609_17143.orlicz_tendsto_zero_of_zeroSup_eq_zero`: Proposition 4.2.
* `Papers.arxiv_2609_17143.fundamentalSeq_seqLuxemburgNorm`,
  `Papers.arxiv_2609_17143.orlicz_embeds_iff_fundamentalSeq`,
  `Papers.arxiv_2609_17143.orlicz_embeds_iff_nearZero`,
  `Papers.arxiv_2609_17143.orlicz_coincides_iff_nearZeroSim`,
  `Papers.arxiv_2609_17143.orlicz_coincides_of_fundamentalSeq_approx`:
  fundamental sequence, Proposition 4.3, and coincidence from `φ_{ℓ^A} ≈ φ_{ℓ^B}`.

## Source correspondence

* Section 4 (`body.tex:293-301`): Young axioms, interior continuity where finite, and endpoint
  discontinuity counterexample (`Discrepancy #0a`).
* Section 4 (`body.tex:318-336`): Definition 4.1, membership
  equivalence (`body.tex:331`), Fenchel–Moreau, r.i. BSS (`[Ben:88, Ch. IV.8]`), and
  `(ℓ^A)' = ℓ^{Ã}` (`[Ben:88, Cor. IV.8.15]`).
* Section 4 (`body.tex:339-367`): Proposition 4.2.
* Section 4 (`body.tex:369-420`): Fundamental sequence, Proposition 4.3, and uniqueness via
  fundamental sequence.

## Formalization Notes

* **Discrepancy #0a** (`body.tex:301`): The text asserts that every Young function `A` is continuous
  wherever it is finite-valued (`A x < ∞`). This fails at a finite right-endpoint jump to `∞`,
  e.g., `barrierYoung` at `x = 1` (`not_continuousAt_barrierYoung_one`,
  `exists_isYoungFunction_not_continuousAt_of_lt_top`). Continuity holds on the interior of the
  finiteness locus `{x | ∃ b, x < b ∧ A b < ∞}` (`IsYoungFunction.continuousAt_of_lt_top`).
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Young function axioms, continuity, and right-continuous inverse -/

/-- Characterization of `MeasureTheory.IsYoungFunction` matching the paper's four axioms:
`A 0 = 0`, convexity on `[0, ∞)`, left-continuity on `[0, ∞)`, and non-constancy on `(0, ∞)`. -/
theorem isYoungFunction_iff_not_const_Ioi {A : ℝ≥0 → ℝ≥0∞} :
    IsYoungFunction A ↔
      A 0 = 0 ∧
      (∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
        A (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * A a + (t₂ : ℝ≥0∞) * A b) ∧
      (∀ x : ℝ≥0, ContinuousWithinAt A (Iic x) x) ∧
      ¬ (∀ x y : ℝ≥0, 0 < x → 0 < y → A x = A y) := by
  rw [isYoungFunction_iff]; constructor
  · rintro ⟨h0, hconv, hleft, ⟨x₁, hx₁_pos, hx₁_lt⟩, ⟨x₂, hx₂_pos⟩⟩
    refine ⟨h0, hconv, hleft, fun hconst ↦ ?_⟩
    have hx₂_pos' : 0 < x₂ := by_contra fun hle ↦
      hx₂_pos.ne' (by rw [nonpos_iff_eq_zero.1 (not_lt.1 hle), h0])
    have hmul : 1 * A x₁ ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * A x₁ := by
      have h := (isYoungFunction_iff.2 ⟨h0, hconv, hleft, ⟨x₁, hx₁_pos, hx₁_lt⟩,
        ⟨x₂, hx₂_pos⟩⟩).map_mul_le (by norm_num : (2⁻¹ : ℝ≥0) ≤ 1) x₁
      rw [← div_eq_inv_mul, hconst (x₁ / 2) x₁ (half_pos hx₁_pos) hx₁_pos] at h; simpa using h
    have h1 := (ENNReal.mul_le_mul_iff_left
      (by rw [← hconst x₂ x₁ hx₂_pos' hx₁_pos]; exact hx₂_pos.ne') hx₁_lt.ne).1 hmul
    norm_num at h1
  · rintro ⟨h0, hconv, hleft, hnotconst⟩; refine ⟨h0, hconv, hleft, ?_, ?_⟩
    · by_contra! h
      exact hnotconst fun x y hx hy ↦ (top_unique (h x hx)).trans (top_unique (h y hy)).symm
    · by_contra! h; exact hnotconst fun x y _ _ ↦
        (nonpos_iff_eq_zero.1 (h x)).trans (nonpos_iff_eq_zero.1 (h y)).symm

/-- If `A` is a Young function and `A b < ∞`, then `A` is continuous at every `x ∈ (0, b)`. -/
theorem IsYoungFunction.continuousAt_of_pos_of_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {b x : ℝ≥0} (hb : A b < ∞) (hx0 : 0 < x) (hxb : x < b) : ContinuousAt A x := by
  let f : ℝ → ℝ := fun t ↦ if 0 ≤ t ∧ t ≤ (b : ℝ) then (A t.toNNReal).toReal else 0
  have hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) (b : ℝ)) f := by
    refine ⟨convex_Ioo _ _, fun t₁ ht₁ t₂ ht₂ a b₁ ha hb₁ hab ↦ ?_⟩
    have ht_mem := (convex_Ioo (0 : ℝ) (b : ℝ)) ht₁ ht₂ ha hb₁ hab
    let s₁ : ℝ≥0 := ⟨t₁, ht₁.1.le⟩; let s₂ : ℝ≥0 := ⟨t₂, ht₂.1.le⟩
    let α : ℝ≥0 := ⟨a, ha⟩; let β : ℝ≥0 := ⟨b₁, hb₁⟩
    have hne : ∀ {s : ℝ≥0} (c : ℝ≥0), s ≤ b → (c : ℝ≥0∞) * A s ≠ ∞ := fun c hs ↦
      ENNReal.mul_ne_top ENNReal.coe_ne_top ((hA.monotone hs).trans_lt hb).ne
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨hne α (s := s₁) ht₁.2.le, hne β (s := s₂) ht₂.2.le⟩)
      (hA.convex_le (by ext; exact hab : α + β = 1) (a := s₁) (b := s₂))
    rw [ENNReal.toReal_add (hne α (s := s₁) ht₁.2.le) (hne β (s := s₂) ht₂.2.le),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hreal
    have hpt : ∀ t : ℝ, 0 ≤ t ∧ t ≤ (b : ℝ) → f t = (A t.toNNReal).toReal := fun t ht ↦ by
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    change f (a * t₁ + b₁ * t₂) ≤ a * f t₁ + b₁ * f t₂
    rw [hpt t₁ ⟨ht₁.1.le, ht₁.2.le⟩, hpt t₂ ⟨ht₂.1.le, ht₂.2.le⟩,
      hpt _ ⟨by exact ht_mem.1.le, by exact ht_mem.2.le⟩,
      show (a * t₁ + b₁ * t₂).toNNReal = α * s₁ + β * s₂ from by
        ext; rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg ha ht₁.1.le)
          (mul_nonneg hb₁ ht₂.1.le))]; rfl,
      show t₁.toNNReal = s₁ from by ext; exact max_eq_left ht₁.1.le,
      show t₂.toNNReal = s₂ from by ext; exact max_eq_left ht₂.1.le]; exact hreal
  refine ((ENNReal.continuous_ofReal.continuousAt.comp ((hf_conv.continuousOn
    isOpen_Ioo).continuousAt (Ioo_mem_nhds (NNReal.coe_pos.2 hx0)
    (NNReal.coe_lt_coe.2 hxb)))).comp NNReal.continuous_coe.continuousAt).congr ?_
  filter_upwards [Iio_mem_nhds hxb] with t ht
  simp [f, t.coe_nonneg, NNReal.coe_le_coe.2 ht.le,
    ENNReal.ofReal_toReal ((hA.monotone ht.le).trans_lt hb).ne]

/-- Continuity at any `x < b` (including right-continuity at `0`) when `A b < ∞`. -/
theorem IsYoungFunction.continuousAt_of_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {b x : ℝ≥0} (hb : A b < ∞) (hxb : x < b) : ContinuousAt A x := by
  rcases eq_or_ne x 0 with rfl | hx0_ne
  · rw [ContinuousAt, hA.map_zero, ENNReal.tendsto_nhds_zero]; intro ε hε
    rcases eq_or_ne (A b) 0 with hAb0 | hAb_pos
    · filter_upwards [Iio_mem_nhds hxb] with t ht
      exact ((hA.monotone ht.le).trans_eq hAb0).trans zero_le
    · by_cases hεtop : ε = ∞
      · subst hεtop; exact Eventually.of_forall fun _ ↦ le_top
      lift ε to ℝ≥0 using hεtop with δ hδ
      have hAb_nn : 0 < (A b).toNNReal := ENNReal.toNNReal_pos hAb_pos hb.ne
      let θ : ℝ≥0 := min 1 (δ / (A b).toNNReal)
      filter_upwards [Iio_mem_nhds (mul_pos (lt_min zero_lt_one (div_pos (ENNReal.coe_pos.1 hε)
        hAb_nn)) (zero_le.trans_lt hxb))] with t ht
      calc A t ≤ A (θ * b) := hA.monotone ht.le
        _ ≤ (θ : ℝ≥0∞) * A b := hA.map_mul_le (min_le_left _ _) b
        _ ≤ ((δ / (A b).toNNReal : ℝ≥0) : ℝ≥0∞) * ((A b).toNNReal : ℝ≥0∞) := by
            rw [ENNReal.coe_toNNReal hb.ne]
            exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 (min_le_right _ _)) zero_le
        _ = (δ : ℝ≥0∞) := by rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hAb_nn.ne']
  · exact IsYoungFunction.continuousAt_of_pos_of_lt_top hA hb (pos_iff_ne_zero.2 hx0_ne) hxb

/-- Continuity within `[0, b)` for any Young function `A` with `A b < ∞`. -/
theorem IsYoungFunction.continuousWithinAt_of_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {b x : ℝ≥0} (hb : A b < ∞) (hxb : x < b) : ContinuousWithinAt A (Iio b) x :=
  (IsYoungFunction.continuousAt_of_lt_top hA hb hxb).continuousWithinAt

/-- Finiteness `barrierYoung 1 < ∞` at the right endpoint `x = 1` of `[0, 1]`. -/
theorem barrierYoung_one_lt_top : barrierYoung 1 < ∞ := by
  rw [barrierYoung_apply]; simp

/-- Discontinuity of `barrierYoung` at `x = 1` despite `barrierYoung 1 < ∞`. -/
theorem not_continuousAt_barrierYoung_one : ¬ ContinuousAt barrierYoung 1 := by
  intro hcont
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (Iio_mem_nhds (by simp [barrierYoung_apply] : barrierYoung 1 < 1)))
  let s : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩
  let t : ℝ≥0 := 1 + s
  have ht1 : 1 < t := lt_add_of_pos_right 1 (NNReal.coe_pos.1 (half_pos hδ))
  have hdist : dist t 1 < δ := by
    rw [NNReal.dist_eq, show (t : ℝ) = 1 + (s : ℝ) from rfl, NNReal.coe_one,
      add_sub_cancel_left, abs_of_nonneg s.coe_nonneg]
    exact half_lt_self hδ
  have hlt : barrierYoung t < 1 := hsub hdist
  simp [barrierYoung_apply, ht1.not_ge] at hlt

/-- Existence of a Young function `A` and point `x` with `A x < ∞` where `A` is not continuous
at `x`, showing finiteness at `x` alone does not imply continuity on all of `{x | A x < ∞}`. -/
theorem exists_isYoungFunction_not_continuousAt_of_lt_top :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ ∃ x : ℝ≥0, A x < ∞ ∧ ¬ ContinuousAt A x :=
  ⟨barrierYoung, isYoungFunction_barrierYoung, 1, barrierYoung_one_lt_top,
    not_continuousAt_barrierYoung_one⟩

private lemma young_eq_zero_or_top_of_eq_of_lt {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {x₁ x₂ : ℝ≥0} (hx : x₁ < x₂) (heq : A x₁ = A x₂) : A x₂ = 0 ∨ A x₂ = ∞ := by
  by_contra! hnot; have hx₂_pos : 0 < x₂ := zero_le.trans_lt hx
  have hθ : x₁ / x₂ < 1 := (div_lt_one hx₂_pos).2 hx
  have hmul := hA.map_mul_le hθ.le x₂; rw [div_mul_cancel₀ x₁ hx₂_pos.ne', heq] at hmul
  exact ((ENNReal.mul_lt_mul_left hnot.1 hnot.2 (ENNReal.coe_lt_coe.2 hθ)).trans_eq
    (one_mul _)).not_ge hmul

private lemma bddAbove_young_le {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (y : ℝ≥0) :
    BddAbove {τ : ℝ≥0 | A τ ≤ (y : ℝ≥0∞)} := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_top_iff_nnreal.1 hA.tendsto_atTop y)
  exact ⟨M, fun τ hτ ↦ by_contra fun hlt ↦ (hM τ (not_le.1 hlt).le).not_ge hτ⟩

/-- Identification `youngRightInv A y = youngInv A y` for every Young function `A`. -/
theorem youngRightInv_eq_youngInv {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (y : ℝ≥0) :
    youngRightInv A y = youngInv A y := by
  rw [youngRightInv_apply, youngInv_apply]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_top_iff_nnreal.1 hA.tendsto_atTop y)
  apply le_antisymm
  · refine csSup_le ⟨0, by simp [hA.map_zero]⟩ fun τ hτ ↦ le_csInf ⟨M, hM M le_rfl⟩ fun x hx ↦
      by_contra fun hlt ↦ hx.not_ge ((hA.monotone (not_le.1 hlt).le).trans hτ)
  · exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le (OrderBot.bddBelow _) <|
      by_contra fun hle ↦ (lt_add_of_pos_right _ hε).not_ge
        (le_csSup (bddAbove_young_le hA y) (show A (_ + ε) ≤ _ from not_lt.1 hle))

/-- Identification of `youngZeroSup A = sup {t ≥ 0 | A t = 0}` with `youngInv A 0`. -/
theorem youngZeroSup_eq_youngInv_zero {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    youngZeroSup A = youngInv A 0 := by
  rw [youngZeroSup_def, ← youngRightInv_eq_youngInv hA 0, youngRightInv_apply]; congr 1; ext; simp

/-- The value of `A` at `youngZeroSup A` is `0`. -/
theorem apply_youngZeroSup {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) : A (youngZeroSup A) = 0 := by
  rw [youngZeroSup_eq_youngInv_zero hA]; exact nonpos_iff_eq_zero.1 (hA.apply_youngInv_le 0)

/-- For any `t > youngRightInv A y`, we have `y < A t`. -/
theorem lt_apply_of_youngRightInv_lt {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (y : ℝ≥0) {t : ℝ≥0} (ht : youngRightInv A y < t) : (y : ℝ≥0∞) < A t :=
  by_contra fun hle ↦ ht.not_ge <| by
    rw [youngRightInv_apply]
    exact le_csSup (bddAbove_young_le hA y) (show A t ≤ _ from not_lt.1 hle)

/-- Left-inverse property `A (youngRightInv A y) ≤ y` for any Young function `A`. -/
theorem apply_youngRightInv_le {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (y : ℝ≥0) :
    A (youngRightInv A y) ≤ (y : ℝ≥0∞) := by
  rw [youngRightInv_eq_youngInv hA y]; exact hA.apply_youngInv_le y

/-- Right-inverse property `x ≤ youngRightInv A (A x).toNNReal` when `A x < ∞`. -/
theorem le_youngRightInv_apply {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {x : ℝ≥0} (hx : A x < ∞) : x ≤ youngRightInv A (A x).toNNReal := by
  rw [youngRightInv_eq_youngInv hA]; exact hA.le_youngInv_apply hx

/-- Strict positivity of `youngRightInv A y` for every `y > 0` and every Young function `A`. -/
theorem youngRightInv_pos {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {y : ℝ≥0} (hy : 0 < y) : 0 < youngRightInv A y := by
  rw [youngRightInv_eq_youngInv hA]; by_contra! hle
  have hinv0 : youngInv A y = 0 := nonpos_iff_eq_zero.1 hle
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hA.exists_lt_top; lift A x₁ to ℝ≥0 using hx₁_lt.ne with M hM
  rcases le_or_gt M y with hMy | hyM
  · have h1 := hA.le_youngInv_apply (hM ▸ ENNReal.coe_lt_top)
    rw [← hM, ENNReal.toNNReal_coe] at h1
    exact hx₁_pos.not_ge ((h1.trans (hA.monotone_youngInv hMy)).trans_eq hinv0)
  · have hM_pos : 0 < M := zero_le.trans_lt hyM
    have hAθ : A (y / M * x₁) ≤ (y : ℝ≥0∞) :=
      (hA.map_mul_le (div_le_one_of_le₀ hyM.le zero_le) x₁).trans_eq <| by
        rw [← hM, ← ENNReal.coe_mul, div_mul_cancel₀ y hM_pos.ne']
    have hle_inv : y / M * x₁ ≤ youngInv A y := by
      rw [← youngRightInv_eq_youngInv hA, youngRightInv_apply]
      exact le_csSup (bddAbove_young_le hA y) hAθ
    exact (mul_pos (div_pos hy hM_pos) hx₁_pos).not_ge (hle_inv.trans_eq hinv0)

/-- If `0 < A x < ∞`, then `A t < A x` for all `t < x`. -/
theorem young_lt_of_lt_of_pos_of_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {t x : ℝ≥0} (htx : t < x) (hpos : 0 < A x) (htop : A x < ∞) : A t < A x :=
  lt_of_le_of_ne (hA.monotone htx.le) fun heq ↦
    (young_eq_zero_or_top_of_eq_of_lt hA htx heq).elim hpos.ne' htop.ne

/-- Exact right-inverse recovery `youngRightInv A (A x).toNNReal = x` whenever `0 < A x < ∞`. -/
theorem youngRightInv_apply_eq {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {x : ℝ≥0} (hpos : 0 < A x) (htop : A x < ∞) : youngRightInv A (A x).toNNReal = x := by
  apply le_antisymm _ (le_youngRightInv_apply hA htop); rw [youngRightInv_apply]
  refine csSup_le ⟨0, by simp [hA.map_zero]⟩ fun τ hτ ↦ by_contra fun hlt ↦ ?_
  rw [ENNReal.coe_toNNReal htop.ne] at hτ
  have heq : A x = A τ := le_antisymm (hA.monotone (not_le.1 hlt).le) hτ
  exact (young_eq_zero_or_top_of_eq_of_lt hA (not_le.1 hlt) heq).elim
    (fun h0 ↦ hpos.ne' (heq.trans h0)) (fun hinf ↦ htop.ne (heq.trans hinf))

/-! ### Fenchel–Moreau biconjugation for extended Young functions -/

private lemma young_epigraph_convex_closed {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    let epi : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ A p.1.toNNReal ≤ ENNReal.ofReal p.2}
    Convex ℝ epi ∧ IsClosed epi := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁0, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂0, hy₂⟩ a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂),
      add_nonneg (mul_nonneg ha hy₁0) (mul_nonneg hb hy₂0), ?_⟩
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
      show (a * x₁ + b * x₂).toNNReal = a.toNNReal * x₁.toNNReal + b.toNNReal * x₂.toNNReal from by
        ext; simp [max_eq_left hx₁, max_eq_left hx₂, max_eq_left ha, max_eq_left hb,
          max_eq_left (add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂))]]
    refine (hA.convex_le (by ext; simp [max_eq_left ha, max_eq_left hb, hab])).trans ?_
    rw [Real.toNNReal_of_nonneg ha, Real.toNNReal_of_nonneg hb, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mk, NNReal.coe_mk]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy₁ zero_le)
      (mul_le_mul_of_nonneg_left hy₂ zero_le)).trans_eq (by rw [← ENNReal.ofReal_mul ha,
        ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (mul_nonneg ha hy₁0) (mul_nonneg hb hy₂0)])
  · rw [← isSeqClosed_iff_isClosed]; intro u p hu htend
    have ⟨ht1, ht2⟩ := (Prod.tendsto_iff u p).1 htend
    refine ⟨ge_of_tendsto' ht1 fun n ↦ (hu n).1, ge_of_tendsto' ht2 fun n ↦ (hu n).2.1,
      le_of_tendsto_of_tendsto ((hA.continuousWithinAt_Iic _).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          simpa using ((continuous_real_toNNReal.tendsto p.1).comp ht1).min
            (tendsto_const_nhds (x := p.1.toNNReal)))
          (Eventually.of_forall fun _ ↦ min_le_right _ _)))
        ((ENNReal.continuous_ofReal.tendsto p.2).comp ht2)
        (Eventually.of_forall fun n ↦ (hA.monotone (min_le_left _ _)).trans (hu n).2.2)⟩

/-- **Fenchel–Moreau biconjugation** (`youngComplement (youngComplement A) = A`) for any
extended Young function `A : ℝ≥0 → ℝ≥0∞`. -/
theorem IsYoungFunction.youngComplement_youngComplement {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) :
    youngComplement (youngComplement A) = A := by
  classical
  ext t; refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
  · rw [youngComplement_apply, iSup_le_iff]; intro s; rw [tsub_le_iff_right, add_comm, mul_comm]
    exact (mul_le_add_youngComplement A t s).trans_eq (add_comm _ _)
  · obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    obtain ⟨hconv, hclosed⟩ := young_epigraph_convex_closed hA
    obtain ⟨L, u, hL_pt, hL_epi⟩ := geometric_hahn_banach_point_closed hconv hclosed (show
      ((t : ℝ), (r : ℝ)) ∉ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ A p.1.toNNReal ≤ ENNReal.ofReal p.2}
      from fun ⟨_, _, hle⟩ ↦ hr2.not_ge (by
        rwa [Real.toNNReal_coe, ENNReal.ofReal_coe_nnreal] at hle))
    let α : ℝ := L (1, 0); let β : ℝ := L (0, 1)
    have hL_eq : ∀ x y : ℝ, L (x, y) = α * x + β * y := fun x y ↦ by
      rw [show (x, y) = x • (1, 0) + y • (0, 1) by ext <;> simp, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y]
    have hu_neg : u < 0 := by
      simpa [hL_eq] using hL_epi (0, 0) ⟨le_rfl, le_rfl, by simp [hA.map_zero]⟩
    have hβ_nonneg : 0 ≤ β := by_contra fun hβ ↦ by
      have hβ' : β < 0 := not_le.1 hβ
      have hgt := hL_epi (0, (|u| + 1) / (-β))
        ⟨le_rfl, div_nonneg (by positivity) (neg_pos.2 hβ').le, by simp [hA.map_zero]⟩
      rw [hL_eq, mul_zero, zero_add, show β * ((|u| + 1) / (-β)) = -(|u| + 1) by
        field_simp [hβ'.ne]] at hgt; linarith [neg_abs_le u]
    have hsup_le : ∀ {s : ℝ≥0} {c₀ : ℝ≥0∞}, youngComplement A s ≤ c₀ →
        (s : ℝ≥0∞) * (t : ℝ≥0∞) - c₀ ≤ youngComplement (youngComplement A) t := fun {s c₀} hsc ↦
      (tsub_le_tsub_left hsc _).trans (by
        rw [youngComplement_apply (youngComplement A)]
        exact le_iSup (fun s : ℝ≥0 ↦ (s : ℝ≥0∞) * (t : ℝ≥0∞) - youngComplement A s) s)
    rcases eq_or_lt_of_le hβ_nonneg with hβ0 | hβ_pos
    · rw [hL_eq, ← hβ0, zero_mul, add_zero] at hL_pt
      have hα_neg : α < 0 := by by_contra! hα0; linarith [mul_nonneg hα0 t.coe_nonneg]
      let x₀ : ℝ≥0 := (u / α).toNNReal
      have hx₀_lt : x₀ < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg_of_nonpos hu_neg.le hα_neg.le),
          div_lt_iff_of_neg hα_neg]; linarith
      have hΨ_le : ∀ N : ℝ≥0, youngComplement A N ≤ (x₀ : ℝ≥0∞) * N := fun N ↦ by
        rw [youngComplement_apply, iSup_le_iff]; intro x
        rcases eq_or_ne (A x) ∞ with htop | hfin
        · simp [htop]
        have hx_gt := hL_epi (x, (A x).toReal)
          ⟨x.coe_nonneg, ENNReal.toReal_nonneg, by simp [ENNReal.ofReal_toReal hfin]⟩
        rw [hL_eq, ← hβ0, zero_mul, add_zero] at hx_gt
        have hx_le : x ≤ x₀ := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg_of_nonpos hu_neg.le hα_neg.le),
            le_div_iff_of_neg hα_neg]; linarith
        exact tsub_le_self.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hx_le) zero_le)
      obtain ⟨N, hN⟩ := exists_nat_gt ((r : ℝ) / ((t : ℝ) - (x₀ : ℝ)))
      have hN_nn : r < (t - x₀) * (N : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_sub hx₀_lt.le, NNReal.coe_natCast]
        linarith [(div_lt_iff₀ (sub_pos.2 (NNReal.coe_lt_coe.2 hx₀_lt))).1 hN]
      have hle1 : (((t - x₀) * (N : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤
          (N : ℝ≥0∞) * (t : ℝ≥0∞) - (x₀ : ℝ≥0∞) * (N : ℝ≥0∞) := ENNReal.le_sub_of_add_le_right
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)) (by
          rw [ENNReal.coe_mul, ENNReal.coe_natCast, ← add_mul, ← ENNReal.coe_add,
            tsub_add_cancel_of_le hx₀_lt.le, mul_comm])
      exact hr1.not_ge ((ENNReal.coe_lt_coe.2 hN_nn).trans_le (hle1.trans (hsup_le (hΨ_le N)))).le
    · let s : ℝ≥0 := (-α / β).toNNReal; let c₀ : ℝ≥0 := (-u / β).toNNReal
      have hc₀_eq : (c₀ : ℝ) = -u / β :=
        Real.coe_toNNReal _ (div_nonneg (neg_nonneg.2 hu_neg.le) hβ_pos.le)
      have hΨs_le : youngComplement A s ≤ (c₀ : ℝ≥0∞) := by
        rw [youngComplement_apply, iSup_le_iff]; intro x
        rcases eq_or_ne (A x) ∞ with htop | hfin
        · simp [htop]
        have hx_gt := hL_epi (x, (A x).toReal)
          ⟨x.coe_nonneg, ENNReal.toReal_nonneg, by simp [ENNReal.ofReal_toReal hfin]⟩
        rw [hL_eq] at hx_gt
        have h1 : (s : ℝ) * (x : ℝ) - (A x).toReal ≤ (c₀ : ℝ) := by
          rw [hc₀_eq, le_div_iff₀ hβ_pos]
          rcases le_max_iff.1 (le_of_eq (Real.coe_toNNReal' (-α / β) : (s : ℝ) = _)) with hs1 | hs0
          · have hmul : (s : ℝ) * β ≤ -α := (le_div_iff₀ hβ_pos).1 hs1; nlinarith [x.coe_nonneg]
          · have h0x := hL_epi (0, (A x).toReal)
              ⟨le_rfl, ENNReal.toReal_nonneg, by simp [hA.map_zero, ENNReal.ofReal_toReal hfin]⟩
            rw [hL_eq, mul_zero, zero_add] at h0x; rw [le_antisymm hs0 s.coe_nonneg]; linarith
        rw [tsub_le_iff_right, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal (p := c₀),
          ← ENNReal.ofReal_add c₀.coe_nonneg ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := x),
          mul_comm (ENNReal.ofReal (x : ℝ)), ← ENNReal.ofReal_mul s.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hpt_lt : (r : ℝ) + (c₀ : ℝ) < (t : ℝ) * (s : ℝ) := by
        rw [hL_eq] at hL_pt; rw [hc₀_eq]
        have h1 : (r : ℝ) + (-u / β) < (-α / β) * (t : ℝ) := by
          rw [add_div' _ _ _ hβ_pos.ne', div_lt_iff₀ hβ_pos, div_mul_eq_mul_div,
            div_mul_cancel₀ _ hβ_pos.ne']; linarith
        exact h1.trans_le (mul_comm (-α / β) (t : ℝ) ▸
          mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) t.coe_nonneg)
      have hlt_enn : (r : ℝ≥0∞) < (s : ℝ≥0∞) * (t : ℝ≥0∞) - (c₀ : ℝ≥0∞) := by
        rw [lt_tsub_iff_right, add_comm, ← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_lt_coe,
          add_comm, mul_comm]; exact NNReal.coe_lt_coe.1 hpt_lt
      exact hr1.not_ge (hlt_enn.trans_le (hsup_le hΨs_le)).le

/-! ### Luxemburg sequence norm as an r.i. Banach sequence space -/

private lemma evalYoung_mono {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    Monotone (evalYoung A) := fun x y hxy ↦ by
  induction x using ENNReal.recTopCoe with
  | top => rw [top_le_iff.1 hxy]
  | coe rx => induction y using ENNReal.recTopCoe with
      | top => simp
      | coe ry => rw [evalYoung_coe, evalYoung_coe]; exact hA.monotone (ENNReal.coe_le_coe.1 hxy)

private lemma evalYoung_eq_top_of_top {A : ℝ≥0 → ℝ≥0∞} (lam : ℝ≥0) {x : ℝ≥0∞} (hx : x = ∞) :
    evalYoung A (x / (lam : ℝ≥0∞)) = ∞ := by
  rw [hx, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top, evalYoung_top]

/-- Evaluates `evalYoung A (x / c)` for finite `x` and positive `c : ℝ≥0`. -/
theorem evalYoung_div_eq_coe {A : ℝ≥0 → ℝ≥0∞} {x : ℝ≥0∞} (hx : x < ∞) {c : ℝ≥0} (hc : 0 < c) :
    evalYoung A (x / (c : ℝ≥0∞)) = A (x.toNNReal / c) := by
  rw [← ENNReal.coe_toNNReal hx.ne, ← ENNReal.coe_div hc.ne', evalYoung_coe, ENNReal.toNNReal_coe]

/-- When every entry of `a` is finite, `seqLuxemburgNorm A a` equals
`eLuxemburgNorm A (fun n ↦ (enormSeq a n).toReal) Measure.count`. -/
theorem seqLuxemburgNorm_eq_eLuxemburgNorm {A : ℝ≥0 → ℝ≥0∞}
    (a : MeasurableSeq) (hfin : ∀ n : ℕ, enormSeq a n < ∞) :
    seqLuxemburgNorm A a = eLuxemburgNorm A (fun n : ℕ ↦ (enormSeq a n).toReal) Measure.count := by
  rw [seqLuxemburgNorm_apply, eLuxemburgNorm_def]
  refine congr_arg iInf (funext fun lam ↦ congr_arg iInf (funext fun hlam ↦ ?_))
  rw [lintegral_count]
  refine congr_arg (fun s ↦ ⨅ (_ : s ≤ 1), (lam : ℝ≥0∞)) (tsum_congr fun n ↦ ?_)
  rw [evalYoung_div_eq_coe (hfin n) hlam, Real.nnNorm_of_nonneg ENNReal.toReal_nonneg]; rfl

/-- If `a` has an infinite coordinate, then `seqLuxemburgNorm A a = ∞`. -/
theorem seqLuxemburgNorm_eq_top_of_exists_eq_top {A : ℝ≥0 → ℝ≥0∞}
    {a : MeasurableSeq} (hex : ∃ n : ℕ, enormSeq a n = ∞) : seqLuxemburgNorm A a = ∞ := by
  obtain ⟨n₀, hn₀⟩ := hex; rw [seqLuxemburgNorm_apply]
  refine le_antisymm le_top (le_iInf₂ fun lam _ ↦ le_iInf fun hsum ↦ ?_)
  have htop_sum : (∑' n : ℕ, evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) = ∞ :=
    top_unique ((evalYoung_eq_top_of_top lam hn₀) ▸
      le_tsum (fun n ↦ evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) n₀)
  rw [htop_sum] at hsum; exact absurd hsum (by norm_num)

/-- Level-set characterization of the discrete Luxemburg norm: for `c > 0`, `‖a‖_A ≤ c` if and
only if `∑' n, A(|a_n| / c) ≤ 1`. -/
theorem seqLuxemburgNorm_le_coe_iff {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (a : MeasurableSeq) {c : ℝ≥0} (hc : 0 < c) :
    seqLuxemburgNorm A a ≤ (c : ℝ≥0∞) ↔
      (∑' n : ℕ, evalYoung A (enormSeq a n / (c : ℝ≥0∞))) ≤ 1 := by
  by_cases hall : ∀ n : ℕ, enormSeq a n < ∞
  · rw [seqLuxemburgNorm_eq_eLuxemburgNorm a hall,
      eLuxemburgNorm_le_coe_iff hA Measurable.of_discrete.aestronglyMeasurable hc, lintegral_count]
    refine iff_of_eq (congr_arg (· ≤ 1) (tsum_congr fun n ↦ ?_))
    rw [evalYoung_div_eq_coe (hall n) hc, Real.nnNorm_of_nonneg ENNReal.toReal_nonneg]; rfl
  · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall; have hn₀_top := top_unique hn₀
    rw [seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n₀, hn₀_top⟩]
    have htop_sum : (∑' n : ℕ, evalYoung A (enormSeq a n / (c : ℝ≥0∞))) = ∞ :=
      top_unique ((evalYoung_eq_top_of_top c hn₀_top) ▸
        le_tsum (fun n ↦ evalYoung A (enormSeq a n / (c : ℝ≥0∞))) n₀)
    simp_rw [htop_sum]; norm_num

/-- Unit-ball characterization `‖a‖_A ≤ 1 ↔ ∑' n, A(|a_n|) ≤ 1`. -/
theorem seqLuxemburgNorm_le_one_iff {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (a : MeasurableSeq) :
    seqLuxemburgNorm A a ≤ 1 ↔ (∑' n : ℕ, evalYoung A (enormSeq a n)) ≤ 1 := by
  simpa using seqLuxemburgNorm_le_coe_iff hA a zero_lt_one

/-- Scaled modular finiteness implies membership in `ℓ^A`: if `∑' n, A(|a_n| / λ) < ∞` for some
`λ > 0`, then `‖a‖_A < ∞`. -/
theorem seqLuxemburgNorm_lt_top_of_tsum_div_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {a : MeasurableSeq} {lam : ℝ≥0} (hlam : 0 < lam)
    (hsum : (∑' n : ℕ, evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) < ∞) :
    seqLuxemburgNorm A a < ∞ := by
  have hall (n) : enormSeq a n < ∞ := by_contra fun ht ↦
    hsum.ne (top_unique ((evalYoung_eq_top_of_top lam (top_unique (not_lt.1 ht))) ▸
      le_tsum (fun k ↦ evalYoung A (enormSeq a k / (lam : ℝ≥0∞))) n))
  let M : ℝ≥0 := max 1 (∑' n, evalYoung A (enormSeq a n / (lam : ℝ≥0∞))).toNNReal
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine lt_of_le_of_lt ((seqLuxemburgNorm_le_coe_iff hA a (mul_pos hM hlam)).2 (((tsum_le_tsum
    (g := fun n ↦ (M⁻¹ : ℝ≥0∞) * evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) fun n ↦ by
      dsimp only
      rw [evalYoung_div_eq_coe (hall n) (mul_pos hM hlam), evalYoung_div_eq_coe (hall n) hlam,
        mul_comm M lam, ← div_div, div_eq_inv_mul, ← ENNReal.coe_inv hM.ne']
      exact hA.map_mul_le (inv_le_one_of_one_le₀ (le_max_left _ _)) _).trans_eq
    ENNReal.tsum_mul_left).trans ((mul_le_mul_of_nonneg_left ((ENNReal.coe_toNNReal hsum.ne
      ).symm.trans_le (ENNReal.coe_le_coe.2 (le_max_right _ _))) zero_le).trans_eq
    (ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hM.ne') ENNReal.coe_ne_top)))) ENNReal.coe_lt_top

/-- Membership criterion for the Orlicz sequence space `ℓ^A`: `‖a‖_A < ∞` if and only if there
exists `λ > 0` with `∑' n, A(|a_n| / λ) < ∞`. -/
theorem seqLuxemburgNorm_lt_top_iff_exists_tsum_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (a : MeasurableSeq) :
    seqLuxemburgNorm A a < ∞ ↔
      ∃ lam : ℝ≥0, 0 < lam ∧ (∑' n : ℕ, evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) < ∞ := by
  refine ⟨fun ha ↦ ?_,
    fun ⟨_, hlam, hsum⟩ ↦ seqLuxemburgNorm_lt_top_of_tsum_div_lt_top hA hlam hsum⟩
  let c : ℝ≥0 := (seqLuxemburgNorm A a).toNNReal + 1
  have hc : 0 < c := zero_lt_one.trans_le le_add_self
  have hle : seqLuxemburgNorm A a ≤ (c : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal ha.ne).symm.trans_le (ENNReal.coe_le_coe.2 le_self_add)
  exact ⟨c, hc, ((seqLuxemburgNorm_le_coe_iff hA a hc).1 hle).trans_lt ENNReal.one_lt_top⟩

private lemma seqLuxemburgNorm_eq_zero_iff {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (a : MeasurableSeq) : seqLuxemburgNorm A a = 0 ↔ a = 0 := by
  constructor
  · intro ha0
    have hfin : ∀ n : ℕ, enormSeq a n < ∞ := fun n ↦ by_contra fun htop ↦ ENNReal.zero_ne_top
      (ha0 ▸ seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n, top_unique (not_lt.1 htop)⟩)
    rw [seqLuxemburgNorm_eq_eLuxemburgNorm a hfin,
      eLuxemburgNorm_eq_zero_iff hA Measurable.of_discrete.aestronglyMeasurable] at ha0
    simp only [Measure.ae_count_iff, norm_eq_zero] at ha0; ext n
    exact (enormSeq_eq_zero_iff a n).1 ((ENNReal.toReal_eq_zero_iff _).1 (ha0 n) |>.resolve_right
      (hfin n).ne)
  · rintro rfl; rw [seqLuxemburgNorm_eq_eLuxemburgNorm 0 (fun _ ↦ by simp),
      eLuxemburgNorm_eq_zero_iff hA Measurable.of_discrete.aestronglyMeasurable]
    exact Eventually.of_forall fun _ ↦ by simp

private lemma seqLuxemburgNorm_seqSMul {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (c : ℝ) (a : MeasurableSeq) :
    seqLuxemburgNorm A (seqSMul c a) = ENNReal.ofReal |c| * seqLuxemburgNorm A a := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [seqSMul_zero, (seqLuxemburgNorm_eq_zero_iff hA 0).2 rfl, abs_zero, ENNReal.ofReal_zero,
      zero_mul]
  have habs_pos : 0 < |c| := abs_pos.2 hc0
  by_cases hall : ∀ n : ℕ, enormSeq a n < ∞
  · have hall_c : ∀ n : ℕ, enormSeq (seqSMul c a) n < ∞ := fun n ↦ by
      rw [enormSeq_seqSMul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hall n)
    rw [seqLuxemburgNorm_eq_eLuxemburgNorm _ hall_c,
      seqLuxemburgNorm_eq_eLuxemburgNorm _ hall,
      show (fun n : ℕ ↦ (enormSeq (seqSMul c a) n).toReal) =
          |c| • (fun n : ℕ ↦ (enormSeq a n).toReal) from funext fun n ↦ by
        rw [Pi.smul_apply, smul_eq_mul, enormSeq_seqSMul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (abs_nonneg c)],
      eLuxemburgNorm_const_smul hA |c| _ Measure.count, Real.eNorm_of_nonneg (abs_nonneg c)]
  · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall; have hn₀_top := top_unique hn₀
    rw [seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n₀, by
        rw [enormSeq_seqSMul, hn₀_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 habs_pos).ne']⟩,
      seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n₀, hn₀_top⟩,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 habs_pos).ne']

private lemma seqLuxemburgNorm_add_le {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (a b : MeasurableSeq) :
    seqLuxemburgNorm A (a + b) ≤ seqLuxemburgNorm A a + seqLuxemburgNorm A b := by
  by_cases ha_fin : ∀ n : ℕ, enormSeq a n < ∞
  · by_cases hb_fin : ∀ n : ℕ, enormSeq b n < ∞
    · have hab_fin : ∀ n : ℕ, enormSeq (a + b) n < ∞ := fun n ↦
        (enormSeq_add_le a b n).trans_lt (ENNReal.add_lt_top.2 ⟨ha_fin n, hb_fin n⟩)
      rw [seqLuxemburgNorm_eq_eLuxemburgNorm _ hab_fin,
        seqLuxemburgNorm_eq_eLuxemburgNorm _ ha_fin,
        seqLuxemburgNorm_eq_eLuxemburgNorm _ hb_fin]
      refine (eLuxemburgNorm_mono_ae hA.monotone (Eventually.of_forall fun n ↦ ?_)).trans
        (eLuxemburgNorm_add_le hA Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable)
      rw [Pi.add_apply, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
        Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_toReal (hab_fin n).ne,
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ha_fin n).ne, ENNReal.ofReal_toReal (hb_fin n).ne]
      exact enormSeq_add_le a b n
    · push Not at hb_fin; obtain ⟨n₀, hn₀⟩ := hb_fin
      rw [seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n₀, top_unique hn₀⟩, add_top]; exact le_top
  · push Not at ha_fin; obtain ⟨n₀, hn₀⟩ := ha_fin
    rw [seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n₀, top_unique hn₀⟩, top_add]; exact le_top

private lemma seqLuxemburgNorm_mono_enorm {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {a b : MeasurableSeq} (hab : enormSeq a ≤ enormSeq b) :
    seqLuxemburgNorm A a ≤ seqLuxemburgNorm A b := by
  rw [seqLuxemburgNorm_apply, seqLuxemburgNorm_apply]
  refine le_iInf₂ fun lam hlam ↦ le_iInf fun hsum ↦
    iInf₂_le_of_le lam hlam (iInf_le_of_le ?_ le_rfl)
  exact (tsum_le_tsum fun n ↦ evalYoung_mono hA (ENNReal.div_le_div_right (hab n) _)).trans hsum

private lemma seqLuxemburgNorm_le_of_iSup_lt {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {aSeq : ℕ → MeasurableSeq} {a : MeasurableSeq} (h0 : ∀ n, 0 ≤ aSeq 0 n) (hmono : Monotone aSeq)
    (hlim : ∀ k, Tendsto (fun m ↦ aSeq m k) atTop (𝓝 (a k)))
    {t : ℝ≥0} (ht : (⨆ m : ℕ, seqLuxemburgNorm A (aSeq m)) < (t : ℝ≥0∞)) :
    seqLuxemburgNorm A a ≤ (t : ℝ≥0∞) := by
  have hnn : ∀ m k, 0 ≤ aSeq m k := fun m k ↦ (h0 k).trans (hmono (Nat.zero_le m) k)
  have hsup_enorm : ∀ k, (⨆ m : ℕ, enormSeq (aSeq m) k) = enormSeq a k := fun k ↦ by
    rw [enormSeq_eq_toENNReal (ge_of_tendsto' (hlim k) (fun m ↦ hnn m k)),
      ← tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦ hmono hij k) (hlim k),
      EReal.toENNReal_iSup]; exact iSup_congr fun m ↦ enormSeq_eq_toENNReal (hnn m k)
  have hmono_enorm : ∀ {i j}, i ≤ j → ∀ k, enormSeq (aSeq i) k ≤ enormSeq (aSeq j) k :=
    fun hij k ↦ by
      rw [enormSeq_eq_toENNReal (hnn _ k), enormSeq_eq_toENNReal (hnn _ k)]
      exact EReal.toENNReal_le_toENNReal (hmono hij k)
  have ht_pos : 0 < t := ENNReal.coe_pos.1 (zero_le.trans_lt ht)
  have hS_le_t : ∀ m, seqLuxemburgNorm A (aSeq m) ≤ (t : ℝ≥0∞) :=
    fun m ↦ (le_iSup (fun i ↦ seqLuxemburgNorm A (aSeq i)) m).trans ht.le
  have hsum_m : ∀ m, (∑' k : ℕ, evalYoung A (enormSeq (aSeq m) k / (t : ℝ≥0∞))) ≤ 1 :=
    fun m ↦ (seqLuxemburgNorm_le_coe_iff hA (aSeq m) ht_pos).1 (hS_le_t m)
  have ha_fin : ∀ k, enormSeq a k < ∞ := fun k ↦ by_contra fun htop ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_top_iff_nnreal.1 hA.tendsto_atTop 2)
    obtain ⟨m₀, hm₀⟩ := lt_iSup_iff.1 (by
      rw [hsup_enorm k]
      exact (ENNReal.coe_lt_top (r := M * t)).trans_eq (top_unique (not_lt.1 htop)).symm)
    have hm₀_fin : enormSeq (aSeq m₀) k < ∞ := by_contra fun h' ↦
      ((hS_le_t m₀).trans_lt ENNReal.coe_lt_top).ne
        (seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨k, top_unique (not_lt.1 h')⟩)
    have hdiv : M ≤ (enormSeq (aSeq m₀) k).toNNReal / t := by
      rw [le_div_iff₀ ht_pos, ← ENNReal.coe_le_coe, ENNReal.coe_mul,
        ENNReal.coe_toNNReal hm₀_fin.ne]; exact hm₀.le
    exact absurd ((evalYoung_div_eq_coe hm₀_fin ht_pos ▸ hM _ hdiv :
      (2 : ℝ≥0∞) < _).trans_le ((le_tsum _ k).trans (hsum_m m₀))) (by norm_num)
  have hleft_lim : ∀ k, evalYoung A (enormSeq a k / (t : ℝ≥0∞)) =
      ⨆ m : ℕ, evalYoung A (enormSeq (aSeq m) k / (t : ℝ≥0∞)) := fun k ↦ by
    let u : ℝ≥0 := (enormSeq a k).toNNReal / t
    have hm_fin : ∀ m, enormSeq (aSeq m) k < ∞ := fun m ↦
      lt_of_le_of_lt (hsup_enorm k ▸ le_iSup (fun i ↦ enormSeq (aSeq i) k) m) (ha_fin k)
    have htend_nn : Tendsto (fun m : ℕ ↦ (enormSeq (aSeq m) k).toNNReal / t) atTop (𝓝[≤] u) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall
        fun m ↦ div_le_div_of_nonneg_right (ENNReal.coe_le_coe.1 (by
          rw [ENNReal.coe_toNNReal (hm_fin m).ne, ENNReal.coe_toNNReal (ha_fin k).ne,
            ← hsup_enorm k]; exact le_iSup (fun i ↦ enormSeq (aSeq i) k) m)) ht_pos.le)
      have h1 : Tendsto (fun m : ℕ ↦ enormSeq (aSeq m) k / (t : ℝ≥0∞)) atTop (𝓝 (u : ℝ≥0∞)) := by
        rw [show (u : ℝ≥0∞) = enormSeq a k / (t : ℝ≥0∞) by
            rw [← ENNReal.coe_toNNReal (ha_fin k).ne, ENNReal.coe_div ht_pos.ne'],
          ← hsup_enorm k, ENNReal.iSup_div]
        exact tendsto_atTop_iSup fun i j hij ↦ ENNReal.div_le_div_right (hmono_enorm hij k) _
      exact ENNReal.tendsto_coe.1 (h1.congr fun m ↦ by
        rw [← ENNReal.coe_toNNReal (hm_fin m).ne, ← ENNReal.coe_div ht_pos.ne',
          ENNReal.toNNReal_coe])
    rw [evalYoung_div_eq_coe (ha_fin k) ht_pos]
    exact tendsto_nhds_unique
      (((hA.continuousWithinAt_Iic u).tendsto.comp htend_nn).congr fun m ↦ by
        dsimp [Function.comp_apply]; rw [evalYoung_div_eq_coe (hm_fin m) ht_pos])
      (tendsto_atTop_iSup fun i j hij ↦
        evalYoung_mono hA (ENNReal.div_le_div_right (hmono_enorm hij k) (t : ℝ≥0∞)))
  refine (seqLuxemburgNorm_le_coe_iff hA a ht_pos).2 ?_
  rw [← lintegral_count, show (fun k ↦ evalYoung A (enormSeq a k / (t : ℝ≥0∞))) =
      fun k ↦ ⨆ m, evalYoung A (enormSeq (aSeq m) k / (t : ℝ≥0∞)) from funext hleft_lim,
    lintegral_iSup (fun _ ↦ Measurable.of_discrete) (fun i j hij k ↦
      evalYoung_mono hA (ENNReal.div_le_div_right (hmono_enorm hij k) (t : ℝ≥0∞)))]
  exact iSup_le fun m ↦ by rw [lintegral_count]; exact hsum_m m

private lemma seqLuxemburgNorm_charSeq_eq {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {E : Set ℕ} (hE_ne : E.Nonempty) (hE_fin : (Measure.count : Measure ℕ) E < ∞) :
    seqLuxemburgNorm A (charSeq E) =
      ((youngRightInv A (((Measure.count : Measure ℕ) E).toNNReal⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have hm_pos : 0 < (Measure.count : Measure ℕ) E :=
    pos_iff_ne_zero.2 fun h0 ↦ hE_ne.ne_empty ((Measure.count_eq_zero_iff).1 h0)
  set m : ℝ≥0 := ((Measure.count : Measure ℕ) E).toNNReal
  have hm_eq : (m : ℝ≥0∞) = (Measure.count : Measure ℕ) E := ENNReal.coe_toNNReal hE_fin.ne
  have hm_nn_pos : 0 < m := ENNReal.toNNReal_pos hm_pos.ne' hE_fin.ne
  set α : ℝ≥0 := youngRightInv A m⁻¹
  have hinv_pos : 0 < α := youngRightInv_pos hA (inv_pos.2 hm_nn_pos)
  have hsum_char : ∀ c : ℝ≥0, 0 < c →
      (∑' n : ℕ, evalYoung A (enormSeq (charSeq E) n / (c : ℝ≥0∞))) = (m : ℝ≥0∞) * A c⁻¹ := by
    intro c hc
    have hfun : (fun n : ℕ ↦ evalYoung A (enormSeq (charSeq E) n / (c : ℝ≥0∞))) =
        E.indicator (fun _ ↦ A c⁻¹) := by
      ext n; rw [enormSeq_charSeq]; by_cases hn : n ∈ E
      · simp [hn, (by rw [ENNReal.coe_inv hc.ne', one_div] : (1 : ℝ≥0∞) / c = (c⁻¹ : ℝ≥0)),
          evalYoung_coe]
      · simp [hn, evalYoung_zero, hA.map_zero]
    rw [hfun, ← lintegral_count, lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const,
      hm_eq, mul_comm]
  apply le_antisymm
  · rw [← ENNReal.coe_inv hinv_pos.ne']
    refine (seqLuxemburgNorm_le_coe_iff hA (charSeq E) (inv_pos.2 hinv_pos)).2 ?_
    rw [hsum_char α⁻¹ (inv_pos.2 hinv_pos), inv_inv, mul_comm, ← ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.coe_ne_zero.2 hm_nn_pos.ne')) (Or.inl ENNReal.coe_ne_top),
      one_div, ← ENNReal.coe_inv hm_nn_pos.ne']; exact apply_youngRightInv_le hA m⁻¹
  · refine le_of_forall_lt fun r hr ↦ by_contra fun hnorm_gt ↦ ?_
    have hnorm_le := not_lt.1 hnorm_gt; lift r to ℝ≥0 using (hr.trans_le le_top).ne with q hq
    rcases eq_or_ne q 0 with rfl | hq_pos
    · exact charSeq_ne_zero_of_nonempty hE_ne
        ((seqLuxemburgNorm_eq_zero_iff hA _).1 (nonpos_iff_eq_zero.1 hnorm_le))
    have hq_pos' : 0 < q := pos_iff_ne_zero.2 hq_pos
    have hsum_q : (m : ℝ≥0∞) * A q⁻¹ ≤ 1 :=
      hsum_char q hq_pos' ▸ (seqLuxemburgNorm_le_coe_iff hA (charSeq E) hq_pos').1 hnorm_le
    have hAq : A q⁻¹ ≤ ((m⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      have h1 : A q⁻¹ ≤ 1 / (m : ℝ≥0∞) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hm_nn_pos.ne'))
          (Or.inl ENNReal.coe_ne_top)).2 (by simpa [mul_comm] using hsum_q)
      rwa [one_div, ← ENNReal.coe_inv hm_nn_pos.ne'] at h1
    rw [← ENNReal.coe_inv hinv_pos.ne', ENNReal.coe_lt_coe] at hr
    have hlt_inv : α < q⁻¹ := inv_inv α ▸ (inv_lt_inv₀ (inv_pos.2 hinv_pos) hq_pos').2 hr
    exact (lt_apply_of_youngRightInv_lt hA m⁻¹ hlt_inv).not_ge hAq

/-- Discrete Luxemburg norm `seqLuxemburgNorm A` is a rearrangement-invariant functional. -/
theorem seqLuxemburgNorm_isRearrangementInvariant {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    IsRearrangementInvariant (seqLuxemburgNorm A) := by
  rw [isRearrangementInvariant_iff]; intro a b hab
  rw [seqLuxemburgNorm_apply, seqLuxemburgNorm_apply]
  refine congr_arg iInf (funext fun lam ↦ congr_arg iInf (funext fun hlam ↦ ?_))
  let g : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ evalYoung A (x / (lam : ℝ≥0∞))
  have heq : Equimeasurable (fun n ↦ g (enormSeq a n)) Measure.count
      (fun n ↦ g (enormSeq b n)) Measure.count := by
    rw [equimeasurable_iff]; intro c
    rcases eq_or_ne c ∞ with rfl | hc_ne
    · have hemp : ∀ f : MeasurableSeq, {n : ℕ | ∞ < g (enormSeq f n)} = ∅ := fun _ ↦ by ext; simp
      rw [hemp a, hemp b]
    · let S : Set ℝ≥0 := {t : ℝ≥0 | c < A (t / lam)}
      have hS_ne : S.Nonempty := by
        obtain ⟨M, hM⟩ := eventually_atTop.1
          (ENNReal.tendsto_nhds_top_iff_nnreal.1 hA.tendsto_atTop c.toNNReal)
        exact ⟨(M + 1) * lam, by
          simpa [S, mul_div_cancel_right₀ _ hlam.ne'] using by_contra fun hle ↦
            (hM M le_rfl).not_ge ((hA.monotone le_self_add).trans
              ((not_lt.1 hle).trans_eq (ENNReal.coe_toNNReal hc_ne).symm))⟩
      let s : ℝ≥0 := sInf S
      have hs_not : s ∉ S := fun hs_mem ↦ by
        rcases eq_or_ne s 0 with hs0 | hs_pos
        · simp only [S, Set.mem_ofPred_eq, hs0, zero_div, hA.map_zero] at hs_mem
          exact not_lt_of_ge zero_le hs_mem
        obtain ⟨U, hU, hUc⟩ := Filter.eventually_iff_exists_mem.1
          ((hA.continuousWithinAt_Iic (s / lam)).tendsto (eventually_gt_nhds hs_mem))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
        let ε : ℝ≥0 := min ((s / lam) / 2) (⟨δ / 2, by positivity⟩ : ℝ≥0)
        have hε_pos : 0 < ε := lt_min (half_pos (div_pos (pos_iff_ne_zero.2 hs_pos) hlam))
          (by change (0 : ℝ) < δ / 2; linarith)
        let y : ℝ≥0 := s / lam - ε
        have hy_lt : y < s / lam := tsub_lt_self (div_pos (pos_iff_ne_zero.2 hs_pos) hlam) hε_pos
        have hy_dist : dist y (s / lam) < δ := by
          have hε_le : ε ≤ s / lam := (min_le_left _ _).trans (half_le_self zero_le)
          rw [NNReal.dist_eq, NNReal.coe_sub hε_le, NNReal.coe_div, sub_sub_cancel_left, abs_neg,
            abs_of_nonneg ε.coe_nonneg]
          have hle_ε : (ε : ℝ) ≤ δ / 2 := NNReal.coe_le_coe.2 (min_le_right _ _)
          linarith
        have hylam_mem : y * lam ∈ S := by
          simpa [S, mul_div_cancel_right₀ _ hlam.ne'] using hUc (A y) (hδ_sub ⟨hy_dist, hy_lt.le⟩)
        exact ((mul_lt_mul_of_pos_right hy_lt hlam).trans_eq (div_mul_cancel₀ _ hlam.ne')).not_ge
          (csInf_le (OrderBot.bddBelow S) hylam_mem)
      have hsub : ∀ f : MeasurableSeq,
          {n : ℕ | c < g (enormSeq f n)} = {n : ℕ | (s : ℝ≥0∞) < enormSeq f n} := fun f ↦ by
        ext n; simp only [Set.mem_ofPred_eq, g]
        induction enormSeq f n using ENNReal.recTopCoe with
        | top =>
            rw [ENNReal.top_div_of_ne_top ENNReal.coe_ne_top, evalYoung_top]
            exact iff_of_true (lt_top_iff_ne_top.2 hc_ne) ENNReal.coe_lt_top
        | coe t =>
            rw [← ENNReal.coe_div hlam.ne', evalYoung_coe, ENNReal.coe_lt_coe]
            refine ⟨fun hct ↦ lt_of_le_of_ne (csInf_le (OrderBot.bddBelow S) hct)
              fun heq ↦ hs_not (heq ▸ hct), fun hst ↦ ?_⟩
            obtain ⟨u, huS, hus⟩ := (csInf_lt_iff (OrderBot.bddBelow S) hS_ne).1 hst
            exact huS.trans_le (hA.monotone (div_le_div_of_nonneg_right hus.le zero_le))
      rw [hsub a, hsub b]; exact (equimeasurable_of_distFn_eq hab).measure_setOf_lt_eq (s : ℝ≥0∞)
  have hsum_eq : (∑' n : ℕ, g (enormSeq a n)) = ∑' n : ℕ, g (enormSeq b n) := by
    rw [← lintegral_count, ← lintegral_count]
    exact heq.lintegral_eq Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  dsimp only [g] at hsum_eq; rw [hsum_eq]

private lemma seqLuxemburgNorm_mono_nonneg {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {a b : MeasurableSeq} (ha : ∀ n, 0 ≤ a n) (hab : a ≤ b) :
    seqLuxemburgNorm A a ≤ seqLuxemburgNorm A b :=
  seqLuxemburgNorm_mono_enorm hA fun n ↦ by
    rw [enormSeq_eq_toENNReal (ha n), enormSeq_eq_toENNReal ((ha n).trans (hab n))]
    exact EReal.toENNReal_le_toENNReal (hab n)

/-- Discrete Luxemburg norm `seqLuxemburgNorm A` is a Banach sequence norm. -/
theorem seqLuxemburgNorm_isBanachSeqNorm {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    IsBanachSeqNorm (seqLuxemburgNorm A) where
  eq_zero_iff := seqLuxemburgNorm_eq_zero_iff hA; map_seqSMul := seqLuxemburgNorm_seqSMul hA
  map_add_le := seqLuxemburgNorm_add_le hA
  map_absSeq a := by rw [seqLuxemburgNorm_apply, seqLuxemburgNorm_apply]; simp_rw [enormSeq_absSeq]
  mono_nonneg _ _ ha hab := seqLuxemburgNorm_mono_nonneg hA ha hab
  iSup_of_monotone {aSeq a} h0 hmono hlim := by
    have hnn : ∀ m k, 0 ≤ aSeq m k := fun m k ↦ (h0 k).trans (hmono (Nat.zero_le m) k)
    apply le_antisymm
    · refine iSup_le fun m ↦ seqLuxemburgNorm_mono_enorm hA fun k ↦ ?_
      rw [enormSeq_eq_toENNReal (hnn m k),
        enormSeq_eq_toENNReal (ge_of_tendsto' (hlim k) (fun i ↦ hnn i k))]
      exact EReal.toENNReal_le_toENNReal ((tendsto_nhds_unique
        (tendsto_atTop_iSup fun i j hij ↦ hmono hij k) (hlim k)) ▸ le_iSup (fun i ↦ aSeq i k) m)
    · refine le_of_forall_lt fun r hr ↦ by_contra fun hSle ↦ ?_
      obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ((not_lt.1 hSle).trans_lt hr)
      exact (seqLuxemburgNorm_le_of_iSup_lt hA h0 hmono hlim ht1).trans_lt ht2 |>.false
  charSeq_lt_top E hE := by
    by_cases hE_ne : E.Nonempty
    · rw [seqLuxemburgNorm_charSeq_eq hA hE_ne hE]
      have hm_pos : 0 < (Measure.count : Measure ℕ) E :=
        pos_iff_ne_zero.2 fun h0 ↦ hE_ne.ne_empty ((Measure.count_eq_zero_iff).1 h0)
      exact ENNReal.inv_lt_top.2 (ENNReal.coe_pos.2 (youngRightInv_pos hA
        (inv_pos.2 (ENNReal.toNNReal_pos hm_pos.ne' hE.ne))))
    · rw [not_nonempty_iff_eq_empty.1 hE_ne, charSeq_empty,
        (seqLuxemburgNorm_eq_zero_iff hA 0).2 rfl]; exact ENNReal.zero_lt_top
  sum_le_of_measure_lt_top E hE := sum_le_of_measure_lt_top_of_ri
    (fun c hc a ↦ by rw [seqLuxemburgNorm_seqSMul hA, abs_of_nonneg hc])
    (fun _ _ ha hab ↦ seqLuxemburgNorm_mono_nonneg hA ha hab)
    (seqLuxemburgNorm_isRearrangementInvariant hA)
    (pos_iff_ne_zero.2 fun h0 ↦
      charSeq_singleton_ne_zero 0 ((seqLuxemburgNorm_eq_zero_iff hA _).1 h0))
    (by rw [seqLuxemburgNorm_charSeq_eq hA (singleton_nonempty 0) (by simp)]
        exact ENNReal.inv_lt_top.2 (ENNReal.coe_pos.2 (youngRightInv_pos hA (inv_pos.2 (by simp)))))
    E hE

/-! ### Associate space of an Orlicz sequence space (`(ℓ^A)' = ℓ^{Ã}`) -/

private lemma finset_sum_iSup_le {ι α : Type*} [Nonempty α] (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ⨆ x : α, f i x) ≤ ⨆ g : ι → α, ∑ i ∈ s, f i (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]; refine (add_le_add_right ih _).trans ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun x ↦ ?_; rw [ENNReal.add_iSup]
      refine iSup_le fun g ↦ le_iSup_of_le (fun j ↦ if j = i then x else g j) ?_
      rw [Finset.sum_insert hi]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact add_le_add_right (Finset.sum_congr rfl fun j hj ↦ by
        simp [ne_of_mem_of_not_mem hj hi]).symm.le _

private lemma finset_sum_le_one_of_associate_le_one {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {u : MeasurableSeq} (hu1 : associateNorm (seqLuxemburgNorm A) u ≤ 1)
    (hu_fin : ∀ n : ℕ, enormSeq u n < ∞) (N : ℕ) (t : Fin N → ℝ≥0) :
    (∑ k : Fin N, ((t k : ℝ≥0∞) * enormSeq u k.1 - A (t k))) ≤ 1 := by
  let t' : Fin N → ℝ≥0 := fun k ↦ if A (t k) ≤ (t k : ℝ≥0∞) * enormSeq u k.1 then t k else 0
  have ht'_le : ∀ k : Fin N, A (t' k) ≤ (t' k : ℝ≥0∞) * enormSeq u k.1 := fun k ↦ by
    dsimp only [t']; split_ifs with h <;> [exact h; simp [hA.map_zero]]
  refine (Finset.sum_le_sum fun k _ ↦ ?_ : _ ≤ ∑ k : Fin N,
      ((t' k : ℝ≥0∞) * enormSeq u k.1 - A (t' k))).trans ?_
  · dsimp only [t']; split_ifs with h <;> [exact le_rfl;
      (rw [tsub_eq_zero_of_le (not_le.1 h).le]; exact zero_le)]
  let b : MeasurableSeq := fun n ↦ if hn : n < N then ((t' ⟨n, hn⟩ : ℝ≥0) : EReal) else 0
  have hb_enorm : ∀ k : Fin N, enormSeq b k.1 = (t' k : ℝ≥0∞) := fun k ↦ by
    simp only [b, k.2, ↓reduceDIte, enormSeq_apply]
    change ((t' k : ℝ) : EReal).abs = (t' k : ℝ≥0∞)
    rw [EReal.abs_def, abs_of_nonneg (t' k).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hsum_b_mul : (∑ k : Fin N, (t' k : ℝ≥0∞) * enormSeq u k.1) =
      ∑' n : ℕ, enormSeq u n * enormSeq b n := by
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by simp [b, Finset.mem_range.not.1 hn]),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb_enorm k, mul_comm]
  have hmod_b : ∀ c : ℝ≥0, 0 < c →
      (∑' n : ℕ, evalYoung A (enormSeq b n / (c : ℝ≥0∞))) = ∑ k : Fin N, A (t' k / c) :=
    fun c hc ↦ by
      rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
          simp [b, Finset.mem_range.not.1 hn, evalYoung_zero, hA.map_zero]),
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hb_enorm k, ← ENNReal.coe_div hc.ne', evalYoung_coe]
  rcases le_or_gt (∑ k : Fin N, A (t' k)) 1 with hle1 | hgt1
  · have hb_norm : seqLuxemburgNorm A b ≤ 1 := (seqLuxemburgNorm_le_one_iff hA b).2 <| by
      have h1 := hmod_b 1 zero_lt_one; simp only [ENNReal.coe_one, div_one] at h1; rwa [h1]
    refine (Finset.sum_le_sum fun _ _ ↦ tsub_le_self).trans ?_; rw [hsum_b_mul]
    exact (by rw [associateNorm_apply]; exact le_iSup₂_of_le b hb_norm le_rfl :
      _ ≤ associateNorm (seqLuxemburgNorm A) u).trans hu1
  · lift (∑ k : Fin N, A (t' k)) to ℝ≥0 using (ENNReal.sum_lt_top.2 fun k _ ↦
      (ht'_le k).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hu_fin k.1))).ne with S hS_eq
    have hS_gt1 : (1 : ℝ≥0) < S := ENNReal.coe_lt_coe.1 (hS_eq ▸ hgt1)
    have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
    have hb_norm : seqLuxemburgNorm A b ≤ (S : ℝ≥0∞) := by
      refine (seqLuxemburgNorm_le_coe_iff hA b hS_pos).2 ?_; rw [hmod_b S hS_pos]
      calc (∑ k : Fin N, A (t' k / S))
          ≤ ∑ k : Fin N, (S : ℝ≥0∞)⁻¹ * A (t' k) := Finset.sum_le_sum fun k _ ↦ by
            simpa [div_eq_inv_mul, ENNReal.coe_inv hS_pos.ne'] using
              hA.map_mul_le (inv_le_one_of_one_le₀ hS_gt1.le) (t' k)
        _ = (S : ℝ≥0∞)⁻¹ * ∑ k : Fin N, A (t' k) := (Finset.mul_sum _ _ _).symm
        _ = 1 := hS_eq ▸
            ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hS_pos.ne') ENNReal.coe_ne_top
    have hX := seqLuxemburgNorm_isBanachSeqNorm hA
    have hmul_le_S : (∑ k : Fin N, (t' k : ℝ≥0∞) * enormSeq u k.1) ≤ (S : ℝ≥0∞) := by
      rw [hsum_b_mul]
      exact (tsum_enorm_mul_le_associateNorm_mul_norm hX.eq_zero_iff
        (fun c hc x ↦ by rw [hX.map_seqSMul, abs_of_nonneg hc])
        (fun k ↦ hX.charSeq_lt_top {k} (by simp)) u b).trans
        (by simpa using mul_le_mul' hu1 hb_norm)
    have hsum_add : (∑ k : Fin N, ((t' k : ℝ≥0∞) * enormSeq u k.1 - A (t' k))) + (S : ℝ≥0∞) =
        ∑ k : Fin N, (t' k : ℝ≥0∞) * enormSeq u k.1 := by
      rw [hS_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ tsub_add_cancel_of_le (ht'_le k)
    have hle0 := ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top (hsum_add.symm ▸ hmul_le_S)
    rw [tsub_self] at hle0; exact hle0.trans zero_le

private lemma seqLuxemburgNorm_enorm_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {a : MeasurableSeq} (ha : seqLuxemburgNorm A a < ∞) (n : ℕ) : enormSeq a n < ∞ :=
  (seqLuxemburgNorm_isBanachSeqNorm hA).isQuasiBanachSeqNorm.enormSeq_lt_top_of_norm_lt_top ha n

/-- Sharp lower bound `‖b‖_{Ã} ≤ ‖b‖_{(ℓ^A)'}` for the associate Luxemburg norm. -/
theorem seqLuxemburgNorm_youngComplement_le_associateNorm {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (b : MeasurableSeq) :
    seqLuxemburgNorm (youngComplement A) b ≤ associateNorm (seqLuxemburgNorm A) b := by
  have hX := seqLuxemburgNorm_isBanachSeqNorm hA; have hAc := hA.youngComplement
  rcases eq_or_ne (associateNorm (seqLuxemburgNorm A) b) ∞ with htop | hfin
  · rw [htop]; exact le_top
  have hAssoc := hX.isQuasiBanachSeqNorm.associateNorm_isBanachSeqNorm.isQuasiBanachSeqNorm
  have hb_fin : ∀ n, enormSeq b n < ∞ :=
    fun n ↦ hAssoc.enormSeq_lt_top_of_norm_lt_top (lt_top_iff_ne_top.2 hfin) n
  have hunit : ∀ u, associateNorm (seqLuxemburgNorm A) u ≤ 1 → (∀ n, enormSeq u n < ∞) →
      seqLuxemburgNorm (youngComplement A) u ≤ 1 := fun u hu1 hu_fin ↦ by
    rw [seqLuxemburgNorm_le_one_iff hAc, ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
    have hcoord : ∀ k ∈ Finset.range N, evalYoung (youngComplement A) (enormSeq u k) =
        ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * enormSeq u k - A t) := fun k _ ↦ by
      lift enormSeq u k to ℝ≥0 using (hu_fin k).ne with rk hrk
      rw [evalYoung_coe, youngComplement_apply]
    rw [Finset.sum_congr rfl hcoord, ← Fin.sum_univ_eq_sum_range]
    exact (finset_sum_iSup_le _ _).trans
      (iSup_le (finset_sum_le_one_of_associate_le_one hA hu1 hu_fin N))
  rcases eq_or_ne (associateNorm (seqLuxemburgNorm A) b) 0 with h0 | hpos
  · rw [(hAssoc.eq_zero_iff b).1 h0, (seqLuxemburgNorm_eq_zero_iff hAc 0).2 rfl]; exact zero_le
  lift associateNorm (seqLuxemburgNorm A) b to ℝ≥0 using hfin with r hr
  have hr_pos : 0 < r := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hpos)
  have hb'_assoc : associateNorm (seqLuxemburgNorm A) (seqSMul ((r : ℝ)⁻¹) b) ≤ 1 := by
    rw [associateNorm_seqSMul, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hr_pos.ne', ← hr,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hr_pos.ne') ENNReal.coe_ne_top]
  have hmul := mul_le_mul_of_nonneg_left (hunit _ hb'_assoc fun n ↦ by
    rw [enormSeq_seqSMul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hb_fin n))
    (zero_le (a := (r : ℝ≥0∞)))
  rw [mul_one] at hmul; refine (le_of_eq ?_).trans hmul
  rw [seqLuxemburgNorm_seqSMul hAc, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hr_pos.ne', ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hr_pos.ne') ENNReal.coe_ne_top, one_mul]

/-- Sharp Orlicz–Hölder upper bound `‖b‖_{(ℓ^A)'} ≤ 2 ‖b‖_{Ã}` for the associate Luxemburg
norm. -/
theorem associateNorm_seqLuxemburgNorm_le_two_mul {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (b : MeasurableSeq) :
    associateNorm (seqLuxemburgNorm A) b ≤ 2 * seqLuxemburgNorm (youngComplement A) b := by
  rw [associateNorm_apply]; refine iSup₂_le fun a ha ↦ ?_
  have ha_fin := seqLuxemburgNorm_enorm_lt_top hA (ha.trans_lt (by norm_num))
  rcases eq_or_ne (seqLuxemburgNorm (youngComplement A) b) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top two_ne_zero]; exact le_top
  have hb_fin := seqLuxemburgNorm_enorm_lt_top hA.youngComplement (lt_top_iff_ne_top.2 hfin)
  have hholder := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hA
    (f := fun n : ℕ ↦ (enormSeq a n).toReal) (g := fun n : ℕ ↦ (enormSeq b n).toReal)
    (μ := Measure.count) Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aestronglyMeasurable
  rw [lintegral_count] at hholder
  calc (∑' n : ℕ, enormSeq b n * enormSeq a n)
      = ∑' n : ℕ, ‖(enormSeq a n).toReal‖ₑ * ‖(enormSeq b n).toReal‖ₑ := tsum_congr fun n ↦ by
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hb_fin n).ne, ENNReal.ofReal_toReal (ha_fin n).ne, mul_comm]
    _ ≤ 2 * eLuxemburgNorm A (fun n ↦ (enormSeq a n).toReal) Measure.count *
          eLuxemburgNorm (youngComplement A) (fun n ↦ (enormSeq b n).toReal) Measure.count :=
        hholder
    _ = 2 * seqLuxemburgNorm (youngComplement A) b * seqLuxemburgNorm A a := by
        rw [← seqLuxemburgNorm_eq_eLuxemburgNorm a ha_fin,
          ← seqLuxemburgNorm_eq_eLuxemburgNorm b hb_fin]; ring
    _ ≤ 2 * seqLuxemburgNorm (youngComplement A) b := by
        simpa using mul_le_mul_of_nonneg_left ha zero_le

/-- The associate space of an Orlicz sequence space `(ℓ^A)'` coincides with `ℓ^{Ã}`. -/
theorem seqLuxemburgNorm_associateNorm_coincides {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    SeqCoincides (associateNorm (seqLuxemburgNorm A)) (seqLuxemburgNorm (youngComplement A)) := by
  rw [seqCoincides_iff, seqEmbedsInto_iff, normLe_iff, seqEmbedsInto_iff, normLe_iff]
  exact ⟨⟨1, zero_lt_one, fun b ↦ by
    simpa using seqLuxemburgNorm_youngComplement_le_associateNorm hA b⟩,
    ⟨2, zero_lt_two, fun b ↦ associateNorm_seqLuxemburgNorm_le_two_mul hA b⟩⟩

/-- Dual identification `(ℓ^{Ã})' = ℓ^A` via Fenchel–Moreau and Lorentz–Luxemburg biduality. -/
theorem seqLuxemburgNorm_youngComplement_associateNorm_coincides {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) :
    SeqCoincides (associateNorm (seqLuxemburgNorm (youngComplement A))) (seqLuxemburgNorm A) := by
  have hassoc := (seqLuxemburgNorm_associateNorm_coincides hA).symm.associate
    (fun c hc a ↦ by rw [seqLuxemburgNorm_seqSMul hA.youngComplement, abs_of_nonneg hc])
    (fun c hc a ↦ by rw [associateNorm_seqSMul, abs_of_nonneg hc])
  rwa [associateNorm_associateNorm_eq_fun (seqLuxemburgNorm_isBanachSeqNorm hA)] at hassoc

/-! ### Proposition 4.2 (`P:Orlicz-for-t0`): Relation to `ℓ^∞` and `c₀` -/

/-- Every Orlicz sequence space `ℓ^A` embeds continuously into `ℓ^∞`. -/
theorem orlicz_embeds_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    SeqEmbedsInto (seqLuxemburgNorm A) (seqELpNorm ∞) :=
  ri_qbss_embeds_into_top (seqLuxemburgNorm_isBanachSeqNorm hA).isQuasiBanachSeqNorm
    (seqLuxemburgNorm_isRearrangementInvariant hA)

/-- If `t₀ = sup {t ≥ 0 : A(t) = 0} > 0`, then `ℓ^A` coincides with `ℓ^∞`. -/
theorem orlicz_coincides_top_of_zeroSup_pos {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (ht0 : 0 < youngZeroSup A) :
    SeqCoincides (seqLuxemburgNorm A) (seqELpNorm ∞) := by
  rw [seqCoincides_iff]; refine ⟨orlicz_embeds_top hA, ?_⟩
  rw [seqEmbedsInto_iff, normLe_iff]; refine ⟨(youngZeroSup A)⁻¹, inv_pos.2 ht0, fun a ↦ ?_⟩
  rcases eq_or_ne (seqELpNorm ∞ a) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (inv_pos.2 ht0).ne')]; exact le_top
  lift seqELpNorm ∞ a to ℝ≥0 using hfin with r hr
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [(seqELpNorm_eq_zero_iff (by norm_num) a).1 hr.symm,
      (seqLuxemburgNorm_eq_zero_iff hA 0).2 rfl]; exact zero_le
  have hr_pos : 0 < r := pos_iff_ne_zero.2 hr0
  let c : ℝ≥0 := (youngZeroSup A)⁻¹ * r; have hc_pos : 0 < c := mul_pos (inv_pos.2 ht0) hr_pos
  refine le_trans ((seqLuxemburgNorm_le_coe_iff hA a hc_pos).2 ?_) (by simp [c])
  have hterm : ∀ n : ℕ, evalYoung A (enormSeq a n / (c : ℝ≥0∞)) = 0 := fun n ↦ by
    have hn_le : enormSeq a n ≤ (r : ℝ≥0∞) := by rw [hr, seqELpNorm_top]; exact le_iSup _ n
    have hn_coe : (enormSeq a n).toNNReal ≤ r := ENNReal.coe_le_coe.1 <| by
      rw [ENNReal.coe_toNNReal (hn_le.trans_lt ENNReal.coe_lt_top).ne]; exact hn_le
    rw [evalYoung_div_eq_coe (hn_le.trans_lt ENNReal.coe_lt_top) hc_pos]
    exact nonpos_iff_eq_zero.1 ((hA.monotone ((div_le_div_of_nonneg_right hn_coe zero_le).trans_eq
      (by dsimp [c]; field_simp [ht0.ne', hr_pos.ne']))).trans_eq (apply_youngZeroSup hA))
  simp_rw [hterm]; simp

/-- If `t₀ = sup {t ≥ 0 : A(t) = 0} = 0`, then every `a ∈ ℓ^A` vanishes at `∞` (`a ∈ c₀`). -/
theorem orlicz_tendsto_zero_of_zeroSup_eq_zero {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (ht0 : youngZeroSup A = 0) (a : MeasurableSeq) (ha : seqLuxemburgNorm A a < ∞) :
    Tendsto (enormSeq a) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  by_cases hε_top : ε = ∞
  · subst hε_top; exact ⟨0, fun _ _ ↦ le_top⟩
  lift ε to ℝ≥0 using hε_top with δ hδ
  obtain ⟨t, ht1, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
  have ht_pos : 0 < t := ENNReal.coe_pos.1 (zero_le.trans_lt ht1)
  have hsum := (seqLuxemburgNorm_le_coe_iff hA a ht_pos).1 ht1.le
  have hAδ_pos : 0 < A (δ / t) := lt_apply_of_youngRightInv_lt hA 0 (by
    rw [youngRightInv_eq_youngInv hA, ← youngZeroSup_eq_youngInv_zero hA, ht0]
    exact div_pos (ENNReal.coe_pos.1 hε) ht_pos)
  have hfin_set : Set.Finite {n : ℕ | (δ : ℝ≥0∞) ≤ enormSeq a n} := by_contra fun hinf ↦ by
    have hlow : (Measure.count : Measure ℕ) {n : ℕ | (δ : ℝ≥0∞) ≤ enormSeq a n} * A (δ / t) ≤
        ∫⁻ n : ℕ, evalYoung A (enormSeq a n / (t : ℝ≥0∞)) ∂Measure.count := calc
      _ = ∫⁻ _ in {n | (δ : ℝ≥0∞) ≤ enormSeq a n}, A (δ / t) ∂Measure.count := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ n in {n | (δ : ℝ≥0∞) ≤ enormSeq a n},
            evalYoung A (enormSeq a n / (t : ℝ≥0∞)) ∂Measure.count :=
          setLIntegral_mono' MeasurableSet.of_discrete fun n hn ↦ by
            simpa [evalYoung_coe] using evalYoung_mono hA (show ((δ / t : ℝ≥0) : ℝ≥0∞) ≤
              enormSeq a n / (t : ℝ≥0∞) from (ENNReal.coe_div ht_pos.ne').symm ▸
              ENNReal.div_le_div_right hn (t : ℝ≥0∞))
      _ ≤ _ := setLIntegral_le_lintegral _ _
    rw [Measure.count_apply_infinite (Set.not_finite.1 hinf), ENNReal.top_mul hAδ_pos.ne',
      lintegral_count] at hlow; exact absurd (top_unique hlow ▸ hsum) (by norm_num)
  obtain ⟨N, hN⟩ := hfin_set.bddAbove
  exact ⟨N + 1, fun n hn ↦ by_contra fun hgt ↦
    absurd (hN ((not_le.1 hgt).le : n ∈ {n : ℕ | (δ : ℝ≥0∞) ≤ enormSeq a n})) (by omega)⟩

/-! ### Fundamental sequence and Proposition 4.3 (`T:Charakterizacion-Orlicz-Embedings`) -/

/-- Formula for the fundamental sequence of `ℓ^A`: `φ_{ℓ^A}(n) = 1 / A⁻¹(1 / n)` (`n ≥ 1`). -/
theorem fundamentalSeq_seqLuxemburgNorm {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {n : ℕ} (hn : 1 ≤ n) :
    fundamentalSeq (seqLuxemburgNorm A) n =
      ((youngRightInv A ((n : ℝ≥0)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  rw [fundamentalSeq_apply, seqLuxemburgNorm_charSeq_eq hA
    ⟨0, Finset.mem_coe.2 (Finset.mem_range.2 hn)⟩ (by simp),
    Measure.count_apply_finset, Finset.card_range, ENNReal.toNNReal_natCast]

private lemma orlicz_embeds_of_nearZero {A B : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hB : IsYoungFunction B)
    (hdom : ∃ c t₀ : ℝ≥0, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ≥0, t < t₀ → B t ≤ A (c * t)) :
    SeqEmbedsInto (seqLuxemburgNorm A) (seqLuxemburgNorm B) := by
  obtain ⟨c, t₀, hc_pos, ht₀_pos, hBA⟩ := hdom; rw [seqEmbedsInto_iff, normLe_iff]
  obtain ⟨K_top, hK_pos, hK_le⟩ := normLe_iff.1 (seqEmbedsInto_iff.1 (orlicz_embeds_top hA))
  let C : ℝ≥0 := max c (2 * (K_top / t₀))
  have hC_pos : 0 < C := lt_of_lt_of_le hc_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun a ↦ ?_⟩
  rcases eq_or_ne (seqLuxemburgNorm A a) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC_pos.ne')]; exact le_top
  rcases eq_or_ne (seqLuxemburgNorm A a) 0 with h0 | hpos
  · rw [(seqLuxemburgNorm_eq_zero_iff hA a).1 h0, (seqLuxemburgNorm_eq_zero_iff hB 0).2 rfl]
    exact zero_le
  lift seqLuxemburgNorm A a to ℝ≥0 using hfin with s hs
  have hs_pos : 0 < s := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hpos)
  by_contra! hlt_r; obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt_r
  have hlam_lt : s < t / C := (lt_div_iff₀ hC_pos).2 (by
    rw [mul_comm]; exact ENNReal.coe_lt_coe.1 (by simpa [ENNReal.coe_mul] using ht1))
  have hlam_pos : 0 < t / C := hs_pos.trans hlam_lt
  have ht_pos : 0 < t := by_contra fun ht0 ↦ by
    simp [nonpos_iff_eq_zero.1 (not_lt.1 ht0)] at hlam_pos
  have ha_fin := seqLuxemburgNorm_enorm_lt_top hA (hs ▸ ENNReal.coe_lt_top)
  refine ((seqLuxemburgNorm_le_coe_iff hB a ht_pos).2 ?_ |>.trans_lt ht2).false
  refine (tsum_le_tsum fun n ↦ ?_).trans ((seqLuxemburgNorm_le_coe_iff hA a hlam_pos).1
    (hs ▸ ENNReal.coe_le_coe.2 hlam_lt.le))
  let q : ℝ≥0 := (enormSeq a n).toNNReal
  have hq_le_K : q ≤ K_top * s := by
    have h1 := ((show (q : ℝ≥0∞) ≤ seqELpNorm ∞ a from by
      rw [ENNReal.coe_toNNReal (ha_fin n).ne, seqELpNorm_top]; exact le_iSup _ n)).trans (hK_le a)
    rwa [← hs, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h1
  have hKs_lt : K_top * s < t₀ * t := calc
    K_top * s ≤ K_top * (t / C) := mul_le_mul_of_nonneg_left hlam_lt.le zero_le
    _ = (K_top / C) * t := by ring
    _ < t₀ * t := mul_lt_mul_of_pos_right ((div_lt_iff₀ hC_pos).2 (by
        rw [mul_comm]; exact (lt_mul_of_one_lt_left hK_pos one_lt_two).trans_le
          ((div_le_iff₀ ht₀_pos).1 (mul_div_assoc 2 K_top t₀ ▸ le_max_right _ _)))) ht_pos
  rw [evalYoung_div_eq_coe (ha_fin n) ht_pos, evalYoung_div_eq_coe (ha_fin n) hlam_pos]
  refine (hBA (q / t) ((div_lt_iff₀ ht_pos).2 (hq_le_K.trans_lt hKs_lt))).trans (hA.monotone ?_)
  rw [le_div_iff₀ hlam_pos]; field_simp [ht_pos.ne', hC_pos.ne']
  exact mul_le_mul_of_nonneg_right (le_max_left c (2 * (K_top / t₀))) zero_le

private lemma fundamentalSeq_to_nearZero {A B : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hB : IsYoungFunction B)
    (hle : SeqLe (fundamentalSeq (seqLuxemburgNorm B)) (fundamentalSeq (seqLuxemburgNorm A))) :
    ∃ c t₀ : ℝ≥0, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ≥0, t < t₀ → B t ≤ A (c * t) := by
  rw [seqLe_iff] at hle; obtain ⟨C, hC_pos, hC_le⟩ := hle
  let A_inv : ℕ → ℝ≥0 := fun n ↦ youngRightInv A ((n : ℝ≥0)⁻¹)
  let B_inv : ℕ → ℝ≥0 := fun n ↦ youngRightInv B ((n : ℝ≥0)⁻¹)
  have hAB_inv : ∀ n : ℕ, 1 ≤ n → A_inv n / (2 * C) ≤ B_inv (n + 1) := fun n hn ↦ by
    have hX := seqLuxemburgNorm_isBanachSeqNorm hB
    have hphi : fundamentalSeq (seqLuxemburgNorm B) (n + 1) ≤
        ((2 * C : ℝ≥0) : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm A) n := calc
      _ ≤ fundamentalSeq (seqLuxemburgNorm B) (2 * n) :=
          fundamentalSeq_mono hX.mono_nonneg (by omega : n + 1 ≤ 2 * n)
      _ ≤ 2 * fundamentalSeq (seqLuxemburgNorm B) n := (ENNReal.mul_le_mul_iff_left
          (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)).1 (by
          simpa [Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_left_comm, mul_assoc] using
            fundamentalSeq_quasiConcave hX (seqLuxemburgNorm_isRearrangementInvariant hB)
              (m := n) (n := 2 * n) (by omega))
      _ ≤ 2 * ((C : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm A) n) :=
          mul_le_mul_of_nonneg_left (hC_le n hn) zero_le
      _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * fundamentalSeq (seqLuxemburgNorm A) n := by push_cast; ring
    have hA_pos : 0 < A_inv n := youngRightInv_pos hA (inv_pos.2 (Nat.cast_pos.2 hn))
    have hB_pos : 0 < B_inv (n + 1) := youngRightInv_pos hB (inv_pos.2 (Nat.cast_pos.2 (by omega)))
    rw [fundamentalSeq_seqLuxemburgNorm hB (by omega), fundamentalSeq_seqLuxemburgNorm hA hn,
      ← ENNReal.coe_inv hB_pos.ne', ← ENNReal.coe_inv hA_pos.ne', ← ENNReal.coe_mul,
      ENNReal.coe_le_coe] at hphi
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hB_pos.le) hA_pos.le
    rw [mul_inv_cancel₀ hB_pos.ne', one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hA_pos.ne',
      mul_one] at hmul; exact (div_le_iff₀ (mul_pos two_pos hC_pos)).2 hmul
  by_cases hbound : ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ n : ℕ, 1 ≤ n → t₀ ≤ B_inv (n + 1)
  · obtain ⟨t₀, ht₀_pos, ht₀_le⟩ := hbound; refine ⟨1, t₀, zero_lt_one, ht₀_pos, fun t ht ↦ ?_⟩
    exact (nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ by
      rw [zero_add]; obtain ⟨N, hN⟩ := exists_nat_gt (1 / (δ : ℝ))
      exact (hB.monotone (ht.trans_le (ht₀_le (N + 1) (by omega))).le).trans
        ((by simpa [B_inv, ENNReal.coe_inv] using
            apply_youngRightInv_le hB (((N + 2 : ℕ) : ℝ≥0)⁻¹) :
          B (B_inv (N + 2)) ≤ (((N + 2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0∞)).trans (by
            rw [← ENNReal.coe_inv (Nat.cast_ne_zero.2 (by omega)), ENNReal.coe_le_coe, ← one_div,
              div_le_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm, ← div_le_iff₀ hδ]
            exact_mod_cast (by linarith : (1 : ℝ) / (δ : ℝ) ≤ (N + 2 : ℝ)))))).symm ▸ zero_le
  · push Not at hbound
    refine ⟨2 * C, B_inv 2, mul_pos two_pos hC_pos, youngRightInv_pos hB (by simp), fun t ht ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht_pos
    · simp [hA.map_zero, hB.map_zero]
    have hex_m : ∃ m : ℕ, 2 ≤ m ∧ B_inv m < t := by
      obtain ⟨k, hk1, hk⟩ := hbound t (pos_iff_ne_zero.2 ht_pos)
      rcases eq_or_lt_of_le hk1 with rfl | _
      · exact False.elim (ht.not_ge hk.le)
      · exact ⟨k + 1, by omega, hk⟩
    classical
    let m₀ := Nat.find hex_m; have hm₀ := Nat.find_spec hex_m
    have hm₀_gt2 : 2 < m₀ := by_contra fun hle ↦ by
      have hm2 : m₀ = 2 := by omega
      have hlt2 : B_inv m₀ < t := hm₀.2; rw [hm2] at hlt2; exact (hlt2.trans ht).false
    let n : ℕ := m₀ - 1
    have hnt_le : t ≤ B_inv n := by_contra fun hlt ↦
      (Nat.find_min hex_m (by omega : n < m₀)) ⟨by omega, not_le.1 hlt⟩
    have hA_lt_ct : A_inv n < (2 * C) * t := (div_lt_iff₀ (mul_pos two_pos hC_pos)).1
      ((hAB_inv n (by omega)).trans_lt ((by omega : n + 1 = m₀) ▸ hm₀.2)) |>.trans_eq (mul_comm _ _)
    have hBt_le : B t ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := (hB.monotone hnt_le).trans <| by
      simpa [B_inv, ENNReal.coe_inv] using apply_youngRightInv_le hB ((n : ℝ≥0)⁻¹)
    exact hBt_le.trans (le_of_lt <| by
      simpa [A_inv, ENNReal.coe_inv] using lt_apply_of_youngRightInv_lt hA ((n : ℝ≥0)⁻¹) hA_lt_ct)

/-- Characterization of Orlicz space embeddings via fundamental sequences:
`ℓ^A ↪ ℓ^B` if and only if `φ_{ℓ^B} ≲ φ_{ℓ^A}`. -/
theorem orlicz_embeds_iff_fundamentalSeq {A B : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hB : IsYoungFunction B) :
    SeqEmbedsInto (seqLuxemburgNorm A) (seqLuxemburgNorm B) ↔
      SeqLe (fundamentalSeq (seqLuxemburgNorm B)) (fundamentalSeq (seqLuxemburgNorm A)) :=
  ⟨SeqEmbedsInto.fundamentalSeq_le, fun h ↦ orlicz_embeds_of_nearZero hA hB
    (fundamentalSeq_to_nearZero hA hB h)⟩

/-- Near-zero domination criterion for Orlicz space embeddings: `ℓ^A ↪ ℓ^B` if and only if
there exist `c > 0` and `t₀ > 0` such that `B t ≤ A (c * t)` on `[0, t₀)`. -/
theorem orlicz_embeds_iff_nearZero {A B : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hB : IsYoungFunction B) :
    SeqEmbedsInto (seqLuxemburgNorm A) (seqLuxemburgNorm B) ↔
      ∃ c t₀ : ℝ≥0, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ≥0, t < t₀ → B t ≤ A (c * t) :=
  ⟨fun h ↦ fundamentalSeq_to_nearZero hA hB h.fundamentalSeq_le, orlicz_embeds_of_nearZero hA hB⟩

/-- Coincidence criterion: `ℓ^A = ℓ^B` if and only if `A ~ B` near zero (`NearZeroSim A B`). -/
theorem orlicz_coincides_iff_nearZeroSim {A B : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hB : IsYoungFunction B) :
    SeqCoincides (seqLuxemburgNorm A) (seqLuxemburgNorm B) ↔ NearZeroSim A B := by
  rw [seqCoincides_iff, orlicz_embeds_iff_nearZero hA hB, orlicz_embeds_iff_nearZero hB hA,
    nearZeroSim_iff]
  constructor
  · rintro ⟨⟨c₂, t₂, hc₂, ht₂, hBA⟩, ⟨c₁, t₁, hc₁, ht₁, hAB⟩⟩
    refine ⟨c₁⁻¹, c₂, min (c₁ * t₁) t₂, inv_pos.2 hc₁, hc₂, lt_min (mul_pos hc₁ ht₁) ht₂,
      fun t ht ↦ ⟨?_, hBA t (lt_min_iff.1 ht).2⟩⟩
    simpa [mul_inv_cancel_left₀ hc₁.ne'] using
      hAB (c₁⁻¹ * t) ((inv_mul_lt_iff₀ hc₁).2 (lt_min_iff.1 ht).1)
  · rintro ⟨c, C, δ, hc, hC, hδ, hsim⟩
    refine ⟨⟨C, δ, hC, hδ, fun t ht ↦ (hsim t ht).2⟩,
      ⟨c⁻¹, c * δ, inv_pos.2 hc, mul_pos hc hδ, fun t ht ↦ ?_⟩⟩
    simpa [mul_inv_cancel_left₀ hc.ne'] using (hsim (c⁻¹ * t) ((inv_mul_lt_iff₀ hc).2 ht)).1

/-- An Orlicz sequence space is uniquely determined up to equivalence of norms by its fundamental
sequence: `φ_{ℓ^A} ≈ φ_{ℓ^B}` implies `ℓ^A = ℓ^B`. -/
theorem orlicz_coincides_of_fundamentalSeq_approx {A B : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hB : IsYoungFunction B)
    (hφ : SeqApprox (fundamentalSeq (seqLuxemburgNorm A))
      (fundamentalSeq (seqLuxemburgNorm B))) :
    SeqCoincides (seqLuxemburgNorm A) (seqLuxemburgNorm B) :=
  seqCoincides_iff.2 ⟨(orlicz_embeds_iff_fundamentalSeq hA hB).2 (seqApprox_iff.1 hφ).2,
    (orlicz_embeds_iff_fundamentalSeq hB hA).2 (seqApprox_iff.1 hφ).1⟩

end Papers.arxiv_2609_17143
