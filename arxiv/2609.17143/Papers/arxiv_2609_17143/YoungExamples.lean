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

public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2609_17143.OrliczSpaces
public import Papers.arxiv_2609_17143.WeightedSums

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Count

/-!
# Zygmund and Exponential Young Function Examples and Errata 1a/1b

Formalizes Example 4.4(a)–(b) (`\label{L:Young-functions}` / `\label{L:Young-p-obecne}` /
`\label{L:Young-p=q=infty}`, `body.tex:424-449`), global `Δ₂` modular equivalence, complementary
asymptotics, and Errata #1a/#1b for Hanuš Kameník, *On certain fine properties of sequence
spaces* (`arXiv:2609.17143`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.seqLuxemburgNorm_lt_top_iff_tsum_lt_top_of_satisfiesDelta2`,
  `Papers.arxiv_2609_17143.NearZeroSim.youngComplement`: global `Δ₂` modular membership
  equivalence and invariance of `~` under conjugation.
* `Papers.arxiv_2609_17143.exists_isYoungFunction_zygmundProfile`,
  `Papers.arxiv_2609_17143.zygmundYoung_lt_top_iff_tsum_lt_top`,
  `Papers.arxiv_2609_17143.zygmundYoung_coincides_seqELpNorm_one`,
  `Papers.arxiv_2609_17143.zygmundYoung_lt_top_iff_tsum_enorm_lt_top`:
  Example 4.4(a) construction, repaired `Δ₂` modular equivalence, and `ℓ¹` identification.
* `Papers.arxiv_2609_17143.exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_one_lt`,
  `Papers.arxiv_2609_17143.exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_eq_one_neg`,
  `Papers.arxiv_2609_17143.zygmundYoung_erratum_1a`: Erratum #1a refutations.
* `Papers.arxiv_2609_17143.youngComplement_zygmundProfile_of_one_lt`,
  `Papers.arxiv_2609_17143.youngComplement_zygmundProfile_of_eq_one_neg`,
  `Papers.arxiv_2609_17143.youngComplement_zygmundProfile_of_eq_one_zero_sim_zero`,
  `Papers.arxiv_2609_17143.not_nearZeroSim_youngComplement_zygmundProfile_one_zero_exp`,
  `Papers.arxiv_2609_17143.not_nearZeroSim_youngComplement_zygmundProfile_one_zero_expZygmund`:
  complementary function asymptotics and Erratum #1b disproofs.
* `Papers.arxiv_2609_17143.exists_isYoungFunction_expZygmundProfile`,
  `Papers.arxiv_2609_17143.nearZeroSim_zero_iff_youngZeroSup_pos`,
  `Papers.arxiv_2609_17143.exists_isYoungFunction_nearZeroSim_zero`:
  Example 4.4(b) (`e^{-t^{-1/α}}`) and `NearZeroSim A 0` criteria.

## Source correspondence

* Section 4 (`body.tex:426-439`, `\label{L:Young-functions}` / `\label{L:Young-p-obecne}`):
  Example 4.4(a) Young functions, modular equivalence, and complementary asymptotics.
* Section 4 (`body.tex:441-445`): Example 4.4(b) exponential-Zygmund
  Young functions.

## Formalization Notes

* **Erratum #1a** (`body.tex:431`): The claim `‖a‖_A < ∞ ↔ ∑ |a_n| < ∞` holds only for
  `p = 1, α = 0` (`zygmundYoung_lt_top_iff_tsum_enorm_lt_top`) and fails whenever `p > 1` or
  `p = 1, α < 0` (`zygmundYoung_erratum_1a`), repaired via `Δ₂` modular equivalence
  (`zygmundYoung_lt_top_iff_tsum_lt_top`).
* **Erratum #1b** (`body.tex:437`): At `p = 1, α = 0`, `Ã ~ 0`
  (`youngComplement_zygmundProfile_of_eq_one_zero_sim_zero`) rather than `e^{-t^{1/α}}`
  (`not_nearZeroSim_youngComplement_zygmundProfile_one_zero_exp`, `_expZygmund`).
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### `C^1` convex tangent extension and global `Δ₂` modular bridge -/

private noncomputable def tangentExtFn (g m : ℝ → ℝ) (δ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ δ then g t else g δ + m δ * (t - δ)

private lemma tangentExtFn_le_delta {g m : ℝ → ℝ} {δ t : ℝ} (ht0 : 0 < t) (ht : t ≤ δ) :
    tangentExtFn g m δ t = g t := by simp [tangentExtFn, ht0.not_ge, ht]

private lemma tangentExtFn_ge_delta {g m : ℝ → ℝ} {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    tangentExtFn g m δ t = g δ + m δ * (t - δ) := by
  simp only [tangentExtFn, (hδ.trans_le ht).not_ge, ↓reduceIte]; split_ifs with h
  exacts [by rw [le_antisymm h ht]; ring, rfl]

private lemma tangentExtFn_hasDerivAt {g m : ℝ → ℝ} {δ δ₀ x : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hderiv : ∀ y ∈ Ioo 0 δ₀, HasDerivAt g (m y) y) (hx : 0 < x) :
    HasDerivAt (tangentExtFn g m δ) (if x ≤ δ then m x else m δ) x := by
  have haff : ∀ y, HasDerivAt (fun t ↦ g δ + m δ * (t - δ)) (m δ) y :=
    fun y ↦ by simpa using (((hasDerivAt_id y).sub_const δ).const_mul (m δ)).const_add (g δ)
  rcases lt_trichotomy x δ with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]; exact (hderiv x ⟨hx, hlt.trans hδ₀⟩
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx hlt)
      fun _ ht ↦ tangentExtFn_le_delta ht.1 ht.2.le)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact ((hderiv x ⟨hδ, hδ₀⟩).hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hδ)))
      fun _ h ↦ tangentExtFn_le_delta h.2 h.1) (tangentExtFn_le_delta hδ le_rfl)).union
      ((haff x).hasDerivWithinAt.congr (fun _ ht ↦ tangentExtFn_ge_delta hδ ht)
        (tangentExtFn_ge_delta hδ le_rfl))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]; exact (haff x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ ht ↦ tangentExtFn_ge_delta hδ ht.le)

private lemma tangentExtFn_continuousOn {g m : ℝ → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0)) (hderiv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt g (m x) x) :
    ContinuousOn (tangentExtFn g m δ) (Ici 0) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · refine ContinuousWithinAt.mono ?_ Subset.rfl; rw [← continuousWithinAt_Ioi_iff_Ici,
      ContinuousWithinAt, show tangentExtFn g m δ 0 = 0 by simp [tangentExtFn]]
    exact hg_tend.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ)
      fun _ ht ↦ (tangentExtFn_le_delta ht.1 ht.2.le).symm)
  · exact (tangentExtFn_hasDerivAt hδ hδ₀ hderiv hx_pos).continuousAt.continuousWithinAt

private lemma tangentExtFn_strictMonoOn {g m : ℝ → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0)) (hderiv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt g (m x) x)
    (hm_pos : ∀ x ∈ Ioo 0 δ₀, 0 < m x) : StrictMonoOn (tangentExtFn g m δ) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (tangentExtFn_continuousOn hδ hδ₀ hg_tend hderiv)
    fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(tangentExtFn_hasDerivAt hδ hδ₀ hderiv hx).deriv]
      split_ifs with h; exacts [hm_pos x ⟨hx, h.trans_lt hδ₀⟩, hm_pos δ ⟨hδ, hδ₀⟩]

private lemma monotoneOn_Ioo_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ}
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Ioo 0 b, 0 ≤ f' x) :
    MonotoneOn f (Ioo 0 b) :=
  monotoneOn_of_deriv_nonneg (convex_Ioo 0 b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [interior_Ioo] at hx; rw [(hd x hx).deriv]; exact hnn x hx

private lemma isYoungFunction_tangentExt {g m : ℝ → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0)) (hderiv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt g (m x) x)
    (hm_mono : MonotoneOn m (Ioo 0 δ₀)) (hm_pos : ∀ x ∈ Ioo 0 δ₀, 0 < m x) :
    let A : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (tangentExtFn g m δ t)
    IsYoungFunction A ∧ (∀ t : ℝ≥0, A t < ∞) ∧
      (∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ δ → A t = ENNReal.ofReal (g t)) := by
  intro A; have hcont := tangentExtFn_continuousOn hδ hδ₀ hg_tend hderiv
  have hsmono := tangentExtFn_strictMonoOn hδ hδ₀ hg_tend hderiv hm_pos
  have hf0 : tangentExtFn g m δ 0 = 0 := by simp [tangentExtFn]
  have hconv : ConvexOn ℝ (Ici 0) (tangentExtFn g m δ) := MonotoneOn.convexOn_of_deriv
    (convex_Ici 0) hcont (fun x hx ↦ (tangentExtFn_hasDerivAt hδ hδ₀ hderiv
      (by rwa [interior_Ici] at hx)).differentiableAt.differentiableWithinAt)
    fun x hx y hy hxy ↦ by
      rw [interior_Ici] at hx hy; rw [(tangentExtFn_hasDerivAt hδ hδ₀ hderiv hx).deriv,
        (tangentExtFn_hasDerivAt hδ hδ₀ hderiv hy).deriv]
      by_cases hxδ : x ≤ δ <;> by_cases hyδ : y ≤ δ <;> simp only [hxδ, hyδ, ↓reduceIte]
      exacts [hm_mono ⟨hx, hxδ.trans_lt hδ₀⟩ ⟨hy, hyδ.trans_lt hδ₀⟩ hxy,
        hm_mono ⟨hx, hxδ.trans_lt hδ₀⟩ ⟨hδ, hδ₀⟩ hxδ, absurd (hxy.trans hyδ) hxδ, le_rfl]
  refine ⟨isYoungFunction_iff.2 ⟨by simp [A, hf0], fun a b t₁ t₂ ht ↦ ?_, fun _ ↦
      (ENNReal.continuous_ofReal.comp (hcont.comp_continuous NNReal.continuous_coe
        fun t ↦ mem_Ici.2 t.coe_nonneg)).continuousAt.continuousWithinAt,
      ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩, ⟨⟨δ, hδ.le⟩, by
        change 0 < ENNReal.ofReal (tangentExtFn g m δ δ)
        exact ENNReal.ofReal_pos.2 (hf0 ▸ hsmono (mem_Ici.2 le_rfl) (mem_Ici.2 hδ.le) hδ)⟩⟩,
    fun _ ↦ ENNReal.ofReal_lt_top,
    fun t ht0 ht ↦ by simp [A, tangentExtFn_le_delta (NNReal.coe_pos.2 ht0) ht]⟩
  have hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ tangentExtFn g m δ t :=
    fun t ht ↦ hf0 ▸ hsmono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hle := ENNReal.ofReal_le_ofReal (by
    simpa only [smul_eq_mul] using hconv.2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
      t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht))
  simpa [A, NNReal.coe_add, NNReal.coe_mul, ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg
    (hf_nn a a.coe_nonneg)) (mul_nonneg t₂.coe_nonneg (hf_nn b b.coe_nonneg)),
    ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg] using hle

private lemma satisfiesDelta2_tangentExt {g m : ℝ → ℝ} {δ δ₀ C₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0)) (hderiv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt g (m x) x)
    (hm_pos : ∀ x ∈ Ioo 0 δ₀, 0 < m x)
    (hnear : ∀ t : ℝ, 0 < t → t ≤ δ / 2 → g (2 * t) ≤ C₀ * g t) :
    SatisfiesDelta2 (fun t : ℝ≥0 ↦ ENNReal.ofReal (tangentExtFn g m δ t)) := by
  have hsmono := tangentExtFn_strictMonoOn hδ hδ₀ hg_tend hderiv hm_pos
  have hf0 : tangentExtFn g m δ 0 = 0 := by simp [tangentExtFn]
  have hg_pos : ∀ {t : ℝ}, 0 < t → t ≤ δ → 0 < g t := fun {t} ht htδ ↦ by
    simpa [hf0, tangentExtFn_le_delta ht htδ] using hsmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
  let Kr : ℝ := max (max C₀ 0) (max ((g δ + m δ * δ) / g (δ / 2)) (2 + m δ * δ / g δ))
  have hK_nn : 0 ≤ Kr := le_trans (le_max_right _ _) (le_max_left _ _); let K : ℝ≥0 := ⟨Kr, hK_nn⟩
  refine satisfiesDelta2_iff.2 ⟨K, fun t ↦ ?_⟩
  have hbound : tangentExtFn g m δ (2 * (t : ℝ)) ≤ Kr * tangentExtFn g m δ (t : ℝ) := by
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos; · simp [← ht0, tangentExtFn]
    have hmδ_nn : 0 ≤ m δ := (hm_pos δ ⟨hδ, hδ₀⟩).le; by_cases ht1 : (t : ℝ) ≤ δ / 2
    · rw [tangentExtFn_le_delta (mul_pos two_pos ht_pos) (by linarith), tangentExtFn_le_delta
        ht_pos (by linarith)]; exact (hnear (t : ℝ) ht_pos ht1).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (hg_pos ht_pos (by linarith)).le)
    · push Not at ht1; by_cases ht2 : (t : ℝ) ≤ δ
      · rw [tangentExtFn_ge_delta hδ (by linarith), tangentExtFn_le_delta ht_pos ht2]
        have hlow := hsmono.monotoneOn (mem_Ici.2 (half_pos hδ).le)
          (mem_Ici.2 t.coe_nonneg) ht1.le
        rw [tangentExtFn_le_delta (half_pos hδ) (by linarith),
          tangentExtFn_le_delta ht_pos ht2] at hlow
        exact (show g δ + m δ * (2 * (t : ℝ) - δ) ≤ g δ + m δ * δ by nlinarith).trans
          (((div_le_iff₀ (hg_pos (half_pos hδ) (by linarith))).1 ((le_max_left _ _).trans
            (le_max_right _ _))).trans (mul_le_mul_of_nonneg_left hlow hK_nn))
      · push Not at ht2
        rw [tangentExtFn_ge_delta hδ (by linarith), tangentExtFn_ge_delta hδ ht2.le]
        have hKr_ge := (le_max_right _ _).trans (le_max_right _ _ : _ ≤ Kr)
        have hmδ_le : m δ * δ ≤ (Kr - 2) * g δ := (div_le_iff₀ (hg_pos hδ le_rfl)).1 (by linarith)
        have hKr2 : 0 ≤ Kr - 2 := by nlinarith [mul_nonneg hmδ_nn hδ.le, hg_pos hδ le_rfl]
        nlinarith [mul_nonneg hmδ_nn (by linarith : 0 ≤ (t : ℝ) - δ), (hg_pos hδ le_rfl).le]
  simpa [ENNReal.ofReal_mul hK_nn, show Kr = (K : ℝ) from rfl] using
    ENNReal.ofReal_le_ofReal hbound

private lemma orliczModular_count_eq {A : ℝ≥0 → ℝ≥0∞} {a : MeasurableSeq}
    (hall : ∀ n : ℕ, enormSeq a n < ∞) : orliczModular A (fun n : ℕ ↦ (enormSeq a n).toReal)
      Measure.count = ∑' n : ℕ, evalYoung A (enormSeq a n) := by
  rw [orliczModular_def, lintegral_count]; refine tsum_congr fun n ↦ ?_
  rw [← evalYoung_coe A, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hall n).ne]

private lemma tsum_evalYoung_eq_top_of_exists_eq_top {A : ℝ≥0 → ℝ≥0∞} {a : MeasurableSeq}
    {n : ℕ} (hn : enormSeq a n = ∞) : (∑' k : ℕ, evalYoung A (enormSeq a k)) = ∞ :=
  top_unique ((by rw [hn, evalYoung_top] : evalYoung A (enormSeq a n) = ∞) ▸
    le_tsum (fun k ↦ evalYoung A (enormSeq a k)) n)

private lemma seqLuxemburgNorm_lt_top_of_tsum_lt_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {a : MeasurableSeq} (hsum : (∑' n : ℕ, evalYoung A (enormSeq a n)) < ∞) :
    seqLuxemburgNorm A a < ∞ := by
  have hall : ∀ n, enormSeq a n < ∞ := fun n ↦ by
    by_contra! h; exact hsum.ne (tsum_evalYoung_eq_top_of_exists_eq_top (top_unique h))
  rw [seqLuxemburgNorm_eq_eLuxemburgNorm a hall]
  exact eLuxemburgNorm_lt_top_of_orliczModular_lt_top hA
    ((orliczModular_count_eq hall).trans_lt hsum)

/-- Global `Δ₂` modular membership equivalence for Orlicz sequence spaces: if `A` is a Young
function satisfying `SatisfiesDelta2 A`, then `‖a‖_A < ∞ ↔ ∑' n, A(|a_n|) < ∞`. -/
theorem seqLuxemburgNorm_lt_top_iff_tsum_lt_top_of_satisfiesDelta2
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (hΔ2 : SatisfiesDelta2 A) (a : MeasurableSeq) :
    seqLuxemburgNorm A a < ∞ ↔ (∑' n : ℕ, evalYoung A (enormSeq a n)) < ∞ := by
  by_cases hall : ∀ n : ℕ, enormSeq a n < ∞
  · rw [seqLuxemburgNorm_eq_eLuxemburgNorm a hall,
      eLuxemburgNorm_lt_top_iff_orliczModular_lt_top hA hΔ2
        Measurable.of_discrete.aestronglyMeasurable, orliczModular_count_eq hall]
  · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall
    rw [seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n₀, top_unique hn₀⟩,
      tsum_evalYoung_eq_top_of_exists_eq_top (top_unique hn₀)]

private lemma nearZeroSim_of_eq_lt {F G : ℝ≥0 → ℝ≥0∞} {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ t < δ, F t = G t) : NearZeroSim F G :=
  nearZeroSim_iff.2 ⟨1, 1, δ, zero_lt_one, zero_lt_one, hδ, fun t ht ↦ by simp [h t ht]⟩

/-- Near-zero scaling equivalence `~` of Young functions is preserved under Legendre–Fenchel
conjugation: `A ~ B` implies `Ã ~ B̃`. -/
theorem NearZeroSim.youngComplement {A B : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hB : IsYoungFunction B) (hAB : NearZeroSim A B) :
    NearZeroSim (MeasureTheory.youngComplement A) (MeasureTheory.youngComplement B) := by
  have hassoc := ((orlicz_coincides_iff_nearZeroSim hA hB).2 hAB).associate
    (fun c hc _ ↦ by rw [(seqLuxemburgNorm_isBanachSeqNorm hA).map_seqSMul, abs_of_nonneg hc])
    (fun c hc _ ↦ by rw [(seqLuxemburgNorm_isBanachSeqNorm hB).map_seqSMul, abs_of_nonneg hc])
  exact (orlicz_coincides_iff_nearZeroSim hA.youngComplement hB.youngComplement).1
    ((seqLuxemburgNorm_associateNorm_coincides hA).symm.trans
      (hassoc.trans (seqLuxemburgNorm_associateNorm_coincides hB)))

/-- At `(p = 1, α = 0)`, `zygmundProfile 1 0` coincides identically with `powerYoung 1`. -/
theorem zygmundProfile_one_zero : zygmundProfile 1 0 = powerYoung 1 := by
  ext t; rcases eq_or_ne t 0 with rfl | ht <;> simp [*]

/-- Exact identification `seqLuxemburgNorm (powerYoung 1) a = seqELpNorm 1 a`. -/
theorem seqLuxemburgNorm_powerYoung_one (a : MeasurableSeq) :
    seqLuxemburgNorm (powerYoung 1) a = seqELpNorm 1 a := by
  have hA := isYoungFunction_powerYoung (p := 1) le_rfl
  rw [seqELpNorm_of_lt_top one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one]
  simp only [ENNReal.rpow_one]; by_cases hall : ∀ n : ℕ, enormSeq a n < ∞
  · rw [seqLuxemburgNorm_eq_eLuxemburgNorm a hall, eLuxemburgNorm_powerYoung (p := 1) le_rfl
      Measurable.of_discrete.aestronglyMeasurable, ENNReal.ofReal_one,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
        Measurable.of_discrete.aestronglyMeasurable, ENNReal.toReal_one, div_one, lintegral_count]
    simp only [ENNReal.rpow_one]; exact tsum_congr fun n ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hall n).ne]
  · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall
    rw [seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n₀, top_unique hn₀⟩]
    exact (top_unique (top_unique hn₀ ▸ le_tsum (enormSeq a) n₀)).symm

/-! ### Example 4.4(a): Zygmund power-logarithm Young functions and Erratum #1a -/

private noncomputable def powOneSubLog (a b t : ℝ) : ℝ := t ^ a * (1 - Real.log t) ^ b

private lemma powOneSubLog_pos {a b t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.exp 1) :
    0 < powOneSubLog a b t := mul_pos (Real.rpow_pos_of_pos ht0 a)
  (Real.rpow_pos_of_pos (sub_pos.2 (by simpa [Real.log_exp] using Real.log_lt_log ht0 ht1)) b)

private lemma rpow_between_of_mul_le {a b L u : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hu : 0 < u) (hlo : a * L ≤ u) (hhi : u ≤ b * L) (e : ℝ) :
    min (a ^ e) (b ^ e) * L ^ e ≤ u ^ e ∧ u ^ e ≤ max (a ^ e) (b ^ e) * L ^ e := by
  have hLn := Real.rpow_nonneg hL.le e; by_cases he : 0 ≤ e
  · exact ⟨((mul_le_mul_of_nonneg_right (min_le_left _ _) hLn).trans_eq (Real.mul_rpow ha.le
        hL.le).symm).trans (Real.rpow_le_rpow (by positivity) hlo he),
      (Real.rpow_le_rpow hu.le hhi he).trans ((Real.mul_rpow hb.le hL.le).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hLn))⟩
  · push Not at he; exact ⟨((mul_le_mul_of_nonneg_right (min_le_right _ _) hLn).trans_eq
        (Real.mul_rpow hb.le hL.le).symm).trans (Real.rpow_le_rpow_of_nonpos hu hhi he.le),
      (Real.rpow_le_rpow_of_nonpos (mul_pos ha hL) hlo he.le).trans ((Real.mul_rpow ha.le
        hL.le).trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hLn))⟩

private lemma hasDerivAt_powOneSubLog (a b : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.exp 1) :
    HasDerivAt (powOneSubLog a b)
      (t ^ (a - 1) * (1 - Real.log t) ^ (b - 1) * (a * (1 - Real.log t) - b)) t := by
  have hu : 0 < 1 - Real.log t :=
    sub_pos.2 (by simpa [Real.log_exp] using Real.log_lt_log ht0 ht1)
  refine ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := a)).mul (by
    simpa using ((Real.hasDerivAt_log ht0.ne').const_sub 1).rpow_const (Or.inl hu.ne')
      (p := b))).congr_deriv ?_
  rw [Real.rpow_sub_one ht0.ne', Real.rpow_sub_one hu.ne']; field_simp [ht0.ne', hu.ne']; ring

private lemma tendsto_powOneSubLog_nhdsGT_zero {p β : ℝ} (hp : 0 < p) :
    Tendsto (powOneSubLog p β) (𝓝[>] 0) (𝓝 0) := by
  have hnn : ∀ᶠ t in 𝓝[>] 0, 0 ≤ powOneSubLog p β t := Filter.eventually_of_mem
    (Ioo_mem_nhdsGT zero_lt_one)
    fun _ ht ↦ (powOneSubLog_pos ht.1 (ht.2.trans (Real.one_lt_exp_iff.2 zero_lt_one))).le
  by_cases hβ : β ≤ 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa [Real.zero_rpow hp.ne'] using
          ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds)
      hnn (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    simpa [powOneSubLog] using mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le p) (by
      simpa [sub_eq_add_neg] using Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2.le))) hβ)
  · push Not at hβ; let ε : ℝ := p / (2 * β); have hε : 0 < ε := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa [Real.zero_rpow (half_pos hp).ne'] using (((Real.continuous_rpow_const
          (half_pos hp).le).tendsto 0).const_mul ((1 + ε⁻¹) ^ β)).mono_left nhdsWithin_le_nhds)
      hnn (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hneg_log : -Real.log t ≤ ε⁻¹ * (t ^ (-ε) - 1) := (le_inv_mul_iff₀ hε).2 (by
      linarith [Real.log_rpow ht.1 (-ε) ▸
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht.1 (-ε))])
    have hte : 1 ≤ t ^ (-ε) := Real.rpow_neg ht.1.le ε ▸ (one_le_inv₀
      (Real.rpow_pos_of_pos ht.1 ε)).2 (Real.rpow_le_one ht.1.le ht.2.le hε.le)
    have hpow_le : (1 - Real.log t) ^ β ≤ (1 + ε⁻¹) ^ β * t ^ (-(p / 2)) := by
      refine (Real.rpow_le_rpow (by linarith [Real.log_neg ht.1 ht.2])
        (by nlinarith [inv_pos.2 hε] : 1 - Real.log t ≤ (1 + ε⁻¹) * t ^ (-ε)) hβ.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
        show -ε * β = -(p / 2) by dsimp only [ε]; field_simp [hβ.ne']]
    exact (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg ht.1.le p)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add ht.1, show p + -(p / 2) = p / 2 by ring])

private lemma powOneSubLog_scale_bound (p β : ℝ) {r : ℝ} (hr : 0 < r) :
    let M : ℝ := max ((1 / 2 : ℝ) ^ β) ((3 / 2 : ℝ) ^ β)
    let δ : ℝ := Real.exp (1 - max 2 (2 * |Real.log r|))
    0 < M ∧ 0 < δ ∧ δ ≤ Real.exp (-1) ∧
      ∀ u : ℝ, 0 < u → u < δ → powOneSubLog p β (r * u) ≤ r ^ p * M * powOneSubLog p β u := by
  refine ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), Real.exp_pos _,
    Real.exp_le_exp.2 (by linarith [le_max_left 2 (2 * |Real.log r|)]), fun u hu0 huδ ↦ ?_⟩
  have hlu : max 2 (2 * |Real.log r|) < 1 - Real.log u := by
    linarith [(Real.log_lt_log hu0 huδ).trans_eq (Real.log_exp _)]
  have h1u_pos : 0 < 1 - Real.log u := by linarith [le_max_left 2 (2 * |Real.log r|)]
  have hlogr : |Real.log r| ≤ (1 - Real.log u) / 2 := by
    linarith [(le_max_right 2 (2 * |Real.log r|)).trans_lt hlu]
  have hru : 1 - Real.log (r * u) = (1 - Real.log u) - Real.log r := by
    rw [Real.log_mul hr.ne' hu0.ne']; ring
  have hpow := (rpow_between_of_mul_le (a := 1 / 2) (b := 3 / 2) (u := 1 - Real.log (r * u))
    (by norm_num) (by norm_num) h1u_pos (by rw [hru]; linarith [(abs_le.1 hlogr).2])
    (by rw [hru]; linarith [(abs_le.1 hlogr).2]) (by rw [hru]; linarith [(abs_le.1 hlogr).1]) β).2
  dsimp only [powOneSubLog]; rw [Real.mul_rpow hr.le hu0.le]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)

/-- For `1 < p` (any `α : ℝ`) or `(p = 1 ∧ α ≤ 0)`, there exists a finite-valued `Δ₂` Young
function `A` matching `zygmundProfile p α` on a neighborhood `[0, δ)` of `0`. -/
theorem exists_isYoungFunction_zygmundProfile {p α : ℝ} (hpα : 1 < p ∨ (p = 1 ∧ α ≤ 0)) :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ SatisfiesDelta2 A ∧ (∀ t : ℝ≥0, A t < ∞) ∧
      (∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ≥0, t < δ → A t = zygmundProfile p α t) ∧
      NearZeroSim A (zygmundProfile p α) := by
  by_cases h10 : p = 1 ∧ α = 0
  · rcases h10 with ⟨rfl, rfl⟩; refine ⟨powerYoung 1, isYoungFunction_powerYoung le_rfl,
      satisfiesDelta2_powerYoung zero_le_one, fun _ ↦ by simp [powerYoung_apply],
      ⟨1, zero_lt_one, fun _ _ ↦ by rw [zygmundProfile_one_zero]⟩,
      by rw [zygmundProfile_one_zero]; exact NearZeroSim.refl _⟩
  · have hp_pos : 0 < p := by rcases hpα with h | ⟨rfl, _⟩ <;> linarith
    let β : ℝ := α * p
    obtain ⟨Uq, hUq⟩ : ∃ Uq : ℝ, ∀ u : ℝ, Uq ≤ u →
        0 ≤ p * (p - 1) * u ^ 2 + β * (1 - 2 * p) * u + β * (β - 1) := by
      rcases hpα with hp | ⟨rfl, hα⟩
      · let B := (|β * (1 - 2 * p)| + |β * (β - 1)| + 1) / (p * (p - 1))
        refine ⟨max 2 B, fun u hu ↦ ?_⟩
        have h1 : |β * (1 - 2 * p)| + |β * (β - 1)| + 1 ≤ u * (p * (p - 1)) :=
          (div_le_iff₀ (mul_pos hp_pos (sub_pos.2 hp))).1 ((le_max_right 2 B).trans hu)
        have hu1 : 1 ≤ u := by linarith [(le_max_left 2 B).trans hu]
        nlinarith [neg_le_abs (β * (1 - 2 * p)),
          (neg_le_abs (β * (β - 1))).trans (le_mul_of_one_le_right (abs_nonneg _) hu1)]
      · refine ⟨max 2 ((|α * (α - 1)| + 1) / (-α)), fun u hu ↦ ?_⟩
        have h1 : |α * (α - 1)| + 1 ≤ u * (-α) := (div_le_iff₀ (neg_pos.2
          (lt_of_le_of_ne hα fun h ↦ h10 ⟨rfl, h⟩))).1 ((le_max_right _ _).trans hu)
        dsimp only [β]; linarith [neg_le_abs (α * (α - 1))]
    obtain ⟨_, _, _, hsc⟩ := powOneSubLog_scale_bound p β (r := 2) zero_lt_two
    let U₀ := max Uq (max ((|β| + 1) / p) (max 2 (2 * |Real.log 2|)))
    let δ₀ := Real.exp (1 - U₀); let δ := δ₀ / 2
    have hδ₀_pos : 0 < δ₀ := Real.exp_pos _; have hδ_pos : 0 < δ := half_pos hδ₀_pos
    have h2U : 2 ≤ U₀ := (le_max_left 2 _).trans ((le_max_right _ _).trans (le_max_right Uq _))
    have hδ₀_lt_e : δ₀ < Real.exp 1 := Real.exp_lt_exp.2 (by linarith)
    have hlog_bd : ∀ {x : ℝ}, x ∈ Ioo 0 δ₀ → U₀ < 1 - Real.log x ∧ 0 < 1 - Real.log x := fun hx ↦
      let h := (Real.log_lt_log hx.1 hx.2).trans_eq (Real.log_exp _); ⟨by linarith, by linarith⟩
    let m : ℝ → ℝ := fun t ↦ p * powOneSubLog (p - 1) β t - β * powOneSubLog (p - 1) (β - 1) t
    have hderiv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt (powOneSubLog p β) (m x) x := fun x hx ↦ by
      refine (hasDerivAt_powOneSubLog p β hx.1 (hx.2.trans hδ₀_lt_e)).congr_deriv ?_
      dsimp only [m, powOneSubLog]; rw [Real.rpow_sub_one (hlog_bd hx).2.ne']
      field_simp [(hlog_bd hx).2.ne']
    have hm_pos : ∀ x ∈ Ioo 0 δ₀, 0 < m x := fun x hx ↦ by
      obtain ⟨hlu, hu_pos⟩ := hlog_bd hx
      have h2 : |β| + 1 ≤ (1 - Real.log x) * p :=
        (div_le_iff₀ hp_pos).1 (((le_max_left _ _).trans (le_max_right Uq _)).trans hlu.le)
      rw [show m x = x ^ (p - 1) * (1 - Real.log x) ^ (β - 1) * (p * (1 - Real.log x) - β) by
        dsimp only [m, powOneSubLog]; rw [Real.rpow_sub_one hu_pos.ne']; field_simp [hu_pos.ne']]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hu_pos _))
        (by linarith [le_abs_self β])
    have hm_deriv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt m
        (x ^ (p - 2) * (1 - Real.log x) ^ (β - 2) * (p * (p - 1) * (1 - Real.log x) ^ 2 +
          β * (1 - 2 * p) * (1 - Real.log x) + β * (β - 1))) x := fun x hx ↦ by
      refine (((hasDerivAt_powOneSubLog (p - 1) β hx.1 (hx.2.trans hδ₀_lt_e)).const_mul p).sub
        ((hasDerivAt_powOneSubLog (p - 1) (β - 1) hx.1 (hx.2.trans hδ₀_lt_e)).const_mul
          β)).congr_deriv ?_
      rw [show (p - 1 - 1 : ℝ) = p - 2 by ring, show (β - 1 - 1 : ℝ) = β - 2 by ring,
        show (1 - Real.log x) ^ (β - 1) = (1 - Real.log x) ^ (β - 2) * (1 - Real.log x) by
          rw [← Real.rpow_add_one (hlog_bd hx).2.ne']; ring_nf]; ring
    have hm_mono := monotoneOn_Ioo_of_hasDerivAt_nonneg hm_deriv fun x hx ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (hlog_bd hx).2.le _))
        (hUq (1 - Real.log x) ((le_max_left _ _).trans (hlog_bd hx).1.le))
    have htend := tendsto_powOneSubLog_nhdsGT_zero (β := β) hp_pos
    obtain ⟨hA, hfin, hmatch⟩ := isYoungFunction_tangentExt hδ_pos (half_lt_self hδ₀_pos)
      htend hderiv hm_mono hm_pos; dsimp only at hmatch
    let δ_nn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
    have hmatch_z : ∀ t < δ_nn, ENNReal.ofReal (tangentExtFn (powOneSubLog p β) m δ (t : ℝ)) =
        zygmundProfile p α t := fun t ht ↦ by
      rcases eq_or_ne t 0 with rfl | ht0; · simp [tangentExtFn]
      rw [hmatch t (pos_iff_ne_zero.2 ht0) ht.le,
        zygmundProfile_of_pos _ _ (pos_iff_ne_zero.2 ht0)]; rfl
    refine ⟨_, hA, satisfiesDelta2_tangentExt hδ_pos (half_lt_self hδ₀_pos) htend hderiv hm_pos
      (fun t ht_pos hle ↦ hsc t ht_pos (hle.trans_lt ?_)),
      hfin, ⟨δ_nn, hδ_pos, hmatch_z⟩, nearZeroSim_of_eq_lt hδ_pos hmatch_z⟩
    dsimp only [δ]; linarith [Real.exp_le_exp.2 (sub_le_sub_left
      ((le_max_right ((|β| + 1) / p) _).trans (le_max_right Uq _)) 1 : 1 - U₀ ≤ _)]

private lemma youngZeroSup_eq_zero_of_nearZeroSim_zygmund {p α : ℝ} {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile p α)) :
    youngZeroSup A = 0 := by
  by_contra hpos; obtain ⟨_, C, δ, _, hC, hδ, hFG⟩ := nearZeroSim_iff.1 hsim
  let u : ℝ≥0 := min (δ / 2) (min (1 / 2 : ℝ≥0) (youngZeroSup A / (2 * C)))
  have hu : 0 < u :=
    lt_min (half_pos hδ) (lt_min (by norm_num) (div_pos (pos_iff_ne_zero.2 hpos) (by positivity)))
  have hCu : C * u ≤ youngZeroSup A := ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (min_le_right _ _)) zero_le).trans_eq (by field_simp [hC.ne'])).trans (half_le_self zero_le)
  have hZ : 0 < zygmundProfile p α u := by
    rw [zygmundProfile_of_pos _ _ hu, ENNReal.ofReal_pos]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by
      linarith [Real.log_neg (NNReal.coe_pos.2 hu) (NNReal.coe_lt_one.2
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)))]) _)
  exact hZ.not_ge ((hFG u ((min_le_left _ _).trans_lt (half_lt_self hδ))).2.trans_eq
    (nonpos_iff_eq_zero.1 ((hA.monotone hCu).trans_eq (apply_youngZeroSup hA))))

private lemma tsum_ite_lt_lt_top {f : ℕ → ℝ≥0∞} {N : ℕ} (hf : ∀ n < N, f n < ∞) :
    (∑' n : ℕ, if n < N then f n else 0) < ∞ := by
  rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by simp [Finset.mem_range.not.1 hn]]
  exact ENNReal.sum_lt_top.2 fun n hn ↦ by
    simpa [Finset.mem_range.1 hn] using hf n (Finset.mem_range.1 hn)

/-- Modular membership equivalence for any finite-valued Young function `A`
satisfying `A ~ zygmundProfile p α` near zero: `‖a‖_A < ∞ ↔ ∑' n, A(|a_n|) < ∞`. -/
theorem zygmundYoung_lt_top_iff_tsum_lt_top {p α : ℝ} {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hfin : ∀ t : ℝ≥0, A t < ∞)
    (hsim : NearZeroSim A (zygmundProfile p α)) (a : MeasurableSeq) :
    seqLuxemburgNorm A a < ∞ ↔ (∑' n : ℕ, evalYoung A (enormSeq a n)) < ∞ := by
  refine ⟨fun ha_lt ↦ ?_, seqLuxemburgNorm_lt_top_of_tsum_lt_top hA⟩
  have htend := orlicz_tendsto_zero_of_zeroSup_eq_zero hA
    (youngZeroSup_eq_zero_of_nearZeroSim_zygmund hA hsim) a ha_lt
  have hall : ∀ n, enormSeq a n < ∞ := fun n ↦ by
    by_contra! h; exact ha_lt.ne (seqLuxemburgNorm_eq_top_of_exists_eq_top ⟨n, top_unique h⟩)
  obtain ⟨lam, hlam, hsum_lam, _⟩ := by
    simpa only [seqLuxemburgNorm_apply, iInf_lt_iff, exists_prop] using (show
      seqLuxemburgNorm A a < (((seqLuxemburgNorm A a).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) from by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal ha_lt.ne]
      exact ENNReal.lt_add_right ha_lt.ne one_ne_zero)
  obtain ⟨c, C, δ₁, hc, hC, hδ₁, hsim₁⟩ := nearZeroSim_iff.1 hsim
  let r : ℝ := (lam : ℝ) * C / c
  obtain ⟨_, hδ₂, _, hscale⟩ := powOneSubLog_scale_bound p (α * p) (by positivity : 0 < r)
  let δ₂ : ℝ≥0 := ⟨Real.exp (1 - max 2 (2 * |Real.log r|)), hδ₂.le⟩
  let η : ℝ≥0 := min (c * δ₁) (min (lam * C * δ₁) (lam * C * δ₂))
  have hη : 0 < η := lt_min (mul_pos hc hδ₁)
    (lt_min (mul_pos (mul_pos hlam hC) hδ₁) (mul_pos (mul_pos hlam hC) hδ₂))
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (htend.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hη)))
  let M_sc : ℝ≥0 := ⟨r ^ p * max ((1 / 2 : ℝ) ^ (α * p)) ((3 / 2 : ℝ) ^ (α * p)), by positivity⟩
  have hdom : ∀ n, evalYoung A (enormSeq a n) ≤ (if n < N then evalYoung A (enormSeq a n)
      else 0) + (M_sc : ℝ≥0∞) * evalYoung A (enormSeq a n / (lam : ℝ≥0∞)) := fun n ↦ by
    by_cases hn : n < N; · simp [hn]
    simp only [hn, ↓reduceIte, zero_add]; set t : ℝ≥0 := (enormSeq a n).toNNReal
    have ht_eq : (t : ℝ≥0∞) = enormSeq a n := ENNReal.coe_toNNReal (hall n).ne
    rw [← ht_eq, evalYoung_coe, ← ENNReal.coe_div hlam.ne', evalYoung_coe]
    rcases eq_or_ne t 0 with ht0 | ht0; · simp [ht0, hA.map_zero]
    have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
    have ht_η : t < η := ENNReal.coe_lt_coe.1 (ht_eq ▸ hN n (not_lt.1 hn))
    have hη₂ : t < min (lam * C * δ₁) (lam * C * δ₂) := ht_η.trans_le (min_le_right _ _)
    have hA_Z : A t ≤ zygmundProfile p α (t / c) := by simpa [mul_div_cancel₀ _ hc.ne'] using
      (hsim₁ (t / c)
        ((div_lt_iff₀ hc).2 ((ht_η.trans_le (min_le_left _ _)).trans_eq (mul_comm _ _)))).1
    have hZ_A : zygmundProfile p α (t / (lam * C)) ≤ A (t / lam) := by
      simpa [(by field_simp [hlam.ne', hC.ne'] : C * (t / (lam * C)) = t / lam)] using
        (hsim₁ (t / (lam * C)) ((div_lt_iff₀ (mul_pos hlam hC)).2
          ((hη₂.trans_le (min_le_left _ _)).trans_eq (mul_comm _ _)))).2
    refine hA_Z.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hZ_A zero_le))
    rw [zygmundProfile_of_pos _ _ (div_pos ht_pos hc), zygmundProfile_of_pos _ _
      (div_pos ht_pos (mul_pos hlam hC)), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg M_sc)]
    have hsc := hscale ((t / (lam * C) : ℝ≥0) : ℝ)
      (NNReal.coe_pos.2 (div_pos ht_pos (mul_pos hlam hC))) (NNReal.coe_lt_coe.2
        ((div_lt_iff₀ (mul_pos hlam hC)).2
          ((hη₂.trans_le (min_le_right _ _)).trans_eq (mul_comm _ _))))
    rw [show r * ((t / (lam * C) : ℝ≥0) : ℝ) = ((t / c : ℝ≥0) : ℝ) by
      dsimp only [r]; rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_div]; field_simp] at hsc
    exact ENNReal.ofReal_le_ofReal hsc
  refine (tsum_le_tsum hdom).trans_lt ?_; rw [tsum_add, ENNReal.tsum_mul_left]
  exact ENNReal.add_lt_top.2 ⟨tsum_ite_lt_lt_top fun n _ ↦ by
      rw [← ENNReal.coe_toNNReal (hall n).ne, evalYoung_coe]; exact hfin _,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_lam zero_le) ENNReal.coe_lt_top⟩

/-- Coincidence `ℓ^A = ℓ¹` when `A ~ zygmundProfile 1 0` (the `(p = 1, α = 0)` case). -/
theorem zygmundYoung_coincides_seqELpNorm_one {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile 1 0)) :
    SeqCoincides (seqLuxemburgNorm A) (seqELpNorm 1) := by
  rw [zygmundProfile_one_zero] at hsim; have hcoinc :=
    (orlicz_coincides_iff_nearZeroSim hA (isYoungFunction_powerYoung (p := 1) le_rfl)).2 hsim
  rwa [show seqLuxemburgNorm (powerYoung 1) = seqELpNorm 1 from
    funext seqLuxemburgNorm_powerYoung_one] at hcoinc

/-- Membership equivalence `‖a‖_A < ∞ ↔ ∑ |a_n| < ∞` in the `(p = 1, α = 0)` case. -/
theorem zygmundYoung_lt_top_iff_tsum_enorm_lt_top {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile 1 0)) (a : MeasurableSeq) :
    seqLuxemburgNorm A a < ∞ ↔ (∑' n : ℕ, enormSeq a n) < ∞ := by
  have h1 := (seqCoincides_iff_forall_lt_top_iff (seqLuxemburgNorm_isBanachSeqNorm
    hA).isQuasiBanachSeqNorm (seqELpNorm_isBanachSeqNorm le_rfl).isQuasiBanachSeqNorm).1
    (zygmundYoung_coincides_seqELpNorm_one hA hsim) a
  rw [seqELpNorm_of_lt_top one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one] at h1
  simpa only [ENNReal.rpow_one] using h1

private lemma seqLuxemburgNorm_lt_top_of_nearZeroSim_zygmund {p α : ℝ} {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile p α))
    {a : MeasurableSeq} (ha_le : ∀ n : ℕ, enormSeq a n ≤ 1)
    (ha_tend : Tendsto (enormSeq a) atTop (𝓝 0))
    (hsum : (∑' n : ℕ, evalYoung (zygmundProfile p α) (enormSeq a n)) < ∞) :
    seqLuxemburgNorm A a < ∞ := by
  obtain ⟨x₁, hx₁, hx₁_lt⟩ := hA.exists_lt_top
  obtain ⟨c, _, δ, hc, _, hδ, hFG⟩ := nearZeroSim_iff.1 hsim
  let M : ℝ≥0 := max x₁⁻¹ c⁻¹; have hM : 0 < M := lt_of_lt_of_le (inv_pos.2 hx₁) (le_max_left _ _)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (ha_tend.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hδ)))
  let b : MeasurableSeq := seqSMul ((M : ℝ)⁻¹) a
  have hdom : ∀ n, evalYoung A (enormSeq b n) ≤
      (if n < N then A x₁ else 0) + evalYoung (zygmundProfile p α) (enormSeq a n) := fun n ↦ by
    set t : ℝ≥0 := (enormSeq a n).toNNReal
    have ht_eq : (t : ℝ≥0∞) = enormSeq a n :=
      ENNReal.coe_toNNReal ((ha_le n).trans_lt ENNReal.one_lt_top).ne
    rw [show enormSeq b n = ((t / M : ℝ≥0) : ℝ≥0∞) by
      dsimp only [b]; rw [enormSeq_seqSMul, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal, ← ht_eq, ← ENNReal.coe_mul, mul_comm, div_eq_mul_inv],
      evalYoung_coe, ← ht_eq, evalYoung_coe]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]; exact (hA.monotone ((div_le_iff₀ hM).2
        ((ENNReal.coe_le_coe.1 (ht_eq ▸ ha_le n)).trans ((mul_inv_cancel₀ hx₁.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le))))).trans le_self_add
    · simp only [hn, ↓reduceIte, zero_add]; exact (hA.monotone (by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc (le_max_right _ _)) zero_le)).trans
        (hFG t (ENNReal.coe_lt_coe.1 (ht_eq ▸ hN n (not_lt.1 hn)))).1
  have hb_lt := seqLuxemburgNorm_lt_top_of_tsum_lt_top hA ((tsum_le_tsum hdom).trans_lt (by
    rw [tsum_add]; exact ENNReal.add_lt_top.2 ⟨tsum_ite_lt_lt_top fun _ _ ↦ hx₁_lt, hsum⟩))
  by_contra! htop; rw [show seqLuxemburgNorm A b = ((M : ℝ≥0∞)⁻¹) * seqLuxemburgNorm A a by
    dsimp only [b]; rw [(seqLuxemburgNorm_isBanachSeqNorm hA).map_seqSMul, ← NNReal.coe_inv,
      abs_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hM.ne'],
    top_unique htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)] at hb_lt
  exact hb_lt.false

private lemma powLogTerm_succ_tsum_lt_top {lam tau : ℝ} (h : lam < -1 ∨ (lam = -1 ∧ tau < -1)) :
    (∑' n : ℕ, powLogTerm lam tau (n + 1)) < ∞ := by
  have hs := powLogTerm_tsum_lt_top h
  rwa [tsum_eq_zero_add' CompleteLattice.summable, powLogTerm_zero, zero_add] at hs

private lemma powLogTerm_succ_tsum_eq_top {lam tau : ℝ} (h : -1 < lam ∨ (lam = -1 ∧ -1 ≤ tau)) :
    (∑' n : ℕ, powLogTerm lam tau (n + 1)) = ∞ := by
  have hd := powLogTerm_tsum_eq_top h
  rwa [tsum_eq_zero_add' CompleteLattice.summable, powLogTerm_zero, zero_add] at hd

private lemma enormSeq_of_pos_le_inv_succ (f : ℕ → ℝ) (hf_pos : ∀ n, 0 < f n)
    (hf_le : ∀ n, f n ≤ (n + 1 : ℝ)⁻¹) :
    (∀ n, enormSeq (fun k ↦ ((f k : ℝ) : EReal)) n = ENNReal.ofReal (f n)) ∧
      (∀ n, enormSeq (fun k ↦ ((f k : ℝ) : EReal)) n ≤ 1) ∧
      Tendsto (enormSeq (fun k ↦ ((f k : ℝ) : EReal))) atTop (𝓝 0) := by
  have ha_en : ∀ n, enormSeq (fun k ↦ ((f k : ℝ) : EReal)) n = ENNReal.ofReal (f n) :=
    fun n ↦ by rw [enormSeq_apply, EReal.abs_def, abs_of_nonneg (hf_pos n).le]
  refine ⟨ha_en, fun n ↦ ha_en n ▸ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
    ((hf_le n).trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))), ?_⟩
  simpa [show enormSeq (fun k ↦ ((f k : ℝ) : EReal)) = fun n ↦ ENNReal.ofReal (f n) from
    funext ha_en] using ENNReal.tendsto_ofReal (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
      (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))) (fun n ↦ (hf_pos n).le) hf_le)

/-- Counterexample sequence `a_n = (n + 1)⁻¹ ∈ ℓ^A \ ℓ¹` when `p > 1` and
`A ~ zygmundProfile p α`. -/
theorem exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_one_lt
    {p α : ℝ} (hp : 1 < p) {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (hsim : NearZeroSim A (zygmundProfile p α)) :
    ∃ a : MeasurableSeq, seqLuxemburgNorm A a < ∞ ∧ (∑' n : ℕ, enormSeq a n) = ∞ := by
  let f : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹; let a : MeasurableSeq := fun k ↦ ((f k : ℝ) : EReal)
  obtain ⟨ha_en, ha_le, ha_tend⟩ :=
    enormSeq_of_pos_le_inv_succ f (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
  refine ⟨a, seqLuxemburgNorm_lt_top_of_nearZeroSim_zygmund hA hsim ha_le ha_tend (by
      refine lt_of_eq_of_lt (tsum_congr fun n ↦ ?_)
        (powLogTerm_succ_tsum_lt_top (lam := -p) (tau := α * p) (Or.inl (by linarith)))
      let r : ℝ≥0 := ⟨f n, by dsimp only [f]; positivity⟩
      have hr_pos : 0 < r := NNReal.coe_pos.1 (show (0 : ℝ) < f n by dsimp only [f]; positivity)
      rw [(ha_en n).trans (ENNReal.ofReal_coe_nnreal (p := r)), evalYoung_coe,
        zygmundProfile_of_pos _ _ hr_pos, powLogTerm_of_pos _ _ (Nat.succ_pos n),
        show (r : ℝ) = ((n : ℝ) + 1)⁻¹ from rfl, Nat.cast_succ, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), Real.log_inv]; ring_nf),
    (tsum_congr fun n ↦ by
      rw [ha_en, powLogTerm_of_pos _ _ (Nat.succ_pos n)]; push_cast; simp [f, Real.rpow_neg_one]
    ).trans (powLogTerm_succ_tsum_eq_top (lam := -1) (tau := 0) (Or.inr ⟨rfl, by norm_num⟩))⟩

/-- Counterexample sequence `a_n = ((n + 1)(1 + log(n + 1)))⁻¹ ∈ ℓ^A \ ℓ¹` when `p = 1`, `α < 0`,
and `A ~ zygmundProfile 1 α`. -/
theorem exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_eq_one_neg
    {α : ℝ} (hα : α < 0) {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (hsim : NearZeroSim A (zygmundProfile 1 α)) :
    ∃ a : MeasurableSeq, seqLuxemburgNorm A a < ∞ ∧ (∑' n : ℕ, enormSeq a n) = ∞ := by
  let f : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) * (1 + Real.log (n + 1 : ℝ)))⁻¹
  let a : MeasurableSeq := fun k ↦ ((f k : ℝ) : EReal)
  have hf_pos : ∀ n, 0 < f n :=
    fun n ↦ inv_pos.2 (mul_pos (by positivity) (one_add_log_nat_pos n))
  have hf_le : ∀ n, f n ≤ (n + 1 : ℝ)⁻¹ := fun n ↦
    inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_add_log_nat_ge_one n))
  obtain ⟨ha_en, ha_le, ha_tend⟩ := enormSeq_of_pos_le_inv_succ f hf_pos hf_le
  refine ⟨a, seqLuxemburgNorm_lt_top_of_nearZeroSim_zygmund hA hsim ha_le ha_tend (by
      refine (tsum_le_tsum fun n ↦ ?_).trans_lt
        (powLogTerm_succ_tsum_lt_top (lam := -1) (tau := α - 1) (Or.inr ⟨rfl, by linarith⟩))
      let x : ℝ := f n; have hx : 0 < x := hf_pos n; let xr : ℝ≥0 := ⟨x, hx.le⟩
      rw [(ha_en n).trans (ENNReal.ofReal_coe_nnreal (p := xr)), evalYoung_coe,
        zygmundProfile_of_pos _ _ (show (0 : ℝ≥0) < xr from hx),
        powLogTerm_of_pos _ _ (Nat.succ_pos n)]; refine ENNReal.ofReal_le_ofReal ?_
      have hlog : Real.log x ≤ -Real.log (n + 1 : ℝ) := by
        rw [← Real.log_inv]; exact Real.log_le_log hx (hf_le n)
      have hpow : (1 - Real.log x) ^ (α * 1) ≤ (1 + Real.log (n + 1 : ℝ)) ^ α :=
        (mul_one α).symm ▸ Real.rpow_le_rpow_of_nonpos (one_add_log_nat_pos n) (by linarith) hα.le
      rw [Real.rpow_one]; refine (mul_le_mul_of_nonneg_left hpow hx.le).trans_eq ?_
      push_cast; rw [Real.rpow_neg_one, Real.rpow_sub_one (one_add_log_nat_pos n).ne']
      dsimp only [xr, x, f]; rw [mul_inv]; ring),
    (tsum_congr fun n ↦ by
      rw [ha_en, powLogTerm_of_pos _ _ (Nat.succ_pos n)]; push_cast
      dsimp only [f]; rw [Real.rpow_neg_one, Real.rpow_neg_one, mul_inv]).trans
      (powLogTerm_succ_tsum_eq_top (Or.inr ⟨rfl, le_rfl⟩))⟩

/-- Existence of `a ∈ ℓ^A \ ℓ¹` whenever `p > 1` or `(p = 1 ∧ α < 0)` and
`A ~ zygmundProfile p α`. -/
theorem zygmundYoung_erratum_1a {p α : ℝ} (hpα : 1 < p ∨ (p = 1 ∧ α < 0))
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile p α)) :
    ∃ a : MeasurableSeq, seqLuxemburgNorm A a < ∞ ∧ (∑' n : ℕ, enormSeq a n) = ∞ := by
  rcases hpα with hp | ⟨rfl, hα⟩
  exacts [exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_one_lt hp hA hsim,
    exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_eq_one_neg hα hA hsim]

/-! ### Complementary function asymptotics and Erratum #1b -/

private lemma youngComplement_eq_iSup_lt {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {δ r : ℝ≥0} (hδ : 0 < δ) (hrA : (r : ℝ≥0∞) ≤ A δ) {s : ℝ≥0} (hs : s ≤ r / δ) :
    MeasureTheory.youngComplement A s =
      ⨆ (t : ℝ≥0) (_ : t < δ), ((t : ℝ≥0∞) * (s : ℝ≥0∞) - A t) := by
  rw [youngComplement_apply]; refine le_antisymm (iSup_le fun t ↦ ?_)
    (iSup₂_le fun t _ ↦ le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * (s : ℝ≥0∞) - A u) t)
  by_cases ht : t < δ; · exact le_iSup₂_of_le t ht le_rfl
  push Not at ht; suffices h : (t : ℝ≥0∞) * (s : ℝ≥0∞) ≤ A t by rw [tsub_eq_zero_of_le h]; simp
  rcases eq_or_ne (A t) ∞ with htop | hfin; · simp [htop]
  lift A t to ℝ≥0 using hfin with y hy; have ht_pos : 0 < t := hδ.trans_le ht
  have hm := hA.map_mul_le (div_le_one_of_le₀ ht zero_le) t
  rw [div_mul_cancel₀ _ ht_pos.ne', ← hy] at hm
  exact ENNReal.coe_mul t s ▸ ENNReal.coe_le_coe.2 ((mul_le_mul_of_nonneg_left hs zero_le).trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (ENNReal.coe_le_coe.1
      (hrA.trans (ENNReal.coe_mul _ _ ▸ hm))) zero_le) zero_le).trans_eq
      (by field_simp [ht_pos.ne', hδ.ne'])))

private lemma youngComplement_cutoff_of_zygmund {p α : ℝ} {A₀ : ℝ≥0 → ℝ≥0∞}
    {δ₁ : ℝ≥0} (hδ₁ : 0 < δ₁) (hA₀_eq : ∀ t < δ₁, A₀ t = zygmundProfile p α t)
    {δ_Z : ℝ} (hδZ : 0 < δ_Z) (hδZ_lt : δ_Z < 1) :
    ∃ δ_A r_cut : ℝ≥0, 0 < δ_A ∧ (δ_A : ℝ) < min (δ₁ : ℝ) δ_Z ∧
      0 < r_cut ∧ (r_cut : ℝ≥0∞) ≤ A₀ δ_A := by
  let δ_A : ℝ≥0 := ⟨min (δ₁ : ℝ) δ_Z / 2, by positivity⟩
  have hδA : 0 < δ_A := NNReal.coe_pos.1 (half_pos (lt_min hδ₁ hδZ))
  have hδA_lt : (δ_A : ℝ) < min (δ₁ : ℝ) δ_Z := half_lt_self (lt_min hδ₁ hδZ)
  have hAδA : 0 < A₀ δ_A := by
    rw [hA₀_eq δ_A (NNReal.coe_lt_coe.1 (hδA_lt.trans_le (min_le_left _ _))),
      zygmundProfile_of_pos _ _ hδA, ENNReal.ofReal_pos]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by
      linarith [Real.log_neg (NNReal.coe_pos.2 hδA)
        ((hδA_lt.trans_le (min_le_right _ _)).trans hδZ_lt)]) _)
  let r_cut : ℝ≥0 := if A₀ δ_A = ∞ then 1 else (A₀ δ_A).toNNReal
  refine ⟨δ_A, r_cut, hδA, hδA_lt, ?_, ?_⟩ <;> dsimp only [r_cut] <;> split_ifs with h
  exacts [zero_lt_one, ENNReal.toNNReal_pos hAδA.ne' h, h ▸ le_top, (ENNReal.coe_toNNReal h).le]

private lemma one_sub_log_z_bounds (q γ k : ℝ) (hq : 0 < q) (hk : 0 < k) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ Real.exp (-1) ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      let L : ℝ := 1 - Real.log s; let u : ℝ := k * s ^ q * L ^ γ
      0 < u ∧ (q / 2) * L ≤ 1 - Real.log u ∧ 1 - Real.log u ≤ (3 * q / 2) * L := by
  let c₀ := 1 - Real.log k - q; let U := max 2 (max (4 * |c₀| / q) ((8 * |γ| / q) ^ 2))
  have h2U : 2 ≤ U := le_max_left _ _
  refine ⟨Real.exp (1 - U), Real.exp_pos _, Real.exp_le_exp.2 (by linarith), fun s hs0 hss₀ ↦ ?_⟩
  have hLU : U < 1 - Real.log s := by
    linarith [(Real.log_lt_log hs0 hss₀).trans_eq (Real.log_exp _)]
  have hL_pos : 0 < 1 - Real.log s := by linarith
  have hlog_u : 1 - Real.log (k * s ^ q * (1 - Real.log s) ^ γ) =
      q * (1 - Real.log s) + c₀ - γ * Real.log (1 - Real.log s) := by
    rw [Real.log_mul (mul_pos hk (Real.rpow_pos_of_pos hs0 q)).ne'
      (Real.rpow_pos_of_pos hL_pos γ).ne', Real.log_mul hk.ne' (Real.rpow_pos_of_pos hs0 q).ne',
      Real.log_rpow hs0, Real.log_rpow hL_pos]; dsimp only [c₀]; ring
  have hc₀_bd : |c₀| ≤ (q / 4) * (1 - Real.log s) := by
    nlinarith [(div_le_iff₀ hq).1 ((le_max_left _ _).trans (le_max_right _ _) : 4 * |c₀| / q ≤ U)]
  have hsqrt_le : 8 * |γ| / q ≤ (1 - Real.log s) ^ (1 / 2 : ℝ) :=
    (abs_of_nonneg (by positivity : 0 ≤ 8 * |γ| / q)) ▸ (abs_of_nonneg (Real.rpow_nonneg
      hL_pos.le (1 / 2 : ℝ))) ▸ sq_le_sq.1 (((le_max_right _ _).trans (le_max_right _ _)).trans
      (hLU.le.trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num)))
  have hγ_bd : |γ * Real.log (1 - Real.log s)| ≤ (q / 4) * (1 - Real.log s) := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith))]
    have hlogL : Real.log (1 - Real.log s) ≤ 2 * (1 - Real.log s) ^ (1 / 2 : ℝ) := by
      linarith [Real.log_rpow hL_pos (1 / 2 : ℝ) ▸
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 2 : ℝ))]
    have hsq : (1 - Real.log s) ^ (1 / 2 : ℝ) * (1 - Real.log s) ^ (1 / 2 : ℝ) =
        1 - Real.log s := by rw [← Real.rpow_add hL_pos]; norm_num
    nlinarith [abs_nonneg γ, Real.rpow_nonneg hL_pos.le (1 / 2 : ℝ), (div_le_iff₀ hq).1 hsqrt_le]
  refine ⟨mul_pos (mul_pos hk (Real.rpow_pos_of_pos hs0 q)) (Real.rpow_pos_of_pos hL_pos γ),
    by rw [hlog_u]; linarith [neg_abs_le c₀, le_abs_self (γ * Real.log (1 - Real.log s))],
    by rw [hlog_u]; linarith [le_abs_self c₀, neg_abs_le (γ * Real.log (1 - Real.log s))]⟩

private lemma min_one_rpow_mul_le {c M p : ℝ} (hc : 0 < c) (hM : 0 < M) (hp : 0 < p) :
    min 1 ((c / M) ^ (1 / p)) ^ p * M ≤ c := by
  have h1 := Real.rpow_le_rpow (by positivity) (min_le_right 1 ((c / M) ^ (1 / p))) hp.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  exact (mul_le_mul_of_nonneg_right h1 hM.le).trans_eq (div_mul_cancel₀ _ hM.ne')

private lemma inv_max_one_rpow_mul_le {C M p : ℝ} (hC : 0 < C) (hM : 0 < M) (hp : 0 < p) :
    (max 1 ((C * M) ^ (1 / p)))⁻¹ ^ p * M ≤ C⁻¹ := by
  have h2 := Real.rpow_le_rpow (by positivity) (le_max_right 1 ((C * M) ^ (1 / p))) hp.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h2
  rw [Real.inv_rpow (by positivity)]; exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    h2) hM.le).trans_eq (by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hM.ne', mul_one])

private lemma one_le_max_one_rpow_mul {m p : ℝ} (hm : 0 < m) (hp : 0 < p) :
    1 ≤ max 1 (m ^ (-(1 / p))) ^ p * m := by
  have h2 := Real.rpow_le_rpow (by positivity) (le_max_right 1 (m ^ (-(1 / p)))) hp.le
  rw [← Real.rpow_mul hm.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one] at h2
  exact (inv_mul_cancel₀ hm.ne').symm.trans_le (mul_le_mul_of_nonneg_right h2 hm.le)

private lemma nearZeroSim_of_zygmund_mul_bounds {p α : ℝ} (hp : 0 < p) {F : ℝ≥0 → ℝ≥0∞}
    {c₀ C₀ δ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hδ : 0 < δ) (hF0 : F 0 = 0)
    (hb : ∀ s : ℝ≥0, 0 < s → (s : ℝ) < δ →
      ENNReal.ofReal c₀ * zygmundProfile p α s ≤ F s ∧
      F s ≤ ENNReal.ofReal C₀ * zygmundProfile p α s) :
    NearZeroSim F (zygmundProfile p α) := by
  let M := max ((1 / 2 : ℝ) ^ (α * p)) ((3 / 2 : ℝ) ^ (α * p))
  let c₁_r := min 1 ((c₀ / M) ^ (1 / p)); let C₁_r := max 1 ((C₀ * M) ^ (1 / p))
  have ⟨hM, hc₁_r, hC₁_r⟩ : 0 < M ∧ 0 < c₁_r ∧ 0 < C₁_r :=
    ⟨by positivity, by positivity, by positivity⟩
  let c₁ : ℝ≥0 := ⟨c₁_r, hc₁_r.le⟩; let C₁ : ℝ≥0 := ⟨C₁_r, hC₁_r.le⟩
  obtain ⟨_, hδ₁, _, hsc₁⟩ := powOneSubLog_scale_bound p (α * p) hc₁_r
  obtain ⟨_, hδ₂, _, hsc₂⟩ := powOneSubLog_scale_bound p (α * p) (inv_pos.2 hC₁_r)
  let δ_out := min δ (min (Real.exp (1 - max 2 (2 * |Real.log c₁_r|))) (min (Real.exp (-1))
    (C₁_r⁻¹ * min (Real.exp (1 - max 2 (2 * |Real.log C₁_r⁻¹|))) (Real.exp (-1)))))
  have hδ_out : 0 < δ_out := lt_min hδ (lt_min hδ₁ (lt_min (Real.exp_pos _)
    (mul_pos (inv_pos.2 hC₁_r) (lt_min hδ₂ (Real.exp_pos _)))))
  refine NearZeroSim.symm (nearZeroSim_iff.2 ⟨c₁, C₁, ⟨δ_out, hδ_out.le⟩, hc₁_r, hC₁_r, hδ_out,
    fun s hs ↦ ?_⟩)
  rcases eq_or_ne s 0 with rfl | hs0; · simp [hF0]
  have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
  have hsr : (s : ℝ) < δ_out := NNReal.coe_lt_coe.2 hs
  simp only [δ_out, lt_min_iff] at hsr; obtain ⟨hs_δ, hs_δ₁, hs_e_neg, hs_C⟩ := hsr
  obtain ⟨hlow, hhigh⟩ := hb s hs_pos hs_δ; refine ⟨le_trans ?_ hlow, hhigh.trans ?_⟩
  · rw [zygmundProfile_of_pos _ _ (mul_pos hc₁_r hs_pos), zygmundProfile_of_pos _ _ hs_pos,
      ← ENNReal.ofReal_mul hc₀.le]; exact ENNReal.ofReal_le_ofReal ((hsc₁ (s : ℝ) hs_pos hs_δ₁
      ).trans (mul_le_mul_of_nonneg_right (min_one_rpow_mul_le hc₀ hM hp) (powOneSubLog_pos
      hs_pos (hs_e_neg.trans (Real.exp_lt_exp.2 (by norm_num)))).le))
  · have hCs_lt : ((C₁ * s : ℝ≥0) : ℝ) < min _ (Real.exp (-1)) := (lt_inv_mul_iff₀ hC₁_r).1 hs_C
    rw [zygmundProfile_of_pos _ _ hs_pos, zygmundProfile_of_pos _ _ (mul_pos hC₁_r hs_pos),
      ← ENNReal.ofReal_mul hC₀.le]; refine ENNReal.ofReal_le_ofReal ?_
    have hsc := hsc₂ ((C₁ * s : ℝ≥0) : ℝ) (mul_pos hC₁_r hs_pos)
      (hCs_lt.trans_le (min_le_left _ _))
    rw [show C₁_r⁻¹ * ((C₁ * s : ℝ≥0) : ℝ) = (s : ℝ) by
      change C₁_r⁻¹ * (C₁_r * (s : ℝ)) = _; field_simp [hC₁_r.ne']] at hsc
    refine (mul_le_mul_of_nonneg_left hsc hC₀.le).trans ?_; rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_max_one_rpow_mul_le hC₀ hM
      hp) hC₀.le) (powOneSubLog_pos (a := p) (b := α * p) (NNReal.coe_pos.2 (mul_pos hC₁_r
      hs_pos)) ((hCs_lt.trans_le (min_le_right _ _)).trans (Real.exp_lt_exp.2
      (by norm_num)))).le).trans_eq (by rw [mul_inv_cancel₀ hC₀.ne', one_mul]; rfl)

private lemma eventually_Ioo_mul_powOneSubLog {k q γ ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ → k * s ^ q * (1 - Real.log s) ^ γ < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 ((show Tendsto (fun t : ℝ ↦
      k * powOneSubLog q γ t) (𝓝[>] 0) (𝓝 0) by simpa using
      (tendsto_powOneSubLog_nhdsGT_zero (p := q) (β := γ) hq).const_mul k).eventually
    (eventually_lt_nhds hε))
  refine ⟨δ, hδ, fun s hs0 hsδ ↦ ?_⟩
  simpa [powOneSubLog, mul_assoc] using h (show s ∈ Metric.ball 0 δ ∩ Ioi 0 from
    ⟨Metric.mem_ball.2 (by simpa [Real.dist_eq, abs_of_pos hs0] using hsδ), hs0⟩)

private lemma mul_rpow_sub_one_mul {k s q w : ℝ} (hs : 0 < s) :
    k * s ^ (q - 1) * w * s = k * s ^ q * w := by
  rw [mul_right_comm _ w s, mul_assoc k, ← Real.rpow_add_one hs.ne', sub_add_cancel]

private lemma le_youngComplement_of_add_le {A : ℝ≥0 → ℝ≥0∞} (hfin : ∀ t, A t < ∞)
    {s u : ℝ≥0} {x : ℝ≥0∞} (h : A u + x ≤ (u : ℝ≥0∞) * (s : ℝ≥0∞)) :
    x ≤ MeasureTheory.youngComplement A s := (ENNReal.le_sub_of_add_le_left (hfin u).ne h).trans
  (youngComplement_apply A s ▸ le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (s : ℝ≥0∞) - A t) u)

/-- Complementary function asymptotics for `1 < p`: if `p.HolderConjugate p'` and
`A ~ zygmundProfile p α`, then `youngComplement A ~ zygmundProfile p' (-α)`. -/
theorem youngComplement_zygmundProfile_of_one_lt {p p' α : ℝ} (hp : p.HolderConjugate p')
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile p α)) :
    NearZeroSim (MeasureTheory.youngComplement A) (zygmundProfile p' (-α)) := by
  obtain ⟨A₀, hA₀, _, hA₀_fin, ⟨δ₁, hδ₁, hA₀_eq⟩, hsim₀⟩ :=
    exists_isYoungFunction_zygmundProfile (p := p) (α := α) (Or.inl hp.lt)
  refine (hsim.trans hsim₀.symm).youngComplement hA hA₀ |>.trans ?_
  have hp'_pos := hp.symm.pos; have hpm1 := hp.sub_one_pos; have hp'm1 := hp.symm.sub_one_pos
  let δ_Z := Real.exp (1 - max 2 ((|α * p| + 1) / (p - 1)))
  have hδZ_pos : 0 < δ_Z := Real.exp_pos _
  have hδZ_le : δ_Z ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by linarith [le_max_left 2 ((|α * p| + 1) / (p - 1))])
  have hδZ_lt1 : δ_Z < 1 := hδZ_le.trans_lt (Real.exp_lt_one_iff.2 (by norm_num))
  let M₀ := max (((p' - 1) / 2) ^ (α * p)) ((3 * (p' - 1) / 2) ^ (α * p))
  let m₀ := min (((p' - 1) / 2) ^ (α * p)) ((3 * (p' - 1) / 2) ^ (α * p))
  let k := min 1 (((1 / 2 : ℝ) / M₀) ^ (1 / (p - 1))); let K := max 1 (m₀ ^ (-(1 / (p - 1))))
  have ⟨hk, hK⟩ : 0 < k ∧ 0 < K := ⟨by positivity, by positivity⟩
  obtain ⟨s_b1, hs_b1, _, hsb1⟩ := one_sub_log_z_bounds (p' - 1) (-α * p') k hp'm1 hk
  obtain ⟨s_u1, hs_u1, hsu1⟩ :=
    eventually_Ioo_mul_powOneSubLog (k := k) hp'm1 (lt_min (hδ₁ : 0 < (δ₁ : ℝ)) hδZ_pos)
  obtain ⟨s_b2, hs_b2, _, hsb2⟩ := one_sub_log_z_bounds (p' - 1) (-α * p') K hp'm1 hK
  obtain ⟨s_u2, hs_u2, hsu2⟩ := eventually_Ioo_mul_powOneSubLog (k := K) hp'm1 hδZ_pos
  obtain ⟨δ_A, r_cut, hδA, hδA_lt, hr_cut, hr_cut_le⟩ :=
    youngComplement_cutoff_of_zygmund hδ₁ hA₀_eq hδZ_pos hδZ_lt1
  have hφ_mono := monotoneOn_Ioo_of_hasDerivAt_nonneg (fun u hu ↦ hasDerivAt_powOneSubLog
      (p - 1) (α * p) hu.1 (hu.2.trans_le (hδZ_le.trans (Real.exp_le_exp.2 (by norm_num)))))
    fun u hu ↦ by
      have h1 := (Real.log_lt_log hu.1 hu.2).trans_eq (Real.log_exp _)
      have hlu : 0 < 1 - Real.log u := by linarith [le_max_left 2 ((|α * p| + 1) / (p - 1))]
      have hmul : |α * p| + 1 ≤ (1 - Real.log u) * (p - 1) :=
        (div_le_iff₀ hpm1).1 ((le_max_right 2 ((|α * p| + 1) / (p - 1))).trans (by linarith))
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hlu.le _))
        (by nlinarith [le_abs_self (α * p)])
  let δ := min (min s_b1 (min s_u1 (Real.exp (-1)))) (min (r_cut / δ_A : ℝ) (min s_b2 s_u2))
  have hδ : 0 < δ := lt_min (lt_min hs_b1 (lt_min hs_u1 (Real.exp_pos _)))
    (lt_min (div_pos hr_cut hδA) (lt_min hs_b2 hs_u2))
  refine nearZeroSim_of_zygmund_mul_bounds hp'_pos (c₀ := k / 2) (C₀ := K) (δ := δ)
    (half_pos hk) hK hδ (youngComplement_zero_apply A₀) fun s hs_pos hs_lt ↦ ?_
  have hs_r : 0 < (s : ℝ) := hs_pos; have hsr : (s : ℝ) < δ := hs_lt
  simp only [δ, lt_min_iff, and_assoc] at hsr
  obtain ⟨hs_b1, hs_u1, hs_e, hs_cut, hs_b2, hs_u2⟩ := hsr
  have hL_pos : 0 < 1 - Real.log (s : ℝ) :=
    by linarith [Real.log_neg hs_r (hs_e.trans (Real.exp_lt_one_iff.2 (by norm_num)))]
  refine ⟨?_, ?_⟩
  · obtain ⟨hu_pos, hu_lo, hu_hi⟩ := hsb1 (s : ℝ) hs_r hs_b1
    let u_r := k * (s : ℝ) ^ (p' - 1) * (1 - Real.log (s : ℝ)) ^ (-α * p')
    have hu_lt_min : u_r < min (δ₁ : ℝ) δ_Z := hsu1 (s : ℝ) hs_r hs_u1
    let u : ℝ≥0 := ⟨u_r, hu_pos.le⟩; have hAu_le : A₀ u ≤ ENNReal.ofReal
        (k ^ p * M₀ * (s : ℝ) ^ p' * (1 - Real.log (s : ℝ)) ^ (-α * p')) := by
      rw [hA₀_eq u (NNReal.coe_lt_coe.1 (hu_lt_min.trans_le (min_le_left _ _))),
        zygmundProfile_of_pos _ _ (show 0 < u from hu_pos)]; refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_left (rpow_between_of_mul_le (by positivity) (by positivity)
        hL_pos (by linarith [Real.log_neg hu_pos ((hu_lt_min.trans_le (min_le_right _ _)).trans
        hδZ_lt1)]) hu_lo hu_hi (α * p)).2 (by positivity)).trans_eq ?_
      change u_r ^ p * _ = _; dsimp only [u_r]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hk.le (by positivity),
        ← Real.rpow_mul hs_r.le, ← Real.rpow_mul hL_pos.le, hp.symm.sub_one_mul_conj,
        mul_assoc (k ^ p * (s : ℝ) ^ p'), mul_left_comm _ M₀, ← Real.rpow_add hL_pos,
        show -α * p' * p + α * p = -α * p' by linear_combination -α * hp.mul_eq_add]; ring
    have hkp : k ^ p * M₀ ≤ k / 2 := by
      rw [show p = 1 + (p - 1) by ring, Real.rpow_add hk, Real.rpow_one, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (min_one_rpow_mul_le (by norm_num) (by positivity) hpm1)
        hk.le).trans_eq (by ring)
    rw [zygmundProfile_of_pos _ _ hs_pos, ← ENNReal.ofReal_mul (half_pos hk).le]
    refine le_youngComplement_of_add_le hA₀_fin ((add_le_add hAu_le le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (by
      rw [show ((u * s : ℝ≥0) : ℝ) = k * (s : ℝ) ^ p' * (1 - Real.log (s : ℝ)) ^ (-α * p') from
        mul_rpow_sub_one_mul hs_r]
      nlinarith [show 0 ≤ (s : ℝ) ^ p' * (1 - Real.log (s : ℝ)) ^ (-α * p') by positivity])
  · rw [youngComplement_eq_iSup_lt hA₀ hδA hr_cut_le (by exact_mod_cast hs_cut.le),
      zygmundProfile_of_pos _ _ hs_pos, ← ENNReal.ofReal_mul hK.le]
    refine iSup₂_le fun t ht_lt ↦ ?_; rcases eq_or_ne t 0 with rfl | ht0; · simp
    have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
    have ht_lt_min : (t : ℝ) < min (δ₁ : ℝ) δ_Z := (NNReal.coe_lt_coe.2 ht_lt).trans hδA_lt
    obtain ⟨hu0_pos, hu0_lo, hu0_hi⟩ := hsb2 (s : ℝ) hs_r hs_b2
    let u₀ := K * (s : ℝ) ^ (p' - 1) * (1 - Real.log (s : ℝ)) ^ (-α * p')
    have hu₀_lt_δZ : u₀ < δ_Z := hsu2 (s : ℝ) hs_r hs_u2
    rw [hA₀_eq t (NNReal.coe_lt_coe.1 (ht_lt_min.trans_le (min_le_left _ _))),
      zygmundProfile_of_pos _ _ ht_pos]
    by_cases ht_le : (t : ℝ) ≤ u₀
    · refine tsub_le_self.trans ?_; rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ht_le hs_r.le).trans_eq
        (by dsimp only [u₀]; rw [mul_rpow_sub_one_mul hs_r]; ring))
    · push Not at ht_le
      have hφ_u₀ : (s : ℝ) ≤ powOneSubLog (p - 1) (α * p) u₀ := by
        have hu₀p : u₀ ^ (p - 1) * (m₀ * (1 - Real.log (s : ℝ)) ^ (α * p)) =
            K ^ (p - 1) * m₀ * (s : ℝ) := by
          dsimp only [u₀]; rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK.le
            (by positivity), ← Real.rpow_mul hs_r.le, ← Real.rpow_mul hL_pos.le,
            show (p' - 1) * (p - 1) = 1 by linear_combination hp.mul_eq_add, Real.rpow_one,
            mul_assoc (K ^ (p - 1) * (s : ℝ)), mul_left_comm _ m₀, ← Real.rpow_add hL_pos,
            show -α * p' * (p - 1) + α * p = 0 by linear_combination -α * hp.sub_one_mul_conj,
            Real.rpow_zero, mul_one]; ring
        exact (((one_mul (s : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right
            (one_le_max_one_rpow_mul (by positivity) hpm1) hs_r.le)).trans_eq hu₀p.symm).trans
          (mul_le_mul_of_nonneg_left (rpow_between_of_mul_le (by positivity) (by positivity)
            hL_pos (by linarith [Real.log_neg hu0_pos (hu₀_lt_δZ.trans hδZ_lt1)])
            hu0_lo hu0_hi (α * p)).1 (by positivity))
      refine le_trans (tsub_eq_zero_of_le ?_).le zero_le
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((NNReal.coe_mul t s).trans_le ((mul_le_mul_of_nonneg_left
        (hφ_u₀.trans (hφ_mono ⟨hu0_pos, hu₀_lt_δZ⟩
          ⟨ht_pos, ht_lt_min.trans_le (min_le_right _ _)⟩ ht_le.le))
        (NNReal.coe_pos.2 ht_pos).le).trans_eq (by
        change (t : ℝ) * ((t : ℝ) ^ (p - 1) * (1 - Real.log (t : ℝ)) ^ (α * p)) =
          (t : ℝ) ^ p * (1 - Real.log (t : ℝ)) ^ (α * p)
        rw [← mul_assoc, mul_comm (t : ℝ), ← Real.rpow_add_one (NNReal.coe_pos.2 ht_pos).ne',
          sub_add_cancel])))

private lemma rpow_conj_scale {a e α s : ℝ} (ha : 0 < a) (hα : α ≠ 0) (hs : 0 ≤ s) :
    (a ^ (e * α) * s) ^ (1 / α) = a ^ e * s ^ (1 / α) := by
  rw [Real.mul_rpow (by positivity) hs, ← Real.rpow_mul ha.le, mul_assoc,
    mul_one_div_cancel hα, mul_one]

/-- Complementary function asymptotics for `p = 1` and `α < 0`: if
`A ~ zygmundProfile 1 α`, then `youngComplement A ~ expZygmundProfile (-α)` (`e^{-t^{1/α}}`). -/
theorem youngComplement_zygmundProfile_of_eq_one_neg {α : ℝ} (hα : α < 0)
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile 1 α)) :
    NearZeroSim (MeasureTheory.youngComplement A) (expZygmundProfile (-α)) := by
  obtain ⟨A₀, hA₀, _, hA₀_fin, ⟨δ₁, hδ₁, hA₀_eq⟩, hsim₀⟩ :=
    exists_isYoungFunction_zygmundProfile (p := 1) (α := α) (Or.inr ⟨rfl, hα.le⟩)
  refine (hsim.trans hsim₀.symm).youngComplement hA hA₀ |>.trans ?_
  let β := -α; have hβ : 0 < β := neg_pos.2 hα
  let k₀ := (2 : ℝ) ^ (1 / β); have hk₀ : 0 < k₀ := Real.rpow_pos_of_pos zero_lt_two _
  let m : ℕ := Nat.ceil β + 1
  let X_min := max 2 (max ((2 - Real.log (min (δ₁ : ℝ) (Real.exp (-1)))) / k₀)
    ((m.factorial : ℝ) / ((1 / 2 : ℝ) * Real.exp 1)))
  let c_out : ℝ≥0 := ⟨(k₀ + 1) ^ (-β), by positivity⟩; let C_out : ℝ≥0 := ⟨2 ^ β, by positivity⟩
  have ⟨hc_out, hC_out⟩ : 0 < c_out ∧ 0 < C_out :=
    ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_pos_of_pos zero_lt_two _⟩
  have hδZ_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  obtain ⟨δ_A, r_cut, hδA, hδA_lt, hr_cut, hr_cut_le⟩ :=
    youngComplement_cutoff_of_zygmund hδ₁ hA₀_eq (Real.exp_pos _) hδZ_lt_one
  let s_low := X_min ^ (-β); let s_high := min (r_cut / δ_A : ℝ) (2 ^ (-β))
  have hs_lim : 0 < min s_low s_high := by positivity
  refine NearZeroSim.symm (nearZeroSim_iff.2 ⟨c_out, C_out, ⟨min s_low s_high, hs_lim.le⟩,
    hc_out, hC_out, hs_lim, fun s hs ↦ ?_⟩)
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0; have hs_r : 0 < (s : ℝ) := hs_pos
  have hsr : (s : ℝ) < min s_low s_high := NNReal.coe_lt_coe.2 hs
  simp only [s_high, lt_min_iff] at hsr; obtain ⟨hs_low, hs_cut, _⟩ := hsr
  let x := (s : ℝ) ^ (-1 / β)
  have hs_eq : (s : ℝ) = x ^ (-β) := by dsimp only [x]; rw [← Real.rpow_mul hs_r.le,
    show (-1 / β) * (-β) = 1 by field_simp [hβ.ne'], Real.rpow_one]
  have hx_gt : X_min < x := by
    have h1 := Real.rpow_lt_rpow_of_neg hs_r hs_low (div_neg_of_neg_of_pos neg_one_lt_zero hβ)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ X_min),
      show -β * (-1 / β) = 1 by field_simp [hβ.ne'], Real.rpow_one] at h1
  have hx_gt2 : 2 < x := (le_max_left _ _).trans_lt hx_gt; refine ⟨?_, ?_⟩
  · let u_r := Real.exp (1 - k₀ * x); let u : ℝ≥0 := ⟨u_r, (Real.exp_pos _).le⟩
    have hu_lt_min : u_r < min (δ₁ : ℝ) (Real.exp (-1)) := by
      have hk₀x : 2 - Real.log (min (δ₁ : ℝ) (Real.exp (-1))) < k₀ * x := ((div_lt_iff₀ hk₀).1
        (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx_gt)).trans_eq (mul_comm _ _)
      exact (Real.exp_lt_exp.2 (by linarith)).trans_eq
        (Real.exp_log (lt_min hδ₁ (Real.exp_pos _)))
    have hexp_x : Real.exp (-x) ≤ (1 / 2 : ℝ) * Real.exp 1 * (s : ℝ) := by
      have hm_ge : β + 1 ≤ (m : ℝ) := by have := Nat.le_ceil β; push_cast [m]; linarith
      have hxm_fac : (m.factorial : ℝ) ≤ (1 / 2 : ℝ) * Real.exp 1 * x := ((div_le_iff₀
        (by positivity : 0 < (1 / 2 : ℝ) * Real.exp 1)).1 (((le_max_right _ _).trans
        (le_max_right _ _)).trans hx_gt.le)).trans_eq (mul_comm _ _)
      have hxm_ge : x ≤ x ^ ((m : ℝ) - β) := (Real.rpow_one x).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1 : ℝ) ≤ (m : ℝ) - β))
      rw [Real.exp_neg]
      refine ((inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp x (by linarith) m)
        ).trans_eq (inv_div _ _)).trans ((div_le_div_of_nonneg_right (hxm_fac.trans
        (mul_le_mul_of_nonneg_left hxm_ge (by positivity))) (by positivity)).trans_eq ?_)
      rw [← Real.rpow_natCast x m, mul_div_assoc, ← Real.rpow_sub (by linarith),
        show (m : ℝ) - β - (m : ℝ) = -β by ring, ← hs_eq]
    have hexp_cout : Real.exp (-(((c_out * s : ℝ≥0) : ℝ) ^ (1 / α))) ≤ ((s : ℝ) / 2) * u_r := by
      rw [show ((c_out * s : ℝ≥0) : ℝ) ^ (1 / α) = (k₀ + 1) * x by
        change ((k₀ + 1) ^ (-β) * (s : ℝ)) ^ (1 / α) = (k₀ + 1) * x
        rw [show -β = 1 * α by dsimp only [β]; ring, rpow_conj_scale (by linarith) hα.ne hs_r.le,
          Real.rpow_one, show 1 / α = -1 / β by dsimp only [β]; ring],
        show -((k₀ + 1) * x) = -(k₀ * x) + (-x) by ring, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left hexp_x (Real.exp_pos _).le).trans_eq
        (by dsimp only [u_r]; rw [show 1 - k₀ * x = 1 + -(k₀ * x) by ring, Real.exp_add]; ring)
    have hZu : A₀ u = ENNReal.ofReal (((s : ℝ) / 2) * u_r) := by
      rw [hA₀_eq u (NNReal.coe_lt_coe.1 (hu_lt_min.trans_le (min_le_left _ _))),
        zygmundProfile_of_pos _ _ (show 0 < u from Real.exp_pos _)]
      refine congrArg ENNReal.ofReal ?_; change u_r ^ (1 : ℝ) * (1 - Real.log u_r) ^ (α * 1) = _
      rw [Real.rpow_one, mul_one, show 1 - Real.log u_r = k₀ * x by
        dsimp only [u_r]; rw [Real.log_exp]; ring, show α = -β by dsimp only [β]; ring,
        Real.mul_rpow hk₀.le (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul hs_r.le, show (1 / β) * (-β) = -1 by field_simp [hβ.ne'],
        show (-1 / β) * (-β) = 1 by field_simp [hβ.ne'], Real.rpow_neg_one, Real.rpow_one]; ring
    refine (expZygmundProfile_neg_of_pos α (mul_pos hc_out hs_pos) ▸
      ENNReal.ofReal_le_ofReal hexp_cout).trans (le_youngComplement_of_add_le (u := u) hA₀_fin ?_)
    rw [hZu, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by change _ ≤ u_r * (s : ℝ); linarith)
  · rw [youngComplement_eq_iSup_lt hA₀ hδA hr_cut_le (by exact_mod_cast hs_cut.le)]
    refine iSup₂_le fun t ht_lt ↦ ?_; rcases eq_or_ne t 0 with rfl | ht0; · simp
    have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
    have ht_lt_min : (t : ℝ) < min (δ₁ : ℝ) (Real.exp (-1)) :=
      (NNReal.coe_lt_coe.2 ht_lt).trans hδA_lt
    rw [hA₀_eq t (NNReal.coe_lt_coe.1 (ht_lt_min.trans_le (min_le_left _ _))),
      zygmundProfile_of_pos _ _ ht_pos, expZygmundProfile_neg_of_pos α (mul_pos hC_out hs_pos),
      show ((C_out * s : ℝ≥0) : ℝ) ^ (1 / α) = x / 2 by
        change (2 ^ β * (s : ℝ)) ^ (1 / α) = x / 2
        rw [show β = (-1) * α by dsimp only [β]; ring, rpow_conj_scale zero_lt_two hα.ne hs_r.le,
          Real.rpow_neg_one, show 1 / α = -1 / β by dsimp only [β]; ring]; dsimp only [x]; ring]
    by_cases ht_ge : Real.exp (1 - x) ≤ (t : ℝ)
    · have hL_pos : 0 < 1 - Real.log (t : ℝ) := by
        linarith [Real.log_neg (NNReal.coe_pos.2 ht_pos)
          ((ht_lt_min.trans_le (min_le_right _ _)).trans hδZ_lt_one)]
      have hlog_ge : 1 - x ≤ Real.log (t : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ht_ge
      refine le_trans (tsub_eq_zero_of_le ?_).le zero_le
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_one]; refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg t)
      change (s : ℝ) ≤ (1 - Real.log (t : ℝ)) ^ (α * 1)
      rw [mul_one, show α = -β by dsimp only [β]; ring, hs_eq]
      exact Real.rpow_le_rpow_of_nonpos hL_pos (by linarith) (neg_nonpos.2 hβ.le)
    · push Not at ht_ge; refine tsub_le_self.trans ?_
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ht_ge.le hs_r.le).trans ?_)
      rw [hs_eq]; exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))).trans
        (Real.exp_le_exp.2 (by linarith))

/-- At `p = 1` and `α = 0`, `A ~ zygmundProfile 1 0` implies `youngComplement A ~ 0`. -/
theorem youngComplement_zygmundProfile_of_eq_one_zero_sim_zero
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile 1 0)) :
    NearZeroSim (MeasureTheory.youngComplement A) 0 :=
  ((zygmundProfile_one_zero ▸ hsim).youngComplement hA
    (isYoungFunction_powerYoung le_rfl)).trans (youngComplement_powerYoung_one ▸
    nearZeroSim_zero_iff.2 ⟨1, zero_lt_one, fun _ ht ↦ by simp [ht.le]⟩)

private lemma not_nearZeroSim_of_sim_zero_of_pos {F G : ℝ≥0 → ℝ≥0∞}
    (hF : NearZeroSim F 0) (hG : ∀ t : ℝ≥0, 0 < t → 0 < G t) : ¬ NearZeroSim F G := by
  intro hFG; obtain ⟨δ₀, hδ₀, hF0⟩ := nearZeroSim_zero_iff.1 hF
  obtain ⟨_, C, δ₁, _, hC, hδ₁, hbound⟩ := nearZeroSim_iff.1 hFG
  let s : ℝ≥0 := min (δ₁ / 2) (δ₀ / (2 * C))
  have hCs_lt : C * s < δ₀ := ((mul_le_mul_of_nonneg_left (min_le_right _ _)
    (zero_le (a := C))).trans_eq (by field_simp [hC.ne'])).trans_lt (half_lt_self hδ₀)
  exact (hG s (lt_min (half_pos hδ₁) (div_pos hδ₀ (mul_pos two_pos hC)))).not_ge
    ((hbound s ((min_le_left _ _).trans_lt (half_lt_self hδ₁))).2.trans_eq (hF0 (C * s) hCs_lt))

/-- If `A ~ zygmundProfile 1 0`, then `youngComplement A` is not near-zero equivalent to
`exp(-t^{1/0}) = e⁻¹` (totalized zero exponent at `α = 0`). -/
theorem not_nearZeroSim_youngComplement_zygmundProfile_one_zero_exp
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile 1 0)) :
    ¬ NearZeroSim (MeasureTheory.youngComplement A) (fun t : ℝ≥0 ↦ if t = 0 then 0 else
      ENNReal.ofReal (Real.exp (-((t : ℝ) ^ (1 / (0 : ℝ)))))) :=
  not_nearZeroSim_of_sim_zero_of_pos (youngComplement_zygmundProfile_of_eq_one_zero_sim_zero hA
    hsim) fun _ ht ↦ by simp [pos_iff_ne_zero.1 ht, Real.exp_pos]

/-- If `A ~ zygmundProfile 1 0`, then `youngComplement A` is not near-zero equivalent to
`expZygmundProfile (-0)`. -/
theorem not_nearZeroSim_youngComplement_zygmundProfile_one_zero_expZygmund
    {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) (hsim : NearZeroSim A (zygmundProfile 1 0)) :
    ¬ NearZeroSim (MeasureTheory.youngComplement A) (expZygmundProfile (-0)) :=
  not_nearZeroSim_of_sim_zero_of_pos (youngComplement_zygmundProfile_of_eq_one_zero_sim_zero hA
    hsim) fun _ ht ↦ by simp [pos_iff_ne_zero.1 ht, Real.exp_pos]

/-! ### Exponential-Zygmund example and zero-neighborhood criteria -/

/-- For every `α > 0`, there exists a finite-valued Young function `A` matching
`expZygmundProfile α` (`exp(-t^{-1/α})`) on a neighborhood `[0, δ)` of `0`. -/
theorem exists_isYoungFunction_expZygmundProfile {α : ℝ} (hα : 0 < α) :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ (∀ t : ℝ≥0, A t < ∞) ∧
      (∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ≥0, t < δ → A t = expZygmundProfile α t) ∧
      NearZeroSim A (expZygmundProfile α) := by
  let γ := 1 / α; have hγ : 0 < γ := one_div_pos.2 hα
  have hratio : 0 < γ / (γ + 1) := by positivity
  let δ₀ := (γ / (γ + 1)) ^ α; let δ := δ₀ / 2; have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos hratio α
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ (-γ)))
  let m : ℝ → ℝ := fun t ↦ γ * t ^ (-γ - 1) * Real.exp (-(t ^ (-γ)))
  have hderiv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt g (m x) x := fun x hx ↦
    (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := -γ)).neg).exp).congr_deriv (by
      dsimp only [m]; simp only [Pi.neg_apply]; rw [show (-γ - 1 : ℝ) = -1 - γ by ring]; ring)
  have hm_deriv : ∀ x ∈ Ioo 0 δ₀, HasDerivAt m
      (γ * x ^ (-γ - 2) * Real.exp (-(x ^ (-γ))) * (γ * x ^ (-γ) - (γ + 1))) x := fun x hx ↦ by
    refine (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := -γ - 1)).const_mul γ).mul
      ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := -γ)).neg).exp).congr_deriv ?_
    simp only [Pi.neg_apply]; rw [show (-γ - 1 - 1 : ℝ) = -γ - 2 by ring]
    have hpow2 : x ^ (-γ - 1) * x ^ (-γ - 1) = x ^ (-γ - 2) * x ^ (-γ) := by
      rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]; ring_nf
    linear_combination γ * γ * Real.exp (-(x ^ (-γ))) * hpow2
  have hm_mono := monotoneOn_Ioo_of_hasDerivAt_nonneg hm_deriv fun x hx ↦ by
    have hx_pow : x ^ γ < γ / (γ + 1) := by
      simpa [δ₀, ← Real.rpow_mul hratio.le, show α * γ = 1 from mul_one_div_cancel hα.ne'] using
        Real.rpow_lt_rpow hx.1.le hx.2 hγ
    have hx_neg : (γ + 1) / γ < x ^ (-γ) := by
      rw [Real.rpow_neg hx.1.le, ← inv_div]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx.1 γ) hx_pow
    exact mul_nonneg (mul_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hx.1.le _))
      (Real.exp_pos _).le) (by linarith [((div_lt_iff₀ hγ).1 hx_neg).trans_eq (mul_comm _ _)])
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa [Real.zero_rpow hγ.ne'] using
      ((Real.continuous_rpow_const hγ.le).tendsto 0).mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Filter.eventually_of_mem
    self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      dsimp only [g]; rw [Real.exp_neg]; exact (inv_anti₀ (Real.rpow_pos_of_pos ht _)
        (by linarith [Real.add_one_le_exp (t ^ (-γ))])).trans_eq
        (by rw [Real.rpow_neg ht.le, inv_inv]))
  obtain ⟨hA, hfin, hmatch⟩ := isYoungFunction_tangentExt (half_pos hδ₀) (half_lt_self hδ₀)
    hg_tend hderiv hm_mono fun x hx ↦
      mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hx.1 _)) (Real.exp_pos _)
  dsimp only at hmatch; let δ_nn : ℝ≥0 := ⟨δ, (half_pos hδ₀).le⟩
  have hmatch_z : ∀ t < δ_nn,
      ENNReal.ofReal (tangentExtFn g m δ (t : ℝ)) = expZygmundProfile α t := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0; · simp [tangentExtFn]
    dsimp only [δ]; rw [hmatch t (pos_iff_ne_zero.2 ht0) ht.le,
      expZygmundProfile_of_pos _ (pos_iff_ne_zero.2 ht0),
      show -((t : ℝ) ^ (-1 / α)) = -((t : ℝ) ^ (-γ)) by dsimp only [γ]; ring_nf]
  exact ⟨_, hA, hfin, ⟨δ_nn, half_pos hδ₀, hmatch_z⟩,
    nearZeroSim_of_eq_lt (δ := δ_nn) (half_pos hδ₀) hmatch_z⟩

/-- `NearZeroSim A 0 ↔ 0 < youngZeroSup A` for any Young function `A`. -/
theorem nearZeroSim_zero_iff_youngZeroSup_pos {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    NearZeroSim A 0 ↔ 0 < youngZeroSup A := by
  rw [nearZeroSim_zero_iff]; refine ⟨fun ⟨δ, hδ, h0⟩ ↦ ?_, fun ht0 ↦ ⟨youngZeroSup A, ht0,
    fun _ ht ↦ nonpos_iff_eq_zero.1 ((hA.monotone ht.le).trans_eq (apply_youngZeroSup hA))⟩⟩
  by_contra! hle; exact (lt_apply_of_youngRightInv_lt hA 0 (by
    rw [youngRightInv_eq_youngInv hA, ← youngZeroSup_eq_youngInv_zero hA,
      nonpos_iff_eq_zero.1 hle]; exact half_pos hδ)).ne' (h0 (δ / 2) (half_lt_self hδ))

/-- Existence of a Young function `A` with `NearZeroSim A 0` (giving `ℓ^A = ℓ^∞`). -/
theorem exists_isYoungFunction_nearZeroSim_zero :
    ∃ A : ℝ≥0 → ℝ≥0∞, IsYoungFunction A ∧ 0 < youngZeroSup A ∧ NearZeroSim A 0 :=
  have hsim : NearZeroSim barrierYoung 0 :=
    nearZeroSim_zero_iff.2 ⟨1, zero_lt_one, fun _ ht ↦ by simp [ht.le]⟩
  ⟨barrierYoung, isYoungFunction_barrierYoung,
    (nearZeroSim_zero_iff_youngZeroSup_pos isYoungFunction_barrierYoung).1 hsim, hsim⟩

end Papers.arxiv_2609_17143
