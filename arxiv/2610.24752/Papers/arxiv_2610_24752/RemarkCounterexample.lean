module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import PaperLib.Analysis.MetricMeasure.AnnularDecay
public import PaperLib.Analysis.MetricMeasure.ReverseDoubling

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected Non-Length Counterexample (`Remark 4.2`, `arXiv:2610.24752`)

Formalizes the counterexample asserted in `Remark 4.2` (`main.tex:1674-1678`) of `arxiv-2610.24752`
showing that the `Lemma 4.1` ball-in-intersection assumption can fail on a connected, unbounded,
doubling, reverse-doubling, open-positive, boundedly finite metric measure space that is not a
length space:

* `Papers.arxiv_2610_24752.remark_4_2_connected_counterexample` constructs a 1-Lipschitz planar
  curve `X = Set.range hairpinCurve` equipped with the pushforward `1`-dimensional Lebesgue measure
  `μ = volume.map γ` (`IsDoublingMeasureWith 64 μ`, `IsReverseDoublingMeasureWith (32 / 33) μ`,
  `ConnectedSpace X`, `ediam univ = ⊤`), together with basepoint `O = γ 0` and radius `r = 1`, on
  which the `Lemma 4.1` ball-in-intersection condition fails for every `λ > 1`, `λ' > 1`, and
  measurable `E ⊆ ball O (r + λ * ε * r) \ ball O (r + ε * r)` of relative measure `c ∈ (1/2, 1]`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section RemarkConnectedCounterexample

private noncomputable def hairpin7 (t : ℝ) : ℝ × ℝ := (2, t - 12)
private noncomputable def hairpin6 (t : ℝ) : ℝ × ℝ := if t ≤ 12 then (t - 10, 0) else hairpin7 t
private noncomputable def hairpin5 (t : ℝ) : ℝ × ℝ := if t ≤ 11 then (12 - t, 0) else hairpin6 t
private noncomputable def hairpin4 (t : ℝ) : ℝ × ℝ := if t ≤ 10 then (2, 10 - t) else hairpin5 t
private noncomputable def hairpin3 (t : ℝ) : ℝ × ℝ := if t ≤ 8 then (t - 6, 2) else hairpin4 t
private noncomputable def hairpin2 (t : ℝ) : ℝ × ℝ := if t ≤ 4 then (-2, t - 2) else hairpin3 t
private noncomputable def hairpin1 (t : ℝ) : ℝ × ℝ := if t ≤ 2 then (-t, 0) else hairpin2 t
private noncomputable def hairpinCurve (t : ℝ) : ℝ × ℝ := if t ≤ 0 then (t, 0) else hairpin1 t

private lemma lipschitzWith_ite_le {α : Type*} [PseudoMetricSpace α] (a : ℝ) {f g : ℝ → α}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (heq : f a = g a) :
    LipschitzWith 1 fun t ↦ if t ≤ a then f t else g t := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul]
  have hfx : ∀ s t, dist (f s) (f t) ≤ |s - t| := fun s t ↦ by
    simpa [Real.dist_eq] using hf.dist_le_mul s t
  have hgx : ∀ s t, dist (g s) (g t) ≤ |s - t| := fun s t ↦ by
    simpa [Real.dist_eq] using hg.dist_le_mul s t
  rw [Real.dist_eq]
  by_cases hx : x ≤ a <;> by_cases hy : y ≤ a
  · simp only [hx, hy, ↓reduceIte]; exact hfx x y
  · simp only [hx, hy, ↓reduceIte]
    have hlt : x ≤ y := hx.trans (le_of_not_ge hy)
    calc dist (f x) (g y) ≤ dist (f x) (g a) + dist (g a) (g y) := dist_triangle _ _ _
      _ ≤ |x - a| + |a - y| := add_le_add (heq ▸ hfx x a) (hgx a y)
      _ = |x - y| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hx),
            abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hy)),
            abs_of_nonpos (sub_nonpos.mpr hlt)]; ring
  · simp only [hx, hy, ↓reduceIte]
    have hlt : y ≤ x := hy.trans (le_of_not_ge hx)
    calc dist (g x) (f y) ≤ dist (g x) (f a) + dist (f a) (f y) := dist_triangle _ _ _
      _ ≤ |x - a| + |a - y| := add_le_add (heq ▸ hgx x a) (hfx a y)
      _ = |x - y| := by
          rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx)),
            abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hlt)]; ring
  · simp only [hx, hy, ↓reduceIte]; exact hgx x y

private lemma lipschitzWith_prod_fst_add (c d : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ (t + c, d)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s t; simp [Prod.dist_eq, Real.dist_eq]

private lemma lipschitzWith_prod_fst_sub (c d : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ (c - t, d)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s t
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
    show c - s - (c - t) = -(s - t) by ring, abs_neg]
  exact max_le le_rfl (abs_nonneg _)

private lemma lipschitzWith_prod_snd_add (c d : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ (c, t + d)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s t; simp [Prod.dist_eq, Real.dist_eq]

private lemma lipschitzWith_prod_snd_sub (c d : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ (c, d - t)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s t
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
    show d - s - (d - t) = -(s - t) by ring, abs_neg]
  exact max_le (abs_nonneg _) le_rfl

private lemma lipschitzWith_hairpinCurve : LipschitzWith 1 hairpinCurve := by
  have h7 : LipschitzWith 1 hairpin7 := by
    rw [show hairpin7 = fun t ↦ (2, t + (-12)) from
      funext fun t ↦ by simp [hairpin7, sub_eq_add_neg]]
    exact lipschitzWith_prod_snd_add 2 (-12)
  have h6 : LipschitzWith 1 hairpin6 := by
    refine lipschitzWith_ite_le 12 ?_ h7 (by norm_num [hairpin7])
    simpa only [sub_eq_add_neg] using lipschitzWith_prod_fst_add (-10) 0
  have h5 : LipschitzWith 1 hairpin5 :=
    lipschitzWith_ite_le 11 (lipschitzWith_prod_fst_sub 12 0) h6 (by simp [hairpin6]; norm_num)
  have h4 : LipschitzWith 1 hairpin4 :=
    lipschitzWith_ite_le 10 (lipschitzWith_prod_snd_sub 2 10) h5 (by simp [hairpin5]; norm_num)
  have h3 : LipschitzWith 1 hairpin3 := by
    refine lipschitzWith_ite_le 8 ?_ h4 (by simp [hairpin4]; norm_num)
    simpa only [sub_eq_add_neg] using lipschitzWith_prod_fst_add (-6) 2
  have h2 : LipschitzWith 1 hairpin2 := by
    refine lipschitzWith_ite_le 4 ?_ h3 (by simp [hairpin3]; norm_num)
    simpa only [sub_eq_add_neg] using lipschitzWith_prod_snd_add (-2) (-2)
  have h1 : LipschitzWith 1 hairpin1 := by
    refine lipschitzWith_ite_le 2 ?_ h2 (by simp [hairpin2]; norm_num)
    simpa only [zero_sub] using lipschitzWith_prod_fst_sub 0 0
  exact lipschitzWith_ite_le 0 (by simpa only [add_zero] using lipschitzWith_prod_fst_add 0 0)
    h1 (by simp [hairpin1])

private lemma hairpinCurve_pieces {t : ℝ} :
    (t ≤ 0 → hairpinCurve t = (t, 0)) ∧
    (0 < t → t ≤ 2 → hairpinCurve t = (-t, 0)) ∧
    (2 < t → t ≤ 4 → hairpinCurve t = (-2, t - 2)) ∧
    (4 < t → t ≤ 8 → hairpinCurve t = (t - 6, 2)) ∧
    (8 < t → t ≤ 10 → hairpinCurve t = (2, 10 - t)) ∧
    (10 < t → t ≤ 11 → hairpinCurve t = (12 - t, 0)) ∧
    (11 < t → t ≤ 12 → hairpinCurve t = (t - 10, 0)) ∧
    (12 < t → hairpinCurve t = (2, t - 12)) := by
  refine ⟨fun h ↦ by simp [hairpinCurve, h], fun h0 h2 ↦ ?_, fun h2 h4 ↦ ?_,
    fun h4 h8 ↦ ?_, fun h8 h10 ↦ ?_, fun h10 h11 ↦ ?_, fun h11 h12 ↦ ?_, fun h12 ↦ ?_⟩
  · have hn0 : ¬ t ≤ 0 := by linarith
    simp [hairpinCurve, hairpin1, hn0, h2]
  · have hn0 : ¬ t ≤ 0 := by linarith
    have hn2 : ¬ t ≤ 2 := by linarith
    simp [hairpinCurve, hairpin1, hairpin2, hn0, hn2, h4]
  · have hn0 : ¬ t ≤ 0 := by linarith
    have hn2 : ¬ t ≤ 2 := by linarith
    have hn4 : ¬ t ≤ 4 := by linarith
    simp [hairpinCurve, hairpin1, hairpin2, hairpin3, hn0, hn2, hn4, h8]
  · have hn0 : ¬ t ≤ 0 := by linarith
    have hn2 : ¬ t ≤ 2 := by linarith
    have hn4 : ¬ t ≤ 4 := by linarith
    have hn8 : ¬ t ≤ 8 := by linarith
    simp [hairpinCurve, hairpin1, hairpin2, hairpin3, hairpin4, hn0, hn2, hn4, hn8, h10]
  · have hn0 : ¬ t ≤ 0 := by linarith
    have hn2 : ¬ t ≤ 2 := by linarith
    have hn4 : ¬ t ≤ 4 := by linarith
    have hn8 : ¬ t ≤ 8 := by linarith
    have hn10 : ¬ t ≤ 10 := by linarith
    simp [hairpinCurve, hairpin1, hairpin2, hairpin3, hairpin4, hairpin5,
      hn0, hn2, hn4, hn8, hn10, h11]
  · have hn0 : ¬ t ≤ 0 := by linarith
    have hn2 : ¬ t ≤ 2 := by linarith
    have hn4 : ¬ t ≤ 4 := by linarith
    have hn8 : ¬ t ≤ 8 := by linarith
    have hn10 : ¬ t ≤ 10 := by linarith
    have hn11 : ¬ t ≤ 11 := by linarith
    simp [hairpinCurve, hairpin1, hairpin2, hairpin3, hairpin4, hairpin5, hairpin6,
      hn0, hn2, hn4, hn8, hn10, hn11, h12]
  · have hn0 : ¬ t ≤ 0 := by linarith
    have hn2 : ¬ t ≤ 2 := by linarith
    have hn4 : ¬ t ≤ 4 := by linarith
    have hn8 : ¬ t ≤ 8 := by linarith
    have hn10 : ¬ t ≤ 10 := by linarith
    have hn11 : ¬ t ≤ 11 := by linarith
    have hn12 : ¬ t ≤ 12 := by linarith
    simp [hairpinCurve, hairpin1, hairpin2, hairpin3, hairpin4, hairpin5, hairpin6, hairpin7,
      hn0, hn2, hn4, hn8, hn10, hn11, hn12]

private lemma volume_inter_hairpin_preimage_le {S : Set ℝ} {x : ℝ × ℝ} {r : ℝ}
    (hiso : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ dist (hairpinCurve s) (hairpinCurve t)) :
    volume (S ∩ hairpinCurve ⁻¹' ball x r) ≤ ENNReal.ofReal (4 * r) := by
  by_cases hne : (S ∩ hairpinCurve ⁻¹' ball x r).Nonempty
  · obtain ⟨t₀, ht₀S, ht₀B⟩ := hne
    have hsub : S ∩ hairpinCurve ⁻¹' ball x r ⊆ Ioo (t₀ - 2 * r) (t₀ + 2 * r) :=
      fun t ⟨htS, htB⟩ ↦ by
        have hlt : |t - t₀| < 2 * r :=
          (hiso t htS t₀ ht₀S).trans_lt
            ((dist_triangle (hairpinCurve t) x (hairpinCurve t₀)).trans_lt
              (by rw [dist_comm x]; linarith [mem_ball.mp htB, mem_ball.mp ht₀B]))
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_Ioo, show (t₀ + 2 * r) - (t₀ - 2 * r) = 4 * r by ring]
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma volume_preimage_hairpin_ball_le (x : ℝ × ℝ) (r : ℝ) :
    (volume : Measure ℝ) (hairpinCurve ⁻¹' ball x r) ≤ ENNReal.ofReal (32 * r) := by
  let S0 : Set ℝ := Iic 0
  let S1 : Set ℝ := Ioc 0 2
  let S2 : Set ℝ := Ioc 2 4
  let S3 : Set ℝ := Ioc 4 8
  let S4 : Set ℝ := Ioc 8 10
  let S5 : Set ℝ := Ioc 10 11
  let S6 : Set ℝ := Ioc 11 12
  let S7 : Set ℝ := Ioi 12
  let T : Set ℝ := hairpinCurve ⁻¹' ball x r
  have hcov : T ⊆ ((S0 ∩ T) ∪ (S1 ∩ T)) ∪ ((S2 ∩ T) ∪ (S3 ∩ T)) ∪
      (((S4 ∩ T) ∪ (S5 ∩ T)) ∪ ((S6 ∩ T) ∪ (S7 ∩ T))) := by
    intro t ht
    by_cases h0 : t ≤ 0; · exact Or.inl (Or.inl (Or.inl ⟨h0, ht⟩))
    by_cases h2 : t ≤ 2; · exact Or.inl (Or.inl (Or.inr ⟨⟨not_le.mp h0, h2⟩, ht⟩))
    by_cases h4 : t ≤ 4; · exact Or.inl (Or.inr (Or.inl ⟨⟨not_le.mp h2, h4⟩, ht⟩))
    by_cases h8 : t ≤ 8; · exact Or.inl (Or.inr (Or.inr ⟨⟨not_le.mp h4, h8⟩, ht⟩))
    by_cases h10 : t ≤ 10; · exact Or.inr (Or.inl (Or.inl ⟨⟨not_le.mp h8, h10⟩, ht⟩))
    by_cases h11 : t ≤ 11; · exact Or.inr (Or.inl (Or.inr ⟨⟨not_le.mp h10, h11⟩, ht⟩))
    by_cases h12 : t ≤ 12; · exact Or.inr (Or.inr (Or.inl ⟨⟨not_le.mp h11, h12⟩, ht⟩))
    exact Or.inr (Or.inr (Or.inr ⟨not_le.mp h12, ht⟩))
  have hb0 : volume (S0 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).1 hs, (hairpinCurve_pieces (t := t)).1 ht]
      simp only [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hb1 : volume (S1 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).2.1 hs.1 hs.2,
        (hairpinCurve_pieces (t := t)).2.1 ht.1 ht.2]
      simp only [Prod.dist_eq, Real.dist_eq, show -s - -t = -(s - t) by ring, abs_neg]
      exact le_max_left _ _
  have hb2 : volume (S2 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).2.2.1 hs.1 hs.2,
        (hairpinCurve_pieces (t := t)).2.2.1 ht.1 ht.2]
      simp only [Prod.dist_eq, Real.dist_eq, show s - 2 - (t - 2) = s - t by ring]
      exact le_max_right _ _
  have hb3 : volume (S3 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).2.2.2.1 hs.1 hs.2,
        (hairpinCurve_pieces (t := t)).2.2.2.1 ht.1 ht.2]
      simp only [Prod.dist_eq, Real.dist_eq, show s - 6 - (t - 6) = s - t by ring]
      exact le_max_left _ _
  have hb4 : volume (S4 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).2.2.2.2.1 hs.1 hs.2,
        (hairpinCurve_pieces (t := t)).2.2.2.2.1 ht.1 ht.2]
      simp only [Prod.dist_eq, Real.dist_eq, show 10 - s - (10 - t) = -(s - t) by ring, abs_neg]
      exact le_max_right _ _
  have hb5 : volume (S5 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).2.2.2.2.2.1 hs.1 hs.2,
        (hairpinCurve_pieces (t := t)).2.2.2.2.2.1 ht.1 ht.2]
      simp only [Prod.dist_eq, Real.dist_eq, show 12 - s - (12 - t) = -(s - t) by ring, abs_neg]
      exact le_max_left _ _
  have hb6 : volume (S6 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).2.2.2.2.2.2.1 hs.1 hs.2,
        (hairpinCurve_pieces (t := t)).2.2.2.2.2.2.1 ht.1 ht.2]
      simp only [Prod.dist_eq, Real.dist_eq, show s - 10 - (t - 10) = s - t by ring]
      exact le_max_left _ _
  have hb7 : volume (S7 ∩ T) ≤ ENNReal.ofReal (4 * r) :=
    volume_inter_hairpin_preimage_le fun s hs t ht ↦ by
      rw [(hairpinCurve_pieces (t := s)).2.2.2.2.2.2.2 hs,
        (hairpinCurve_pieces (t := t)).2.2.2.2.2.2.2 ht]
      simp only [Prod.dist_eq, Real.dist_eq, show s - 12 - (t - 12) = s - t by ring]
      exact le_max_right _ _
  have h01 : volume ((S0 ∩ T) ∪ (S1 ∩ T)) ≤ ENNReal.ofReal (4 * r) + ENNReal.ofReal (4 * r) :=
    (measure_union_le _ _).trans (add_le_add hb0 hb1)
  have h23 : volume ((S2 ∩ T) ∪ (S3 ∩ T)) ≤ ENNReal.ofReal (4 * r) + ENNReal.ofReal (4 * r) :=
    (measure_union_le _ _).trans (add_le_add hb2 hb3)
  have h45 : volume ((S4 ∩ T) ∪ (S5 ∩ T)) ≤ ENNReal.ofReal (4 * r) + ENNReal.ofReal (4 * r) :=
    (measure_union_le _ _).trans (add_le_add hb4 hb5)
  have h67 : volume ((S6 ∩ T) ∪ (S7 ∩ T)) ≤ ENNReal.ofReal (4 * r) + ENNReal.ofReal (4 * r) :=
    (measure_union_le _ _).trans (add_le_add hb6 hb7)
  have h03 : volume (((S0 ∩ T) ∪ (S1 ∩ T)) ∪ ((S2 ∩ T) ∪ (S3 ∩ T))) ≤
      4 * ENNReal.ofReal (4 * r) :=
    ((measure_union_le _ _).trans (add_le_add h01 h23)).trans_eq (by ring)
  have h47 : volume (((S4 ∩ T) ∪ (S5 ∩ T)) ∪ ((S6 ∩ T) ∪ (S7 ∩ T))) ≤
      4 * ENNReal.ofReal (4 * r) :=
    ((measure_union_le _ _).trans (add_le_add h45 h67)).trans_eq (by ring)
  have hsum : volume T ≤ 8 * ENNReal.ofReal (4 * r) :=
    (measure_mono hcov).trans (((measure_union_le _ _).trans (add_le_add h03 h47)).trans_eq
      (by ring))
  refine hsum.trans_eq ?_
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **Connected Non-Length Counterexample** (`Remark 4.2`, `main.tex:1677`): there exists a
connected, unbounded, doubling, reverse-doubling, open-positive, boundedly finite metric measure
space `(X, d, μ)` (`MetricSpace X`, `ConnectedSpace X`, `IsDoublingMeasureWith 64 μ`,
`IsReverseDoublingMeasureWith (32 / 33) μ`) with basepoint `O : X` and `r = 1` (`4 * r < diam X`)
on which the `Lemma 4.1` / `Remark 4.2` ball-in-intersection assumption fails for every `λ > 1`,
every `λ' > 1`, and every measurable `E ⊆ ball O (r + λ * ε * r) \ ball O (r + ε * r)` of
relative measure `c ∈ (1 / 2, 1]` (in particular for the full shell `E = shell`). -/
theorem remark_4_2_connected_counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : OpensMeasurableSpace X)
      (_ : ConnectedSpace X) (μ : Measure X) (_ : IsFiniteMeasureOnBounded μ)
      (_ : μ.IsOpenPosMeasure),
      IsDoublingMeasureWith 64 μ ∧
      IsReverseDoublingMeasureWith (32 / 33 : ℝ≥0) μ ∧
      ediam (univ : Set X) = ⊤ ∧
      ∃ (O : X) (r : ℝ), 0 < r ∧ ENNReal.ofReal (4 * r) < ediam (univ : Set X) ∧
        ∀ {lam lam' c : ℝ}, 1 < lam → 1 < lam' → 1 / 2 < c → c ≤ 1 →
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ lam * ε < 1 ∧
            (∃ x ∈ ball O (r + lam * ε * r) \ ball O (r + ε * r),
              ∀ x' : X, ¬ (ball x' (ε * r / 2) ⊆ ball x (lam' * ε * r) ∩ ball O r)) ∧
            (∀ E : Set X, MeasurableSet E →
              E ⊆ ball O (r + lam * ε * r) \ ball O (r + ε * r) →
              ENNReal.ofReal c * μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) ≤ μ E →
              ¬ ∀ x ∈ E, ∃ x' : X,
                ball x' (ε * r / 2) ⊆ ball x (lam' * ε * r) ∩ ball O r) := by
  let X := Set.range hairpinCurve
  let γ : ℝ → X := fun t ↦ ⟨hairpinCurve t, mem_range_self t⟩
  have hγ_lip : LipschitzWith 1 γ := lipschitzWith_hairpinCurve
  have hγ_cont : Continuous γ := hγ_lip.continuous
  have hγ_meas : Measurable γ := hγ_cont.measurable
  have hconn : ConnectedSpace X :=
    Subtype.connectedSpace (isConnected_range lipschitzWith_hairpinCurve.continuous)
  let μ : Measure X := (volume : Measure ℝ).map γ
  have hμ_apply : ∀ {s : Set X}, MeasurableSet s → μ s = volume (γ ⁻¹' s) :=
    fun hs ↦ Measure.map_apply hγ_meas hs
  have hμ_ball_lb : ∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) ≤ μ (ball x R) := by
    intro x R hR
    obtain ⟨t₀, ht₀⟩ := x.2
    have hsub : Ioo (t₀ - R) (t₀ + R) ⊆ γ ⁻¹' ball x R := fun t ht ↦ by
      rw [mem_preimage, mem_ball, show x = γ t₀ from Subtype.ext ht₀.symm]
      have hdist := hγ_lip.dist_le_mul t t₀
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
      exact hdist.trans_lt (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [hμ_apply measurableSet_ball]
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, show (t₀ + R) - (t₀ - R) = 2 * R by ring]
  have hμ_ball_ub : ∀ (x : X) {R : ℝ}, 0 < R → μ (ball x R) ≤ ENNReal.ofReal (32 * R) := by
    intro x R _; rw [hμ_apply measurableSet_ball]; exact volume_preimage_hairpin_ball_le x.1 R
  have hOpenPos : μ.IsOpenPosMeasure := ⟨fun U hU hne ↦ by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
      ((hμ_ball_lb x hR).trans (measure_mono hRU))).ne'⟩
  have hFinBd : IsFiniteMeasureOnBounded μ := isFiniteMeasureOnBounded_iff.mpr fun S hS ↦ by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · simp
    · obtain ⟨R, hR, hSR⟩ := hS.subset_ball_lt 0 x₀
      exact (measure_mono hSR).trans_lt ((hμ_ball_ub x₀ hR).trans_lt ENNReal.ofReal_lt_top)
  have hD : IsDoublingMeasureWith 64 μ := isDoublingMeasureWith_iff.mpr fun x {R} hR ↦ by
    calc μ (closedBall x (2 * R))
      _ ≤ μ (ball x (4 * R)) := measure_mono (closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal (32 * (4 * R)) := hμ_ball_ub x (by positivity)
      _ = ((64 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * R) := by
          rw [show ((64 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ((64 : ℝ≥0) : ℝ≥0∞) * μ (ball x R) := by gcongr; exact hμ_ball_lb x hR
      _ ≤ ((64 : ℝ≥0) : ℝ≥0∞) * μ (closedBall x R) := by gcongr; exact ball_subset_closedBall
  have hhc0 : hairpinCurve 0 = (0, 0) := by simp [hairpinCurve]
  have hdiam : ediam (univ : Set X) = ⊤ := by
    by_contra htop
    set d : ℝ := (ediam (univ : Set X)).toReal
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdist : dist (γ 0) (γ (-(d + 1))) = d + 1 := by
      have h1 : hairpinCurve (-(d + 1)) = (-(d + 1), 0) :=
        (hairpinCurve_pieces (t := -(d + 1))).1 (by linarith)
      simp only [Subtype.dist_eq, γ, hhc0, h1, Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero,
        zero_sub, abs_neg, abs_of_pos (by positivity : 0 < d + 1)]
      exact max_eq_left (by positivity)
    have hle : ENNReal.ofReal (d + 1) ≤ ediam (univ : Set X) := by
      rw [← hdist, ← edist_dist]
      exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
    have hle' := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hle'
    linarith
  have hRD : IsReverseDoublingMeasureWith (32 / 33 : ℝ≥0) μ := by
    refine ⟨by norm_num, by norm_num, fun x {R} hR _ ↦ ?_⟩
    obtain ⟨t₀, ht₀⟩ := x.2
    have h0 : dist x (γ t₀) = 0 := by rw [show x = γ t₀ from Subtype.ext ht₀.symm, dist_self]
    have hex_far : ∃ t₁ : ℝ, 2 * R < dist x (γ t₁) := by
      by_contra! hbd
      have hdiam_le : ediam (univ : Set X) ≤ ENNReal.ofReal (4 * R) :=
        Metric.ediam_le fun y _ z _ ↦ by
          obtain ⟨ty, hty⟩ := y.2; obtain ⟨tz, htz⟩ := z.2
          have hy' : dist y x ≤ 2 * R := by
            rw [dist_comm, show y = γ ty from Subtype.ext hty.symm]; exact hbd ty
          have hz' : dist x z ≤ 2 * R := by
            rw [show z = γ tz from Subtype.ext htz.symm]; exact hbd tz
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal ((dist_triangle y x z).trans (by linarith))
      rw [hdiam] at hdiam_le
      exact (not_le_of_gt ENNReal.ofReal_lt_top) hdiam_le
    obtain ⟨t₁, ht₁⟩ := hex_far
    have hcont_dist : Continuous fun t : ℝ ↦ dist x (γ t) := continuous_const.dist hγ_cont
    obtain ⟨t_star, ht_star⟩ : ∃ t_star : ℝ, dist x (γ t_star) = (3 / 2) * R := by
      rcases le_total t₀ t₁ with hle | hle
      · have hiv := intermediate_value_Icc hle hcont_dist.continuousOn
        obtain ⟨t_star, _, ht_eq⟩ :=
          hiv (show (3 / 2) * R ∈ Icc (dist x (γ t₀)) (dist x (γ t₁)) from
            ⟨by linarith, by linarith⟩)
        exact ⟨t_star, ht_eq⟩
      · have hiv := intermediate_value_Icc' hle hcont_dist.continuousOn
        obtain ⟨t_star, _, ht_eq⟩ :=
          hiv (show (3 / 2) * R ∈ Icc (dist x (γ t₀)) (dist x (γ t₁)) from
            ⟨by linarith, by linarith⟩)
        exact ⟨t_star, ht_eq⟩
    have hshell_sub : Ioo (t_star - R / 2) (t_star + R / 2) ⊆
        γ ⁻¹' (ball x (2 * R) \ ball x R) := fun t ht ↦ by
      have hlip_t : dist (γ t) (γ t_star) < R / 2 := by
        have h1 := hγ_lip.dist_le_mul t t_star
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
        exact h1.trans_lt (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_comm]
        linarith [dist_triangle x (γ t_star) (γ t), dist_comm (γ t) (γ t_star)]
      · rw [mem_ball, dist_comm, not_lt]
        linarith [dist_triangle x (γ t) (γ t_star)]
    have hshell_lb : ENNReal.ofReal R ≤ μ (ball x (2 * R) \ ball x R) := by
      rw [hμ_apply (measurableSet_ball.diff measurableSet_ball)]
      refine le_trans ?_ (measure_mono hshell_sub)
      rw [Real.volume_Ioo, show (t_star + R / 2) - (t_star - R / 2) = R by ring]
    have hsplit : μ (ball x (2 * R)) = μ (ball x R) + μ (ball x (2 * R) \ ball x R) := by
      have hdisj : Disjoint (ball x R) (ball x (2 * R) \ ball x R) := disjoint_sdiff_self_right
      have hunion : ball x R ∪ (ball x (2 * R) \ ball x R) = ball x (2 * R) :=
        Set.union_sdiff_cancel (ball_subset_ball (by linarith))
      conv_lhs => rw [← hunion]
      exact measure_union hdisj (measurableSet_ball.diff measurableSet_ball)
    have hmul33 : (33 : ℝ≥0∞) * μ (ball x R) ≤ (32 : ℝ≥0∞) * μ (ball x (2 * R)) := by
      calc (33 : ℝ≥0∞) * μ (ball x R)
        _ = 32 * μ (ball x R) + μ (ball x R) := by ring
        _ ≤ 32 * μ (ball x R) + ENNReal.ofReal (32 * R) := by
            gcongr; exact hμ_ball_ub x hR
        _ = 32 * μ (ball x R) + 32 * ENNReal.ofReal R := by
            rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ 32 * μ (ball x R) + 32 * μ (ball x (2 * R) \ ball x R) := by gcongr
        _ = 32 * μ (ball x (2 * R)) := by rw [← mul_add, hsplit]
    have hcoe : ((32 / 33 : ℝ≥0) : ℝ≥0∞) = (33 : ℝ≥0∞)⁻¹ * 32 := by
      rw [ENNReal.coe_div (by norm_num), div_eq_mul_inv, mul_comm]; norm_num
    rw [hcoe, mul_assoc]
    have hinv : (33 : ℝ≥0∞)⁻¹ * ((33 : ℝ≥0∞) * μ (ball x R)) ≤
        (33 : ℝ≥0∞)⁻¹ * ((32 : ℝ≥0∞) * μ (ball x (2 * R))) := by gcongr
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hinv
  let O : X := γ 0
  have hO0 : O.1 = (0, 0) := by simp [O, γ, hairpinCurve]
  have hball_one_nonpos : ∀ y ∈ ball O 1, y.1.1 ≤ 0 := fun y hy ↦ by
    have hdist : dist (y.1) (0, 0) < 1 := by simpa [O, hO0, Subtype.dist_eq] using hy
    obtain ⟨t, ht⟩ := y.2
    have h1 : |y.1.1| < 1 ∧ |y.1.2| < 1 := by
      simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdist
    have hy1 : y.1 = hairpinCurve t := ht.symm
    rw [hy1] at h1 ⊢
    by_cases h0 : t ≤ 0; · rw [(hairpinCurve_pieces (t := t)).1 h0]; exact h0
    by_cases h2 : t ≤ 2; · rw [(hairpinCurve_pieces (t := t)).2.1 (not_le.mp h0) h2]; linarith
    by_cases h4 : t ≤ 4
    · rw [(hairpinCurve_pieces (t := t)).2.2.1 (not_le.mp h2) h4] at h1; norm_num at h1
    by_cases h8 : t ≤ 8
    · rw [(hairpinCurve_pieces (t := t)).2.2.2.1 (not_le.mp h4) h8] at h1; norm_num at h1
    by_cases h10 : t ≤ 10
    · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.1 (not_le.mp h8) h10] at h1; norm_num at h1
    by_cases h11 : t ≤ 11
    · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.1 (not_le.mp h10) h11] at h1
      dsimp at h1; linarith [(abs_lt.mp h1.1).2]
    by_cases h12 : t ≤ 12
    · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.2.1 (not_le.mp h11) h12] at h1
      dsimp at h1; linarith [(abs_lt.mp h1.1).2]
    · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.2.2 (not_le.mp h12)] at h1; norm_num at h1
  refine ⟨X, inferInstance, inferInstance, inferInstance, hconn, μ, hFinBd, hOpenPos, hD, hRD,
    hdiam, O, 1, one_pos, by rw [hdiam]; exact ENNReal.ofReal_lt_top, fun {lam lam' c} hlam hlam'
      hc05 _ ↦ ?_⟩
  let ε : ℝ := min (1 / (4 * lam)) (1 / (4 * lam'))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hlam_eps4 : lam * ε ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
      (by field_simp [(zero_lt_one.trans hlam).ne'])
  have hlam'_eps4 : lam' * ε ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [(zero_lt_one.trans hlam').ne'])
  have hlam_eps : lam * ε < 1 := hlam_eps4.trans_lt (by norm_num)
  have hε1 : ε < 1 := by linarith [mul_lt_mul_of_pos_right hlam hε0]
  have hno_wit : ∀ x : X, 1 ≤ x.1.1 →
      ∀ x' : X, ¬ (ball x' (ε * 1 / 2) ⊆ ball x (lam' * ε * 1) ∩ ball O 1) :=
    fun x hx1 x' hsub ↦ by
      have hx'_mem := hsub (mem_ball_self (by positivity : 0 < ε * 1 / 2))
      have hy_nonpos := hball_one_nonpos x' hx'_mem.2
      have hx'_dist : dist x x' < lam' * ε * 1 := by simpa [mem_ball, dist_comm] using hx'_mem.1
      have hxd : 1 ≤ dist x x' := by
        have h1 : |x.1.1 - x'.1.1| ≤ dist x x' := by
          simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
        linarith [(abs_le.mp h1).2,
          show 1 ≤ |x.1.1 - x'.1.1| by rw [abs_of_nonneg (by linarith)]; linarith]
      linarith
  let shell : Set X := ball O (1 + lam * ε * 1) \ ball O (1 + ε * 1)
  have hxt_mem : γ (11 - ε) ∈ shell := by
    have h10 : 10 < 11 - ε := by linarith
    have h11 : 11 - ε ≤ 11 := by linarith
    have hcurve : hairpinCurve (11 - ε) = (1 + ε, 0) := by
      rw [(hairpinCurve_pieces (t := 11 - ε)).2.2.2.2.2.1 h10 h11]; congr 1; ring
    have hdist : dist (γ (11 - ε)) O = 1 + ε := by
      simp only [γ, O, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, hcurve, hhc0, sub_zero,
        abs_zero, abs_of_pos (by linarith : 0 < 1 + ε)]
      exact max_eq_left (by linarith)
    exact ⟨by rw [mem_ball, hdist]; nlinarith, by rw [mem_ball, hdist, not_lt]; linarith⟩
  have hxt_x1 : 1 ≤ (γ (11 - ε)).1.1 := by
    have h10 : 10 < 11 - ε := by linarith
    have h11 : 11 - ε ≤ 11 := by linarith
    simp only [γ, (hairpinCurve_pieces (t := 11 - ε)).2.2.2.2.2.1 h10 h11]; linarith
  refine ⟨ε, hε0, hε1, hlam_eps, ⟨γ (11 - ε), hxt_mem, hno_wit (γ (11 - ε)) hxt_x1⟩,
    fun E hE_meas hE_sub hE_ge hall ↦ ?_⟩
  let A1 : Set ℝ := Ioc (-(1 + lam * ε)) (-(1 + ε))
  let A2 : Set ℝ := Ico (1 + ε) (1 + lam * ε)
  let A3 : Set ℝ := Ioc (11 - lam * ε) (11 - ε)
  let A4 : Set ℝ := Ico (11 + ε) (11 + lam * ε)
  have hpre_eq : γ ⁻¹' shell = A1 ∪ A2 ∪ A3 ∪ A4 := by
    ext t
    simp only [mem_preimage, shell, Set.mem_sdiff, mem_ball, mem_union, A1, A2, A3, A4,
      mem_Ioc, mem_Ico, γ, O, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, hhc0, sub_zero,
      max_lt_iff, not_and_or, not_lt, mul_one]
    constructor
    · rintro ⟨⟨ht1, ht2⟩, hge⟩
      by_cases h0 : t ≤ 0
      · rw [(hairpinCurve_pieces (t := t)).1 h0] at ht1 hge
        simp only [abs_zero] at hge
        have ht1' := abs_lt.mp ht1
        have hge' : 1 + ε ≤ -t := by
          rcases hge with h | h
          · rwa [abs_of_nonpos h0] at h
          · linarith
        exact Or.inl (Or.inl (Or.inl ⟨by linarith [ht1'.1], by linarith⟩))
      by_cases h2 : t ≤ 2
      · rw [(hairpinCurve_pieces (t := t)).2.1 (not_le.mp h0) h2] at ht1 hge
        simp only [abs_neg, abs_zero] at ht1 hge
        have ht1' := abs_lt.mp ht1
        have hge' : 1 + ε ≤ t := by
          rcases hge with h | h
          · rwa [abs_of_pos (not_le.mp h0)] at h
          · linarith
        exact Or.inl (Or.inl (Or.inr ⟨hge', by linarith [ht1'.2]⟩))
      by_cases h4 : t ≤ 4
      · rw [(hairpinCurve_pieces (t := t)).2.2.1 (not_le.mp h2) h4] at ht1
        dsimp only at ht1; norm_num at ht1; linarith
      by_cases h8 : t ≤ 8
      · rw [(hairpinCurve_pieces (t := t)).2.2.2.1 (not_le.mp h4) h8] at ht2
        dsimp only at ht2; norm_num at ht2; linarith
      by_cases h10 : t ≤ 10
      · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.1 (not_le.mp h8) h10] at ht1
        dsimp only at ht1; norm_num at ht1; linarith
      by_cases h11 : t ≤ 11
      · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.1 (not_le.mp h10) h11] at ht1 hge
        simp only [abs_zero] at hge
        have hpos12 : 0 < 12 - t := by linarith
        have ht1' := abs_lt.mp ht1
        have hge' : 1 + ε ≤ 12 - t := by
          rcases hge with h | h
          · rwa [abs_of_pos hpos12] at h
          · linarith
        exact Or.inl (Or.inr ⟨by linarith [ht1'.2], by linarith⟩)
      by_cases h12 : t ≤ 12
      · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.2.1 (not_le.mp h11) h12] at ht1 hge
        simp only [abs_zero] at hge
        have hpos10 : 0 < t - 10 := by linarith [not_le.mp h11]
        have ht1' := abs_lt.mp ht1
        have hge' : 1 + ε ≤ t - 10 := by
          rcases hge with h | h
          · rwa [abs_of_pos hpos10] at h
          · linarith
        exact Or.inr ⟨by linarith, by linarith [ht1'.2]⟩
      · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.2.2 (not_le.mp h12)] at ht1
        dsimp only at ht1; norm_num at ht1; linarith
    · rintro (((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩)
      · rw [(hairpinCurve_pieces (t := t)).1 (by linarith)]; dsimp only
        rw [abs_zero, abs_of_nonpos (by linarith)]
        exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
      · rw [(hairpinCurve_pieces (t := t)).2.1 (by linarith) (by linarith)]; dsimp only
        rw [abs_zero, abs_neg, abs_of_pos (by linarith)]
        exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
      · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.1 (by linarith) (by linarith)]; dsimp only
        rw [abs_zero, abs_of_pos (by linarith)]
        exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
      · rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.2.1 (by linarith) (by linarith)]; dsimp only
        rw [abs_zero, abs_of_pos (by linarith)]
        exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
  have hshell_vol : μ shell = ENNReal.ofReal (4 * (lam - 1) * ε) := by
    rw [hμ_apply (measurableSet_ball.diff measurableSet_ball), hpre_eq]
    have hdisj12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun t h1 h2 ↦ by
      dsimp [A1, A2] at h1 h2; linarith [h1.2, h2.1]
    have hdisj123 : Disjoint (A1 ∪ A2) A3 := Set.disjoint_left.mpr fun t h12 h3 ↦ by
      dsimp [A1, A2, A3] at h12 h3
      rcases h12 with h1 | h2
      · linarith [h1.2, h3.1]
      · linarith [h2.2, h3.1]
    have hdisj1234 : Disjoint (A1 ∪ A2 ∪ A3) A4 := Set.disjoint_left.mpr fun t h123 h4 ↦ by
      dsimp [A1, A2, A3, A4] at h123 h4
      rcases h123 with (h1 | h2) | h3
      · linarith [h1.2, h4.1]
      · linarith [h2.2, h4.1]
      · linarith [h3.2, h4.1]
    rw [measure_union hdisj1234 (by dsimp [A4]; exact measurableSet_Ico),
      measure_union hdisj123 (by dsimp [A3]; exact measurableSet_Ioc),
      measure_union hdisj12 (by dsimp [A2]; exact measurableSet_Ico)]
    have hv1 : volume A1 = ENNReal.ofReal ((lam - 1) * ε) := by
      dsimp [A1]; rw [Real.volume_Ioc]; congr 1; ring
    have hv2 : volume A2 = ENNReal.ofReal ((lam - 1) * ε) := by
      dsimp [A2]; rw [Real.volume_Ico]; congr 1; ring
    have hv3 : volume A3 = ENNReal.ofReal ((lam - 1) * ε) := by
      dsimp [A3]; rw [Real.volume_Ioc]; congr 1; ring
    have hv4 : volume A4 = ENNReal.ofReal ((lam - 1) * ε) := by
      dsimp [A4]; rw [Real.volume_Ico]; congr 1; ring
    rw [hv1, hv2, hv3, hv4, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  let shellLeft : Set X := {x ∈ shell | x.1.1 ≤ 0}
  have hleft_meas : MeasurableSet shellLeft :=
    (measurableSet_ball.diff measurableSet_ball).inter
      ((continuous_fst.comp continuous_subtype_val).measurable measurableSet_Iic)
  have hleft_pre : γ ⁻¹' shellLeft = A1 ∪ A2 := by
    ext t; constructor
    · rintro ⟨ht_sh, ht_le⟩
      have ht_mem := (Set.ext_iff.mp hpre_eq t).mp ht_sh
      rcases ht_mem with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · exact Or.inr h2
      · exfalso
        dsimp [A3] at h3
        have hcur := (hairpinCurve_pieces (t := t)).2.2.2.2.2.1 (by linarith [h3.1])
          (by linarith [h3.2])
        change (hairpinCurve t).1 ≤ 0 at ht_le
        rw [hcur] at ht_le; dsimp only at ht_le; linarith [h3.2]
      · exfalso
        dsimp [A4] at h4
        have hcur := (hairpinCurve_pieces (t := t)).2.2.2.2.2.2.1 (by linarith [h4.1])
          (by linarith [h4.2])
        change (hairpinCurve t).1 ≤ 0 at ht_le
        rw [hcur] at ht_le; dsimp only at ht_le; linarith [h4.1]
    · rintro (h1 | h2)
      · refine ⟨(Set.ext_iff.mp hpre_eq t).mpr (Or.inl (Or.inl (Or.inl h1))), ?_⟩
        dsimp [A1] at h1
        change (hairpinCurve t).1 ≤ 0
        rw [(hairpinCurve_pieces (t := t)).1 (by linarith [h1.2])]; dsimp only; linarith [h1.2]
      · refine ⟨(Set.ext_iff.mp hpre_eq t).mpr (Or.inl (Or.inl (Or.inr h2))), ?_⟩
        dsimp [A2] at h2
        change (hairpinCurve t).1 ≤ 0
        rw [(hairpinCurve_pieces (t := t)).2.1 (by linarith [h2.1]) (by linarith [h2.2])]
        dsimp only; linarith [h2.1]
  have hleft_vol : μ shellLeft = ENNReal.ofReal (2 * (lam - 1) * ε) := by
    rw [hμ_apply hleft_meas, hleft_pre]
    have hdisj12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun t h1 h2 ↦ by
      dsimp [A1, A2] at h1 h2; linarith [h1.2, h2.1]
    rw [measure_union hdisj12 (by dsimp [A2]; exact measurableSet_Ico)]
    have hv1 : volume A1 = ENNReal.ofReal ((lam - 1) * ε) := by
      dsimp [A1]; rw [Real.volume_Ioc]; congr 1; ring
    have hv2 : volume A2 = ENNReal.ofReal ((lam - 1) * ε) := by
      dsimp [A2]; rw [Real.volume_Ico]; congr 1; ring
    rw [hv1, hv2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hex_right : ∃ x ∈ E, 1 ≤ x.1.1 := by
    by_contra! hnot
    have hsub_left : E ⊆ shellLeft := fun x hx ↦ by
      have hx_sh : x ∈ shell := hE_sub hx
      have hx_pre : ∃ t ∈ A1 ∪ A2 ∪ A3 ∪ A4, γ t = x := by
        obtain ⟨t, ht⟩ := x.2
        have hx_eq : γ t = x := Subtype.ext ht
        have ht_mem : t ∈ γ ⁻¹' shell := by rwa [mem_preimage, hx_eq]
        exact ⟨t, (Set.ext_iff.mp hpre_eq t).mp ht_mem, hx_eq⟩
      obtain ⟨t, ht_mem, rfl⟩ := hx_pre
      rcases ht_mem with ((h1 | h2) | h3) | h4
      · refine ⟨hx_sh, ?_⟩
        dsimp [A1] at h1
        change (hairpinCurve t).1 ≤ 0
        rw [(hairpinCurve_pieces (t := t)).1 (by linarith [h1.2])]; dsimp only; linarith [h1.2]
      · refine ⟨hx_sh, ?_⟩
        dsimp [A2] at h2
        change (hairpinCurve t).1 ≤ 0
        rw [(hairpinCurve_pieces (t := t)).2.1 (by linarith [h2.1]) (by linarith [h2.2])]
        dsimp only; linarith [h2.1]
      · exfalso
        have hx1 := hnot (γ t) hx
        dsimp [A3] at h3
        change (hairpinCurve t).1 < 1 at hx1
        rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.1 (by linarith [h3.1])
          (by linarith [h3.2])] at hx1
        dsimp only at hx1; linarith [h3.2]
      · exfalso
        have hx1 := hnot (γ t) hx
        dsimp [A4] at h4
        change (hairpinCurve t).1 < 1 at hx1
        rw [(hairpinCurve_pieces (t := t)).2.2.2.2.2.2.1 (by linarith [h4.1])
          (by linarith [h4.2])] at hx1
        dsimp only at hx1; linarith [h4.1]
    have hle := hE_ge.trans (measure_mono hsub_left)
    rw [hshell_vol, hleft_vol, ← ENNReal.ofReal_mul (by linarith)] at hle
    have hlt_real : 2 * (lam - 1) * ε < c * (4 * (lam - 1) * ε) := by
      have hpos_m : 0 < (lam - 1) * ε := mul_pos (sub_pos.mpr hlam) hε0
      nlinarith
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real)) hle
  obtain ⟨x, hxE, hx1⟩ := hex_right
  obtain ⟨x', hx'⟩ := hall x hxE
  exact hno_wit x hx1 x' hx'

end RemarkConnectedCounterexample

end Papers.arxiv_2610_24752

end
