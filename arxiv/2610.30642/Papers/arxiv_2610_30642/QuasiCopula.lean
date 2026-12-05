module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ansari, "Couplings with prescribed
   maxima: A short proof of the quasi-copula characterization", arXiv:2610.30642,
   https://arxiv.org/abs/2610.30642. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30642.TrackExtension

import PaperLib.Probability.Copula.Multivariate.Calculus

/-!
# Characterization of Multivariate Quasi-Copulas via Copula Track Extension

This module formalizes Section 5, Theorem 4 of Jonathan Ansari, *Couplings
with prescribed maxima: A short proof of the quasi-copula characterization*, `arXiv:2610.30642`.

## Main declarations

* `Papers.arxiv_2610_30642.IsTrackQuasiCopula`: track-agreement characterization `(i)` of a
  quasi-copula, requiring that on every continuous coordinatewise
  nondecreasing track `t ↦ (F₁(t), …, F_d(t))`, `Q` agrees with some `d`-copula `C_T`.
* `Papers.arxiv_2610_30642.IsAnalyticQuasiCopula`: analytic characterization `(ii)` of a
  quasi-copula, requiring uniform one-dimensional marginals, coordinatewise
  monotonicity, and `ℓ¹` `1`-Lipschitz continuity `|Q(u) - Q(v)| ≤ ∑_{i=1}^d |u_i - v_i|`.
* `Papers.arxiv_2610_30642.quasi_copula_characterization`: Theorem 4,
  establishing `IsTrackQuasiCopula Q ↔ IsAnalyticQuasiCopula Q` for `d ≥ 2`.

## Source correspondence

* Section 5, Theorem 4 in `Quasi_Copulas.tex`:
  `Papers.arxiv_2610_30642.IsTrackQuasiCopula`,
  `Papers.arxiv_2610_30642.IsAnalyticQuasiCopula`,
  `Papers.arxiv_2610_30642.quasi_copula_characterization`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_30642

/-- **Track-agreement definition of a `d`-quasi-copula**: for every
continuous, coordinatewise nondecreasing track `t ↦ (F₁(t), …, F_d(t))` connecting `0` to `1`,
there exists a `d`-copula `C_T` agreeing with `Q` along the track. -/
def IsTrackQuasiCopula {d : ℕ} (Q : (Fin d → unitInterval) → unitInterval) : Prop :=
  ∀ {F : Fin d → unitInterval → unitInterval}, IsTrack F →
    ∃ C : MultivariateCopula d, ∀ t : unitInterval, C (fun i ↦ F i t) = Q (fun i ↦ F i t)

/-- Unfolded equivalence for `IsTrackQuasiCopula`. -/
@[simp]
theorem isTrackQuasiCopula_iff {d : ℕ} {Q : (Fin d → unitInterval) → unitInterval} :
    IsTrackQuasiCopula Q ↔
      ∀ {F : Fin d → unitInterval → unitInterval}, IsTrack F →
        ∃ C : MultivariateCopula d, ∀ t : unitInterval, C (fun i ↦ F i t) = Q (fun i ↦ F i t) :=
  Iff.rfl

/-- **Analytic characterization of a `d`-quasi-copula**: `Q : [0, 1]^d →
[0, 1]` has uniform one-dimensional marginals, is coordinatewise nondecreasing, and satisfies the
`ℓ¹` `1`-Lipschitz condition `|Q(u) - Q(v)| ≤ ∑_{i=1}^d |u_i - v_i|`. -/
def IsAnalyticQuasiCopula {d : ℕ} (Q : (Fin d → unitInterval) → unitInterval) : Prop :=
  (∀ (i : Fin d) (t : unitInterval), Q (Function.update 1 i t) = t) ∧
    Monotone Q ∧
    ∀ u v : Fin d → unitInterval, |(Q u : ℝ) - Q v| ≤ ∑ i : Fin d, |(u i : ℝ) - v i|

/-- Unfolded equivalence for `IsAnalyticQuasiCopula`. -/
@[simp]
theorem isAnalyticQuasiCopula_iff {d : ℕ} {Q : (Fin d → unitInterval) → unitInterval} :
    IsAnalyticQuasiCopula Q ↔
      (∀ (i : Fin d) (t : unitInterval), Q (Function.update 1 i t) = t) ∧
      Monotone Q ∧
      ∀ u v : Fin d → unitInterval, |(Q u : ℝ) - Q v| ≤ ∑ i : Fin d, |(u i : ℝ) - v i| :=
  Iff.rfl

section Helpers

private lemma analytic_le_apply {d : ℕ} {Q : (Fin d → unitInterval) → unitInterval}
    (hQ_mar : ∀ (i : Fin d) (t : unitInterval), Q (Function.update 1 i t) = t)
    (hQ_mono : Monotone Q) (u : Fin d → unitInterval) (i : Fin d) :
    Q u ≤ u i := by
  have hle : u ≤ Function.update (1 : Fin d → unitInterval) i (u i) := fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp only [Function.update_of_ne hji, Pi.one_apply]
      exact unitInterval.le_one _
  calc Q u ≤ Q (Function.update 1 i (u i)) := hQ_mono hle
    _ = u i := hQ_mar i (u i)

private lemma analytic_map_zero {d : ℕ} [NeZero d] {Q : (Fin d → unitInterval) → unitInterval}
    (hQ_mar : ∀ (i : Fin d) (t : unitInterval), Q (Function.update 1 i t) = t)
    (hQ_mono : Monotone Q) :
    Q 0 = 0 :=
  le_antisymm (analytic_le_apply hQ_mar hQ_mono 0 ⟨0, NeZero.pos d⟩) unitInterval.nonneg'

private lemma analytic_map_one {d : ℕ} [NeZero d] {Q : (Fin d → unitInterval) → unitInterval}
    (hQ_mar : ∀ (i : Fin d) (t : unitInterval), Q (Function.update 1 i t) = t) :
    Q 1 = 1 := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  simpa [Function.update_eq_self i₀ (1 : Fin d → unitInterval)] using hQ_mar i₀ 1

private def twoSegCoord (a s : ℝ) : ℝ :=
  a * max 0 (min 1 (2 * s)) + (1 - a) * max 0 (min 1 (2 * s - 1))

private lemma continuous_twoSegCoord (a : ℝ) : Continuous (twoSegCoord a) := by
  unfold twoSegCoord
  exact (continuous_const.mul (continuous_const.max (continuous_const.min
    (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))))

private lemma monotone_twoSegCoord {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Monotone (twoSegCoord a) := by
  intro s t hst
  unfold twoSegCoord
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))) ha0
  · exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (sub_nonneg.mpr ha1)

private lemma twoSegCoord_zero (a : ℝ) : twoSegCoord a 0 = 0 := by
  simp [twoSegCoord]

private lemma twoSegCoord_half (a : ℝ) : twoSegCoord a (1 / 2) = a := by
  simp [twoSegCoord]

private lemma twoSegCoord_one (a : ℝ) : twoSegCoord a 1 = 1 := by
  unfold twoSegCoord
  rw [show (2 : ℝ) * 1 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
    min_eq_left (by norm_num : (1 : ℝ) ≤ 2), max_eq_right zero_le_one,
    min_eq_right le_rfl, max_eq_right zero_le_one]
  ring

private def twoSegmentTrack {d : ℕ} (u : Fin d → unitInterval) :
    Fin d → unitInterval → unitInterval :=
  fun i s ↦ ⟨twoSegCoord (u i) s,
    (by
      rw [← twoSegCoord_zero (u i)]
      exact monotone_twoSegCoord (unitInterval.nonneg _) (unitInterval.le_one _) s.prop.1),
    (by
      rw [← twoSegCoord_one (u i)]
      exact monotone_twoSegCoord (unitInterval.nonneg _) (unitInterval.le_one _) s.prop.2)⟩

private lemma isTrack_twoSegmentTrack {d : ℕ} (u : Fin d → unitInterval) :
    IsTrack (twoSegmentTrack u) :=
  isTrack_iff.mpr
    ⟨fun i ↦ Continuous.subtype_mk ((continuous_twoSegCoord (u i)).comp continuous_subtype_val) _,
      fun _ _ _ hst ↦ Subtype.coe_le_coe.mpr
        (monotone_twoSegCoord (unitInterval.nonneg _) (unitInterval.le_one _) hst),
      fun i ↦ Subtype.ext (twoSegCoord_zero (u i)),
      fun i ↦ Subtype.ext (twoSegCoord_one (u i))⟩

private lemma twoSegmentTrack_half {d : ℕ} (u : Fin d → unitInterval) :
    (fun i ↦ twoSegmentTrack u i ⟨1 / 2, by norm_num, by norm_num⟩) = u := by
  ext i
  exact twoSegCoord_half (u i)

private def threeSegCoord (a b s : ℝ) : ℝ :=
  a * max 0 (min 1 (3 * s)) +
    (b - a) * max 0 (min 1 (3 * s - 1)) +
    (1 - b) * max 0 (min 1 (3 * s - 2))

private lemma continuous_threeSegCoord (a b : ℝ) : Continuous (threeSegCoord a b) := by
  unfold threeSegCoord
  refine ((continuous_const.mul (continuous_const.max (continuous_const.min
    (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))))).add
    (continuous_const.mul (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))))

private lemma monotone_threeSegCoord {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Monotone (threeSegCoord a b) := by
  intro s t hst
  unfold threeSegCoord
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))) ha0
  · exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (sub_nonneg.mpr hab)
  · exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (sub_nonneg.mpr hb1)

private lemma threeSegCoord_zero (a b : ℝ) : threeSegCoord a b 0 = 0 := by
  simp [threeSegCoord]

private lemma threeSegCoord_one_third (a b : ℝ) : threeSegCoord a b (1 / 3) = a := by
  unfold threeSegCoord
  rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num,
    min_eq_right le_rfl, max_eq_right zero_le_one,
    min_eq_right (by norm_num : (1 : ℝ) - 1 ≤ 1), max_eq_left (by norm_num : (1 : ℝ) - 1 ≤ 0),
    min_eq_right (by norm_num : (1 : ℝ) - 2 ≤ 1), max_eq_left (by norm_num : (1 : ℝ) - 2 ≤ 0)]
  ring

private lemma threeSegCoord_two_thirds (a b : ℝ) : threeSegCoord a b (2 / 3) = b := by
  unfold threeSegCoord
  rw [show (3 : ℝ) * (2 / 3) = 2 by norm_num,
    min_eq_left (by norm_num : (1 : ℝ) ≤ 2), max_eq_right zero_le_one,
    min_eq_right (by norm_num : (2 : ℝ) - 1 ≤ 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1),
    min_eq_right (by norm_num : (2 : ℝ) - 2 ≤ 1), max_eq_left (by norm_num : (2 : ℝ) - 2 ≤ 0)]
  ring

private lemma threeSegCoord_one (a b : ℝ) : threeSegCoord a b 1 = 1 := by
  unfold threeSegCoord
  rw [show (3 : ℝ) * 1 = 3 by norm_num,
    min_eq_left (by norm_num : (1 : ℝ) ≤ 3), max_eq_right zero_le_one,
    min_eq_left (by norm_num : (1 : ℝ) ≤ 3 - 1), max_eq_right zero_le_one,
    min_eq_right (by norm_num : (3 : ℝ) - 2 ≤ 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 3 - 2)]
  ring

private def threeSegmentTrack {d : ℕ} {u v : Fin d → unitInterval} (huv : u ≤ v) :
    Fin d → unitInterval → unitInterval :=
  fun i s ↦ ⟨threeSegCoord (u i) (v i) s,
    (by
      rw [← threeSegCoord_zero (u i) (v i)]
      exact monotone_threeSegCoord (unitInterval.nonneg _)
        (Subtype.coe_le_coe.mpr (huv i)) (unitInterval.le_one _) s.prop.1),
    (by
      rw [← threeSegCoord_one (u i) (v i)]
      exact monotone_threeSegCoord (unitInterval.nonneg _)
        (Subtype.coe_le_coe.mpr (huv i)) (unitInterval.le_one _) s.prop.2)⟩

private lemma isTrack_threeSegmentTrack {d : ℕ} {u v : Fin d → unitInterval} (huv : u ≤ v) :
    IsTrack (threeSegmentTrack huv) :=
  isTrack_iff.mpr
    ⟨fun i ↦ Continuous.subtype_mk
        ((continuous_threeSegCoord (u i) (v i)).comp continuous_subtype_val) _,
      fun i _ _ hst ↦ Subtype.coe_le_coe.mpr (monotone_threeSegCoord (unitInterval.nonneg _)
        (Subtype.coe_le_coe.mpr (huv i)) (unitInterval.le_one _) hst),
      fun i ↦ Subtype.ext (threeSegCoord_zero (u i) (v i)),
      fun i ↦ Subtype.ext (threeSegCoord_one (u i) (v i))⟩

private lemma threeSegmentTrack_one_third {d : ℕ} {u v : Fin d → unitInterval} (huv : u ≤ v) :
    (fun i ↦ threeSegmentTrack huv i ⟨1 / 3, by norm_num, by norm_num⟩) = u := by
  ext i
  exact threeSegCoord_one_third (u i) (v i)

private lemma threeSegmentTrack_two_thirds {d : ℕ} {u v : Fin d → unitInterval} (huv : u ≤ v) :
    (fun i ↦ threeSegmentTrack huv i ⟨2 / 3, by norm_num, by norm_num⟩) = v := by
  ext i
  exact threeSegCoord_two_thirds (u i) (v i)

end Helpers

/-- **Theorem 4 (Classical characterization of quasi-copulas)**: for `d ≥ 2` and a function
`Q : [0, 1]^d → [0, 1]`, `Q` agrees with some `d`-copula on every track (`IsTrackQuasiCopula Q`)
if and only if `Q` has uniform marginals, is coordinatewise nondecreasing, and satisfies
`|Q(u) - Q(v)| ≤ ∑_{i=1}^d |u_i - v_i|` (`IsAnalyticQuasiCopula Q`, ). -/
theorem quasi_copula_characterization {d : ℕ} (hd : 2 ≤ d)
    (Q : (Fin d → unitInterval) → unitInterval) :
    IsTrackQuasiCopula Q ↔ IsAnalyticQuasiCopula Q := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · intro hTrack
    have hmar : ∀ (i : Fin d) (t : unitInterval), Q (Function.update 1 i t) = t := by
      intro i t
      let u := Function.update (1 : Fin d → unitInterval) i t
      obtain ⟨C_u, hC_u⟩ := hTrack (isTrack_twoSegmentTrack u)
      have h_at := hC_u ⟨1 / 2, by norm_num, by norm_num⟩
      rw [twoSegmentTrack_half u] at h_at
      exact Subtype.ext (h_at.symm.trans (C_u.uniform_margin i t))
    have hle_inc : ∀ {u v : Fin d → unitInterval}, u ≤ v →
        0 ≤ (Q v : ℝ) - Q u ∧ (Q v : ℝ) - Q u ≤ ∑ i : Fin d, ((v i : ℝ) - u i) := by
      intro u v huv
      obtain ⟨C_uv, hC_uv⟩ := hTrack (isTrack_threeSegmentTrack huv)
      have hQu : C_uv u = Q u := by
        have h1 := hC_uv ⟨1 / 3, by norm_num, by norm_num⟩
        rwa [threeSegmentTrack_one_third huv] at h1
      have hQv : C_uv v = Q v := by
        have h2 := hC_uv ⟨2 / 3, by norm_num, by norm_num⟩
        rwa [threeSegmentTrack_two_thirds huv] at h2
      rw [← hQu, ← hQv]
      refine ⟨sub_nonneg.mpr (C_uv.mono huv), ?_⟩
      have hlip := (le_abs_self _).trans (C_uv.abs_sub_le u v)
      refine hlip.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (huv i)))
    have hmono : Monotone Q := fun _ _ huv ↦
      Subtype.coe_le_coe.mp (sub_nonneg.mp (hle_inc huv).1)
    have hlip : ∀ u v : Fin d → unitInterval,
        |(Q u : ℝ) - Q v| ≤ ∑ i : Fin d, |(u i : ℝ) - v i| := by
      intro u v
      let w : Fin d → unitInterval := fun i ↦ min (u i) (v i)
      let z : Fin d → unitInterval := fun i ↦ max (u i) (v i)
      have hwu : w ≤ u := fun i ↦ min_le_left _ _
      have hwv : w ≤ v := fun i ↦ min_le_right _ _
      have huz : u ≤ z := fun i ↦ le_max_left _ _
      have hvz : v ≤ z := fun i ↦ le_max_right _ _
      have hwz : w ≤ z := hwu.trans huz
      have hQwu : (Q w : ℝ) ≤ Q u := Subtype.coe_le_coe.mpr (hmono hwu)
      have hQwv : (Q w : ℝ) ≤ Q v := Subtype.coe_le_coe.mpr (hmono hwv)
      have hQuz : (Q u : ℝ) ≤ Q z := Subtype.coe_le_coe.mpr (hmono huz)
      have hQvz : (Q v : ℝ) ≤ Q z := Subtype.coe_le_coe.mpr (hmono hvz)
      have habs : |(Q u : ℝ) - Q v| ≤ (Q z : ℝ) - Q w := by
        rw [abs_le]
        constructor <;> linarith
      calc |(Q u : ℝ) - Q v|
          ≤ (Q z : ℝ) - Q w := habs
        _ ≤ ∑ i : Fin d, ((z i : ℝ) - w i) := (hle_inc hwz).2
        _ = ∑ i : Fin d, |(u i : ℝ) - v i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [w, z]
            rcases le_total (u i) (v i) with huv_i | hvu_i
            · rw [max_eq_right huv_i, min_eq_left huv_i,
                abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr huv_i)), neg_sub]
            · rw [max_eq_left hvu_i, min_eq_right hvu_i,
                abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hvu_i))]
    exact ⟨hmar, hmono, hlip⟩
  · rintro ⟨hmar, hmono, hlip⟩ F hF
    rcases isTrack_iff.mp hF with ⟨hF_cont, hF_mono, hF0, hF1⟩
    let G : unitInterval → unitInterval := fun t ↦ Q (fun i ↦ F i t)
    have hGF : ∀ (i : Fin d) (t : unitInterval), G t ≤ F i t := fun i t ↦
      analytic_le_apply hmar hmono (fun j ↦ F j t) i
    have hG0 : G 0 = 0 := by
      have h0 : (fun i ↦ F i 0) = 0 := funext hF0
      simp only [G, h0]
      exact analytic_map_zero hmar hmono
    have hG1 : G 1 = 1 := by
      have h1 : (fun i ↦ F i 1) = 1 := funext hF1
      simp only [G, h1]
      exact analytic_map_one hmar
    have hG_mono : Monotone G := fun s t hst ↦
      hmono fun i ↦ hF_mono i hst
    have hG_cont_val : Continuous (fun t : unitInterval ↦ (G t : ℝ)) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hcont_i : ∀ i : Fin d,
          ∃ δ > 0, ∀ s : unitInterval, dist s t < δ → |(F i s : ℝ) - F i t| < ε / d := by
        intro i
        have hc := Metric.continuousAt_iff.mp
          ((continuous_subtype_val.comp (hF_cont i)).continuousAt (x := t))
          (ε / d) (div_pos hε hdpos)
        rcases hc with ⟨δ, hδ, hδ_prop⟩
        refine ⟨δ, hδ, fun s hs ↦ ?_⟩
        have h1 := hδ_prop hs
        rwa [Real.dist_eq] at h1
      choose δ hδ_pos hδ_bound using hcont_i
      let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
      have hδ_min_pos : 0 < δ_min :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
      refine ⟨δ_min, hδ_min_pos, fun s hs ↦ ?_⟩
      rw [Real.dist_eq]
      calc |(G s : ℝ) - G t|
          ≤ ∑ i : Fin d, |(F i s : ℝ) - F i t| := hlip _ _
        _ < ∑ _i : Fin d, (ε / d) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
              hδ_bound i s (lt_of_lt_of_le hs (Finset.inf'_le δ (Finset.mem_univ i)))
        _ = ε := by simp [mul_div_cancel₀ ε hdpos.ne']
    have hG_cont : Continuous G := Continuous.subtype_mk hG_cont_val _
    have hinc : ∀ ⦃s t : unitInterval⦄, s ≤ t →
        (G t : ℝ) - G s ≤ ∑ i : Fin d, ((F i t : ℝ) - F i s) := by
      intro s t hst
      calc (G t : ℝ) - G s
          ≤ |(G t : ℝ) - G s| := le_abs_self _
        _ ≤ ∑ i : Fin d, |(F i t : ℝ) - F i s| := hlip _ _
        _ = ∑ i : Fin d, ((F i t : ℝ) - F i s) :=
            Finset.sum_congr rfl fun i _ ↦
              abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hF_mono i hst)))
    exact exists_copula_eq_on_track hd hF hG_cont hG_mono hG0 hG1 hGF hinc

end Papers.arxiv_2610_30642
