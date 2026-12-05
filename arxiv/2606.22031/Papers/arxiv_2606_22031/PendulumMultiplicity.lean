module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.GlobalOrbits
public import Papers.arxiv_2606_22031.Pendulum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Multiple Pendulum-Type Systems: Multiplicity, Geometric Distinctness, and Global Orbits

Multiplicity of `k_c ≥ N` minimal `c`-connections generating `ℤ^N`, geometric
distinctness under combinations of time translations, time reflections, and `ℤ^N`-spatial
translations (`AreLatticeTimeEquivalent`), multiplicity of entire and regular-value periodic
brake-orbit weak solutions, and positive/negative witnesses on `EuclideanSpace ℝ (Fin d)` for
Section 4.3 of `Piero-Renan_2026_.tex`.

## Main declarations

* `Papers.arxiv_2606_22031.AreLatticeTimeEquivalent`,
  `Papers.arxiv_2606_22031.not_areLatticeTimeEquivalent_of_ne_of_ne_neg`:
  geometric distinctness under time shifts/reflections and `ℤ^N` translations.
* `Papers.arxiv_2606_22031.pendulumSubgroupMinus`,
  `Papers.arxiv_2606_22031.pendulumComplementPlus`,
  `Papers.arxiv_2606_22031.exists_pendulum_multiplicity`,
  `Papers.arxiv_2606_22031.exists_pendulum_multiplicity_pendulumCell`:
  multiplicity of `k_c ≥ N` geometrically distinct minimal `c`-connections.
* `Papers.arxiv_2606_22031.exists_pendulum_entire_multiplicity`,
  `Papers.arxiv_2606_22031.exists_pendulum_brakeOrbit_multiplicity_of_regularValue`:
  entire and regular-value periodic brake-orbit multiplicity corollaries.
* `Papers.arxiv_2606_22031.isPendulumPotential_sin_sq`,
  `Papers.arxiv_2606_22031.not_isPendulumPotential_norm_sq`,
  `Papers.arxiv_2606_22031.pendulum_sin_sq_witness`,
  `Papers.arxiv_2606_22031.pendulum_sin_sq_multiplicity_witness`,
  `Papers.arxiv_2606_22031.pendulum_sin_sq_entire_and_brake_witness`:
  positive and negative witnesses.

## Source correspondence

* `\label{R:3}` and the geometric-distinctness remark following `\label{R:3}`: Section 4.3.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Geometric distinctness under time shifts/reflections and `ℤ^N`-translations -/

section GeometricDistinctness

/-- Two connecting trajectories `(α₁, ω₁, q₁)` and `(α₂, ω₂, q₂)` are equivalent up to time
translation or time reflection combined with a `ℤ^N`-spatial translation if their open contact
intervals and interior values match under `(t ↦ t - τ, + ζ)` or `(t ↦ τ - t, + ζ)` for some
`τ : ℝ` and `ζ ∈ integerLattice N`. -/
def AreLatticeTimeEquivalent {N : ℕ} (α₁ ω₁ : EReal) (q₁ : ℝ → EuclideanSpace ℝ (Fin N))
    (α₂ ω₂ : EReal) (q₂ : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ τ : ℝ, ∃ ζ ∈ integerLattice N,
    ((∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ t - τ ∈ openInterval α₁ ω₁) ∧
      ∀ t ∈ openInterval α₂ ω₂, q₂ t = q₁ (t - τ) + ζ) ∨
    ((∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ τ - t ∈ openInterval α₁ ω₁) ∧
      ∀ t ∈ openInterval α₂ ω₂, q₂ t = q₁ (τ - t) + ζ)

theorem areLatticeTimeEquivalent_def {N : ℕ} (α₁ ω₁ : EReal) (q₁ : ℝ → EuclideanSpace ℝ (Fin N))
    (α₂ ω₂ : EReal) (q₂ : ℝ → EuclideanSpace ℝ (Fin N)) :
    AreLatticeTimeEquivalent α₁ ω₁ q₁ α₂ ω₂ q₂ =
      ∃ τ : ℝ, ∃ ζ ∈ integerLattice N,
        ((∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ t - τ ∈ openInterval α₁ ω₁) ∧
          ∀ t ∈ openInterval α₂ ω₂, q₂ t = q₁ (t - τ) + ζ) ∨
        ((∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ τ - t ∈ openInterval α₁ ω₁) ∧
          ∀ t ∈ openInterval α₂ ω₂, q₂ t = q₁ (τ - t) + ζ) :=
  rfl

@[simp, grind =]
theorem areLatticeTimeEquivalent_iff {N : ℕ} {α₁ ω₁ : EReal} {q₁ : ℝ → EuclideanSpace ℝ (Fin N)}
    {α₂ ω₂ : EReal} {q₂ : ℝ → EuclideanSpace ℝ (Fin N)} :
    AreLatticeTimeEquivalent α₁ ω₁ q₁ α₂ ω₂ q₂ ↔
      ∃ τ : ℝ, ∃ ζ ∈ integerLattice N,
        ((∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ t - τ ∈ openInterval α₁ ω₁) ∧
          ∀ t ∈ openInterval α₂ ω₂, q₂ t = q₁ (t - τ) + ζ) ∨
        ((∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ τ - t ∈ openInterval α₁ ω₁) ∧
          ∀ t ∈ openInterval α₂ ω₂, q₂ t = q₁ (τ - t) + ζ) :=
  Iff.rfl

private lemma mem_pendulumUnitCell_add_iff {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpend : IsPendulumPotential V) {c : ℝ} {ξ ζ : EuclideanSpace ℝ (Fin N)}
    (hζ : ζ ∈ integerLattice N) (x : EuclideanSpace ℝ (Fin N)) :
    x + ζ ∈ pendulumUnitCell V c (ξ + ζ) ↔ x ∈ pendulumUnitCell V c ξ := by
  simp only [mem_pendulumUnitCell_iff, mem_sublevel_iff, hpend.periodic x hζ, dist_add_right]

private lemma infDist_add_pendulumUnitCell {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpend : IsPendulumPotential V) {c : ℝ} {ξ ζ : EuclideanSpace ℝ (Fin N)}
    (hζ : ζ ∈ integerLattice N) (x : EuclideanSpace ℝ (Fin N)) :
    Metric.infDist (x + ζ) (pendulumUnitCell V c (ξ + ζ)) =
      Metric.infDist x (pendulumUnitCell V c ξ) := by
  by_cases hne : (pendulumUnitCell V c ξ).Nonempty
  · have hne' : (pendulumUnitCell V c (ξ + ζ)).Nonempty :=
      let ⟨y, hy⟩ := hne; ⟨y + ζ, (mem_pendulumUnitCell_add_iff hpend hζ y).2 hy⟩
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
      rw [← dist_add_right x y ζ]
      exact Metric.infDist_le_dist_of_mem ((mem_pendulumUnitCell_add_iff hpend hζ y).2 hy)
    · refine (Metric.le_infDist hne').2 fun y hy ↦ ?_
      have hy' : y - ζ ∈ pendulumUnitCell V c ξ :=
        (mem_pendulumUnitCell_add_iff hpend hζ (y - ζ)).1 (by rwa [sub_add_cancel])
      have hd : dist x (y - ζ) = dist (x + ζ) y := by
        rw [← dist_add_right x (y - ζ) ζ, sub_add_cancel]
      exact (Metric.infDist_le_dist_of_mem hy').trans_eq hd
  · have hemp : pendulumUnitCell V c ξ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hemp' : pendulumUnitCell V c (ξ + ζ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ hne ⟨y - ζ,
        (mem_pendulumUnitCell_add_iff hpend hζ (y - ζ)).1 (by rwa [sub_add_cancel])⟩
    simp [hemp, hemp']

private lemma eq_of_tendsto_pendulumUnitCell {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V))
    {l : Filter ℝ} [l.NeBot] {p : ℝ → EuclideanSpace ℝ (Fin N)}
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin N)} (hξ₁ : ξ₁ ∈ integerLattice N) (hξ₂ : ξ₂ ∈ integerLattice N)
    (ht₁ : Tendsto (fun t ↦ Metric.infDist (p t) (pendulumUnitCell V c ξ₁)) l (𝓝 0))
    (ht₂ : Tendsto (fun t ↦ Metric.infDist (p t) (pendulumUnitCell V c ξ₂)) l (𝓝 0)) :
    ξ₁ = ξ₂ := by
  by_contra hne
  obtain ⟨δc, hδ, hgap⟩ := exists_pendulum_delta hV hpend hc
  have hcell₁ := pendulumCell_eq_pendulumUnitCell hc.2 hδ.1 hgap hξ₁
  have hcell₂ := pendulumCell_eq_pendulumUnitCell hc.2 hδ.1 hgap hξ₂
  have hne₁ : (pendulumCell V c δc ξ₁).Nonempty :=
    ⟨ξ₁, mem_pendulumCell_self hpend hc.1 hδ.2.le hξ₁⟩
  have hne₂ : (pendulumCell V c δc ξ₂).Nonempty :=
    ⟨ξ₂, mem_pendulumCell_self hpend hc.1 hδ.2.le hξ₂⟩
  have hbound : ∀ t : ℝ, 2 * δc ≤
      Metric.infDist (p t) (pendulumUnitCell V c ξ₁) +
        Metric.infDist (p t) (pendulumUnitCell V c ξ₂) := fun t ↦ by
    rw [← hcell₁, ← hcell₂]
    have h1 : ∀ y ∈ pendulumCell V c δc ξ₂,
        2 * δc - dist (p t) y ≤ Metric.infDist (p t) (pendulumCell V c δc ξ₁) :=
      fun y hy ↦ (Metric.le_infDist hne₁).2 fun x hx ↦ by
        linarith [two_mul_delta_le_dist_pendulumCell hξ₁ hξ₂ hne hx hy,
          dist_triangle_left x y (p t)]
    have h2 : 2 * δc - Metric.infDist (p t) (pendulumCell V c δc ξ₁) ≤
        Metric.infDist (p t) (pendulumCell V c δc ξ₂) :=
      (Metric.le_infDist hne₂).2 fun y hy ↦ by linarith [h1 y hy]
    linarith
  have hlim : Tendsto (fun t ↦ Metric.infDist (p t) (pendulumUnitCell V c ξ₁) +
      Metric.infDist (p t) (pendulumUnitCell V c ξ₂)) l (𝓝 0) := by
    simpa using ht₁.add ht₂
  linarith [ge_of_tendsto hlim (Eventually.of_forall hbound), hδ.1]

private lemma exists_lt_of_openInterval_bot {ω : EReal} (h : (⊥ : EReal) < ω) (B : ℝ) :
    ∃ s ∈ openInterval ⊥ ω, s < B := by
  cases ω using EReal.rec with
  | bot => exact absurd h (lt_irrefl _)
  | coe b => exact ⟨min (B - 1) (b - 1), by simp [openInterval_bot_coe, min_lt_iff], by simp⟩
  | top => exact ⟨B - 1, by simp, by linarith⟩

private lemma exists_between_of_openInterval_coe {a : ℝ} {ω : EReal} (h : (a : EReal) < ω)
    {M : ℝ} (haM : a < M) : ∃ s ∈ openInterval (a : EReal) ω, s < M := by
  cases ω using EReal.rec with
  | bot => exact absurd h not_lt_bot
  | coe b =>
    have hab : a < b := EReal.coe_lt_coe_iff.1 h
    exact ⟨(a + min b M) / 2, by
      rw [openInterval_coe_coe, mem_Ioo]
      exact ⟨by linarith [lt_min hab haM], by linarith [min_le_left b M, lt_min hab haM]⟩,
      by linarith [min_le_right b M, lt_min hab haM]⟩
  | top => exact ⟨(a + M) / 2, by rw [openInterval_coe_top, mem_Ioi]; linarith, by linarith⟩

private lemma tendsto_sub_const_rightAt {α₁ ω₁ α₂ ω₂ : EReal} {τ : ℝ}
    (h₁ : α₁ < ω₁) (h₂ : α₂ < ω₂)
    (hI : ∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ t - τ ∈ openInterval α₁ ω₁) :
    Tendsto (fun t : ℝ ↦ t - τ) (rightAt α₂) (rightAt α₁) := by
  cases α₁ using EReal.rec with
  | top => exact absurd h₁ not_top_lt
  | bot =>
    cases α₂ using EReal.rec with
    | top => exact absurd h₂ not_top_lt
    | bot =>
      rw [rightAt_bot]
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-τ) tendsto_id
    | coe a₂ =>
      obtain ⟨s, hs, hlt⟩ := exists_lt_of_openInterval_bot h₁ (a₂ - τ)
      have hmem : s + τ ∈ openInterval (a₂ : EReal) ω₂ :=
        (hI (s + τ)).2 (by simpa [add_sub_cancel_right] using hs)
      exact absurd hmem.1 (not_lt.2 (EReal.coe_le_coe_iff.2 (by linarith)))
  | coe a₁ =>
    cases α₂ using EReal.rec with
    | top => exact absurd h₂ not_top_lt
    | bot =>
      obtain ⟨t, ht, hlt⟩ := exists_lt_of_openInterval_bot h₂ (a₁ + τ)
      have hmem : t - τ ∈ openInterval (a₁ : EReal) ω₁ := (hI t).1 ht
      exact absurd hmem.1 (not_lt.2 (EReal.coe_le_coe_iff.2 (by linarith)))
    | coe a₂ =>
      have heq : a₂ = a₁ + τ := by
        refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
        · obtain ⟨s, hs, hs_lt⟩ := exists_between_of_openInterval_coe h₁ (show a₁ < a₂ - τ by
            linarith)
          have hmem := (hI (s + τ)).2 (by simpa [add_sub_cancel_right] using hs)
          exact not_lt.2 (EReal.coe_le_coe_iff.2 (by linarith)) hmem.1
        · obtain ⟨t, ht, ht_lt⟩ := exists_between_of_openInterval_coe h₂ hlt
          have hmem := (hI t).1 ht
          exact not_lt.2 (EReal.coe_le_coe_iff.2 (by linarith)) hmem.1
      rw [rightAt_coe, rightAt_coe, heq]
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ by
        have ht' : a₁ + τ < t := ht; exact show a₁ < t - τ by linarith⟩
      have hc : Continuous (fun t : ℝ ↦ t - τ) := continuous_id.sub continuous_const
      simpa [add_sub_cancel_right] using
        (hc.continuousWithinAt (s := Ioi (a₁ + τ)) (x := a₁ + τ)).tendsto

private lemma neg_lt_neg_ereal {x y : EReal} (h : x < y) : -y < -x := by
  cases x using EReal.rec <;> cases y using EReal.rec <;> simp [← EReal.coe_neg] at h ⊢
  linarith

private lemma tendsto_sub_const_leftAt {α₁ ω₁ α₂ ω₂ : EReal} {τ : ℝ}
    (h₁ : α₁ < ω₁) (h₂ : α₂ < ω₂)
    (hI : ∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ t - τ ∈ openInterval α₁ ω₁) :
    Tendsto (fun t : ℝ ↦ t - τ) (leftAt ω₂) (leftAt ω₁) := by
  have hneg : ∀ s : ℝ, s ∈ openInterval (-ω₂) (-α₂) ↔ s - (-τ) ∈ openInterval (-ω₁) (-α₁) :=
    fun s ↦ by
      rw [mem_openInterval_neg_iff, mem_openInterval_neg_iff,
        show -(s - -τ) = -s - τ by ring, hI (-s)]
  have htr := tendsto_sub_const_rightAt (neg_lt_neg_ereal h₁) (neg_lt_neg_ereal h₂) hneg
  have h1 : Tendsto Neg.neg (leftAt ω₂) (rightAt (-ω₂)) := by
    simpa only [neg_neg] using tendsto_neg_leftAt_neg (α := -ω₂)
      ((neg_lt_neg_ereal h₂).trans_le le_top)
  have h2 : Tendsto Neg.neg (rightAt (-ω₁)) (leftAt ω₁) := tendsto_neg_rightAt_neg ω₁
  exact (h2.comp (htr.comp h1)).congr fun t ↦ by dsimp [Function.comp_def]; ring

private lemma tendsto_const_sub_endpoints {α₁ ω₁ α₂ ω₂ : EReal} {τ : ℝ}
    (h₁ : α₁ < ω₁) (h₂ : α₂ < ω₂)
    (hI : ∀ t : ℝ, t ∈ openInterval α₂ ω₂ ↔ τ - t ∈ openInterval α₁ ω₁) :
    Tendsto (fun t : ℝ ↦ τ - t) (rightAt α₂) (leftAt ω₁) ∧
      Tendsto (fun t : ℝ ↦ τ - t) (leftAt ω₂) (rightAt α₁) := by
  have hneg : ∀ s : ℝ, s ∈ openInterval (-ω₂) (-α₂) ↔ s - (-τ) ∈ openInterval α₁ ω₁ := fun s ↦ by
    rw [mem_openInterval_neg_iff, hI (-s), show τ - -s = s - -τ by ring]
  have h2' := neg_lt_neg_ereal h₂
  have hR := tendsto_sub_const_rightAt h₁ h2' hneg
  have hL := tendsto_sub_const_leftAt h₁ h2' hneg
  have h_a₂ : Tendsto Neg.neg (rightAt α₂) (leftAt (-α₂)) := by
    simpa only [neg_neg] using tendsto_neg_rightAt_neg (-α₂)
  have h_w₂ : Tendsto Neg.neg (leftAt ω₂) (rightAt (-ω₂)) := by
    simpa only [neg_neg] using tendsto_neg_leftAt_neg (α := -ω₂) (h2'.trans_le le_top)
  exact ⟨(hL.comp h_a₂).congr fun t ↦ by dsimp [Function.comp_def]; ring,
    (hR.comp h_w₂).congr fun t ↦ by dsimp [Function.comp_def]; ring⟩

/-- Two trajectories from `pendulumUnitCell V c 0` to `pendulumUnitCell V c ξ₁` and
`pendulumUnitCell V c ξ₂` (`ξ₁, ξ₂ ∈ ℤ^N`) cannot be `AreLatticeTimeEquivalent` whenever
`ξ₂ ≠ ξ₁` and `ξ₂ ≠ -ξ₁` (Section 4.3, geometric-distinctness remark). -/
theorem not_areLatticeTimeEquivalent_of_ne_of_ne_neg {N : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V))
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin N)} (hξ₁ : ξ₁ ∈ integerLattice N) (hξ₂ : ξ₂ ∈ integerLattice N)
    (hne : ξ₂ ≠ ξ₁) (hne_neg : ξ₂ ≠ -ξ₁)
    {α₁ ω₁ α₂ ω₂ : EReal} (h₁ : α₁ < ω₁) (h₂ : α₂ < ω₂)
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (h10 : Tendsto (fun t ↦ Metric.infDist (q₁ t) (pendulumUnitCell V c 0)) (rightAt α₁) (𝓝 0))
    (h1p : Tendsto (fun t ↦ Metric.infDist (q₁ t) (pendulumUnitCell V c ξ₁)) (leftAt ω₁) (𝓝 0))
    (h20 : Tendsto (fun t ↦ Metric.infDist (q₂ t) (pendulumUnitCell V c 0)) (rightAt α₂) (𝓝 0))
    (h2p : Tendsto (fun t ↦ Metric.infDist (q₂ t) (pendulumUnitCell V c ξ₂)) (leftAt ω₂) (𝓝 0)) :
    ¬ AreLatticeTimeEquivalent α₁ ω₁ q₁ α₂ ω₂ q₂ := by
  have _ : (rightAt α₂).NeBot := rightAt_neBot (lt_of_lt_of_le h₂ le_top)
  have _ : (leftAt ω₂).NeBot := leftAt_neBot (lt_of_le_of_lt bot_le h₂)
  rintro ⟨τ, ζ, hζ, ⟨hI, hq⟩ | ⟨hI, hq⟩⟩
  · have htrR := tendsto_sub_const_rightAt h₁ h₂ hI
    have htrL := tendsto_sub_const_leftAt h₁ h₂ hI
    have h2_zeta : Tendsto (fun t ↦ Metric.infDist (q₂ t) (pendulumUnitCell V c ζ))
        (rightAt α₂) (𝓝 0) :=
      (h10.comp htrR).congr' <| (eventually_mem_openInterval_rightAt h₂).mono fun t ht ↦ by
        dsimp only [Function.comp_def]
        rw [hq t ht]
        simpa only [zero_add] using
          (infDist_add_pendulumUnitCell hpend hζ (ξ := 0) (q₁ (t - τ))).symm
    have hζ0 : ζ = 0 :=
      eq_of_tendsto_pendulumUnitCell hV hpend hc hζ (integerLattice N).zero_mem h2_zeta h20
    have h2_xi1 : Tendsto (fun t ↦ Metric.infDist (q₂ t) (pendulumUnitCell V c ξ₁))
        (leftAt ω₂) (𝓝 0) :=
      (h1p.comp htrL).congr' <| (eventually_mem_openInterval_leftAt h₂).mono fun t ht ↦ by
        dsimp only [Function.comp_def]; rw [hq t ht, hζ0, add_zero]
    exact hne (eq_of_tendsto_pendulumUnitCell hV hpend hc hξ₂ hξ₁ h2p h2_xi1)
  · obtain ⟨htrR, htrL⟩ := tendsto_const_sub_endpoints h₁ h₂ hI
    have h2_sum : Tendsto (fun t ↦ Metric.infDist (q₂ t) (pendulumUnitCell V c (ξ₁ + ζ)))
        (rightAt α₂) (𝓝 0) :=
      (h1p.comp htrR).congr' <| (eventually_mem_openInterval_rightAt h₂).mono fun t ht ↦ by
        dsimp only [Function.comp_def]
        rw [hq t ht, infDist_add_pendulumUnitCell hpend hζ]
    have hsum0 : ξ₁ + ζ = 0 := eq_of_tendsto_pendulumUnitCell hV hpend hc
      ((integerLattice N).add_mem hξ₁ hζ) (integerLattice N).zero_mem h2_sum h20
    have hζ_eq : ζ = -ξ₁ := eq_neg_of_add_eq_zero_right hsum0
    have h2_neg : Tendsto (fun t ↦ Metric.infDist (q₂ t) (pendulumUnitCell V c (-ξ₁)))
        (leftAt ω₂) (𝓝 0) :=
      (h10.comp htrL).congr' <| (eventually_mem_openInterval_leftAt h₂).mono fun t ht ↦ by
        dsimp only [Function.comp_def]
        rw [hq t ht, hζ_eq]
        simpa only [zero_add] using
          (infDist_add_pendulumUnitCell hpend ((integerLattice N).neg_mem hξ₁) (ξ := 0)
            (q₁ (τ - t))).symm
    exact hne_neg
      (eq_of_tendsto_pendulumUnitCell hV hpend hc hξ₂ ((integerLattice N).neg_mem hξ₁) h2p h2_neg)

end GeometricDistinctness

/-! ### Multiplicity of minimal `c`-connections and global orbits -/

section Multiplicity

private def pendulumPrefix {N m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    Set (EuclideanSpace ℝ (Fin N)) := {x | ∃ i : Fin m, i.1 < j.1 ∧ x = u i}

/-- Prefix subgroup `Z_-^j = ⟨ξ_i : i < j⟩_ℤ` of `EuclideanSpace ℝ (Fin N)`. -/
def pendulumSubgroupMinus {N m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    AddSubgroup (EuclideanSpace ℝ (Fin N)) :=
  AddSubgroup.closure {x : EuclideanSpace ℝ (Fin N) | ∃ i : Fin m, i.1 < j.1 ∧ x = ξ i}

theorem pendulumSubgroupMinus_def {N m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    pendulumSubgroupMinus ξ j =
      AddSubgroup.closure {x : EuclideanSpace ℝ (Fin N) | ∃ i : Fin m, i.1 < j.1 ∧ x = ξ i} :=
  rfl

@[simp]
theorem pendulumSubgroupMinus_zero {N m : ℕ} (ξ : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) :
    (pendulumSubgroupMinus ξ 0 : Set (EuclideanSpace ℝ (Fin N))) = {0} := by
  have hemp : {x : EuclideanSpace ℝ (Fin N) | ∃ i : Fin (m + 1), i.1 < (0 : Fin (m + 1)).1 ∧
      x = ξ i} = ∅ := by ext x; simp
  rw [pendulumSubgroupMinus_def, hemp, AddSubgroup.closure_empty, AddSubgroup.coe_bot]

/-- Complementary lattice subset `Z_+^j = ℤ^N \ Z_-^j`. -/
def pendulumComplementPlus {N m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) \ pendulumSubgroupMinus ξ j

theorem pendulumComplementPlus_def {N m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    pendulumComplementPlus ξ j =
      (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) \ pendulumSubgroupMinus ξ j :=
  rfl

@[simp, grind =]
theorem mem_pendulumComplementPlus_iff {N m : ℕ} {ξ : Fin m → EuclideanSpace ℝ (Fin N)}
    {j : Fin m} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ pendulumComplementPlus ξ j ↔ x ∈ integerLattice N ∧ x ∉ pendulumSubgroupMinus ξ j :=
  Iff.rfl

private lemma pendulumPrefix_snoc_castSucc {N m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    pendulumPrefix (Fin.snoc u ξ) j.castSucc = pendulumPrefix u j := by
  ext x; simp only [pendulumPrefix, Set.mem_ofPred_eq]
  refine ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i.1, hi.trans j.isLt⟩, hi, ?_⟩,
    fun ⟨i, hi, hx⟩ ↦ ⟨i.castSucc, hi, by simpa only [Fin.snoc_castSucc] using hx⟩⟩
  rwa [show i = (⟨i.1, hi.trans j.isLt⟩ : Fin m).castSucc from Fin.ext rfl, Fin.snoc_castSucc] at hx

private lemma pendulumPrefix_snoc_last {N m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin N)) :
    pendulumPrefix (Fin.snoc u ξ) (Fin.last m) = Set.range u := by
  ext x; simp only [pendulumPrefix, Set.mem_ofPred_eq, Set.mem_range, Fin.val_last]
  refine ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i.1, hi⟩, ?_⟩,
    fun ⟨i, hx⟩ ↦ ⟨i.castSucc, i.isLt, by simpa only [Fin.snoc_castSucc] using hx.symm⟩⟩
  rwa [show i = (⟨i.1, hi⟩ : Fin m).castSucc from Fin.ext rfl, Fin.snoc_castSucc, eq_comm] at hx

private lemma pendulumSubgroupMinus_subset_integerLattice {N m : ℕ}
    {ξ : Fin m → EuclideanSpace ℝ (Fin N)} (hξ : ∀ i : Fin m, ξ i ∈ integerLattice N) (j : Fin m) :
    (pendulumSubgroupMinus ξ j : Set (EuclideanSpace ℝ (Fin N))) ⊆ integerLattice N :=
  (AddSubgroup.closure_le _).2 fun _ ⟨i, _, hx⟩ ↦ hx ▸ hξ i

private lemma isSublevelSeparated_pendulumSubgroupMinus {N m : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V))
    {ξ : Fin m → EuclideanSpace ℝ (Fin N)} (hξ_mem : ∀ i : Fin m, ξ i ∈ integerLattice N)
    {j : Fin m} (hξ_not : ξ j ∉ pendulumSubgroupMinus ξ j) :
    IsSublevelSeparated V c (⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumUnitCell V c ζ)
      (⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumUnitCell V c ζ) :=
  (isSublevelSeparated_pendulumUnitCell hV hpend hc disjoint_sdiff_self_right
    (Set.union_sdiff_cancel (pendulumSubgroupMinus_subset_integerLattice hξ_mem j))
    ⟨0, (pendulumSubgroupMinus ξ j).zero_mem⟩ ⟨ξ j, hξ_mem j, hξ_not⟩).1

private lemma mem_pendulumUnitCell_of_tendsto_Ioo {N : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : 0 ≤ c) {ζ : EuclideanSpace ℝ (Fin N)} (hζ : ζ ∈ integerLattice N)
    {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b) {p : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp_cont : ContinuousOn p (Icc a b))
    (htend : Tendsto (fun t ↦ Metric.infDist (p t) (pendulumUnitCell V c ζ))
      (𝓝[Ioo a b] t₀) (𝓝 0)) : p t₀ ∈ pendulumUnitCell V c ζ := by
  have _ : (𝓝[Ioo a b] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo hab.ne]; exact ht₀
  have hpt : Tendsto p (𝓝[Ioo a b] t₀) (𝓝 (p t₀)) :=
    (hp_cont t₀ ht₀).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have h0 : Metric.infDist (p t₀) (pendulumUnitCell V c ζ) = 0 :=
    tendsto_nhds_unique ((Metric.continuous_infDist_pt _).tendsto _ |>.comp hpt) htend
  exact (((isClosed_sublevel hV c).inter Metric.isClosed_closedBall).mem_iff_infDist_zero
    ⟨ζ, ⟨by rw [mem_sublevel_iff, hpend.eq_zero_iff.2 hζ]; exact hc,
      Metric.mem_closedBall_self (by norm_num)⟩⟩).2 h0

private def IsPendulumUnitChain {N : ℕ} (ϕ : ℝ → ℝ) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (c R : ℝ) {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ j : Fin m, u j ∈ integerLattice N ∧ ‖u j‖ ≤ 2 * R + 1 / 2) ∧
    (∀ j : Fin m, u j ∉ pendulumSubgroupMinus u j) ∧
    ∀ j : Fin m,
      ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin N),
        IsMinimalCConnection ϕ V c (⋃ ζ ∈ (pendulumSubgroupMinus u j : Set _),
          pendulumUnitCell V c ζ) (⋃ ζ ∈ pendulumComplementPlus u j, pendulumUnitCell V c ζ) α ω q ∧
          Tendsto (fun t ↦ Metric.infDist (q t) (pendulumUnitCell V c 0)) (rightAt α) (𝓝 0) ∧
          Tendsto (fun t ↦ Metric.infDist (q t) (pendulumUnitCell V c (u j))) (leftAt ω) (𝓝 0) ∧
          ∀ t ∈ closedInterval α ω, ‖q t‖ ≤ 2 * R

/-- Multiplicity of `k_c ≥ N` pairwise geometrically distinct minimal `c`-connections generating
`ℤ^N` on canonical `pendulumUnitCell` components. -/
theorem exists_pendulum_multiplicity {N : ℕ} [NeZero N] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : ContDiff ℝ 1 V)
    (hpend : IsPendulumPotential V) {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) :
    ∃ k_c : ℕ, N ≤ k_c ∧ ∃ ξ : Fin k_c → EuclideanSpace ℝ (Fin N),
      (∀ j : Fin k_c, ξ j ∈ integerLattice N ∧ ξ j ≠ 0) ∧
      (∀ j : Fin k_c, ξ j ∉ pendulumSubgroupMinus ξ j) ∧
      AddSubgroup.closure (Set.range ξ) = integerLattice N ∧
      (∀ i j : Fin k_c, i < j → ξ j ≠ ξ i ∧ ξ j ≠ -ξ i) ∧
      ∃ α ω : Fin k_c → EReal, ∃ q : Fin k_c → ℝ → EuclideanSpace ℝ (Fin N),
        (∀ i j : Fin k_c, i ≠ j → ¬ AreLatticeTimeEquivalent (α i) (ω i) (q i) (α j) (ω j) (q j)) ∧
        ∃ R > 0, ∀ j : Fin k_c,
          IsMinimalCConnection ϕ V c
            (⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumUnitCell V c ζ)
            (⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumUnitCell V c ζ) (α j) (ω j) (q j) ∧
            Tendsto (fun t ↦ Metric.infDist (q j t) (pendulumUnitCell V c 0))
              (rightAt (α j)) (𝓝 0) ∧
            Tendsto (fun t ↦ Metric.infDist (q j t) (pendulumUnitCell V c (ξ j)))
              (leftAt (ω j)) (𝓝 0) ∧
            ∀ t ∈ closedInterval (α j) (ω j), ‖q j t‖ ≤ 2 * R := by
  classical
  obtain ⟨δc, hδ, hgap⟩ := exists_pendulum_delta hV.continuous hpend hc
  have hcell : ∀ ζ ∈ integerLattice N, pendulumCell V c δc ζ = pendulumUnitCell V c ζ :=
    fun _ hζ ↦ pendulumCell_eq_pendulumUnitCell hc.2 hδ.1 hgap hζ
  obtain ⟨R, hR, hconn_all⟩ := exists_pendulum_minimalCConnection_unitCell hϕ hV hpend hc
  let B_fin := (finite_closedBall_inter_integerLattice N (2 * R + 1 / 2)).toFinset
  have hchain_le : ∀ {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin N)),
      IsPendulumUnitChain ϕ V c R u → n ≤ B_fin.card := fun {n} u hu ↦ by
    have hinj : Function.Injective u := fun i j hij ↦ by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hu.2.1 j (hij ▸ AddSubgroup.subset_closure ⟨i, h, rfl⟩)
      · exact hu.2.1 i (hij.symm ▸ AddSubgroup.subset_closure ⟨j, h, rfl⟩)
    let f : Fin n → B_fin := fun i ↦ ⟨u i, (finite_closedBall_inter_integerLattice N (2 * R + 1 / 2)
      |>.mem_toFinset).2 ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using (hu.1 i).2,
        (hu.1 i).1⟩⟩
    have hle := Fintype.card_le_of_injective f (fun i j h ↦ hinj (congrArg Subtype.val h))
    simpa using hle
  let S : Finset ℕ := (Finset.range (B_fin.card + 1)).filter
    fun n ↦ ∃ u : Fin n → EuclideanSpace ℝ (Fin N), IsPendulumUnitChain ϕ V c R u
  have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _),
    Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  obtain ⟨k_c, hk_mem, hk_max⟩ : ∃ k_c ∈ S, ∀ n ∈ S, n ≤ k_c :=
    ⟨S.max' ⟨0, h0S⟩, S.max'_mem _, fun n hn ↦ S.le_max' n hn⟩
  obtain ⟨_, ⟨ξ, hξ⟩⟩ := Finset.mem_filter.1 hk_mem
  have hgen : AddSubgroup.closure (Set.range ξ) = integerLattice N := by
    by_contra hne
    let ZMinus : Set (EuclideanSpace ℝ (Fin N)) := AddSubgroup.closure (Set.range ξ)
    have hZM_sub : ZMinus ⊆ integerLattice N :=
      (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun i ↦ (hξ.1 i).1)
    obtain ⟨_, ξ_new, hξ_new_plus, α_new, ω_new, q_new, hmin_new, ht0_new, htp_new, hbdd_new⟩ :=
      hconn_all ZMinus (AddSubgroup.zero_mem _) hZM_sub
        (fun h ↦ hne (SetLike.ext'_iff.2 h)) (fun a ha b hb ↦ AddSubgroup.add_mem _ ha hb)
    have htp_cell : Tendsto (fun t ↦ Metric.infDist (q_new t) (pendulumCell V c δc ξ_new))
        (leftAt ω_new) (𝓝 0) := by rwa [hcell ξ_new hξ_new_plus.1]
    have hξ_new_norm : ‖ξ_new‖ ≤ 2 * R + 1 / 2 := norm_center_le_of_tendsto_pendulumCell hpend
      hc.1 hδ hmin_new.1.lt (Or.inr rfl)
      (fun t ht ↦ hbdd_new t (openInterval_subset_closedInterval α_new ω_new ht))
      hξ_new_plus.1 htp_cell
    let ξ' : Fin (k_c + 1) → EuclideanSpace ℝ (Fin N) := Fin.snoc ξ ξ_new
    have hsc : ∀ j : Fin k_c, ξ' j.castSucc = ξ j := fun _ ↦ Fin.snoc_castSucc ..
    have hsl : ξ' (Fin.last k_c) = ξ_new := Fin.snoc_last ..
    have hsub_cast : ∀ j : Fin k_c,
        pendulumSubgroupMinus ξ' j.castSucc = pendulumSubgroupMinus ξ j := fun j ↦ by
      change AddSubgroup.closure (pendulumPrefix ξ' j.castSucc) =
        AddSubgroup.closure (pendulumPrefix ξ j)
      rw [pendulumPrefix_snoc_castSucc]
    have hsub_last : pendulumSubgroupMinus ξ' (Fin.last k_c) =
        AddSubgroup.closure (Set.range ξ) := by
      change AddSubgroup.closure (pendulumPrefix ξ' (Fin.last k_c)) = _
      rw [pendulumPrefix_snoc_last]
    have hξ'_chain : IsPendulumUnitChain ϕ V c R ξ' :=
      ⟨Fin.lastCases (hsl ▸ ⟨hξ_new_plus.1, hξ_new_norm⟩) (fun j ↦ hsc j ▸ hξ.1 j),
       Fin.lastCases (by rw [hsub_last, hsl]; exact hξ_new_plus.2)
         (fun j ↦ by rw [hsub_cast j, hsc j]; exact hξ.2.1 j),
       Fin.lastCases (by
           dsimp only [pendulumComplementPlus]; rw [hsub_last, hsl]
           exact ⟨α_new, ω_new, q_new, hmin_new, ht0_new, htp_new, hbdd_new⟩)
         (fun j ↦ by
           dsimp only [pendulumComplementPlus]; rw [hsub_cast j, hsc j]; exact hξ.2.2 j)⟩
    exact absurd (hk_max (k_c + 1) (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hchain_le ξ' hξ'_chain)), ξ', hξ'_chain⟩))
      (Nat.not_succ_le_self k_c)
  have hdist_vec : ∀ i j : Fin k_c, i < j → ξ j ≠ ξ i ∧ ξ j ≠ -ξ i := fun i j hij ↦ by
    have hi_mem : ξ i ∈ pendulumSubgroupMinus ξ j := AddSubgroup.subset_closure ⟨i, hij, rfl⟩
    exact ⟨fun heq ↦ hξ.2.1 j (heq ▸ hi_mem),
      fun heq ↦ hξ.2.1 j (heq ▸ (pendulumSubgroupMinus ξ j).neg_mem hi_mem)⟩
  choose α ω q hq using hξ.2.2
  have hne_pm : ∀ i j : Fin k_c, i ≠ j → ξ j ≠ ξ i ∧ ξ j ≠ -ξ i := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdist_vec i j h
    · obtain ⟨h1, h2⟩ := hdist_vec j i h
      exact ⟨h1.symm, fun heq ↦ h2 (by rw [heq, neg_neg])⟩
  refine ⟨k_c, fin_le_card_of_closure_eq_integerLattice hgen, ξ,
    fun j ↦ ⟨(hξ.1 j).1, fun hj0 ↦ hξ.2.1 j (hj0 ▸ (pendulumSubgroupMinus ξ j).zero_mem)⟩,
    hξ.2.1, hgen, hdist_vec, α, ω, q, fun i j hij ↦ ?_, R, hR, hq⟩
  exact not_areLatticeTimeEquivalent_of_ne_of_ne_neg hV.continuous hpend hc (hξ.1 i).1 (hξ.1 j).1
    (hne_pm i j hij).1 (hne_pm i j hij).2 (hq i).1.1.lt (hq j).1.1.lt (hq i).2.1 (hq i).2.2.1
    (hq j).2.1 (hq j).2.2.1

/-- Companion formulation of `\label{R:3}` stated directly on `pendulumCell V c δc` for any chosen
gap parameter `δc ∈ (0, 1 / 2)` satisfying `\eqref{eq:deltac}`. -/
theorem exists_pendulum_multiplicity_pendulumCell {N : ℕ} [NeZero N] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : ContDiff ℝ 1 V)
    (hpend : IsPendulumPotential V) {c δc : ℝ}
    (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) (hδ : δc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hgap : ∀ x, 1 / 2 - δc < Metric.infDist x (integerLattice N) →
      c + (pendulumThreshold V - c) / 2 ≤ V x) :
    ∃ k_c : ℕ, N ≤ k_c ∧ ∃ ξ : Fin k_c → EuclideanSpace ℝ (Fin N),
      (∀ j : Fin k_c, ξ j ∈ integerLattice N ∧ ξ j ≠ 0) ∧
      (∀ j : Fin k_c, ξ j ∉ pendulumSubgroupMinus ξ j) ∧
      AddSubgroup.closure (Set.range ξ) = integerLattice N ∧
      (∀ i j : Fin k_c, i < j → ξ j ≠ ξ i ∧ ξ j ≠ -ξ i) ∧
      ∀ j : Fin k_c,
        ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin N),
          IsMinimalCConnection ϕ V c
            (⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumCell V c δc ζ)
            (⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumCell V c δc ζ) α ω q ∧
            Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc 0)) (rightAt α) (𝓝 0) ∧
            Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc (ξ j)))
              (leftAt ω) (𝓝 0) := by
  have hcell : ∀ ζ ∈ integerLattice N, pendulumCell V c δc ζ = pendulumUnitCell V c ζ :=
    fun _ hζ ↦ pendulumCell_eq_pendulumUnitCell hc.2 hδ.1 hgap hζ
  obtain ⟨k_c, hk_ge, ξ, hξ_mem, hξ_not, hgen, hdist, α, ω, q, _, _, _, hq⟩ :=
    exists_pendulum_multiplicity hϕ hV hpend hc
  refine ⟨k_c, hk_ge, ξ, hξ_mem, hξ_not, hgen, hdist, fun j ↦ ?_⟩
  have hZM_sub := pendulumSubgroupMinus_subset_integerLattice (fun i ↦ (hξ_mem i).1) j
  have hM_eq : (⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumCell V c δc ζ) =
      ⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumUnitCell V c ζ :=
    iUnion₂_congr fun ζ hζ ↦ hcell ζ (hZM_sub hζ)
  have hP_eq : (⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumCell V c δc ζ) =
      ⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumUnitCell V c ζ :=
    iUnion₂_congr fun ζ hζ ↦ hcell ζ hζ.1
  refine ⟨α j, ω j, q j, ?_, ?_, ?_⟩
  · rw [hM_eq, hP_eq]; exact (hq j).1
  · rw [hcell 0 (integerLattice N).zero_mem]; exact (hq j).2.1
  · rw [hcell (ξ j) (hξ_mem j).1]; exact (hq j).2.2.1

/-- Multiplicity of `k_c ≥ N` bounded entire `C¹` weak solutions with energy `-c` generated by the
minimal `c`-connections of `\label{R:3}` (Sections 3.3 and 4.3). -/
theorem exists_pendulum_entire_multiplicity {N : ℕ} [NeZero N] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : ContDiff ℝ 1 V)
    (hpend : IsPendulumPotential V) {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) :
    ∃ k_c : ℕ, N ≤ k_c ∧ ∃ ξ : Fin k_c → EuclideanSpace ℝ (Fin N),
      (∀ i j : Fin k_c, i < j → ξ j ≠ ξ i ∧ ξ j ≠ -ξ i) ∧
      AddSubgroup.closure (Set.range ξ) = integerLattice N ∧
      ∃ q_c : Fin k_c → ℝ → EuclideanSpace ℝ (Fin N), ∃ R > 0, ∀ j : Fin k_c,
        let VcMinus := ⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumUnitCell V c ζ
        let VcPlus := ⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumUnitCell V c ζ
        ContDiff ℝ 1 (q_c j) ∧
          IsW1PhiCurve ϕ (q_c j) ∧
          IsWeakEulerLagrangeOn ϕ V ⊤ (q_c j) (deriv (q_c j)) ∧
          (∀ t : ℝ, energy ϕ V (q_c j) (deriv (q_c j)) t = -c) ∧
          (∀ t : ℝ, c ≤ V (q_c j t)) ∧
          (∀ t : ℝ, ‖q_c j t‖ ≤ 2 * R) ∧
          (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c j t) VcMinus < ε) ∧
          (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c j t) VcPlus < ε) := by
  obtain ⟨k_c, hk_ge, ξ, hξ_mem, hξ_not, hgen, hdist, α, ω, q, _, R, hR, hq⟩ :=
    exists_pendulum_multiplicity hϕ hV hpend hc
  refine ⟨k_c, hk_ge, ξ, hdist, hgen, fun j ↦ entireConnectingOrbit (α j) (ω j) (q j),
    R, hR, fun j ↦ ?_⟩
  have hsep := isSublevelSeparated_pendulumSubgroupMinus hV.continuous hpend hc
    (fun i ↦ (hξ_mem i).1) (hξ_not j)
  obtain ⟨hcd1, hW, hEL, hen, hpot, hM_prop, hdm, hdp⟩ :=
    (hq j).1.1.entireConnectingOrbit_properties hϕ hV hsep
  exact ⟨hcd1, hW, hEL, hen, hpot,
    hM_prop fun t ht ↦ (hq j).2.2.2 t (openInterval_subset_closedInterval (α j) (ω j) ht),
    hdm, hdp⟩

/-- When `c ∈ [0, c^*)` is a regular value of a pendulum potential `V`,
`exists_pendulum_multiplicity` yields `k_c ≥ N` pairwise geometrically distinct periodic
brake-orbit solutions oscillating between `pendulumUnitCell V c 0` and
`pendulumUnitCell V c (ξ j)`. -/
theorem exists_pendulum_brakeOrbit_multiplicity_of_regularValue {N : ℕ} [NeZero N]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : ContDiff ℝ 1 V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V))
    (hreg : ∀ x : EuclideanSpace ℝ (Fin N), V x = c → gradient V x ≠ 0) :
    ∃ k_c : ℕ, N ≤ k_c ∧ ∃ ξ : Fin k_c → EuclideanSpace ℝ (Fin N),
      (∀ i j : Fin k_c, i < j → ξ j ≠ ξ i ∧ ξ j ≠ -ξ i) ∧
      AddSubgroup.closure (Set.range ξ) = integerLattice N ∧
      ∃ a b : Fin k_c → ℝ, ∃ q_c : Fin k_c → ℝ → EuclideanSpace ℝ (Fin N),
        (∀ i j : Fin k_c, i ≠ j →
          ¬ AreLatticeTimeEquivalent (a i : EReal) (b i : EReal) (q_c i)
              (a j : EReal) (b j : EReal) (q_c j)) ∧
        ∃ R > 0, ∀ j : Fin k_c, a j < b j ∧
          Function.Periodic (q_c j) (2 * (b j - a j)) ∧
          ContDiff ℝ 1 (q_c j) ∧
          IsW1PhiCurve ϕ (q_c j) ∧
          IsWeakEulerLagrangeOn ϕ V ⊤ (q_c j) (deriv (q_c j)) ∧
          (∀ t : ℝ, energy ϕ V (q_c j) (deriv (q_c j)) t = -c) ∧
          (∀ t : ℝ, ‖q_c j t‖ ≤ 2 * R) ∧
          q_c j (a j) ∈ pendulumUnitCell V c 0 ∧
          q_c j (b j) ∈ pendulumUnitCell V c (ξ j) ∧
          deriv (q_c j) (a j) = 0 ∧
          deriv (q_c j) (b j) = 0 ∧
          (∀ t : ℝ, q_c j (a j - t) = q_c j (a j + t)) ∧
          (∀ t : ℝ, q_c j (b j - t) = q_c j (b j + t)) := by
  classical
  obtain ⟨k_c, hk_ge, ξ, hξ_mem, hξ_not, hgen, hdist, α, ω, q, hdistinct, R, hR, hq⟩ :=
    exists_pendulum_multiplicity hϕ hV hpend hc
  have hsep_all : ∀ j : Fin k_c, IsSublevelSeparated V c
      (⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumUnitCell V c ζ)
      (⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumUnitCell V c ζ) := fun j ↦
    isSublevelSeparated_pendulumSubgroupMinus hV.continuous hpend hc
      (fun i ↦ (hξ_mem i).1) (hξ_not j)
  have hfin : ∀ j : Fin k_c, ∃ a b : ℝ, a < b ∧ α j = (a : EReal) ∧ ω j = (b : EReal) := fun j ↦
    (hq j).1.1.isBrake_of_regularValue hϕ hV (hsep_all j) hreg
  choose a b hab hα hω using hfin
  let q_c : Fin k_c → ℝ → EuclideanSpace ℝ (Fin N) := fun j ↦ brakeOrbit (a j) (b j) (q j)
  refine ⟨k_c, hk_ge, ξ, hdist, hgen, a, b, q_c, fun i j hij heq ↦ hdistinct i j hij ?_,
    R, hR, fun j ↦ ?_⟩
  · have hrestr : ∀ {s : ℝ} (hs : s ∈ openInterval (a j : EReal) (b j : EReal))
        {u : ℝ} (hu : u ∈ openInterval (a i : EReal) (b i : EReal)),
        q_c j s = q j s ∧ q_c i u = q i u := fun {s} hs {u} hu ↦
      ⟨brakeOrbit_eq_on_Icc (hab j) (q j) (Ioo_subset_Icc_self (by simpa using hs)),
       brakeOrbit_eq_on_Icc (hab i) (q i) (Ioo_subset_Icc_self (by simpa using hu))⟩
    rw [hα i, hω i, hα j, hω j]
    rcases heq with ⟨τ, ζ, hζ, ⟨hI, hval⟩ | ⟨hI, hval⟩⟩
    · refine ⟨τ, ζ, hζ, Or.inl ⟨hI, fun t ht ↦ ?_⟩⟩
      obtain ⟨h1, h2⟩ := hrestr ht ((hI t).1 ht); rw [← h1, ← h2]; exact hval t ht
    · refine ⟨τ, ζ, hζ, Or.inr ⟨hI, fun t ht ↦ ?_⟩⟩
      obtain ⟨h1, h2⟩ := hrestr ht ((hI t).1 ht); rw [← h1, ← h2]; exact hval t ht
  · have hconn : IsCConnection ϕ V c
        (⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumUnitCell V c ζ)
        (⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumUnitCell V c ζ)
        (a j : EReal) (b j : EReal) (q j) := by
      simpa only [← hα j, ← hω j] using (hq j).1.1
    obtain ⟨_, hper, hcd1, hW, _, _, hEL, hen, _, _, ⟨_, _, hda, hdb⟩, hsym_L, hsym_R⟩ :=
      hconn.brake_properties hϕ hV (hsep_all j)
    have hcont_Icc : ContinuousOn (q j) (Icc (a j) (b j)) := by
      simpa [hα j, hω j, closedInterval_coe_coe] using (hq j).1.1.contDiffOn_one.continuousOn
    have hqa_cell : q j (a j) ∈ pendulumUnitCell V c 0 :=
      mem_pendulumUnitCell_of_tendsto_Ioo hV.continuous hpend hc.1 (integerLattice N).zero_mem
        (hab j) (left_mem_Icc.2 (hab j).le) hcont_Icc <| by
          have ht0 := (hq j).2.1; rw [hα j, rightAt_coe] at ht0
          exact ht0.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    have hqb_cell : q j (b j) ∈ pendulumUnitCell V c (ξ j) :=
      mem_pendulumUnitCell_of_tendsto_Ioo hV.continuous hpend hc.1 (hξ_mem j).1
        (hab j) (right_mem_Icc.2 (hab j).le) hcont_Icc <| by
          have htp := (hq j).2.2.1; rw [hω j, leftAt_coe] at htp
          exact htp.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)
    have hqa_eq := brakeOrbit_eq_on_Icc (hab j) (q j) (left_mem_Icc.2 (hab j).le)
    have hqb_eq := brakeOrbit_eq_on_Icc (hab j) (q j) (right_mem_Icc.2 (hab j).le)
    dsimp only [q_c]
    refine ⟨hab j, hper, hcd1, hW, hEL, hen, fun t ↦ ?_,
      by rwa [hqa_eq], by rwa [hqb_eq], hda, hdb, hsym_L, hsym_R⟩
    have hmem : brakeOrbit (a j) (b j) (q j) t ∈ Set.range (brakeOrbit (a j) (b j) (q j)) :=
      ⟨t, rfl⟩
    rw [range_brakeOrbit (hab j) (q j)] at hmem
    rcases hmem with ⟨s, hs, hsq⟩
    rw [← hsq]
    exact (hq j).2.2.2 s (by simpa [hα j, hω j, closedInterval_coe_coe] using hs)

end Multiplicity

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness for `IsPendulumPotential`: `V x = ∑ i, (sin (π * x i)) ^ 2` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isPendulumPotential_sin_sq (d : ℕ) :
    IsPendulumPotential
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (Real.sin (Real.pi * x i)) ^ 2) := by
  refine isPendulumPotential_iff.2 ⟨fun x ξ hξ ↦ ?_,
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun x ↦ ?_⟩
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := hξ i
    have hadd : (x + ξ) i = x i + ξ i := rfl
    rw [hadd, mul_add, hk, mul_comm Real.pi (k : ℝ), Real.sin_add_int_mul_pi, mul_pow,
      ← zpow_natCast, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast, neg_one_sq,
      one_zpow, one_mul]
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, mem_integerLattice_iff]
    refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (sq_eq_zero_iff.1 (h i (Finset.mem_univ i)))
      exact ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
    · obtain ⟨k, hk⟩ := h i
      have hsin : Real.sin (Real.pi * x i) = 0 :=
        Real.sin_eq_zero_iff.2 ⟨k, by rw [hk, mul_comm]⟩
      simp [hsin]

private lemma contDiff_sin_sq (d : ℕ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (Real.sin (Real.pi * x i)) ^ 2) :=
  (ContDiff.sum fun i _ ↦
    (Real.contDiff_sin.comp (contDiff_const.mul (EuclideanSpace.proj i).contDiff)).pow 2).of_le
      le_top

/-- Negative witness for `IsPendulumPotential`: `V x = ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`
(`d ≥ 1`) fails both `ℤ^d`-periodicity and the lattice zero-locus condition. -/
theorem not_isPendulumPotential_norm_sq (d : ℕ) [NeZero d] :
    ¬ IsPendulumPotential (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := fun hpend ↦ by
  have h0 := hpend.eq_zero_iff.2 (basisVec_mem_integerLattice 0)
  rw [show ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 by simp] at h0; norm_num at h0

/-- Active witness on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) exercising `pendulumThreshold_pos`,
`isSublevelSeparated_pendulumUnitCell`, and `hasBoundedMinimization_pendulumUnitCell`. -/
theorem pendulum_sin_sq_witness (d : ℕ) [NeZero d] :
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∑ i : Fin d, (Real.sin (Real.pi * x i)) ^ 2
    0 < pendulumThreshold V ∧
      ∃ R > 0,
        let ZMinus : Set (EuclideanSpace ℝ (Fin d)) := {0}
        let ZPlus : Set (EuclideanSpace ℝ (Fin d)) :=
          (integerLattice d : Set (EuclideanSpace ℝ (Fin d))) \ ZMinus
        let VcMinus := ⋃ ξ ∈ ZMinus, pendulumUnitCell V 0 ξ
        let VcPlus := ⋃ ξ ∈ ZPlus, pendulumUnitCell V 0 ξ
        IsSublevelSeparated V 0 VcMinus VcPlus ∧
          HasBoundedMinimization (actionFun (fun s ↦ 1 + s ^ 2) V 0)
            (admissibleSet (fun s ↦ 1 + s ^ 2) V 0 VcMinus VcPlus) R := by
  intro V
  have hV_cd := contDiff_sin_sq d
  have hpend := isPendulumPotential_sin_sq d
  have hthresh := pendulumThreshold_pos hV_cd.continuous hpend
  have hc : (0 : ℝ) ∈ Set.Ico 0 (pendulumThreshold V) := ⟨le_rfl, hthresh⟩
  obtain ⟨R, hR, hbm⟩ := hasBoundedMinimization_pendulumUnitCell
    isQuasilinearProfile_one_add_sq hV_cd.continuous hpend hc
  have hZM_sub : ({0} : Set (EuclideanSpace ℝ (Fin d))) ⊆ integerLattice d := fun x hx ↦
    (Set.mem_singleton_iff.1 hx) ▸ (integerLattice d).zero_mem
  have he0_ne : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ≠ 0 :=
    fun h ↦ by have hn := congrArg norm h; simp at hn
  have hZM_ne : ({0} : Set (EuclideanSpace ℝ (Fin d))) ≠ integerLattice d := fun h ↦
    he0_ne (Set.mem_singleton_iff.1 (h ▸ basisVec_mem_integerLattice 0))
  obtain ⟨hsep, _, _, _⟩ := isSublevelSeparated_pendulumUnitCell hV_cd.continuous hpend hc
    disjoint_sdiff_self_right (Set.union_sdiff_cancel hZM_sub) ⟨0, Set.mem_singleton 0⟩
    ⟨EuclideanSpace.single (0 : Fin d) 1, basisVec_mem_integerLattice 0,
      fun hm ↦ he0_ne (Set.mem_singleton_iff.1 hm)⟩
  exact ⟨hthresh, R, hR, hsep, hbm {0} (Set.mem_singleton 0) hZM_sub hZM_ne fun ξ hξ η hη ↦ by
    rw [Set.mem_singleton_iff.1 hξ, Set.mem_singleton_iff.1 hη, add_zero]
    exact Set.mem_singleton 0⟩

/-- End-to-end multiplicity witness exercising `exists_pendulum_multiplicity` and geometric
distinctness (`AreLatticeTimeEquivalent`) on `V x = ∑ i, (sin (π * x i)) ^ 2` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem pendulum_sin_sq_multiplicity_witness (d : ℕ) [NeZero d] :
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∑ i : Fin d, (Real.sin (Real.pi * x i)) ^ 2
    ∃ k_c : ℕ, d ≤ k_c ∧ ∃ ξ : Fin k_c → EuclideanSpace ℝ (Fin d),
      (∀ i j : Fin k_c, i < j → ξ j ≠ ξ i ∧ ξ j ≠ -ξ i) ∧
      AddSubgroup.closure (Set.range ξ) = integerLattice d ∧
      ∃ α ω : Fin k_c → EReal, ∃ q : Fin k_c → ℝ → EuclideanSpace ℝ (Fin d),
        (∀ i j : Fin k_c, i ≠ j → ¬ AreLatticeTimeEquivalent (α i) (ω i) (q i) (α j) (ω j) (q j)) ∧
        ∀ j : Fin k_c,
          IsMinimalCConnection (fun s ↦ 1 + s ^ 2) V 0
            (⋃ ζ ∈ (pendulumSubgroupMinus ξ j : Set _), pendulumUnitCell V 0 ζ)
            (⋃ ζ ∈ pendulumComplementPlus ξ j, pendulumUnitCell V 0 ζ) (α j) (ω j) (q j) := by
  intro V
  have hV_cd := contDiff_sin_sq d
  have hpend := isPendulumPotential_sin_sq d
  have hc : (0 : ℝ) ∈ Set.Ico 0 (pendulumThreshold V) :=
    ⟨le_rfl, pendulumThreshold_pos hV_cd.continuous hpend⟩
  obtain ⟨k_c, hk_ge, ξ, _, _, hgen, hdist, α, ω, q, hdistinct, _, _, hq⟩ :=
    exists_pendulum_multiplicity (V := V) isQuasilinearProfile_one_add_sq hV_cd hpend hc
  exact ⟨k_c, hk_ge, ξ, hdist, hgen, α, ω, q, hdistinct, fun j ↦ (hq j).1⟩

private lemma four_mul_sq_le_sin_pi_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * t ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
  have h1 : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
  have h2 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin h1 h2
  have hlhs : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
  rw [hlhs] at hj
  have hsin_abs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at hj ⊢
      exact (abs_of_nonneg (by linarith)).symm
    · rw [abs_of_neg h0] at hj ⊢
      rw [show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg] at hj ⊢
      exact (abs_of_nonpos (by linarith)).symm
  rw [hsin_abs] at hj
  have hsq : (2 * |t|) ^ 2 ≤ |Real.sin (Real.pi * t)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj 2
  nlinarith [sq_abs t, sq_abs (Real.sin (Real.pi * t))]

private lemma one_le_pendulumThreshold_sin_sq (d : ℕ) [NeZero d] :
    1 ≤ pendulumThreshold
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (Real.sin (Real.pi * x i)) ^ 2) := by
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin d, (Real.sin (Real.pi * x i)) ^ 2
  have hpend := isPendulumPotential_sin_sq d
  let x₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hx₀ : 1 / 2 ≤ Metric.infDist x₀ (integerLattice d) :=
    (Metric.le_infDist ⟨0, (integerLattice d).zero_mem⟩).2 fun ξ hξ ↦ by
      obtain ⟨k, hk⟩ := hξ 0
      have h1 : (1 : ℝ) ≤ |(1 : ℝ) - 2 * (k : ℝ)| :=
        by exact_mod_cast Int.one_le_abs (by omega : (1 : ℤ) - 2 * k ≠ 0)
      have hdiff : 1 / 2 ≤ |x₀ 0 - ξ 0| := by
        rw [show x₀ 0 = 1 / 2 by simp [x₀], hk,
          show (1 / 2 : ℝ) - (k : ℝ) = ((1 : ℝ) - 2 * (k : ℝ)) / 2 by ring, abs_div, abs_two]
        linarith
      have hpi : |x₀ 0 - ξ 0| ≤ ‖x₀ - ξ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₀ - ξ) 0
      exact hdiff.trans (hpi.trans_eq (dist_eq_norm x₀ ξ).symm)
  rw [pendulumThreshold_def]
  refine le_csInf ⟨V x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ (⌊x i + 1 / 2⌋ : ℝ))
  have hz : z ∈ integerLattice d := fun i ↦ ⟨⌊x i + 1 / 2⌋, rfl⟩
  let y : EuclideanSpace ℝ (Fin d) := x - z
  have hy_abs : ∀ i : Fin d, |y i| ≤ 1 / 2 := fun i ↦ by
    have hlo := Int.floor_le (x i + 1 / 2)
    have hhi := Int.lt_floor_add_one (x i + 1 / 2)
    have hyi : y i = x i - (⌊x i + 1 / 2⌋ : ℝ) := rfl
    rw [abs_le, hyi]; exact ⟨by linarith, by linarith⟩
  have hy_norm : 1 / 2 ≤ ‖y‖ := by
    have h1 := hx.trans (Metric.infDist_le_dist_of_mem hz)
    rwa [dist_eq_norm] at h1
  have hy_sq : 1 / 4 ≤ ∑ i : Fin d, (y i) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg y]
  have hVx : V x = V y := by
    rw [show x = y + z by dsimp [y]; abel]
    exact hpend.periodic y hz
  change 1 ≤ V x
  rw [hVx]
  have hsum : 4 * ∑ i : Fin d, (y i) ^ 2 ≤ ∑ i : Fin d, (Real.sin (Real.pi * y i)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ four_mul_sq_le_sin_pi_sq (hy_abs i)
  dsimp [V]
  linarith

/-- Active witness exercising `exists_pendulum_entire_multiplicity` (at `c = 0`) and
`exists_pendulum_brakeOrbit_multiplicity_of_regularValue` (at the regular energy level `c = 1 / 2`)
on `V x = ∑ i, (sin (π * x i)) ^ 2` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem pendulum_sin_sq_entire_and_brake_witness (d : ℕ) [NeZero d] :
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∑ i : Fin d, (Real.sin (Real.pi * x i)) ^ 2
    (∃ k₀ : ℕ, d ≤ k₀ ∧ ∃ q₀ : Fin k₀ → ℝ → EuclideanSpace ℝ (Fin d), ∀ j : Fin k₀,
      ContDiff ℝ 1 (q₀ j) ∧ IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) V ⊤ (q₀ j) (deriv (q₀ j)) ∧
      ∀ t : ℝ, energy (fun s ↦ 1 + s ^ 2) V (q₀ j) (deriv (q₀ j)) t = 0) ∧
    (∃ k₁ : ℕ, d ≤ k₁ ∧ ∃ a b : Fin k₁ → ℝ, ∃ q₁ : Fin k₁ → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ i j : Fin k₁, i ≠ j →
        ¬ AreLatticeTimeEquivalent (a i : EReal) (b i : EReal) (q₁ i)
            (a j : EReal) (b j : EReal) (q₁ j)) ∧
      ∀ j : Fin k₁, a j < b j ∧ Function.Periodic (q₁ j) (2 * (b j - a j)) ∧
        ContDiff ℝ 1 (q₁ j) ∧ IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) V ⊤ (q₁ j) (deriv (q₁ j)) ∧
        ∀ t : ℝ, energy (fun s ↦ 1 + s ^ 2) V (q₁ j) (deriv (q₁ j)) t = -(1 / 2)) := by
  intro V
  have hϕ := isQuasilinearProfile_one_add_sq
  have hV_cd : ContDiff ℝ 1 V := contDiff_sin_sq d
  have hpend := isPendulumPotential_sin_sq d
  have hthresh1 := one_le_pendulumThreshold_sin_sq d
  have hc0 : (0 : ℝ) ∈ Set.Ico 0 (pendulumThreshold V) := ⟨le_rfl, by linarith⟩
  have hc1 : (1 / 2 : ℝ) ∈ Set.Ico 0 (pendulumThreshold V) := ⟨by norm_num, by linarith⟩
  have hreg : ∀ x : EuclideanSpace ℝ (Fin d), V x = (1 / 2 : ℝ) → gradient V x ≠ 0 := by
    intro x hVx hg0
    have hterm_deriv : HasFDerivAt V
        (∑ j : Fin d, (2 * Real.pi * Real.sin (Real.pi * x j) * Real.cos (Real.pi * x j)) •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
      dsimp only [V]
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.pi * y j)
          (Real.pi • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x :=
        hproj.const_mul Real.pi
      have hsin := (Real.hasDerivAt_sin (Real.pi * x j)).comp_hasFDerivAt x hlin
      have hsq_d := (hasDerivAt_pow 2 (Real.sin (Real.pi * x j))).comp_hasFDerivAt x hsin
      refine hsq_d.congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    have h01 : ∀ j : Fin d,
        (Real.sin (Real.pi * x j)) ^ 2 = 0 ∨ (Real.sin (Real.pi * x j)) ^ 2 = 1 := fun j ↦ by
      have hf := (hasGradientAt_iff_hasFDerivAt.1 (hV_cd.differentiable one_ne_zero x).hasGradientAt
        ).unique hterm_deriv
      have happ := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single j 1)) hf
      simp only [InnerProductSpace.toDual_apply_apply, hg0, inner_zero_left,
        sum_apply, smul_apply, smul_eq_mul] at happ
      have hsum_eq : (∑ k : Fin d,
          2 * Real.pi * Real.sin (Real.pi * x k) * Real.cos (Real.pi * x k) *
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
              (EuclideanSpace.single j (1 : ℝ))) =
          2 * Real.pi * Real.sin (Real.pi * x j) * Real.cos (Real.pi * x j) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj_not; exact absurd (Finset.mem_univ j) hj_not
      rw [hsum_eq] at happ
      have hsc : Real.sin (Real.pi * x j) * Real.cos (Real.pi * x j) = 0 := by
        have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        exact mul_left_cancel₀ h2pi (by linarith)
      rcases mul_eq_zero.1 hsc with hs | hc_zero
      · exact Or.inl (by simp [hs])
      · refine Or.inr ?_
        have hcs := Real.sin_sq_add_cos_sq (Real.pi * x j)
        rw [hc_zero] at hcs; linarith
    classical
    have hnat : V x = ((Finset.univ.filter fun j : Fin d ↦
        (Real.sin (Real.pi * x j)) ^ 2 = 1).card : ℝ) := by
      dsimp only [V]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases h01 j with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hnat] at hVx
    have hint : (2 : ℤ) * ((Finset.univ.filter fun j : Fin d ↦
        (Real.sin (Real.pi * x j)) ^ 2 = 1).card : ℤ) = 1 := by
      exact_mod_cast show (2 : ℝ) * ((Finset.univ.filter fun j : Fin d ↦
        (Real.sin (Real.pi * x j)) ^ 2 = 1).card : ℝ) = 1 by linarith
    omega
  obtain ⟨k₀, hk₀, _, _, _, q₀, _, _, hq₀⟩ :=
    exists_pendulum_entire_multiplicity hϕ hV_cd hpend hc0
  obtain ⟨k₁, hk₁, _, _, _, a, b, q₁, hdist₁, _, _, hq₁⟩ :=
    exists_pendulum_brakeOrbit_multiplicity_of_regularValue hϕ hV_cd hpend hc1 hreg
  exact ⟨⟨k₀, hk₀, q₀, fun j ↦ ⟨(hq₀ j).1, (hq₀ j).2.2.1,
      fun t ↦ by simpa using (hq₀ j).2.2.2.1 t⟩⟩,
    ⟨k₁, hk₁, a, b, q₁, hdist₁,
      fun j ↦ ⟨(hq₁ j).1, (hq₁ j).2.1, (hq₁ j).2.2.1, (hq₁ j).2.2.2.2.1, (hq₁ j).2.2.2.2.2.1⟩⟩⟩

end Witnesses

end Papers.arxiv_2606_22031
