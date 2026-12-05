module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2609_10179.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.DiscreteSubset

/-!
# Local Extrema Classification, Stationary-Point Isolation, and Normalized Reduction

Classification of stationary points of `sqDist` into simple local extrema and stationary
inflection points, isolation and finiteness of `stationarySet`, rigid-motion and reversal
reduction of any proper no-inflection clothoid segment to standard form (`p₀ = 0`, `θ₀ = 0`,
`k > 0`, `k₀ ≥ 0`), and terminal extension to tangent-angle variation `2 * π`.

## Main declarations

- **Strict local extrema & inflection exclusion**: `IsStrictLocalMaxOn` (building on canonical
  `Optimization.IsStrictLocalMinOn`), `not_isLocalMinOn_of_sqDistSecondDeriv_eq_zero`,
  `not_isLocalMaxOn_of_sqDistSecondDeriv_eq_zero`, `sqDistSecondDeriv_pos_of_isLocalMinOn`,
  `sqDistSecondDeriv_neg_of_isLocalMaxOn`.
- **Isolation & finiteness**: `isolated_stationary`, `exists_Ioo_isolated_stationary`,
  `finite_stationarySet`.
- **Normalization & terminal extension**: `exists_normalized_reduction`, `sTwoPi`,
  `angle_sTwoPi`, `le_sTwoPi_of_angle_le`, `stationarySet_ncard_le_sTwoPi`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179), Section 3
(`\label{sec:main}`, L153-L172):
- Simple/isolated extrema, stationary inflections, and alternation background (`L153-L157`):
  `sqDistSecondDeriv_pos_of_isLocalMinOn`, `sqDistSecondDeriv_neg_of_isLocalMaxOn`,
  `not_isLocalMinOn_of_sqDistSecondDeriv_eq_zero`,
  `not_isLocalMaxOn_of_sqDistSecondDeriv_eq_zero`, `isolated_stationary`, `finite_stationarySet`.
- General normalization (`k ≠ 0` to `p₀ = 0, θ₀ = 0, k > 0, k₀ ≥ 0`) and terminal extension to
  `Δθ = 2π` (`L160-L166`): `exists_normalized_reduction`, `sTwoPi`, `stationarySet_ncard_le_sTwoPi`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2609_10179

/-! ### 1. Strict Local Extrema and Stationary Inflection Exclusion -/

/-- `s ∈ S` is a strict local maximum of `f` on `S`. -/
def IsStrictLocalMaxOn (f : ℝ → ℝ) (S : Set ℝ) (s : ℝ) : Prop :=
  Optimization.IsStrictLocalMinOn (fun t ↦ -f t) S s

/-- Definitional unfolding of `IsStrictLocalMaxOn`. -/
theorem isStrictLocalMaxOn_def (f : ℝ → ℝ) (S : Set ℝ) (s : ℝ) :
    IsStrictLocalMaxOn f S s = Optimization.IsStrictLocalMinOn (fun t ↦ -f t) S s := by rfl

@[simp]
theorem isStrictLocalMaxOn_iff (f : ℝ → ℝ) (S : Set ℝ) (s : ℝ) :
    IsStrictLocalMaxOn f S s ↔ s ∈ S ∧ ∀ᶠ t in 𝓝 s, t ∈ S → t ≠ s → f t < f s := by
  rw [isStrictLocalMaxOn_def, Optimization.isStrictLocalMinOn_iff]
  simp only [neg_lt_neg_iff]

/-- A strict local maximum on `S` belongs to `S`. -/
theorem IsStrictLocalMaxOn.mem {f : ℝ → ℝ} {S : Set ℝ} {s : ℝ}
    (h : IsStrictLocalMaxOn f S s) : s ∈ S :=
  Optimization.IsStrictLocalMinOn.mem h

/-- A strict local maximum on `S` is a local maximum on `S`. -/
theorem IsStrictLocalMaxOn.isLocalMaxOn {f : ℝ → ℝ} {S : Set ℝ} {s : ℝ}
    (h : IsStrictLocalMaxOn f S s) : IsLocalMaxOn f S s := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  have hm := (isStrictLocalMaxOn_iff f S s).mp h
  filter_upwards [hm.2] with t ht htS
  by_cases hts : t = s
  · simp [hts]
  · exact (ht htS hts).le

private lemma eventually_ne_zero_of_hasDerivAt_eq_zero {g : ℝ → ℝ} {g' s : ℝ}
    (hg : HasDerivAt g g' s) (hgs : g s = 0) (hg' : g' ≠ 0) :
    ∀ᶠ t in 𝓝[≠] s, g t ≠ 0 := by
  have hne : ∀ᶠ t in 𝓝[≠] s, slope g s t ≠ 0 :=
    hg.tendsto_slope.eventually (isOpen_ne.mem_nhds hg')
  filter_upwards [hne] with t ht hgt
  exact ht (by simp [slope_def_field, hgt, hgs])

private lemma eventually_sign_of_hasDerivAt_pos {g : ℝ → ℝ} {g' s : ℝ}
    (hg : HasDerivAt g g' s) (hgs : g s = 0) (hg' : 0 < g') :
    ∀ᶠ t in 𝓝 s, (t < s → g t < 0) ∧ (s < t → 0 < g t) := by
  have hpos : ∀ᶠ t in 𝓝 s, t ≠ s → 0 < slope g s t :=
    eventually_nhdsWithin_iff.mp (hg.tendsto_slope.eventually (Ioi_mem_nhds hg'))
  filter_upwards [hpos] with t ht
  constructor
  · intro hts
    have hslope := ht hts.ne
    rw [slope_def_field, hgs, sub_zero, div_pos_iff] at hslope
    rcases hslope with ⟨_, _⟩ | ⟨hgt, _⟩
    · linarith
    · exact hgt
  · intro hst
    have hslope := ht hst.ne'
    rw [slope_def_field, hgs, sub_zero, div_pos_iff] at hslope
    rcases hslope with ⟨hgt, _⟩ | ⟨_, _⟩
    · exact hgt
    · linarith

private lemma strictMonoOn_near_inflection_of_pos {f f' f'' : ℝ → ℝ} {f'''s s : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : HasDerivAt f'' f'''s s) (hs₁ : f' s = 0) (hs₂ : f'' s = 0) (h3 : 0 < f'''s) :
    ∃ δ > 0, (∀ t ∈ Set.Ioo (s - δ) s, f' t ≠ 0) ∧
      (∀ t ∈ Set.Ioo s (s + δ), f' t ≠ 0) ∧
      StrictMonoOn f (Set.Ioo (s - δ) (s + δ)) := by
  have hc_f : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hc_f' : Continuous f' := continuous_iff_continuousAt.mpr fun x ↦ (hf' x).continuousAt
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_sign_of_hasDerivAt_pos hf'' hs₂ h3)
  have hf'_pos : ∀ x ∈ Set.Ioo (s - δ) (s + δ), x ≠ s → 0 < f' x := by
    intro x hx hxs
    rcases lt_or_gt_of_ne hxs with hlt | hgt
    · have hsa := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x s) hc_f'.continuousOn
        (fun y _ ↦ (hf' y).hasDerivWithinAt) fun y hy ↦ by
          rw [interior_Icc] at hy
          exact (hδ_prop (by
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩)).1
            hy.2
      have := hsa ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt; linarith
    · have hsm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s x) hc_f'.continuousOn
        (fun y _ ↦ (hf' y).hasDerivWithinAt) fun y hy ↦ by
          rw [interior_Icc] at hy
          exact (hδ_prop (by
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hx.2, hy.2]⟩)).2
            hy.1
      have := hsm ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt; linarith
  refine ⟨δ, hδ,
    fun t ht ↦ (hf'_pos t ⟨ht.1, ht.2.trans (lt_add_of_pos_right s hδ)⟩ ht.2.ne).ne',
    fun t ht ↦ (hf'_pos t ⟨(sub_lt_self s hδ).trans ht.1, ht.2⟩ ht.1.ne').ne', ?_⟩
  have hsm_left := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc (s - δ) s) hc_f.continuousOn
    (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ by
      rw [interior_Ioc] at hx
      exact hf'_pos x ⟨hx.1, hx.2.trans (lt_add_of_pos_right s hδ)⟩ hx.2.ne
  have hsm_right := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico s (s + δ)) hc_f.continuousOn
    (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ by
      rw [interior_Ico] at hx
      exact hf'_pos x ⟨(sub_lt_self s hδ).trans hx.1, hx.2⟩ hx.1.ne'
  intro a ha b hb hab
  rcases lt_trichotomy a s with has | ha_eq | hsa
  · rcases le_or_gt b s with hbs | hsb
    · exact hsm_left ⟨ha.1, has.le⟩ ⟨hb.1, hbs⟩ hab
    · exact (hsm_left ⟨ha.1, has.le⟩ ⟨sub_lt_self s hδ, le_rfl⟩ has).trans
        (hsm_right ⟨le_rfl, lt_add_of_pos_right s hδ⟩ ⟨hsb.le, hb.2⟩ hsb)
  · rw [ha_eq] at hab ⊢
    exact hsm_right ⟨le_rfl, lt_add_of_pos_right s hδ⟩ ⟨hab.le, hb.2⟩ hab
  · exact hsm_right ⟨hsa.le, ha.2⟩ ⟨(hsa.trans hab).le, hb.2⟩ hab

private lemma sqDist_strictMono_or_strictAnti_near_inflection
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k s : ℝ} (hk : k ≠ 0)
    (hs₁ : sqDistDeriv p₀ θ₀ k₀ k q s = 0)
    (hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0) :
    ∃ δ > 0, (∀ t ∈ Set.Ioo (s - δ) s, sqDistDeriv p₀ θ₀ k₀ k q t ≠ 0) ∧
      (∀ t ∈ Set.Ioo s (s + δ), sqDistDeriv p₀ θ₀ k₀ k q t ≠ 0) ∧
      (StrictMonoOn (sqDist p₀ θ₀ k₀ k q) (Set.Ioo (s - δ) (s + δ)) ∨
        StrictAntiOn (sqDist p₀ θ₀ k₀ k q) (Set.Ioo (s - δ) (s + δ))) := by
  have hκ := curvature_ne_zero_of_sqDistSecondDeriv_eq_zero hs₂
  obtain ⟨hD3_eq, _⟩ := sqDistThirdDeriv_eq_of_eq_zero hs₁ hs₂ hκ
  have hD3_ne : sqDistThirdDeriv p₀ θ₀ k₀ k q s ≠ 0 := by
    rw [hD3_eq]; exact div_ne_zero (neg_ne_zero.mpr hk) hκ
  rcases lt_or_gt_of_ne hD3_ne with hD3_neg | hD3_pos
  · obtain ⟨δ, hδ, hleft, hright, hsm⟩ := strictMonoOn_near_inflection_of_pos
      (fun x ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).neg)
      (fun x ↦ (hasDerivAt_sqDistDeriv p₀ θ₀ k₀ k q x).neg)
      (hasDerivAt_sqDistSecondDeriv p₀ θ₀ k₀ k q s).neg
      (by simp [hs₁]) (by simp [hs₂]) (neg_pos.mpr hD3_neg)
    exact ⟨δ, hδ, fun t ht ↦ neg_ne_zero.mp (hleft t ht),
      fun t ht ↦ neg_ne_zero.mp (hright t ht),
      Or.inr fun _ ha _ hb hab ↦ neg_lt_neg_iff.mp (hsm ha hb hab)⟩
  · obtain ⟨δ, hδ, hleft, hright, hsm⟩ := strictMonoOn_near_inflection_of_pos
      (hasDerivAt_sqDist p₀ θ₀ k₀ k q) (hasDerivAt_sqDistDeriv p₀ θ₀ k₀ k q)
      (hasDerivAt_sqDistSecondDeriv p₀ θ₀ k₀ k q s) hs₁ hs₂ hD3_pos
    exact ⟨δ, hδ, hleft, hright, Or.inl hsm⟩

private lemma not_isLocalMin_of_strictMono_or_strictAnti {f : ℝ → ℝ} {s δ : ℝ} (hδ : 0 < δ)
    (h : StrictMonoOn f (Set.Ioo (s - δ) (s + δ)) ∨
      StrictAntiOn f (Set.Ioo (s - δ) (s + δ))) : ¬ IsLocalMin f s := by
  intro hmin
  obtain ⟨ε, hε, hε_min⟩ := Metric.eventually_nhds_iff.mp hmin
  set r := min (δ / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt_ε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  rcases h with hmono | hanti
  · have hlt := hmono ⟨by linarith, by linarith⟩ ⟨sub_lt_self s hδ, lt_add_of_pos_right s hδ⟩
      (by linarith : s - r < s)
    have hle := hε_min (by
      rw [Real.dist_eq, show s - r - s = -r by ring, abs_neg, abs_of_pos hr_pos]; exact hr_lt_ε)
    linarith
  · have hlt := hanti ⟨sub_lt_self s hδ, lt_add_of_pos_right s hδ⟩ ⟨by linarith, by linarith⟩
      (by linarith : s < s + r)
    have hle := hε_min (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr_lt_ε)
    linarith

/-- A stationary inflection point (`D'(s) = 0` and `D''(s) = 0`) of a proper clothoid (`k ≠ 0`)
cannot be a local minimum of `sqDist`. -/
theorem not_isLocalMin_of_sqDistSecondDeriv_eq_zero
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k s : ℝ} (hk : k ≠ 0)
    (hs₁ : sqDistDeriv p₀ θ₀ k₀ k q s = 0)
    (hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0) :
    ¬ IsLocalMin (sqDist p₀ θ₀ k₀ k q) s := by
  obtain ⟨δ, hδ, _, _, h⟩ := sqDist_strictMono_or_strictAnti_near_inflection hk hs₁ hs₂
  exact not_isLocalMin_of_strictMono_or_strictAnti hδ h

/-- A stationary inflection point (`D'(s) = 0` and `D''(s) = 0`) of a proper clothoid (`k ≠ 0`)
cannot be a local maximum of `sqDist`. -/
theorem not_isLocalMax_of_sqDistSecondDeriv_eq_zero
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k s : ℝ} (hk : k ≠ 0)
    (hs₁ : sqDistDeriv p₀ θ₀ k₀ k q s = 0)
    (hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0) :
    ¬ IsLocalMax (sqDist p₀ θ₀ k₀ k q) s := by
  intro hmax
  obtain ⟨δ, hδ, _, _, h⟩ := sqDist_strictMono_or_strictAnti_near_inflection hk hs₁ hs₂
  have hneg : StrictMonoOn (fun t ↦ -sqDist p₀ θ₀ k₀ k q t) (Set.Ioo (s - δ) (s + δ)) ∨
      StrictAntiOn (fun t ↦ -sqDist p₀ θ₀ k₀ k q t) (Set.Ioo (s - δ) (s + δ)) :=
    h.elim (fun hm ↦ Or.inr fun _ ha _ hb hab ↦ neg_lt_neg (hm ha hb hab))
      (fun ha ↦ Or.inl fun _ ha' _ hb' hab ↦ neg_lt_neg (ha ha' hb' hab))
  exact not_isLocalMin_of_strictMono_or_strictAnti hδ hneg hmax.neg

/-- An interior stationary inflection point `s ∈ (0, L)` cannot be a local minimum of `sqDist` on
`[0, L]` when `k ≠ 0`. -/
theorem not_isLocalMinOn_of_sqDistSecondDeriv_eq_zero
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s : ℝ} (hk : k ≠ 0) (hs : s ∈ Set.Ioo 0 L)
    (hs₁ : sqDistDeriv p₀ θ₀ k₀ k q s = 0)
    (hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0) :
    ¬ IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s := fun hmin ↦
  not_isLocalMin_of_sqDistSecondDeriv_eq_zero hk hs₁ hs₂
    (hmin.isLocalMin (mem_nhds_iff.mpr ⟨Set.Ioo 0 L, Set.Ioo_subset_Icc_self, isOpen_Ioo, hs⟩))

/-- An interior stationary inflection point `s ∈ (0, L)` cannot be a local maximum of `sqDist` on
`[0, L]` when `k ≠ 0`. -/
theorem not_isLocalMaxOn_of_sqDistSecondDeriv_eq_zero
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s : ℝ} (hk : k ≠ 0) (hs : s ∈ Set.Ioo 0 L)
    (hs₁ : sqDistDeriv p₀ θ₀ k₀ k q s = 0)
    (hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0) :
    ¬ IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s := fun hmax ↦
  not_isLocalMax_of_sqDistSecondDeriv_eq_zero hk hs₁ hs₂
    (hmax.isLocalMax (mem_nhds_iff.mpr ⟨Set.Ioo 0 L, Set.Ioo_subset_Icc_self, isOpen_Ioo, hs⟩))

/-- At an interior local minimum on `[0, L]`, `sqDistDeriv` vanishes. -/
theorem sqDistDeriv_eq_zero_of_isLocalMinOn
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s : ℝ} (hs : s ∈ Set.Ioo 0 L)
    (hmin : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s) :
    sqDistDeriv p₀ θ₀ k₀ k q s = 0 :=
  (hmin.isLocalMin (mem_nhds_iff.mpr
    ⟨Set.Ioo 0 L, Set.Ioo_subset_Icc_self, isOpen_Ioo, hs⟩)).hasDerivAt_eq_zero
    (hasDerivAt_sqDist p₀ θ₀ k₀ k q s)

/-- At an interior local maximum on `[0, L]`, `sqDistDeriv` vanishes. -/
theorem sqDistDeriv_eq_zero_of_isLocalMaxOn
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s : ℝ} (hs : s ∈ Set.Ioo 0 L)
    (hmax : IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s) :
    sqDistDeriv p₀ θ₀ k₀ k q s = 0 :=
  (hmax.isLocalMax (mem_nhds_iff.mpr
    ⟨Set.Ioo 0 L, Set.Ioo_subset_Icc_self, isOpen_Ioo, hs⟩)).hasDerivAt_eq_zero
    (hasDerivAt_sqDist p₀ θ₀ k₀ k q s)

private lemma secondDeriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {f''s s : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f''s s)
    (hs₁ : f' s = 0) (hmin : IsLocalMin f s) : 0 ≤ f''s := by
  by_contra! hneg
  have hc_f : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hsign := eventually_sign_of_hasDerivAt_pos hf'.neg (by simp [hs₁]) (neg_pos.mpr hneg)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hsign.and hmin)
  have hsa := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s (s + δ / 2)) hc_f.continuousOn
    (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx
      have hdist : dist x s < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
      have h1 := (hδ_prop hdist).1.2 hx.1; rw [Pi.neg_apply] at h1; linarith
  have hlt := hsa ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (lt_add_of_pos_right s (half_pos hδ))
  have hle := (hδ_prop (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2
  linarith

/-- At an interior local minimum on `[0, L]` of a proper clothoid (`k ≠ 0`),
`0 < sqDistSecondDeriv`. -/
theorem sqDistSecondDeriv_pos_of_isLocalMinOn
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s : ℝ} (hk : k ≠ 0) (hs : s ∈ Set.Ioo 0 L)
    (hmin : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s) :
    0 < sqDistSecondDeriv p₀ θ₀ k₀ k q s := by
  have hs₁ := sqDistDeriv_eq_zero_of_isLocalMinOn hs hmin
  have hs₂_ne : sqDistSecondDeriv p₀ θ₀ k₀ k q s ≠ 0 := fun hs₂ ↦
    not_isLocalMinOn_of_sqDistSecondDeriv_eq_zero hk hs hs₁ hs₂ hmin
  exact lt_of_le_of_ne
    (secondDeriv_nonneg_of_isLocalMin (hasDerivAt_sqDist p₀ θ₀ k₀ k q)
      (hasDerivAt_sqDistDeriv p₀ θ₀ k₀ k q s) hs₁
      (hmin.isLocalMin (mem_nhds_iff.mpr ⟨Set.Ioo 0 L, Set.Ioo_subset_Icc_self, isOpen_Ioo, hs⟩)))
    hs₂_ne.symm

/-- At an interior local maximum on `[0, L]` of a proper clothoid (`k ≠ 0`),
`sqDistSecondDeriv < 0`. -/
theorem sqDistSecondDeriv_neg_of_isLocalMaxOn
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s : ℝ} (hk : k ≠ 0) (hs : s ∈ Set.Ioo 0 L)
    (hmax : IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s) :
    sqDistSecondDeriv p₀ θ₀ k₀ k q s < 0 := by
  have hs₁ := sqDistDeriv_eq_zero_of_isLocalMaxOn hs hmax
  have hs₂_ne : sqDistSecondDeriv p₀ θ₀ k₀ k q s ≠ 0 := fun hs₂ ↦
    not_isLocalMaxOn_of_sqDistSecondDeriv_eq_zero hk hs hs₁ hs₂ hmax
  have hnonneg : 0 ≤ -sqDistSecondDeriv p₀ θ₀ k₀ k q s :=
    secondDeriv_nonneg_of_isLocalMin (fun x ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).neg)
      (hasDerivAt_sqDistDeriv p₀ θ₀ k₀ k q s).neg (by simp [hs₁])
      (hmax.isLocalMax (mem_nhds_iff.mpr
        ⟨Set.Ioo 0 L, Set.Ioo_subset_Icc_self, isOpen_Ioo, hs⟩)).neg
  exact lt_of_le_of_ne (neg_nonneg.mp hnonneg) hs₂_ne

/-! ### 2. Isolation and Finiteness of Stationary Points -/

/-- Every stationary point of a proper clothoid (`k ≠ 0`) is isolated in `ℝ`. -/
theorem isolated_stationary (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (hk : k ≠ 0) (s : ℝ) (hs : sqDistDeriv p₀ θ₀ k₀ k q s = 0) :
    ∀ᶠ t in 𝓝[≠] s, sqDistDeriv p₀ θ₀ k₀ k q t ≠ 0 := by
  by_cases hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0
  · obtain ⟨δ, hδ, hleft, hright, _⟩ :=
      sqDist_strictMono_or_strictAnti_near_inflection hk hs hs₂
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht hts ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at ht
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · exact hleft t ⟨by linarith, hlt⟩
    · exact hright t ⟨hgt, by linarith⟩
  · exact eventually_ne_zero_of_hasDerivAt_eq_zero (hasDerivAt_sqDistDeriv p₀ θ₀ k₀ k q s) hs hs₂

/-- Explicit open interval isolating a stationary point `s` when `k ≠ 0`. -/
theorem exists_Ioo_isolated_stationary (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (hk : k ≠ 0) (s : ℝ) (hs : sqDistDeriv p₀ θ₀ k₀ k q s = 0) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (s - δ) (s + δ), t ≠ s → sqDistDeriv p₀ θ₀ k₀ k q t ≠ 0 := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (isolated_stationary p₀ q θ₀ k₀ k hk s hs))
  refine ⟨δ, hδ, fun t ht hts ↦ hball ?_ hts⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- For any proper clothoid (`k ≠ 0`), `stationarySet p₀ θ₀ k₀ k q L` is finite. -/
theorem finite_stationarySet (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ) (hk : k ≠ 0) :
    (stationarySet p₀ θ₀ k₀ k q L).Finite := by
  refine (isCompact_stationarySet p₀ θ₀ k₀ k q L).finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro s hs
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [isolated_stationary p₀ q θ₀ k₀ k hk s (mem_stationarySet_iff.mp hs).2]
    with t ht htS
  exact ht (mem_stationarySet_iff.mp htS).2

/-! ### 3. General Normalization and Terminal 2π-Extension -/

private lemma hasDerivAt_coord {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hf : HasDerivAt f f' s) (i : Fin 2) :
    HasDerivAt (fun t ↦ f t i) (f' i) s := by
  convert (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hf using 1 <;> rfl

private lemma hasDerivAt_planarRot {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {α s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ EuclideanGeometry.planarRot α (f t))
      (EuclideanGeometry.planarRot α f') s :=
  (EuclideanGeometry.planarRot α).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf

private noncomputable def reflectX (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (v 0) (-v 1)

private lemma norm_reflectX (v : EuclideanSpace ℝ (Fin 2)) : ‖reflectX v‖ = ‖v‖ := by
  have hsq : ‖reflectX v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [reflectX, norm_sq_vec2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg (reflectX v), norm_nonneg v]

private lemma reflectX_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    reflectX (u - v) = reflectX u - reflectX v := by
  rw [← vec2_eta u, ← vec2_eta v, vec2_sub, reflectX, reflectX, reflectX,
    vec2_zero, vec2_one, vec2_zero, vec2_one, vec2_zero, vec2_one, vec2_sub, vec2_eq_iff]
  exact ⟨rfl, by ring⟩

private lemma reflectX_unitTan (θ : ℝ) : reflectX (unitTan θ) = unitTan (-θ) := by
  simp [reflectX, unitTan_def]

private lemma hasDerivAt_reflectX {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ reflectX (f t)) (reflectX f') s :=
  hasDerivAt_vec2 (hasDerivAt_coord hf 0) (hasDerivAt_coord hf 1).neg

private lemma eq_of_hasDerivAt_eq {F G : ℝ → EuclideanSpace ℝ (Fin 2)}
    {d : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ t, HasDerivAt F (d t) t) (hG : ∀ t, HasDerivAt G (d t) t)
    (h0 : F 0 = G 0) (t : ℝ) : F t = G t := by
  ext i
  have hcoord : ∀ x, HasDerivAt (fun y ↦ F y i - G y i) 0 x := fun x ↦ by
    convert (hasDerivAt_coord (hF x) i).sub (hasDerivAt_coord (hG x) i) using 1
    exact (sub_self _).symm
  have hmono : Monotone (fun y ↦ F y i - G y i) :=
    monotone_of_hasDerivAt_nonneg hcoord fun _ ↦ le_rfl
  have hanti : Antitone (fun y ↦ F y i - G y i) :=
    antitone_of_hasDerivAt_nonpos hcoord fun _ ↦ le_rfl
  have hzero : F t i - G t i = 0 := by
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (by simpa [h0] using hanti ht) (by simpa [h0] using hmono ht)
    · exact le_antisymm (by simpa [h0] using hmono ht) (by simpa [h0] using hanti ht)
  exact sub_eq_zero.mp hzero

private lemma planarRot_point_sub (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k α s : ℝ) :
    EuclideanGeometry.planarRot α (point p₀ θ₀ k₀ k s - p₀) = point 0 (θ₀ + α) k₀ k s := by
  have hF : ∀ t, HasDerivAt
      (fun u ↦ EuclideanGeometry.planarRot α (point p₀ θ₀ k₀ k u - p₀))
      (unitTan (angle (θ₀ + α) k₀ k t)) t := fun t ↦ by
    convert hasDerivAt_planarRot ((hasDerivAt_point p₀ θ₀ k₀ k t).sub_const p₀) using 1
    rw [planarRot_unitTan]; congr 1; simp only [angle_def]; ring
  exact eq_of_hasDerivAt_eq hF (fun t ↦ hasDerivAt_point 0 (θ₀ + α) k₀ k t)
    (by simp) s

private lemma reflectX_point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    reflectX (point p₀ θ₀ k₀ k s) = point (reflectX p₀) (-θ₀) (-k₀) (-k) s := by
  have hF : ∀ t, HasDerivAt (fun u ↦ reflectX (point p₀ θ₀ k₀ k u))
      (unitTan (angle (-θ₀) (-k₀) (-k) t)) t := fun t ↦ by
    convert hasDerivAt_reflectX (hasDerivAt_point p₀ θ₀ k₀ k t) using 1
    rw [reflectX_unitTan]; congr 1; simp only [angle_def]; ring
  exact eq_of_hasDerivAt_eq hF
    (fun t ↦ hasDerivAt_point (reflectX p₀) (-θ₀) (-k₀) (-k) t) (by simp) s

private lemma point_rev (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L τ : ℝ) :
    point p₀ θ₀ k₀ k (L - τ) =
      point (point p₀ θ₀ k₀ k L) (angle θ₀ k₀ k L + Real.pi) (-(k * L + k₀)) k τ := by
  have hF : ∀ t, HasDerivAt (fun u ↦ point p₀ θ₀ k₀ k (L - u))
      (unitTan (angle (angle θ₀ k₀ k L + Real.pi) (-(k * L + k₀)) k t)) t := fun t ↦ by
    have hp_rev : HasDerivAt (fun u ↦ point p₀ θ₀ k₀ k (L - u))
        (-unitTan (angle θ₀ k₀ k (L - t))) t := by
      convert (hasDerivAt_point p₀ θ₀ k₀ k (L - t)).scomp t
        ((hasDerivAt_id t).const_sub L) using 1
      · funext u; rfl
      · rw [neg_one_smul]
    convert hp_rev using 1
    have hnegT : -unitTan (angle θ₀ k₀ k (L - t)) =
        unitTan (angle θ₀ k₀ k (L - t) + Real.pi) := by
      simp [unitTan_def, Real.cos_add_pi, Real.sin_add_pi]
    rw [hnegT]; congr 1; simp only [angle_def]; ring
  exact eq_of_hasDerivAt_eq hF
    (fun t ↦ hasDerivAt_point (point p₀ θ₀ k₀ k L) (angle θ₀ k₀ k L + Real.pi)
      (-(k * L + k₀)) k t) (by simp) τ

private lemma sqDist_reduction_consequences
    {p₀ q q' : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k k₀' k' L : ℝ}
    {φ : ℝ ≃ ℝ} (hφ : φ = Equiv.refl ℝ ∨ φ = Equiv.subLeft L)
    (hsq : ∀ s : ℝ,
      sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' (φ s) = sqDist p₀ θ₀ k₀ k q s) :
    φ '' Set.Icc 0 L = Set.Icc 0 L ∧
      (stationarySet (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' L).ncard =
        (stationarySet p₀ θ₀ k₀ k q L).ncard ∧
      ((0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0 ∧ sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0) →
        (0 ≤ sqDistDeriv (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' 0 ∧
          sqDistDeriv (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' L ≤ 0)) ∧
      (∀ s : ℝ,
        (Optimization.IsStrictLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          Optimization.IsStrictLocalMinOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s)) ∧
        (IsStrictLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          IsStrictLocalMaxOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s))) ∧
      (∀ s : ℝ,
        (IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          IsLocalMinOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s)) ∧
        (IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          IsLocalMaxOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s))) := by
  have hmem_Icc : ∀ s : ℝ, φ s ∈ Set.Icc 0 L ↔ s ∈ Set.Icc 0 L := fun s ↦ by
    rcases hφ with rfl | rfl
    · simp
    · simp only [Equiv.subLeft_apply, Set.mem_Icc]; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩,
        fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hinvol : ∀ s : ℝ, φ (φ s) = s := fun s ↦ by rcases hφ with rfl | rfl <;> simp
  have hcont : Continuous φ := by
    rcases hφ with rfl | rfl
    · exact continuous_id
    · change Continuous (fun x ↦ L - x); exact continuous_const.sub continuous_id
  have himg_Icc : φ '' Set.Icc 0 L = Set.Icc 0 L := by
    ext t; simp only [Set.mem_image]
    exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ (hmem_Icc s).mpr hs,
      fun ht ↦ ⟨φ t, (hmem_Icc t).mpr ht, hinvol t⟩⟩
  have hderiv_rel : ∀ s : ℝ,
      (φ = Equiv.refl ℝ →
        sqDistDeriv 0 0 k₀' k' q' s = sqDistDeriv p₀ θ₀ k₀ k q s) ∧
      (φ = Equiv.subLeft L →
        sqDistDeriv 0 0 k₀' k' q' (L - s) = -sqDistDeriv p₀ θ₀ k₀ k q s) := by
    intro s; constructor
    · intro hrefl; subst hrefl
      have hf := hasDerivAt_sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' s
      rw [show sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' =
        sqDist p₀ θ₀ k₀ k q from funext hsq] at hf
      exact hf.unique (hasDerivAt_sqDist p₀ θ₀ k₀ k q s)
    · intro hsub; subst hsub
      have hf := (hasDerivAt_sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' (L - s)).comp s
        ((hasDerivAt_id s).const_sub L)
      rw [show sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' ∘ HSub.hSub L =
        sqDist p₀ θ₀ k₀ k q from funext hsq] at hf
      have huniq := hf.unique (hasDerivAt_sqDist p₀ θ₀ k₀ k q s); linarith
  have hstat_iff : ∀ s : ℝ,
      sqDistDeriv 0 0 k₀' k' q' (φ s) = 0 ↔ sqDistDeriv p₀ θ₀ k₀ k q s = 0 := fun s ↦ by
    rcases hφ with hrefl | hsub
    · have h := (hderiv_rel s).1 hrefl; rw [hrefl]; simp [h]
    · have h := (hderiv_rel s).2 hsub; rw [hsub, Equiv.subLeft_apply, h]; exact neg_eq_zero
  have himg_stat :
      φ '' stationarySet p₀ θ₀ k₀ k q L = stationarySet 0 0 k₀' k' q' L := by
    ext t; simp only [Set.mem_image, mem_stationarySet_iff]
    exact ⟨fun ⟨s, ⟨hsI, hsD⟩, h⟩ ↦ h ▸ ⟨(hmem_Icc s).mpr hsI, (hstat_iff s).mpr hsD⟩,
      fun ⟨htI, htD⟩ ↦ ⟨φ t, ⟨(hmem_Icc t).mpr htI, by rwa [← hstat_iff (φ t), hinvol t]⟩,
        hinvol t⟩⟩
  have hncard : (stationarySet 0 0 k₀' k' q' L).ncard = (stationarySet p₀ θ₀ k₀ k q L).ncard := by
    rw [← himg_stat, Set.ncard_image_of_injective _ φ.injective]
  have hend :
      (0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0 ∧ sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0) →
        (0 ≤ sqDistDeriv 0 0 k₀' k' q' 0 ∧ sqDistDeriv 0 0 k₀' k' q' L ≤ 0) := by
    rintro ⟨h0, hL⟩; rcases hφ with hrefl | hsub
    · exact ⟨by linarith [(hderiv_rel 0).1 hrefl], by linarith [(hderiv_rel L).1 hrefl]⟩
    · have hrelL := (hderiv_rel L).2 hsub; have hrel0 := (hderiv_rel 0).2 hsub
      rw [sub_self] at hrelL; rw [sub_zero] at hrel0; exact ⟨by linarith, by linarith⟩
  have hnhds_iff : ∀ (P : ℝ → Prop) (s : ℝ),
      (∀ᶠ t in 𝓝 s, P t) ↔ (∀ᶠ u in 𝓝 (φ s), P (φ u)) := fun P s ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hten : ContinuousAt φ (φ s) := hcont.continuousAt
      rw [ContinuousAt, hinvol s] at hten; exact hten.eventually h
    · filter_upwards [(hcont.continuousAt (x := s)).eventually h] with t ht
      simpa [hinvol t] using ht
  have hextr_aux : ∀ (cmp : ℝ → ℝ → Prop) (s : ℝ),
      (s ∈ Set.Icc 0 L ∧ ∀ᶠ t in 𝓝 s, t ∈ Set.Icc 0 L → t ≠ s →
        cmp (sqDist p₀ θ₀ k₀ k q s) (sqDist p₀ θ₀ k₀ k q t)) ↔
      (φ s ∈ Set.Icc 0 L ∧ ∀ᶠ u in 𝓝 (φ s), u ∈ Set.Icc 0 L → u ≠ φ s →
        cmp (sqDist 0 0 k₀' k' q' (φ s)) (sqDist 0 0 k₀' k' q' u)) := by
    intro cmp s
    have hne : ∀ u : ℝ, (φ u ≠ s) ↔ (u ≠ φ s) := fun u ↦
      ⟨fun h heq ↦ h (by rw [heq, hinvol s]), fun h heq ↦ h (by rw [← heq, hinvol u])⟩
    rw [hmem_Icc s]; refine and_congr Iff.rfl ?_
    rw [hnhds_iff (fun t ↦ t ∈ Set.Icc 0 L → t ≠ s →
      cmp (sqDist p₀ θ₀ k₀ k q s) (sqDist p₀ θ₀ k₀ k q t)) s]
    refine eventually_congr (Eventually.of_forall fun u ↦ ?_)
    rw [hmem_Icc u, hne u, ← hsq s, ← hsq (φ u), hinvol u]
  have hweak_aux : ∀ (cmp : ℝ → ℝ → Prop) (s : ℝ),
      (∀ᶠ t in 𝓝[Set.Icc 0 L] s,
        cmp (sqDist p₀ θ₀ k₀ k q s) (sqDist p₀ θ₀ k₀ k q t)) ↔
      (∀ᶠ u in 𝓝[Set.Icc 0 L] (φ s),
        cmp (sqDist 0 0 k₀' k' q' (φ s)) (sqDist 0 0 k₀' k' q' u)) := by
    intro cmp s
    simp only [eventually_nhdsWithin_iff]
    rw [hnhds_iff (fun t ↦ t ∈ Set.Icc 0 L →
      cmp (sqDist p₀ θ₀ k₀ k q s) (sqDist p₀ θ₀ k₀ k q t)) s]
    refine eventually_congr (Eventually.of_forall fun u ↦ ?_)
    rw [hmem_Icc u, ← hsq s, ← hsq (φ u), hinvol u]
  exact ⟨himg_Icc, hncard, hend,
    fun s ↦
      ⟨by simpa only [Optimization.isStrictLocalMinOn_iff] using hextr_aux (· < ·) s,
       by simpa only [isStrictLocalMaxOn_iff] using hextr_aux (fun a b ↦ b < a) s⟩,
    fun s ↦
      ⟨hweak_aux (· ≤ ·) s, hweak_aux (fun a b ↦ b ≤ a) s⟩⟩

private lemma exists_normalized_reduction_of_pos
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ)
    (hk_pos : 0 < k) (hL : 0 < L)
    (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0) :
    ∃ (k₀' : ℝ) (q' : EuclideanSpace ℝ (Fin 2)) (φ : ℝ ≃ ℝ),
      0 ≤ k₀' ∧ (φ = Equiv.refl ℝ ∨ φ = Equiv.subLeft L) ∧
      angle 0 k₀' k L = |angle θ₀ k₀ k L - θ₀| ∧
      ∀ s : ℝ,
        sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k q' (φ s) = sqDist p₀ θ₀ k₀ k q s := by
  have hk : k ≠ 0 := hk_pos.ne'
  have hr_root : curvature k₀ k (-k₀ / k) = 0 := by rw [curvature_def]; field_simp [hk]; ring
  have hr_cases : -k₀ / k ≤ 0 ∨ L ≤ -k₀ / k := by
    by_contra! h; exact hno (-k₀ / k) ⟨h.1, h.2⟩ hr_root
  rcases hr_cases with hr0 | hrL
  · have hk₀_nonneg : 0 ≤ k₀ := by
      have hmul : (-k₀ / k) * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr0 hk_pos.le
      rw [div_mul_cancel₀ _ hk] at hmul; linarith
    refine ⟨k₀, EuclideanGeometry.planarRot (-θ₀) (q - p₀), Equiv.refl ℝ,
      hk₀_nonneg, Or.inl rfl, ?_, fun s ↦ ?_⟩
    · have hpos_ang : 0 ≤ angle θ₀ k₀ k L - θ₀ := by
        rw [angle_def]; nlinarith [sq_pos_of_pos hL]
      rw [abs_of_nonneg hpos_ang]; simp only [angle_def]; ring
    · simp only [Equiv.refl_apply, sqDist_def]
      have hp := planarRot_point_sub p₀ θ₀ k₀ k (-θ₀) s; rw [add_neg_cancel] at hp
      rw [← hp, ← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]
  · have hκL_nonpos : k * L + k₀ ≤ 0 := by
      have hmul : L * k ≤ (-k₀ / k) * k := mul_le_mul_of_nonneg_right hrL hk_pos.le
      rw [div_mul_cancel₀ _ hk] at hmul; linarith
    let α := -(angle θ₀ k₀ k L + Real.pi); let pL := point p₀ θ₀ k₀ k L
    refine ⟨-(k * L + k₀), EuclideanGeometry.planarRot α (q - pL), Equiv.subLeft L,
      neg_nonneg.mpr hκL_nonpos, Or.inr rfl, ?_, fun s ↦ ?_⟩
    · have hneg_ang : angle θ₀ k₀ k L - θ₀ ≤ 0 := by
        rw [angle_def]; nlinarith [sq_pos_of_pos hL]
      rw [abs_of_nonpos hneg_ang]; simp only [angle_def]; ring
    · simp only [Equiv.subLeft_apply, sqDist_def]
      have hp := planarRot_point_sub pL (angle θ₀ k₀ k L + Real.pi) (-(k * L + k₀)) k α (L - s)
      rw [← point_rev, sub_sub_cancel, add_neg_cancel] at hp
      rw [← hp, ← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]

/-- General normalization of any proper no-inflection clothoid segment on `[0, L]` to standard form
`p₀' = 0`, `θ₀' = 0`, `k' = |k| > 0`, `k₀' ≥ 0`, preserving total angle variation, squared distance,
stationary-point count, endpoint-derivative sign conditions, and strict/non-strict local extrema. -/
theorem exists_normalized_reduction
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ)
    (hk : k ≠ 0) (hL : 0 < L)
    (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0) :
    ∃ (k' k₀' : ℝ) (q' : EuclideanSpace ℝ (Fin 2)) (φ : ℝ ≃ ℝ),
      0 < k' ∧ 0 ≤ k₀' ∧ (φ = Equiv.refl ℝ ∨ φ = Equiv.subLeft L) ∧
      φ '' Set.Icc 0 L = Set.Icc 0 L ∧
      angle 0 k₀' k' L = |angle θ₀ k₀ k L - θ₀| ∧
      k' = |k| ∧
      (∀ s ∈ Set.Icc 0 L,
        sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' (φ s) =
          sqDist p₀ θ₀ k₀ k q s) ∧
      (stationarySet (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' L).ncard =
        (stationarySet p₀ θ₀ k₀ k q L).ncard ∧
      ((0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0 ∧ sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0) →
        (0 ≤ sqDistDeriv (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' 0 ∧
          sqDistDeriv (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q' L ≤ 0)) ∧
      (∀ s : ℝ,
        (Optimization.IsStrictLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          Optimization.IsStrictLocalMinOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s)) ∧
        (IsStrictLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          IsStrictLocalMaxOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s))) ∧
      (∀ s : ℝ,
        (IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          IsLocalMinOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s)) ∧
        (IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ↔
          IsLocalMaxOn (sqDist (0 : EuclideanSpace ℝ (Fin 2)) 0 k₀' k' q')
            (Set.Icc 0 L) (φ s))) := by
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · have hno_refl : ∀ s ∈ Set.Ioo 0 L, curvature (-k₀) (-k) s ≠ 0 := fun s hs hc ↦
      hno s hs (by rw [curvature_def] at hc ⊢; linarith)
    obtain ⟨k₀', q', φ, hk₀', hφ, hang, hsq'⟩ :=
      exists_normalized_reduction_of_pos (reflectX p₀) (reflectX q) (-θ₀) (-k₀) (-k) L
        (neg_pos.mpr hk_neg) hL hno_refl
    have hsq : ∀ s : ℝ, sqDist 0 0 k₀' (-k) q' (φ s) = sqDist p₀ θ₀ k₀ k q s := fun s ↦ by
      rw [hsq' s, sqDist_def, sqDist_def, ← reflectX_point, ← reflectX_sub, norm_reflectX]
    obtain ⟨himg, hncard, hend, hextr, hweak⟩ := sqDist_reduction_consequences hφ hsq
    refine ⟨-k, k₀', q', φ, neg_pos.mpr hk_neg, hk₀', hφ, himg, ?_,
      (abs_of_neg hk_neg).symm, fun s _ ↦ hsq s, hncard, hend, hextr, hweak⟩
    rw [hang, ← abs_neg]; congr 1; simp only [angle_def]; ring
  · obtain ⟨k₀', q', φ, hk₀', hφ, hang, hsq⟩ :=
      exists_normalized_reduction_of_pos p₀ q θ₀ k₀ k L hk_pos hL hno
    obtain ⟨himg, hncard, hend, hextr, hweak⟩ := sqDist_reduction_consequences hφ hsq
    exact ⟨k, k₀', q', φ, hk_pos, hk₀', hφ, himg, hang, (abs_of_pos hk_pos).symm,
      fun s _ ↦ hsq s, hncard, hend, hextr, hweak⟩

/-- Arc-length parameter `s_{2π}` at which a normalized clothoid (`θ₀ = 0, k₀ ≥ 0, k > 0`)
achieves tangent angle `2 * π`. -/
noncomputable def sTwoPi (k₀ k : ℝ) : ℝ := (-k₀ + √(k₀ ^ 2 + 4 * Real.pi * k)) / k

/-- Definitional unfolding of `sTwoPi`. -/
theorem sTwoPi_def (k₀ k : ℝ) : sTwoPi k₀ k = (-k₀ + √(k₀ ^ 2 + 4 * Real.pi * k)) / k := by rfl

/-- Positivity of `sTwoPi k₀ k` when `0 ≤ k₀` and `0 < k`. -/
theorem sTwoPi_pos {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) : 0 < sTwoPi k₀ k := by
  rw [sTwoPi_def]
  have hpi := Real.pi_pos
  have hlt : k₀ < √(k₀ ^ 2 + 4 * Real.pi * k) := by
    conv_lhs => rw [← Real.sqrt_sq hk₀]
    exact Real.sqrt_lt_sqrt (sq_nonneg k₀)
      (lt_add_of_pos_right (k₀ ^ 2) (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hpi) hk))
  exact div_pos (by linarith) hk

/-- At `sTwoPi k₀ k`, the normalized angle equals `2 * π`. -/
theorem angle_sTwoPi {k₀ k : ℝ} (hk : 0 < k) :
    angle 0 k₀ k (sTwoPi k₀ k) = 2 * Real.pi := by
  rw [angle_def, sTwoPi_def]
  have hpi := Real.pi_pos
  have hsq : √(k₀ ^ 2 + 4 * Real.pi * k) ^ 2 = k₀ ^ 2 + 4 * Real.pi * k :=
    Real.sq_sqrt (add_nonneg (sq_nonneg k₀)
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hpi) hk).le)
  have hnum : k * ((-k₀ + √(k₀ ^ 2 + 4 * Real.pi * k)) / k) ^ 2 / 2 +
      k₀ * ((-k₀ + √(k₀ ^ 2 + 4 * Real.pi * k)) / k) + 0 = 2 * Real.pi := by
    field_simp [hk.ne']
    rw [show k₀ ^ 2 + k * 4 * Real.pi = k₀ ^ 2 + 4 * Real.pi * k by ring]
    linear_combination hsq
  exact hnum

/-- Any parameter `L ≥ 0` with `angle 0 k₀ k L ≤ 2 * π` satisfies `L ≤ sTwoPi k₀ k`. -/
theorem le_sTwoPi_of_angle_le {k₀ k L : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (hL : 0 ≤ L)
    (hang : angle 0 k₀ k L ≤ 2 * Real.pi) : L ≤ sTwoPi k₀ k := by
  have hs := sTwoPi_pos hk₀ hk
  by_contra! hlt
  have hmono : angle 0 k₀ k (sTwoPi k₀ k) < angle 0 k₀ k L := by
    rw [angle_def, angle_def]
    nlinarith [mul_pos hk (sub_pos.mpr hlt), add_pos_of_pos_of_nonneg hs (le_trans hs.le hlt.le)]
  rw [angle_sTwoPi hk] at hmono
  linarith

/-- Extending `[0, L]` terminally to `[0, sTwoPi k₀ k]` does not decrease stationary-point count. -/
theorem stationarySet_ncard_le_sTwoPi (q : EuclideanSpace ℝ (Fin 2)) {k₀ k L : ℝ}
    (hk₀ : 0 ≤ k₀) (hk : 0 < k) (hL : 0 ≤ L) (hang : angle 0 k₀ k L ≤ 2 * Real.pi) :
    (stationarySet 0 0 k₀ k q L).ncard ≤ (stationarySet 0 0 k₀ k q (sTwoPi k₀ k)).ncard := by
  have hsub : stationarySet 0 0 k₀ k q L ⊆ stationarySet 0 0 k₀ k q (sTwoPi k₀ k) := by
    intro s hs
    rw [mem_stationarySet_iff] at hs ⊢
    exact ⟨⟨hs.1.1, hs.1.2.trans (le_sTwoPi_of_angle_le hk₀ hk hL hang)⟩, hs.2⟩
  exact Set.ncard_le_ncard hsub (finite_stationarySet 0 q 0 k₀ k (sTwoPi k₀ k) hk.ne')

end Papers.arxiv_2609_10179
