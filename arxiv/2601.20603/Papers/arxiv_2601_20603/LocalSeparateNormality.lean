module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603 (v2),
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20603.SeparateNormality

import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Local Radial Separate Normality and Hartogs's Formal Power Series Corollary

Formalizes the local version of Alexander's radial separate-normality theorem for holomorphic
families near the origin in `ℂⁿ` and the paper's exact local-Alexander proof route for Hartogs's
formal power series convergence theorem from Section 3 of Peter V. Dovbush and Steven G. Krantz,
*A Canonical Characterization of Normal Functions* (`arXiv:2601.20603` (v2),
`separate-normality.tex`):

1. **General-radius local Alexander theorem
   (`isMontelNormalOn_ball_of_forall_sphere_isMontelNormalAt`)**: if a family `ℱ` of holomorphic
   functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r` (`r > 0`) restricts along every
   complex line through the origin to a family Montel normal at `0 ∈ ℂ`, then `ℱ` is Montel normal
   on `Metric.ball 0 δ` for some `0 < δ ≤ r`.
2. **Local Alexander's theorem on `𝔹ⁿ`
   (`isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine`,
   `isMontelNormalAt_zero_iff_forall_sphere_restrictOriginLine`)**: a family `ℱ` of holomorphic
   functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` is Montel normal at `0` if and only
   if its restriction to every complex line through the origin is Montel normal at `0 ∈ ℂ`.
3. **Hartogs partial-sum local normality and Corollary 3.5 via local Alexander
   (`isMontelNormalAt_partialSums_of_forall_sphere_restrictLine`,
   `isConvergentMvPowerSeries_of_forall_sphere_restrictLine_via_localAlexander`)**: if a formal
   power series `F : MvPowerSeries (Fin n) ℂ` converges along every complex line through the
   origin, then its homogeneous partial sums form a Montel normal family at `0`, whence `F` is
   convergent.
4. **Two-dimensional non-vacuity and separation witnesses
   (`isMontelNormalAt_zero_not_unitBall_doubleProjPowFamily_fin_two`,
   `not_isMontelNormalAt_zero_unboundedProjFamily_fin_two`)**: explicit families separating local
   normality at `0` from global normality on `𝔹²` and illustrating failure of local normality.

## Main declarations

* `isMontelNormalOn_ball_of_forall_sphere_isMontelNormalAt`
* `isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine`,
  `isMontelNormalAt_zero_iff_forall_sphere_restrictOriginLine`
* `isMontelNormalAt_partialSums_of_forall_sphere_restrictLine`,
  `isConvergentMvPowerSeries_of_forall_sphere_restrictLine_via_localAlexander`
* `isMontelNormalAt_zero_not_unitBall_doubleProjPowFamily_fin_two`,
  `not_isMontelNormalAt_zero_unboundedProjFamily_fin_two`

## Source correspondence

Corresponds to `separate-normality.tex` (`arXiv:2601.20603` (v2),
Section 3):

* Theorem 3.1 (, `lines 364–365`): local version of Alexander's theorem,
  formalized by `isMontelNormalOn_ball_of_forall_sphere_isMontelNormalAt`,
  `isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine`, and
  `isMontelNormalAt_zero_iff_forall_sphere_restrictOriginLine`.
* Corollary 3.5 (, `lines 429–462`): paper proof route via local normality of
  homogeneous partial sums, formalized by
  `isMontelNormalAt_partialSums_of_forall_sphere_restrictLine` and
  `isConvergentMvPowerSeries_of_forall_sphere_restrictLine_via_localAlexander`.
-/

public section

namespace Papers.arxiv_2601_20603

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real

section LocalAlexanderHelpers

/-- Along a fixed direction `u`, if `ℱ₀` has uniformly bounded origin values `‖f 0‖ ≤ 1` and its
restriction to `ζ ↦ f (ζ • u)` is Montel normal at `0`, then there is a uniform cone bound `N ≥ 1`
on `Metric.closedBall 0 (min (r / 2) (N : ℝ)⁻¹)`. -/
private lemma exists_cone_bound_of_origin_le_one {n : ℕ} {r : ℝ} (hr : 0 < r)
    {ℱ₀ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (h0 : ∀ f ∈ ℱ₀, ‖f 0‖ ≤ 1)
    {u : EuclideanSpace ℂ (Fin n)}
    (hu_norm : IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ₀, g = restrictOriginLine f u } 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ f ∈ ℱ₀,
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) (min (r / 2) (N : ℝ)⁻¹), ‖f (ζ • u)‖ ≤ N := by
  obtain ⟨U, hU_open, h0U, hU_norm⟩ := isMontelNormalAt_iff.mp hu_norm
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let ρ : ℝ := min (r / 2) (ρ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (half_pos hρ₀_pos)
  have hK_sub : Metric.closedBall (0 : ℂ) ρ ⊆ U := by
    have hlt : ρ < ρ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₀_pos)
    exact (Metric.closedBall_subset_ball hlt).trans hρ₀_sub
  have hK_cpt : IsCompact (Metric.closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
  have hbdd : ∃ M : ℝ, ∀ f ∈ ℱ₀, ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖f (ζ • u)‖ ≤ M := by
    by_contra hnot
    have hstep : ∀ k : ℕ, ∃ f ∈ ℱ₀, ∃ ζ ∈ Metric.closedBall (0 : ℂ) ρ,
        (k : ℝ) < ‖f (ζ • u)‖ := by
      intro k
      by_contra hno
      push Not at hno
      exact hnot ⟨k, hno⟩
    choose fs hfs ζs hζs hgt using hstep
    obtain ⟨φ, hφ_strict, hcase⟩ := hU_norm (fun k ↦ restrictOriginLine (fs k) u)
      fun k ↦ ⟨fs k, hfs k, rfl⟩
    rcases hcase with ⟨L, hL_diff, hconv⟩ | hinf
    · obtain ⟨z₀, _, hmax⟩ := hK_cpt.exists_isMaxOn
        (Metric.nonempty_closedBall.mpr hρ_pos.le) (hL_diff.continuousOn.mono hK_sub).norm
      have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp
        (hconv.mono hK_sub)
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hunif 1 zero_lt_one)
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge (‖L z₀‖ + 1)
      let j : ℕ := max N₁ N₂
      have hdist : dist (L (ζs (φ j))) (fs (φ j) (ζs (φ j) • u)) < 1 := by
        simpa [restrictOriginLine_apply] using
          hN₁ j (le_max_left _ _) (ζs (φ j)) (hζs (φ j))
      rw [dist_eq_norm] at hdist
      have hle_L : ‖L (ζs (φ j))‖ ≤ ‖L z₀‖ := hmax (hζs (φ j))
      have htri := norm_add_le (fs (φ j) (ζs (φ j) • u) - L (ζs (φ j))) (L (ζs (φ j)))
      rw [sub_add_cancel, norm_sub_rev] at htri
      have hge : ‖L z₀‖ + 1 ≤ (φ j : ℝ) :=
        hN₂.trans (by exact_mod_cast (le_max_right N₁ N₂).trans (hφ_strict.id_le j))
      linarith [hgt (φ j)]
    · obtain ⟨j, hj⟩ := (hinf {0} (singleton_subset_iff.mpr h0U) isCompact_singleton 2).exists
      have hge := hj 0 (mem_singleton 0)
      simp only [restrictOriginLine_apply, zero_smul] at hge
      linarith [h0 (fs (φ j)) (hfs (φ j))]
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max (1 : ℝ) ρ⁻¹) M)
  have hN1_real : (1 : ℝ) ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := by exact_mod_cast hN1_real
  have hN_inv : (N : ℝ)⁻¹ ≤ ρ :=
    inv_le_of_inv_le₀ hρ_pos ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_M : M ≤ N := (le_max_right _ _).trans hN
  refine ⟨N, hN1, fun f hf ζ hζ ↦ (hM f hf ζ ?_).trans hN_M⟩
  exact Metric.closedBall_subset_closedBall ((min_le_right _ _).trans hN_inv) hζ

/-- If `1 ≤ n` and `ℱ₀` consists of holomorphic functions on `Metric.ball 0 r` with `‖f 0‖ ≤ 1`
whose radial restrictions are Montel normal at `0`, then `ℱ₀` is uniformly bounded on some smaller
ball `Metric.ball 0 δ₀`. -/
private lemma exists_ball_bound_of_origin_le_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {ℱ₀ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ₀ : ∀ f ∈ ℱ₀, DifferentiableOn ℂ f (Metric.ball 0 r))
    (h0 : ∀ f ∈ ℱ₀, ‖f 0‖ ≤ 1)
    (hrad : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ₀, g = restrictOriginLine f u } 0) :
    ∃ δ₀ > 0, δ₀ ≤ r ∧ ∃ M : ℝ, ∀ f ∈ ℱ₀, ∀ z ∈ Metric.ball 0 δ₀, ‖f z‖ ≤ M := by
  by_contra hnot
  have hstep : ∀ k : ℕ, ∃ f ∈ ℱ₀,
      ∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (min r ((k + 1 : ℕ) : ℝ)⁻¹),
        (k : ℝ) < ‖f z‖ := by
    intro k
    let rk : ℝ := min r ((k + 1 : ℕ) : ℝ)⁻¹
    have hrk_pos : 0 < rk := lt_min hr (by positivity)
    by_contra hno
    push Not at hno
    exact hnot ⟨rk, hrk_pos, min_le_left _ _, k, hno⟩
  choose fs hfs zs hzs hgt using hstep
  have hcone : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (min (r / 2) (N : ℝ)⁻¹),
        ‖fs k (ζ • u)‖ ≤ N := fun u hu ↦ by
    obtain ⟨N, hN1, hN⟩ := exists_cone_bound_of_origin_le_one hr h0 (hrad u hu)
    exact ⟨N, hN1, fun k ζ hζ ↦ hN (fs k) (hfs k) ζ hζ⟩
  obtain ⟨δ, hδ_pos, _, M, hM⟩ := exists_ball_norm_le_of_sphere_cone_bound hn hr
    (fun k ↦ hℱ₀ (fs k) (hfs k)) (fun k ↦ h0 (fs k) (hfs k)) hcone
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge δ⁻¹
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge M
  let k : ℕ := max N₁ N₂
  have hk_inv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ δ := by
    refine inv_le_of_inv_le₀ hδ_pos ?_
    have hle : (N₁ : ℝ) ≤ (k + 1 : ℕ) := by
      exact_mod_cast (le_max_left N₁ N₂).trans (Nat.le_succ k)
    exact hN₁.trans hle
  have hzk_ball : zs k ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans hk_inv) (hzs k)
  have hle_M : ‖fs k (zs k)‖ ≤ M := hM k (zs k) hzk_ball
  have hM_le_k : M ≤ (k : ℝ) := hN₂.trans (by exact_mod_cast le_max_right N₁ N₂)
  linarith [hgt k]

/-- Along a fixed direction `u`, if `ℱ₁` satisfies `1 ≤ ‖f 0‖` and its restriction to
`ζ ↦ f (ζ • u)` is Montel normal at `0`, then there is a uniform cone lower bound `1 / 2` on
`Metric.closedBall 0 (min (r / 2) (N : ℝ)⁻¹)`. -/
private lemma exists_cone_lower_bound_of_origin_ge_one {n : ℕ} {r : ℝ}
    {ℱ₁ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (h1 : ∀ f ∈ ℱ₁, 1 ≤ ‖f 0‖)
    {u : EuclideanSpace ℂ (Fin n)}
    (hu_norm : IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ₁, g = restrictOriginLine f u } 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ f ∈ ℱ₁,
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) (min (r / 2) (N : ℝ)⁻¹), (1 / 2 : ℝ) ≤ ‖f (ζ • u)‖ := by
  obtain ⟨U, hU_open, h0U, hU_norm⟩ := isMontelNormalAt_iff.mp hu_norm
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let ρ : ℝ := ρ₀ / 2
  have hρ_pos : 0 < ρ := half_pos hρ₀_pos
  have hK_sub : Metric.closedBall (0 : ℂ) ρ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀_pos)).trans hρ₀_sub
  have hK_cpt : IsCompact (Metric.closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
  by_contra hnot
  have hstep : ∀ m : ℕ, ∃ f ∈ ℱ₁,
      ∃ ζ ∈ Metric.closedBall (0 : ℂ) (min (r / 2) ((m + 1 : ℕ) : ℝ)⁻¹),
        ‖f (ζ • u)‖ < 1 / 2 := by
    intro m
    by_contra hno
    push Not at hno
    exact hnot ⟨m + 1, Nat.succ_pos m, hno⟩
  choose fs hfs ζs hζs hlt using hstep
  have hζ_tendsto : Tendsto ζs atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [dist_zero_right]
    have hζm : ‖ζs m‖ ≤ min (r / 2) ((m + 1 : ℕ) : ℝ)⁻¹ := by
      simpa [mem_closedBall_zero_iff] using hζs m
    have hnorm : ‖ζs m‖ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := hζm.trans (min_le_right _ _)
    have hinv_lt : ((m + 1 : ℕ) : ℝ)⁻¹ < ε := by
      have hlt_inv : ε⁻¹ < ((m + 1 : ℕ) : ℝ) :=
        hM.trans_le (by exact_mod_cast hm.trans (Nat.le_succ m))
      exact (inv_lt_comm₀ (by positivity) hε).mpr hlt_inv
    exact lt_of_le_of_lt hnorm hinv_lt
  obtain ⟨φ, hφ_strict, hcase⟩ := hU_norm (fun m ↦ restrictOriginLine (fs m) u)
    fun m ↦ ⟨fs m, hfs m, rfl⟩
  have hζφ_tendsto : Tendsto (fun k ↦ ζs (φ k)) atTop (𝓝 0) :=
    hζ_tendsto.comp hφ_strict.tendsto_atTop
  have hev_mem : ∀ᶠ k in atTop, ζs (φ k) ∈ Metric.closedBall (0 : ℂ) ρ :=
    hζφ_tendsto.eventually (Metric.closedBall_mem_nhds 0 hρ_pos)
  rcases hcase with ⟨L, hL_diff, hconv⟩ | hinf
  · have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp
      (hconv.mono hK_sub)
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    have hev_unif : ∀ᶠ k in atTop, ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ,
        dist (L ζ) (fs (φ k) (ζ • u)) < 1 / 8 := by
      filter_upwards [hunif (1 / 8) (by norm_num)] with k hk ζ hζ
      simpa [restrictOriginLine_apply] using hk ζ hζ
    have hL_cont0 : ContinuousAt L 0 :=
      hL_diff.continuousOn.continuousAt (hU_open.mem_nhds h0U)
    have hev_L : ∀ᶠ k in atTop, dist (L (ζs (φ k))) (L 0) < 1 / 8 :=
      (hL_cont0.tendsto.comp hζφ_tendsto).eventually (Metric.ball_mem_nhds (L 0) (by norm_num))
    obtain ⟨k, hkm, hku, hkL⟩ := (hev_mem.and (hev_unif.and hev_L)).exists
    have hd0 : ‖L 0 - fs (φ k) 0‖ < 1 / 8 := by
      have h0 := hku 0 (Metric.mem_closedBall_self hρ_pos.le)
      simpa [dist_eq_norm] using h0
    have hdζ : ‖L (ζs (φ k)) - fs (φ k) (ζs (φ k) • u)‖ < 1 / 8 := by
      simpa [dist_eq_norm] using hku (ζs (φ k)) hkm
    have hdL : ‖L (ζs (φ k)) - L 0‖ < 1 / 8 := by simpa [dist_eq_norm] using hkL
    have htri0 := norm_add_le (fs (φ k) 0 - L 0) (L 0)
    rw [sub_add_cancel, norm_sub_rev] at htri0
    have htri1 := norm_add_le (L 0 - L (ζs (φ k))) (L (ζs (φ k)))
    rw [sub_add_cancel, norm_sub_rev] at htri1
    have htri2 := norm_add_le (L (ζs (φ k)) - fs (φ k) (ζs (φ k) • u))
      (fs (φ k) (ζs (φ k) • u))
    rw [sub_add_cancel] at htri2
    linarith [h1 (fs (φ k)) (hfs (φ k)), hlt (φ k)]
  · obtain ⟨k, hkm, hki⟩ := (hev_mem.and (hinf _ hK_sub hK_cpt 1)).exists
    have hge := hki (ζs (φ k)) hkm
    simp only [restrictOriginLine_apply] at hge
    linarith [hlt (φ k)]

/-- If `1 ≤ n` and `ℱ₁` consists of holomorphic functions on `Metric.ball 0 r` with `1 ≤ ‖f 0‖`
whose radial restrictions are Montel normal at `0`, then on some ball `Metric.ball 0 δ₁` every
`f ∈ ℱ₁` is nonvanishing with `‖(f z)⁻¹‖ ≤ 4`. -/
private lemma exists_ball_ne_zero_inv_le_of_origin_ge_one {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) {ℱ₁ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ₁ : ∀ f ∈ ℱ₁, DifferentiableOn ℂ f (Metric.ball 0 r))
    (h1 : ∀ f ∈ ℱ₁, 1 ≤ ‖f 0‖)
    (hrad : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ₁, g = restrictOriginLine f u } 0) :
    ∃ δ₁ > 0, δ₁ ≤ r ∧ ∀ f ∈ ℱ₁, ∀ z ∈ Metric.ball 0 δ₁, f z ≠ 0 ∧ ‖(f z)⁻¹‖ ≤ 4 := by
  by_contra hnot
  have hstep : ∀ k : ℕ, ∃ f ∈ ℱ₁,
      ∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (min r ((k + 1 : ℕ) : ℝ)⁻¹),
        ¬ (f z ≠ 0 ∧ ‖(f z)⁻¹‖ ≤ 4) := by
    intro k
    let rk : ℝ := min r ((k + 1 : ℕ) : ℝ)⁻¹
    have hrk_pos : 0 < rk := lt_min hr (by positivity)
    by_contra hno
    push Not at hno
    exact hnot ⟨rk, hrk_pos, min_le_left _ _, hno⟩
  choose fs hfs zs hzs hbad using hstep
  let g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k z ↦ 2 * fs k z
  have hg_diff : ∀ k, DifferentiableOn ℂ (g k) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) :=
    fun k ↦ (hℱ₁ (fs k) (hfs k)).const_mul 2
  have hg0 : ∀ k, 1 ≤ ‖g k 0‖ := fun k ↦ by
    dsimp only [g]
    rw [norm_mul, norm_ofNat]
    linarith [h1 (fs k) (hfs k)]
  have hcone : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (min (r / 2) (N : ℝ)⁻¹),
        1 ≤ ‖g k (ζ • u)‖ := fun u hu ↦ by
    obtain ⟨N, hN1, hNlb⟩ := exists_cone_lower_bound_of_origin_ge_one (r := r) h1 (hrad u hu)
    refine ⟨N, hN1, fun k _ ζ hζ ↦ ?_⟩
    dsimp only [g]
    rw [norm_mul, norm_ofNat]
    linarith [hNlb (fs k) (hfs k) ζ hζ]
  obtain ⟨k₀, δ, hδ_pos, _, hbound⟩ :=
    exists_ball_ne_zero_inv_norm_le_of_sphere_cone_lower_bound hn hr hg_diff hg0 hcone
  obtain ⟨N, hN⟩ := exists_nat_ge δ⁻¹
  let k : ℕ := max k₀ N
  have hk_inv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ δ := by
    refine inv_le_of_inv_le₀ hδ_pos ?_
    have hle : (N : ℝ) ≤ (k + 1 : ℕ) := by
      exact_mod_cast (le_max_right k₀ N).trans (Nat.le_succ k)
    exact hN.trans hle
  have hzk_ball : zs k ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans hk_inv) (hzs k)
  obtain ⟨hne2, hle2⟩ := hbound k (le_max_left _ _) (zs k) hzk_ball
  dsimp only [g] at hne2 hle2
  have hne : fs k (zs k) ≠ 0 := right_ne_zero_of_mul hne2
  have hinv_le : ‖(fs k (zs k))⁻¹‖ ≤ 4 := by
    rw [mul_inv, norm_mul, norm_inv, norm_ofNat] at hle2
    linarith
  exact hbad k ⟨hne, hinv_le⟩

/-- If a sequence of nonvanishing functions `f k` has reciprocals `(f k ·)⁻¹` converging uniformly
on a compact set `K` to a continuous nonvanishing function `h`, then `f k` converges uniformly on
`K` to `h⁻¹`. -/
private lemma tendstoUniformlyOn_inv_of_compact {E : Type*} [TopologicalSpace E]
    {f : ℕ → E → ℂ} {h : E → ℂ} {K : Set E} (hK : IsCompact K)
    (hh_cont : ContinuousOn h K) (hh_ne : ∀ z ∈ K, h z ≠ 0)
    (hf_ne : ∀ k, ∀ z ∈ K, f k z ≠ 0)
    (hconv : TendstoUniformlyOn (fun k z ↦ (f k z)⁻¹) h atTop K) :
    TendstoUniformlyOn f (fun z ↦ (h z)⁻¹) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨z₀, hz₀K, hmin⟩ := hK.exists_isMinOn hKne hh_cont.norm
  let m : ℝ := ‖h z₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hh_ne z₀ hz₀K)
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  let η : ℝ := min (m / 2) (ε * (m * m / 2))
  have hη_pos : 0 < η := lt_min (half_pos hm_pos) (by positivity)
  filter_upwards [hconv η hη_pos] with k hk z hzK
  have hhz_ge : m ≤ ‖h z‖ := hmin hzK
  have hdiff_lt : ‖h z - (f k z)⁻¹‖ < η := by
    simpa [dist_eq_norm] using hk z hzK
  have hdiff_half : ‖h z - (f k z)⁻¹‖ < m / 2 := lt_of_lt_of_le hdiff_lt (min_le_left _ _)
  have hinv_ge : m / 2 < ‖(f k z)⁻¹‖ := by
    have htri := norm_add_le (h z - (f k z)⁻¹) (f k z)⁻¹
    rw [sub_add_cancel] at htri
    linarith
  have hfk_ne : f k z ≠ 0 := hf_ne k z hzK
  have hhz_ne : h z ≠ 0 := hh_ne z hzK
  have hident : (h z)⁻¹ - f k z = ((f k z)⁻¹ - h z) / ((f k z)⁻¹ * h z) := by
    field_simp [hfk_ne, hhz_ne]
  rw [dist_eq_norm, hident, norm_div, norm_mul, norm_sub_rev]
  have hden_pos : 0 < ‖(f k z)⁻¹‖ * ‖h z‖ := mul_pos (by linarith) (lt_of_lt_of_le hm_pos hhz_ge)
  rw [div_lt_iff₀ hden_pos]
  have hden_ge : m * m / 2 ≤ ‖(f k z)⁻¹‖ * ‖h z‖ := by
    calc m * m / 2 = (m / 2) * m := by ring
      _ ≤ ‖(f k z)⁻¹‖ * ‖h z‖ :=
        mul_le_mul hinv_ge.le hhz_ge hm_pos.le (by linarith)
  calc ‖h z - (f k z)⁻¹‖ < η := hdiff_lt
    _ ≤ ε * (m * m / 2) := min_le_right _ _
    _ ≤ ε * (‖(f k z)⁻¹‖ * ‖h z‖) := mul_le_mul_of_nonneg_left hden_ge hε.le

/-- **Multivariable Hurwitz dichotomy on an open ball**: a locally uniform limit of nonvanishing
holomorphic functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ` is either nowhere zero or
identically zero on the ball (proved by applying one-variable `TauCeti.hurwitz` along complex
lines joining a zero to an arbitrary point). -/
private lemma hurwitz_ball_ne_or_eq_zero {n : ℕ} {δ : ℝ}
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) (Metric.ball 0 δ))
    (hne : ∀ k, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F h atTop (Metric.ball 0 δ)) :
    (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, h z ≠ 0) ∨
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, h z = 0) := by
  by_cases hne_all : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, h z ≠ 0
  · exact Or.inl hne_all
  · right
    push Not at hne_all
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := hne_all
    intro z hz
    let γ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ z₀ + ζ • (z - z₀)
    let U : Set ℂ := γ ⁻¹' Metric.ball 0 δ
    have hγ_diff : Differentiable ℂ γ :=
      (differentiable_const z₀).add (differentiable_id.smul_const (z - z₀))
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage hγ_diff.continuous
    have hU_conv : Convex ℝ U := by
      intro a ha b hb s t hs ht hst
      change γ (s • a + t • b) ∈ Metric.ball 0 δ
      have hlin : γ (s • a + t • b) = s • γ a + t • γ b := by
        dsimp only [γ]
        rw [smul_add, smul_add, add_smul, smul_assoc, smul_assoc]
        calc z₀ + (s • a • (z - z₀) + t • b • (z - z₀))
              = (s • z₀ + t • z₀) + (s • a • (z - z₀) + t • b • (z - z₀)) := by
                rw [← add_smul, hst, one_smul]
            _ = (s • z₀ + s • a • (z - z₀)) + (t • z₀ + t • b • (z - z₀)) := by abel
      rw [hlin]
      exact (convex_ball (0 : EuclideanSpace ℂ (Fin n)) δ) ha hb hs ht hst
    have h0U : (0 : ℂ) ∈ U := by simpa [U, γ] using hz₀
    have h1U : (1 : ℂ) ∈ U := by simpa [U, γ] using hz
    have hhurw := TauCeti.hurwitz hU_open hU_conv.isPreconnected
      (Filter.Eventually.of_forall fun k ↦
        (hF k).comp hγ_diff.differentiableOn (mapsTo_preimage γ _))
      (hconv.comp γ (mapsTo_preimage γ _) hγ_diff.continuous.continuousOn)
      (Filter.Frequently.of_forall fun k ζ hζ ↦ hne k (γ ζ) hζ)
    rcases hhurw with hne_U | hzero_U
    · exact absurd (by simpa [γ] using hz₀_eq) (hne_U 0 h0U)
    · simpa [γ] using hzero_U 1 h1U

/-- A family `ℱ₁` of nonvanishing holomorphic functions on `Metric.ball 0 δ` with uniformly bounded
reciprocals `‖(f z)⁻¹‖ ≤ 4` is Montel normal on `Metric.ball 0 δ` (via multivariable Montel on the
reciprocals and multivariable Hurwitz). -/
private lemma isMontelNormalOn_ball_of_ne_zero_inv_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ℱ₁ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ₁ : ∀ f ∈ ℱ₁, DifferentiableOn ℂ f (Metric.ball 0 δ))
    (hinv : ∀ f ∈ ℱ₁, ∀ z ∈ Metric.ball 0 δ, f z ≠ 0 ∧ ‖(f z)⁻¹‖ ≤ 4) :
    IsMontelNormalOn ℱ₁ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ) := by
  let 𝒢 : Set (EuclideanSpace ℂ (Fin n) → ℂ) :=
    { g | ∃ f ∈ ℱ₁, g = fun z ↦ (f z)⁻¹ }
  have h𝒢_diff : ∀ g ∈ 𝒢, DifferentiableOn ℂ g (Metric.ball 0 δ) := by
    rintro _ ⟨f, hf, rfl⟩ z hz
    exact (hℱ₁ f hf z hz).inv (hinv f hf z hz).1
  have h𝒢_norm : IsMontelNormalOn 𝒢 (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ) :=
    isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
      (convex_ball 0 δ).isPreconnected h𝒢_diff fun K hK _ ↦
        ⟨4, fun _ ⟨f, hf, hg⟩ z hzK ↦ hg ▸ (hinv f hf z (hK hzK)).2⟩
  rw [isMontelNormalOn_iff]
  intro f hf
  obtain ⟨φ, hφ_strict, hcase⟩ := h𝒢_norm (fun k z ↦ (f k z)⁻¹) fun k ↦ ⟨f k, hf k, rfl⟩
  rcases hcase with ⟨h, hh_diff, hconv⟩ | hinf
  · have hhurw := hurwitz_ball_ne_or_eq_zero
      (fun k z hz ↦
        (hℱ₁ (f (φ k)) (hf (φ k)) z hz).inv (hinv (f (φ k)) (hf (φ k)) z hz).1)
      (fun k z hz ↦ inv_ne_zero (hinv (f (φ k)) (hf (φ k)) z hz).1) hconv
    rcases hhurw with hh_ne | hh_zero
    · refine ⟨φ, hφ_strict, Or.inl ⟨fun z ↦ (h z)⁻¹,
        fun z hz ↦ (hh_diff z hz).inv (hh_ne z hz), ?_⟩⟩
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
      intro K hK hK_cpt
      exact tendstoUniformlyOn_inv_of_compact hK_cpt (hh_diff.continuousOn.mono hK)
        (fun z hz ↦ hh_ne z (hK hz)) (fun k z hz ↦ (hinv (f (φ k)) (hf (φ k)) z (hK hz)).1)
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp
          (hconv.mono hK))
    · refine ⟨φ, hφ_strict, Or.inr ?_⟩
      rw [tendstoLocallyUniformlyToInftyOn_iff]
      intro K hK hK_cpt M
      let M₁ : ℝ := max M 1
      have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp
        (hconv.mono hK)
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      filter_upwards [hunif M₁⁻¹ (inv_pos.mpr hM₁_pos)] with k hk z hzK
      have hdist : ‖(f (φ k) z)⁻¹‖ < M₁⁻¹ := by
        have hk' := hk z hzK
        rw [hh_zero z (hK hzK), dist_zero_left] at hk'
        exact hk'
      rw [norm_inv] at hdist
      have hne : f (φ k) z ≠ 0 := (hinv (f (φ k)) (hf (φ k)) z (hK hzK)).1
      have hgt : M₁ < ‖f (φ k) z‖ :=
        (inv_lt_inv₀ (norm_pos_iff.mpr hne) hM₁_pos).mp hdist
      exact (le_max_left M 1).trans hgt.le
  · exfalso
    obtain ⟨k, hk⟩ := (hinf {0} (singleton_subset_iff.mpr (Metric.mem_ball_self hδ))
      isCompact_singleton 5).exists
    have hge := hk 0 (mem_singleton 0)
    have hle := (hinv (f (φ k)) (hf (φ k)) 0 (Metric.mem_ball_self hδ)).2
    linarith

end LocalAlexanderHelpers

section LocalAlexanderTheorem

/-- **General-radius local version of Alexander's theorem**: if `ℱ` is a family of holomorphic
functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r` (`r > 0`) such that for every unit
direction `c ∈ Metric.sphere 0 1` the restricted family `{ ζ ↦ f (ζ • c) | f ∈ ℱ }` is Montel
normal at `0 ∈ ℂ`, then there exists `0 < δ ≤ r` such that `ℱ` is Montel normal on
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ`. -/
theorem isMontelNormalOn_ball_of_forall_sphere_isMontelNormalAt {n : ℕ}
    {r : ℝ} (hr : 0 < r) {ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 r))
    (hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c } 0) :
    ∃ δ > 0, δ ≤ r ∧ IsMontelNormalOn ℱ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨r, hr, le_rfl, ?_⟩
    rw [isMontelNormalOn_iff]
    intro f _
    by_cases hbdd0 : ∃ B : ℝ, ∀ N : ℕ, ∃ k ≥ N, ‖f k 0‖ ≤ B
    · obtain ⟨B, hB⟩ := hbdd0
      let φ : ℕ → ℕ := Nat.rec (hB 0).choose fun _ prev ↦ (hB (prev + 1)).choose
      have hφ_strict : StrictMono φ :=
        strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hB (φ j + 1)).choose_spec.1
      have hφ_bdd : ∀ j, ‖f (φ j) 0‖ ≤ B := fun j ↦ by
        cases j with
        | zero => exact (hB 0).choose_spec.2
        | succ j => exact (hB (φ j + 1)).choose_spec.2
      have hmem : ∀ j, f (φ j) 0 ∈ Metric.closedBall (0 : ℂ) B := fun j ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hφ_bdd j
      obtain ⟨a, _, σ, hσ_strict, hconv⟩ :=
        (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hmem
      refine ⟨φ ∘ σ, hφ_strict.comp hσ_strict, Or.inl ⟨fun _ ↦ a, differentiableOn_const a, ?_⟩⟩
      refine (tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).tendstoLocallyUniformlyOn
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hconv ε hε)] with
        j hj z _
      have hz0 : z = 0 := Subsingleton.elim z 0
      simpa [hz0, dist_comm] using hj
    · push Not at hbdd0
      have hinf0 : Tendsto (fun k ↦ ‖f k 0‖) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦
          let ⟨N, hN⟩ := hbdd0 b; ⟨N, fun k hk ↦ (hN k hk).le⟩
      refine ⟨id, strictMono_id, Or.inr ?_⟩
      rw [tendstoLocallyUniformlyToInftyOn_iff]
      intro K _ _ M
      filter_upwards [hinf0.eventually (Filter.eventually_ge_atTop M)] with k hk z _
      have hz0 : z = 0 := Subsingleton.elim z 0
      simpa [hz0] using hk
  · let ℱ₀ : Set (EuclideanSpace ℂ (Fin n) → ℂ) := { f ∈ ℱ | ‖f 0‖ ≤ 1 }
    let ℱ₁ : Set (EuclideanSpace ℂ (Fin n) → ℂ) := { f ∈ ℱ | 1 ≤ ‖f 0‖ }
    have hrad₀ : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ₀, g = restrictOriginLine f u } 0 :=
      fun u hu ↦ (hrad u hu).mono_family fun _ ⟨f, hf, hg⟩ ↦ ⟨f, hf.1, hg⟩
    have hrad₁ : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ₁, g = restrictOriginLine f u } 0 :=
      fun u hu ↦ (hrad u hu).mono_family fun _ ⟨f, hf, hg⟩ ↦ ⟨f, hf.1, hg⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le, M₀, hM₀⟩ := exists_ball_bound_of_origin_le_one (ℱ₀ := ℱ₀) hn hr
      (fun f hf ↦ hℱ f hf.1) (fun f hf ↦ hf.2) hrad₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hinv₁⟩ :=
      exists_ball_ne_zero_inv_le_of_origin_ge_one (ℱ₁ := ℱ₁) hn hr
        (fun f hf ↦ hℱ f hf.1) (fun f hf ↦ hf.2) hrad₁
    have hnorm₀ : IsMontelNormalOn ℱ₀ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ₀) :=
      isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
        (convex_ball 0 δ₀).isPreconnected
        (fun f hf ↦ (hℱ f hf.1).mono (Metric.ball_subset_ball hδ₀_le))
        fun K hK _ ↦ ⟨M₀, fun f hf z hzK ↦ hM₀ f hf z (hK hzK)⟩
    have hnorm₁ : IsMontelNormalOn ℱ₁ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ₁) :=
      isMontelNormalOn_ball_of_ne_zero_inv_le hδ₁_pos
        (fun f hf ↦ (hℱ f hf.1).mono (Metric.ball_subset_ball hδ₁_le)) hinv₁
    let δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    have hδ_le : δ ≤ r := (min_le_left _ _).trans hδ₀_le
    have hnorm₀' : IsMontelNormalOn ℱ₀ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ) :=
      hnorm₀.mono (Metric.ball_subset_ball (min_le_left _ _))
    have hnorm₁' : IsMontelNormalOn ℱ₁ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ) :=
      hnorm₁.mono (Metric.ball_subset_ball (min_le_right _ _))
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    rw [isMontelNormalOn_iff]
    intro f hf
    by_cases hinf₀ : ∀ N : ℕ, ∃ k ≥ N, ‖f k 0‖ ≤ 1
    · let φ : ℕ → ℕ := Nat.rec (hinf₀ 0).choose fun _ prev ↦ (hinf₀ (prev + 1)).choose
      have hφ_strict : StrictMono φ :=
        strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hinf₀ (φ j + 1)).choose_spec.1
      have hφ_mem : ∀ j, f (φ j) ∈ ℱ₀ := fun j ↦ by
        refine ⟨hf (φ j), ?_⟩
        cases j with
        | zero => exact (hinf₀ 0).choose_spec.2
        | succ j => exact (hinf₀ (φ j + 1)).choose_spec.2
      obtain ⟨σ, hσ_strict, hsub⟩ := hnorm₀' (fun j ↦ f (φ j)) hφ_mem
      exact ⟨φ ∘ σ, hφ_strict.comp hσ_strict, hsub⟩
    · push Not at hinf₀
      obtain ⟨N, hN⟩ := hinf₀
      let φ : ℕ → ℕ := fun k ↦ k + N
      have hφ_strict : StrictMono φ := fun _ _ h ↦ Nat.add_lt_add_right h N
      have hφ_mem : ∀ k, f (φ k) ∈ ℱ₁ := fun k ↦
        ⟨hf (φ k), (hN (k + N) (Nat.le_add_left N k)).le⟩
      obtain ⟨σ, hσ_strict, hsub⟩ := hnorm₁' (fun k ↦ f (φ k)) hφ_mem
      exact ⟨φ ∘ σ, hφ_strict.comp hσ_strict, hsub⟩

/-- **Local Alexander's theorem on the unit ball**: if `ℱ` is a family of holomorphic functions on
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` whose restriction to every complex line through the
origin is Montel normal at `0 ∈ ℂ`, then `ℱ` is Montel normal at `0 ∈ ℂⁿ`. -/
theorem isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine {n : ℕ}
    {ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1))
    (hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c } 0) :
    IsMontelNormalAt ℱ 0 := by
  obtain ⟨δ, hδ_pos, _, hnorm⟩ :=
    isMontelNormalOn_ball_of_forall_sphere_isMontelNormalAt zero_lt_one hℱ hrad
  exact ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, hnorm⟩

/-- **Full equivalence for Local Alexander's theorem**: a family `ℱ` of holomorphic functions on
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` is Montel normal at `0` if and only if its
restriction to every complex line through the origin is Montel normal at `0 ∈ ℂ`. -/
theorem isMontelNormalAt_zero_iff_forall_sphere_restrictOriginLine {n : ℕ}
    {ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsMontelNormalAt ℱ 0 ↔
      ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c } 0 := by
  refine ⟨fun hnorm c hc ↦ ?_,
    isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine hℱ⟩
  obtain ⟨U, hU_open, h0U, hU_norm⟩ := isMontelNormalAt_iff.mp hnorm
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have hc1 : ‖c‖ = 1 := by simpa using hc
  have hmaps : MapsTo (fun ζ : ℂ ↦ ζ • c) (Metric.ball (0 : ℂ) ρ) U := fun ζ hζ ↦ by
    apply hρ_sub
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_smul, hc1, mul_one]
    exact hζ
  refine ⟨Metric.ball (0 : ℂ) ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos, ?_⟩
  rw [isMontelNormalOn_iff]
  intro g hg
  choose f hf hfg using hg
  obtain ⟨φ, hφ_strict, hcase⟩ := hU_norm f hf
  refine ⟨φ, hφ_strict, ?_⟩
  rcases hcase with ⟨L, hL_diff, hconv⟩ | hinf
  · refine Or.inl ⟨restrictOriginLine L c, ?_, ?_⟩
    · rw [restrictOriginLine_def]
      exact hL_diff.comp (differentiable_id.smul_const c).differentiableOn hmaps
    · have hcomp := hconv.comp (fun ζ : ℂ ↦ ζ • c) hmaps
        (continuous_id.smul continuous_const).continuousOn
      rw [restrictOriginLine_def]
      refine hcomp.congr fun k ζ _ ↦ ?_
      rw [hfg (φ k), restrictOriginLine_apply]
      rfl
  · refine Or.inr ?_
    rw [tendstoLocallyUniformlyToInftyOn_iff]
    intro K hKball hK_cpt M
    have hKc_cpt : IsCompact ((fun ζ : ℂ ↦ ζ • c) '' K) :=
      hK_cpt.image (continuous_id.smul continuous_const)
    have hKc_sub : (fun ζ : ℂ ↦ ζ • c) '' K ⊆ U :=
      image_subset_iff.mpr (hKball.trans hmaps)
    filter_upwards [hinf _ hKc_sub hKc_cpt M] with k hk ζ hζK
    rw [hfg (φ k), restrictOriginLine_apply]
    exact hk (ζ • c) (mem_image_of_mem _ hζK)

end LocalAlexanderTheorem

section HartogsViaLocalAlexander

/-- **Local normality of homogeneous partial sums**: if a formal power series
`F : MvPowerSeries (Fin n) ℂ` converges along every complex line through the origin, then the
family of its homogeneous partial sums `f_m(z) = ∑_{k ≤ m} homogPart F k z` is Montel normal at
`0 ∈ ℂⁿ`. -/
theorem isMontelNormalAt_partialSums_of_forall_sphere_restrictLine {n : ℕ}
    {F : MvPowerSeries (Fin n) ℂ}
    (hconv : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsConvergentPowerSeries (restrictLine F c)) :
    IsMontelNormalAt
      (Set.range fun m : ℕ ↦ fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ k ∈ Finset.range (m + 1), homogPart F k z) 0 := by
  let S_part : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun m z ↦
    ∑ k ∈ Finset.range (m + 1), homogPart F k z
  have hdiff : ∀ f ∈ Set.range S_part, DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rintro _ ⟨m, rfl⟩
    exact (Differentiable.fun_sum fun k _ ↦ differentiable_homogPart F k).differentiableOn
  refine isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine hdiff fun c hc ↦ ?_
  obtain ⟨r, hr_pos, M, hM⟩ := isConvergentPowerSeries_iff_exists_bound.mp (hconv c hc)
  refine ⟨Metric.ball (0 : ℂ) (r / 2), Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hr_pos), ?_⟩
  refine isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
    (convex_ball (0 : ℂ) (r / 2)).isPreconnected ?_ fun K hK _ ↦ ⟨2 * max M 0, ?_⟩
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    rw [restrictOriginLine_def]
    exact ((Differentiable.fun_sum fun k _ ↦ differentiable_homogPart F k).comp
      (differentiable_id.smul_const c)).differentiableOn
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩ ζ hζK
    have hζ_lt : ‖ζ‖ < r / 2 := mem_ball_zero_iff.mp (hK hζK)
    rw [restrictOriginLine_apply]
    dsimp only [S_part]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ‖homogPart F k (ζ • c)‖ ≤ max M 0 * (1 / 2 : ℝ) ^ k := fun k _ ↦ by
      rw [homogPart_smul, homogPart_eq_restrictLine_coeff, norm_mul, norm_pow]
      calc ‖ζ‖ ^ k * ‖(restrictLine F c).coeff k‖
            ≤ (r / 2) ^ k * ‖(restrictLine F c).coeff k‖ := by gcongr
        _ = (‖(restrictLine F c).coeff k‖ * r ^ k) * (1 / 2 : ℝ) ^ k := by
              rw [show r / 2 = r * (1 / 2 : ℝ) by ring, mul_pow]; ring
        _ ≤ max M 0 * (1 / 2 : ℝ) ^ k := by
              gcongr
              exact (hM k).trans (le_max_left M 0)
    have hgeom : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have h1 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
        simpa [one_div] using hasSum_geometric_two
      calc ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k
            ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
              h1.summable.sum_le_tsum (Finset.range (m + 1)) fun k _ ↦ by positivity
        _ = 2 := h1.tsum_eq
    calc ‖∑ k ∈ Finset.range (m + 1), homogPart F k (ζ • c)‖
          ≤ ∑ k ∈ Finset.range (m + 1), ‖homogPart F k (ζ • c)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), (max M 0 * (1 / 2 : ℝ) ^ k) := Finset.sum_le_sum hterm
      _ = max M 0 * ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ max M 0 * 2 := mul_le_mul_of_nonneg_left hgeom (le_max_right M 0)
      _ = 2 * max M 0 := mul_comm _ _

/-- **Hartogs's formal power series theorem via Local Alexander's theorem**: if the restriction of
`F : MvPowerSeries (Fin n) ℂ` to every complex line through the origin is convergent, then `F` is
convergent. Proved via local normality of the homogeneous partial sums (`LocalAlexanderTheorem`)
and `isConvergentMvPowerSeries_of_isMontelNormalAt_partialSums`. -/
theorem isConvergentMvPowerSeries_of_forall_sphere_restrictLine_via_localAlexander {n : ℕ}
    {F : MvPowerSeries (Fin n) ℂ}
    (hconv : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsConvergentPowerSeries (restrictLine F c)) :
    IsConvergentMvPowerSeries F :=
  isConvergentMvPowerSeries_of_isMontelNormalAt_partialSums
    (isMontelNormalAt_partialSums_of_forall_sphere_restrictLine hconv)

end HartogsViaLocalAlexander

section Witnesses

/-- **Non-vacuity and local-vs-global separation witness in dimension `n = 2`**: the family
`{ z ↦ (2 * z 0) ^ k | k : ℕ }` is holomorphic on `𝔹²`, radially Montel normal at `0 ∈ ℂ` along
every unit direction, and Montel normal at `0 ∈ ℂ²`, yet is not Montel normal on the whole unit
ball `𝔹²`. -/
theorem isMontelNormalAt_zero_not_unitBall_doubleProjPowFamily_fin_two :
    let ℱ : Set (EuclideanSpace ℂ (Fin 2) → ℂ) :=
      Set.range fun k : ℕ ↦ fun z : EuclideanSpace ℂ (Fin 2) ↦ (2 * z 0) ^ k
    (∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1)) ∧
    (∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c } 0) ∧
    IsMontelNormalAt ℱ 0 ∧
    ¬ IsMontelNormalOn ℱ (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  intro ℱ
  have hℱ_diff : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rintro _ ⟨k, rfl⟩
    have h0 : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
    exact ((h0.const_mul 2).pow k).differentiableOn
  have hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      IsMontelNormalAt { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c } 0 := by
    intro c hc
    have hc1 : ‖c‖ = 1 := by simpa using hc
    have hc0 : ‖c 0‖ ≤ 1 := (PiLp.norm_apply_le c 0).trans hc1.le
    refine ⟨Metric.ball (0 : ℂ) (1 / 2), Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num), ?_⟩
    refine isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
      (convex_ball (0 : ℂ) (1 / 2)).isPreconnected ?_ fun K hK _ ↦ ⟨1, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact (differentiableOn_restrictOriginLine (hℱ_diff f hf) hc1.le).mono
        (Metric.ball_subset_ball (by norm_num))
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩ ζ hζK
      have hζ_lt : ‖ζ‖ < 1 / 2 := mem_ball_zero_iff.mp (hK hζK)
      rw [restrictOriginLine_apply]
      dsimp only
      rw [PiLp.smul_apply, smul_eq_mul, norm_pow, norm_mul, norm_mul, norm_ofNat]
      have hbase : 2 * (‖ζ‖ * ‖c 0‖) ≤ 1 := by
        calc 2 * (‖ζ‖ * ‖c 0‖) ≤ 2 * ((1 / 2) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hζ_lt.le hc0 (norm_nonneg _) (by norm_num)) (by norm_num)
          _ = 1 := by norm_num
      exact pow_le_one₀ (by positivity) hbase
  have hloc : IsMontelNormalAt ℱ 0 :=
    isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine hℱ_diff hrad
  refine ⟨hℱ_diff, hrad, hloc, fun hnorm ↦ ?_⟩
  obtain ⟨φ, hφ_strict, hcase⟩ := hnorm (fun k z ↦ (2 * z 0) ^ k) fun k ↦ ⟨k, rfl⟩
  let p : EuclideanSpace ℂ (Fin 2) := ((3 / 4 : ℂ)) • EuclideanSpace.single 0 (1 : ℂ)
  have hp_ball : p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, norm_smul]
    simp; norm_num
  have hp0 : 2 * p 0 = (3 / 2 : ℂ) := by
    simp [p]; ring
  rcases hcase with ⟨L, _, hconv⟩ | hinf
  · have ht := (hconv.tendsto_at hp_ball).norm
    have htop : Tendsto (fun k ↦ ‖(2 * p 0) ^ φ k‖) atTop atTop := by
      have hpow : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ φ k) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).comp
          hφ_strict.tendsto_atTop
      refine hpow.congr fun k ↦ ?_
      rw [hp0, norm_pow, norm_div, norm_ofNat, norm_ofNat]
    obtain ⟨j, hj1, hj2⟩ := ((ht.eventually (Metric.ball_mem_nhds ‖L p‖ zero_lt_one)).and
      (htop.eventually (Filter.eventually_ge_atTop (‖L p‖ + 2)))).exists
    rw [Real.dist_eq] at hj1
    linarith [(abs_lt.mp hj1).2]
  · obtain ⟨k, hk1, hk2⟩ := ((Filter.eventually_ge_atTop 1).and
      (hinf {0} (singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))
        isCompact_singleton 2)).exists
    have hge := hk2 0 (mem_singleton 0)
    have hφk_ne : φ k ≠ 0 :=
      Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (hk1.trans (hφ_strict.id_le k)))
    simp [zero_pow hφk_ne] at hge
    linarith

/-- **Failure of local normality witness in dimension `n = 2`**: the family
`{ z ↦ (k : ℂ) * z 0 | k : ℕ }` is not Montel normal at `0 ∈ ℂ²`. -/
theorem not_isMontelNormalAt_zero_unboundedProjFamily_fin_two :
    let ℱ : Set (EuclideanSpace ℂ (Fin 2) → ℂ) :=
      Set.range fun k : ℕ ↦ fun z : EuclideanSpace ℂ (Fin 2) ↦ (k : ℂ) * z 0
    ¬ IsMontelNormalAt ℱ 0 := by
  intro ℱ hnorm
  obtain ⟨U, hU_open, h0U, hU_norm⟩ := isMontelNormalAt_iff.mp hnorm
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  obtain ⟨φ, hφ_strict, hcase⟩ := hU_norm (fun k z ↦ (k : ℂ) * z 0) fun k ↦ ⟨k, rfl⟩
  let p : EuclideanSpace ℂ (Fin 2) := ((r / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 (1 : ℂ)
  have hpU : p ∈ U := by
    apply hr_sub
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr_pos).le]
    simp [half_lt_self hr_pos]
  have hp0 : p 0 = ((r / 2 : ℝ) : ℂ) := by simp [p]
  rcases hcase with ⟨L, _, hconv⟩ | hinf
  · have ht := (hconv.tendsto_at hpU).norm
    have htop : Tendsto (fun k ↦ ‖(φ k : ℂ) * p 0‖) atTop atTop := by
      have hnat : Tendsto (fun k : ℕ ↦ ((φ k : ℕ) : ℝ) * (r / 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_strict.tendsto_atTop).atTop_mul_const
          (half_pos hr_pos)
      refine hnat.congr fun k ↦ ?_
      rw [norm_mul, Complex.norm_natCast, hp0, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr_pos).le]
    obtain ⟨j, hj1, hj2⟩ := ((ht.eventually (Metric.ball_mem_nhds ‖L p‖ zero_lt_one)).and
      (htop.eventually (Filter.eventually_ge_atTop (‖L p‖ + 2)))).exists
    rw [Real.dist_eq] at hj1
    linarith [(abs_lt.mp hj1).2]
  · obtain ⟨j, hj⟩ := (hinf {0} (singleton_subset_iff.mpr h0U) isCompact_singleton 1).exists
    have hge := hj 0 (mem_singleton 0)
    simp at hge
    linarith

end Witnesses

end Papers.arxiv_2601_20603
