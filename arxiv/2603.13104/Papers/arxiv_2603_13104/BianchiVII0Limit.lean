module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.BianchiVII0
public import PaperLib.Analysis.ODE.TwoSidedLimit

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bianchi Type VII₀ Subcritical and Critical Limit Sets in Hořava Gravity

Subcritical (`v ∈ (0, 1 / 2)`) and critical (`v = 1 / 2`) forward and backward asymptotic
limit-set classifications for the dominant vacuum Bianchi type `VII₀` subsystem on
`BianchiVII0Pos1Five`, together with shared compact-trapping and Kasner LaSalle convergence
helpers used by the supercritical analysis in `Papers.arxiv_2603_13104.BianchiVII0Super`,
proved under standard Lean axioms (`main.tex`).

Core geometry, global existence, and boundedness results reside in
`Papers.arxiv_2603_13104.BianchiVII0`.

## Main declarations

* **Compact trapping & LaSalle helpers**: `vii0CompactBox`, `isCompact_vii0CompactBox`,
  `exists_mem_vii0CompactBox_of_isBounded`, `finite_kasnerCircle5_zero_eq`, `not_bdd_exp_orbit`,
  `mem_kasnerCircle5_or_lrs_of_completeSol_sigmaSq_one`, `rate_nonpos_atTop_of_tendsto_zero`,
  `rate_nonneg_atBot_of_tendsto_zero`, `tendsto_kasnerCircle5_of_bounded_ray`,
  `tendsto_kasnerStableSet_of_forward_bounded`, `omegaLimitSet_eq_empty_of_coord_atTop`,
  `alphaLimitSet_eq_empty_of_coord_atBot`.
* **Subcritical limit sets (`v ∈ (0, 1 / 2)`)**: `bianchiVII0Pos1_subcritical_forward`,
  `bianchiVII0Pos1_subcritical_backward`.
* **Critical limit sets (`v = 1 / 2`)**: `bianchi5VF_half_eq_zero_of_mem_lrsMinus5`, `gVII0`,
  `hasDerivAt_gVII0`, `bianchiVII0Pos1_critical_forward`, `bianchiVII0Pos1_critical_backward`.

## Source correspondence & errata

* `main.tex`: `\label{lem:genVIVIIalpha}`. Errata: none.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

/-! ### 1. Shared Kasner LaSalle Helpers and Subcritical Regime `v ∈ (0, 1 / 2)` -/

section SubcriticalAndKasnerLaSalle

/-- Compact trapping box `vii0CompactBox M` in `BianchiVII0` slice `N₁ = 0`, `N₂, N₃ ≥ 0`,
`N₂ + N₃ ≤ M`. -/
def vii0CompactBox (M : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ y 3 + y 4 ≤ M}

theorem vii0CompactBox_def (M : ℝ) :
    vii0CompactBox M =
      {y | constraint5 y = 0 ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ y 3 + y 4 ≤ M} := by rfl

@[simp, grind =] theorem mem_vii0CompactBox_iff {M : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ vii0CompactBox M ↔
      constraint5 y = 0 ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ y 3 + y 4 ≤ M := by rfl

theorem isCompact_vii0CompactBox (M : ℝ) : IsCompact (vii0CompactBox M) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨(isClosed_eq continuous_constraint5 continuous_const).inter <|
      (isClosed_eq (continuous_coord5 2) continuous_const).inter <|
      (isClosed_le continuous_const (continuous_coord5 3)).inter <|
      (isClosed_le continuous_const (continuous_coord5 4)).inter <|
      isClosed_le ((continuous_coord5 3).add (continuous_coord5 4)) continuous_const, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (2 + 2 * max 0 M ^ 2), fun y hy ↦ ?_⟩
  obtain ⟨hc, h2, h3, h4, h34⟩ := mem_vii0CompactBox_iff.mp hy
  have hb := vii0_bounds_of_constraint hc h2
  have h3M : y 3 ≤ max 0 M := (by linarith : y 3 ≤ M).trans (le_max_right 0 M)
  have h4M : y 4 ≤ max 0 M := (by linarith : y 4 ≤ M).trans (le_max_right 0 M)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]; simp only [Real.norm_eq_abs, sq_abs, h2]
  exact Real.sqrt_le_sqrt
    (by nlinarith [hb.2.1, hb.2.2.1, pow_le_pow_left₀ h3 h3M 2, pow_le_pow_left₀ h4 h4M 2])

theorem exists_mem_vii0CompactBox_of_isBounded {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {S : Set ℝ} (hmem : ∀ t ∈ S, γ t ∈ BianchiVII0Pos1Five)
    (hbdd : Bornology.IsBounded (γ '' S)) :
    ∃ M > 0, ∀ t ∈ S, γ t ∈ vii0CompactBox M := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨2 * max 1 B, by positivity, fun t ht ↦ ?_⟩
  have hy := hmem t ht
  have hn : ‖γ t‖ ≤ max 1 B := (hB _ ⟨t, ht, rfl⟩).trans (le_max_right 1 B)
  have h3 : γ t 3 ≤ max 1 B := (le_abs_self _).trans ((PiLp.norm_apply_le (γ t) 3).trans hn)
  have h4 : γ t 4 ≤ max 1 B := (le_abs_self _).trans ((PiLp.norm_apply_le (γ t) 4).trans hn)
  exact mem_vii0CompactBox_iff.mpr ⟨hy.1, hy.2.1, hy.2.2.1.le, hy.2.2.2.le, by linarith⟩

theorem finite_kasnerCircle5_zero_eq (s : ℝ) :
    {y ∈ kasnerCircle5 | y 0 = s}.Finite := by
  let q₁ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![s, Real.sqrt (1 - s ^ 2), 0, 0, 0]
  let q₂ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![s, -Real.sqrt (1 - s ^ 2), 0, 0, 0]
  refine ((Set.finite_singleton q₁).insert q₂).subset fun y ⟨hy, h0⟩ ↦ ?_
  rcases mem_kasnerCircle5_iff.mp hy with ⟨h2, h3, h4, hsq⟩
  rw [h0] at hsq
  have h1sq : y 1 ^ 2 = Real.sqrt (1 - s ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (y 1)])]; linarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h1sq).elim
    (fun h1 ↦ Or.inr (mem_singleton_iff.mpr (euclidean_fin5_ext h0 h1 h2 h3 h4)))
    fun h1 ↦ Or.inl (euclidean_fin5_ext h0 h1 h2 h3 h4)

theorem not_bdd_exp_orbit {a c M : ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (h : ∀ t : ℝ, c * Real.exp (a * t) ≤ M) : False := by
  let M₁ : ℝ := max 1 M
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  let t : ℝ := (Real.log (M₁ / c) + 1) / a
  have hval : c * Real.exp (a * t) = M₁ * Real.exp 1 := by
    rw [mul_div_cancel₀ _ ha, Real.exp_add, Real.exp_log (div_pos hM₁ hc)]; field_simp [hc.ne']
  linarith [h t, le_max_right 1 M,
    mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr zero_lt_one) hM₁]

theorem mem_kasnerCircle5_or_lrs_of_completeSol_sigmaSq_one {v M : ℝ} (hv : 0 < v)
    {z : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hz : ODE.IsCompleteODESol (bianchi5VF v) (vii0CompactBox M) z)
    (hsig : ∀ t : ℝ, 1 - sigmaSq5 (z t) = 0) :
    z 0 ∈ kasnerCircle5 ∨ (v = 1 / 2 ∧ z 0 ∈ LRSMinus5) := by
  have hbox0 := mem_vii0CompactBox_iff.mp (hz.mem 0)
  have h34 : ∀ t : ℝ, z t 3 = z t 4 := fun t ↦ by
    have hbt := mem_vii0CompactBox_iff.mp (hz.mem t)
    have heq := vii0_constraint_eq hbt.1 hbt.2.1
    have hs := hsig t; rw [sigmaSq5_def] at hs; nlinarith [sq_nonneg (z t 3 - z t 4)]
  by_cases h30 : z 0 3 = 0
  · left
    exact ⟨hbox0.2.1, h30, (h34 0).symm.trans h30, by linarith [hsig 0, sigmaSq5_def (z 0)]⟩
  · have h3pos : 0 < z 0 3 := lt_of_le_of_ne hbox0.2.2.1 (Ne.symm h30)
    have hd_sub := ((hasDerivWithinAt_vii0_combinations (hz.hasDerivAt 0).hasDerivWithinAt
      hbox0.1 hbox0.2.1).2.2.1).hasDerivAt Filter.univ_mem
    have hzero_sub : HasDerivAt (fun t ↦ z t 3 - z t 4) 0 0 := by
      simpa [sub_eq_zero.mpr (h34 _)] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hderiv_eq := neg_eq_zero.mp (by
      have h := hd_sub.unique hzero_sub; rwa [h34 0, sub_self, mul_zero, zero_sub] at h)
    have h10 : z 0 1 = 0 := by
      have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hpos4 : 0 < z 0 4 := h34 0 ▸ h3pos
      rcases mul_eq_zero.mp hderiv_eq with hmul | hsum
      · exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hrt3)
      · linarith
    have h0sq : z 0 0 ^ 2 = 1 := by
      linarith [hsig 0, sigmaSq5_def (z 0), sq_eq_zero_iff.mpr h10]
    have hz_ode : IsODE5On v z univ := fun t _ ↦ (hz.hasDerivAt t).hasDerivWithinAt
    rcases sq_eq_one_iff.mp h0sq with h01 | h0n1
    · exfalso
      have hlrs : z 0 ∈ LRSPlus5 := ⟨h01, h10, hbox0.2.1, h34 0, h30⟩
      exact not_bdd_exp_orbit (a := -4 * (v + 1 / 2)) (M := M)
        (show -4 * (v + 1 / 2) < 0 by linarith).ne h3pos fun t ↦ by
          obtain ⟨_, _, _, _, hd3⟩ :=
            lrsPlus5_orbit_eq convex_univ (mem_univ 0) hz_ode hlrs (mem_univ t)
          rw [sub_zero] at hd3
          have hbox := mem_vii0CompactBox_iff.mp (hz.mem t)
          linarith [hbox.2.2.2.1, hbox.2.2.2.2, hd3]
    · have hlrs : z 0 ∈ LRSMinus5 := ⟨h0n1, h10, hbox0.2.1, h34 0, h30⟩
      by_cases hvh : v = 1 / 2
      · exact Or.inr ⟨hvh, hlrs⟩
      · exfalso
        exact not_bdd_exp_orbit (a := -4 * (v - 1 / 2)) (M := M)
          (show -4 * (v - 1 / 2) ≠ 0 by intro h; apply hvh; linarith) h3pos fun t ↦ by
            obtain ⟨_, _, _, _, hd3⟩ :=
              lrsMinus5_orbit_eq convex_univ (mem_univ 0) hz_ode hlrs (mem_univ t)
            rw [sub_zero] at hd3
            have hbox := mem_vii0CompactBox_iff.mp (hz.mem t)
            linarith [hbox.2.2.2.1, hbox.2.2.2.2, hd3]

theorem rate_nonpos_atTop_of_tendsto_zero {u a : ℝ → ℝ} (hu_pos : ∀ t, 0 < u t)
    (hu_lim : Tendsto u atTop (𝓝 0)) (hd : ∀ t, HasDerivAt u (a t * u t) t)
    {r : ℝ} (ha_lim : Tendsto a atTop (𝓝 r)) : r ≤ 0 := by
  by_contra hr_pos; push Not at hr_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ha_lim.eventually (Ioi_mem_nhds hr_pos))
  have hmono : MonotoneOn u (Ici T) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
    fun t ht ↦ mul_nonneg (mem_Ioi.mp (hT t (interior_subset ht))).le (hu_pos t).le
  linarith [hu_pos T, ge_of_tendsto hu_lim
    (eventually_atTop.mpr ⟨T, fun t ht ↦ hmono (le_rfl : T ∈ Ici T) ht ht⟩)]

theorem rate_nonneg_atBot_of_tendsto_zero {u a : ℝ → ℝ} (hu_pos : ∀ t, 0 < u t)
    (hu_lim : Tendsto u atBot (𝓝 0)) (hd : ∀ t, HasDerivAt u (a t * u t) t)
    {r : ℝ} (ha_lim : Tendsto a atBot (𝓝 r)) : 0 ≤ r := by
  by_contra hr_neg; push Not at hr_neg
  obtain ⟨T, hT⟩ := eventually_atBot.mp (ha_lim.eventually (Iio_mem_nhds hr_neg))
  have hanti : AntitoneOn u (Iic T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
    fun t ht ↦
      mul_nonpos_of_nonpos_of_nonneg (mem_Iio.mp (hT t (interior_subset ht))).le (hu_pos t).le
  linarith [hu_pos T, ge_of_tendsto hu_lim
    (eventually_atBot.mpr ⟨T, fun t ht ↦ hanti ht (le_rfl : T ∈ Iic T) ht⟩)]

/-- Unified ray LaSalle convergence to `kasnerCircle5` for `δ s := γ (sgn * s)` (`sgn = ±1`). -/
theorem tendsto_kasnerCircle5_of_bounded_ray {v sgn : ℝ} (hv : 0 < v)
    (hsgn : sgn ^ 2 = 1) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) {M : ℝ}
    (hbox : ∀ s ≥ (0 : ℝ), γ (sgn * s) ∈ vii0CompactBox M)
    (hpos_sq : ∀ c : ℝ, (∀ y ∈ ODE.omegaLimitSet (fun s ↦ γ (sgn * s)),
      -sgn * (2 * v * y 0 + 1) ^ 2 = c) →
      Tendsto (fun s ↦ -sgn * (2 * v * γ (sgn * s) 0 + 1) ^ 2) atTop (𝓝 c) → 0 < -sgn * c) :
    ∃ q ∈ kasnerCircle5, Tendsto (fun s ↦ γ (sgn * s)) atTop (𝓝 q) := by
  let K := vii0CompactBox M
  have hK := isCompact_vii0CompactBox M
  let δ : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ γ (sgn * s)
  let vf : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun y ↦ sgn • bianchi5VF v y
  have hδ_box : ∀ s ≥ (0 : ℝ), δ s ∈ K ∧ HasDerivWithinAt δ (vf (δ s)) (Ici 0) s := fun s hs ↦
    ⟨hbox s hs, (((hγ (sgn * s) (mem_univ _)).1.hasDerivAt Filter.univ_mem).scomp s
      ((hasDerivAt_id s).const_mul sgn)).congr_deriv
      (by simp [vf, δ, mul_one]) |>.hasDerivWithinAt⟩
  let V : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ -sgn * (2 * v * y 0 + 1) ^ 2
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ 8 * v * (1 - sigmaSq5 y) * (2 * v * y 0 + 1) ^ 2
  have hV_cont : ContinuousOn V K := (continuous_const.mul
    (((continuous_const.mul (continuous_coord5 0)).add continuous_const).pow 2)).continuousOn
  have hW_cont : ContinuousOn W K := ((continuous_const.mul
    (continuous_const.sub continuous_sigmaSq5)).mul
    (((continuous_const.mul (continuous_coord5 0)).add continuous_const).pow 2)).continuousOn
  have hW_nonneg : ∀ y ∈ K, 0 ≤ W y := fun y hy ↦ mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (vii0_bounds_of_constraint hy.1 hy.2.1).1)) (sq_nonneg _)
  have hv_cont : ContinuousOn vf K :=
    ((contDiff_bianchi5VF v).continuous.const_smul sgn).continuousOn
  have hVd_all (s : ℝ) : HasDerivAt (V ∘ δ) (-W (δ s)) s := by
    have hd0 := (((hasDerivWithinAt_vii0_combinations (hγ (sgn * s) (mem_univ _)).1
      (hγ (sgn * s) (mem_univ _)).2 (hmem (sgn * s)).2.1).1).hasDerivAt
      Filter.univ_mem).scomp s ((hasDerivAt_id s).const_mul sgn)
    refine ((((hd0.const_mul (2 * v)).add_const 1).pow 2).const_mul (-sgn)).congr_deriv ?_
    dsimp [W, δ]; simp only [pow_one]; ring_nf; rw [hsgn]; ring
  have hVd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt (V ∘ δ) (-W (δ s)) (Ici s) s :=
    fun s _ ↦ (hVd_all s).hasDerivWithinAt
  obtain ⟨_, c, hV_lim, hVc⟩ := ODE.omegaLimitSet_subset_zeroSet_of_isCompact hK hδ_box hv_cont
    hV_cont hW_cont hW_nonneg hVd fun _ _ ↦ le_rfl
  let c_sq : ℝ := -sgn * c
  have hc_pos : 0 < c_sq := hpos_sq c hVc hV_lim
  have hsub_fin : ODE.omegaLimitSet δ ⊆ {y ∈ kasnerCircle5 | (2 * v * y 0 + 1) ^ 2 = c_sq} := by
    intro x₀ hx₀
    obtain ⟨z_ray, hz0, hz_sol, hzt⟩ := ODE.exists_completeSol_mem_zeroSet_of_lasalle hK hδ_box
      hv_cont hV_cont hW_cont hW_nonneg hVd (fun _ _ ↦ le_rfl) hx₀
    let z : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ z_ray (sgn * t)
    have hz_fwd : ODE.IsCompleteODESol (bianchi5VF v) K z := ⟨fun t ↦ (hz_sol.mem (sgn * t)).1,
      fun t ↦ ((hz_sol.hasDerivAt (sgn * t)).scomp t
        ((hasDerivAt_id t).const_mul sgn)).congr_deriv
        (by dsimp [vf, z]; rw [mul_one, smul_smul, ← sq, hsgn, one_smul])⟩
    have hz_sq : ∀ u, (2 * v * z_ray u 0 + 1) ^ 2 = c_sq := fun u ↦ by
      have hv_eq := (hzt u).2.trans (hVc x₀ hx₀)
      dsimp [V] at hv_eq; dsimp [c_sq]
      calc (2 * v * z_ray u 0 + 1) ^ 2
          = sgn ^ 2 * (2 * v * z_ray u 0 + 1) ^ 2 := by rw [hsgn, one_mul]
        _ = -sgn * (-sgn * (2 * v * z_ray u 0 + 1) ^ 2) := by ring
        _ = -sgn * c := by rw [hv_eq]
    have hz_sig : ∀ t, 1 - sigmaSq5 (z t) = 0 := fun t ↦ by
      have hw0 : W (z t) = 0 := (hz_sol.mem (sgn * t)).2
      dsimp [W, z] at hw0; rw [hz_sq (sgn * t)] at hw0
      have : 0 < 8 * v * c_sq := by positivity
      nlinarith
    rcases mem_kasnerCircle5_or_lrs_of_completeSol_sigmaSq_one hv hz_fwd hz_sig with
        hkas | ⟨hvh, hl⟩
    · exact ⟨by simpa [z, hz0] using hkas, hz0 ▸ hz_sq 0⟩
    · exfalso
      have h0_zero : (2 * v * z_ray 0 0 + 1) ^ 2 = 0 := by
        have : z 0 0 = -1 := hl.1
        dsimp [z] at this; rw [mul_zero] at this; rw [hvh, this]; norm_num
      linarith [hz_sq 0]
  have hfin : {y ∈ kasnerCircle5 | (2 * v * y 0 + 1) ^ 2 = c_sq}.Finite := by
    let s₁ := (Real.sqrt c_sq - 1) / (2 * v)
    let s₂ := (-Real.sqrt c_sq - 1) / (2 * v)
    refine ((finite_kasnerCircle5_zero_eq s₁).union (finite_kasnerCircle5_zero_eq s₂)).subset ?_
    rintro y ⟨hy, hsq⟩
    have hsq' : (2 * v * y 0 + 1) ^ 2 = Real.sqrt c_sq ^ 2 := by rw [Real.sq_sqrt hc_pos.le, hsq]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq').elim
      (fun h1 ↦ Or.inl ⟨hy, by dsimp [s₁]; field_simp [hv.ne']; linarith⟩)
      fun h1 ↦ Or.inr ⟨hy, by dsimp [s₂]; field_simp [hv.ne']; linarith⟩
  obtain ⟨q, hq_mem, hq_lim⟩ := ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_finite hK
    (fun s hs ↦ (hδ_box s hs).2.continuousWithinAt) (fun s hs ↦ (hδ_box s hs).1) hfin hsub_fin
  exact ⟨q, hq_mem.1, hq_lim⟩

theorem tendsto_kasnerStableSet_of_forward_bounded {v : ℝ} (hv : 0 < v)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) (hbdd : Bornology.IsBounded (γ '' Ici 0))
    (hne_crit : γ 0 0 ≠ -1 / (2 * v)) :
    ∃ q ∈ kasnerStableSetVIVII5 v, Tendsto γ atTop (𝓝 q) ∧ ODE.omegaLimitSet γ = {q} := by
  obtain ⟨M, _, hbox⟩ := exists_mem_vii0CompactBox_of_isBounded (fun t _ ↦ hmem t) hbdd
  obtain ⟨q, hq_kas, hq_lim1⟩ := tendsto_kasnerCircle5_of_bounded_ray hv (sgn := 1) (by norm_num)
    hγ hmem (fun s hs ↦ by simpa using hbox s hs) fun c _ hV_lim ↦ by
      have hdV (s : ℝ) : HasDerivAt (fun τ ↦ -(2 * v * γ τ 0 + 1) ^ 2)
          (-8 * v * (1 - sigmaSq5 (γ s)) * (2 * v * γ s 0 + 1) ^ 2) s :=
        (((((hasDerivWithinAt_vii0_combinations (hγ s (mem_univ s)).1
          (hγ s (mem_univ s)).2 (hmem s).2.1).1).hasDerivAt Filter.univ_mem).const_mul
          (2 * v)).add_const 1 |>.pow 2).neg.congr_deriv (by ring)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s _ ↦ (hdV s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hdV s).hasDerivWithinAt.mono interior_subset) fun s _ ↦ by
          have hsig := (vii0_bounds_of_constraint (hmem s).1 (hmem s).2.1).1
          have h1ms : 0 ≤ 1 - sigmaSq5 (γ s) := sub_nonneg.mpr hsig
          nlinarith [sq_nonneg (2 * v * γ s 0 + 1), mul_nonneg hv.le h1ms]
      have hc_le : c ≤ -(2 * v * γ 0 0 + 1) ^ 2 := le_of_tendsto
        (by simpa using hV_lim)
        (eventually_atTop.mpr ⟨0, fun s hs ↦ hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs⟩)
      have h2v : 2 * v * γ 0 0 + 1 ≠ 0 := fun h ↦ hne_crit (by field_simp [hv.ne']; linarith)
      linarith [sq_pos_of_ne_zero h2v]
  have hq_lim : Tendsto γ atTop (𝓝 q) := by simpa using hq_lim1
  have hsig_q : sigmaSq5 q = 1 := by rw [sigmaSq5_def]; exact hq_kas.2.2.2
  have hcoord_lim (i : Fin 5) := (continuous_coord5 i).tendsto q |>.comp hq_lim
  have hsig_lim : Tendsto (fun t ↦ sigmaSq5 (γ t)) atTop (𝓝 1) := by
    simpa [Function.comp_def, hsig_q] using continuous_sigmaSq5.tendsto q |>.comp hq_lim
  have hr3 := rate_nonpos_atTop_of_tendsto_zero (fun t ↦ (hmem t).2.2.1)
    (by simpa [Function.comp_def, hq_kas.2.1] using hcoord_lim 3)
    (fun t ↦ (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 3).hasDerivAt
      Filter.univ_mem).congr_deriv (by simp [bianchi5VF_apply, Matrix.cons_val]))
    (((hsig_lim.const_mul (2 * v)).add (hcoord_lim 0)).add
      ((hcoord_lim 1).const_mul (Real.sqrt 3)) |>.const_mul (-2))
  have hr4 := rate_nonpos_atTop_of_tendsto_zero (fun t ↦ (hmem t).2.2.2)
    (by simpa [Function.comp_def, hq_kas.2.2.1] using hcoord_lim 4)
    (fun t ↦ (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 4).hasDerivAt
      Filter.univ_mem).congr_deriv (by simp [bianchi5VF_apply, Matrix.cons_val]))
    (((hsig_lim.const_mul (2 * v)).add (hcoord_lim 0)).sub
      ((hcoord_lim 1).const_mul (Real.sqrt 3)) |>.const_mul (-2))
  exact ⟨q, mem_kasnerStableSetVIVII5_iff.mpr ⟨hq_kas, by linarith, by linarith⟩,
    hq_lim, ODE.omegaLimitSet_eq_singleton_of_tendsto hq_lim⟩

private theorem tendsto_kasnerArc23_of_subcritical_backward_bounded {v : ℝ} (hv : 0 < v)
    (hv_sub : v < 1 / 2) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) (hbdd : Bornology.IsBounded (γ '' Iic 0)) :
    ∃ q ∈ kasnerArc2 v ∩ kasnerArc3 v, Tendsto γ atBot (𝓝 q) ∧ ODE.alphaLimitSet γ = {q} := by
  obtain ⟨M, _, hbox⟩ := exists_mem_vii0CompactBox_of_isBounded (fun t _ ↦ hmem t) hbdd
  obtain ⟨q, hq_kas, hq_lim_δ⟩ := tendsto_kasnerCircle5_of_bounded_ray hv (sgn := -1)
    (by norm_num) hγ hmem (fun s hs ↦ by simpa using hbox (-s) (neg_nonpos.mpr hs))
    fun c _ hV_lim ↦ by
      have hge : ∀ s : ℝ, (1 - 2 * v) ^ 2 ≤ -(-1 : ℝ) * (2 * v * γ (-1 * s) 0 + 1) ^ 2 :=
        fun s ↦ by
          have habs := abs_le.mp (vii0_bounds_of_constraint (hmem (-1 * s)).1
            (hmem (-1 * s)).2.1).2.2.2.2.1
          have hfac : 1 - 2 * v ≤ 2 * v * γ (-1 * s) 0 + 1 := by nlinarith
          simpa using pow_le_pow_left₀ (by linarith) hfac 2
      have hc_ge : (1 - 2 * v) ^ 2 ≤ c := ge_of_tendsto hV_lim (Eventually.of_forall hge)
      have : 0 < (1 - 2 * v) ^ 2 := sq_pos_of_pos (by linarith)
      linarith
  have hq_lim : Tendsto γ atBot (𝓝 q) := by
    simpa [Function.comp_def] using hq_lim_δ.comp tendsto_neg_atBot_atTop
  have hsig_q : sigmaSq5 q = 1 := by rw [sigmaSq5_def]; exact hq_kas.2.2.2
  have hcoord_lim (i : Fin 5) := (continuous_coord5 i).tendsto q |>.comp hq_lim
  have hsig_lim : Tendsto (fun t ↦ sigmaSq5 (γ t)) atBot (𝓝 1) := by
    simpa [Function.comp_def, hsig_q] using continuous_sigmaSq5.tendsto q |>.comp hq_lim
  have hr3 := rate_nonneg_atBot_of_tendsto_zero (fun t ↦ (hmem t).2.2.1)
    (by simpa [Function.comp_def, hq_kas.2.1] using hcoord_lim 3)
    (fun t ↦ (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 3).hasDerivAt
      Filter.univ_mem).congr_deriv (by simp [bianchi5VF_apply, Matrix.cons_val]))
    (((hsig_lim.const_mul (2 * v)).add (hcoord_lim 0)).add
      ((hcoord_lim 1).const_mul (Real.sqrt 3)) |>.const_mul (-2))
  have hr4 := rate_nonneg_atBot_of_tendsto_zero (fun t ↦ (hmem t).2.2.2)
    (by simpa [Function.comp_def, hq_kas.2.2.1] using hcoord_lim 4)
    (fun t ↦ (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 4).hasDerivAt
      Filter.univ_mem).congr_deriv (by simp [bianchi5VF_apply, Matrix.cons_val]))
    (((hsig_lim.const_mul (2 * v)).add (hcoord_lim 0)).sub
      ((hcoord_lim 1).const_mul (Real.sqrt 3)) |>.const_mul (-2))
  exact ⟨q, ⟨⟨hq_kas, by linarith⟩, ⟨hq_kas, by linarith⟩⟩, hq_lim,
    ODE.alphaLimitSet_eq_singleton_of_tendsto hq_lim⟩

theorem omegaLimitSet_eq_empty_of_coord_atTop {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {i : Fin 5}
    (h : Tendsto (fun t ↦ γ t i) atTop atTop) : ODE.omegaLimitSet γ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨s, hs_top, hs_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hx
    exact not_tendsto_nhds_of_tendsto_atTop (h.comp hs_top) _
      ((continuous_coord5 i).tendsto x |>.comp hs_lim)

theorem alphaLimitSet_eq_empty_of_coord_atBot {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {i : Fin 5}
    (h : Tendsto (fun t ↦ γ t i) atBot atTop) : ODE.alphaLimitSet γ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨s, hs_bot, hs_lim⟩ := ODE.mem_alphaLimitSet_iff_exists_seq.mp hx
    exact not_tendsto_nhds_of_tendsto_atTop (h.comp hs_bot) _
      ((continuous_coord5 i).tendsto x |>.comp hs_lim)

/-- Subcritical forward asymptotics on `BianchiVII0Pos1Five` (`v ∈ (0, 1 / 2)`). -/
theorem bianchiVII0Pos1_subcritical_forward {v : ℝ} (hv : 0 < v) (hv_sub : v < 1 / 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) :
    (γ 0 ∈ LRSMinus5 →
      (∀ t : ℝ, γ t 3 = γ t 4) ∧ Tendsto (fun t ↦ γ t 3) atTop atTop ∧
        ODE.omegaLimitSet γ = ∅) ∧
    (γ 0 ∉ LRSMinus5 →
      ∃ q ∈ kasnerStableSetVIVII5 v, Tendsto γ atTop (𝓝 q) ∧ ODE.omegaLimitSet γ = {q}) := by
  refine ⟨fun hm ↦ ?_, fun hnot ↦ ?_⟩
  · have horb := fun t ↦ lrsMinus5_orbit_eq convex_univ (mem_univ 0) hγ.isODE5On hm (mem_univ t)
    have hlim3 : Tendsto (fun t ↦ γ t 3) atTop atTop :=
      (Tendsto.const_mul_atTop (hmem 0).2.2.1 <| Real.tendsto_exp_atTop.comp <|
        Tendsto.const_mul_atTop (by linarith : 0 < -4 * (v - 1 / 2)) <|
          tendsto_id.atTop_add tendsto_const_nhds).congr fun t ↦ (horb t).2.2.2.2.symm
    exact ⟨fun t ↦ (horb t).2.2.2.1, hlim3, omegaLimitSet_eq_empty_of_coord_atTop hlim3⟩
  · have habs := abs_le.mp (vii0_bounds_of_constraint (hmem 0).1 (hmem 0).2.1).2.2.2.2.1
    exact tendsto_kasnerStableSet_of_forward_bounded hv hγ hmem
      (isBounded_forward_bianchiVII0Pos1_of_not_lrsMinus hv (by linarith) hγ hmem hnot)
      fun he ↦ by have := (eq_div_iff (by positivity : 2 * v ≠ 0)).mp he; nlinarith

/-- Subcritical backward asymptotics on `BianchiVII0Pos1Five` (`v ∈ (0, 1 / 2)`). -/
theorem bianchiVII0Pos1_subcritical_backward {v : ℝ} (hv : 0 < v) (hv_sub : v < 1 / 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) :
    (γ 0 ∈ LRSPlus5 →
      (∀ t : ℝ, γ t 3 = γ t 4) ∧ Tendsto (fun t ↦ γ t 3) atBot atTop ∧
        ODE.alphaLimitSet γ = ∅) ∧
    (γ 0 ∉ LRSPlus5 →
      ∃ q ∈ kasnerArc2 v ∩ kasnerArc3 v, Tendsto γ atBot (𝓝 q) ∧ ODE.alphaLimitSet γ = {q}) := by
  refine ⟨fun hp ↦ ?_, fun hnot ↦ tendsto_kasnerArc23_of_subcritical_backward_bounded hv hv_sub hγ
    hmem (isBounded_backward_bianchiVII0Pos1_subcritical hv hv_sub hγ hmem hnot)⟩
  have horb := fun t ↦ lrsPlus5_orbit_eq convex_univ (mem_univ 0) hγ.isODE5On hp (mem_univ t)
  have hlim3 : Tendsto (fun t ↦ γ t 3) atBot atTop :=
    (Tendsto.const_mul_atTop (hmem 0).2.2.1 <| Real.tendsto_exp_atTop.comp <|
      Tendsto.const_mul_atTop (by linarith : 0 < 4 * (v + 1 / 2))
        tendsto_neg_atBot_atTop).congr fun t ↦ by
      rw [(horb t).2.2.2.2]
      simp only [Function.comp_apply]
      rw [show 4 * (v + 1 / 2) * -t = -4 * (v + 1 / 2) * (t - 0) by ring]
  exact ⟨fun t ↦ (horb t).2.2.2.1, hlim3, alphaLimitSet_eq_empty_of_coord_atBot hlim3⟩

end SubcriticalAndKasnerLaSalle

/-! ### 2. Critical Regime `v = 1 / 2` -/

section CriticalRegime

theorem bianchi5VF_half_eq_zero_of_mem_lrsMinus5 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRSMinus5) : bianchi5VF (1 / 2) y = 0 := by
  rcases mem_lrsMinus5_iff.mp hy with ⟨h0, h1, h2, h34, _⟩
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_
  · simp [bianchi5VF_apply, sigmaSq5_def, shearForcePlus5_def, h0, h1, h2, h34]
  · simp [bianchi5VF_apply, sigmaSq5_def, shearForceMinus5_def, h0, h1, h2, h34]
  · simp [bianchi5VF_apply, h2]
  · simp [bianchi5VF_apply, sigmaSq5_def, h0, h1]
  · simp [bianchi5VF_apply, sigmaSq5_def, h0, h1]

/-- Critical forward asymptotics on `BianchiVII0Pos1Five` (`v = 1 / 2`). -/
theorem bianchiVII0Pos1_critical_forward {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On (1 / 2) γ univ) (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) :
    (γ 0 ∈ LRSMinus5 → (∀ t : ℝ, γ t = γ 0) ∧ ODE.omegaLimitSet γ = {γ 0}) ∧
    (γ 0 ∉ LRSMinus5 → ∃ q ∈ kasnerStableSetVIVII5 (1 / 2),
      Tendsto γ atTop (𝓝 q) ∧ ODE.omegaLimitSet γ = {q}) := by
  refine ⟨fun hm ↦ ?_, fun hnot ↦ ?_⟩
  · have hconst : ∀ t : ℝ, γ t = γ 0 := fun t ↦ by
      obtain ⟨h0, h1, h2, h34, hd3⟩ :=
        lrsMinus5_orbit_eq convex_univ (mem_univ 0) hγ.isODE5On hm (mem_univ t)
      have h3 : γ t 3 = γ 0 3 := by simpa using hd3
      exact euclidean_fin5_ext (h0.trans hm.1.symm) (h1.trans hm.2.1.symm)
        (h2.trans hm.2.2.1.symm) h3 (h34.symm.trans (h3.trans hm.2.2.2.1))
    have hlim : Tendsto γ atTop (𝓝 (γ 0)) := tendsto_const_nhds.congr fun t ↦ (hconst t).symm
    exact ⟨hconst, ODE.omegaLimitSet_eq_singleton_of_tendsto hlim⟩
  · have h0_ne : γ 0 0 ≠ -1 :=
      mt (mem_lrsMinus5_iff_zero_eq_neg_one_of_vii0Pos1 (hmem 0)).mpr hnot
    exact tendsto_kasnerStableSet_of_forward_bounded (by norm_num) hγ hmem
      (isBounded_forward_bianchiVII0Pos1_of_not_lrsMinus (by norm_num) (by norm_num) hγ hmem hnot)
      (by norm_num; exact h0_ne)

/-- Critical and supercritical auxiliary function `g_VII := log(N₂ N₃) - (2v / √3) w_VII`. -/
noncomputable def gVII0 (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.log (y 3 * y 4) - 2 * v / Real.sqrt 3 * wVII0 y

theorem gVII0_def (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    gVII0 v y = Real.log (y 3 * y 4) - 2 * v / Real.sqrt 3 * wVII0 y := by rfl

theorem hasDerivAt_gVII0 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On v γ univ) (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) (t : ℝ) :
    HasDerivAt (fun s ↦ gVII0 v (γ s))
      (-4 * (2 * v * sigmaSq5 (γ t) + γ t 0) - 4 * v * ((γ t 3 - γ t 4) ^ 2 - (γ t 1) ^ 2) -
        8 * v ^ 2 / Real.sqrt 3 * (1 - sigmaSq5 (γ t)) * wVII0 (γ t) -
        4 * v * (γ t 1) ^ 2 * (γ t 3 - γ t 4) ^ 2 / (γ t 3 + γ t 4) ^ 2) t := by
  have hy := hmem t
  have hP_pos : 0 < γ t 3 * γ t 4 := mul_pos hy.2.2.1 hy.2.2.2
  have hdP := ((hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
    (hγ t (mem_univ t)).2 hy.2.1).2.2.2.2).hasDerivAt Filter.univ_mem
  have hdL : HasDerivAt (fun s ↦ Real.log (γ s 3 * γ s 4))
      (-4 * (2 * v * sigmaSq5 (γ t) + γ t 0)) t :=
    (hdP.log hP_pos.ne').congr_deriv (by field_simp [hy.2.2.1.ne', hy.2.2.2.ne'])
  have hdw := (hasDerivWithinAt_wVII0 (hγ t (mem_univ t)).1 hy).hasDerivAt Filter.univ_mem
  have hrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine (hdL.sub (hdw.const_mul (2 * v / Real.sqrt 3))).congr_deriv ?_
  field_simp [hrt3_ne, (add_pos hy.2.2.1 hy.2.2.2).ne']; ring

/-- Critical backward asymptotics on `BianchiVII0Pos1Five` (`v = 1 / 2`). -/
theorem bianchiVII0Pos1_critical_backward {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On (1 / 2) γ univ) (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) :
    (γ 0 ∈ LRSPlus5 →
      (∀ t : ℝ, γ t 3 = γ t 4) ∧ Tendsto (fun t ↦ γ t 3) atBot atTop ∧
        ODE.alphaLimitSet γ = ∅) ∧
    (γ 0 ∉ LRSPlus5 →
      ∃ p ∈ LRSMinus5, 0 < p 3 ∧ Tendsto γ atBot (𝓝 p) ∧ ODE.alphaLimitSet γ = {p}) := by
  refine ⟨fun hp ↦ ?_, fun hnot_plus ↦ ?_⟩
  · have horb := fun t ↦ lrsPlus5_orbit_eq convex_univ (mem_univ 0) hγ.isODE5On hp (mem_univ t)
    have hlim3 : Tendsto (fun t ↦ γ t 3) atBot atTop :=
      (Tendsto.const_mul_atTop (hmem 0).2.2.1 <| Real.tendsto_exp_atTop.comp <|
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_neg_atBot_atTop).congr
          fun t ↦ by
            rw [(horb t).2.2.2.2]
            simp only [Function.comp_apply]
            rw [show (4 : ℝ) * (-t) = -4 * (1 / 2 + 1 / 2) * (t - 0) by ring]
    exact ⟨fun t ↦ (horb t).2.2.2.1, hlim3, alphaLimitSet_eq_empty_of_coord_atBot hlim3⟩
  · by_cases hm : γ 0 ∈ LRSMinus5
    · have hconst := ((bianchiVII0Pos1_critical_forward hγ hmem).1 hm).1
      have hlim : Tendsto γ atBot (𝓝 (γ 0)) := tendsto_const_nhds.congr fun t ↦ (hconst t).symm
      exact ⟨γ 0, hm, (hmem 0).2.2.1, hlim, ODE.alphaLimitSet_eq_singleton_of_tendsto hlim⟩
    · have hnot_all : ∀ t : ℝ, γ t ∉ LRSPlus5 ∪ LRSMinus5 := fun t ↦ by
        rintro (hp | hmn)
        · exact hnot_plus
            (mem_lrsPlus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hp 0 (mem_univ 0))
        · exact hm
            (mem_lrsMinus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hmn 0 (mem_univ 0))
      have habs (t : ℝ) :=
        abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem t)).mp (hnot_all t))
      let u : ℝ → ℝ := fun t ↦ 1 + γ t 0
      have hu_pos (t : ℝ) : 0 < u t := by dsimp [u]; linarith [(habs t).1]
      have hu_deriv (t : ℝ) : HasDerivAt u (2 * (γ t 3 - γ t 4) ^ 2 * u t) t := by
        have hd0 := ((hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
          (hγ t (mem_univ t)).2 (hmem t).2.1).1).hasDerivAt Filter.univ_mem
        have h1ms : 1 - sigmaSq5 (γ t) = (γ t 3 - γ t 4) ^ 2 := by
          rw [sigmaSq5_def]; linarith [vii0_constraint_of_mem (hmem t)]
        exact ((hasDerivAt_const t 1).add hd0).congr_deriv (by rw [h1ms]; dsimp [u]; ring)
      have hu_mono : Monotone u := fun a b hab ↦
        monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
          (fun t _ ↦ (hu_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hu_deriv t).hasDerivWithinAt)
          (fun t _ ↦ mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (hu_pos t).le)
          (mem_univ a) (mem_univ b) hab
      let δ₀ : ℝ := 1 - γ 0 0
      have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith [(habs 0).2]
      have h1my0 (t : ℝ) (ht : t ≤ 0) : δ₀ ≤ 1 - γ t 0 := by
        have := hu_mono ht; dsimp [u, δ₀] at this ⊢; linarith
      have hy1_sq (t : ℝ) : (γ t 1) ^ 2 ≤ 2 * u t ∧ (γ t 3 - γ t 4) ^ 2 ≤ 2 * u t ∧
          |γ t 1 * (γ t 3 - γ t 4)| ≤ 2 * u t := by
        have hsum_sq : (γ t 1) ^ 2 + (γ t 3 - γ t 4) ^ 2 = (1 - γ t 0) * u t := by
          dsimp [u]; linarith [vii0_constraint_of_mem (hmem t)]
        have hle2u :=
          mul_le_mul_of_nonneg_right (by linarith [(habs t).1] : 1 - γ t 0 ≤ 2) (hu_pos t).le
        have h1 : (γ t 1) ^ 2 ≤ 2 * u t := by nlinarith [sq_nonneg (γ t 3 - γ t 4)]
        have h2 : (γ t 3 - γ t 4) ^ 2 ≤ 2 * u t := by nlinarith [sq_nonneg (γ t 1)]
        refine ⟨h1, h2, ?_⟩
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_pos zero_lt_two (hu_pos t)).le]
        exact Real.sqrt_le_sqrt (by rw [mul_pow]; nlinarith)
      let c₀ : ℝ := fVII0Ratio (γ 0)
      have hc₀ : 0 < c₀ := by
        dsimp [c₀]; rw [fVII0Ratio_def]
        exact div_pos (mul_pos (hmem 0).2.2.1 (hmem 0).2.2.2)
          (by nlinarith [(habs 0).1, (habs 0).2])
      have hf_anti := antitoneOn_fVII0Ratio convex_univ hγ (fun t _ ↦ hmem t)
        (fun t _ ↦ hnot_all t) fun t _ ↦ by linarith [(habs t).1]
      have hsum_sq_ge (t : ℝ) (ht : t ≤ 0) : 4 * c₀ * δ₀ * u t ≤ (γ t 3 + γ t 4) ^ 2 := by
        have hden_pos : 0 < 1 - (γ t 0) ^ 2 := by nlinarith [(habs t).1, (habs t).2]
        have hP_ge : c₀ * (1 - (γ t 0) ^ 2) ≤ γ t 3 * γ t 4 := by
          have hle : fVII0Ratio (γ 0) ≤ fVII0Ratio (γ t) := hf_anti (mem_univ t) (mem_univ 0) ht
          rw [fVII0Ratio_def (γ t)] at hle
          exact (le_div_iff₀ hden_pos).mp hle
        have hden_ge : δ₀ * u t ≤ 1 - (γ t 0) ^ 2 := by
          rw [show 1 - (γ t 0) ^ 2 = (1 - γ t 0) * u t by dsimp [u]; ring]
          exact mul_le_mul_of_nonneg_right (h1my0 t ht) (hu_pos t).le
        nlinarith [sq_nonneg (γ t 3 - γ t 4), mul_le_mul_of_nonneg_left hden_ge hc₀.le]
      have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hrt3_ne : Real.sqrt 3 ≠ 0 := hrt3_pos.ne'
      have hg_deriv (t : ℝ) : HasDerivAt (fun s ↦ gVII0 (1 / 2) (γ s))
          (-2 * (u t) ^ 2 - 2 / Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4) ^ 3 / (γ t 3 + γ t 4) -
            2 * (γ t 1) ^ 2 * (γ t 3 - γ t 4) ^ 2 / (γ t 3 + γ t 4) ^ 2) t := by
        refine (hasDerivAt_gVII0 hγ hmem t).congr_deriv ?_
        have heq := vii0_constraint_of_mem (hmem t)
        have h1ms : 1 - sigmaSq5 (γ t) = (γ t 3 - γ t 4) ^ 2 := by rw [sigmaSq5_def]; linarith
        have h4 : -4 * (2 * (1 / 2 : ℝ) * sigmaSq5 (γ t) + γ t 0) =
            -2 * (u t) ^ 2 + 2 * ((γ t 3 - γ t 4) ^ 2 - (γ t 1) ^ 2) := by
          rw [sigmaSq5_def]; dsimp [u]; linarith
        rw [h4, h1ms, wVII0_def]
        field_simp [hrt3_ne, (add_pos (hmem t).2.2.1 (hmem t).2.2.2).ne']; ring
      let C₁ : ℝ := 2 / (Real.sqrt 3 * Real.sqrt (c₀ * δ₀))
      have hd_gC₁ (t : ℝ) := (hg_deriv t).sub
        (((hu_deriv t).sqrt (hu_pos t).ne').congr_deriv (by
          have hrtu : Real.sqrt (u t) ≠ 0 := (Real.sqrt_pos.mpr (hu_pos t)).ne'
          have hsq_u : u t = Real.sqrt (u t) ^ 2 := (Real.sq_sqrt (hu_pos t).le).symm
          calc 2 * (γ t 3 - γ t 4) ^ 2 * u t / (2 * Real.sqrt (u t))
              = 2 * (γ t 3 - γ t 4) ^ 2 * Real.sqrt (u t) ^ 2 / (2 * Real.sqrt (u t)) := by
                  rw [← hsq_u]
            _ = Real.sqrt (u t) * (γ t 3 - γ t 4) ^ 2 := by field_simp [hrtu]) |>.const_mul C₁)
      have hC₁_anti :
          AntitoneOn (fun t ↦ gVII0 (1 / 2) (γ t) - C₁ * Real.sqrt (u t)) (Iic 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
          (fun t _ ↦ (hd_gC₁ t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hd_gC₁ t).hasDerivWithinAt.mono interior_subset) fun t ht ↦ by
            have ht0 : t ≤ 0 := interior_subset ht
            have hsum_pos : 0 < γ t 3 + γ t 4 := add_pos (hmem t).2.2.1 (hmem t).2.2.2
            have hcd : 0 < c₀ * δ₀ := mul_pos hc₀ hδ₀
            have hsum_ge_rt : 2 * Real.sqrt (c₀ * δ₀) * Real.sqrt (u t) ≤ γ t 3 + γ t 4 := by
              rw [← Real.sqrt_sq hsum_pos.le,
                ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (c₀ * δ₀) * Real.sqrt (u t))]
              exact Real.sqrt_le_sqrt (by
                rw [mul_pow, mul_pow, Real.sq_sqrt hcd.le, Real.sq_sqrt (hu_pos t).le]
                linarith [hsum_sq_ge t ht0])
            have hdiv_le : -γ t 1 * (γ t 3 - γ t 4) / (γ t 3 + γ t 4) ≤
                Real.sqrt (u t) / Real.sqrt (c₀ * δ₀) := by
              rw [div_le_iff₀ hsum_pos]
              have h1' : -γ t 1 * (γ t 3 - γ t 4) ≤ |γ t 1 * (γ t 3 - γ t 4)| := by
                simpa [neg_mul] using neg_le_abs (γ t 1 * (γ t 3 - γ t 4))
              have h1 : -γ t 1 * (γ t 3 - γ t 4) ≤ 2 * u t := h1'.trans (hy1_sq t).2.2
              have h2 := mul_le_mul_of_nonneg_left hsum_ge_rt
                (div_nonneg (Real.sqrt_nonneg (u t)) (Real.sqrt_nonneg (c₀ * δ₀)))
              have h2' :
                  2 * u t ≤ Real.sqrt (u t) / Real.sqrt (c₀ * δ₀) * (γ t 3 + γ t 4) := by
                have hrtcd : Real.sqrt (c₀ * δ₀) ≠ 0 := (Real.sqrt_pos.mpr hcd).ne'
                have hsq_u : Real.sqrt (u t) ^ 2 = u t := Real.sq_sqrt (hu_pos t).le
                have heq : 2 * u t =
                    Real.sqrt (u t) / Real.sqrt (c₀ * δ₀) *
                      (2 * Real.sqrt (c₀ * δ₀) * Real.sqrt (u t)) := by
                  field_simp [hrtcd]
                  nlinarith [hsq_u, Real.mul_self_sqrt (hu_pos t).le]
                exact heq.trans_le h2
              exact h1.trans h2'
            have hterm2 : -2 / Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4) ^ 3 / (γ t 3 + γ t 4) ≤
                C₁ * (Real.sqrt (u t) * (γ t 3 - γ t 4) ^ 2) := by
              rw [show -2 / Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4) ^ 3 / (γ t 3 + γ t 4) =
                2 / Real.sqrt 3 * (γ t 3 - γ t 4) ^ 2 *
                  (-γ t 1 * (γ t 3 - γ t 4) / (γ t 3 + γ t 4)) by ring]
              exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq
                (by dsimp [C₁]; ring)
            have hterm3 : 0 ≤ 2 * (γ t 1) ^ 2 * (γ t 3 - γ t 4) ^ 2 / (γ t 3 + γ t 4) ^ 2 := by
              positivity
            have hneg_eq :
                -(2 / Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4) ^ 3 / (γ t 3 + γ t 4)) =
                  -2 / Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4) ^ 3 / (γ t 3 + γ t 4) := by ring
            linarith [hterm2, hterm3, hneg_eq, sq_nonneg (u t)]
      let gmin : ℝ := gVII0 (1 / 2) (γ 0) - C₁ * Real.sqrt (u 0)
      have hg_ge (t : ℝ) (ht : t ≤ 0) : gmin ≤ gVII0 (1 / 2) (γ t) := by
        have h := hC₁_anti ht (le_rfl : (0 : ℝ) ∈ Iic 0) ht
        have : 0 ≤ C₁ * Real.sqrt (u t) := by dsimp [C₁]; positivity
        dsimp [gmin]; linarith
      let η0 : ℝ := 2 * Real.sqrt (Real.exp (gmin - 1))
      have hη_pos : 0 < η0 := by dsimp [η0]; positivity
      have hsum_ge_η (t : ℝ) (ht : t ≤ 0) : η0 ≤ γ t 3 + γ t 4 := by
        have hrt3_ge1 : 1 ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hw_bd : |1 / Real.sqrt 3 * wVII0 (γ t)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hrt3_pos)]
          exact (mul_le_mul (one_div_le_one_div_of_le zero_lt_one hrt3_ge1)
            (abs_wVII0_le_one (hmem t)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hlog_ge : gmin - 1 ≤ Real.log (γ t 3 * γ t 4) := by
          have hg := hg_ge t ht; dsimp [gVII0] at hg
          linarith [(abs_le.mp hw_bd).1, show 2 * (1 / 2 : ℝ) / Real.sqrt 3 * wVII0 (γ t) =
            1 / Real.sqrt 3 * wVII0 (γ t) by ring]
        have hP_ge : Real.exp (gmin - 1) ≤ γ t 3 * γ t 4 := by
          rw [← Real.exp_log (mul_pos (hmem t).2.2.1 (hmem t).2.2.2)]
          exact Real.exp_le_exp.mpr hlog_ge
        have hsq : η0 ^ 2 ≤ (γ t 3 + γ t 4) ^ 2 := by
          dsimp [η0]; rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
          nlinarith [sq_nonneg (γ t 3 - γ t 4)]
        nlinarith [add_pos (hmem t).2.2.1 (hmem t).2.2.2]
      let Cw : ℝ := 2 + 2 * Real.sqrt 3 + Real.sqrt 3 / η0 ^ 2
      let Ψ : ℝ → ℝ := fun t ↦ u t * (Cw - wVII0 (γ t))
      have hΨ_nonneg (t : ℝ) : 0 ≤ Ψ t := mul_nonneg (hu_pos t).le <| sub_nonneg.mpr <| by
        dsimp [Cw]; linarith [(abs_le.mp (abs_wVII0_le_one (hmem t))).2,
          hrt3_pos, div_pos hrt3_pos (sq_pos_of_pos hη_pos)]
      let cΨ : ℝ := 2 * Real.sqrt 3 * δ₀
      have hcΨ : 0 < cΨ := by dsimp [cΨ]; positivity
      have hΨ_deriv (t : ℝ) : ∃ ψd : ℝ, HasDerivAt Ψ ψd t ∧
          (t ≤ 0 → cΨ * (u t) ^ 2 ≤ ψd) := by
        have hdw :=
          (hasDerivWithinAt_wVII0 (hγ t (mem_univ t)).1 (hmem t)).hasDerivAt Filter.univ_mem
        refine ⟨_, (hu_deriv t).mul ((hasDerivAt_const t Cw).sub hdw), fun ht ↦ ?_⟩
        have heq := vii0_constraint_of_mem (hmem t)
        have hb := vii0_bounds_of_constraint (hmem t).1 (hmem t).2.1
        have h1ms : 1 - sigmaSq5 (γ t) = (γ t 3 - γ t 4) ^ 2 := by rw [sigmaSq5_def]; linarith
        have hdiff : (γ t 3 - γ t 4) ^ 2 - (γ t 1) ^ 2 =
            2 * (γ t 3 - γ t 4) ^ 2 - (1 - γ t 0) * u t := by dsimp [u]; linarith
        have hquot_le : (γ t 1) ^ 2 / (γ t 3 + γ t 4) ^ 2 ≤ 1 / η0 ^ 2 :=
          (div_le_div_of_nonneg_right hb.2.2.1 (sq_nonneg _)).trans
            (one_div_le_one_div_of_le (sq_pos_of_pos hη_pos)
              (pow_le_pow_left₀ hη_pos.le (hsum_ge_η t ht) 2))
        have hw1 := (abs_le.mp (abs_wVII0_le_one (hmem t))).2
        have hq1 := mul_le_mul_of_nonneg_left hquot_le hrt3_pos.le
        have hbrack : 0 ≤ Cw - 2 * wVII0 (γ t) - 2 * Real.sqrt 3 -
            Real.sqrt 3 * ((γ t 1) ^ 2 / (γ t 3 + γ t 4) ^ 2) := by
          dsimp [Cw]; linarith [show Real.sqrt 3 * (1 / η0 ^ 2) = Real.sqrt 3 / η0 ^ 2 by ring]
        rw [h1ms, hdiff, show 2 * (γ t 3 - γ t 4) ^ 2 * u t * (Cw - wVII0 (γ t)) +
            u t * (0 - (2 * Real.sqrt 3 * (2 * (γ t 3 - γ t 4) ^ 2 - (1 - γ t 0) * u t) +
              4 * (1 / 2 : ℝ) * (γ t 3 - γ t 4) ^ 2 * wVII0 (γ t) +
              2 * Real.sqrt 3 * (γ t 1) ^ 2 * (γ t 3 - γ t 4) ^ 2 / (γ t 3 + γ t 4) ^ 2)) =
            2 * (γ t 3 - γ t 4) ^ 2 * u t * (Cw - 2 * wVII0 (γ t) - 2 * Real.sqrt 3 -
              Real.sqrt 3 * ((γ t 1) ^ 2 / (γ t 3 + γ t 4) ^ 2)) +
              2 * Real.sqrt 3 * (1 - γ t 0) * (u t) ^ 2 by ring]
        exact le_add_of_nonneg_of_le
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (hu_pos t).le) hbrack)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h1my0 t ht) (by positivity)) (sq_nonneg _))
      have hu_lim : Tendsto u atBot (𝓝 0) := by
        have hbdd_u : BddBelow (range u) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hu_pos t).le⟩
        let u0 : ℝ := ⨅ t : ℝ, u t
        have hlim_u : Tendsto u atBot (𝓝 u0) := tendsto_atBot_ciInf hu_mono hbdd_u
        have hu0_zero : u0 = 0 := by
          by_contra hne
          have hu0_pos : 0 < u0 := lt_of_le_of_ne (le_ciInf fun t ↦ (hu_pos t).le) (Ne.symm hne)
          let r : ℝ := cΨ * u0 ^ 2
          have hr_pos : 0 < r := by dsimp [r]; positivity
          have hdr (t : ℝ) := (Classical.choose_spec (hΨ_deriv t)).1.sub
            ((hasDerivAt_id t).const_mul r)
          have hlin_mono : MonotoneOn (fun t ↦ Ψ t - r * t) (Iic 0) :=
            monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
              (fun t _ ↦ (hdr t).continuousAt.continuousWithinAt)
              (fun t _ ↦ (hdr t).hasDerivWithinAt.mono interior_subset) fun t ht ↦ by
                have hsq_ge := pow_le_pow_left₀ hu0_pos.le (ciInf_le hbdd_u t) 2
                have := (Classical.choose_spec (hΨ_deriv t)).2 (interior_subset ht)
                dsimp [r]; nlinarith
          let t_bad : ℝ := -(Ψ 0 + 1) / r
          have ht_bad : t_bad ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (by linarith [hΨ_nonneg 0]) hr_pos.le
          have hle := hlin_mono ht_bad (le_rfl : (0 : ℝ) ∈ Iic 0) ht_bad
          have hprod : r * t_bad = -(Ψ 0 + 1) := mul_div_cancel₀ _ hr_pos.ne'
          linarith [hΨ_nonneg t_bad]
        exact hu0_zero ▸ hlim_u
      have h0_lim : Tendsto (fun t ↦ γ t 0) atBot (𝓝 (-1)) := by
        simpa [u] using hu_lim.sub_const 1
      have h2u_rt : Tendsto (fun t ↦ Real.sqrt (2 * u t)) atBot (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto (2 * 0)).comp (hu_lim.const_mul 2)
        rwa [mul_zero, Real.sqrt_zero] at h
      have h1_lim : Tendsto (fun t ↦ γ t 1) atBot (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (hy1_sq t).1) h2u_rt
      have hdiff_lim : Tendsto (fun t ↦ γ t 3 - γ t 4) atBot (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (hy1_sq t).2.1) h2u_rt
      have hw_abs_lim : Tendsto (fun t ↦ |wVII0 (γ t)|) atBot (𝓝 0) :=
        squeeze_zero' (g := fun t ↦ |γ t 1| / η0) (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (eventually_atBot.mpr ⟨0, fun t ht ↦ by
            have hsum_pos : 0 < γ t 3 + γ t 4 := add_pos (hmem t).2.2.1 (hmem t).2.2.2
            have hb34 := (vii0_bounds_of_constraint (hmem t).1 (hmem t).2.1).2.2.2.2.2.2
            rw [wVII0_def, abs_div, abs_of_pos hsum_pos, abs_mul, div_eq_mul_one_div]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hb34 (abs_nonneg _))
              (one_div_le_one_div_of_le hη_pos (hsum_ge_η t ht))
              (by positivity) (by positivity)).trans_eq (by ring)⟩)
          (by simpa using h1_lim.abs.div_const η0)
      have hw_lim : Tendsto (fun t ↦ wVII0 (γ t)) atBot (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hw_abs_lim)
      let K0 : ℝ := 2 / (Real.sqrt 3 * η0) + 2 / η0 ^ 2
      have hK_pos : 0 < K0 := by dsimp [K0]; positivity
      let B : ℝ → ℝ := fun t ↦ 2 / cΨ * Ψ t + K0 * u t
      have hB_lim : Tendsto B atBot (𝓝 0) := by
        have hΨ_lim : Tendsto Ψ atBot (𝓝 0) := by
          simpa [Ψ] using hu_lim.mul ((tendsto_const_nhds (x := Cw)).sub hw_lim)
        simpa [B] using (hΨ_lim.const_mul (2 / cΨ)).add (hu_lim.const_mul K0)
      have hd_GB (t : ℝ) := (hg_deriv t).add (((Classical.choose_spec (hΨ_deriv t)).1.const_mul
        (2 / cΨ)).add ((hu_deriv t).const_mul K0))
      have hGB_mono : MonotoneOn (fun t ↦ gVII0 (1 / 2) (γ t) + B t) (Iic 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
          (fun t _ ↦ (hd_GB t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hd_GB t).hasDerivWithinAt.mono interior_subset) fun t ht ↦ by
            have ht0 : t ≤ 0 := interior_subset ht
            have hψ_ge : 2 * (u t) ^ 2 ≤ 2 / cΨ * Classical.choose (hΨ_deriv t) :=
              (by field_simp [hcΨ.ne'] : 2 * (u t) ^ 2 = 2 / cΨ * (cΨ * (u t) ^ 2)).trans_le
                (mul_le_mul_of_nonneg_left ((Classical.choose_spec (hΨ_deriv t)).2 ht0)
                  (by positivity))
            have hsum_pos : 0 < γ t 3 + γ t 4 := add_pos (hmem t).2.2.1 (hmem t).2.2.2
            have hinv1 := one_div_le_one_div_of_le hη_pos (hsum_ge_η t ht0)
            have hinv2 := one_div_le_one_div_of_le (sq_pos_of_pos hη_pos)
              (pow_le_pow_left₀ hη_pos.le (hsum_ge_η t ht0) 2)
            have herr1 : 2 / Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4) ^ 3 / (γ t 3 + γ t 4) ≤
                2 / (Real.sqrt 3 * η0) * (2 * (γ t 3 - γ t 4) ^ 2 * u t) := by
              have hu_nn : 0 ≤ u t := (hu_pos t).le
              rw [div_eq_mul_one_div, show 2 / Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4) ^ 3 =
                2 / Real.sqrt 3 * (γ t 3 - γ t 4) ^ 2 * (γ t 1 * (γ t 3 - γ t 4)) by ring]
              exact (mul_le_mul (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hy1_sq t).2.2)
                (by positivity)) hinv1 (one_div_nonneg.mpr hsum_pos.le)
                (by positivity)).trans_eq (by ring)
            have herr2 : 2 * (γ t 1) ^ 2 * (γ t 3 - γ t 4) ^ 2 / (γ t 3 + γ t 4) ^ 2 ≤
                2 / η0 ^ 2 * (2 * (γ t 3 - γ t 4) ^ 2 * u t) := by
              have hu_nn : 0 ≤ u t := (hu_pos t).le
              rw [div_eq_mul_one_div]
              exact (mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hy1_sq t).1 zero_le_two) (sq_nonneg _))
                hinv2 (by positivity) (by positivity)).trans_eq (by ring)
            dsimp [K0]; linarith
      let GB_ext : ℝ → ℝ := fun t ↦ gVII0 (1 / 2) (γ (min 0 t)) + B (min 0 t)
      have hGB_bdd : BddBelow (range GB_ext) := ⟨gmin, by
        rintro _ ⟨t, rfl⟩
        have hb_nonneg : 0 ≤ B (min 0 t) := add_nonneg (mul_nonneg (by positivity) (hΨ_nonneg _))
          (mul_nonneg hK_pos.le (hu_pos _).le)
        linarith [hg_ge (min 0 t) (min_le_left 0 t)]⟩
      let LG : ℝ := ⨅ t : ℝ, GB_ext t
      have hGB_lim : Tendsto (fun t ↦ gVII0 (1 / 2) (γ t) + B t) atBot (𝓝 LG) :=
        (tendsto_atBot_ciInf (fun a b hab ↦ hGB_mono (min_le_left 0 a) (min_le_left 0 b)
          (min_le_min_left 0 hab)) hGB_bdd).congr'
          (eventually_atBot.mpr ⟨0, fun t ht ↦ by simp [min_eq_right ht]⟩)
      have hg_lim : Tendsto (fun t ↦ gVII0 (1 / 2) (γ t)) atBot (𝓝 LG) := by
        simpa using hGB_lim.sub hB_lim
      have hlogP_lim : Tendsto (fun t ↦ Real.log (γ t 3 * γ t 4)) atBot (𝓝 LG) := by
        simpa [show (fun t ↦ Real.log (γ t 3 * γ t 4)) =
          fun t ↦ gVII0 (1 / 2) (γ t) + 1 / Real.sqrt 3 * wVII0 (γ t) from
            funext fun t ↦ by rw [gVII0_def]; ring] using
          hg_lim.add (hw_lim.const_mul (1 / Real.sqrt 3))
      have hP_lim : Tendsto (fun t ↦ γ t 3 * γ t 4) atBot (𝓝 (Real.exp LG)) :=
        (Real.continuous_exp.tendsto LG |>.comp hlogP_lim).congr fun t ↦
          Real.exp_log (mul_pos (hmem t).2.2.1 (hmem t).2.2.2)
      let N0 : ℝ := Real.sqrt (Real.exp LG)
      have hN_pos : 0 < N0 := Real.sqrt_pos.mpr (Real.exp_pos LG)
      have hsum_lim : Tendsto (fun t ↦ γ t 3 + γ t 4) atBot (𝓝 (2 * N0)) := by
        have hsq_lim : Tendsto (fun t ↦ (γ t 3 - γ t 4) ^ 2 + 4 * (γ t 3 * γ t 4)) atBot
            (𝓝 ((2 * N0) ^ 2)) := by
          rw [show (2 * N0) ^ 2 = 0 ^ 2 + 4 * Real.exp LG by
            dsimp [N0]; rw [mul_pow, Real.sq_sqrt (Real.exp_pos LG).le]; ring]
          exact (hdiff_lim.pow 2).add (hP_lim.const_mul 4)
        simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * N0)] using
          (Real.continuous_sqrt.tendsto ((2 * N0) ^ 2) |>.comp hsq_lim |>.congr fun t ↦ by
            dsimp only [Function.comp_apply]
            rw [show (γ t 3 - γ t 4) ^ 2 + 4 * (γ t 3 * γ t 4) = (γ t 3 + γ t 4) ^ 2 by ring,
              Real.sqrt_sq (add_pos (hmem t).2.2.1 (hmem t).2.2.2).le])
      have h3_lim : Tendsto (fun t ↦ γ t 3) atBot (𝓝 N0) := by
        simpa [add_zero, mul_div_cancel_left₀ _ two_ne_zero] using
          ((hsum_lim.add hdiff_lim).div_const 2).congr fun t ↦ by ring
      have h4_lim : Tendsto (fun t ↦ γ t 4) atBot (𝓝 N0) := by
        simpa [sub_zero, mul_div_cancel_left₀ _ two_ne_zero] using
          ((hsum_lim.sub hdiff_lim).div_const 2).congr fun t ↦ by ring
      let p : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1, 0, 0, N0, N0]
      have hp_lim : Tendsto γ atBot (𝓝 p) := by
        have hpi : Tendsto (fun t ↦ (γ t).ofLp) atBot (𝓝 p.ofLp) := tendsto_pi_nhds.mpr fun i ↦ by
          fin_cases i
          · exact h0_lim
          · exact h1_lim
          · exact tendsto_const_nhds.congr fun t ↦ ((hmem t).2.1).symm
          · exact h3_lim
          · exact h4_lim
        simpa [Function.comp_def] using
          (PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).tendsto p.ofLp |>.comp hpi
      exact ⟨p, ⟨rfl, rfl, rfl, rfl, hN_pos.ne'⟩, hN_pos, hp_lim,
        ODE.alphaLimitSet_eq_singleton_of_tendsto hp_lim⟩

end CriticalRegime

end Papers.arxiv_2603_13104
