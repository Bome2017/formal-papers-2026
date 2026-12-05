module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import Papers.arxiv_2607_05928.HerbstSystem

/-!
# Supercritical Radial Nonexistence for the Herbst-Type Integral System

Formalization of the supercritical radial nonexistence theorem for the Herbst-type integral system
on $\mathbb{R}^n \setminus \{0\}$ when $q_1 q_2 > 1$, from `arXiv:2607.05928v1` (*Reversed
inequality of the Herbst-type and the related Euler–Lagrange system* by Tiantian Zhou and Yutian
Lei), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».no_radial_decreasing_supersol_herbst_supercritical`: nonexistence of
  radially symmetric, radially decreasing positive super-solutions when $q_1 q_2 > 1$.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Theorem 1.6 (`\label{th1.6}`, `L498-502`) & Section 7 (`L1778-1815`):
    `no_radial_decreasing_supersol_herbst_supercritical` (proved directly from radial
    monotonicity on $\mathbb{R}^n \setminus \{0\}$ without needing $L_{\mathrm{loc}}^\infty$).

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private lemma nontrivial_euclidean_sc (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  infer_instance

/-- Nonexistence of radially symmetric, radially decreasing positive super-solutions of the
Herbst-type integral system in the supercritical regime $q_1 q_2 > 1$. -/
theorem no_radial_decreasing_supersol_herbst_supercritical {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγn : γ < (n : ℝ))
    (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂) (hq12 : 1 < q₁ * q₂)
    (hc₁0 : 0 < c₁) (hc₂0 : 0 < c₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_rad : IsRadiallySymmetric u)
    (hv_rad : IsRadiallySymmetric v)
    (hu_dec : IsRadiallyDecreasingOn {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u)
    (hv_dec : IsRadiallyDecreasingOn {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v)
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) :
    False := by
  have := nontrivial_euclidean_sc n hn
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨hu_pos, hv_pos, _, _⟩
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  let e₀ := unitBasis0 n hn
  have he₀ : ‖e₀‖ = 1 := norm_unitBasis0 hn
  let U : ℝ → ℝ := fun r ↦ u (r • e₀)
  let V : ℝ → ℝ := fun r ↦ v (r • e₀)
  have hre_norm : ∀ r : ℝ, 0 < r → ‖r • e₀‖ = r := fun r hr ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]
  have hre_ne : ∀ r : ℝ, 0 < r → r • e₀ ≠ 0 := fun r hr ↦
    norm_ne_zero_iff.1 (by rw [hre_norm r hr]; exact hr.ne')
  have hu_eq_U : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → u x = U ‖x‖ := fun x hx ↦
    (isRadiallySymmetric_iff u).1 hu_rad x (‖x‖ • e₀) (by rw [hre_norm ‖x‖ (norm_pos_iff.2 hx)])
  have hv_eq_V : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → v x = V ‖x‖ := fun x hx ↦
    (isRadiallySymmetric_iff v).1 hv_rad x (‖x‖ • e₀) (by rw [hre_norm ‖x‖ (norm_pos_iff.2 hx)])
  have hU_dec : ∀ {r s : ℝ}, 0 < r → r ≤ s → U s ≤ U r := fun {r s} hr hrs ↦
    (isRadiallyDecreasingOn_iff _ u).1 hu_dec (r • e₀) (hre_ne r hr) (s • e₀)
      (hre_ne s (hr.trans_le hrs)) (by rwa [hre_norm r hr, hre_norm s (hr.trans_le hrs)])
  have hV_dec : ∀ {r s : ℝ}, 0 < r → r ≤ s → V s ≤ V r := fun {r s} hr hrs ↦
    (isRadiallyDecreasingOn_iff _ v).1 hv_dec (r • e₀) (hre_ne r hr) (s • e₀)
      (hre_ne s (hr.trans_le hrs)) (by rwa [hre_norm r hr, hre_norm s (hr.trans_le hrs)])
  have hB1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let k₁ := c₁ * ((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let k₂ := c₂ * ((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hk₁_pos : 0 < k₁ := by positivity
  have hk₂_pos : 0 < k₂ := by positivity
  have hBr_vol : ∀ r : ℝ, 0 < r →
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r \
        {(0 : EuclideanSpace ℝ (Fin n)), r • e₀}) =
        r ^ (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro r hr
    have hnull : volume ({(0 : EuclideanSpace ℝ (Fin n)), r • e₀} :
        Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [Set.insert_eq]; exact measure_union_null (measure_singleton 0) (measure_singleton _)
    have hae := sdiff_ae_eq_self (s := ball (0 : EuclideanSpace ℝ (Fin n)) r)
      (t := {(0 : EuclideanSpace ℝ (Fin n)), r • e₀}) |>.2
        (measure_mono_null Set.inter_subset_right hnull)
    rw [Measure.real, measure_congr hae, ← Measure.real, volume_real_ball_eq hn 0 hr]
  have hball_step : ∀ {c q : ℝ} {w z : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ r : ℝ, 0 < r →
        c * (((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * r ^ (-(n : ℝ)) * w (r • e₀) ^ q) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r \
            {(0 : EuclideanSpace ℝ (Fin n)), r • e₀}) ≤ z (r • e₀)) →
      ∀ r : ℝ, 0 < r →
        (c * ((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
          w (r • e₀) ^ q ≤ z (r • e₀) := by
    intro c q w z hsup_bound r hr
    have hsub := hsup_bound r hr
    rw [hBr_vol r hr] at hsub
    have hcancel : r ^ (-(n : ℝ)) * r ^ (n : ℝ) = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    have hrew : c * (((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * r ^ (-(n : ℝ)) * w (r • e₀) ^ q) *
          (r ^ (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
        (c * ((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
          w (r • e₀) ^ q := by
      calc _ = (c * ((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * w (r • e₀) ^ q) *
            (r ^ (-(n : ℝ)) * r ^ (n : ℝ)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rwa [hrew] at hsub
  have hball_kernel : ∀ {r : ℝ} {y : EuclideanSpace ℝ (Fin n)},
      0 < r → y ≠ 0 → y ≠ r • e₀ → ‖y‖ < r →
      ‖r • e₀ - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ ≤ (2 : ℝ) ^ ((n : ℝ) - γ) * r ^ (n : ℝ) ∧
        ‖r • e₀ - y‖ ^ ((n : ℝ) - γ) * ‖r • e₀‖ ^ γ ≤ (2 : ℝ) ^ ((n : ℝ) - γ) * r ^ (n : ℝ) := by
    intro r y hr hy0 hye hy_lt
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hxy : ‖r • e₀ - y‖ ≤ 2 * r := by
      have htri := norm_sub_le (r • e₀) y; rw [hre_norm r hr] at htri; linarith
    have hxy_pow :
        ‖r • e₀ - y‖ ^ ((n : ℝ) - γ) ≤ (2 : ℝ) ^ ((n : ℝ) - γ) * r ^ ((n : ℝ) - γ) := by
      rw [← Real.mul_rpow (by positivity) hr.le]
      exact Real.rpow_le_rpow (norm_nonneg _) hxy hng.le
    have hprod : ((2 : ℝ) ^ ((n : ℝ) - γ) * r ^ ((n : ℝ) - γ)) * r ^ γ =
        (2 : ℝ) ^ ((n : ℝ) - γ) * r ^ (n : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hr, sub_add_cancel]
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul hxy_pow (Real.rpow_le_rpow hy_pos.le hy_lt.le hγ0.le)
        (Real.rpow_nonneg hy_pos.le γ) (by positivity)).trans_eq hprod
    · rw [hre_norm r hr]
      exact (mul_le_mul_of_nonneg_right hxy_pow (Real.rpow_nonneg hr.le γ)).trans_eq hprod
  have hUV : ∀ r : ℝ, 0 < r → k₁ * V r ^ q₂ ≤ U r :=
    hball_step fun r hr ↦ by
      have hVr : 0 < V r := hv_pos (r • e₀) (hre_ne r hr)
      refine supersol_u_bound hsup hc₁0.le (hre_ne r hr)
        (measurableSet_ball.diff ((measurableSet_singleton (r • e₀)).insert 0))
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset))
        (by positivity) fun y hy ↦ ?_
      have hnot : y ≠ 0 ∧ y ≠ r • e₀ := by
        simpa [mem_insert_iff, mem_singleton_iff, not_or] using hy.2
      have hy_lt : ‖y‖ < r := by simpa [mem_ball] using hy.1
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hnot.1
      have hxy_ne : r • e₀ - y ≠ 0 := sub_ne_zero.2 hnot.2.symm
      have hv_ge : V r ≤ v y := by rw [hv_eq_V y hnot.1]; exact hV_dec hy_pos hy_lt.le
      calc (((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * r ^ (-(n : ℝ)) * V r ^ q₂)
          = V r ^ q₂ / ((2 : ℝ) ^ ((n : ℝ) - γ) * r ^ (n : ℝ)) := by
            rw [Real.rpow_neg hr.le]; ring
        _ ≤ v y ^ q₂ / (‖r • e₀ - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ) :=
            div_le_div₀ (Real.rpow_nonneg (hv_pos y hnot.1).le _)
              (Real.rpow_le_rpow hVr.le hv_ge hq₂0.le)
              (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hxy_ne) _) (by positivity))
              (hball_kernel hr hnot.1 hnot.2 hy_lt).1
  have hVU : ∀ r : ℝ, 0 < r → k₂ * U r ^ q₁ ≤ V r :=
    hball_step fun r hr ↦ by
      have hUr : 0 < U r := hu_pos (r • e₀) (hre_ne r hr)
      refine supersol_v_bound hsup hc₂0.le (hre_ne r hr)
        (measurableSet_ball.diff ((measurableSet_singleton (r • e₀)).insert 0))
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset))
        (by positivity) fun y hy ↦ ?_
      have hnot : y ≠ 0 ∧ y ≠ r • e₀ := by
        simpa [mem_insert_iff, mem_singleton_iff, not_or] using hy.2
      have hy_lt : ‖y‖ < r := by simpa [mem_ball] using hy.1
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hnot.1
      have hxy_ne : r • e₀ - y ≠ 0 := sub_ne_zero.2 hnot.2.symm
      have hu_ge : U r ≤ u y := by rw [hu_eq_U y hnot.1]; exact hU_dec hy_pos hy_lt.le
      calc (((2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * r ^ (-(n : ℝ)) * U r ^ q₁)
          = U r ^ q₁ / ((2 : ℝ) ^ ((n : ℝ) - γ) * r ^ (n : ℝ)) := by
            rw [Real.rpow_neg hr.le]; ring
        _ ≤ u y ^ q₁ / (‖r • e₀ - y‖ ^ ((n : ℝ) - γ) * ‖r • e₀‖ ^ γ) :=
            div_le_div₀ (Real.rpow_nonneg (hu_pos y hnot.1).le _)
              (Real.rpow_le_rpow hUr.le hu_ge hq₁0.le)
              (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hxy_ne) _)
                (Real.rpow_pos_of_pos (norm_pos_iff.2 (hre_ne r hr)) _))
              (hball_kernel hr hnot.1 hnot.2 hy_lt).2
  let K := k₂ * k₁ ^ q₁
  have hK_pos : 0 < K := by positivity
  let M := (K⁻¹) ^ ((q₁ * q₂ - 1)⁻¹)
  have hM_pos : 0 < M := by positivity
  have hV_ub : ∀ r : ℝ, 0 < r → V r ≤ M := by
    intro r hr
    have hVr_pos : 0 < V r := hv_pos (r • e₀) (hre_ne r hr)
    have hself : K * V r ^ (q₁ * q₂) ≤ V r := by
      calc K * V r ^ (q₁ * q₂)
          = k₂ * (k₁ * V r ^ q₂) ^ q₁ := by
            dsimp only [K]
            rw [Real.mul_rpow hk₁_pos.le (Real.rpow_nonneg hVr_pos.le q₂),
              ← Real.rpow_mul hVr_pos.le, mul_comm q₂ q₁]; ring
        _ ≤ k₂ * U r ^ q₁ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (hUV r hr) hq₁0.le) hk₂_pos.le
        _ ≤ V r := hVU r hr
    have hpow_le : V r ^ (q₁ * q₂ - 1) ≤ K⁻¹ := by
      have h1 : K * V r ^ (q₁ * q₂ - 1) * V r ≤ 1 * V r := by
        calc K * V r ^ (q₁ * q₂ - 1) * V r
            = K * (V r ^ (q₁ * q₂ - 1) * V r ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = K * V r ^ (q₁ * q₂) := by rw [← Real.rpow_add hVr_pos, sub_add_cancel]
          _ ≤ V r := hself
          _ = 1 * V r := (one_mul _).symm
      have h2 := le_of_mul_le_mul_right h1 hVr_pos
      rwa [mul_comm, ← le_div_iff₀ hK_pos, one_div] at h2
    calc V r = (V r ^ (q₁ * q₂ - 1)) ^ ((q₁ * q₂ - 1)⁻¹) := by
          rw [← Real.rpow_mul hVr_pos.le, mul_inv_cancel₀ (by linarith), Real.rpow_one]
      _ ≤ M := Real.rpow_le_rpow (Real.rpow_nonneg hVr_pos.le _) hpow_le (by positivity)
  let A₁₂ := closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 \ ball 0 1
  have hA₁₂_vol : 0 < volume.real A₁₂ := volume_real_annulus_pos hn zero_lt_one one_lt_two
  have hV2 : 0 < V 2 := hv_pos (2 • e₀) (hre_ne 2 zero_lt_two)
  let m₀ := c₁ * (V 2 ^ q₂ / ((3 : ℝ) ^ ((n : ℝ) - γ) * (2 : ℝ) ^ γ)) * volume.real A₁₂
  have hm₀_pos : 0 < m₀ := by positivity
  have hu_unit : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → ‖y‖ ≤ 1 → m₀ ≤ u y := by
    intro y hy0 hy1
    let S := A₁₂ \ {y}
    have hae : S =ᵐ[volume] A₁₂ :=
      sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right (measure_singleton y))
    have hvol : volume.real S = volume.real A₁₂ := by rw [Measure.real, measure_congr hae]; rfl
    have hsub := supersol_u_bound hsup hc₁0.le hy0
      (((isCompact_closedBall 0 2).diff isOpen_ball).measurableSet.diff
        (measurableSet_singleton y))
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne
        (measure_mono (Set.sdiff_subset.trans Set.sdiff_subset)))
      (m := V 2 ^ q₂ / ((3 : ℝ) ^ ((n : ℝ) - γ) * (2 : ℝ) ^ γ)) (by positivity)
      (S := S) fun z hz ↦ by
        have hz0 : z ≠ 0 := by intro h0; subst h0; simp [S, A₁₂, mem_ball] at hz
        have hz2 : ‖z‖ ≤ 2 := by simpa [S, A₁₂, mem_closedBall] using hz.1.1
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
        have hyz_ne : y - z ≠ 0 := sub_ne_zero.2 (Ne.symm (by simpa [S] using hz.2))
        have hv_ge : V 2 ≤ v z := by rw [hv_eq_V z hz0]; exact hV_dec hz_pos hz2
        have hyz : ‖y - z‖ ≤ 3 := by linarith [norm_sub_le y z]
        exact div_le_div₀ (Real.rpow_nonneg (hv_pos z hz0).le _)
          (Real.rpow_le_rpow hV2.le hv_ge hq₂0.le)
          (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hyz_ne) _) (by positivity))
          (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hyz hng.le)
            (Real.rpow_le_rpow hz_pos.le hz2 hγ0.le)
            (Real.rpow_nonneg hz_pos.le γ) (by positivity))
    rwa [hvol] at hsub
  let A₁ := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 (1 / 2)
  have hA₁_vol : 0 < volume.real A₁ := volume_real_annulus_pos hn (by norm_num) (by norm_num)
  let c₄ := c₂ * (m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * volume.real A₁
  have hc₄_pos : 0 < c₄ := by positivity
  have hV_lb : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → c₄ * r ^ (-γ) ≤ V r := by
    intro r hr hr4
    have hsub := supersol_v_bound hsup hc₂0.le (hre_ne r hr)
      ((isCompact_closedBall 0 1).diff isOpen_ball).measurableSet
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset))
      (m := (m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * r ^ (-γ)) (by positivity)
      (S := A₁) fun y hy ↦ ?_
    · have hrew : c₂ * ((m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * r ^ (-γ)) * volume.real A₁ =
          c₄ * r ^ (-γ) := by dsimp only [c₄]; ring
      rwa [hrew] at hsub
    · have hy0 : y ≠ 0 := by intro h0; subst h0; simp [A₁, mem_ball] at hy
      have hy1 : ‖y‖ ≤ 1 := by simpa [A₁, mem_closedBall] using hy.1
      have hxy_ne : r • e₀ - y ≠ 0 := by
        intro h0; have hn1 := congr_arg norm (sub_eq_zero.1 h0)
        rw [hre_norm r hr] at hn1; simp [A₁, mem_ball] at hy; linarith
      have hxy : ‖r • e₀ - y‖ ≤ 5 / 4 := by
        have htri := norm_sub_le (r • e₀) y; rw [hre_norm r hr] at htri; linarith
      rw [hre_norm r hr]
      calc (m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * r ^ (-γ)
          = m₀ ^ q₁ / ((5 / 4 : ℝ) ^ ((n : ℝ) - γ) * r ^ γ) := by rw [Real.rpow_neg hr.le]; ring
        _ ≤ u y ^ q₁ / (‖r • e₀ - y‖ ^ ((n : ℝ) - γ) * r ^ γ) :=
            div_le_div₀ (Real.rpow_nonneg (hu_pos y hy0).le _)
              (Real.rpow_le_rpow hm₀_pos.le (hu_unit y hy0 hy1) hq₁0.le)
              (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hxy_ne) _) (by positivity))
              (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) hxy hng.le) (Real.rpow_nonneg hr.le γ))
  let r₀ := min (1 / 4 : ℝ) ((M / c₄ + 1) ^ (-γ⁻¹))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hr₀_4 : r₀ ≤ 1 / 4 := min_le_left _ _
  have hr₀_small : r₀ ≤ (M / c₄ + 1) ^ (-γ⁻¹) := min_le_right _ _
  have hcontr : M < c₄ * r₀ ^ (-γ) := by
    have hpow : M / c₄ + 1 ≤ r₀ ^ (-γ) := by
      calc M / c₄ + 1 = ((M / c₄ + 1) ^ (-γ⁻¹)) ^ (-γ) := by
            rw [← Real.rpow_mul (by positivity), neg_mul_neg, inv_mul_cancel₀ hγ0.ne',
              Real.rpow_one]
        _ ≤ r₀ ^ (-γ) := Real.rpow_le_rpow_of_nonpos hr₀_pos hr₀_small (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hpow hc₄_pos.le
    rw [mul_add, mul_div_cancel₀ _ hc₄_pos.ne', mul_one] at hmul
    linarith
  linarith [hV_ub r₀ hr₀_pos, hV_lb r₀ hr₀_pos hr₀_4]

end Papers.arxiv_2607_05928

end
