module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2608_24081.LpTaylorRemainder
public import Papers.arxiv_2608_24081.PlanarCounterBodies

import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
import PaperLib.Geometry.Convex.MixedVolume.Properties
import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2608_24081.PlanarSurfaceMeasureZero

/-!
# Planar Asymptotic Expansion and Counterexample to the Strong $L_p$ Projection Inequality

This module formalizes the planar asymptotic volume expansion (`eq:claim-lp-2`) and planar
counterexample from Section 2.1 of *Volume and Projection Inequalities II: Determinants and
$L_p$-Sums* (`arXiv:2608.24081`), re-exporting `pTaylorRemainder_bound` from
`Papers.arxiv_2608_24081.LpTaylorRemainder` and `planarCounterA`, `planarCounterB`,
`planarCounterK` from `Papers.arxiv_2608_24081.PlanarCounterBodies`:

1. **Planar asymptotic expansion (`tendsto_volume_planarCounter_sub_div_rpow`)**: for $1 < p < 2$,
   $\mathrm{vol}_2(A \oplus_p B_t) = \mathrm{vol}_2(A \oplus_p B_0) + o(t^p)$ as $t \to 0^+$.
2. **Planar failure (`exists_planar_strong_lp_counterexample_at_e1`,
   `exists_planar_strong_lp_counterexample`)**: for every $1 < p < 2$, explicit $L_p$-zonotopes
   $A, B \subset \mathbb{R}^2$ and direction $u \in S^1$ violating the strong $L_p$ projection
   inequality.

## Main declarations

- `Papers.arxiv_2608_24081.tendsto_volume_planarCounter_sub_div_rpow`
- `Papers.arxiv_2608_24081.exists_planar_strong_lp_counterexample_at_e1`,
  `Papers.arxiv_2608_24081.exists_planar_strong_lp_counterexample`

## Source correspondence

- Section 2.1 (L536–712): `tendsto_volume_planarCounter_sub_div_rpow` (`eq:claim-lp-2`),
  `exists_planar_strong_lp_counterexample`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

private lemma rpow_rpow_inv {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma planarCounterK_zero_le {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    planarCounterK hp 0 ≤ planarCounterK hp t := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine Convex.supportFunOnSphere_le_iff.mp fun u ↦ ?_
  change Convex.supportFunOnSphere (planarCounterK hp 0) u ≤
    Convex.supportFunOnSphere (planarCounterK hp t) u
  rw [Convex.supportFunOnSphere_apply, Convex.supportFunOnSphere_apply,
    innerSupportFun_planarCounterK, innerSupportFun_planarCounterK,
    show (0 : ℝ) / 3 * u.1 1 = 0 by ring, show 2 * (0 : ℝ) / 3 * u.1 1 = 0 by ring,
    sub_zero, add_zero]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg (u.1 0 - t / 3 * u.1 1)))
    (mem_Ici.mpr (abs_nonneg (u.1 0 + 2 * t / 3 * u.1 1)))
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have habs_le : |u.1 0| ≤ (2 / 3 : ℝ) * |u.1 0 - t / 3 * u.1 1| +
      (1 / 3 : ℝ) * |u.1 0 + 2 * t / 3 * u.1 1| := by
    calc |u.1 0| = |(2 / 3 : ℝ) * (u.1 0 - t / 3 * u.1 1) +
            (1 / 3 : ℝ) * (u.1 0 + 2 * t / 3 * u.1 1)| := congrArg abs (by ring)
      _ ≤ |(2 / 3 : ℝ) * (u.1 0 - t / 3 * u.1 1)| +
            |(1 / 3 : ℝ) * (u.1 0 + 2 * t / 3 * u.1 1)| := abs_add_le _ _
      _ = (2 / 3 : ℝ) * |u.1 0 - t / 3 * u.1 1| +
            (1 / 3 : ℝ) * |u.1 0 + 2 * t / 3 * u.1 1| := by
          rw [abs_mul (2 / 3 : ℝ), abs_mul (1 / 3 : ℝ),
            abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have hpow := (Real.rpow_le_rpow (abs_nonneg _) habs_le hp_pos.le).trans hconv
  linarith [Real.rpow_nonneg (abs_nonneg (u.1 1)) p]

private lemma sphere_coord_sq_sum {u : Metric.sphere (0 : E2) 1} :
    u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp u.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one,
    one_pow] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma sphere_coord_abs_le_one (u : Metric.sphere (0 : E2) 1) (i : Fin 2) :
    |u.1 i| ≤ 1 := by
  have h := PiLp.norm_apply_le u.1 i
  rwa [mem_sphere_zero_iff_norm.mp u.2, Real.norm_eq_abs] at h

private lemma one_le_innerSupportFun_planarCounterK_zero {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (u : Metric.sphere (0 : E2) 1) :
    1 ≤ (planarCounterK hp1.le 0).innerSupportFun u.1 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  rw [innerSupportFun_planarCounterK]
  simp only [zero_div, zero_mul, sub_zero]
  have hsq_le : ∀ i : Fin 2, u.1 i ^ 2 ≤ |u.1 i| ^ p := fun i ↦ by
    rcases eq_or_ne (u.1 i) 0 with h0 | hne
    · simp [h0, Real.zero_rpow hp_pos.ne']
    · rw [← sq_abs, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hne) (sphere_coord_abs_le_one u i) hp2.le
  have hge1 : 1 ≤ 2 * |u.1 0| ^ p + |u.1 1| ^ p + |u.1 0| ^ p := by
    linarith [sphere_coord_sq_sum (u := u), hsq_le 0, hsq_le 1,
      Real.rpow_nonneg (abs_nonneg (u.1 0)) p]
  simpa using Real.rpow_le_rpow zero_le_one hge1 (by positivity : 0 ≤ 1 / p)

private lemma supportDiff_planarCounterK_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {t : ℝ} (ht : 0 ≤ t) (u : Metric.sphere (0 : E2) 1) :
    0 ≤ (planarCounterK hp1.le t).innerSupportFun u.1 -
          (planarCounterK hp1.le 0).innerSupportFun u.1 ∧
      (planarCounterK hp1.le t).innerSupportFun u.1 -
          (planarCounterK hp1.le 0).innerSupportFun u.1 ≤
        (2 ^ (2 - p) * (2 * (1 / 3 : ℝ) ^ p + (2 / 3 : ℝ) ^ p) / p) * t ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hle_body : (planarCounterK hp1.le 0).innerSupportFun u.1 ≤
      (planarCounterK hp1.le t).innerSupportFun u.1 := by
    rw [← Convex.supportFunOnSphere_apply, ← Convex.supportFunOnSphere_apply]
    exact (Convex.supportFunOnSphere_le_iff (K := planarCounterK hp1.le 0)
      (L := planarCounterK hp1.le t)).mpr (planarCounterK_zero_le hp1.le t) u
  refine ⟨sub_nonneg.mpr hle_body, ?_⟩
  have hrpow_sub := rpow_sub_rpow_le_one_div_mul hp1.le
    (one_le_innerSupportFun_planarCounterK_zero hp1 hp2 u) hle_body
  have hbp : ((planarCounterK hp1.le t).innerSupportFun u.1) ^ p =
      2 * |u.1 0 - t / 3 * u.1 1| ^ p + |u.1 1| ^ p + |u.1 0 + 2 * t / 3 * u.1 1| ^ p := by
    rw [innerSupportFun_planarCounterK, rpow_rpow_inv (by positivity) hp_pos]
  have hap : ((planarCounterK hp1.le 0).innerSupportFun u.1) ^ p =
      3 * |u.1 0| ^ p + |u.1 1| ^ p := by
    rw [innerSupportFun_planarCounterK]; simp only [zero_div, zero_mul, sub_zero]
    rw [rpow_rpow_inv (by positivity) hp_pos]; ring_nf
  have ht1 := (abs_le.mp (pTaylorRemainder_bound hp1 hp2 (u.1 0) (-(t / 3) * u.1 1))).2
  have ht2 := (abs_le.mp (pTaylorRemainder_bound hp1 hp2 (u.1 0) (2 * t / 3 * u.1 1))).2
  rw [show u.1 0 + -(t / 3) * u.1 1 = u.1 0 - t / 3 * u.1 1 by ring] at ht1
  have hu1_pow : |u.1 1| ^ p ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (sphere_coord_abs_le_one u 1) hp_pos.le
  have habs1 : |-(t / 3) * u.1 1| ^ p ≤ (1 / 3 : ℝ) ^ p * t ^ p := by
    rw [show -(t / 3) * u.1 1 = (-(1 / 3 : ℝ)) * t * u.1 1 by ring, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num), abs_of_nonneg ht, Real.mul_rpow (by positivity) (abs_nonneg _),
      Real.mul_rpow (by positivity) ht]
    nlinarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ p * t ^ p by positivity]
  have habs2 : |2 * t / 3 * u.1 1| ^ p ≤ (2 / 3 : ℝ) ^ p * t ^ p := by
    rw [show 2 * t / 3 * u.1 1 = (2 / 3 : ℝ) * t * u.1 1 by ring, abs_mul, abs_mul,
      abs_of_pos (by norm_num), abs_of_nonneg ht, Real.mul_rpow (by positivity) (abs_nonneg _),
      Real.mul_rpow (by positivity) ht]
    nlinarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ p * t ^ p by positivity]
  have hpow_diff : ((planarCounterK hp1.le t).innerSupportFun u.1) ^ p -
      ((planarCounterK hp1.le 0).innerSupportFun u.1) ^ p ≤
      2 ^ (2 - p) * (2 * (1 / 3 : ℝ) ^ p + (2 / 3 : ℝ) ^ p) * t ^ p := by
    rw [hbp, hap]; nlinarith [Real.rpow_pos_of_pos zero_lt_two (2 - p)]
  calc _ ≤ (1 / p) * (((planarCounterK hp1.le t).innerSupportFun u.1) ^ p -
          ((planarCounterK hp1.le 0).innerSupportFun u.1) ^ p) := hrpow_sub
    _ ≤ (1 / p) * (2 ^ (2 - p) * (2 * (1 / 3 : ℝ) ^ p + (2 / 3 : ℝ) ^ p) * t ^ p) :=
        mul_le_mul_of_nonneg_left hpow_diff (by positivity)
    _ = (2 ^ (2 - p) * (2 * (1 / 3 : ℝ) ^ p + (2 / 3 : ℝ) ^ p) / p) * t ^ p := by ring

private lemma tendsto_supportDiff_planarCounterK_div_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (u : Metric.sphere (0 : E2) 1) (hu0 : u.1 0 ≠ 0) :
    Tendsto (fun t : ℝ ↦
      ((planarCounterK hp1.le t).innerSupportFun u.1 -
        (planarCounterK hp1.le 0).innerSupportFun u.1) / t ^ p)
      (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  obtain ⟨δ, hδ_pos, M, hM0, htaylor⟩ := second_deriv_bound_abs_rpow (p := p) hu0
  have hu1_le : |u.1 1| ≤ 1 := sphere_coord_abs_le_one u 1
  let C : ℝ := (M * (2 * (1 / 3 : ℝ) ^ 2 + (2 / 3 : ℝ) ^ 2)) / p
  have hlim_rhs : Tendsto (fun t : ℝ ↦ C * t ^ (2 - p)) (𝓝[>] 0) (𝓝 0) := by
    have hr : 0 < 2 - p := by linarith
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (2 - p)) 0 :=
      Real.continuousAt_rpow_const (0 : ℝ) (2 - p) (Or.inr hr.le)
    rw [ContinuousAt, Real.zero_rpow hr.ne'] at hc
    simpa using tendsto_const_nhds.mul (hc.mono_left nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    exact div_nonneg (supportDiff_planarCounterK_le hp1 hp2 ht0.le u).1
      (Real.rpow_nonneg ht0.le p)
  · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht0, htδ⟩
    have hh1 : |-(t / 3) * u.1 1| ≤ δ := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]; nlinarith
    have hh2 : |(2 * t / 3) * u.1 1| ≤ δ := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith
    have htay1 := (abs_le.mp (htaylor _ hh1)).2
    have htay2 := (abs_le.mp (htaylor _ hh2)).2
    have hle_body : (planarCounterK hp1.le 0).innerSupportFun u.1 ≤
        (planarCounterK hp1.le t).innerSupportFun u.1 := by
      rw [← Convex.supportFunOnSphere_apply, ← Convex.supportFunOnSphere_apply]
      exact (Convex.supportFunOnSphere_le_iff (K := planarCounterK hp1.le 0)
        (L := planarCounterK hp1.le t)).mpr (planarCounterK_zero_le hp1.le t) u
    have hrpow_sub := rpow_sub_rpow_le_one_div_mul hp1.le
      (one_le_innerSupportFun_planarCounterK_zero hp1 hp2 u) hle_body
    have hbp : ((planarCounterK hp1.le t).innerSupportFun u.1) ^ p =
        2 * |u.1 0 + -(t / 3) * u.1 1| ^ p + |u.1 1| ^ p +
          |u.1 0 + (2 * t / 3) * u.1 1| ^ p := by
      rw [innerSupportFun_planarCounterK, rpow_rpow_inv (by positivity) hp_pos]; ring_nf
    have hap : ((planarCounterK hp1.le 0).innerSupportFun u.1) ^ p =
        3 * |u.1 0| ^ p + |u.1 1| ^ p := by
      rw [innerSupportFun_planarCounterK]; simp only [zero_div, zero_mul, sub_zero]
      rw [rpow_rpow_inv (by positivity) hp_pos]; ring_nf
    have hsq1 : (-(t / 3) * u.1 1) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 * t ^ 2 := by
      have : u.1 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 1)]
      nlinarith
    have hsq2 : ((2 * t / 3) * u.1 1) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 * t ^ 2 := by
      have : u.1 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 1)]
      nlinarith
    have hpow_le : ((planarCounterK hp1.le t).innerSupportFun u.1) ^ p -
        ((planarCounterK hp1.le 0).innerSupportFun u.1) ^ p ≤
        (M * (2 * (1 / 3 : ℝ) ^ 2 + (2 / 3 : ℝ) ^ 2)) * t ^ 2 := by
      rw [hbp, hap]; nlinarith
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
    rw [div_le_iff₀ htp_pos]
    calc _ ≤ (1 / p) * (((planarCounterK hp1.le t).innerSupportFun u.1) ^ p -
            ((planarCounterK hp1.le 0).innerSupportFun u.1) ^ p) := hrpow_sub
      _ ≤ (1 / p) * ((M * (2 * (1 / 3 : ℝ) ^ 2 + (2 / 3 : ℝ) ^ 2)) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = C * (t ^ (2 - p) * t ^ p) := by
          rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_two]; dsimp [C]; ring
      _ = C * t ^ (2 - p) * t ^ p := by ring

/-- **Planar asymptotic volume identity** (`eq:claim-lp-2`): for $1 < p < 2$,
$\mathrm{vol}_2(A \oplus_p B_t) = \mathrm{vol}_2(A \oplus_p B_0) + o(t^p)$ as $t \to 0^+$. -/
theorem tendsto_volume_planarCounter_sub_div_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    Tendsto (fun t : ℝ ↦
      (volume.real (((planarCounterA hp1.le).lpMinkowskiSum (one_le_ennrealOfReal hp1.le)
          (planarCounterB hp1.le t) (zero_mem_planarCounterA hp1.le)
          (zero_mem_planarCounterB hp1.le t) : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) -
        volume.real (((planarCounterA hp1.le).lpMinkowskiSum (one_le_ennrealOfReal hp1.le)
          (planarCounterB hp1.le 0) (zero_mem_planarCounterA hp1.le)
          (zero_mem_planarCounterB hp1.le 0) : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))) / t ^ p)
      (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let K₀ : ConvexBody E2 := planarCounterK hp1.le 0
  let S₀ : Measure (Metric.sphere (0 : E2) 1) :=
    Convex.mixedSurfaceAreaMeasure (fun _ : Fin 1 ↦ K₀)
  let δ : ℝ → Metric.sphere (0 : E2) 1 → ℝ := fun t u ↦
    (planarCounterK hp1.le t).innerSupportFun u.1 - K₀.innerSupportFun u.1
  let C₀ : ℝ := 2 ^ (2 - p) * (2 * (1 / 3 : ℝ) ^ p + (2 / 3 : ℝ) ^ p) / p
  let I : ℝ → ℝ := fun t ↦ ∫ u : Metric.sphere (0 : E2) 1, δ t u ∂S₀
  have hI_div_lim : Tendsto (fun t : ℝ ↦ I t / t ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hF_ae : ∀ᵐ u : Metric.sphere (0 : E2) 1 ∂S₀,
        Tendsto (fun t : ℝ ↦ δ t u / t ^ p) (𝓝[>] 0) (𝓝 0) := by
      refine mem_of_superset
        (compl_mem_ae_iff.mpr (mixedSurfaceAreaMeasure_planarCounterK_zero_pair_eq_zero hp1 hp2))
        fun u hu ↦ tendsto_supportDiff_planarCounterK_div_rpow hp1 hp2 u fun h0 ↦ ?_
      have hnorm := sphere_coord_sq_sum (u := u)
      rw [h0, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at hnorm
      rcases hnorm with h1 | hm1
      · apply hu; left; ext i; fin_cases i <;> simp [h0, h1]
      · apply hu; right; ext i; fin_cases i <;> simp [h0, hm1]
    have hδ_meas : ∀ t : ℝ, AEStronglyMeasurable (fun u ↦ δ t u / t ^ p) S₀ := fun t ↦ by
      have heq : (fun u ↦ δ t u / t ^ p) = fun u ↦
          ((Convex.supportFunOnSphere (planarCounterK hp1.le t)) u -
            (Convex.supportFunOnSphere K₀) u) / t ^ p :=
        funext fun u ↦ by simp only [δ, Convex.supportFunOnSphere_apply]
      rw [heq]
      exact (((Convex.supportFunOnSphere (planarCounterK hp1.le t)).continuous.sub
        (Convex.supportFunOnSphere K₀).continuous).div_const (t ^ p)).aestronglyMeasurable
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun _ : Metric.sphere (0 : E2) 1 ↦ C₀) (Eventually.of_forall hδ_meas)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        refine Eventually.of_forall fun u ↦ ?_
        obtain ⟨hnn, hle⟩ := supportDiff_planarCounterK_le hp1 hp2 ht0.le u
        have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn htp_pos.le), div_le_iff₀ htp_pos]
        exact hle)
      (integrable_const C₀) hF_ae
    simpa [I, integral_div] using hdom
  have htp_lim : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
      Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp_pos.le)
    rw [ContinuousAt, Real.zero_rpow hp_pos.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hI_lim : Tendsto I (𝓝[>] 0) (𝓝 0) := by
    have hmul := hI_div_lim.mul htp_lim
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht0 p).ne']
  have hvolK₀_pos : 0 < volume.real (K₀ : Set E2) := by
    dsimp [K₀]; rw [planarCounterK_zero, volume_real_planarCounterA_lpMinkowskiSum_B_zero]
    exact mul_pos (by positivity) (volume_real_planarCounterA_pos hp1.le)
  have hsq_bound : ∀ t : ℝ, 0 < t →
      0 ≤ (volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) -
          volume.real (K₀ : Set E2)) / t ^ p ∧
        (volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) -
          volume.real (K₀ : Set E2)) / t ^ p ≤
          I t / t ^ p + (I t / t ^ p) * I t / (4 * volume.real (K₀ : Set E2)) := by
    intro t ht
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    have hmono : volume.real (K₀ : Set E2) ≤
        volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) :=
      measureReal_mono (planarCounterK_zero_le hp1.le t)
        (planarCounterK hp1.le t).isCompact.measure_lt_top.ne
    refine ⟨div_nonneg (sub_nonneg.mpr hmono) htp_pos.le, ?_⟩
    have hI_eq : I t =
        2 * ConvexBody.mixedVolume (Fin.cons (planarCounterK hp1.le t) (fun _ : Fin 1 ↦ K₀)) -
          2 * volume.real (K₀ : Set E2) := by
      dsimp only [I, δ, S₀]
      simp_rw [← Convex.supportFunOnSphere_apply]
      have hint_Kt := (Convex.supportFunOnSphere
        (planarCounterK hp1.le t)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := S₀)
      have hint_K0 := (Convex.supportFunOnSphere K₀).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := S₀)
      rw [integral_sub hint_Kt hint_K0]
      simp_rw [Convex.supportFunOnSphere_apply]
      rw [Convex.integral_innerSupportFun_mixedSurfaceAreaMeasure (planarCounterK hp1.le t)
          (fun _ : Fin 1 ↦ K₀),
        Convex.integral_innerSupportFun_mixedSurfaceAreaMeasure K₀ (fun _ : Fin 1 ↦ K₀)]
      have hmv1 : Convex.mixedVolume
          (Fin.cons ((planarCounterK hp1.le t : ConvexBody E2) : Set E2)
            (fun _ : Fin 1 ↦ (K₀ : Set E2))) =
          ConvexBody.mixedVolume (Fin.cons (planarCounterK hp1.le t) (fun _ : Fin 1 ↦ K₀)) := by
        rw [Convex.mixedVolume_def, ConvexBody.mixedVolume_def, one_div]; congr 1
      have hmv2 : Convex.mixedVolume
          (Fin.cons (K₀ : Set E2) (fun _ : Fin 1 ↦ (K₀ : Set E2))) =
          ConvexBody.mixedVolume (Fin.cons K₀ (fun _ : Fin 1 ↦ K₀)) := by
        rw [Convex.mixedVolume_def, ConvexBody.mixedVolume_def, one_div]; congr 1
      have hconst : (Fin.cons K₀ (fun _ : Fin 1 ↦ K₀) : Fin 2 → ConvexBody E2) = fun _ ↦ K₀ := by
        funext i; fin_cases i <;> rfl
      rw [hmv1, hmv2, hconst, ConvexBody.mixedVolume_const (by norm_num)]; norm_num
    have haf := ConvexBody.mixedVolume_cons_sq_ge_mul (m := 0) K₀
      (planarCounterK hp1.le t) Fin.elim0
    have hKK : ConvexBody.mixedVolume (Fin.cons K₀ (Fin.cons K₀ Fin.elim0)) =
        volume.real (K₀ : Set E2) := by
      have hconst : (Fin.cons K₀ (Fin.cons K₀ Fin.elim0) : Fin 2 → ConvexBody E2) = fun _ ↦ K₀ := by
        funext i; fin_cases i <;> rfl
      rw [hconst, ConvexBody.mixedVolume_const (by norm_num)]
    have hKtKt : ConvexBody.mixedVolume
        (Fin.cons (planarCounterK hp1.le t) (Fin.cons (planarCounterK hp1.le t) Fin.elim0)) =
        volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) := by
      have hconst : (Fin.cons (planarCounterK hp1.le t)
          (Fin.cons (planarCounterK hp1.le t) Fin.elim0) : Fin 2 → ConvexBody E2) =
          fun _ ↦ planarCounterK hp1.le t := by
        funext i; fin_cases i <;> rfl
      rw [hconst, ConvexBody.mixedVolume_const (by norm_num)]
    have hswap : ConvexBody.mixedVolume
        (Fin.cons K₀ (Fin.cons (planarCounterK hp1.le t) Fin.elim0)) =
        ConvexBody.mixedVolume (Fin.cons (planarCounterK hp1.le t) (fun _ : Fin 1 ↦ K₀)) := by
      rw [← ConvexBody.mixedVolume_comp_perm _ (Equiv.swap 0 1)]
      congr 1; funext i; fin_cases i <;> rfl
    rw [hKK, hKtKt, hswap, show ConvexBody.mixedVolume
      (Fin.cons (planarCounterK hp1.le t) (fun _ : Fin 1 ↦ K₀)) =
      volume.real (K₀ : Set E2) + I t / 2 by linarith] at haf
    have hvol_le : volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) -
        volume.real (K₀ : Set E2) ≤ I t + I t ^ 2 / (4 * volume.real (K₀ : Set E2)) := by
      have hmul : volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) *
          (4 * volume.real (K₀ : Set E2)) ≤
          (volume.real (K₀ : Set E2) + I t) * (4 * volume.real (K₀ : Set E2)) + I t ^ 2 := by
        nlinarith
      have hdiv : volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) -
          (volume.real (K₀ : Set E2) + I t) ≤ I t ^ 2 / (4 * volume.real (K₀ : Set E2)) := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * volume.real (K₀ : Set E2))]
        linarith
      linarith
    rw [div_le_iff₀ htp_pos]
    calc _ ≤ I t + I t ^ 2 / (4 * volume.real (K₀ : Set E2)) := hvol_le
      _ = (I t / t ^ p + (I t / t ^ p) * I t / (4 * volume.real (K₀ : Set E2))) * t ^ p := by
          field_simp [htp_pos.ne']
  have hlim_K : Tendsto (fun t : ℝ ↦
      (volume.real ((planarCounterK hp1.le t : ConvexBody E2) : Set E2) -
        volume.real (K₀ : Set E2)) / t ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hI_div_lim.add ((hI_div_lim.mul hI_lim).div_const
        (4 * volume.real (K₀ : Set E2))))
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hsq_bound t ht).1)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hsq_bound t ht).2)
  refine hlim_K.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp [K₀]; rw [volume_real_planarCounterK hp1.le ht0.le, planarCounterK_zero hp1.le]

/-- **Planar counterexample along $e_1$**: for every $1 < p < 2$, there exist $L_p$-zonotopes
$A, B \subset \mathbb{R}^2$ violating the strong $L_p$ projection inequality along
$u = e_1 = (0, 1)$. -/
theorem exists_planar_strong_lp_counterexample_at_e1 {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    let u := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ∃ (A B : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hA : IsLpZonotope p A) (hB : IsLpZonotope p B),
      0 < A.projArea u ∧ 0 < B.projArea u ∧
      0 < (A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem).projArea u ∧
      (volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
        (A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem).projArea u) ^ p <
        (volume.real ((A : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) / A.projArea u) ^ p +
        (volume.real ((B : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) / B.projArea u) ^ p := by
  intro u
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let A : ConvexBody E2 := planarCounterA hp1.le
  let VA : ℝ := volume.real (A : Set E2)
  have hVA_pos : 0 < VA := volume_real_planarCounterA_pos hp1.le
  let Δ : ℝ → ℝ := fun t ↦
    volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) (planarCounterB hp1.le t)
      (zero_mem_planarCounterA hp1.le) (zero_mem_planarCounterB hp1.le t) : ConvexBody E2) :
      Set E2) -
    volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) (planarCounterB hp1.le 0)
      (zero_mem_planarCounterA hp1.le) (zero_mem_planarCounterB hp1.le 0) : ConvexBody E2) :
      Set E2)
  have hΔ_lim : Tendsto (fun t : ℝ ↦ Δ t / t ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_volume_planarCounter_sub_div_rpow hp1 hp2
  have hΔ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Δ t := fun t ht ↦ by
    dsimp [Δ, A]; rw [← volume_real_planarCounterK hp1.le ht, ← planarCounterK_zero hp1.le]
    exact sub_nonneg.mpr (measureReal_mono (planarCounterK_zero_le hp1.le t)
      (planarCounterK hp1.le t).isCompact.measure_lt_top.ne)
  have htp_lim : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
      Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp_pos.le)
    rw [ContinuousAt, Real.zero_rpow hp_pos.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hΔ_zero_lim : Tendsto Δ (𝓝[>] 0) (𝓝 0) := by
    have hmul := hΔ_lim.mul htp_lim; rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht0 p).ne']
  let c₃ : ℝ := 2 * (3 : ℝ) ^ (1 / p)
  have hc₃_pos : 0 < c₃ := by positivity
  let M : ℝ := p * (VA / 2 + 1) ^ (p - 1) / c₃
  let κ : ℝ := (1 / 2 : ℝ) * (VA / 2) ^ p
  have hκ_pos : 0 < κ := by positivity
  have hM_lim : Tendsto (fun t : ℝ ↦ M * (Δ t / t ^ p)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hΔ_lim
  have hev_small : ∀ᶠ t : ℝ in 𝓝[>] 0, Δ t ≤ c₃ ∧ M * (Δ t / t ^ p) < κ := by
    filter_upwards [(tendsto_order.mp hΔ_zero_lim).2 c₃ hc₃_pos,
      (tendsto_order.mp hM_lim).2 κ hκ_pos]
      with t ht1 ht2 using ⟨ht1.le, ht2⟩
  obtain ⟨t, ht_small, ht_mem⟩ := (hev_small.and self_mem_nhdsWithin).exists
  obtain ⟨hΔ_le_c₃, hM_lt⟩ := ht_small
  have ht_pos : 0 < t := mem_Ioi.mp ht_mem
  refine ⟨A, planarCounterB hp1.le t, isLpZonotope_planarCounterA hp1.le,
    isLpZonotope_planarCounterB hp1.le t, ?_, ?_, ?_, ?_⟩
  · dsimp [u]; rw [projArea_planarCounterA]; norm_num
  · dsimp [u]; rw [projArea_planarCounterB]; positivity
  · dsimp [u]; rw [projArea_planarCounterA_lpMinkowskiSum_B]; positivity
  · have hPA : A.projArea u = 2 := projArea_planarCounterA hp1.le
    have hPB : (planarCounterB hp1.le t).projArea u = 2 * (2 : ℝ) ^ (1 / p) :=
      projArea_planarCounterB hp1.le t
    have hPAB : (A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) (planarCounterB hp1.le t)
        (zero_mem_planarCounterA hp1.le) (zero_mem_planarCounterB hp1.le t)).projArea u = c₃ :=
      projArea_planarCounterA_lpMinkowskiSum_B hp1.le t
    have hVB : volume.real ((planarCounterB hp1.le t : ConvexBody E2) : Set E2) = t * VA :=
      volume_real_planarCounterB hp1.le ht_pos.le
    have hVAB0 := volume_real_planarCounterA_lpMinkowskiSum_B_zero hp1.le
    have hVAB : volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le)
        (planarCounterB hp1.le t) (zero_mem_planarCounterA hp1.le)
        (zero_mem_planarCounterB hp1.le t) : ConvexBody E2) : Set E2) =
        (3 : ℝ) ^ (1 / p) * VA + Δ t := by dsimp [Δ]; linarith
    rw [hPA, hPB, hPAB, hVB, hVAB]
    have hratioB : (t * VA / (2 * (2 : ℝ) ^ (1 / p))) ^ p = (1 / 2 : ℝ) * (VA / 2) ^ p * t ^ p := by
      rw [show t * VA / (2 * (2 : ℝ) ^ (1 / p)) = ((VA / 2) * t) / (2 : ℝ) ^ (1 / p) by ring,
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) ht_pos.le, rpow_rpow_inv zero_le_two hp_pos]
      ring
    have hratioAB : ((3 : ℝ) ^ (1 / p) * VA + Δ t) / c₃ = VA / 2 + Δ t / c₃ := by
      dsimp [c₃]; field_simp [(by positivity : (3 : ℝ) ^ (1 / p) ≠ 0)]
    rw [hratioB, hratioAB]
    have hΔ_nn : 0 ≤ Δ t := hΔ_nonneg t ht_pos.le
    have hdiff_pow : (VA / 2 + Δ t / c₃) ^ p - (VA / 2) ^ p ≤ M * Δ t := by
      rcases hΔ_nn.eq_or_lt with h0 | hΔ_pos
      · simp [← h0]
      have hlt_va : VA / 2 < VA / 2 + Δ t / c₃ := by linarith [div_pos hΔ_pos hc₃_pos]
      obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ p)
        (fun s ↦ p * s ^ (p - 1)) hlt_va
        (fun s hs ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (ne_of_gt (by linarith [hs.1])))).continuousAt.continuousWithinAt)
        (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith [hs.1.le]))))
      have hc_le : p * c ^ (p - 1) ≤ p * (VA / 2 + 1) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hc.1])
          (by linarith [hc.2, (div_le_one hc₃_pos).mpr hΔ_le_c₃]) (by linarith)) hp_pos.le
      rw [hmc, add_sub_cancel_left] at hc_le
      have hslope : ((VA / 2 + Δ t / c₃) ^ p - (VA / 2) ^ p) / (Δ t / c₃) ≤
          p * (VA / 2 + 1) ^ (p - 1) := hc_le
      rw [div_le_iff₀ (div_pos hΔ_pos hc₃_pos)] at hslope
      dsimp [M]; linarith [show p * (VA / 2 + 1) ^ (p - 1) * (Δ t / c₃) =
        (p * (VA / 2 + 1) ^ (p - 1) / c₃) * Δ t by ring]
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have hM_mul : M * Δ t < κ * t ^ p := by
      have h1 := (mul_lt_mul_iff_of_pos_right htp_pos).mpr hM_lt
      rwa [show M * (Δ t / t ^ p) * t ^ p = M * Δ t by field_simp [htp_pos.ne']] at h1
    dsimp [κ] at hM_mul; linarith

/-- **Planar counterexample to the strong $L_p$ projection inequality**: for every $1 < p < 2$,
there exist $L_p$-zonotopes $A, B \subset \mathbb{R}^2$ and a unit vector $u \in S^1$ with
strictly positive projection areas onto $u^\perp$ such that
$\bigl(\mathrm{vol}_2(A \oplus_p B) / \mathrm{vol}_1(P_{u^\perp}(A \oplus_p B))\bigr)^p <
\bigl(\mathrm{vol}_2(A) / \mathrm{vol}_1(P_{u^\perp} A)\bigr)^p +
\bigl(\mathrm{vol}_2(B) / \mathrm{vol}_1(P_{u^\perp} B)\bigr)^p$. -/
theorem exists_planar_strong_lp_counterexample {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ (A B : ConvexBody (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2))
      (hA : IsLpZonotope p A) (hB : IsLpZonotope p B), ‖u‖ = 1 ∧
      0 < A.projArea u ∧ 0 < B.projArea u ∧
      0 < (A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem).projArea u ∧
      (volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
        (A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem).projArea u) ^ p <
        (volume.real ((A : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) / A.projArea u) ^ p +
        (volume.real ((B : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) / B.projArea u) ^ p := by
  obtain ⟨A, B, hA, hB, hPA, hPB, hPAB, hstrict⟩ :=
    exists_planar_strong_lp_counterexample_at_e1 hp1 hp2
  exact ⟨A, B, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), hA, hB, norm_e₁, hPA, hPB, hPAB, hstrict⟩

end Papers.arxiv_2608_24081
