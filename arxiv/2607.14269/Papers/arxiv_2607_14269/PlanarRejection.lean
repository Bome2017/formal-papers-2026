module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.PlanarFrame

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Planar Hyperbolic Equilibrium Rejection at Infinity

This module proves that in dimension `d = 2`, a hyperbolic equilibrium at infinity `e` with
strictly positive radial eigenvalue `radialEigenvalue f n e > 0` cannot be a direction cluster
point of any compactified trajectory approaching `y = 0` (`prop:decomp`, `d = 2` clause).

## Main declarations

* `Papers.arxiv_2607_14269.not_mapClusterPt_of_isHyperbolicAtInf_pos`: if
  `IsHyperbolicAtInf f n e` and `0 < radialEigenvalue f n e`, then `e` is not a cluster point of
  `τ ↦ ‖z τ‖⁻¹ • z τ` along a compactified trajectory with `y(τ) → 0`.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Proposition `prop:decomp` (`d ≤ 2` clause, lines `273–274`) and
  Supplementary Material Section `subsec:decompproof` (lines `900–906`).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_14269

private lemma tangentialEigenvalue_ne_zero {f : PolyField 2} {n : ℕ}
    {e : EuclideanSpace ℝ (Fin 2)} (hhyp : IsHyperbolicAtInf f n e) :
    ⟪rot90 e, fderiv ℝ (infTangentialField f n) e (rot90 e)⟫ ≠ 0 := by
  have he := ((isHyperbolicAtInf_iff f n e).mp hhyp).1
  have he_norm : ‖e‖ = 1 := ((isEquilibriumAtInf_iff f n e).mp he).1
  let eSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨e, mem_sphere_zero_iff_norm.mpr he_norm⟩
  have hmem : rot90 e ∈ Metric.sphereTangentSpace eSph :=
    Metric.mem_sphereTangentSpace.mpr (inner_self_rot90 e)
  have hmap := fderiv_infTangentialField_mem_sphereTangentSpace he hmem
  have hinner0 : ⟪e, fderiv ℝ (infTangentialField f n) e (rot90 e)⟫ = 0 :=
    Metric.mem_sphereTangentSpace.mp hmap
  have heig : fderiv ℝ (infTangentialField f n) e (rot90 e) =
      ⟪rot90 e, fderiv ℝ (infTangentialField f n) e (rot90 e)⟫ • rot90 e := by
    have hdec := fin2_eq_inner_smul_add he_norm (fderiv ℝ (infTangentialField f n) e (rot90 e))
    rw [hinner0, zero_smul, zero_add] at hdec
    exact hdec
  intro h0
  rw [h0, zero_smul] at heig
  have hne : rot90 e ≠ 0 := by
    intro hzero
    have hn := norm_rot90 e
    rw [hzero, norm_zero, he_norm] at hn
    exact zero_ne_one hn
  have hdet : LinearMap.det (fderiv ℝ (infTangentialField f n) e :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    have hker : rot90 e ∈ LinearMap.ker (fderiv ℝ (infTangentialField f n) e :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := heig
    rw [hbot] at hker
    exact hne hker
  exact ((isHyperbolicAtInf_iff f n e).mp hhyp).2 0
    (aeval_zero_charpoly_of_det_eq_zero hdet) Complex.zero_re

private lemma fderiv_rot90_tangentialField {f : PolyField 2} {n : ℕ}
    {e : EuclideanSpace ℝ (Fin 2)} (he : IsEquilibriumAtInf f n e) :
    let G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ⟪rot90 e, tangentialField f n p⟫
    let lamT : ℝ := ⟪rot90 e, fderiv ℝ (infTangentialField f n) e (rot90 e)⟫
    let c : ℝ := fderiv ℝ G (e, 0) (0, 1)
    HasFDerivAt G (fderiv ℝ G (e, 0)) (e, 0) ∧
      G (e, 0) = 0 ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), ∀ y : ℝ,
        fderiv ℝ G (e, 0) (z - e, y) = lamT * ⟪rot90 e, z⟫ + c * y := by
  intro G lamT c
  have he_norm : ‖e‖ = 1 := ((isEquilibriumAtInf_iff f n e).mp he).1
  have he_inf : infTangentialField f n e = 0 := ((isEquilibriumAtInf_iff f n e).mp he).2
  have hG_diff : ContDiff ℝ 1 G :=
    ((innerSL ℝ (rot90 e)).contDiff).comp (contDiff_tangentialField f n)
  have hG_fd : HasFDerivAt G (fderiv ℝ G (e, 0)) (e, 0) :=
    (hG_diff.differentiable one_ne_zero (e, 0)).hasFDerivAt
  have hG0 : G (e, 0) = 0 := by
    simp only [G, tangentialField_zero_right, he_inf, inner_zero_right]
  have hG_z : HasFDerivAt (fun z ↦ G (z, 0))
      ((fderiv ℝ G (e, 0)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) e := by
    have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z, (0 : ℝ)))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) e :=
      (hasFDerivAt_id e).prodMk (hasFDerivAt_const (0 : ℝ) e)
    exact hG_fd.comp e hinl
  have hG_z' : HasFDerivAt (fun z ↦ ⟪rot90 e, infTangentialField f n z⟫)
      ((innerSL ℝ (rot90 e)).comp (fderiv ℝ (infTangentialField f n) e)) e := by
    have hinf_fd : HasFDerivAt (infTangentialField f n)
        (fderiv ℝ (infTangentialField f n) e) e :=
      ((contDiff_infTangentialField f n (k := 1)).differentiable one_ne_zero e).hasFDerivAt
    exact (innerSL ℝ (rot90 e)).hasFDerivAt.comp e hinf_fd
  have hfun_eq : (fun z ↦ G (z, 0)) = fun z ↦ ⟪rot90 e, infTangentialField f n z⟫ := by
    ext z; simp only [G, tangentialField_zero_right]
  rw [← hfun_eq] at hG_z'
  have hclm_eq : (fderiv ℝ G (e, 0)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) =
      (innerSL ℝ (rot90 e)).comp (fderiv ℝ (infTangentialField f n) e) :=
    hG_z.unique hG_z'
  have hLe : fderiv ℝ G (e, 0) (e, 0) = 0 := by
    have h1 := congr_arg (fun L ↦ L e) hclm_eq
    simpa [fderiv_infTangentialField_self he, inner_smul_right, inner_rot90_self] using h1
  have hLperp : fderiv ℝ G (e, 0) (rot90 e, 0) = lamT := by
    have h1 := congr_arg (fun L ↦ L (rot90 e)) hclm_eq
    simpa [lamT] using h1
  refine ⟨hG_fd, hG0, fun z y ↦ ?_⟩
  have hdec : (z - e, y) = ⟪e, z - e⟫ • (e, (0 : ℝ)) + ⟪rot90 e, z - e⟫ • (rot90 e, (0 : ℝ)) +
      y • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by
    ext1
    · simp [← fin2_eq_inner_smul_add he_norm (z - e)]
    · simp
  calc
    fderiv ℝ G (e, 0) (z - e, y)
        = fderiv ℝ G (e, 0) (⟪e, z - e⟫ • (e, (0 : ℝ)) + ⟪rot90 e, z - e⟫ • (rot90 e, (0 : ℝ)) +
            y • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := by rw [hdec]
    _ = ⟪e, z - e⟫ * fderiv ℝ G (e, 0) (e, 0) +
          ⟪rot90 e, z - e⟫ * fderiv ℝ G (e, 0) (rot90 e, 0) +
          y * fderiv ℝ G (e, 0) (0, 1) := by
        rw [map_add, map_add, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul]
    _ = lamT * ⟪rot90 e, z⟫ + c * y := by
        rw [hLe, hLperp, inner_sub_right (rot90 e) z e, inner_rot90_self e, sub_zero,
          mul_zero, zero_add]
        dsimp [c]
        ring

private lemma norm_pair_sub_le_of_fin2 {e z : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    {y : ℝ} (hnorm : ‖z‖ ^ 2 + y ^ 2 = 1)
    (hφ : |⟪rot90 e, z⟫| ≤ 1 / 4) (hy0 : 0 ≤ y) (hy4 : y ≤ 1 / 4)
    (hψ : 0 ≤ ⟪e, z⟫) :
    ‖(z - e, y)‖ ≤ 2 * (|⟪rot90 e, z⟫| + y) := by
  set φ := ⟪rot90 e, z⟫
  set ψ := ⟪e, z⟫
  have hψ_le : ψ ≤ 1 := by
    have h1 := abs_real_inner_le_norm e z
    have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg y]
    rw [he, one_mul] at h1
    exact (le_abs_self ψ).trans (h1.trans hz1)
  have hψ_sq : ψ ^ 2 + φ ^ 2 + y ^ 2 = 1 := by
    rw [← norm_sq_fin2_unit he z]
    exact hnorm
  have h1_sub_ψ : |ψ - 1| ≤ φ ^ 2 + y ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hψ_le), neg_sub]
    nlinarith
  have hz_e_sq : ‖z - e‖ ^ 2 = (ψ - 1) ^ 2 + φ ^ 2 := by
    rw [norm_sq_fin2_unit he (z - e), inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, he, one_pow, inner_rot90_self, sub_zero]
  have hz_e : ‖z - e‖ ≤ |ψ - 1| + |φ| := by
    have hsq : ‖z - e‖ ^ 2 ≤ (|ψ - 1| + |φ|) ^ 2 := by
      rw [hz_e_sq, add_sq, sq_abs, sq_abs]
      nlinarith [abs_nonneg (ψ - 1), abs_nonneg φ]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hφy_sq : φ ^ 2 + y ^ 2 ≤ (1 / 4) * (|φ| + y) := by
    have hφ2 : φ ^ 2 ≤ (1 / 4) * |φ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg φ]
    have hy2 : y ^ 2 ≤ (1 / 4) * y := by nlinarith
    linarith
  have hz_e2 : ‖z - e‖ ≤ 2 * (|φ| + y) := by linarith [abs_nonneg φ]
  have hy2 : ‖y‖ ≤ 2 * (|φ| + y) := by
    rw [Real.norm_of_nonneg hy0]
    linarith [abs_nonneg φ]
  exact max_le hz_e2 hy2

private lemma frequently_near_of_mapClusterPt_unit {d : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {y : ℝ → ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (hz_norm : Tendsto (fun s ↦ ‖z s‖) atTop (𝓝 1))
    (hy_lim : Tendsto y atTop (𝓝 0))
    (hclust : MapClusterPt e atTop fun s ↦ ‖z s‖⁻¹ • z s) :
    ∀ (B : ℝ) (r : ℝ), 0 < r → ∃ s ≥ B, ‖z s - e‖ < r ∧ y s < r := by
  intro B r hr
  have hr3 : 0 < r / 3 := by positivity
  have hfreq : ∃ᶠ s in atTop, ‖(‖z s‖⁻¹ • z s) - e‖ < r / 3 :=
    (mapClusterPt_iff_frequently.mp hclust) (Metric.ball e (r / 3))
      (Metric.ball_mem_nhds e hr3)
  have hnorm_ev : ∀ᶠ s in atTop, |‖z s‖ - 1| < r / 3 ∧ 1 / 2 ≤ ‖z s‖ := by
    have h1 : ∀ᶠ s in atTop, |‖z s‖ - 1| < r / 3 :=
      (hz_norm.eventually (Metric.ball_mem_nhds (1 : ℝ) hr3)).mono fun _ hs ↦ by
        simpa only [Metric.mem_ball, Real.dist_eq] using hs
    have h2 := hz_norm.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    exact h1.and h2
  have hy_ev : ∀ᶠ s in atTop, y s < r := hy_lim.eventually (gt_mem_nhds hr)
  have hcomb := hfreq.and_eventually ((eventually_ge_atTop B).and (hnorm_ev.and hy_ev))
  obtain ⟨s, hsu, hsB, ⟨hsn, hs_half⟩, hsy⟩ := hcomb.exists
  have hne : ‖z s‖ ≠ 0 := by linarith
  have hz_eq : z s - e = (‖z s‖ - 1) • (‖z s‖⁻¹ • z s) + ((‖z s‖⁻¹ • z s) - e) := by
    rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]
    abel
  have hu_norm : ‖‖z s‖⁻¹ • z s‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]
  have hze : ‖z s - e‖ < r := by
    calc
      ‖z s - e‖ ≤ ‖(‖z s‖ - 1) • (‖z s‖⁻¹ • z s)‖ + ‖(‖z s‖⁻¹ • z s) - e‖ := by
        rw [hz_eq]; exact norm_add_le _ _
      _ = |‖z s‖ - 1| + ‖(‖z s‖⁻¹ • z s) - e‖ := by
        rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
      _ < r / 3 + r / 3 := add_lt_add hsn hsu
      _ < r := by linarith
  exact ⟨s, hsB, hze, hsy⟩

private lemma lyapunov_quad_lower_bound {κ μ c K η φ y G H : ℝ}
    (hκ : 0 < κ) (hK : c ^ 2 / κ < K ^ 2 * μ) (hη : 0 ≤ η)
    (hG : |G - (κ * φ + c * y)| ≤ 2 * η * (|φ| + y)) (hH : |H - μ| ≤ η) :
    min (κ / 2) (K ^ 2 * μ / 2) * (φ ^ 2 + y ^ 2) - 2 * (4 + K ^ 2) * η * (φ ^ 2 + y ^ 2) ≤
      2 * (φ * G + K ^ 2 * y ^ 2 * H) := by
  have hR1 : |φ * (G - (κ * φ + c * y))| ≤ 4 * η * (φ ^ 2 + y ^ 2) := by
    rw [abs_mul]
    have h2 : 2 * (|φ| * y) ≤ φ ^ 2 + y ^ 2 := by
      rw [← sq_abs φ]
      nlinarith [sq_nonneg (|φ| - y)]
    calc
      |φ| * |G - (κ * φ + c * y)| ≤ |φ| * (2 * η * (|φ| + y)) :=
        mul_le_mul_of_nonneg_left hG (abs_nonneg _)
      _ = 2 * η * |φ| ^ 2 + η * (2 * (|φ| * y)) := by ring
      _ = 2 * η * φ ^ 2 + η * (2 * (|φ| * y)) := by rw [sq_abs]
      _ ≤ 2 * η * φ ^ 2 + η * (φ ^ 2 + y ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hη)
      _ ≤ 4 * η * (φ ^ 2 + y ^ 2) := by nlinarith [sq_nonneg y, sq_nonneg φ]
  have hR2 : |K ^ 2 * y ^ 2 * (H - μ)| ≤ K ^ 2 * η * (φ ^ 2 + y ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hle : K ^ 2 * y ^ 2 * |H - μ| ≤ K ^ 2 * y ^ 2 * η :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    nlinarith [sq_nonneg φ, mul_nonneg (sq_nonneg K) hη]
  have hcs : -(κ / 2) * φ ^ 2 - c ^ 2 / (2 * κ) * y ^ 2 ≤ c * φ * y := by
    have hsq : 0 ≤ (κ * φ + c * y) ^ 2 / (2 * κ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (κ * φ + c * y) ^ 2 / (2 * κ) =
        (κ / 2) * φ ^ 2 + c * φ * y + c ^ 2 / (2 * κ) * y ^ 2 := by
      field_simp [hκ.ne']; ring
    linarith
  have hK_half : K ^ 2 * μ / 2 ≤ K ^ 2 * μ - c ^ 2 / (2 * κ) := by
    have : c ^ 2 / (2 * κ) = (c ^ 2 / κ) / 2 := by ring
    linarith
  have hquad : min (κ / 2) (K ^ 2 * μ / 2) * (φ ^ 2 + y ^ 2) ≤
      κ * φ ^ 2 + c * φ * y + K ^ 2 * μ * y ^ 2 := by
    calc
      min (κ / 2) (K ^ 2 * μ / 2) * (φ ^ 2 + y ^ 2)
          ≤ (κ / 2) * φ ^ 2 + (K ^ 2 * μ / 2) * y ^ 2 := by
            nlinarith [min_le_left (κ / 2) (K ^ 2 * μ / 2),
              min_le_right (κ / 2) (K ^ 2 * μ / 2), sq_nonneg φ, sq_nonneg y]
      _ ≤ (κ / 2) * φ ^ 2 + (K ^ 2 * μ - c ^ 2 / (2 * κ)) * y ^ 2 := by
            nlinarith [sq_nonneg y]
      _ ≤ κ * φ ^ 2 + c * φ * y + K ^ 2 * μ * y ^ 2 := by linarith
  have h1 := (abs_le.mp hR1).1
  have h2 := (abs_le.mp hR2).1
  calc
    min (κ / 2) (K ^ 2 * μ / 2) * (φ ^ 2 + y ^ 2) - 2 * (4 + K ^ 2) * η * (φ ^ 2 + y ^ 2)
        = min (κ / 2) (K ^ 2 * μ / 2) * (φ ^ 2 + y ^ 2) -
            2 * (4 * η * (φ ^ 2 + y ^ 2) + K ^ 2 * η * (φ ^ 2 + y ^ 2)) := by ring
    _ ≤ (κ * φ ^ 2 + c * φ * y + K ^ 2 * μ * y ^ 2) +
          2 * (φ * (G - (κ * φ + c * y))) + 2 * (K ^ 2 * y ^ 2 * (H - μ)) := by linarith
    _ = 2 * (φ * G + K ^ 2 * y ^ 2 * H) - (κ * φ ^ 2 + c * φ * y + K ^ 2 * μ * y ^ 2) := by
        ring
    _ ≤ 2 * (φ * G + K ^ 2 * y ^ 2 * H) := by
        have hKμ : 0 < K ^ 2 * μ := lt_of_le_of_lt (div_nonneg (sq_nonneg c) hκ.le) hK
        have hmin : 0 ≤ min (κ / 2) (K ^ 2 * μ / 2) :=
          le_min (half_pos hκ).le (half_pos hKμ).le
        have h0 : 0 ≤ min (κ / 2) (K ^ 2 * μ / 2) * (φ ^ 2 + y ^ 2) :=
          mul_nonneg hmin (add_nonneg (sq_nonneg φ) (sq_nonneg y))
        nlinarith [h0.trans hquad]

private lemma reject_tangential_neg {f : PolyField 2} {n : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {y : ℝ → ℝ}
    (hy_pos : ∀ s > 0, 0 < y s)
    (hnorm : ∀ s > 0, ‖z s‖ ^ 2 + y s ^ 2 = 1)
    (hz_deriv : ∀ s > 0, HasDerivAt z (tangentialField f n (z s, y s)) s)
    (hy_deriv : ∀ s > 0, HasDerivAt y (-y s * ⟪z s, rescaledField f n (z s, y s)⟫) s)
    (hy_lim : Tendsto y atTop (𝓝 0))
    {e : EuclideanSpace ℝ (Fin 2)} (he_norm : ‖e‖ = 1) (hμ : 0 < radialEigenvalue f n e)
    (lamT c : ℝ) (hlam_neg : lamT < 0)
    (hfreq : ∀ (B r : ℝ), 0 < r → ∃ s ≥ B, ‖z s - e‖ < r ∧ y s < r)
    (happrox : ∀ η > 0, ∃ r > 0, ∀ (p : EuclideanSpace ℝ (Fin 2) × ℝ),
      ‖(p.1 - e, p.2)‖ < r →
        |⟪rot90 e, tangentialField f n p⟫ - (lamT * ⟪rot90 e, p.1⟫ + c * p.2)| ≤
          η * ‖(p.1 - e, p.2)‖ ∧
        |-⟪p.1, rescaledField f n p⟫ - radialEigenvalue f n e| ≤ η) :
    False := by
  let G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ⟪rot90 e, tangentialField f n p⟫
  let H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ -⟪p.1, rescaledField f n p⟫
  let φ : ℝ → ℝ := fun s ↦ ⟪rot90 e, z s⟫
  let ψ : ℝ → ℝ := fun s ↦ ⟪e, z s⟫
  have hφ_deriv : ∀ s > 0, HasDerivAt φ (G (z s, y s)) s := fun s hs ↦
    (innerSL ℝ (rot90 e)).hasFDerivAt.comp_hasDerivAt s (hz_deriv s hs)
  have hψ_cont : ∀ s > 0, ContinuousAt ψ s := fun s hs ↦
    ((innerSL ℝ e).continuous.continuousAt).comp (hz_deriv s hs).continuousAt
  set κ := -lamT
  have hκ : 0 < κ := neg_pos.mpr hlam_neg
  set η := min (κ / 20) (radialEigenvalue f n e / 2)
  have hη : 0 < η := lt_min (by positivity) (half_pos hμ)
  obtain ⟨r, hr, hball⟩ := happrox η hη
  set δ := min (1 / 4) (r / 5)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  set ε := min δ (κ * δ / (4 * (|c| + 1)))
  have hε : 0 < ε := lt_min hδ (by positivity)
  obtain ⟨T₀, hT₀⟩ := mem_atTop_sets.mp (hy_lim.eventually (ge_mem_nhds hε))
  obtain ⟨τ₀, hτ₀_ge, hτ₀_z, _⟩ := hfreq (max T₀ 1) (min (δ / 2) (1 / 4)) (by positivity)
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hτ₀_ge)
  have hφτ₀ : |φ τ₀| < δ := by
    have h1 : |φ τ₀| ≤ ‖z τ₀ - e‖ := by
      simpa only [φ, inner_sub_right, inner_rot90_self, sub_zero, norm_rot90, he_norm,
        one_mul] using abs_real_inner_le_norm (rot90 e) (z τ₀ - e)
    linarith [lt_min_iff.mp hτ₀_z]
  have hψτ₀ : 1 / 2 < ψ τ₀ := by
    have h1 : |ψ τ₀ - 1| ≤ ‖z τ₀ - e‖ := by
      simpa only [ψ, inner_sub_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
        one_mul] using abs_real_inner_le_norm e (z τ₀ - e)
    linarith [(abs_le.mp (h1.trans (lt_min_iff.mp hτ₀_z).2.le)).1]
  have hstay : ∀ τ ≥ τ₀, |φ τ| < δ ∧ 1 / 2 < ψ τ := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {τ ∈ Ici τ₀ | δ ≤ |φ τ| ∨ ψ τ ≤ 1 / 2}
    have hS_ne : S.Nonempty := by
      obtain ⟨τ, hτ, hfail⟩ := hnot
      refine ⟨τ, hτ, ?_⟩
      by_cases h1 : δ ≤ |φ τ|
      · exact Or.inl h1
      · exact Or.inr (hfail (not_le.mp h1))
    have hS_cl : IsClosed S := by
      have hcont_φ : ContinuousOn (fun τ ↦ |φ τ|) (Ici τ₀) := fun s hs ↦
        (hφ_deriv s (lt_of_lt_of_le hτ₀_pos hs)).continuousAt.abs.continuousWithinAt
      have hcont_ψ : ContinuousOn ψ (Ici τ₀) := fun s hs ↦
        (hψ_cont s (lt_of_lt_of_le hτ₀_pos hs)).continuousWithinAt
      have hS_eq : S = (Ici τ₀ ∩ (fun τ ↦ |φ τ|) ⁻¹' Ici δ) ∪
          (Ici τ₀ ∩ ψ ⁻¹' Iic (1 / 2)) := by
        ext τ; simp [S]
      rw [hS_eq]
      exact (hcont_φ.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).union
        (hcont_ψ.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    have hS_bdd : BddBelow S := ⟨τ₀, fun t (ht : t ∈ S) ↦ ht.1⟩
    set τ₁ := sInf S
    have hτ₁_mem : τ₁ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hτ₀_not : τ₀ ∉ S := fun h ↦ by rcases h.2 with h1 | h1 <;> linarith
    have hτ₀_lt : τ₀ < τ₁ := lt_of_le_of_ne hτ₁_mem.1 fun h ↦ hτ₀_not (h ▸ hτ₁_mem)
    have hτ₁_pos : 0 < τ₁ := hτ₀_pos.trans hτ₀_lt
    have hIco : ∀ τ ∈ Ico τ₀ τ₁, |φ τ| < δ ∧ 1 / 2 < ψ τ := by
      intro τ hτ
      have hτ_not : τ ∉ S := fun h ↦ not_lt_of_ge (csInf_le hS_bdd h) hτ.2
      by_contra hfail
      exact hτ_not ⟨hτ.1, or_iff_not_imp_left.mpr fun h1 ↦
        not_lt.mp fun h2 ↦ hfail ⟨not_le.mp h1, h2⟩⟩
    have hφτ₁_le : |φ τ₁| ≤ δ := by
      have htend : Tendsto (fun τ ↦ |φ τ|) (𝓝[<] τ₁) (𝓝 |φ τ₁|) :=
        (hφ_deriv τ₁ hτ₁_pos).continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hτ₀_lt] with τ hτ
      exact (hIco τ ⟨hτ.1.le, hτ.2⟩).1.le
    have hyτ₁_le : y τ₁ ≤ ε := hT₀ τ₁ (le_trans (le_max_left _ _) hτ₀_ge |>.trans hτ₁_mem.1)
    have hyτ₁_pos : 0 < y τ₁ := hy_pos τ₁ hτ₁_pos
    have hψτ₁_gt : 1 / 2 < ψ τ₁ := by
      have hψτ₁_ge : 1 / 2 ≤ ψ τ₁ := by
        have htend : Tendsto ψ (𝓝[<] τ₁) (𝓝 (ψ τ₁)) :=
          (hψ_cont τ₁ hτ₁_pos).tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT hτ₀_lt] with τ hτ
        exact (hIco τ ⟨hτ.1.le, hτ.2⟩).2.le
      have hsq : ψ τ₁ ^ 2 + φ τ₁ ^ 2 + y τ₁ ^ 2 = 1 := by
        rw [← norm_sq_fin2_unit he_norm (z τ₁)]
        exact hnorm τ₁ hτ₁_pos
      have hφ2 : φ τ₁ ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (φ τ₁), min_le_left (1 / 4) (r / 5)]
      have hy2 : y τ₁ ^ 2 ≤ (1 / 4) ^ 2 := by
        nlinarith [min_le_left δ (κ * δ / (4 * (|c| + 1))), min_le_left (1 / 4) (r / 5)]
      have hψ2 : 1 / 4 < ψ τ₁ ^ 2 := by linarith
      nlinarith
    have hφτ₁_eq : |φ τ₁| = δ :=
      le_antisymm hφτ₁_le (hτ₁_mem.2.resolve_right (not_le.mpr hψτ₁_gt))
    have hbd_pair : ‖(z τ₁ - e, y τ₁)‖ ≤ 2 * (|φ τ₁| + y τ₁) :=
      norm_pair_sub_le_of_fin2 he_norm (hnorm τ₁ hτ₁_pos)
        (hφτ₁_le.trans (min_le_left _ _)) hyτ₁_pos.le
        (hyτ₁_le.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith)
    have hε_le : ε ≤ δ := min_le_left _ _
    have hδ_le : δ ≤ r / 5 := min_le_right _ _
    have hpair_lt : ‖(z τ₁ - e, y τ₁)‖ < r := by linarith
    obtain ⟨hG_err, _⟩ := hball (z τ₁, y τ₁) hpair_lt
    dsimp only at hG_err
    change |G (z τ₁, y τ₁) - (lamT * φ τ₁ + c * y τ₁)| ≤ η * ‖(z τ₁ - e, y τ₁)‖ at hG_err
    have hg_deriv : HasDerivAt (fun τ ↦ φ τ ^ 2) (2 * φ τ₁ * G (z τ₁, y τ₁)) τ₁ := by
      refine ((hφ_deriv τ₁ hτ₁_pos).pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hderiv_neg : 2 * φ τ₁ * G (z τ₁, y τ₁) < 0 := by
      have hcy : |c * y τ₁| ≤ κ * δ / 4 := by
        rw [abs_mul]
        calc
          |c| * |y τ₁| = |c| * y τ₁ := by rw [abs_of_nonneg hyτ₁_pos.le]
          _ ≤ (|c| + 1) * ε := mul_le_mul (by linarith) hyτ₁_le hyτ₁_pos.le (by positivity)
          _ ≤ (|c| + 1) * (κ * δ / (4 * (|c| + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = κ * δ / 4 := by field_simp
      have hRem : |G (z τ₁, y τ₁) - (lamT * φ τ₁ + c * y τ₁)| ≤ κ * δ / 4 := by
        have h1 : η * ‖(z τ₁ - e, y τ₁)‖ ≤ (κ / 20) * (4 * δ) := by
          have hnorm4 : ‖(z τ₁ - e, y τ₁)‖ ≤ 4 * δ := by linarith
          exact mul_le_mul (min_le_left _ _) hnorm4 (norm_nonneg _) (by positivity)
        have h_fifth : (κ / 20) * (4 * δ) = (1 / 5) * (κ * δ) := by ring
        have hkd0 : 0 < κ * δ := mul_pos hκ hδ
        linarith
      have hφ2 : φ τ₁ ^ 2 = δ ^ 2 := by rw [← sq_abs, hφτ₁_eq]
      have hterm1 : φ τ₁ * (lamT * φ τ₁) = -κ * δ ^ 2 := by
        calc
          φ τ₁ * (lamT * φ τ₁) = lamT * φ τ₁ ^ 2 := by ring
          _ = -κ * δ ^ 2 := by rw [hφ2]; simp [κ]
      have hterm2 : |φ τ₁ * (c * y τ₁)| ≤ κ * δ ^ 2 / 4 := by
        rw [abs_mul, hφτ₁_eq]; nlinarith
      have hterm3 : |φ τ₁ * (G (z τ₁, y τ₁) - (lamT * φ τ₁ + c * y τ₁))| ≤ κ * δ ^ 2 / 4 := by
        rw [abs_mul, hφτ₁_eq]; nlinarith
      have hprod : φ τ₁ * G (z τ₁, y τ₁) = φ τ₁ * (lamT * φ τ₁) + φ τ₁ * (c * y τ₁) +
          φ τ₁ * (G (z τ₁, y τ₁) - (lamT * φ τ₁ + c * y τ₁)) := by ring
      have h2a := (abs_le.mp hterm2).2
      have h3a := (abs_le.mp hterm3).2
      have hkd : 0 < κ * δ ^ 2 := mul_pos hκ (sq_pos_of_pos hδ)
      linarith
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono τ₁ fun τ hτ ↦ hτ.ne : 𝓝[<] τ₁ ≤ 𝓝[≠] τ₁)
    have hev_neg : ∀ᶠ τ in 𝓝[<] τ₁, slope (fun t ↦ φ t ^ 2) τ₁ τ < 0 :=
      hslope.eventually (gt_mem_nhds hderiv_neg)
    obtain ⟨τ, hτ_neg, hτIoo⟩ := (hev_neg.and (Ioo_mem_nhdsLT hτ₀_lt)).exists
    have hslope_pos : 0 ≤ slope (fun t ↦ φ t ^ 2) τ₁ τ := by
      rw [slope_def_field]
      have hnum : φ τ ^ 2 - φ τ₁ ^ 2 < 0 := by
        have hφ_lt := (hIco τ ⟨hτIoo.1.le, hτIoo.2⟩).1
        rw [← sq_abs (φ τ), ← sq_abs (φ τ₁), hφτ₁_eq]
        nlinarith [abs_nonneg (φ τ)]
      have hden : τ - τ₁ < 0 := sub_neg.mpr hτIoo.2
      exact (div_pos_of_neg_of_neg hnum hden).le
    linarith
  have hy_mono : MonotoneOn y (Ici τ₀) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici τ₀)
    · exact fun τ hτ ↦ (hy_deriv τ (hτ₀_pos.trans_le hτ)).continuousAt.continuousWithinAt
    · intro τ hτ
      have hτ' : τ₀ < τ := by simpa only [interior_Ici, Set.mem_Ioi] using hτ
      exact (hy_deriv τ (hτ₀_pos.trans hτ')).hasDerivWithinAt
    · intro τ hτ
      have hτ' : τ₀ ≤ τ := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hτ)
      have hτ_pos : 0 < τ := hτ₀_pos.trans_le hτ'
      have hstayτ := hstay τ hτ'
      have hyτ_le : y τ ≤ ε := hT₀ τ (le_trans (le_max_left _ _) hτ₀_ge |>.trans hτ')
      have hbd_pair : ‖(z τ - e, y τ)‖ ≤ 2 * (|φ τ| + y τ) :=
        norm_pair_sub_le_of_fin2 he_norm (hnorm τ hτ_pos)
          (hstayτ.1.le.trans (min_le_left _ _)) (hy_pos τ hτ_pos).le
          (hyτ_le.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith [hstayτ.2])
      have hε_le : ε ≤ δ := min_le_left _ _
      have hδ_le : δ ≤ r / 5 := min_le_right _ _
      have hpair_lt : ‖(z τ - e, y τ)‖ < r := by linarith
      have hH_ge : radialEigenvalue f n e / 2 ≤ H (z τ, y τ) := by
        have h1 := (abs_le.mp (hball (z τ, y τ) hpair_lt).2).1
        have h2 : η ≤ radialEigenvalue f n e / 2 := min_le_right _ _
        linarith
      have hH_eq : -y τ * ⟪z τ, rescaledField f n (z τ, y τ)⟫ = y τ * H (z τ, y τ) := by
        simp only [H]; ring
      rw [hH_eq]
      exact mul_nonneg (hy_pos τ hτ_pos).le (by linarith)
  have hyτ₀_pos : 0 < y τ₀ := hy_pos τ₀ hτ₀_pos
  obtain ⟨T₁, hT₁⟩ := mem_atTop_sets.mp (hy_lim.eventually (gt_mem_nhds (half_pos hyτ₀_pos)))
  have hle := hy_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_left τ₀ T₁)) (le_max_left τ₀ T₁)
  have hlt : y (max τ₀ T₁) < y τ₀ / 2 := hT₁ (max τ₀ T₁) (le_max_right τ₀ T₁)
  linarith

private lemma bounds_of_lyapunov_sublevel {φ y K r δ₀ : ℝ} (hr : 0 < r) (hK : 1 ≤ K) (hy : 0 < y)
    (hδ₀ : δ₀ = min (1 / 16 : ℝ) ((r / 5) ^ 2)) (hW : φ ^ 2 + K ^ 2 * y ^ 2 ≤ δ₀) :
    |φ| ≤ 1 / 4 ∧ y ≤ 1 / 4 ∧ |φ| ≤ r / 5 ∧ y ≤ r / 5 := by
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hKy : 0 ≤ K ^ 2 * y ^ 2 := mul_nonneg (sq_nonneg K) (sq_nonneg y)
  have hφ2 : φ ^ 2 ≤ δ₀ := by linarith
  have hy2 : y ^ 2 ≤ δ₀ := by
    have : y ^ 2 ≤ K ^ 2 * y ^ 2 := le_mul_of_one_le_left (sq_nonneg y) hK2
    linarith [sq_nonneg φ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    exact hφ2.trans (hδ₀ ▸ min_le_left _ _ |>.trans (by norm_num))
  · rw [← sq_le_sq₀ hy.le (by norm_num)]
    exact hy2.trans (hδ₀ ▸ min_le_left _ _ |>.trans (by norm_num))
  · rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    exact hφ2.trans (hδ₀ ▸ min_le_right _ _)
  · rw [← sq_le_sq₀ hy.le (by positivity)]
    exact hy2.trans (hδ₀ ▸ min_le_right _ _)

private lemma half_lt_of_sphere_lyapunov {ψ φ y K δ₀ : ℝ} (hK : 1 ≤ K) (hψ : 1 / 2 ≤ ψ)
    (hsq : ψ ^ 2 + φ ^ 2 + y ^ 2 = 1) (hW : φ ^ 2 + K ^ 2 * y ^ 2 ≤ δ₀)
    (hδ : δ₀ ≤ 1 / 16) : 1 / 2 < ψ := by
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hKy : 0 ≤ K ^ 2 * y ^ 2 := mul_nonneg (sq_nonneg K) (sq_nonneg y)
  have hφ2 : φ ^ 2 ≤ 1 / 16 := by linarith
  have hy2 : y ^ 2 ≤ 1 / 16 := by
    have : y ^ 2 ≤ K ^ 2 * y ^ 2 := le_mul_of_one_le_left (sq_nonneg y) hK2
    linarith [sq_nonneg φ]
  have hψ2 : 1 / 4 < ψ ^ 2 := by linarith
  nlinarith

private lemma reject_tangential_pos {f : PolyField 2} {n : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {y : ℝ → ℝ}
    (hy_pos : ∀ s > 0, 0 < y s)
    (hnorm : ∀ s > 0, ‖z s‖ ^ 2 + y s ^ 2 = 1)
    (hz_deriv : ∀ s > 0, HasDerivAt z (tangentialField f n (z s, y s)) s)
    (hy_deriv : ∀ s > 0, HasDerivAt y (-y s * ⟪z s, rescaledField f n (z s, y s)⟫) s)
    {e : EuclideanSpace ℝ (Fin 2)} (he_norm : ‖e‖ = 1) (hμ : 0 < radialEigenvalue f n e)
    (lamT c : ℝ) (hlam_pos : 0 < lamT)
    (hfreq : ∀ (B r : ℝ), 0 < r → ∃ s ≥ B, ‖z s - e‖ < r ∧ y s < r)
    (happrox : ∀ η > 0, ∃ r > 0, ∀ (p : EuclideanSpace ℝ (Fin 2) × ℝ),
      ‖(p.1 - e, p.2)‖ < r →
        |⟪rot90 e, tangentialField f n p⟫ - (lamT * ⟪rot90 e, p.1⟫ + c * p.2)| ≤
          η * ‖(p.1 - e, p.2)‖ ∧
        |-⟪p.1, rescaledField f n p⟫ - radialEigenvalue f n e| ≤ η) :
    False := by
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ⟪rot90 e, tangentialField f n p⟫
  set H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ -⟪p.1, rescaledField f n p⟫
  set φ : ℝ → ℝ := fun s ↦ ⟪rot90 e, z s⟫
  set ψ : ℝ → ℝ := fun s ↦ ⟪e, z s⟫
  have hφ_deriv : ∀ s > 0, HasDerivAt φ (G (z s, y s)) s := fun s hs ↦
    (innerSL ℝ (rot90 e)).hasFDerivAt.comp_hasDerivAt s (hz_deriv s hs)
  have hψ_cont : ∀ s > 0, ContinuousAt ψ s := fun s hs ↦
    ((innerSL ℝ e).continuous.continuousAt).comp (hz_deriv s hs).continuousAt
  set κ := lamT
  set μ := radialEigenvalue f n e
  set K := |c| / √(κ * μ) + 1
  have hK_ge : 1 ≤ K := by linarith [div_nonneg (abs_nonneg c) (Real.sqrt_nonneg (κ * μ))]
  have hK_sq : c ^ 2 / κ < K ^ 2 * μ := by
    have hκμ : 0 < κ * μ := mul_pos hlam_pos hμ
    have hsqrt_pos : 0 < √(κ * μ) := Real.sqrt_pos.mpr hκμ
    have hK_gt : |c| / √(κ * μ) < K := lt_add_one _
    have hsq : (|c| / √(κ * μ)) ^ 2 < K ^ 2 := by
      nlinarith [div_nonneg (abs_nonneg c) hsqrt_pos.le]
    rw [div_pow, sq_abs, Real.sq_sqrt hκμ.le] at hsq
    have hmul := mul_lt_mul_of_pos_right hsq hμ
    have heq : c ^ 2 / (κ * μ) * μ = c ^ 2 / κ := by field_simp [hlam_pos.ne', hμ.ne']
    rwa [heq] at hmul
  set α := min (κ / 2) (K ^ 2 * μ / 2)
  have hα : 0 < α := lt_min (half_pos hlam_pos) (by positivity)
  set η := α / (2 * (4 + K ^ 2))
  have hη : 0 < η := by positivity
  obtain ⟨r, hr, hball⟩ := happrox η hη
  set δ₀ := min (1 / 16 : ℝ) ((r / 5) ^ 2)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  set W : ℝ → ℝ := fun τ ↦ φ τ ^ 2 + K ^ 2 * y τ ^ 2
  have hW_deriv : ∀ τ > 0, HasDerivAt W
      (2 * (φ τ * G (z τ, y τ) + K ^ 2 * y τ ^ 2 * H (z τ, y τ))) τ := by
    intro τ hτ
    have h1 := (hφ_deriv τ hτ).pow 2
    have h2 := ((hy_deriv τ hτ).pow 2).const_mul (K ^ 2)
    refine (h1.add h2).congr_deriv ?_
    simp only [H, Nat.cast_ofNat]
    ring
  have hW_cont : ∀ τ > 0, ContinuousAt W τ := fun τ hτ ↦ (hW_deriv τ hτ).continuousAt
  have hW_pos_deriv : ∀ τ > 0, W τ ≤ δ₀ → 1 / 2 ≤ ψ τ →
      0 ≤ 2 * (φ τ * G (z τ, y τ) + K ^ 2 * y τ ^ 2 * H (z τ, y τ)) := by
    intro τ hτ hW_le hψ_ge
    have hyτ_pos : 0 < y τ := hy_pos τ hτ
    obtain ⟨hφ_abs4, hy_4, hφ_absr, hy_r⟩ :=
      bounds_of_lyapunov_sublevel hr hK_ge hyτ_pos rfl hW_le
    have hbd := norm_pair_sub_le_of_fin2 he_norm (hnorm τ hτ) hφ_abs4 hyτ_pos.le hy_4
      (by linarith)
    change ‖(z τ - e, y τ)‖ ≤ 2 * (|φ τ| + y τ) at hbd
    have hpair_lt : ‖(z τ - e, y τ)‖ < r := by linarith
    obtain ⟨hG_err, hH_err⟩ := hball (z τ, y τ) hpair_lt
    dsimp only at hG_err hH_err
    change |G (z τ, y τ) - (κ * φ τ + c * y τ)| ≤ η * ‖(z τ - e, y τ)‖ at hG_err
    have hR1 : |G (z τ, y τ) - (κ * φ τ + c * y τ)| ≤ 2 * η * (|φ τ| + y τ) :=
      hG_err.trans ((mul_le_mul_of_nonneg_left hbd hη.le).trans_eq (by ring))
    have hlow := lyapunov_quad_lower_bound hlam_pos hK_sq hη.le hR1 hH_err
    have hη_eq : 2 * (4 + K ^ 2) * η = α := by
      simp only [η]
      have hpos : 4 + K ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
    change α * (φ τ ^ 2 + y τ ^ 2) - 2 * (4 + K ^ 2) * η * (φ τ ^ 2 + y τ ^ 2) ≤
      2 * (φ τ * G (z τ, y τ) + K ^ 2 * y τ ^ 2 * H (z τ, y τ)) at hlow
    rw [hη_eq, sub_self] at hlow
    exact hlow
  have hW_small : ∀ (B : ℝ) (ε' : ℝ), 0 < B → 0 < ε' → ∃ τ ≥ B, W τ < ε' ∧ 3 / 4 < ψ τ := by
    intro B ε' hB hε'
    set m := min (√(ε' / (2 * (1 + K ^ 2)))) (1 / 4)
    have hm : 0 < m := lt_min (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
    obtain ⟨τ, hτB, hzτ, hyτ⟩ := hfreq B m hm
    have hyτ_pos : 0 < y τ := hy_pos τ (hB.trans_le hτB)
    refine ⟨τ, hτB, ?_, ?_⟩
    · have hφ_lt : |φ τ| < m := by
        have h1 : |φ τ| ≤ ‖z τ - e‖ := by
          simpa only [φ, inner_sub_right, inner_rot90_self, sub_zero, norm_rot90, he_norm,
            one_mul] using abs_real_inner_le_norm (rot90 e) (z τ - e)
        exact h1.trans_lt hzτ
      have hm2 : m ^ 2 ≤ ε' / (2 * (1 + K ^ 2)) := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ ε' / (2 * (1 + K ^ 2)))]
        have hsq_nonneg : -√(ε' / (2 * (1 + K ^ 2))) ≤ m :=
          (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans hm.le
        exact sq_le_sq' hsq_nonneg (min_le_left _ _)
      have hφ2 : φ τ ^ 2 < ε' / 2 := by
        have hlt : φ τ ^ 2 < m ^ 2 := by
          rw [← sq_abs]
          exact sq_lt_sq' (by linarith [abs_nonneg (φ τ)]) hφ_lt
        have hdiv : ε' / (2 * (1 + K ^ 2)) ≤ ε' / 2 :=
          div_le_div_of_nonneg_left hε'.le zero_lt_two (by nlinarith)
        linarith
      have hKy2 : K ^ 2 * y τ ^ 2 < ε' / 2 := by
        have hlt : y τ ^ 2 < m ^ 2 := sq_lt_sq' (by linarith [hyτ_pos]) hyτ
        have hK_lt : K ^ 2 * y τ ^ 2 < K ^ 2 * (ε' / (2 * (1 + K ^ 2))) :=
          mul_lt_mul_of_pos_left (hlt.trans_le hm2) (by positivity)
        have hbd : K ^ 2 * (ε' / (2 * (1 + K ^ 2))) ≤ ε' / 2 := by
          have hden : 1 + K ^ 2 ≠ 0 := by positivity
          have heq : K ^ 2 * (ε' / (2 * (1 + K ^ 2))) = (K ^ 2 / (1 + K ^ 2)) * (ε' / 2) := by
            field_simp [hden]
          rw [heq]
          have hfrac : K ^ 2 / (1 + K ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          nlinarith
        linarith
      linarith
    · have h1 : |ψ τ - 1| ≤ ‖z τ - e‖ := by
        simpa only [ψ, inner_sub_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
          one_mul] using abs_real_inner_le_norm e (z τ - e)
      have h1_low := (abs_lt.mp (h1.trans_lt hzτ)).1
      have hm_le : m ≤ 1 / 4 := min_le_right _ _
      linarith
  obtain ⟨τ₁, hτ₁_ge, _, _⟩ := hW_small 1 (δ₀ / 2) zero_lt_one (half_pos hδ₀)
  have hτ₁_pos : 0 < τ₁ := lt_of_lt_of_le zero_lt_one hτ₁_ge
  have hexit : ∃ T ≥ τ₁, δ₀ ≤ W T ∨ ψ T ≤ 1 / 2 := by
    by_contra hstay
    push Not at hstay
    have hW_mono : MonotoneOn W (Ici τ₁) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici τ₁)
      · exact fun τ hτ ↦ (hW_cont τ (hτ₁_pos.trans_le hτ)).continuousWithinAt
      · intro τ hτ
        have hτ' : τ₁ < τ := by simpa only [interior_Ici, Set.mem_Ioi] using hτ
        exact (hW_deriv τ (hτ₁_pos.trans hτ')).hasDerivWithinAt
      · intro τ hτ
        have hτ' : τ ≥ τ₁ := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hτ)
        have hτ_pos : 0 < τ := hτ₁_pos.trans_le hτ'
        exact hW_pos_deriv τ hτ_pos (hstay τ hτ').1.le (hstay τ hτ').2.le
    have hWτ₁_pos : 0 < W τ₁ := by
      have hy := sq_pos_of_pos (hy_pos τ₁ hτ₁_pos)
      positivity
    obtain ⟨τ, hτ_ge, hW_lt, _⟩ := hW_small τ₁ (W τ₁) hτ₁_pos hWτ₁_pos
    have hle := hW_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hτ_ge) hτ_ge
    linarith
  obtain ⟨T, hT_ge, hT_exit⟩ := hexit
  have hT_pos : 0 < T := hτ₁_pos.trans_le hT_ge
  obtain ⟨τ₂, hτ₂_ge, hWτ₂, hψτ₂⟩ := hW_small (T + 1) (δ₀ / 2) (by linarith) (half_pos hδ₀)
  have hT_lt : T < τ₂ := by linarith
  let S : Set ℝ := {t ∈ Icc T τ₂ | δ₀ ≤ W t ∨ ψ t ≤ 1 / 2}
  have hS_ne : S.Nonempty := ⟨T, ⟨le_rfl, hT_lt.le⟩, hT_exit⟩
  have hS_cl : IsClosed S := by
    have hcont_W : ContinuousOn W (Icc T τ₂) := fun t ht ↦
      (hW_cont t (hT_pos.trans_le ht.1)).continuousWithinAt
    have hcont_ψ : ContinuousOn ψ (Icc T τ₂) := fun t ht ↦
      (hψ_cont t (hT_pos.trans_le ht.1)).continuousWithinAt
    have hS_eq : S = (Icc T τ₂ ∩ W ⁻¹' Ici δ₀) ∪ (Icc T τ₂ ∩ ψ ⁻¹' Iic (1 / 2)) := by
      ext t; simp [S]
    rw [hS_eq]
    exact (hcont_W.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      (hcont_ψ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hS_bdd : BddAbove S := ⟨τ₂, fun t (ht : t ∈ S) ↦ ht.1.2⟩
  set s := sSup S
  have hs_mem : s ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have hτ₂_not : τ₂ ∉ S := fun h ↦ by rcases h.2 with h1 | h1 <;> linarith
  have hs_lt : s < τ₂ := lt_of_le_of_ne hs_mem.1.2 fun h ↦ hτ₂_not (h ▸ hs_mem)
  have hs_pos : 0 < s := hT_pos.trans_le hs_mem.1.1
  have hIoc : ∀ t ∈ Ioc s τ₂, W t < δ₀ ∧ 1 / 2 < ψ t := by
    intro t ht
    have ht_not : t ∉ S := fun h ↦ not_lt_of_ge (le_csSup hS_bdd h) ht.1
    have ht_Icc : t ∈ Icc T τ₂ := ⟨hs_mem.1.1.trans ht.1.le, ht.2⟩
    by_contra hfail
    exact ht_not ⟨ht_Icc, or_iff_not_imp_left.mpr fun h1 ↦
      not_lt.mp fun h2 ↦ hfail ⟨not_le.mp h1, h2⟩⟩
  have hWs_le : W s ≤ δ₀ := by
    have htend : Tendsto W (𝓝[>] s) (𝓝 (W s)) :=
      (hW_cont s hs_pos).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioc_mem_nhdsGT hs_lt] with t ht
    exact (hIoc t ht).1.le
  have hψs_gt : 1 / 2 < ψ s := by
    have hψs_ge : 1 / 2 ≤ ψ s := by
      have htend : Tendsto ψ (𝓝[>] s) (𝓝 (ψ s)) :=
        (hψ_cont s hs_pos).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioc_mem_nhdsGT hs_lt] with t ht
      exact (hIoc t ht).2.le
    have hsq : ψ s ^ 2 + φ s ^ 2 + y s ^ 2 = 1 := by
      rw [← norm_sq_fin2_unit he_norm (z s)]
      exact hnorm s hs_pos
    exact half_lt_of_sphere_lyapunov hK_ge hψs_ge hsq hWs_le (min_le_left _ _)
  have hWs_eq : W s = δ₀ :=
    le_antisymm hWs_le (hs_mem.2.resolve_right (not_le.mpr hψs_gt))
  have hW_mono : MonotoneOn W (Icc s τ₂) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s τ₂)
    · exact fun t ht ↦ (hW_cont t (hs_pos.trans_le ht.1)).continuousWithinAt
    · intro t ht
      have htIoo : t ∈ Ioo s τ₂ := by simpa only [interior_Icc, Set.mem_Ioo] using ht
      exact (hW_deriv t (hs_pos.trans htIoo.1)).hasDerivWithinAt
    · intro t ht
      have htIoo : t ∈ Ioo s τ₂ := by simpa only [interior_Icc, Set.mem_Ioo] using ht
      have ht_pos : 0 < t := hs_pos.trans htIoo.1
      have hIoc_t := hIoc t ⟨htIoo.1, htIoo.2.le⟩
      exact hW_pos_deriv t ht_pos hIoc_t.1.le hIoc_t.2.le
  have hle := hW_mono (left_mem_Icc.mpr hs_lt.le) (right_mem_Icc.mpr hs_lt.le) hs_lt.le
  linarith

/-- In dimension `d = 2`, a hyperbolic equilibrium `e` at infinity with `radialEigenvalue f n e > 0`
cannot be a cluster point of `‖z τ‖⁻¹ • z τ` along any compactified trajectory with `y(τ) → 0`. -/
theorem not_mapClusterPt_of_isHyperbolicAtInf_pos {f : PolyField 2} {n : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {y : ℝ → ℝ}
    (hy_pos : ∀ s > 0, 0 < y s)
    (hnorm : ∀ s > 0, ‖z s‖ ^ 2 + y s ^ 2 = 1)
    (hz_deriv : ∀ s > 0, HasDerivAt z (tangentialField f n (z s, y s)) s)
    (hy_deriv : ∀ s > 0, HasDerivAt y (-y s * ⟪z s, rescaledField f n (z s, y s)⟫) s)
    (hy_lim : Tendsto y atTop (𝓝 0))
    (hz_norm_lim : Tendsto (fun s ↦ ‖z s‖) atTop (𝓝 1))
    {e : EuclideanSpace ℝ (Fin 2)} (hhyp : IsHyperbolicAtInf f n e)
    (hμ : 0 < radialEigenvalue f n e) :
    ¬ MapClusterPt e atTop fun s ↦ ‖z s‖⁻¹ • z s := by
  intro hclust
  have he : IsEquilibriumAtInf f n e := ((isHyperbolicAtInf_iff f n e).mp hhyp).1
  have he_norm : ‖e‖ = 1 := ((isEquilibriumAtInf_iff f n e).mp he).1
  let G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ⟪rot90 e, tangentialField f n p⟫
  let H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ -⟪p.1, rescaledField f n p⟫
  let lamT : ℝ := ⟪rot90 e, fderiv ℝ (infTangentialField f n) e (rot90 e)⟫
  let c : ℝ := fderiv ℝ G (e, 0) (0, 1)
  have hlamT_ne : lamT ≠ 0 := tangentialEigenvalue_ne_zero hhyp
  obtain ⟨hG_fd, hG0, hG_lin⟩ := fderiv_rot90_tangentialField he
  change HasFDerivAt G (fderiv ℝ G (e, 0)) (e, 0) at hG_fd
  change G (e, 0) = 0 at hG0
  change ∀ z y, fderiv ℝ G (e, 0) (z - e, y) = lamT * ⟪rot90 e, z⟫ + c * y at hG_lin
  have hH_cont : ContinuousAt H (e, 0) :=
    (continuous_fst.inner (contDiff_rescaledField f n (k := 0)).continuous).neg.continuousAt
  have hH0 : H (e, 0) = radialEigenvalue f n e := by
    simp only [H, rescaledField_zero_right, radialEigenvalue_apply]
  have hfreq := frequently_near_of_mapClusterPt_unit hz_norm_lim hy_lim hclust
  have happrox : ∀ η > 0, ∃ r > 0, ∀ (p : EuclideanSpace ℝ (Fin 2) × ℝ),
      ‖(p.1 - e, p.2)‖ < r →
        |G p - (lamT * ⟪rot90 e, p.1⟫ + c * p.2)| ≤ η * ‖(p.1 - e, p.2)‖ ∧
        |H p - radialEigenvalue f n e| ≤ η := by
    intro η hη
    have hlo : ∀ᶠ p in 𝓝 (e, (0 : ℝ)),
        ‖G p - G (e, 0) - fderiv ℝ G (e, 0) (p - (e, 0))‖ ≤ η * ‖p - (e, 0)‖ :=
      hG_fd.isLittleO.bound hη
    have hHc : ∀ᶠ p in 𝓝 (e, (0 : ℝ)), |H p - H (e, 0)| ≤ η :=
      (hH_cont.eventually (Metric.closedBall_mem_nhds (H (e, 0)) hη)).mono fun p hp ↦
        by simpa only [Metric.mem_closedBall, Real.dist_eq] using hp
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (hlo.and hHc)
    refine ⟨r, hr, fun p hp ↦ ?_⟩
    have hdist : dist p (e, (0 : ℝ)) = ‖(p.1 - e, p.2)‖ := by
      rw [Prod.dist_eq, Prod.norm_def, dist_eq_norm, dist_eq_norm, sub_zero]
    have hp_mem : p ∈ Metric.ball (e, (0 : ℝ)) r := by rwa [Metric.mem_ball, hdist]
    obtain ⟨h1, h2⟩ := hr_ball hp_mem
    have hsub : p - (e, (0 : ℝ)) = (p.1 - e, p.2) := Prod.ext rfl (sub_zero p.2)
    rw [hG0, sub_zero, hsub, hG_lin p.1 p.2, Real.norm_eq_abs] at h1
    rw [hH0] at h2
    exact ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hlamT_ne with hlam_neg | hlam_pos
  · exact reject_tangential_neg hy_pos hnorm hz_deriv hy_deriv hy_lim he_norm hμ lamT c
      hlam_neg hfreq happrox
  · exact reject_tangential_pos hy_pos hnorm hz_deriv hy_deriv he_norm hμ lamT c
      hlam_pos hfreq happrox

end Papers.arxiv_2607_14269
