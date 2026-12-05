module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2609_00336/README.md. -/

public import Papers.arxiv_2609_00336.Defs
public import Papers.arxiv_2609_00336.TaylorModel

import PaperLib.Geometry.Manifold.PoincareHopf.DiskIndex
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local Perturbation Analysis of Critical Points of Collinear Potentials

Local radial retraction, sphere homotopy, and Poincaré–Hopf degree argument at any critical point
`z₀ ∈ collinearDomain x` of the collinear point-charge potential `collinearPotential q x p`:

Combines `Homogeneous.lean`, `Harmonic.lean`, and `TaylorModel.lean` with radial retraction,
`PoincareHopf.circleDegree_eq_sum_vectorFieldIndex`, and
`PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt` to show that every sufficiently small
perturbation `q'` of the charges whose critical points in a small closed ball `B` around `z₀` are
nondegenerate has finitely many critical points in `B`, all saddles, of cardinality
`vanishingOrder U z₀ - 1`.

## Main declarations

- `Papers.arxiv_2609_00336.exists_radius_bound_localPerturbation`,
  `Papers.arxiv_2609_00336.exists_closedBall_localPerturbation`: local isolation and
  nondegenerate perturbation count (`k - 1` saddles) around a critical point.

## Source correspondence

Corresponds to `line_restriction.tex`, Section 2:
`Papers.arxiv_2609_00336.exists_radius_bound_localPerturbation`,
`Papers.arxiv_2609_00336.exists_closedBall_localPerturbation`.

## Formalization Notes

None. -/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00336

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Manifold Matrix

/-! ### 1. Radial retraction, degree count, and local perturbation theorem -/

section LocalPerturbation

private def radialRetract (w : ℂ) : ℂ :=
  if ‖w‖ ≤ 1 then w else (‖w‖⁻¹ : ℝ) • w

private lemma radialRetract_eq_self {w : ℂ} (hw : ‖w‖ ≤ 1) : radialRetract w = w := by
  simp [radialRetract, hw]

private lemma radialRetract_mem_closedBall (w : ℂ) : radialRetract w ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  dsimp only [radialRetract]
  split_ifs with h
  · exact h
  · have hw : 0 < ‖w‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hw.ne']

private lemma radialRetract_mem_sphere {w : ℂ} (hw : 1 ≤ ‖w‖) :
    radialRetract w ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  dsimp only [radialRetract]
  split_ifs with h
  · exact le_antisymm h hw
  · have hw0 : 0 < ‖w‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hw0.ne']

private lemma continuous_radialRetract : Continuous radialRetract := by
  have hcl1 : IsClosed {w : ℂ | ‖w‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have hcl2 : IsClosed {w : ℂ | 1 ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
  have hcont2 : ContinuousOn (fun w : ℂ ↦ (‖w‖⁻¹ : ℝ) • w) {w : ℂ | 1 ≤ ‖w‖} :=
    (continuous_norm.continuousOn.inv₀ fun w hw ↦ by
      have h1 : 1 ≤ ‖w‖ := hw; linarith).smul continuousOn_id
  rw [← continuousOn_univ, ← show {w : ℂ | ‖w‖ ≤ 1} ∪ {w : ℂ | 1 ≤ ‖w‖} = univ by
    ext w; simp [le_total]]
  refine ContinuousOn.union_of_isClosed
    (continuousOn_id.congr fun w hw ↦ by
      have hle : ‖w‖ ≤ 1 := hw
      simp [radialRetract, hle])
    (hcont2.congr fun w hw ↦ ?_) hcl1 hcl2
  have h1 : 1 ≤ ‖w‖ := hw
  by_cases hle : ‖w‖ ≤ 1
  · have heq : ‖w‖ = 1 := le_antisymm hle h1
    simp [radialRetract, heq]
  · simp [radialRetract, hle]

private lemma radialRetract_eventuallyEq_id {w : ℂ} (hw : ‖w‖ < 1) :
    radialRetract =ᶠ[𝓝 w] id :=
  Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)) fun _ hz ↦
    radialRetract_eq_self (mem_ball_zero_iff.mp hz).le

private lemma det_conj_complexEquivPlane
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ((complexEquivPlane.symm.toContinuousLinearMap ∘L A) ∘L
      (r • complexEquivPlane.toContinuousLinearMap)).det = r ^ 2 * A.det := by
  let E := complexEquivPlane.toLinearEquiv
  have hlin : (((complexEquivPlane.symm.toContinuousLinearMap ∘L A) ∘L
      (r • complexEquivPlane.toContinuousLinearMap)).toLinearMap) =
      r • ((E.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) ∘ₗ A.toLinearMap ∘ₗ
        (E.symm.symm : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    ext v; simp [E]
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_smul, Complex.finrank_real_complex,
    LinearMap.det_conj A.toLinearMap E.symm]

private lemma exists_radius_bound_taylor {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
      mvPolyGrad (taylorHomogPoly (collinearPotential q x p) z₀) y ≠ 0) :
    let U := collinearPotential q x p
    let k := vanishingOrder U z₀
    let P := taylorHomogPoly U z₀
    let Pfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ MvPolynomial.eval ![w 0, w 1] P
    ∃ r₀ > 0, ∃ c₀ > 0,
      (∀ y : EuclideanSpace ℝ (Fin 2), c₀ * ‖y‖ ^ (k - 1) ≤ ‖mvPolyGrad P y‖) ∧
      ∀ r, 0 < r → r ≤ r₀ →
        Metric.closedBall z₀ r ⊆ collinearDomain x ∧
        (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          ‖fderiv ℝ U (z₀ + y) - fderiv ℝ Pfun y‖ ≤ (c₀ / 2) * ‖y‖ ^ (k - 1)) ∧
        (∀ z ∈ Metric.closedBall z₀ r, fderiv ℝ U z = 0 → z = z₀) := by
  intro U k P Pfun
  have hk2 : 2 ≤ k := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  have hP_hom : P.IsHomogeneous k := isHomogeneous_taylorHomogPoly U z₀
  have hs_ne : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨pt2 1 0, mem_sphere_zero_iff_norm.mpr (by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_pt2_sq]; norm_num)⟩
  obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMinOn
      hs_ne (continuous_norm.comp (continuous_mvPolyGrad P)).continuousOn
  set c₀ := ‖mvPolyGrad P y_min‖
  have hc₀ : 0 < c₀ := norm_pos_iff.mpr (hgrad y_min (fun h0 ↦ by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hy_min_mem; norm_num at hy_min_mem))
  have hP_lb : ∀ y : EuclideanSpace ℝ (Fin 2), c₀ * ‖y‖ ^ (k - 1) ≤ ‖mvPolyGrad P y‖ := fun y ↦ by
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero, zero_pow (by omega), mul_zero]; exact norm_nonneg _
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hu : ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hny.le),
          inv_mul_cancel₀ hny.ne']
      conv_rhs => rw [show y = ‖y‖ • (‖y‖⁻¹ • y) by
        rw [smul_smul, mul_inv_cancel₀ hny.ne', one_smul],
        mvPolyGrad_smul_vec_of_isHomogeneous hP_hom]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hny.le _), mul_comm]
      exact mul_le_mul_of_nonneg_left (hy_min hu) (pow_nonneg hny.le _)
  obtain ⟨R₁, hR₁, hdom_R₁⟩ := Metric.mem_nhds_iff.mp ((isOpen_collinearDomain x).mem_nhds hz₀)
  obtain ⟨C₁, hC₁⟩ := (fderiv_taylor_remainder_isBigO hm hx hq hp hz₀).bound
  obtain ⟨R₂, hR₂, hball_R₂⟩ := Metric.eventually_nhds_iff.mp
    ((taylor_remainder_eq_nhds (q := q) (x := x) (p := p) hz₀).and hC₁)
  set C₁' := max C₁ 1
  have hC₁' : 0 < C₁' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set r₀ := min (R₁ / 2) (min (R₂ / 2) (c₀ / (2 * C₁')))
  refine ⟨r₀, lt_min (half_pos hR₁) (lt_min (half_pos hR₂) (div_pos hc₀ (by positivity))),
    c₀, hc₀, hP_lb, fun r hr_pos hr_le ↦ ?_⟩
  have hdom_r : Metric.closedBall z₀ r ⊆ collinearDomain x := fun z hz ↦
    hdom_R₁ (lt_of_le_of_lt (mem_closedBall.mp hz)
      (lt_of_le_of_lt hr_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₁))))
  have hrem_r : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      ‖fderiv ℝ U (z₀ + y) - fderiv ℝ Pfun y‖ ≤ (c₀ / 2) * ‖y‖ ^ (k - 1) := fun y hy ↦ by
    have hny : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
    have hyR₂ : dist y 0 < R₂ := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hny (lt_of_le_of_lt hr_le
        (lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₂))))
    obtain ⟨⟨_, hfd1, _⟩, hbd⟩ := hball_R₂ hyR₂
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) _)] at hbd
    have hbd' : ‖fderiv ℝ (fun w ↦ U (z₀ + w) - U z₀ - Pfun w) y‖ ≤ C₁ * ‖y‖ ^ k := hbd
    have hny_bd : ‖y‖ ≤ c₀ / (2 * C₁') :=
      hny.trans (hr_le.trans (le_trans (min_le_right _ _) (min_le_right _ _)))
    calc ‖fderiv ℝ U (z₀ + y) - fderiv ℝ Pfun y‖
        = ‖fderiv ℝ (fun w ↦ U (z₀ + w) - U z₀ - Pfun w) y‖ := by rw [hfd1]
      _ ≤ C₁' * ‖y‖ ^ k := hbd'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ = (C₁' * ‖y‖) * ‖y‖ ^ (k - 1) := by
          nth_rw 1 [show k = (k - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm]
          rw [pow_succ]; ring
      _ ≤ (C₁' * (c₀ / (2 * C₁'))) * ‖y‖ ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hny_bd hC₁'.le) (by positivity)
      _ = (c₀ / 2) * ‖y‖ ^ (k - 1) := by field_simp [hC₁'.ne']
  refine ⟨hdom_r, hrem_r, fun z hz hfz ↦ ?_⟩
  have hrem_z :=
    hrem_r (z - z₀) (by rwa [mem_closedBall_zero_iff, ← dist_eq_norm, ← mem_closedBall])
  rw [add_sub_cancel, hfz, zero_sub, norm_neg] at hrem_z
  have hP_norm : ‖mvPolyGrad P (z - z₀)‖ = ‖fderiv ℝ Pfun (z - z₀)‖ := by
    rw [← gradient_eval_mvPoly_plane, complexEquivPlane.symm.norm_map,
      TauCeti.norm_gradient_eq_norm_fderiv]
  have hlb_z := hP_lb (z - z₀)
  rw [hP_norm] at hlb_z
  have hzero : ‖z - z₀‖ ^ (k - 1) = 0 := by
    by_contra hne
    have hpos : 0 < ‖z - z₀‖ ^ (k - 1) :=
      lt_of_le_of_ne (pow_nonneg (norm_nonneg _) _) (Ne.symm hne)
    linarith [hlb_z.trans hrem_z, mul_lt_mul_of_pos_right (half_lt_self hc₀) hpos]
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hzero))

private lemma charge_perturbation_fderiv_lip {m : ℕ} {q x : Fin m → ℝ} {p : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_dom : K ⊆ collinearDomain x) :
    ∃ B > 0, ∀ z ∈ K, ∀ q' : Fin m → ℝ,
      ‖fderiv ℝ (collinearPotential q' x p) z - fderiv ℝ (collinearPotential q x p) z‖ ≤
        B * ‖q' - q‖ := by
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ∑ j : Fin m, ‖fderiv ℝ (collinearPotential (Pi.single j 1) x p) z‖) K :=
    continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.norm fun z hz ↦
      ((analyticOnNhd_collinearPotential (Pi.single j 1) x p z
        (hK_dom hz)).fderiv.continuousAt).continuousWithinAt
  obtain ⟨z_max, _, hz_max⟩ := hK.exists_isMaxOn hK_ne hcont
  set B := ∑ j : Fin m, ‖fderiv ℝ (collinearPotential (Pi.single j 1) x p) z_max‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨B + 1, by linarith, fun z hz q' ↦ ?_⟩
  have hlin (q'' : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin 2)) (hw : w ∈ collinearDomain x) :
      fderiv ℝ (collinearPotential q'' x p) w = collinearPotentialFDerivLM x p w q'' := by
    ext v; rw [(hasFDerivAt_collinearPotential q'' x p hw).fderiv, collinearPotentialFDerivLM_apply]
  rw [hlin q' z (hK_dom hz), hlin q z (hK_dom hz), ← map_sub]
  have hsum_q : q' - q = ∑ j : Fin m, (q' j - q j) • Pi.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  calc ‖collinearPotentialFDerivLM x p z (q' - q)‖
      = ‖∑ j : Fin m, (q' j - q j) • collinearPotentialFDerivLM x p z (Pi.single j 1)‖ := by
        rw [hsum_q, map_sum]; simp_rw [map_smul]
    _ ≤ ∑ j : Fin m, ‖(q' j - q j) • collinearPotentialFDerivLM x p z (Pi.single j 1)‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin m, |q' j - q j| *
          ‖fderiv ℝ (collinearPotential (Pi.single j 1) x p) z‖ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, hlin (Pi.single j 1) z (hK_dom hz)]
    _ ≤ ∑ j : Fin m, ‖q' - q‖ *
          ‖fderiv ℝ (collinearPotential (Pi.single j 1) x p) z‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm (q' - q) j) (norm_nonneg _)
    _ ≤ ‖q' - q‖ * B := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hz_max hz) (norm_nonneg _)
    _ ≤ (B + 1) * ‖q' - q‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma homotopic_mvPolyUnitGrad_of_sphere_bound {k : ℕ}
    {P : MvPolynomial (Fin 2) ℝ} (hP_hom : P.IsHomogeneous k)
    (hP_grad : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → mvPolyGrad P y ≠ 0)
    {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hP_lb : ∀ y : EuclideanSpace ℝ (Fin 2), c₀ * ‖y‖ ^ (k - 1) ≤ ‖mvPolyGrad P y‖)
    {g_raw : ℂ → ℂ} (hg_cont : ContinuousOn g_raw (closedBall (0 : ℂ) 1))
    (hdiff : ∀ w : Circle, ‖g_raw w - mvPolyGrad P (r • complexEquivPlane (w : ℂ))‖ <
      (3 / 4 : ℝ) * c₀ * r ^ (k - 1)) :
    (∀ w ∈ sphere (0 : ℂ) 1, g_raw w ≠ 0) ∧
      ∃ u : C(Circle, Circle),
        (∀ w : Circle, (u w : ℂ) = (‖g_raw w‖⁻¹ : ℝ) • g_raw w) ∧
        (mvPolyUnitGrad P hP_grad).Homotopic u := by
  have hsphere : ∀ w ∈ sphere (0 : ℂ) 1, g_raw w ≠ 0 := fun w hw ↦ by
    let wC : Circle := ⟨w, hw⟩
    have hlb := hP_lb (r • complexEquivPlane (wC : ℂ))
    have hy_norm : ‖r • complexEquivPlane (wC : ℂ)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, complexEquivPlane.norm_map, Circle.norm_coe,
        mul_one]
    rw [hy_norm] at hlb
    have htri := norm_sub_norm_le (mvPolyGrad P (r • complexEquivPlane (wC : ℂ))) (g_raw wC)
    rw [norm_sub_rev] at htri
    have hpos : (1 / 4 : ℝ) * c₀ * r ^ (k - 1) < ‖g_raw wC‖ := by linarith [hdiff wC]
    exact norm_pos_iff.mp (lt_trans (by positivity) hpos)
  have hg_circ : Continuous (fun w : Circle ↦ g_raw w) :=
    hg_cont.comp_continuous continuous_subtype_val fun w ↦
      mem_closedBall_zero_iff.mpr (Circle.norm_coe w).le
  let u : C(Circle, Circle) :=
    { toFun w := ⟨(‖g_raw w‖⁻¹ : ℝ) • g_raw w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hsphere w w.2))])⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_norm.comp hg_circ).inv₀ fun w ↦
          norm_ne_zero_iff.mpr (hsphere w w.2)).smul hg_circ) _ }
  refine ⟨hsphere, u, fun _ ↦ rfl, ?_⟩
  let Hvec : unitInterval × Circle → ℂ := fun q ↦
    (1 - (q.1 : ℝ)) • mvPolyGrad P (r • complexEquivPlane (q.2 : ℂ)) + (q.1 : ℝ) • g_raw q.2
  have hH_ne : ∀ q : unitInterval × Circle, Hvec q ≠ 0 := fun ⟨t, w⟩ ↦ by
    have hlb := hP_lb (r • complexEquivPlane (w : ℂ))
    have hy_norm : ‖r • complexEquivPlane (w : ℂ)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, complexEquivPlane.norm_map, Circle.norm_coe,
        mul_one]
    rw [hy_norm] at hlb
    have hrew : Hvec (t, w) = mvPolyGrad P (r • complexEquivPlane (w : ℂ)) +
        (t : ℝ) • (g_raw w - mvPolyGrad P (r • complexEquivPlane (w : ℂ))) := by
      simp only [Hvec, Complex.real_smul]; push_cast; ring
    have htri := norm_sub_norm_le (mvPolyGrad P (r • complexEquivPlane (w : ℂ)))
      (-((t : ℝ) • (g_raw w - mvPolyGrad P (r • complexEquivPlane (w : ℂ)))))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg t.2.1] at htri
    have ht_bd : (t : ℝ) * ‖g_raw w - mvPolyGrad P (r • complexEquivPlane (w : ℂ))‖ ≤
        1 * ((3 / 4 : ℝ) * c₀ * r ^ (k - 1)) :=
      mul_le_mul t.2.2 (hdiff w).le (norm_nonneg _) zero_le_one
    have hpos : (1 / 4 : ℝ) * c₀ * r ^ (k - 1) ≤ ‖Hvec (t, w)‖ := by rw [hrew]; linarith
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hpos)
  have hP_circ : Continuous (fun w : Circle ↦ mvPolyGrad P (r • complexEquivPlane (w : ℂ))) :=
    (continuous_mvPolyGrad P).comp (by fun_prop)
  have hH_cont : Continuous Hvec :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hP_circ.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hg_circ.comp continuous_snd))
  have hzero_eq (w : Circle) :
      ((‖Hvec (0, w)‖⁻¹ : ℝ) • Hvec (0, w)) = (mvPolyUnitGrad P hP_grad w : ℂ) := by
    have h0 : Hvec (0, w) = mvPolyGrad P (r • complexEquivPlane (w : ℂ)) := by simp [Hvec]
    have heq_vec : complexEquivPlane (w : ℂ) = !₂[(w : ℂ).re, (w : ℂ).im] := rfl
    have hgrad_smul : mvPolyGrad P (r • complexEquivPlane (w : ℂ)) =
        ((r ^ (k - 1) : ℝ) : ℂ) * mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im] := by
      rw [heq_vec, mvPolyGrad_smul_vec_of_isHomogeneous hP_hom]
    have hrk : 0 < r ^ (k - 1) := pow_pos hr _
    rw [h0, hgrad_smul, coe_mvPolyUnitGrad_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrk.le, Complex.real_smul, div_eq_inv_mul]
    push_cast
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by exact_mod_cast hrk.ne')]
  refine ⟨{
    toFun := fun q ↦ ⟨(‖Hvec q‖⁻¹ : ℝ) • Hvec q, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hH_ne q))])⟩
    continuous_toFun := Continuous.subtype_mk
      (((continuous_norm.comp hH_cont).inv₀ fun q ↦
        norm_ne_zero_iff.mpr (hH_ne q)).smul hH_cont) _
    map_zero_left := fun w ↦ Circle.ext (hzero_eq w)
    map_one_left := fun w ↦ Circle.ext (by simp [Hvec, u]; rfl) }⟩

private lemma count_zeros_on_ball_of_circleDegree {g_raw : ℂ → ℂ}
    (hg_raw : ContinuousOn g_raw (closedBall (0 : ℂ) 1))
    (hsphere : ∀ w ∈ sphere (0 : ℂ) 1, g_raw w ≠ 0)
    (u : C(Circle, Circle)) (hu : ∀ w : Circle, (u w : ℂ) = (‖g_raw w‖⁻¹ : ℝ) • g_raw w)
    {k : ℕ} (hk2 : 2 ≤ k) (hdeg : u.circleDegree = 1 - (k : ℤ))
    {Z : Finset ℂ} (hZ_mem : ∀ w, w ∈ Z ↔ w ∈ closedBall (0 : ℂ) 1 ∧ g_raw w = 0)
    (hZ_idx : ∀ w ∈ Z,
      PaperLib.PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((g_raw (radialRetract z) : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (PaperLib.PoincareHopf.continuous_totalSpaceMk_model
          (hg_raw.comp_continuous continuous_radialRetract radialRetract_mem_closedBall))
        w = -1) :
    Z.card = k - 1 := by
  let g : ℂ → ℂ := fun z ↦ g_raw (radialRetract z)
  have hg : Continuous g :=
    hg_raw.comp_continuous continuous_radialRetract radialRetract_mem_closedBall
  have hZball : ∀ w ∈ Z, ‖w‖ < 1 := fun w hw ↦ by
    obtain ⟨hw_le, hgw⟩ := (hZ_mem w).mp hw
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw_le)
      fun h1 ↦ hsphere w (mem_sphere_zero_iff_norm.mpr h1) hgw
  have hZ_g : ∀ w, w ∈ Z ↔ g w = 0 := fun w ↦ by
    by_cases hw : ‖w‖ < 1
    · rw [hZ_mem, and_iff_right (mem_closedBall_zero_iff.mpr hw.le)]
      simp only [g, radialRetract_eq_self hw.le]
    · exact ⟨fun h ↦ absurd (hZball w h) hw, fun h ↦ absurd h
        (hsphere (radialRetract w) (radialRetract_mem_sphere (not_lt.mp hw)))⟩
  have hu' : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w := fun w ↦ by
    have hgw : g w = g_raw w := by simp [g, radialRetract_eq_self (Circle.norm_coe w).le]
    rw [hgw, hu w]
  have hsum := PaperLib.PoincareHopf.circleDegree_eq_sum_vectorFieldIndex hg hZ_g hZball u hu'
  rw [hdeg, Finset.sum_congr rfl fun w hw ↦ hZ_idx w hw, Finset.sum_const, nsmul_eq_mul] at hsum
  omega

/-- **Radius-uniform local perturbation theorem:**
At any critical point `z₀ ∈ collinearDomain x` of `U = collinearPotential q x p`, there exists
`r₀ > 0` such that for every radius `0 < r ≤ r₀`, `closedBall z₀ r ⊆ collinearDomain x`, `z₀` is
the unique critical point of `U` in `closedBall z₀ r`, and there exists `η > 0` such that every
perturbation `q'` with `‖q' - q‖ < η` having only nondegenerate critical points on `closedBall z₀ r`
has finitely many critical points in `closedBall z₀ r`, all saddles, of cardinality
`vanishingOrder U z₀ - 1`. -/
theorem exists_radius_bound_localPerturbation {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      Metric.closedBall z₀ r ⊆ collinearDomain x ∧
      (∀ z ∈ Metric.closedBall z₀ r, fderiv ℝ (collinearPotential q x p) z = 0 → z = z₀) ∧
      ∃ η > 0, ∀ q' : Fin m → ℝ, ‖q' - q‖ < η →
        TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x p)
          (Metric.closedBall z₀ r) →
        ({z ∈ Metric.closedBall z₀ r | fderiv ℝ (collinearPotential q' x p) z = 0}.Finite ∧
         (∀ z ∈ Metric.closedBall z₀ r, fderiv ℝ (collinearPotential q' x p) z = 0 →
           IsSaddlePoint (collinearPotential q' x p) z) ∧
         Set.ncard {z ∈ Metric.closedBall z₀ r | fderiv ℝ (collinearPotential q' x p) z = 0} =
           vanishingOrder (collinearPotential q x p) z₀ - 1) := by
  set U := collinearPotential q x p
  set k := vanishingOrder U z₀
  set P := taylorHomogPoly U z₀
  let Pfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ MvPolynomial.eval ![w 0, w 1] P
  have hk2 : 2 ≤ k := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  have hP_hom : P.IsHomogeneous k := isHomogeneous_taylorHomogPoly U z₀
  obtain ⟨hP_grad, hP_deg⟩ :=
    taylorHomogPoly_mvPolyGrad_ne_zero_and_circleDegree hm hx hq hp hz₀ hcrit
  obtain ⟨r₀, hr₀, c₀, hc₀, hP_lb, hr_prop⟩ :=
    exists_radius_bound_taylor hm hx hq hp hz₀ hcrit hP_grad
  refine ⟨r₀, hr₀, fun r hr_pos hr_le ↦ ?_⟩
  obtain ⟨hdom_r, hrem_r, huniq_r⟩ := hr_prop r hr_pos hr_le
  obtain ⟨B, hB, hLip⟩ := charge_perturbation_fderiv_lip (q := q) (p := p)
    (isCompact_closedBall z₀ r) ⟨z₀, mem_closedBall_self hr_pos.le⟩ hdom_r
  refine ⟨hdom_r, huniq_r, ((c₀ / 4) * r ^ (k - 1)) / B, by positivity, fun q' hq' hnd ↦ ?_⟩
  set U' := collinearPotential q' x p
  let φ : ℂ → EuclideanSpace ℝ (Fin 2) := fun w ↦ z₀ + r • complexEquivPlane w
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_inj : Function.Injective φ := fun w₁ w₂ hw ↦
    complexEquivPlane.injective
      (smul_right_injective (M := EuclideanSpace ℝ (Fin 2)) hr_pos.ne' (add_left_cancel hw))
  have hφ_mem : ∀ w ∈ closedBall (0 : ℂ) 1, φ w ∈ closedBall z₀ r := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
      complexEquivPlane.norm_map]
    exact mul_le_of_le_one_right hr_pos.le (mem_closedBall_zero_iff.mp hw)
  have hU'_cont : ContinuousOn (fderiv ℝ U') (closedBall z₀ r) := fun z hz ↦
    ((contDiffAt_collinearPotential q' x p 2 (hdom_r hz)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hS_fin : {z ∈ closedBall z₀ r | fderiv ℝ U' z = 0}.Finite :=
    hnd.finite_setOfPred_fderiv_eq_zero (isCompact_closedBall z₀ r) hU'_cont
  refine ⟨hS_fin, fun z hz hfz ↦
      collinearPotential_isSaddlePoint_of_isNondegenerateCriticalPoint hp (hdom_r hz)
        (TauCeti.hasNondegenerateCriticalPointsOn_iff.mp hnd hz hfz), ?_⟩
  let g_raw : ℂ → ℂ := fun w ↦ complexEquivPlane.symm (gradient U' (φ w))
  have hg_raw_cont : ContinuousOn g_raw (closedBall (0 : ℂ) 1) :=
    complexEquivPlane.symm.continuous.comp_continuousOn fun w hw ↦
      ((contDiffAt_collinearPotential q' x p 2 (hdom_r (hφ_mem w hw))).gradient_right
        (m := 1) le_rfl).continuousAt.comp_continuousWithinAt hφ_cont.continuousWithinAt
  have hdiff_sphere : ∀ w : Circle,
      ‖g_raw w - mvPolyGrad P (r • complexEquivPlane (w : ℂ))‖ < (3 / 4 : ℝ) * c₀ * r ^ (k - 1) :=
    fun w ↦ by
      have hw_norm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
      have hy_mem : r • complexEquivPlane (w : ℂ) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le,
          complexEquivPlane.norm_map, hw_norm, mul_one]
      have hy_norm : ‖r • complexEquivPlane (w : ℂ)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, complexEquivPlane.norm_map, hw_norm, mul_one]
      have h1 : ‖gradient U' (φ w) - gradient U (φ w)‖ < (c₀ / 4) * r ^ (k - 1) := by
        rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub]
        calc ‖fderiv ℝ U' (φ w) - fderiv ℝ U (φ w)‖
            ≤ B * ‖q' - q‖ := hLip (φ w) (hφ_mem w (mem_closedBall_zero_iff.mpr hw_norm.le)) q'
          _ < (c₀ / 4) * r ^ (k - 1) := by
              calc B * ‖q' - q‖ < B * (((c₀ / 4) * r ^ (k - 1)) / B) :=
                    mul_lt_mul_of_pos_left hq' hB
                _ = (c₀ / 4) * r ^ (k - 1) := mul_div_cancel₀ _ hB.ne'
      have h2 : ‖gradient U (φ w) - gradient Pfun (r • complexEquivPlane (w : ℂ))‖ ≤
          (c₀ / 2) * r ^ (k - 1) := by
        simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
        have hrem := hrem_r (r • complexEquivPlane (w : ℂ)) hy_mem
        rw [hy_norm] at hrem
        exact hrem
      rw [← gradient_eval_mvPoly_plane P (r • complexEquivPlane (w : ℂ)), ← map_sub,
        complexEquivPlane.symm.norm_map]
      linarith [norm_sub_le_norm_sub_add_norm_sub (gradient U' (φ w)) (gradient U (φ w))
        (gradient Pfun (r • complexEquivPlane (w : ℂ)))]
  obtain ⟨hg_raw_sphere, u', hu', hu'_hom⟩ := homotopic_mvPolyUnitGrad_of_sphere_bound hP_hom
    hP_grad hc₀ hr_pos hP_lb hg_raw_cont hdiff_sphere
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z ∈ closedBall z₀ r | fderiv ℝ U' z = 0}
  let Z : Finset ℂ := (hS_fin.preimage hφ_inj.injOn).toFinset
  have hg_raw_zero (w : ℂ) : g_raw w = 0 ↔ fderiv ℝ U' (φ w) = 0 := by
    rw [← TauCeti.gradient_eq_zero_iff]
    exact complexEquivPlane.symm.map_eq_zero_iff
  have hZ_mem : ∀ w, w ∈ Z ↔ w ∈ closedBall (0 : ℂ) 1 ∧ g_raw w = 0 := fun w ↦ by
    simp only [Z, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, hg_raw_zero]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hφ_mem w h1, h2⟩⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
      complexEquivPlane.norm_map] at h1
    exact mem_closedBall_zero_iff.mpr (le_of_mul_le_mul_left (by linarith) hr_pos)
  have hZ_card : Z.card = k - 1 := by
    refine count_zeros_on_ball_of_circleDegree hg_raw_cont hg_raw_sphere u' hu' hk2
      ((ContinuousMap.circleDegree_eq_of_homotopic hu'_hom).symm.trans hP_deg) hZ_mem fun w hw ↦ ?_
    obtain ⟨hw_le, hgw⟩ := (hZ_mem w).mp hw
    have hw_ball : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw_le)
      fun h1 ↦ hg_raw_sphere w (mem_sphere_zero_iff_norm.mpr h1) hgw
    have hnd_z := TauCeti.hasNondegenerateCriticalPointsOn_iff.mp hnd (hφ_mem w hw_le)
      ((hg_raw_zero w).mp hgw)
    let g : ℂ → ℂ := fun z ↦ g_raw (radialRetract z)
    have hφ_fderiv : HasFDerivAt φ (r • complexEquivPlane.toContinuousLinearMap) w := by
      have h1 : HasFDerivAt (fun z : ℂ ↦ z₀ + r • complexEquivPlane.toContinuousLinearMap z)
          (r • complexEquivPlane.toContinuousLinearMap) w :=
        (complexEquivPlane.toContinuousLinearMap.hasFDerivAt (x := w).const_smul r).const_add z₀
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl)
    have hU'_grad_fderiv : HasFDerivAt (gradient U') (fderiv ℝ (gradient U') (φ w)) (φ w) :=
      ((hnd_z.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    let L : ℂ →L[ℝ] ℂ :=
      (complexEquivPlane.symm.toContinuousLinearMap ∘L fderiv ℝ (gradient U') (φ w)) ∘L
        (r • complexEquivPlane.toContinuousLinearMap)
    have hg_fderiv : HasFDerivAt g L w :=
      ((complexEquivPlane.symm.toContinuousLinearMap.hasFDerivAt.comp (φ w) hU'_grad_fderiv).comp
        w hφ_fderiv).congr_of_eventuallyEq
        ((radialRetract_eventuallyEq_id hw_ball).mono fun z hz ↦ by
          dsimp only [g]; rw [hz]; rfl)
    have hdet_eq : L.det = r ^ 2 * (fderiv ℝ (gradient U') (φ w)).det :=
      det_conj_complexEquivPlane _ r
    have hL_det_ne : L.det ≠ 0 := by
      rw [hdet_eq]
      exact mul_ne_zero (pow_ne_zero 2 hr_pos.ne')
        (det_fderiv_gradient_collinearPotential_neg hp (hdom_r (hφ_mem w hw_le)) hnd_z).ne
    have hL_sign : SignType.sign L.det = -1 := by
      rw [hdet_eq, sign_mul, sign_pos (pow_pos hr_pos 2), one_mul]
      exact sign_det_fderiv_gradient_collinearPotential hp (hdom_r (hφ_mem w hw_le)) hnd_z
    rw [PaperLib.PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt Complex.finrank_real_complex
      (PaperLib.PoincareHopf.continuous_totalSpaceMk_model
        (hg_raw_cont.comp_continuous continuous_radialRetract radialRetract_mem_closedBall))
      (by simpa [g, radialRetract_eq_self hw_ball.le] using hgw) hg_fderiv hL_det_ne, hL_sign]
    simp
  have himg : φ '' (Z : Set ℂ) = S := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' := (hZ_mem w).mp hw
      exact ⟨hφ_mem w hw'.1, (hg_raw_zero w).mp hw'.2⟩
    · intro ⟨hz_ball, hfz⟩
      have hφ_inv : φ ((r⁻¹ : ℝ) • complexEquivPlane.symm (z - z₀)) = z := by
        simp only [φ, map_smul, complexEquivPlane.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
      refine ⟨(r⁻¹ : ℝ) • complexEquivPlane.symm (z - z₀), (hZ_mem _).mpr ⟨?_, ?_⟩, hφ_inv⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          complexEquivPlane.symm.norm_map, ← dist_eq_norm]
        exact (inv_mul_le_one₀ hr_pos).mpr (mem_closedBall.mp hz_ball)
      · rw [hg_raw_zero, hφ_inv]; exact hfz
  change S.ncard = k - 1
  rw [← himg, Set.ncard_image_of_injective (Z : Set ℂ) hφ_inj, Set.ncard_coe_finset, hZ_card]

/-- At any critical point `z₀ ∈ collinearDomain x` of `U = collinearPotential q x p`, the
vanishing order satisfies `2 ≤ vanishingOrder U z₀` and there exists a closed ball
`closedBall z₀ r ⊆ collinearDomain x` isolating `z₀` such that every sufficiently small
perturbation `q'` whose critical points in `closedBall z₀ r` are nondegenerate has finitely many
critical points in `closedBall z₀ r`, all saddles, of cardinality `vanishingOrder U z₀ - 1` (hence
at least `1`, and at least `2` when `Matrix.hessianMatrix U z₀ = 0`). -/
theorem exists_closedBall_localPerturbation {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (hcrit : fderiv ℝ (collinearPotential q x p) z₀ = 0) :
    2 ≤ vanishingOrder (collinearPotential q x p) z₀ ∧
    ∃ r > 0,
      Metric.closedBall z₀ r ⊆ collinearDomain x ∧
      (∀ z ∈ Metric.closedBall z₀ r, fderiv ℝ (collinearPotential q x p) z = 0 → z = z₀) ∧
      ∃ η > 0, ∀ q' : Fin m → ℝ, ‖q' - q‖ < η →
        TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x p)
          (Metric.closedBall z₀ r) →
        ({z ∈ Metric.closedBall z₀ r | fderiv ℝ (collinearPotential q' x p) z = 0}.Finite ∧
         (∀ z ∈ Metric.closedBall z₀ r, fderiv ℝ (collinearPotential q' x p) z = 0 →
           IsSaddlePoint (collinearPotential q' x p) z) ∧
         Set.ncard {z ∈ Metric.closedBall z₀ r | fderiv ℝ (collinearPotential q' x p) z = 0} =
           vanishingOrder (collinearPotential q x p) z₀ - 1 ∧
         1 ≤ Set.ncard {z ∈ Metric.closedBall z₀ r | fderiv ℝ (collinearPotential q' x p) z = 0} ∧
         (Matrix.hessianMatrix (collinearPotential q x p) z₀ = 0 →
           2 ≤ Set.ncard {z ∈ Metric.closedBall z₀ r |
             fderiv ℝ (collinearPotential q' x p) z = 0})) := by
  have hk2 := two_le_vanishingOrder_collinearPotential hm hx hq hp hz₀ hcrit
  obtain ⟨r₀, hr₀, hball⟩ := exists_radius_bound_localPerturbation hm hx hq hp hz₀ hcrit
  obtain ⟨hdom, hiso, η, hη, hpert⟩ := hball r₀ hr₀ le_rfl
  refine ⟨hk2, r₀, hr₀, hdom, hiso, η, hη, fun q' hq' hnd ↦ ?_⟩
  obtain ⟨hfin, hsad, hcard⟩ := hpert q' hq' hnd
  refine ⟨hfin, hsad, hcard, by omega, fun hhess ↦ ?_⟩
  have hk3 := three_le_vanishingOrder_of_hessian_eq_zero hm hx hq hp hz₀ hcrit hhess
  omega

end LocalPerturbation

end Papers.arxiv_2609_00336

end
