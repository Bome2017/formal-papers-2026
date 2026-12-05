module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_12165.Defs
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2610_12165.DirectionalDerivatives
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Convergence

/-!
# Infinite-Slope Result: Linear Bounds and Theorem A(1) (Section 3)

Formalization of the linear-bound estimates and contradiction proofs of Theorem A part
`\label{item_thmA1}` from Section 3 of Xin Nie, *(In)finiteness of slopes
for Monge-Ampère equations at flat boundary pieces* (arXiv:2610.12165):

1. **Two-sided linear bounds (`\label{eqn_proofpropd02}` and Section 3.2, eq. (970))**:
   `exists_linear_bounds_d0` at a boundary point and `exists_transverse_linear_bounds` near a flat
   boundary piece for a negative convex function with finite boundary slope.
2. **Theorem A(1) (`\label{thm_A}` `\label{item_thmA1}`)**: both the general flat-piece theorem
   `theorem_A_part1` for all `0 ≤ d < n` and the explicit `d = 0` boundary-point theorem
   `theorem_A_part1_d0` (Section 3.1), covering all three Monge–Ampère subsolution conditions
   (`M dist(·, L)^α`, `M dist(·, frontier Ω)^α`, and `u < 0` with `M (-u)^α`) when `α ≤ 2d - n`.

## Main declarations

* `Papers.arxiv_2610_12165.exists_linear_bounds_d0`,
  `Papers.arxiv_2610_12165.exists_transverse_linear_bounds`:
  two-sided linear bounds `-C₁ ‖z‖ ≤ u(y, z) ≤ -C₂ ‖z‖` under finite boundary slope and `u < 0`.
* `Papers.arxiv_2610_12165.theorem_A_part1`,
  `Papers.arxiv_2610_12165.theorem_A_part1_d0`:
  infiniteness of boundary slopes for `α ≤ 2d - n` (`\label{thm_A}` part `\label{item_thmA1}`).

## Source correspondence

* `Infiniteness_of_slopes.tex` (`arXiv:2610.12165`),
  Section 1 (`\label{thm_A}` part `\label{item_thmA1}`, lines 322–339) and Section 3
  (`\label{sec_infinite}`: proof of Theorem A(1) for `d = 0`, lines 838–880; proof of Theorem A(1)
  for general `d`, lines 937–973).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12165

open MeasureTheory Measure Set Filter Metric Module Bornology TauCeti
open scoped Topology ENNReal InnerProductSpace

private abbrev ProdSpace (d m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))

private abbrev toProdSpace {d m : ℕ} :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] ProdSpace d m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))).symm

/-! ### Linear Bounds and Theorem A(1) for `d = 0` and General `0 ≤ d < n` -/

section TheoremAPart1

/-- **Two-sided transverse linear bounds near a flat boundary piece (Section 3.2, eq. (970)).** -/
theorem exists_transverse_linear_bounds {d m : ℕ} (hm : 0 < m)
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    {u : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω))
    (hΓ₀ : IsProperConvexCone Γ₀)
    (hUo : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    (hfr : ∀ y ∈ U, WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω)
    {ε₀ : ℝ}
    (hsub : ∃ _ : 0 < ε₀, ∀ y ∈ U, ∀ z ∈ Γ₀, 0 < ‖z‖ → ‖z‖ < ε₀ → WithLp.toLp 2 (y, z) ∈ Ω)
    (hu_zero : ∀ y ∈ U, u (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m)))) = 0)
    (hslope : HasFiniteSlope Ω u 0)
    (hu_neg : ∀ p ∈ Ω, u p < 0) :
    ∃ (U₀ : Set (EuclideanSpace ℝ (Fin d))) (C₁ C₂ ε : ℝ),
      IsOpen U₀ ∧ Convex ℝ U₀ ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ U₀ ∧ U₀ ⊆ U ∧
      0 < C₂ ∧ C₂ < C₁ ∧ 0 < ε ∧ ε ≤ ε₀ ∧
      ∀ y ∈ U₀, ∀ z ∈ (Γ₀ ∩ Metric.ball 0 ε) \ {0},
        WithLp.toLp 2 (y, z) ∈ Ω ∧
        -C₁ * ‖z‖ ≤ u (WithLp.toLp 2 (y, z)) ∧ u (WithLp.toLp 2 (y, z)) ≤ -C₂ * ‖z‖ := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_of_pos hm
  obtain ⟨hε₀, hsub₀⟩ := hsub
  have hΓ₀c : IsConvexCone Γ₀ := (isProperConvexCone_iff.1 hΓ₀).1
  have hu_cl : ConvexOn ℝ (closure Ω) u := hu_conv.closure_of_continuousOn hu_cont
  obtain ⟨a, _, ha_snd_cl⟩ :=
    fst_eq_zero_of_mem_relSubdiff_zero hu_cont hUo h0U hfr hu_zero hslope
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds h0U)
  let r_U : ℝ := R / 2; have hr_U : 0 < r_U := half_pos hR_pos
  have hclU : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r_U ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
  obtain ⟨ξ, c₀, η, S, _, hc₀_pos, _, hη_pos, hη_lt, hS_comp, hS_ne, _, hS_sub, _,
    hc₀_bound, hξ_pos, hS_mem⟩ := exists_scaled_hyperplane_crossSection hΓ₀ hε₀
  have hKsec_sub :
      toProdSpace '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r_U ×ˢ S) ⊆ Ω := by
    rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
    obtain ⟨⟨hwΓ, hwb⟩, hw0⟩ := hS_sub hw
    exact hsub₀ y (hclU hy) w hwΓ (norm_pos_iff.2 hw0) (by simpa [dist_zero_right] using hwb)
  obtain ⟨p_max, hp_max_mem, hp_max⟩ :=
    (((isCompact_closedBall 0 r_U).prod hS_comp).image toProdSpace.continuous).exists_isMaxOn
      (((Metric.nonempty_closedBall.2 hr_U.le).prod hS_ne).image _)
      (hu_cont.mono (hKsec_sub.trans subset_closure))
  let m₀ : ℝ := -u p_max; have hm₀_pos : 0 < m₀ := neg_pos.2 (hu_neg p_max (hKsec_sub hp_max_mem))
  let C₂ : ℝ := (m₀ / η) * c₀; let C₁ : ℝ := max (‖a.snd‖ + 1) (C₂ + 1)
  refine ⟨Metric.ball 0 r_U, C₁, C₂, η, Metric.isOpen_ball, convex_ball 0 r_U,
    Metric.mem_ball_self hr_U, Metric.ball_subset_closedBall.trans hclU,
    by positivity, lt_of_lt_of_le (lt_add_one C₂) (le_max_right _ _), hη_pos, hη_lt.le,
    fun y hy z ⟨⟨hzΓ, hzb⟩, hz0⟩ ↦ ?_⟩
  have hy_cl : y ∈ Metric.closedBall 0 r_U := Metric.ball_subset_closedBall hy
  have hz_norm : ‖z‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hzb
  have hyz_Ω : WithLp.toLp 2 (y, z) ∈ Ω :=
    hsub₀ y (hclU hy_cl) z hzΓ (norm_pos_iff.2 hz0) (hz_norm.trans hη_lt)
  refine ⟨hyz_Ω, ?_, ?_⟩
  · have hlow : ⟪a.snd, z⟫_ℝ ≤ u (WithLp.toLp 2 (y, z)) := by
      simpa using ha_snd_cl (WithLp.toLp 2 (y, z)) (subset_closure hyz_Ω)
    have hmul : ‖a.snd‖ * ‖z‖ ≤ C₁ * ‖z‖ := mul_le_mul_of_nonneg_right
      ((le_of_lt (lt_add_one ‖a.snd‖)).trans (le_max_left _ _)) (norm_nonneg z)
    linarith [(abs_le.1 (abs_real_inner_le_norm a.snd z)).1]
  · have hξz_pos : 0 < ⟪ξ, z⟫_ℝ := hξ_pos z hzΓ hz0
    let t : ℝ := ⟪ξ, z⟫_ℝ / η; have ht0 : 0 < t := div_pos hξz_pos hη_pos
    let w : EuclideanSpace ℝ (Fin m) := η • ((⟪ξ, z⟫_ℝ)⁻¹ • z)
    have hwS : w ∈ S := hS_mem ((⟪ξ, z⟫_ℝ)⁻¹ • z)
      ((isConvexCone_iff.1 hΓ₀c).2.2.2 z hzΓ _ (inv_pos.2 hξz_pos))
      (by rw [real_inner_smul_right, inv_mul_cancel₀ hξz_pos.ne'])
    have htw : t • w = z := by
      dsimp only [t, w]; rw [smul_smul, smul_smul]
      have : ⟪ξ, z⟫_ℝ / η * η * (⟪ξ, z⟫_ℝ)⁻¹ = 1 := by field_simp [hη_pos.ne', hξz_pos.ne']
      rw [this, one_smul]
    have hcomb : (1 - t) • WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) +
        t • WithLp.toLp 2 (y, w) = WithLp.toLp 2 (y, z) := by
      rw [← htw]
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp [← add_smul]) (by simp [← add_smul]))
    have hcv := hu_cl.2 (frontier_subset_closure (hfr y (hclU hy_cl)))
      (subset_closure (hKsec_sub ⟨(y, w), ⟨hy_cl, hwS⟩, rfl⟩))
      (sub_nonneg.2 ((div_lt_one hη_pos).2 ((hc₀_bound z hzΓ).2.trans_lt hz_norm)).le)
      ht0.le (by ring)
    change u ((1 - t) • WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) +
        t • WithLp.toLp 2 (y, w)) ≤
      (1 - t) • u (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m)))) +
        t • u (WithLp.toLp 2 (y, w)) at hcv
    rw [hcomb] at hcv
    simp only [smul_eq_mul, hu_zero y (hclU hy_cl), mul_zero, zero_add] at hcv
    have hup_w : u (WithLp.toLp 2 (y, w)) ≤ -m₀ := by
      have := isMaxOn_iff.1 hp_max (WithLp.toLp 2 (y, w)) ⟨(y, w), ⟨hy_cl, hwS⟩, rfl⟩
      dsimp only [m₀]; linarith
    have hc₀z := (hc₀_bound z hzΓ).1
    have hneg_mul : -(m₀ / η) * ⟪ξ, z⟫_ℝ ≤ -(m₀ / η) * (c₀ * ‖z‖) :=
      mul_le_mul_of_nonpos_left hc₀z (neg_nonpos.2 (div_pos hm₀_pos hη_pos).le)
    calc u (WithLp.toLp 2 (y, z)) ≤ t * u (WithLp.toLp 2 (y, w)) := hcv
      _ ≤ t * (-m₀) := mul_le_mul_of_nonneg_left hup_w ht0.le
      _ = -(m₀ / η) * ⟪ξ, z⟫_ℝ := by dsimp only [t]; ring
      _ ≤ -(m₀ / η) * (c₀ * ‖z‖) := hneg_mul
      _ = -C₂ * ‖z‖ := by dsimp only [C₂]; ring

/-- **Two-sided linear bounds on proper cones at a boundary point (Section 3.1, eq. (876)).** -/
theorem exists_linear_bounds_d0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Γ : Set E} {u : E → ℝ} (hΩ : IsBoundedConvexDomain Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω))
    (hΓ : IsProperConvexCone Γ) (h0 : (0 : E) ∈ frontier Ω)
    (hsub : ∃ ε₀ > 0, (Γ ∩ Metric.ball 0 ε₀) \ {0} ⊆ Ω)
    (hu0 : u 0 = 0) (hslope : HasFiniteSlope Ω u 0)
    (hu_neg : ∀ x ∈ Ω, u x < 0) :
    ∃ (C₁ C₂ ε : ℝ), 0 < C₂ ∧ C₂ < C₁ ∧ 0 < ε ∧
      ((Γ ∩ Metric.ball 0 ε) \ {0} ⊆ Ω) ∧
      ∀ x ∈ (Γ ∩ Metric.ball 0 ε) \ {0}, -C₁ * ‖x‖ ≤ u x ∧ u x ≤ -C₂ * ‖x‖ := by
  obtain ⟨ε₀, hε₀, hsub₀⟩ := hsub
  obtain ⟨m, Φ, e', hm, hΦ0, _, hΓ', hfr', hsub', hΦ_eq, hz_mem⟩ :=
    exists_prodZero_transfer hΩ hΓ h0 hsub₀
  have hΦsymm0 : Φ.symm 0 = 0 := Φ.symm_apply_eq.2 hΦ0.symm
  obtain ⟨_, C₁, C₂, ε, _, _, h0U₀, _, hC₂, hC₁₂, hε, _, hbound⟩ :=
    exists_transverse_linear_bounds hm
      (convexOn_image_affineIsometryEquiv Φ hu_conv)
      (continuousOn_image_closure_affineIsometryEquiv Φ hu_cont)
      hΓ' isOpen_univ (Set.mem_univ 0)
      (fun y _ ↦ hfr' y) (ε₀ := ε₀) ⟨hε₀, fun y _ z hzΓ hz0 hzε ↦ hsub' y z hzΓ hz0 hzε⟩
      (fun y _ ↦ by
        have h0_eq : WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) = 0 :=
          WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl)
        rw [Function.comp_apply, h0_eq, hΦsymm0, hu0])
      (by simpa [hΦ0] using (hasFiniteSlope_comp_affineIsometryEquiv Φ Ω u 0).2 hslope)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hu_neg x hx)
  refine ⟨C₁, C₂, ε, hC₂, hC₁₂, hε, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨⟨p, hpΩ, hpx⟩, _⟩ := hbound 0 h0U₀ (e'.symm x) (hz_mem hx)
    rw [hΦ_eq] at hpx; exact (Φ.injective hpx) ▸ hpΩ
  · obtain ⟨_, h1, h2⟩ := hbound 0 h0U₀ (e'.symm x) (hz_mem hx)
    have hval_eq : (u ∘ Φ.symm) (WithLp.toLp 2 (0, e'.symm x)) = u x := by
      rw [hΦ_eq]; simp [Function.comp_apply]
    rw [e'.symm.norm_map, hval_eq] at h1 h2; exact ⟨h1, h2⟩

private lemma toLp_prod_combo {d m : ℕ} (p₁ p₂ : ProdSpace d m) (a b c : ℝ) :
    WithLp.toLp 2 ((a • p₁ + b • p₂).fst, c • (a • p₁ + b • p₂).snd) =
      a • WithLp.toLp 2 (p₁.fst, c • p₁.snd) + b • WithLp.toLp 2 (p₂.fst, c • p₂.snd) :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [smul_add, smul_smul, mul_comm]))

private def transverseScaleLinearEquiv {d m : ℕ} (c : ℝ) (hc : c ≠ 0) :
    ProdSpace d m ≃ₗ[ℝ] ProdSpace d m where
  toFun p := WithLp.toLp 2 (p.fst, c • p.snd)
  map_add' p q := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_add c p.snd q.snd))
  map_smul' r p := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_comm r c p.snd).symm)
  invFun p := WithLp.toLp 2 (p.fst, c⁻¹ • p.snd)
  left_inv p := WithLp.ofLp_injective 2 (Prod.ext rfl (inv_smul_smul₀ hc p.snd))
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_inv_smul₀ hc p.snd))

@[simp]
private lemma transverseScaleLinearEquiv_apply {d m : ℕ} (c : ℝ) (hc : c ≠ 0)
    (p : ProdSpace d m) :
    transverseScaleLinearEquiv (d := d) (m := m) c hc p =
      WithLp.toLp 2 (p.fst, c • p.snd) := rfl

private lemma det_transverseScaleLinearEquiv {d m : ℕ} (c : ℝ) (hc : c ≠ 0) :
    LinearMap.det ((transverseScaleLinearEquiv (d := d) (m := m) c hc :
      ProdSpace d m →ₗ[ℝ] ProdSpace d m)) = c ^ m := by
  let e := WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  have hconj : ((transverseScaleLinearEquiv (d := d) (m := m) c hc :
      ProdSpace d m →ₗ[ℝ] ProdSpace d m)) =
      (e.symm : _ →ₗ[ℝ] _) ∘ₗ
        (((LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).prodMap
          (c • (LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)))) ∘ₗ
        (e.symm.symm : _ →ₗ[ℝ] _) := by
    ext ⟨a, b⟩; rfl
  rw [hconj, LinearMap.det_conj _ e.symm, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

private lemma finrank_prodSpace (d m : ℕ) : Module.finrank ℝ (ProdSpace d m) = d + m := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

private lemma rpow_sandwiched_lower_bound {a b x y α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hlow : a * x ≤ y) (hup : y ≤ b * x) :
    min (a ^ α) (b ^ α) * x ^ α ≤ y ^ α := by
  rcases le_total 0 α with hα0 | hα0
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx.le α)).trans
      ((Real.mul_rpow ha.le hx.le).symm.trans_le
        (Real.rpow_le_rpow (mul_pos ha hx).le hlow hα0))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx.le α)).trans
      ((Real.mul_rpow hb.le hx.le).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos hy hup hα0))

private lemma mongeAmpereMeasure_rescaled_sub_lower_bound {d m : ℕ}
    {Ω W K : Set (ProdSpace d m)} [DecidablePred (· ∈ Ω)] [DecidablePred (· ∈ W)]
    {u : ProdSpace d m → ℝ} {g : ProdSpace d m → ℝ}
    (hu_conv : ConvexOn ℝ Ω u)
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hK : IsCompact K) (hKW : K ⊆ W)
    {lam C_lam : ℝ} (hlam : 0 < lam) (hC_nonneg : 0 ≤ C_lam)
    (hMA : (volume.restrict Ω).withDensity (fun p ↦ ENNReal.ofReal (g p)) ≤
      TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ Ω then (u p : EReal) else ⊤))
    (hAW_sub : (transverseScaleLinearEquiv (d := d) (m := m) lam⁻¹ (inv_ne_zero hlam.ne')) '' W ⊆ Ω)
    (hg_bound : ∀ p ∈ K, C_lam ≤ g (transverseScaleLinearEquiv (d := d) (m := m) lam⁻¹
      (inv_ne_zero hlam.ne') p)) :
    ENNReal.ofReal (C_lam * lam ^ ((d : ℝ) - (m : ℝ))) * volume K ≤
      TauCeti.mongeAmpereMeasure volume
        (fun p : ProdSpace d m ↦
          if p ∈ W then ((lam * u (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd)) : ℝ) : EReal)
          else ⊤) K := by
  let L := transverseScaleLinearEquiv (d := d) (m := m) lam⁻¹ (inv_ne_zero hlam.ne')
  let T := (transverseScaleLinearEquiv (d := d) (m := m) lam hlam.ne').toAffineEquiv
  let A := L.toAffineEquiv
  let G : Set (ProdSpace d m) := A '' W
  let _ : DecidablePred (· ∈ T.symm ⁻¹' G) := Classical.decPred _
  let _ : DecidablePred (· ∈ G) := Classical.decPred _
  have hpre_eq : T.symm ⁻¹' G = W := by
    ext p; exact ⟨fun ⟨q, hq, hqp⟩ ↦ A.injective hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
  have hfun_eq : (fun p : ProdSpace d m ↦
        if p ∈ W then ((lam * u (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd)) : ℝ) : EReal) else ⊤) =
      (fun p : ProdSpace d m ↦
        if p ∈ T.symm ⁻¹' G then (((fun q ↦ lam * u q) (T.symm p) : ℝ) : EReal) else ⊤) := by
    funext p; by_cases hp : p ∈ W
    · rw [ite_eq_left hp, ite_eq_left (hpre_eq ▸ hp)]; rfl
    · rw [ite_eq_right hp, ite_eq_right (hpre_eq ▸ hp)]
  have hGo : IsOpen G := (AffineEquiv.toContinuousAffineEquiv A).toHomeomorph.isOpen_image.2 hWo
  have hAK_meas : MeasurableSet (A '' K) :=
    (AffineEquiv.toContinuousAffineEquiv A).toHomeomorph.toMeasurableEquiv.measurableSet_image.2
      hK.measurableSet
  have hAK_sub_Ω : A '' K ⊆ Ω := (Set.image_mono hKW).trans hAW_sub
  have hMA_G_le : ENNReal.ofReal C_lam * volume (A '' K) ≤
      TauCeti.mongeAmpereMeasure volume (fun q ↦ if q ∈ G then (u q : EReal) else ⊤) (A '' K) := by
    rw [TauCeti.mongeAmpereMeasure_ite_eq_restrict volume hGo
      (hWc.affine_image A.toAffineMap) hAW_sub hu_conv,
      Measure.restrict_apply hAK_meas, Set.inter_eq_left.2 (Set.image_mono hKW)]
    calc ENNReal.ofReal C_lam * volume (A '' K)
        = ∫⁻ _ in A '' K, ENNReal.ofReal C_lam ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ q in A '' K, ENNReal.ofReal (g q) ∂volume :=
          setLIntegral_mono' hAK_meas
            (by rintro q ⟨p, hpK, rfl⟩; exact ENNReal.ofReal_le_ofReal (hg_bound p hpK))
      _ = (volume.restrict Ω).withDensity (fun q ↦ ENNReal.ofReal (g q)) (A '' K) := by
          rw [withDensity_apply _ hAK_meas, Measure.restrict_restrict hAK_meas,
            Set.inter_eq_left.2 hAK_sub_Ω]
      _ ≤ TauCeti.mongeAmpereMeasure volume
            (fun q ↦ if q ∈ Ω then (u q : EReal) else ⊤) (A '' K) := hMA (A '' K)
  have hscale_real : ((lam⁻¹) ^ m) * (lam ^ (d + m)) * (C_lam * ((lam⁻¹) ^ m)) =
      C_lam * lam ^ ((d : ℝ) - (m : ℝ)) := by
    rw [inv_pow lam m, Real.rpow_sub hlam, Real.rpow_natCast, Real.rpow_natCast, pow_add]
    field_simp [hlam.ne']
  have hTsymm : T.symm = A := AffineEquiv.ext fun _ ↦ rfl
  rw [hfun_eq, TauCeti.mongeAmpereMeasure_ite_comp_symm_apply volume T G (fun q ↦ lam * u q)
      hK.measurableSet,
    show |LinearMap.det (T.symm.linear : ProdSpace d m →ₗ[ℝ] ProdSpace d m)| = (lam⁻¹) ^ m by
      change |LinearMap.det (L : ProdSpace d m →ₗ[ℝ] ProdSpace d m)| = _
      rw [det_transverseScaleLinearEquiv, abs_of_pos (pow_pos (inv_pos.2 hlam) m)],
    hTsymm,
    TauCeti.mongeAmpereMeasure_ite_mul_of_pos volume hlam, _root_.smul_apply, smul_eq_mul,
    finrank_prodSpace, ← hscale_real,
    ENNReal.ofReal_mul
      (mul_nonneg (pow_nonneg (inv_nonneg.2 hlam.le) m) (pow_nonneg hlam.le (d + m))),
    ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hlam.le) m), ENNReal.ofReal_mul hC_nonneg]
  have hvol_AK : volume (A '' K) = ENNReal.ofReal ((lam⁻¹) ^ m) * volume K := by
    change volume ((L : ProdSpace d m →ₗ[ℝ] ProdSpace d m) '' K) = _
    rw [Measure.addHaar_image_linearMap volume (L : ProdSpace d m →ₗ[ℝ] ProdSpace d m) K,
      det_transverseScaleLinearEquiv, abs_of_pos (pow_pos (inv_pos.2 hlam) m)]
  calc ENNReal.ofReal ((lam⁻¹) ^ m) * ENNReal.ofReal (lam ^ (d + m)) *
        (ENNReal.ofReal C_lam * ENNReal.ofReal ((lam⁻¹) ^ m)) * volume K
      = ENNReal.ofReal ((lam⁻¹) ^ m) * (ENNReal.ofReal (lam ^ (d + m)) *
          (ENNReal.ofReal C_lam * volume (A '' K))) := by rw [hvol_AK]; ring
    _ ≤ ENNReal.ofReal ((lam⁻¹) ^ m) * (ENNReal.ofReal (lam ^ (d + m)) *
          TauCeti.mongeAmpereMeasure volume
            (fun q ↦ if q ∈ G then (u q : EReal) else ⊤) (A '' K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMA_G_le zero_le) zero_le

private lemma false_of_tendstoUniformlyOn_transverse_and_density_bound {d m : ℕ} (hm : 0 < m)
    {Ω₀ : Set (ProdSpace d m)} [DecidablePred (· ∈ Ω₀)]
    {u₀ : ProdSpace d m → ℝ} {U₀ : Set (EuclideanSpace ℝ (Fin d))}
    {Γ₀ : Set (EuclideanSpace ℝ (Fin m))} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {g : ProdSpace d m → ℝ} {M' ε₁ α : ℝ}
    (hu₀_conv : ConvexOn ℝ Ω₀ u₀)
    (hΓ₀ : IsProperConvexCone Γ₀) (hh_conv : ConvexOn ℝ Γ₀ h)
    (hh_hom : ∀ z ∈ Γ₀, ∀ t : ℝ, 0 ≤ t → h (t • z) = t * h z)
    (hU₀o : IsOpen U₀) (hU₀c : Convex ℝ U₀) (h0U₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ U₀)
    (hε₁ : 0 < ε₁) (hM' : 0 < M') (hα_le : α ≤ (d : ℝ) - (m : ℝ))
    (hsub₁ : ∀ y ∈ U₀, ∀ z ∈ (Γ₀ ∩ Metric.ball 0 ε₁) \ {0}, WithLp.toLp 2 (y, z) ∈ Ω₀)
    (hunif : ∀ K : Set (ProdSpace d m), IsCompact K → K ⊆ {p | p.fst ∈ U₀ ∧ p.snd ∈ Γ₀} →
      TendstoUniformlyOn
        (fun (lam : ℝ) (p : ProdSpace d m) ↦ lam * u₀ (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd)))
        (fun p ↦ h p.snd) Filter.atTop K)
    (hMA : (volume.restrict Ω₀).withDensity (fun p ↦ ENNReal.ofReal (g p)) ≤
      TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ Ω₀ then (u₀ p : EReal) else ⊤))
    (hg_lower : ∀ y ∈ U₀, ∀ z ∈ (Γ₀ ∩ Metric.ball 0 ε₁) \ {0},
      M' * ‖z‖ ^ α ≤ g (WithLp.toLp 2 (y, z))) : False := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_of_pos hm
  have hΓ₀c : IsConvexCone Γ₀ := (isProperConvexCone_iff.1 hΓ₀).1
  obtain ⟨z_star, hz_int⟩ := (isConvexCone_iff.1 hΓ₀c).2.2.1
  have hz_pos : 0 < ‖z_star‖ := norm_pos_iff.2 (ne_zero_of_mem_interior_properCone hΓ₀ hz_int)
  have hinf_pos : 0 < Metric.infDist z_star (frontier Γ₀) :=
    (isClosed_frontier.notMem_iff_infDist_pos ⟨0, zero_mem_frontier_of_properCone hΓ₀⟩).1
      fun hfr ↦ hfr.2 hz_int
  let r_star : ℝ := min (‖z_star‖ / 4) (Metric.infDist z_star (frontier Γ₀) / 2)
  have hr_star : 0 < r_star := lt_min (by positivity) (half_pos hinf_pos)
  obtain ⟨r_U, hr_U, hr_U₀⟩ := Metric.mem_nhds_iff.1 (hU₀o.mem_nhds h0U₀)
  let K : Set (ProdSpace d m) :=
    toProdSpace '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_U / 2) ×ˢ
      Metric.closedBall z_star r_star)
  let W_B : Set (ProdSpace d m) :=
    {p : ProdSpace d m | p.fst ∈ Metric.ball 0 r_U ∧ p.snd ∈ Metric.ball z_star (2 * r_star)}
  have hWBo : IsOpen W_B :=
    (Metric.isOpen_ball.preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
      (Metric.isOpen_ball.preimage (WithLp.sndL 2 ℝ _ _).continuous)
  have hWBc : Convex ℝ W_B := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
    ⟨(convex_ball 0 r_U) hp₁.1 hp₂.1 ha hb hab,
      (convex_ball z_star (2 * r_star)) hp₁.2 hp₂.2 ha hb hab⟩
  have hK_sub_WB : K ⊆ W_B := by
    rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact ⟨Metric.closedBall_subset_ball (half_lt_self hr_U) hy,
      Metric.closedBall_subset_ball (by linarith) hz⟩
  have hWB_ball_props : ∀ p ∈ W_B,
      p.fst ∈ U₀ ∧ p.snd ∈ interior Γ₀ ∧
        (1 / 2 : ℝ) * ‖z_star‖ ≤ ‖p.snd‖ ∧ ‖p.snd‖ ≤ 2 * ‖z_star‖ := by
    intro p ⟨hpy, hpz⟩
    have hz_dist : ‖p.snd - z_star‖ < 2 * r_star := by
      simpa [Metric.mem_ball, dist_eq_norm] using hpz
    have h2r_inf : 2 * r_star ≤ Metric.infDist z_star (frontier Γ₀) := by
      have := min_le_right (‖z_star‖ / 4) (Metric.infDist z_star (frontier Γ₀) / 2)
      dsimp only [r_star]; linarith
    have hr_le : 2 * r_star ≤ ‖z_star‖ / 2 := by
      have := min_le_left (‖z_star‖ / 4) (Metric.infDist z_star (frontier Γ₀) / 2)
      dsimp only [r_star]; linarith
    have htri1 : ‖z_star‖ ≤ ‖p.snd‖ + ‖p.snd - z_star‖ := by
      simpa [sub_sub_cancel] using norm_sub_le p.snd (p.snd - z_star)
    have htri2 : ‖p.snd‖ ≤ ‖z_star‖ + ‖p.snd - z_star‖ := by
      simpa [add_sub_cancel] using norm_add_le z_star (p.snd - z_star)
    exact ⟨hr_U₀ hpy, ball_infDist_frontier_subset_interior hz_int
      (by rw [Metric.mem_ball, dist_eq_norm]; exact hz_dist.trans_le h2r_inf),
      by linarith, by linarith⟩
  have hK_vol_pos : 0 < volume K := by
    let p_star : ProdSpace d m := WithLp.toLp 2 (0, z_star)
    refine lt_of_lt_of_le
      (Metric.measure_closedBall_pos volume p_star (lt_min (half_pos hr_U) hr_star))
      (measure_mono fun p hp ↦ ?_)
    rw [Metric.mem_closedBall] at hp
    refine ⟨(p.fst, p.snd), ⟨?_, ?_⟩, WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩
    · simpa [p_star] using ((prod_fst_dist_le p p_star).trans hp).trans (min_le_left _ _)
    · simpa [p_star] using ((prod_snd_dist_le p p_star).trans hp).trans (min_le_right _ _)
  let lam₀ : ℝ := max 1 ((2 * ‖z_star‖ + 1) / ε₁)
  have hAW_mem : ∀ lam ≥ lam₀, ∀ p ∈ W_B,
      (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd) : ProdSpace d m).fst ∈ U₀ ∧
        (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd) : ProdSpace d m).snd ∈
          (Γ₀ ∩ Metric.ball 0 ε₁) \ {0} := by
    intro lam hlam p hp
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
    obtain ⟨hpy, hpz_int, hpz_low, hpz_up⟩ := hWB_ball_props p hp
    refine ⟨hpy, ⟨(isConvexCone_iff.1 hΓ₀c).2.2.2 p.snd (interior_subset hpz_int) _
      (inv_pos.2 hlam_pos), ?_⟩,
      smul_ne_zero (inv_ne_zero hlam_pos.ne') (norm_pos_iff.1 (by linarith))⟩
    rw [WithLp.toLp_snd, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.2 hlam_pos).le, inv_mul_lt_iff₀ hlam_pos]
    have : (2 * ‖z_star‖ + 1) / ε₁ ≤ lam := (le_max_right _ _).trans hlam
    rw [div_le_iff₀ hε₁] at this; linarith
  let _ : DecidablePred (· ∈ W_B) := Classical.decPred _
  let c_z : ℝ := min ((1 / 2 : ℝ) ^ α) ((2 : ℝ) ^ α) * ‖z_star‖ ^ α
  have hc_z : 0 < c_z :=
    mul_pos (lt_min (Real.rpow_pos_of_pos (by norm_num) α) (Real.rpow_pos_of_pos zero_lt_two α))
      (Real.rpow_pos_of_pos hz_pos α)
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall 0 (r_U / 2)).prod (isCompact_closedBall z_star r_star)).image
      toProdSpace.continuous
  have hlower_ev : ∀ᶠ lam : ℝ in Filter.atTop,
      ENNReal.ofReal (M' * c_z) * volume K ≤
        TauCeti.mongeAmpereMeasure volume
          (fun p : ProdSpace d m ↦
            if p ∈ W_B then ((lam * u₀ (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd)) : ℝ) : EReal) else ⊤)
          K := by
    filter_upwards [Filter.eventually_ge_atTop lam₀] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
    let L := transverseScaleLinearEquiv (d := d) (m := m) lam⁻¹ (inv_ne_zero hlam_pos.ne')
    have hstep := mongeAmpereMeasure_rescaled_sub_lower_bound (C_lam := M' * c_z * lam ^ (-α))
      hu₀_conv hWBo hWBc hK_comp hK_sub_WB hlam_pos (by positivity) hMA
      (by rintro _ ⟨p, hp, rfl⟩; obtain ⟨h1, h2⟩ := hAW_mem lam hlam p hp; exact hsub₁ _ h1 _ h2)
      (fun p hpK ↦ by
        have hpWB := hK_sub_WB hpK
        obtain ⟨h1, h2⟩ := hAW_mem lam hlam p hpWB
        obtain ⟨_, _, hpz_low, hpz_up⟩ := hWB_ball_props p hpWB
        have hpz_pos : 0 < ‖p.snd‖ := by linarith
        calc M' * c_z * lam ^ (-α) = M' * (lam ^ (-α) * c_z) := by ring
          _ ≤ M' * (lam⁻¹ * ‖p.snd‖) ^ α := mul_le_mul_of_nonneg_left (by
                rw [Real.mul_rpow (inv_pos.2 hlam_pos).le hpz_pos.le, Real.inv_rpow hlam_pos.le,
                  Real.rpow_neg hlam_pos.le]
                exact mul_le_mul_of_nonneg_left
                  (rpow_sandwiched_lower_bound (by norm_num) zero_lt_two hz_pos hpz_pos
                    hpz_low hpz_up)
                  (inv_nonneg.2 (Real.rpow_nonneg hlam_pos.le α))) hM'.le
          _ = M' * ‖(L p).snd‖ ^ α := by
                have hsnd_eq : (L p).snd = lam⁻¹ • p.snd := rfl
                rw [hsnd_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 hlam_pos).le]
          _ ≤ g (L p) := by rw [transverseScaleLinearEquiv_apply]; exact hg_lower _ h1 _ h2)
    have hprod_ge : M' * c_z ≤ M' * c_z * lam ^ (-α) * lam ^ ((d : ℝ) - (m : ℝ)) := by
      calc M' * c_z = (M' * c_z) * 1 := (mul_one _).symm
        _ ≤ (M' * c_z) * lam ^ ((d : ℝ) - (m : ℝ) - α) :=
            mul_le_mul_of_nonneg_left
              (Real.one_le_rpow ((le_max_left _ _).trans hlam) (by linarith)) (by positivity)
        _ = M' * c_z * lam ^ (-α) * lam ^ ((d : ℝ) - (m : ℝ)) := by
            rw [show (d : ℝ) - (m : ℝ) - α = -α + ((d : ℝ) - (m : ℝ)) by ring,
              Real.rpow_add hlam_pos]; ring
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hprod_ge) zero_le).trans hstep
  have hlimsup := TauCeti.limsup_mongeAmpereMeasure_le volume Measure.AbsolutelyContinuous.rfl
    hWBo (by
      filter_upwards [Filter.eventually_ge_atTop lam₀] with lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
      refine ⟨hWBc, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
      dsimp only; rw [toLp_prod_combo]
      have hcv := hu₀_conv.2
        (hsub₁ _ (hAW_mem lam hlam p₁ hp₁).1 _ (hAW_mem lam hlam p₁ hp₁).2)
        (hsub₁ _ (hAW_mem lam hlam p₂ hp₂).1 _ (hAW_mem lam hlam p₂ hp₂).2) ha hb hab
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul] at hcv ⊢
      have hcv_mul := mul_le_mul_of_nonneg_left hcv hlam_pos.le
      linarith)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hWBo).2 fun K' hK'WB hK' ↦
      hunif K' hK' (hK'WB.trans fun p hp ↦
        ⟨(hWB_ball_props p hp).1, interior_subset (hWB_ball_props p hp).2.1⟩))
    hK_comp hK_sub_WB
  let V₀ : Set (ProdSpace d m) := {p : ProdSpace d m | p.fst ∈ U₀ ∧ p.snd ∈ interior Γ₀}
  have hV₀c : Convex ℝ V₀ :=
    (hU₀c.linear_preimage (WithLp.fstL 2 ℝ _ _).toLinearMap).inter
      ((isConvexCone_iff.1 hΓ₀c).2.1.interior.linear_preimage
        (WithLp.sndL 2 ℝ _ _).toLinearMap)
  let _ : DecidablePred (· ∈ V₀) := Classical.decPred _
  rw [TauCeti.mongeAmpereMeasure_ite_eq_restrict (Ω := V₀) (U := W_B) volume hWBo hWBc
      (fun p hp ↦ ⟨(hWB_ball_props p hp).1, (hWB_ball_props p hp).2.1⟩)
      ⟨hV₀c, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
        hh_conv.2 (interior_subset hp₁.2) (interior_subset hp₂.2) ha hb hab⟩,
      mongeAmpereMeasure_prod_snd_eq_zero hm hU₀o hΓ₀ hh_conv hh_hom, Measure.restrict_zero,
      FunLike.coe_zero, Pi.zero_apply] at hlimsup
  exact not_lt_of_ge ((Filter.le_limsup_of_le (by isBoundedDefault) fun _ hb ↦ by
      obtain ⟨_, h1, h2⟩ := (hlower_ev.and hb).exists; exact h1.trans h2).trans hlimsup)
    (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos hM' hc_z)).ne' hK_vol_pos.ne')

/-- **Theorem A(1) (`\label{thm_A}` part `\label{item_thmA1}`): infiniteness of slopes at flat
boundary pieces.** Holds for all `0 ≤ d < n` (in particular for `n ≥ 2` and `0 ≤ d ≤ n - 1`). -/
theorem theorem_A_part1 {n d : ℕ} (hd : d < n)
    {Ω F : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {α M : ℝ}
    (hΩ : IsBoundedConvexDomain Ω) (hF : IsFlatBoundaryPiece Ω F L d)
    (hα : α ≤ 2 * (d : ℝ) - (n : ℝ)) (hM : 0 < M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_conv : ConvexOn ℝ Ω u)
    (hu_cont : ContinuousOn u (closure Ω)) (huF : Set.EqOn u 0 F)
    (hMA :
      ((volume.restrict Ω).withDensity
            (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) ∨
        ((volume.restrict Ω).withDensity
            (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (frontier Ω) ^ α)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) ∨
        ((∀ x ∈ Ω, u x < 0) ∧
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α)) ≤
            TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤))) :
    (∀ x₀ ∈ relInterior F L, HasInfiniteSlope Ω u x₀) ∧ ¬ HasFiniteSlopeOn Ω F u := by
  have hmain : ∀ x₀ ∈ relInterior F L, HasInfiniteSlope Ω u x₀ := by
    intro x₀ hx₀_rel
    rw [hasInfiniteSlope_iff]; intro hslope
    obtain ⟨_, hdim, hFeq, _⟩ := isFlatBoundaryPiece_iff.1 hF
    obtain ⟨hx₀F, hx₀L, r', hr', hball_F⟩ := mem_relInterior_iff.1 hx₀_rel
    let m : ℕ := n - d; have hm : 0 < m := by omega
    have hα_dm : α ≤ (d : ℝ) - (m : ℝ) := by
      have : (m : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hd.le; linarith
    let Φ := splitAffineIsometryEquiv hd.le L hdim x₀
    let Ω₀ : Set (ProdSpace d m) := Φ '' Ω; let u₀ : ProdSpace d m → ℝ := u ∘ Φ.symm
    let _ : DecidablePred (· ∈ Ω₀) := Classical.decPred _
    have hΩ₀_bdd := isBoundedConvexDomain_image_affineIsometryEquiv Φ hΩ
    obtain ⟨hΩ₀o, hΩ₀c, hΩ₀ne⟩ := isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ₀_bdd).1
    have hu₀_conv := convexOn_image_affineIsometryEquiv Φ hu_conv
    have hu₀_cont := continuousOn_image_closure_affineIsometryEquiv Φ hu_cont
    have himg_fr : frontier Ω₀ = Φ '' frontier Ω := (Φ.toHomeomorph.image_frontier Ω).symm
    have hmem_F : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r',
        Φ.symm (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m)))) ∈ F := by
      intro y hy
      refine hball_F ⟨?_, ?_⟩
      · rw [Metric.mem_ball]
        have hdist_eq : dist (Φ.symm (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))))) x₀ =
            dist (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m)))) (Φ x₀) := by
          conv_lhs => rw [← Φ.symm_apply_apply x₀]; exact Φ.symm.isometry.dist_eq _ _
        rw [hdist_eq, splitAffineIsometryEquiv_apply_base hd.le L hdim x₀,
          WithLp.prod_dist_eq_of_L2]
        simpa [Metric.mem_ball, dist_zero_right, dist_self, Real.sqrt_sq (norm_nonneg y)] using hy
      · rw [SetLike.mem_coe, splitAffineIsometryEquiv_mem_subspace_iff hd.le L hdim hx₀L,
          Φ.apply_symm_apply]; rfl
    have hfr' : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r',
        WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω₀ := fun y hy ↦ by
      rw [himg_fr]; exact ⟨_, (hFeq ▸ hmem_F y hy).1, Φ.apply_symm_apply _⟩
    obtain ⟨U, Γ₀, ε₀, hUo, hUc, h0U, hUU', hΓ₀, hε₀, hsub₀⟩ :=
      exists_open_convex_properCone_subset hΩ₀o hΩ₀c hΩ₀ne Metric.isOpen_ball
        (Metric.mem_ball_self hr') hfr'
    have hslope₀ : HasFiniteSlope Ω₀ u₀ 0 := by
      rw [← splitAffineIsometryEquiv_apply_base hd.le L hdim x₀]
      exact (hasFiniteSlope_comp_affineIsometryEquiv Φ Ω u x₀).2 hslope
    obtain ⟨h, hh_conv, _, hh_hom, hunif⟩ :=
      exists_posHomogeneous_tendstoUniformlyOn_general hm hΩ₀_bdd hu₀_conv hu₀_cont
        hΓ₀ hUo hUc h0U (fun y hy ↦ hfr' y (hUU' hy)) ⟨ε₀, hε₀, hsub₀⟩
        (fun y hy ↦ huF (hmem_F y (hUU' hy))) hslope₀
    rcases hMA with hMA1 | hMA2 | ⟨hu_neg, hMA3⟩
    · exact false_of_tendstoUniformlyOn_transverse_and_density_bound hm hu₀_conv
        hΓ₀ hh_conv hh_hom hUo hUc h0U hε₀ hM hα_dm
        (fun y hy z hz ↦ hsub₀ y hy z hz.1.1 (norm_pos_iff.2 hz.2)
          (by simpa [Metric.mem_ball, dist_zero_right] using hz.1.2))
        hunif ((withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv Φ Ω u
          (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α))).2 hMA1)
        (fun y _ z _ ↦ le_of_eq (by
          rw [infDist_subspace_eq_norm_snd hd.le L hdim hx₀L, Φ.apply_symm_apply]; rfl))
    · obtain ⟨U₀, c, ε₁, hU₀o, hU₀c, h0U₀, hU₀U, hc, hε₁, _, hdist_eq⟩ :=
        exists_transverse_two_distances hm hΩ₀_bdd hUo h0U hΓ₀
          (fun y hy ↦ hfr' y (hUU' hy)) hε₀ hsub₀
      refine false_of_tendstoUniformlyOn_transverse_and_density_bound hm hu₀_conv
        hΓ₀ hh_conv hh_hom hU₀o hU₀c h0U₀ hε₁
        (mul_pos hM (lt_min (Real.rpow_pos_of_pos hc α) (Real.rpow_pos_of_pos zero_lt_one α)))
        hα_dm (fun y hy z hz ↦ (hdist_eq y hy z hz).1)
        (fun K hK hK₀ ↦ hunif K hK (hK₀.trans fun p hp ↦ ⟨hU₀U hp.1, hp.2⟩))
        ((withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv Φ Ω u
          (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (frontier Ω) ^ α))).2 hMA2)
        (fun y hy z hz ↦ ?_)
      obtain ⟨_, hc_le, hle_norm⟩ := hdist_eq y hy z hz
      have hinf_eq : Metric.infDist (Φ.symm (WithLp.toLp 2 (y, z))) (frontier Ω) =
          Metric.infDist (WithLp.toLp 2 (y, z)) (frontier Ω₀) := by
        rw [← Metric.infDist_image Φ.isometry, Φ.apply_symm_apply, ← himg_fr]
      rw [hinf_eq]
      calc M * min (c ^ α) (1 ^ α) * ‖z‖ ^ α = M * (min (c ^ α) (1 ^ α) * ‖z‖ ^ α) := by ring
        _ ≤ M * Metric.infDist (WithLp.toLp 2 (y, z)) (frontier Ω₀) ^ α :=
            mul_le_mul_of_nonneg_left (rpow_sandwiched_lower_bound hc zero_lt_one
              (norm_pos_iff.2 hz.2) (lt_of_lt_of_le (mul_pos hc (norm_pos_iff.2 hz.2)) hc_le)
              hc_le (by linarith)) hM.le
    · obtain ⟨U₀, C₁, C₂, ε₁, hU₀o, hU₀c, h0U₀, hU₀U, hC₂_pos, hC₂_lt_C₁, hε₁, _, hlin_eq⟩ :=
        exists_transverse_linear_bounds hm hu₀_conv hu₀_cont hΓ₀ hUo h0U
          (fun y hy ↦ hfr' y (hUU' hy)) ⟨hε₀, hsub₀⟩
          (fun y hy ↦ huF (hmem_F y (hUU' hy))) hslope₀
          (by rintro _ ⟨x, hx, rfl⟩; simpa [u₀] using hu_neg x hx)
      have hC₁_pos : 0 < C₁ := hC₂_pos.trans hC₂_lt_C₁
      refine false_of_tendstoUniformlyOn_transverse_and_density_bound hm hu₀_conv
        hΓ₀ hh_conv hh_hom hU₀o hU₀c h0U₀ hε₁
        (mul_pos hM (lt_min (Real.rpow_pos_of_pos hC₂_pos α) (Real.rpow_pos_of_pos hC₁_pos α)))
        hα_dm (fun y hy z hz ↦ (hlin_eq y hy z hz).1)
        (fun K hK hK₀ ↦ hunif K hK (hK₀.trans fun p hp ↦ ⟨hU₀U hp.1, hp.2⟩))
        ((withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv Φ Ω u
          (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α))).2 hMA3)
        (fun y hy z hz ↦ ?_)
      obtain ⟨_, hlow, hup⟩ := hlin_eq y hy z hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz.2
      change -C₁ * ‖z‖ ≤ u₀ (WithLp.toLp 2 (y, z)) at hlow
      change u₀ (WithLp.toLp 2 (y, z)) ≤ -C₂ * ‖z‖ at hup
      have hneg_pos : 0 < -u₀ (WithLp.toLp 2 (y, z)) := by nlinarith
      calc M * min (C₂ ^ α) (C₁ ^ α) * ‖z‖ ^ α = M * (min (C₂ ^ α) (C₁ ^ α) * ‖z‖ ^ α) := by ring
        _ ≤ M * (-u₀ (WithLp.toLp 2 (y, z))) ^ α :=
            mul_le_mul_of_nonneg_left (rpow_sandwiched_lower_bound hC₂_pos hC₁_pos
              hz_pos hneg_pos (by linarith) (by linarith)) hM.le
  refine ⟨hmain, fun hfin ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := (isFlatBoundaryPiece_iff.1 hF).2.2.2
  exact hasInfiniteSlope_iff.1 (hmain x₀ hx₀)
    (hasFiniteSlopeOn_iff.1 hfin x₀ (relInterior_subset F L hx₀))

/-- **Theorem A(1) for `d = 0` (`\label{thm_A}`, Section 3.1).** Holds for
all `0 < n` (in particular for `n ≥ 2`). -/
theorem theorem_A_part1_d0 {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {x₀ : EuclideanSpace ℝ (Fin n)} {α M : ℝ}
    (hΩ : IsBoundedConvexDomain Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hα : α ≤ -(n : ℝ)) (hM : 0 < M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_conv : ConvexOn ℝ Ω u)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_x₀ : u x₀ = 0)
    (hMA :
      ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * dist x x₀ ^ α)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) ∨
        ((volume.restrict Ω).withDensity
            (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (frontier Ω) ^ α)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) ∨
        ((∀ x ∈ Ω, u x < 0) ∧
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α)) ≤
            TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤))) :
    HasInfiniteSlope Ω u x₀ := by
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' x₀ ⊥
  have hL_coe : (L : Set (EuclideanSpace ℝ (Fin n))) = {x₀} := by
    ext y; simp [L, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]
  have hFeq : ({x₀} : Set (EuclideanSpace ℝ (Fin n))) = frontier Ω ∩ (L : Set _) := by
    rw [hL_coe]; ext y; simp only [Set.mem_singleton_iff, Set.mem_inter_iff]
    exact ⟨fun hy ↦ ⟨hy ▸ hx₀, hy⟩, fun h ↦ h.2⟩
  have hx₀_rel : x₀ ∈ relInterior {x₀} L :=
    mem_relInterior_iff.2
      ⟨rfl, by simp [hL_coe], 1, zero_lt_one, by rw [hL_coe]; exact Set.inter_subset_right⟩
  have hF : IsFlatBoundaryPiece Ω {x₀} L 0 :=
    isFlatBoundaryPiece_iff.2 ⟨⟨x₀, by simp [hL_coe]⟩, by simp [L], hFeq, ⟨x₀, hx₀_rel⟩⟩
  refine (theorem_A_part1 hn hΩ hF (by simpa using hα) hM hu_conv hu_cont
    (fun _ hx ↦ (Set.mem_singleton_iff.1 hx) ▸ hu_x₀) ?_).1 x₀ hx₀_rel
  rcases hMA with h1 | h2 | ⟨hneg, h3⟩
  · left; simpa [hL_coe] using h1
  · right; left; exact h2
  · right; right; exact ⟨hneg, h3⟩

end TheoremAPart1

end Papers.arxiv_2610_12165
end
