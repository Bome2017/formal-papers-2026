module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony R. Cappello, "An approximate inner
   ball condition characterizing $C^{1,\alpha}$ convex bodies", arXiv:2610.36238,
   https://arxiv.org/abs/2610.36238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36238.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Section 2 Preliminaries (Part 2): $C^1$ and $C^{1,\alpha}$ Boundary Characterizations

Formalization under standard Lean axioms of the $C^1$ and $C^{1,\alpha}$ convex boundary
characterizations from Section 2 and chart normalization from Section 3 of Anthony Cappello,
*An approximate inner ball condition characterizing $C^{1,\alpha}$ convex bodies*
(`arXiv:2610.36238`), lines 371–435 and 557–581.

## Main declarations

- `unique_supportingHyperplane_iff_isC1HypersurfaceBoundary`: a convex domain has a unique
  supporting hyperplane at each boundary point if and only if $\partial K$ is of class $C^1$.
- `IsLocallyHolderOnBoundary`, `isLocallyHolderOnBoundary_def`, `isLocallyHolderOnBoundary_iff`:
  local $\alpha$-Hölder regularity of an inward normal field along $\partial K$.
- `isC1AlphaHypersurfaceBoundary_iff_unique_locallyHolder_inwardNormal`: for a closed convex
  domain and $\alpha > 0$, $\partial K$ is $C^{1,\alpha}$ if and only if the inward
  supporting unit normal is unique and locally $\alpha$-Hölder continuous on $\partial K$.
- `exists_normalized_c1Alpha_chart`: existence of a normalized $C^{1,\alpha}$ chart at any
  boundary point with $f(0) = 0$, $\nabla f(0) = 0$, $0 \le f \le m < M$ on $\overline{B}(0, r)$,
  and $\alpha$-Hölder $\nabla f$ on $B(0, 2r)$.

## Source correspondence

- Section 2 (`\label{prop 2}`, lines 371–410):
  `unique_supportingHyperplane_iff_isC1HypersurfaceBoundary`.
- Section 2 (`\label{prop 5}`, lines 412–434): `IsLocallyHolderOnBoundary`,
  `isC1AlphaHypersurfaceBoundary_iff_unique_locallyHolder_inwardNormal`.
- Section 3 (`\eqref{eq6}`–`\eqref{eq7}`, lines 557–581): `exists_normalized_c1Alpha_chart`.
-/

public section
open scoped InnerProductSpace Pointwise Topology
namespace Papers.arxiv_2610_36238

/-! ### 1. $C^1$ Convex Boundary Characterization -/

private theorem hasBoundaryChartAt_closure_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexDomain K) {x v : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} :
    HasBoundaryChartAt (closure K) x v R M Φ f ↔ HasBoundaryChartAt K x v R M Φ f := by
  rw [hasBoundaryChartAt_iff, hasBoundaryChartAt_iff,
    convex_frontier_closure_eq_frontier hK, closure_closure]

private theorem inwardNormal_of_convexChart_subgradient {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {x v : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hchart : HasBoundaryChartAt K x v R M Φ f)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ Metric.ball 0 R)
    {g : EuclideanSpace ℝ (Fin (n - 1))}
    (hg : ∀ z' ∈ Metric.ball 0 R, f y' + ⟪z' - y', g⟫_ℝ ≤ f z') :
    let c : ℝ := (1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))
    IsInwardUnitNormal K (x + Φ (WithLp.toLp 2 (y', f y')))
      (Φ (WithLp.toLp 2 (-c • g, c))) := by
  rcases isClosedConvexDomain_iff.mp hK with ⟨hK_cl, hK_conv, _⟩
  rcases hasBoundaryChartAt_iff.mp hchart with ⟨hv_sph, _, _, _, _, _⟩
  intro c
  set p := x + Φ (WithLp.toLp 2 (y', f y'))
  set ν := Φ (WithLp.toLp 2 (-c • g, c))
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 * (‖g‖ ^ 2 + 1) = 1 := by
    have h1 : 0 < 1 + ‖g‖ ^ 2 := by positivity
    have hpow : c ^ 2 = (1 + ‖g‖ ^ 2) ^ (-1 : ℝ) := by
      have : ((1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) = (1 + ‖g‖ ^ 2) ^ (-1 : ℝ) := by
        rw [← Real.rpow_mul h1.le]; norm_num
      simpa only [c, Real.rpow_two] using this
    rw [hpow, Real.rpow_neg_one]
    field_simp [h1.ne']
    ring
  have hν_norm : ‖ν‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Φ.norm_map,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, neg_smul, norm_neg,
      norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
    nlinarith [sq_nonneg ‖g‖]
  have hp_mem : p ∈ K := hK_cl.frontier_subset (hchart.mem_frontier hy')
  have hsub_loc : ∃ δ > 0, ∀ w ∈ K ∩ Metric.ball p δ, 0 ≤ ⟪w - p, ν⟫_ℝ := by
    have hc_mem : p ∈ openCylinder x v R M :=
      ((Set.ext_iff.mp hchart.openCylinder_inter_frontier p).mpr ⟨y', hy', rfl⟩).1
    have hopen : openCylinder x v R M ∈ 𝓝 p :=
      (isOpen_openCylinder (by simpa using hv_sph)).mem_nhds hc_mem
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hopen
    refine ⟨δ, hδ, fun w ⟨hwK, hwδ⟩ ↦ ?_⟩
    have hw_cyl : w ∈ openCylinder x v R M ∩ closure K :=
      ⟨hδ_sub hwδ, subset_closure hwK⟩
    rw [hchart.openCylinder_inter_closure] at hw_cyl
    rcases hw_cyl with ⟨z', hz', t, ⟨hft, _⟩, hzw⟩
    have hwp : w - p = Φ (WithLp.toLp 2 (z' - y', t - f y')) := by
      rw [← hzw]; simp only [p, add_sub_add_left_eq_sub, ← map_sub]; congr 1
    rw [hwp, Φ.inner_map_map, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsubg := hg z' hz'
    have hine : -⟪z' - y', g⟫_ℝ + (t - f y') ≥ 0 := by linarith
    have hmul : 0 ≤ c * (-⟪z' - y', g⟫_ℝ + (t - f y')) := mul_nonneg hc_pos.le hine
    rw [inner_smul_right]
    linarith
  rw [isInwardUnitNormal_iff]
  refine ⟨by simpa [Metric.mem_sphere] using hν_norm, fun w hwK ↦ ?_⟩
  obtain ⟨δ, hδ, hloc⟩ := hsub_loc
  rcases eq_or_ne w p with rfl | hne
  · simp
  · have hpos : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let θ : ℝ := min 1 ((δ / 2) / ‖w - p‖)
    have hθ_pos : 0 < θ := lt_min one_pos (by positivity)
    have hθ_le : θ ≤ 1 := min_le_left _ _
    let wθ : EuclideanSpace ℝ (Fin n) := p + θ • (w - p)
    have hwθ_K : wθ ∈ K := by
      have heq : wθ = (1 - θ) • p + θ • w := by simp [wθ, sub_smul, smul_sub]; abel
      rw [heq]; exact hK_conv hp_mem hwK (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring)
    have hwθ_ball : wθ ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, show wθ - p = θ • (w - p) by simp [wθ],
        norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have h1 : θ * ‖w - p‖ ≤ ((δ / 2) / ‖w - p‖) * ‖w - p‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      linarith
    have hge := hloc wθ ⟨hwθ_K, hwθ_ball⟩
    rw [show wθ - p = θ • (w - p) by simp [wθ], inner_smul_left] at hge
    exact nonneg_of_mul_nonneg_right hge hθ_pos

private theorem chart_subgradient_of_inwardNormal {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {x v : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hchart : HasBoundaryChartAt K x v R M Φ f)
    (hf_conv : ConvexOn ℝ (Metric.ball 0 R) f)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ Metric.ball 0 R)
    {ν : EuclideanSpace ℝ (Fin n)}
    (hν : IsInwardUnitNormal K (x + Φ (WithLp.toLp 2 (y', f y'))) ν) :
    let q := Φ.symm ν
    0 < q.snd ∧
      (∀ z' ∈ Metric.ball 0 R, f y' + ⟪z' - y', (-q.snd⁻¹) • q.fst⟫_ℝ ≤ f z') := by
  intro q
  set p := x + Φ (WithLp.toLp 2 (y', f y'))
  have hν_cl : IsInwardUnitNormal (closure K) p ν := isInwardUnitNormal_closure_iff.mpr hν
  have hf_lt : f y' < M := (abs_lt.mp (hchart.abs_lt hy')).2
  let t₀ : ℝ := (f y' + M) / 2
  have hpt₀ : x + Φ (WithLp.toLp 2 (y', t₀)) ∈ interior (closure K) := by
    obtain ⟨δ, hδ, hδ_ball⟩ : ∃ δ > 0, Metric.ball y' δ ⊆ Metric.ball 0 R :=
      Metric.isOpen_iff.mp Metric.isOpen_ball y' hy'
    have hf_cont : ContinuousAt f y' :=
      (hf_conv.continuousOn Metric.isOpen_ball).continuousAt (Metric.isOpen_ball.mem_nhds hy')
    obtain ⟨δ', hδ', hf_near⟩ :=
      Metric.continuousAt_iff.mp hf_cont ((M - f y') / 4) (by linarith)
    let r' := min δ δ'
    have hr' : 0 < r' := lt_min hδ hδ'
    have hcyl_in : ∀ w, dist w (x + Φ (WithLp.toLp 2 (y', t₀))) < min r' ((M - f y') / 4) →
        w ∈ openCylinder x v R M ∩ closure K := by
      intro w hw
      set pw := Φ.symm (w - x)
      have hpw_dist : ‖pw - WithLp.toLp 2 (y', t₀)‖ < min r' ((M - f y') / 4) := by
        have heq : Φ.symm (w - x) - WithLp.toLp 2 (y', t₀) =
            Φ.symm (w - (x + Φ (WithLp.toLp 2 (y', t₀)))) := by
          rw [map_sub, map_sub, map_add, Φ.symm_apply_apply]; abel
        rw [show pw = Φ.symm (w - x) from rfl, heq, Φ.symm.norm_map]
        simpa [dist_eq_norm] using hw
      have hfst : dist pw.fst y' < r' := by
        have h1 : ‖pw.fst - y'‖ ≤ ‖pw - WithLp.toLp 2 (y', t₀)‖ := by
          have : ‖pw.fst - y'‖ ^ 2 ≤ ‖pw - WithLp.toLp 2 (y', t₀)‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
              Real.norm_eq_abs, sq_abs]
            linarith [sq_nonneg (pw.snd - t₀)]
          exact le_of_sq_le_sq this (norm_nonneg _)
        exact (h1.trans_lt hpw_dist).trans_le (min_le_left _ _)
      have hsnd : |pw.snd - t₀| < (M - f y') / 4 := by
        have h1 : |pw.snd - t₀| ≤ ‖pw - WithLp.toLp 2 (y', t₀)‖ := by
          have : |pw.snd - t₀| ^ 2 ≤ ‖pw - WithLp.toLp 2 (y', t₀)‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
              Real.norm_eq_abs, sq_abs]
            linarith [sq_nonneg ‖pw.fst - y'‖]
          exact le_of_sq_le_sq this (norm_nonneg _)
        exact (h1.trans_lt hpw_dist).trans_le (min_le_right _ _)
      have hpw_fst_mem : pw.fst ∈ Metric.ball 0 R := hδ_ball (hfst.trans_le (min_le_left _ _))
      have hf_diff := Real.dist_eq (f pw.fst) (f y') ▸
        hf_near (hfst.trans_le (min_le_right _ _))
      have hle_snd : f pw.fst ≤ pw.snd := by
        have h1 := (abs_lt.mp hf_diff).2
        have h2 := (abs_lt.mp hsnd).1
        simp only [t₀] at h2
        linarith
      have hlt_M : pw.snd < M := by
        have h2 := (abs_lt.mp hsnd).2
        simp only [t₀] at h2
        linarith
      have hw_eq : w = x + Φ (WithLp.toLp 2 (pw.fst, pw.snd)) := by
        have : WithLp.toLp 2 (pw.fst, pw.snd) = pw := WithLp.ofLp_injective 2 rfl
        rw [this]; simp [pw]
      rw [hw_eq]
      exact ⟨(Set.ext_iff.mp hchart.openCylinder_inter_closure _).mpr
        ⟨pw.fst, hpw_fst_mem, pw.snd, ⟨hle_snd, hlt_M⟩, rfl⟩ |>.1,
        hchart.mem_closure hpw_fst_mem hle_snd hlt_M⟩
    refine interior_maximal (fun w hw ↦ (hcyl_in w hw).2) Metric.isOpen_ball ?_
    exact Metric.mem_ball_self (lt_min hr' (by linarith))
  have hq_pos : 0 < q.snd := by
    have hpos := isInwardUnitNormal_mem_interior_pos hν_cl hpt₀
    have hdiff : x + Φ (WithLp.toLp 2 (y', t₀)) - p =
        Φ (WithLp.toLp 2 (0, t₀ - f y')) := by
      simp only [p, add_sub_add_left_eq_sub, ← map_sub]
      congr 1; exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    rw [hdiff, show ν = Φ q by simp [q], Φ.inner_map_map, WithLp.prod_inner_apply] at hpos
    simp only [inner_zero_left, zero_add, RCLike.inner_apply, conj_trivial] at hpos
    change 0 < q.snd * (t₀ - f y') at hpos
    have ht_pos : 0 < t₀ - f y' := by simp only [t₀]; linarith
    exact pos_of_mul_pos_left hpos ht_pos.le
  refine ⟨hq_pos, fun z' hz' ↦ ?_⟩
  have hge := (isInwardUnitNormal_iff.mp hν_cl).2 _
    (hchart.mem_closure hz' le_rfl (abs_lt.mp (hchart.abs_lt hz')).2)
  have hdiff : x + Φ (WithLp.toLp 2 (z', f z')) - p =
      Φ (WithLp.toLp 2 (z' - y', f z' - f y')) := by
    simp only [p, add_sub_add_left_eq_sub, ← map_sub]; congr 1
  rw [hdiff, show ν = Φ q by simp [q], Φ.inner_map_map, WithLp.prod_inner_apply] at hge
  simp only [RCLike.inner_apply, conj_trivial] at hge
  change 0 ≤ ⟪z' - y', q.fst⟫_ℝ + q.snd * (f z' - f y') at hge
  have hdiv := div_nonneg hge hq_pos.le
  rw [add_div, mul_div_cancel_left₀ _ hq_pos.ne'] at hdiv
  rw [inner_smul_right]
  have hmul : q.snd⁻¹ * ⟪z' - y', q.fst⟫_ℝ = ⟪z' - y', q.fst⟫_ℝ / q.snd := by ring
  linarith

private theorem inwardNormal_of_hasGradientAt_chart {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {x v : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hchart : HasBoundaryChartAt K x v R M Φ f)
    (hf_conv : ConvexOn ℝ (Metric.ball 0 R) f)
    {y' g : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ Metric.ball 0 R)
    (hg : HasGradientAt f g y') :
    let c : ℝ := (1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))
    IsInwardUnitNormal K (x + Φ (WithLp.toLp 2 (y', f y')))
      (Φ (WithLp.toLp 2 (-c • g, c))) := by
  classical
  have hsub : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (n - 1))))
      (fun z' ↦ if z' ∈ Metric.ball 0 R then (f z' : EReal) else ⊤) y' := by
    have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ |
        (if p.1 ∈ Metric.ball 0 R then (f p.1 : EReal) else ⊤) ≤ p.2} :=
      TauCeti.convexOn_iff_convex_epigraph_ite.mp hf_conv
    have hbot : ∀ z', (if z' ∈ Metric.ball 0 R then (f z' : EReal) else ⊤) ≠ ⊥ :=
      TauCeti.ite_ne_bot
    have hy_ne : (if y' ∈ Metric.ball 0 R then (f y' : EReal) else ⊤) ≠ ⊤ := by simp [hy']
    have heq : (fun z' ↦ ((if z' ∈ Metric.ball 0 R then (f z' : EReal) else ⊤)).toReal) =ᶠ[𝓝 y']
        f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z' hz'
      simp [hz']
    have hd : DifferentiableAt ℝ
        (fun z' ↦ ((if z' ∈ Metric.ball 0 R then (f z' : EReal) else ⊤)).toReal) y' :=
      (hg.congr_of_eventuallyEq heq).differentiableAt
    have hgrad := TauCeti.gradient_toReal_mem_subdifferential hepi hbot hy_ne hd
    rwa [(hg.congr_of_eventuallyEq heq).gradient] at hgrad
  have hsub' := (TauCeti.mem_subdifferential_ite_iff _ hy').mp hsub
  exact inwardNormal_of_convexChart_subgradient hK hchart hy' fun z' hz' ↦ by
    simpa only [innerₗ_apply_apply] using hsub' z' hz'

private theorem unique_subgradient_chart_implies_c1 {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    (huniq : ∀ p ∈ frontier K, ∃! ν, IsInwardUnitNormal K p ν)
    {x v : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hchart : HasBoundaryChartAt K x v R M Φ f)
    (hf_conv : ConvexOn ℝ (Metric.ball 0 R) f) :
    ContDiffOn ℝ 1 f (Metric.ball 0 R) := by
  classical
  let F : EuclideanSpace ℝ (Fin (n - 1)) → EReal :=
    fun z' ↦ if z' ∈ Metric.ball 0 R then (f z' : EReal) else ⊤
  have hF_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | F p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hf_conv
  have hF_bot : ∀ z', F z' ≠ ⊥ := TauCeti.ite_ne_bot
  have hF_dom : {z' | F z' ≠ ⊤} = Metric.ball 0 R := TauCeti.setOf_ite_ne_top
  have hF_sub : ∀ y' ∈ Metric.ball 0 R,
      ∃ g, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (n - 1)))) F y' = {g} := by
    intro y' hy'
    obtain ⟨g, hg⟩ := TauCeti.nonempty_subdifferential_of_mem_interior hF_conv hF_bot
      (by rwa [hF_dom, Metric.isOpen_ball.interior_eq])
    refine ⟨g, Set.eq_singleton_iff_unique_mem.mpr ⟨hg, fun g' hg' ↦ ?_⟩⟩
    have hng := inwardNormal_of_convexChart_subgradient hK hchart hy'
      (fun z' hz' ↦ by
        have hsub := (TauCeti.mem_subdifferential_ite_iff _ hy').mp hg z' hz'
        simpa only [F, innerₗ_apply_apply] using hsub)
    have hng' := inwardNormal_of_convexChart_subgradient hK hchart hy'
      (fun z' hz' ↦ by
        have hsub := (TauCeti.mem_subdifferential_ite_iff _ hy').mp hg' z' hz'
        simpa only [F, innerₗ_apply_apply] using hsub)
    obtain ⟨ν, -, hν_uniq⟩ := huniq _ (hchart.mem_frontier hy')
    have heq := (hν_uniq _ hng').trans (hν_uniq _ hng).symm
    have heq' := congrArg Φ.symm heq
    simp only [LinearIsometryEquiv.symm_apply_apply] at heq'
    have hsnd : (1 + ‖g'‖ ^ 2) ^ (-(1 / 2 : ℝ)) = (1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      simpa using congrArg WithLp.snd heq'
    have hfst : -((1 + ‖g'‖ ^ 2) ^ (-(1 / 2 : ℝ))) • g' =
        -((1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))) • g := by
      simpa using congrArg WithLp.fst heq'
    rw [hsnd] at hfst
    have hc_ne : ((1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))) ≠ 0 := by positivity
    exact smul_right_injective _ (neg_ne_zero.mpr hc_ne) hfst
  let G : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun y' ↦ if hy' : y' ∈ Metric.ball 0 R then Classical.choose (hF_sub y' hy') else 0
  have hG_mem : ∀ y' ∈ Metric.ball 0 R,
      G y' ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (n - 1)))) F y' := by
    intro y' hy'
    dsimp only [G]
    split_ifs
    exact (Set.ext_iff.mp (Classical.choose_spec (hF_sub y' hy')) _).mpr (Set.mem_singleton _)
  have hG_uniq : ∀ y' ∈ Metric.ball 0 R, ∀ g,
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (n - 1)))) F y' → g = G y' := by
    intro y' hy' g hg
    dsimp only [G]
    split_ifs
    rw [Classical.choose_spec (hF_sub y' hy')] at hg
    exact Set.mem_singleton_iff.mp hg
  have hG_cont : ContinuousOn G (Metric.ball 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u y hu_tend
    obtain ⟨r, hr, hyr⟩ : ∃ r > 0, Metric.closedBall (y : EuclideanSpace ℝ (Fin (n - 1))) r ⊆
        Metric.ball 0 R :=
      Metric.nhds_basis_closedBall.mem_iff.mp (Metric.isOpen_ball.mem_nhds y.2)
    have hK_comp : IsCompact (Metric.closedBall (y : EuclideanSpace ℝ (Fin (n - 1))) r) :=
      isCompact_closedBall _ _
    have hK_sub : Metric.closedBall (y : EuclideanSpace ℝ (Fin (n - 1))) r ⊆
        interior {z' | F z' ≠ ⊤} := by
      rwa [hF_dom, Metric.isOpen_ball.interior_eq]
    obtain ⟨B, hB⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hF_conv hF_bot hK_comp hK_sub
    have hbound : ∀ᶠ k in Filter.atTop, ‖G (u k)‖ ≤ B := by
      have hu_ball : ∀ᶠ k in Filter.atTop,
          (u k : EuclideanSpace ℝ (Fin (n - 1))) ∈
            Metric.closedBall (y : EuclideanSpace ℝ (Fin (n - 1))) r :=
        (continuous_subtype_val.tendsto y).comp hu_tend (Metric.closedBall_mem_nhds _ hr)
      filter_upwards [hu_ball] with k hk
      exact hB (u k) hk (G (u k)) (hG_mem _ (u k).2)
    have hgraph_closed : IsClosed
        {z : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)) |
          z.1 ∈ Metric.closedBall (y : EuclideanSpace ℝ (Fin (n - 1))) r ∧
            z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (n - 1)))) F z.1} :=
      TauCeti.isClosed_setOf_mem_subdifferential hF_bot Metric.isClosed_closedBall
        (hK_sub.trans interior_subset)
        ((TauCeti.convexOn_toReal hF_conv hF_bot).continuousOn_interior.mono hK_sub)
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hsub_ball : ∀ᶠ k in Filter.atTop,
        (u (ns k) : EuclideanSpace ℝ (Fin (n - 1))) ∈
          Metric.closedBall (y : EuclideanSpace ℝ (Fin (n - 1))) r :=
      hns.eventually ((continuous_subtype_val.tendsto y).comp hu_tend
        (Metric.closedBall_mem_nhds _ hr))
    have hsub_bound : ∀ᶠ k in Filter.atTop, G (u (ns k)) ∈ Metric.closedBall (0 : _) B := by
      filter_upwards [hns.eventually hbound] with k hk
      simpa [Metric.mem_closedBall, dist_zero_right] using hk
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hsub_ball.and hsub_bound)
    let seq : ℕ → EuclideanSpace ℝ (Fin (n - 1)) := fun k ↦ G (u (ns (k + k₀)))
    have hseq_mem : ∀ k, seq k ∈ Metric.closedBall (0 : _) B := fun k ↦ (hk₀ _ (by omega)).2
    obtain ⟨g₀, hg₀, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) B).tendsto_subseq hseq_mem
    have hadd_top : Filter.Tendsto (fun k : ℕ ↦ φ k + k₀) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ (hφ_mono.id_le k).trans (Nat.le_add_right _ _))
        Filter.tendsto_id
    have hpair_tend : Filter.Tendsto (fun k ↦ ((u (ns (φ k + k₀)) : EuclideanSpace ℝ (Fin (n - 1))),
        seq (φ k))) Filter.atTop (𝓝 ((y : EuclideanSpace ℝ (Fin (n - 1))), g₀)) :=
      ((continuous_subtype_val.tendsto y).comp hu_tend |>.comp (hns.comp hadd_top)).prodMk_nhds
        hφ_tend
    have hpair_mem : ∀ k,
        ((u (ns (φ k + k₀)) : EuclideanSpace ℝ (Fin (n - 1))), seq (φ k)) ∈
          {z : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)) |
            z.1 ∈ Metric.closedBall (y : EuclideanSpace ℝ (Fin (n - 1))) r ∧
              z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (n - 1)))) F z.1} :=
      fun k ↦ ⟨(hk₀ _ (by omega)).1, hG_mem _ (u _).2⟩
    have hlim_mem := hgraph_closed.mem_of_tendsto hpair_tend (Filter.Eventually.of_forall hpair_mem)
    have hg₀_eq : g₀ = G y := hG_uniq y y.2 g₀ hlim_mem.2
    refine ⟨fun k ↦ φ k + k₀, ?_⟩
    simpa [seq, hg₀_eq, Function.comp_def] using hφ_tend
  have hgrad : ∀ y' ∈ Metric.ball 0 R, HasGradientAt f (G y') y' := by
    intro y' hy'
    have hcontAt : ContinuousAt G y' := hG_cont.continuousAt (Metric.isOpen_ball.mem_nhds hy')
    have hmem_ev : ∀ᶠ z' in 𝓝 y',
        G z' ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (n - 1)))) F z' :=
      (Metric.isOpen_ball.eventually_mem hy').mono fun z' hz' ↦ hG_mem z' hz'
    have htoReal := TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient hcontAt hmem_ev
    have heq : (fun z' ↦ (F z').toReal) =ᶠ[𝓝 y'] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z' hz'
      dsimp only [F]
      simp [hz']
    exact htoReal.congr_of_eventuallyEq heq.symm
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun y' hy' ↦ (hgrad y' hy').differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  have hfderiv : Set.EqOn (fderiv ℝ f) (fun y' ↦ InnerProductSpace.toDual ℝ _ (G y'))
      (Metric.ball 0 R) := by
    intro y' hy'
    exact ((hgrad y' hy').hasFDerivAt.fderiv).trans rfl
  exact ((InnerProductSpace.toDual ℝ _).continuous.comp_continuousOn hG_cont).congr hfderiv

/-- A convex domain $K \subseteq \mathbb{R}^n$ has a unique supporting hyperplane at every boundary
point if and only if $\partial K$ is a $C^1$ hypersurface. -/
theorem unique_supportingHyperplane_iff_isC1HypersurfaceBoundary {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexDomain K) :
    (∀ x ∈ frontier K, ∃! H, IsSupportingHyperplane K x H) ↔ IsC1HypersurfaceBoundary K := by
  constructor
  · intro huniq
    have huniq_cl : ∀ x ∈ frontier (closure K), ∃! ν, IsInwardUnitNormal (closure K) x ν := by
      intro x hx
      rw [convex_frontier_closure_eq_frontier hK] at hx
      obtain ⟨ν, hν, hν_u⟩ :=
        (existsUnique_supportingHyperplane_iff_existsUnique_inwardUnitNormal hK).mp (huniq x hx)
      exact ⟨ν, isInwardUnitNormal_closure_iff.mpr hν,
        fun ν' hν' ↦ hν_u ν' (isInwardUnitNormal_closure_iff.mp hν')⟩
    rw [isC1HypersurfaceBoundary_iff]
    intro x hx
    have hx_cl : x ∈ frontier (closure K) := by rwa [convex_frontier_closure_eq_frontier hK]
    obtain ⟨v, R, M, Φ, f, _, hchart_cl, hf_conv⟩ :=
      exists_convex_boundaryChartAt hK.isClosedConvexDomain_closure hx_cl
    have hf_c1 : ContDiffOn ℝ 1 f (Metric.ball 0 R) :=
      unique_subgradient_chart_implies_c1 hK.isClosedConvexDomain_closure huniq_cl hchart_cl hf_conv
    exact ⟨v, R, M, Φ, f, (hasBoundaryChartAt_closure_iff hK).mp hchart_cl, hf_c1⟩
  · intro hc1 x hx
    refine (existsUnique_supportingHyperplane_iff_existsUnique_inwardUnitNormal hK).mpr ?_
    obtain ⟨v, R, M, Φ, f, hchart, hf_c1⟩ := (isC1HypersurfaceBoundary_iff.mp hc1) x hx
    rcases hasBoundaryChartAt_iff.mp hchart with ⟨_, hR_pos, _, _, _, _⟩
    have h0_ball : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball 0 R :=
      Metric.mem_ball_self hR_pos
    have hf_diff : DifferentiableAt ℝ f 0 :=
      (hf_c1.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds h0_ball)
    have hf_grad : HasGradientAt f (gradient f 0) 0 := hf_diff.hasGradientAt
    have hconv_cl : IsClosedConvexDomain (closure K) := hK.isClosedConvexDomain_closure
    have hK_conv := (isConvexDomain_iff.mp hK).1
    have hchart_cl : HasBoundaryChartAt (closure K) x v R M Φ f :=
      (hasBoundaryChartAt_closure_iff hK).mpr hchart
    have hmem_fr0 : x + Φ (WithLp.toLp 2 (0, f 0)) = x := by
      rw [hchart.apply_zero hx]; simp
    have hcl_epi : ∀ y' ∈ Metric.ball 0 R, ∀ z' ∈ Metric.ball 0 R,
        f y' + ⟪z' - y', gradient f y'⟫_ℝ ≤ f z' := by
      intro y' hy' z' hz'
      have hy'_diff : DifferentiableAt ℝ f y' :=
        (hf_c1.differentiableOn (by norm_num)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hy')
      have hseg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
          (fun t : ℝ ↦ f (AffineMap.lineMap y' z' t)) := by
        refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
        set w₁ := AffineMap.lineMap y' z' t₁
        set w₂ := AffineMap.lineMap y' z' t₂
        have hw₁ : w₁ ∈ Metric.ball 0 R :=
          (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R).lineMap_mem hy' hz' ht₁
        have hw₂ : w₂ ∈ Metric.ball 0 R :=
          (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R).lineMap_mem hy' hz' ht₂
        have hlt_M₁ : f w₁ < M := (abs_lt.mp (hchart.abs_lt hw₁)).2
        have hlt_M₂ : f w₂ < M := (abs_lt.mp (hchart.abs_lt hw₂)).2
        have hp₁ := hchart.mem_closure hw₁ le_rfl hlt_M₁
        have hp₂ := hchart.mem_closure hw₂ le_rfl hlt_M₂
        have hcomb_K : x + Φ (WithLp.toLp 2 (a • w₁ + b • w₂, a * f w₁ + b * f w₂)) ∈
            closure K := by
          have heq : x + Φ (WithLp.toLp 2 (a • w₁ + b • w₂, a * f w₁ + b * f w₂)) =
              a • (x + Φ (WithLp.toLp 2 (w₁, f w₁))) +
                b • (x + Φ (WithLp.toLp 2 (w₂, f w₂))) := by
            have hx_eq : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
            have hlin : WithLp.toLp 2 (a • w₁ + b • w₂, a * f w₁ + b * f w₂) =
                a • WithLp.toLp 2 (w₁, f w₁) + b • WithLp.toLp 2 (w₂, f w₂) :=
              WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [smul_eq_mul]))
            rw [hlin, map_add, map_smul, map_smul]
            conv_lhs => lhs; rw [hx_eq]
            simp only [smul_add]; abel
          rw [heq]; exact hK_conv.closure hp₁ hp₂ ha hb hab
        have hmem_w : a • w₁ + b • w₂ ∈ Metric.ball 0 R :=
          (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) hw₁ hw₂ ha hb hab
        have hlt_M_comb : a * f w₁ + b * f w₂ < M := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · rw [zero_add] at hab; subst hab; simp [hlt_M₂]
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · rw [add_zero] at hab; subst hab; simp [hlt_M₁]
            · calc a * f w₁ + b * f w₂ < a * M + b * M :=
                    add_lt_add (mul_lt_mul_of_pos_left hlt_M₁ ha_pos)
                      (mul_lt_mul_of_pos_left hlt_M₂ hb_pos)
                _ = (a + b) * M := by ring
                _ = M := by rw [hab, one_mul]
        have hge_neg_M : -M < a * f w₁ + b * f w₂ := by
          have h1 : -M < f w₁ := (abs_lt.mp (hchart.abs_lt hw₁)).1
          have h2 : -M < f w₂ := (abs_lt.mp (hchart.abs_lt hw₂)).1
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · rw [zero_add] at hab; subst hab; simp [h2]
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · rw [add_zero] at hab; subst hab; simp [h1]
            · calc -M = (a + b) * (-M) := by rw [hab, one_mul]
                _ = a * (-M) + b * (-M) := by ring
                _ < a * f w₁ + b * f w₂ :=
                    add_lt_add (mul_lt_mul_of_pos_left h1 ha_pos)
                      (mul_lt_mul_of_pos_left h2 hb_pos)
        have hcyl_mem : x + Φ (WithLp.toLp 2 (a • w₁ + b • w₂, a * f w₁ + b * f w₂)) ∈
            openCylinder x v R M ∩ closure K := by
          refine ⟨hchart.mem_openCylinder_iff.mpr ?_, hcomb_K⟩
          have hw_norm : ‖a • w₁ + b • w₂‖ < R := by
            simpa [Metric.mem_ball, dist_zero_right] using hmem_w
          simpa using ⟨hw_norm, abs_lt.mpr ⟨hge_neg_M, hlt_M_comb⟩⟩
        rw [hchart.openCylinder_inter_closure] at hcyl_mem
        rcases hcyl_mem with ⟨w', _, t', ht', hweq⟩
        have hpeq := Φ.injective (add_left_cancel hweq)
        have hw'_eq : w' = a • w₁ + b • w₂ := by simpa using congrArg WithLp.fst hpeq
        have ht'_eq : t' = a * f w₁ + b * f w₂ := by simpa using congrArg WithLp.snd hpeq
        have hline : AffineMap.lineMap y' z' (a • t₁ + b • t₂) = a • w₁ + b • w₂ := by
          simp only [w₁, w₂, AffineMap.lineMap_apply_module, smul_eq_mul]
          have : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
            calc 1 - (a * t₁ + b * t₂) = (a + b) - (a * t₁ + b * t₂) := by rw [hab]
              _ = a * (1 - t₁) + b * (1 - t₂) := by ring
          rw [this]
          simp [add_smul, mul_smul]; abel
        change f (AffineMap.lineMap y' z' (a • t₁ + b • t₂)) ≤ a • f w₁ + b • f w₂
        rw [hline, ← hw'_eq]
        simp only [smul_eq_mul]
        rw [← ht'_eq]
        exact ht'.1
      have hderiv : HasDerivAt (fun t : ℝ ↦ f (AffineMap.lineMap y' z' t))
          ⟪z' - y', gradient f y'⟫_ℝ 0 := by
        have hd0 : HasFDerivAt f (fderiv ℝ f y') (AffineMap.lineMap y' z' (0 : ℝ)) := by
          rw [AffineMap.lineMap_apply_zero]; exact hy'_diff.hasFDerivAt
        have hcomp : HasDerivAt (fun t : ℝ ↦ f (AffineMap.lineMap y' z' t))
            ((fderiv ℝ f y') (z' - y')) 0 :=
          HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd0 AffineMap.hasDerivAt_lineMap
        have hval : fderiv ℝ f y' (z' - y') = ⟪z' - y', gradient f y'⟫_ℝ := by
          rw [← toDual_gradient (𝕜 := ℝ),
            InnerProductSpace.toDual_apply_apply, real_inner_comm]
        rwa [hval] at hcomp
      have hslope := hseg_conv.le_slope_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
      rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
        sub_zero, div_one] at hslope
      linarith
    have hf_conv : ConvexOn ℝ (Metric.ball 0 R) f := by
      refine ⟨convex_ball 0 R, fun y' hy' z' hz' a b ha hb hab ↦ ?_⟩
      set m' := a • y' + b • z'
      have hm' : m' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
        (convex_ball 0 R) hy' hz' ha hb hab
      have h1 := hcl_epi m' hm' y' hy'
      have h2 := hcl_epi m' hm' z' hz'
      have hlin : a * ⟪y' - m', gradient f m'⟫_ℝ + b * ⟪z' - m', gradient f m'⟫_ℝ = 0 := by
        have hsum0 : a • (y' - m') + b • (z' - m') = 0 := by
          calc a • (y' - m') + b • (z' - m')
              = (a • y' + b • z') - (a + b) • m' := by
                simp only [smul_sub, add_smul]; abel
            _ = 0 := by rw [hab, one_smul]; exact sub_self m'
        rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hsum0,
          inner_zero_left]
      simp only [smul_eq_mul]
      have h1' := mul_le_mul_of_nonneg_left h1 ha
      have h2' := mul_le_mul_of_nonneg_left h2 hb
      have hf_eq : f m' = a * f m' + b * f m' := by rw [← add_mul, hab, one_mul]
      linarith
    let c₀ : ℝ := (1 + ‖gradient f 0‖ ^ 2) ^ (-(1 / 2 : ℝ))
    let ν₀ : EuclideanSpace ℝ (Fin n) := Φ (WithLp.toLp 2 (-c₀ • gradient f 0, c₀))
    have hν₀_cl : IsInwardUnitNormal (closure K) x ν₀ := by
      have hsub0 : ∀ z' ∈ Metric.ball 0 R, f 0 + ⟪z' - 0, gradient f 0⟫_ℝ ≤ f z' := fun z' hz' ↦ by
        simpa only [sub_zero] using hcl_epi 0 h0_ball z' hz'
      have := inwardNormal_of_convexChart_subgradient hconv_cl hchart_cl h0_ball hsub0
      rwa [hmem_fr0] at this
    have hν₀ : IsInwardUnitNormal K x ν₀ := isInwardUnitNormal_closure_iff.mp hν₀_cl
    refine ⟨ν₀, hν₀, fun ν hν ↦ ?_⟩
    have hsub := chart_subgradient_of_inwardNormal hchart hf_conv h0_ball (by rwa [hmem_fr0])
    set q := Φ.symm ν
    have hq_pos : 0 < q.snd := hsub.1
    have hq_sub : ∀ z' ∈ Metric.ball 0 R, f 0 + ⟪z' - 0, (-q.snd⁻¹) • q.fst⟫_ℝ ≤ f z' := hsub.2
    have hline_min : ∀ z' ∈ Metric.ball 0 R,
        ⟪z' - 0, (-q.snd⁻¹) • q.fst - gradient f 0⟫_ℝ ≤ f z' - f 0 - ⟪z' - 0, gradient f 0⟫_ℝ :=
      fun z' hz' ↦ by rw [inner_sub_right]; linarith [hq_sub z' hz']
    have hgrad_eq : (-q.snd⁻¹) • q.fst = gradient f 0 := by
      by_contra hne
      set d := (-q.snd⁻¹) • q.fst - gradient f 0
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hlo := (hasGradientAt_iff_isLittleO.mp hf_grad).bound (show 0 < ‖d‖ / 2 by positivity)
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hlo
      let t := min (R / (2 * ‖d‖)) (δ / (2 * ‖d‖))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have htd_ball : t • d ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have h1 : t ≤ R / (2 * ‖d‖) := min_le_left _ _
        have h2 : t * ‖d‖ ≤ R / 2 := (le_div_iff₀ hd_pos).mp
          (by linarith [show R / (2 * ‖d‖) = (R / 2) / ‖d‖ by ring])
        linarith
      have htd_δ : dist (t • d) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have h1 : t ≤ δ / (2 * ‖d‖) := min_le_right _ _
        have h2 : t * ‖d‖ ≤ δ / 2 := (le_div_iff₀ hd_pos).mp
          (by linarith [show δ / (2 * ‖d‖) = (δ / 2) / ‖d‖ by ring])
        linarith
      have h1 := hline_min (t • d) htd_ball
      have h2 := hδ_ball htd_δ
      simp only [sub_zero, Real.norm_eq_abs] at h1 h2
      have hinner_d : ⟪t • d, d⟫_ℝ = t * ‖d‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have habs : f (t • d) - f 0 - ⟪t • d, gradient f 0⟫_ℝ ≤ (‖d‖ / 2) * (t * ‖d‖) := by
        have h2' := (abs_le.mp h2).2
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_comm] at h2'
        linarith
      rw [hinner_d] at h1
      have htd_sq_pos : 0 < t * ‖d‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hd_pos)
      have hhalf : (‖d‖ / 2) * (t * ‖d‖) = (t * ‖d‖ ^ 2) / 2 := by ring
      linarith
    have hq_fst : q.fst = -q.snd • gradient f 0 := by
      have := congrArg (fun z ↦ (-q.snd) • z) hgrad_eq
      simp only [smul_smul, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hq_pos.ne', one_smul] at this
      exact this
    have hq_norm : ‖q‖ = 1 := by simp [q, hν.norm_eq_one]
    have hq_sq : q.snd ^ 2 * (1 + ‖gradient f 0‖ ^ 2) = 1 := by
      have := congrArg (fun x ↦ x ^ 2) hq_norm
      rw [one_pow, WithLp.prod_norm_sq_eq_of_L2, hq_fst, neg_smul, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hq_pos.le, mul_pow] at this
      linear_combination this
    have hq_snd : q.snd = c₀ := by
      have hsq_eq : q.snd ^ 2 = c₀ ^ 2 := by
        have hc₀_sq : c₀ ^ 2 * (1 + ‖gradient f 0‖ ^ 2) = 1 := by
          have hpos : 0 < 1 + ‖gradient f 0‖ ^ 2 := by positivity
          have hpow : c₀ ^ 2 = (1 + ‖gradient f 0‖ ^ 2) ^ (-1 : ℝ) := by
            have : ((1 + ‖gradient f 0‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) =
                (1 + ‖gradient f 0‖ ^ 2) ^ (-1 : ℝ) := by
              rw [← Real.rpow_mul hpos.le]; norm_num
            simpa only [c₀, Real.rpow_two] using this
          rw [hpow, Real.rpow_neg_one]
          exact inv_mul_cancel₀ hpos.ne'
        have hpos : 0 < 1 + ‖gradient f 0‖ ^ 2 := by positivity
        exact mul_right_cancel₀ hpos.ne' (hq_sq.trans hc₀_sq.symm)
      have hc₀_pos : 0 < c₀ := by positivity
      exact (sq_eq_sq₀ hq_pos.le hc₀_pos.le).mp hsq_eq
    have hq_eq : q = WithLp.toLp 2 (-c₀ • gradient f 0, c₀) :=
      WithLp.ofLp_injective 2 (Prod.ext
        (by change q.fst = -c₀ • gradient f 0; rw [hq_fst, hq_snd])
        hq_snd)
    calc ν = Φ q := (Φ.apply_symm_apply ν).symm
      _ = ν₀ := by rw [hq_eq]

/-! ### 2. $C^{1,\alpha}$ Convex Boundary Characterization -/

/-- Local $\alpha$-Hölder continuity of an inward normal field $\nu$ along $\partial K$. -/
def IsLocallyHolderOnBoundary {n : ℕ} (α : ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ frontier K, ∃ δ > 0, ∃ L > 0,
    ∀ y ∈ frontier K ∩ Metric.ball x δ, ∀ z ∈ frontier K ∩ Metric.ball x δ,
      ‖ν y - ν z‖ ≤ L * ‖y - z‖ ^ α

alias isLocallyHolderOnBoundary_def := IsLocallyHolderOnBoundary.eq_def

@[simp, grind =]
theorem isLocallyHolderOnBoundary_iff {n : ℕ} {α : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLocallyHolderOnBoundary α K ν ↔
      ∀ x ∈ frontier K, ∃ δ > 0, ∃ L > 0,
        ∀ y ∈ frontier K ∩ Metric.ball x δ, ∀ z ∈ frontier K ∩ Metric.ball x δ,
          ‖ν y - ν z‖ ≤ L * ‖y - z‖ ^ α := Iff.rfl

private noncomputable def normalLift {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
  ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) • WithLp.toLp 2 (-u, 1)

private theorem normalLift_eq_unit {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    let a : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (-u, 1)
    normalLift u = ‖a‖⁻¹ • a ∧ 1 ≤ ‖a‖ := by
  intro a
  have ha_sq : ‖a‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [a, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_one, one_pow]
    ring
  have ha1 : 1 ≤ ‖a‖ := by
    have : (1 : ℝ) ^ 2 ≤ ‖a‖ ^ 2 := by rw [ha_sq]; nlinarith [sq_nonneg ‖u‖]
    exact le_of_sq_le_sq this (norm_nonneg _)
  have ha_inv : ‖a‖⁻¹ = (1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
    rw [show ‖a‖ = Real.sqrt (1 + ‖u‖ ^ 2) from by
        rw [← Real.sqrt_sq (norm_nonneg _), ha_sq],
      Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  exact ⟨by rw [normalLift, ha_inv], ha1⟩

private theorem norm_normalLift_sub_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖normalLift u - normalLift v‖ ≤ ‖u - v‖ := by
  set a : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (-u, 1)
  set b : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (-v, 1)
  rcases normalLift_eq_unit u with ⟨hua, ha1⟩
  rcases normalLift_eq_unit v with ⟨hvb, hb1⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by dsimp only [a]; linarith)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by dsimp only [b]; linarith)
  have h1 : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2 ≤ ‖a‖ * ‖b‖ * ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (mul_le_mul ha1 hb1 zero_le_one (by linarith) |> fun h ↦
      by linarith)
  have hab : ‖a - b‖ = ‖u - v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.sub_fst, WithLp.sub_snd]
    dsimp only [a, b]
    rw [WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd,
      sub_self, norm_zero, neg_sub_neg, norm_sub_rev]
    ring
  have hsq : ‖normalLift u - normalLift v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [hua, hvb, ← hab]
    exact h1.trans (mul_norm_unit_sub_sq_le ha0 hb0)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private theorem norm_normalSlope_sub_le {n : ℕ} {c : ℝ} (hc : 0 < c)
    {z w : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hw1 : ‖w‖ ≤ 1) (hzc : c ≤ z.snd) (hwc : c ≤ w.snd) :
    ‖(-(z.snd⁻¹) • z.fst) - (-(w.snd⁻¹) • w.fst)‖ ≤ (2 / c ^ 2) * ‖z - w‖ := by
  have hz_pos : 0 < z.snd := hc.trans_le hzc
  have hw_pos : 0 < w.snd := hc.trans_le hwc
  have hfst_le : ‖z.fst - w.fst‖ ≤ ‖z - w‖ := by
    have : ‖z.fst - w.fst‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (z.snd - w.snd)]
    exact le_of_sq_le_sq this (norm_nonneg _)
  have hsnd_le : |z.snd - w.snd| ≤ ‖z - w‖ := by
    have : |z.snd - w.snd| ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖z.fst - w.fst‖]
    exact le_of_sq_le_sq this (norm_nonneg _)
  have hwfst_le : ‖w.fst‖ ≤ 1 := by
    have : ‖w.fst‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.snd‖]
    exact (le_of_sq_le_sq this (norm_nonneg _)).trans hw1
  have hwsnd_le : w.snd ≤ 1 := by
    have : w.snd ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg ‖w.fst‖]
    exact (le_of_sq_le_sq this (norm_nonneg _)).trans hw1
  have heq : (-(z.snd⁻¹) • z.fst) - (-(w.snd⁻¹) • w.fst) =
      (z.snd * w.snd)⁻¹ • ((z.snd - w.snd) • w.fst - w.snd • (z.fst - w.fst)) := by
    have hs1 : (z.snd * w.snd)⁻¹ * (z.snd - w.snd) = w.snd⁻¹ - z.snd⁻¹ := by
      field_simp [hz_pos.ne', hw_pos.ne']
    have hs2 : (z.snd * w.snd)⁻¹ * w.snd = z.snd⁻¹ := by
      field_simp [hz_pos.ne', hw_pos.ne']
    rw [smul_sub, smul_smul, smul_smul, hs1, hs2, sub_smul, smul_sub, neg_smul, neg_smul]
    abel
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hz_pos hw_pos).le)]
  have hnum : ‖(z.snd - w.snd) • w.fst - w.snd • (z.fst - w.fst)‖ ≤ 2 * ‖z - w‖ := by
    calc ‖(z.snd - w.snd) • w.fst - w.snd • (z.fst - w.fst)‖
        ≤ ‖(z.snd - w.snd) • w.fst‖ + ‖w.snd • (z.fst - w.fst)‖ := norm_sub_le _ _
      _ = |z.snd - w.snd| * ‖w.fst‖ + w.snd * ‖z.fst - w.fst‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hw_pos.le]
      _ ≤ ‖z - w‖ * 1 + 1 * ‖z - w‖ :=
        add_le_add (mul_le_mul hsnd_le hwfst_le (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hwsnd_le hfst_le (norm_nonneg _) zero_le_one)
      _ = 2 * ‖z - w‖ := by ring
  have hden : (z.snd * w.snd)⁻¹ ≤ 1 / c ^ 2 := by
    rw [one_div, inv_le_inv₀ (mul_pos hz_pos hw_pos) (sq_pos_of_pos hc)]
    nlinarith
  calc (z.snd * w.snd)⁻¹ * ‖(z.snd - w.snd) • w.fst - w.snd • (z.fst - w.fst)‖
      ≤ (1 / c ^ 2) * (2 * ‖z - w‖) :=
        mul_le_mul hden hnum (norm_nonneg _) (by positivity)
    _ = (2 / c ^ 2) * ‖z - w‖ := by ring

private theorem chart_normal_eq_normalLift {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_uniq : ∀ p ∈ frontier K,
      IsInwardUnitNormal K p (ν p) ∧ ∀ w, IsInwardUnitNormal K p w → w = ν p)
    {x v : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hchart : HasBoundaryChartAt K x v R M Φ f) (hf_c1 : ContDiffOn ℝ 1 f (Metric.ball 0 R))
    (hf_conv : ConvexOn ℝ (Metric.ball 0 R) f)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ Metric.ball 0 R) :
    ν (x + Φ (WithLp.toLp 2 (y', f y'))) = Φ (normalLift (gradient f y')) := by
  have hy'_diff : DifferentiableAt ℝ f y' :=
    (hf_c1.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hy')
  have hin := inwardNormal_of_hasGradientAt_chart hK hchart hf_conv hy' hy'_diff.hasGradientAt
  have huniq := (hν_uniq _ (hchart.mem_frontier hy')).2 _ hin
  refine huniq.symm.trans (congrArg Φ ?_)
  have hleft : (-((1 + ‖gradient f y'‖ ^ 2) ^ (-(1 / 2 : ℝ)))) • gradient f y' =
      ((1 + ‖gradient f y'‖ ^ 2) ^ (-(1 / 2 : ℝ))) • (-gradient f y') := by
    rw [neg_smul, smul_neg]
  exact WithLp.ofLp_injective 2 (Prod.ext hleft
    (by change (1 + ‖gradient f y'‖ ^ 2) ^ (-(1 / 2 : ℝ)) = (normalLift (gradient f y')).snd
        simp [normalLift, WithLp.toLp_snd]))

private theorem convex_of_hasBoundaryChartAt {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {x v : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hchart : HasBoundaryChartAt K x v R M Φ f) :
    ConvexOn ℝ (Metric.ball 0 R) f := by
  rcases isClosedConvexDomain_iff.mp hK with ⟨_, hK_conv, _⟩
  refine ⟨convex_ball 0 R, fun y' hy' z' hz' a b ha hb hab ↦ ?_⟩
  have hlt_y : f y' < M := (abs_lt.mp (hchart.abs_lt hy')).2
  have hlt_z : f z' < M := (abs_lt.mp (hchart.abs_lt hz')).2
  have hp1 := hchart.mem_closure hy' le_rfl hlt_y
  have hp2 := hchart.mem_closure hz' le_rfl hlt_z
  have hcomb_K : x + Φ (WithLp.toLp 2 (a • y' + b • z', a * f y' + b * f z')) ∈ closure K := by
    have heq : x + Φ (WithLp.toLp 2 (a • y' + b • z', a * f y' + b * f z')) =
        a • (x + Φ (WithLp.toLp 2 (y', f y'))) +
          b • (x + Φ (WithLp.toLp 2 (z', f z'))) := by
      have hx_eq : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
      have hlin : WithLp.toLp 2 (a • y' + b • z', a * f y' + b * f z') =
          a • WithLp.toLp 2 (y', f y') + b • WithLp.toLp 2 (z', f z') :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [smul_eq_mul]))
      rw [hlin, map_add, map_smul, map_smul]
      conv_lhs => lhs; rw [hx_eq]
      simp only [smul_add]; abel
    rw [heq]; exact hK_conv.closure hp1 hp2 ha hb hab
  have hm' : a • y' + b • z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
    (convex_ball 0 R) hy' hz' ha hb hab
  have hlt_M : a * f y' + b * f z' < M := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hlt_z]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simp [hlt_y]
      · calc a * f y' + b * f z' < a * M + b * M :=
              add_lt_add (mul_lt_mul_of_pos_left hlt_y ha_pos)
                (mul_lt_mul_of_pos_left hlt_z hb_pos)
          _ = M := by rw [← add_mul, hab, one_mul]
  have hge_neg_M : -M < a * f y' + b * f z' := by
    have h1 : -M < f y' := (abs_lt.mp (hchart.abs_lt hy')).1
    have h2 : -M < f z' := (abs_lt.mp (hchart.abs_lt hz')).1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [h2]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simp [h1]
      · calc -M = (a + b) * (-M) := by rw [hab, one_mul]
          _ = a * (-M) + b * (-M) := by ring
          _ < a * f y' + b * f z' :=
              add_lt_add (mul_lt_mul_of_pos_left h1 ha_pos)
                (mul_lt_mul_of_pos_left h2 hb_pos)
  have hcyl_mem : x + Φ (WithLp.toLp 2 (a • y' + b • z', a * f y' + b * f z')) ∈
      openCylinder x v R M ∩ closure K := by
    refine ⟨hchart.mem_openCylinder_iff.mpr ?_, hcomb_K⟩
    have hm_norm : ‖a • y' + b • z'‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hm'
    simpa using ⟨hm_norm, abs_lt.mpr ⟨hge_neg_M, hlt_M⟩⟩
  rw [hchart.openCylinder_inter_closure] at hcyl_mem
  rcases hcyl_mem with ⟨w', _, t', ht', hweq⟩
  have hpeq := Φ.injective (add_left_cancel hweq)
  have hw'_eq : w' = a • y' + b • z' := by simpa using congrArg WithLp.fst hpeq
  have ht'_eq : t' = a * f y' + b * f z' := by simpa using congrArg WithLp.snd hpeq
  change f (a • y' + b • z') ≤ a * f y' + b * f z'
  rw [← hw'_eq, ← ht'_eq]
  exact ht'.1

private theorem gradient_holder_on_subball {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_uniq : ∀ p ∈ frontier K,
      IsInwardUnitNormal K p (ν p) ∧ ∀ w, IsInwardUnitNormal K p w → w = ν p)
    {α : ℝ} (hα₀ : 0 < α)
    {x v : EuclideanSpace ℝ (Fin n)} {R₀ R M δ L₀ : ℝ}
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hchart₀ : HasBoundaryChartAt K x v R₀ M Φ f) (hf_c1₀ : ContDiffOn ℝ 1 f (Metric.ball 0 R₀))
    (hR : 0 < R) (hR_lt : R < R₀) (hL₀ : 0 < L₀)
    (hhold₀ : ∀ y ∈ frontier K ∩ Metric.ball x δ, ∀ z ∈ frontier K ∩ Metric.ball x δ,
      ‖ν y - ν z‖ ≤ L₀ * ‖y - z‖ ^ α)
    (hball_δ : ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      x + Φ (WithLp.toLp 2 (y', f y')) ∈ Metric.ball x δ) :
    ∃ L > 0, ∀ x' ∈ Metric.ball 0 R, ∀ y' ∈ Metric.ball 0 R,
      ‖gradient f x' - gradient f y'‖ ≤ L * ‖x' - y'‖ ^ α := by
  have hchart : HasBoundaryChartAt K x v R M Φ f := hchart₀.mono_radius hR hR_lt.le
  have hf_c1 : ContDiffOn ℝ 1 f (Metric.ball 0 R) := hf_c1₀.mono (Metric.ball_subset_ball hR_lt.le)
  have hf_conv : ConvexOn ℝ (Metric.ball 0 R) f := convex_of_hasBoundaryChartAt hK hchart
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) (Metric.ball 0 R₀) :=
    hf_c1₀.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hgrad_cont : ContinuousOn (gradient f) (Metric.ball 0 R₀) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hfderiv_cont
  obtain ⟨A₀, hA₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R).exists_bound_of_continuousOn
      (hgrad_cont.mono (Metric.closedBall_subset_ball hR_lt))
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgrad_bd : ∀ y' ∈ Metric.ball 0 R, ‖gradient f y'‖ ≤ A := fun y' hy' ↦
    (hA₀ y' (Metric.ball_subset_closedBall hy')).trans (le_max_left _ _)
  let C : ℝ := (1 + A ^ 2) ^ (-(1 / 2 : ℝ))
  have hC_pos : 0 < C := by positivity
  let L : ℝ := (2 / C ^ 2) * L₀ * (Real.sqrt (1 + A ^ 2)) ^ α
  have hL_pos : 0 < L := by positivity
  refine ⟨L, hL_pos, fun x' hx' y' hy' ↦ ?_⟩
  have hx'_ball : x + Φ (WithLp.toLp 2 (x', f x')) ∈ frontier K ∩ Metric.ball x δ :=
    ⟨hchart.mem_frontier hx', hball_δ x' hx'⟩
  have hy'_ball : x + Φ (WithLp.toLp 2 (y', f y')) ∈ frontier K ∩ Metric.ball x δ :=
    ⟨hchart.mem_frontier hy', hball_δ y' hy'⟩
  set qx := Φ.symm (ν (x + Φ (WithLp.toLp 2 (x', f x'))))
  set qy := Φ.symm (ν (x + Φ (WithLp.toLp 2 (y', f y'))))
  have hqx_eq : qx = normalLift (gradient f x') := by
    simp only [qx, chart_normal_eq_normalLift hK hν_uniq hchart hf_c1 hf_conv hx',
      LinearIsometryEquiv.symm_apply_apply]
  have hqy_eq : qy = normalLift (gradient f y') := by
    simp only [qy, chart_normal_eq_normalLift hK hν_uniq hchart hf_c1 hf_conv hy',
      LinearIsometryEquiv.symm_apply_apply]
  have hgrad_qx : gradient f x' = -(qx.snd⁻¹) • qx.fst := by
    rw [hqx_eq, normalLift, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      smul_eq_mul, mul_one, smul_smul, neg_mul, inv_mul_cancel₀ (by positivity), neg_one_smul,
      neg_neg]
  have hgrad_qy : gradient f y' = -(qy.snd⁻¹) • qy.fst := by
    rw [hqy_eq, normalLift, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      smul_eq_mul, mul_one, smul_smul, neg_mul, inv_mul_cancel₀ (by positivity), neg_one_smul,
      neg_neg]
  have hqy_norm : ‖qy‖ ≤ 1 := by
    simp only [qy, Φ.symm.norm_map, (hν_uniq _ hy'_ball.1).1.norm_eq_one, le_rfl]
  have hqx_C : C ≤ qx.snd := by
    rw [hqx_eq, normalLift, WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_one]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have hgx := hgrad_bd x' hx'
    nlinarith [norm_nonneg (gradient f x')]
  have hqy_C : C ≤ qy.snd := by
    rw [hqy_eq, normalLift, WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_one]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have hgy := hgrad_bd y' hy'
    nlinarith [norm_nonneg (gradient f y')]
  have hslope := norm_normalSlope_sub_le hC_pos hqy_norm hqx_C hqy_C
  rw [← hgrad_qx, ← hgrad_qy] at hslope
  have hq_dist : ‖qx - qy‖ =
      ‖ν (x + Φ (WithLp.toLp 2 (x', f x'))) - ν (x + Φ (WithLp.toLp 2 (y', f y')))‖ := by
    simp only [qx, qy, ← map_sub, Φ.symm.norm_map]
  have hlip : ‖(x + Φ (WithLp.toLp 2 (x', f x'))) - (x + Φ (WithLp.toLp 2 (y', f y')))‖ ≤
      Real.sqrt (1 + A ^ 2) * ‖x' - y'‖ := by
    have hdiff : |f x' - f y'| ≤ A * ‖x' - y'‖ := by
      have hconv_R : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :=
        convex_ball 0 R
      refine hconv_R.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hf_c1.differentiableOn (by norm_num)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hw))
        (fun w hw ↦ ?_) hy' hx'
      rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.norm_map]
      exact hgrad_bd w hw
    rw [add_sub_add_left_eq_sub, ← map_sub, Φ.norm_map]
    have hsq : ‖WithLp.toLp 2 (x', f x') - WithLp.toLp 2 (y', f y')‖ ^ 2 ≤
        (Real.sqrt (1 + A ^ 2) * ‖x' - y'‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        Real.norm_eq_abs, sq_abs]
      have hsq_diff : (f x' - f y') ^ 2 ≤ A ^ 2 * ‖x' - y'‖ ^ 2 := by
        have hneg : -(A * ‖x' - y'‖) ≤ |f x' - f y'| := by
          linarith [abs_nonneg (f x' - f y'), mul_nonneg hA_pos.le (norm_nonneg (x' - y'))]
        have h1 : |f x' - f y'| ^ 2 ≤ (A * ‖x' - y'‖) ^ 2 := sq_le_sq' hneg hdiff
        rw [sq_abs, mul_pow] at h1; exact h1
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hchart_pow : ‖(x + Φ (WithLp.toLp 2 (x', f x'))) -
        (x + Φ (WithLp.toLp 2 (y', f y')))‖ ^ α ≤
      (Real.sqrt (1 + A ^ 2)) ^ α * ‖x' - y'‖ ^ α := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hlip hα₀.le
  calc ‖gradient f x' - gradient f y'‖
      ≤ (2 / C ^ 2) * ‖qx - qy‖ := hslope
    _ ≤ (2 / C ^ 2) * (L₀ * ‖(x + Φ (WithLp.toLp 2 (x', f x'))) -
          (x + Φ (WithLp.toLp 2 (y', f y')))‖ ^ α) :=
        mul_le_mul_of_nonneg_left (hq_dist ▸ hhold₀ _ hx'_ball _ hy'_ball) (by positivity)
    _ ≤ (2 / C ^ 2) * (L₀ * ((Real.sqrt (1 + A ^ 2)) ^ α * ‖x' - y'‖ ^ α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchart_pow hL₀.le) (by positivity)
    _ = L * ‖x' - y'‖ ^ α := by simp only [L]; ring

/-- For a closed convex domain $K \subseteq \mathbb{R}^n$ and $\alpha > 0$, $\partial K$ is of
class $C^{1,\alpha}$ if and only if at every boundary point there is a unique inward unit
supporting normal $\nu(x)$ and $\nu$ is locally $\alpha$-Hölder continuous on $\partial K$. -/
theorem isC1AlphaHypersurfaceBoundary_iff_unique_locallyHolder_inwardNormal {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {α : ℝ} (hα₀ : 0 < α) :
    IsC1AlphaHypersurfaceBoundary α K ↔
      ∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        (∀ x ∈ frontier K,
          IsInwardUnitNormal K x (ν x) ∧ ∀ w, IsInwardUnitNormal K x w → w = ν x) ∧
          IsLocallyHolderOnBoundary α K ν := by
  classical
  constructor
  · intro hc1a
    have huniq : ∀ x ∈ frontier K, ∃! ν, IsInwardUnitNormal K x ν := by
      intro x hx
      exact (existsUnique_supportingHyperplane_iff_existsUnique_inwardUnitNormal
        hK.isConvexDomain).mp ((unique_supportingHyperplane_iff_isC1HypersurfaceBoundary
          hK.isConvexDomain).mpr hc1a.isC1HypersurfaceBoundary x hx)
    let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ if hx : x ∈ frontier K then Classical.choose (huniq x hx) else 0
    have hν_uniq : ∀ x ∈ frontier K,
        IsInwardUnitNormal K x (ν x) ∧ ∀ w, IsInwardUnitNormal K x w → w = ν x := by
      intro x hx
      dsimp only [ν]
      split_ifs
      exact Classical.choose_spec (huniq x hx)
    refine ⟨ν, hν_uniq, fun x hx ↦ ?_⟩
    obtain ⟨v, R, M, Φ, f, hchart, hc1a_f⟩ :=
      (isC1AlphaHypersurfaceBoundary_iff.mp hc1a) x hx
    obtain ⟨hf_c1, L, hL, hhold⟩ := isC1AlphaOn_iff.mp hc1a_f
    rcases hasBoundaryChartAt_iff.mp hchart with ⟨hv_sph, hR, hM, _, _, _⟩
    have hf_conv : ConvexOn ℝ (Metric.ball 0 R) f := convex_of_hasBoundaryChartAt hK hchart
    have hopen_cyl : openCylinder x v R M ∈ 𝓝 x :=
      (isOpen_openCylinder (by simpa using hv_sph)).mem_nhds
        (self_mem_openCylinder x v hR hM)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hopen_cyl
    refine ⟨δ, hδ, L, hL, fun y ⟨hy_fr, hy_ball⟩ z ⟨hz_fr, hz_ball⟩ ↦ ?_⟩
    have hy_cyl : y ∈ openCylinder x v R M ∩ frontier K := ⟨hδ_sub hy_ball, hy_fr⟩
    have hz_cyl : z ∈ openCylinder x v R M ∩ frontier K := ⟨hδ_sub hz_ball, hz_fr⟩
    rw [hchart.openCylinder_inter_frontier] at hy_cyl hz_cyl
    rcases hy_cyl with ⟨y', hy', rfl⟩
    rcases hz_cyl with ⟨z', hz', rfl⟩
    rw [chart_normal_eq_normalLift hK hν_uniq hchart hf_c1 hf_conv hy',
      chart_normal_eq_normalLift hK hν_uniq hchart hf_c1 hf_conv hz',
      ← map_sub, Φ.norm_map]
    have hnorm_yz : ‖y' - z'‖ ≤
        ‖(x + Φ (WithLp.toLp 2 (y', f y'))) - (x + Φ (WithLp.toLp 2 (z', f z')))‖ := by
      rw [add_sub_add_left_eq_sub, ← map_sub, Φ.norm_map]
      have hsq : ‖y' - z'‖ ^ 2 ≤ ‖WithLp.toLp 2 (y', f y') - WithLp.toLp 2 (z', f z')‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
          Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (f y' - f z')]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    calc ‖normalLift (gradient f y') - normalLift (gradient f z')‖
        ≤ ‖gradient f y' - gradient f z'‖ := norm_normalLift_sub_le _ _
      _ ≤ L * ‖y' - z'‖ ^ α := hhold y' hy' z' hz'
      _ ≤ L * ‖(x + Φ (WithLp.toLp 2 (y', f y'))) -
            (x + Φ (WithLp.toLp 2 (z', f z')))‖ ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_yz hα₀.le) hL.le
  · rintro ⟨ν, hν_uniq, hhold⟩
    have huniq_supp : ∀ x ∈ frontier K, ∃! H, IsSupportingHyperplane K x H := fun x hx ↦
      (existsUnique_supportingHyperplane_iff_existsUnique_inwardUnitNormal
        hK.isConvexDomain).mpr ⟨ν x, (hν_uniq x hx).1, fun w hw ↦ (hν_uniq x hx).2 w hw⟩
    have hc1 : IsC1HypersurfaceBoundary K :=
      (unique_supportingHyperplane_iff_isC1HypersurfaceBoundary hK.isConvexDomain).mp huniq_supp
    rw [isC1AlphaHypersurfaceBoundary_iff]
    intro x hx
    obtain ⟨v, R₀, M, Φ, f, hchart₀, hf_c1₀⟩ := (isC1HypersurfaceBoundary_iff.mp hc1) x hx
    rcases hasBoundaryChartAt_iff.mp hchart₀ with ⟨_, hR₀, _, _, _, _⟩
    obtain ⟨δ, hδ, L₀, hL₀, hhold₀⟩ := hhold x hx
    have hcont_at : ContinuousAt (fun y' ↦ x + Φ (WithLp.toLp 2 (y', f y'))) 0 := by
      have hcont_f : ContinuousAt f 0 :=
        hf_c1₀.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))
      have hmap : ContinuousAt (fun y' ↦ WithLp.toLp 2 (y', f y')) 0 :=
        (WithLp.prod_continuous_toLp 2 _ _).continuousAt.comp (continuousAt_id.prodMk hcont_f)
      exact continuousAt_const.add (Φ.continuous.continuousAt.comp hmap)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.continuousAt_iff.mp hcont_at δ hδ
    let R : ℝ := min (R₀ / 2) (r₁ / 2)
    have hR : 0 < R := lt_min (half_pos hR₀) (half_pos hr₁)
    have hR_lt : R < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR₀)
    have hball_δ : ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        x + Φ (WithLp.toLp 2 (y', f y')) ∈ Metric.ball x δ := fun y' hy' ↦ by
      have hy'_r₁ : dist y' 0 < r₁ :=
        (Metric.mem_ball.mp hy').trans_le ((min_le_right _ _).trans (half_le_self hr₁.le))
      have hdist := hr₁_sub hy'_r₁
      have hzero : x + Φ (WithLp.toLp 2 (0, f 0)) = x := by rw [hchart₀.apply_zero hx]; simp
      simpa [Metric.mem_ball, hzero] using hdist
    obtain ⟨L, hL, hhold_R⟩ := gradient_holder_on_subball hK hν_uniq hα₀ hchart₀ hf_c1₀ hR hR_lt
      hL₀ hhold₀ hball_δ
    exact ⟨v, R, M, Φ, f, hchart₀.mono_radius hR hR_lt.le,
      isC1AlphaOn_iff.mpr ⟨hf_c1₀.mono (Metric.ball_subset_ball hR_lt.le), L, hL, hhold_R⟩⟩

/-! ### 3. Normalized $C^{1,\alpha}$ Boundary Charts -/

/-- At each point $x \in \partial K$ of a $C^{1,\alpha}$ closed convex domain ($\alpha > 0$), there
exist an inward unit normal $v$, radii $r, M > 0$, bound $m < M$, Hölder constant $L > 0$, linear
isometry $\Phi$, and $f \in C^{1,\alpha}(B(0, 2r))$ such that $f(0) = 0$, $\nabla f(0) = 0$,
$0 \le f \le m$ on $\overline{B}(0, r)$, and $\nabla f$ is $(L, \alpha)$-Hölder on $B(0, 2r)$. -/
theorem exists_normalized_c1Alpha_chart {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosedConvexDomain K) {α : ℝ} (hα₀ : 0 < α)
    (hc1a : IsC1AlphaHypersurfaceBoundary α K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (r M m L : ℝ)
      (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      IsInwardUnitNormal K x v ∧ HasBoundaryChartAt K x v (2 * r) M Φ f ∧
        0 < r ∧ 0 < M ∧ m < M ∧ 0 < L ∧ f 0 = 0 ∧ gradient f 0 = 0 ∧
        (∀ y' ∈ Metric.ball 0 (2 * r), 0 ≤ f y') ∧
        (∀ y' ∈ Metric.closedBall 0 r, f y' ≤ m) ∧
        (∀ x' ∈ Metric.ball 0 (2 * r), ∀ y' ∈ Metric.ball 0 (2 * r),
          ‖gradient f x' - gradient f y'‖ ≤ L * ‖x' - y'‖ ^ α) := by
  classical
  obtain ⟨ν, hν_uniq, hhold⟩ :=
    (isC1AlphaHypersurfaceBoundary_iff_unique_locallyHolder_inwardNormal hK hα₀).mp hc1a
  obtain ⟨v, R₀, M, Φ, f, hv, hchart₀, hf_conv₀⟩ := exists_convex_boundaryChartAt hK hx
  rcases hasBoundaryChartAt_iff.mp hchart₀ with ⟨_, hR₀, hM₀, hvΦ, _, _⟩
  have hνx : v = ν x := (hν_uniq x hx).2 v hv
  obtain ⟨δ, hδ, L₀, hL₀, hhold₀⟩ := hhold x hx
  have hf_c1₀ : ContDiffOn ℝ 1 f (Metric.ball 0 R₀) :=
    unique_subgradient_chart_implies_c1 hK (fun p hp ↦
      ⟨ν p, (hν_uniq p hp).1, (hν_uniq p hp).2⟩) hchart₀ hf_conv₀
  have h0_R₀ : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball 0 R₀ := Metric.mem_ball_self hR₀
  have hf0 : f 0 = 0 := hchart₀.apply_zero hx
  have hgrad0_norm : Φ (normalLift (gradient f 0)) = v := by
    have heq := chart_normal_eq_normalLift hK hν_uniq hchart₀ hf_c1₀ hf_conv₀ h0_R₀
    rw [hf0] at heq
    have hzero_pt : x + Φ (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (0 : ℝ))) = x := by
      simp [show WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (0 : ℝ)) = 0 by rfl]
    rw [hzero_pt] at heq
    simpa [hνx] using heq.symm
  have hgrad0 : gradient f 0 = 0 := by
    have hsymm := congrArg Φ.symm hgrad0_norm
    rw [Φ.symm_apply_apply, ← hvΦ, Φ.symm_apply_apply] at hsymm
    have hfst := congrArg WithLp.fst hsymm
    rw [normalLift, WithLp.smul_fst, WithLp.toLp_fst, WithLp.toLp_fst, smul_eq_zero] at hfst
    rcases hfst with hzero | hzero
    · exact absurd hzero (by positivity)
    · exact neg_eq_zero.mp hzero
  have hf_nonneg : ∀ y' ∈ Metric.ball 0 R₀, 0 ≤ f y' := by
    intro y' hy'
    have hmem := hchart₀.mem_closure hy' le_rfl (abs_lt.mp (hchart₀.abs_lt hy')).2
    rw [(isClosedConvexDomain_iff.mp hK).1.closure_eq] at hmem
    have hge := (isInwardUnitNormal_iff.mp hv).2 _ hmem
    have hdiff : x + Φ (WithLp.toLp 2 (y', f y')) - x = Φ (WithLp.toLp 2 (y', f y')) := by abel
    rw [hdiff, ← hvΦ, Φ.inner_map_map, WithLp.prod_inner_apply] at hge
    simpa using hge
  have hf_cont : ContinuousAt f 0 :=
    hf_c1₀.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_R₀)
  have hmap_cont : ContinuousAt (fun y' ↦ x + Φ (WithLp.toLp 2 (y', f y'))) 0 :=
    continuousAt_const.add (Φ.continuous.continuousAt.comp
      ((WithLp.prod_continuous_toLp 2 _ _).continuousAt.comp (continuousAt_id.prodMk hf_cont)))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.continuousAt_iff.mp hmap_cont δ hδ
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.continuousAt_iff.mp hf_cont (M / 2) (half_pos hM₀)
  let R₁ : ℝ := min (R₀ / 2) (min (r₁ / 2) (r₂ / 2))
  have hR₁_pos : 0 < R₁ := lt_min (half_pos hR₀) (lt_min (half_pos hr₁) (half_pos hr₂))
  let r : ℝ := R₁ / 2
  have hr_pos : 0 < r := half_pos hR₁_pos
  have h2r_eq : 2 * r = R₁ := by ring
  have h2r_lt : 2 * r < R₀ := by
    rw [h2r_eq]; exact (min_le_left _ _).trans_lt (half_lt_self hR₀)
  have hball_δ : ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (2 * r),
      x + Φ (WithLp.toLp 2 (y', f y')) ∈ Metric.ball x δ := fun y' hy' ↦ by
    have hy'_r₁ : dist y' 0 < r₁ :=
      (Metric.mem_ball.mp hy').trans_le (h2r_eq ▸ (min_le_right _ _).trans
        ((min_le_left _ _).trans (half_le_self hr₁.le)))
    have hdist := hr₁_sub hy'_r₁
    have hzero : x + Φ (WithLp.toLp 2 (0, f 0)) = x := by rw [hf0]; simp
    simpa [Metric.mem_ball, hzero] using hdist
  obtain ⟨L, hL_pos, hhold_2r⟩ := gradient_holder_on_subball hK hν_uniq hα₀ hchart₀ hf_c1₀
    (by positivity) h2r_lt hL₀ hhold₀ hball_δ
  have hm_le : ∀ y' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r, f y' ≤ M / 2 := by
    intro y' hy'
    have hy'_r₂ : dist y' 0 < r₂ := by
      have h1 : dist y' 0 ≤ r := Metric.mem_closedBall.mp hy'
      have h2 : r < 2 * r := by linarith
      have h3 : 2 * r ≤ r₂ / 2 := h2r_eq ▸ (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hdist := Real.dist_eq (f y') (f 0) ▸ hr₂_sub hy'_r₂
    linarith [(abs_lt.mp hdist).2, hf0]
  exact ⟨v, r, M, M / 2, L, Φ, f, hv, hchart₀.mono_radius (by positivity) h2r_lt.le,
    hr_pos, hM₀, half_lt_self hM₀, hL_pos, hf0, hgrad0,
    fun y' hy' ↦ hf_nonneg y' (Metric.ball_subset_ball h2r_lt.le hy'), hm_le, hhold_2r⟩

end Papers.arxiv_2610_36238
