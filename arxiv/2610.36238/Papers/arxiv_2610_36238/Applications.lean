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

public import Papers.arxiv_2610_36238.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.MetricSpace.Isometry
import Papers.arxiv_2610_36238.ConvexEnvelope
import Papers.arxiv_2610_36238.MainCharacterization
import Papers.arxiv_2610_36238.ParaboloidAIB
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Epigraph Converse Regularity, Convex Envelopes, Minkowski Sums, and $\mathbb{R}^2$ Witnesses

Formalization under standard Lean axioms of the epigraph approximate inner ball characterization
for convex functions, preservation of $C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$ regularity under
the convex envelope for coercive functions, preservation of $C^{1,\alpha}$ boundary regularity under
Minkowski addition of a convex body with a nonempty closed convex set, and concrete non-degenerate
planar witnesses from Anthony Cappello, *An approximate inner ball condition characterizing
$C^{1,\alpha}$ convex bodies* (`arXiv:2610.36238`).

## Main declarations

- `isC1AlphaLoc_of_epigraphSatisfiesAIB_closedBall`: converse epigraph regularity theorem showing
  that a globally convex function whose epigraph satisfies
  $\mathrm{AIB}_{\overline{B}(x, r)}(C \varepsilon^\beta, \varepsilon)$ on every closed ball belongs
  to $C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$ ($\alpha > 0$).
- `isC1AlphaLoc_iff_epigraphSatisfiesAIB_closedBall_of_convexOn`: full local epigraph approximate
  inner ball equivalence for globally convex functions ($0 < \alpha \le 1$).
- `isC1AlphaLoc_convexEnvelope`: Kirchheim–Kristensen regularity theorem via approximate inner balls
  showing $\mathrm{conv}(f) \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$ whenever
  $f \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$ ($0 < \alpha \le 1$) is coercive.
- `isClosedConvexDomain_add_of_isConvexBody`, `satisfiesAIB_add_of_isClosed`,
  `isClosedConvexDomain_and_isC1AlphaHypersurfaceBoundary_add`,
  `isConvexDomain_and_isC1AlphaHypersurfaceBoundary_add`: preservation of $\mathrm{AIB}(R,
  \varepsilon)$ and $C^{1,\alpha}$ boundary regularity under Minkowski addition $A + B$ of a
  $C^{1,\alpha}$ convex body $A$ with any nonempty closed convex set $B$.
- `closedUnitBall_isConvexBody_and_isC1AlphaHypersurfaceBoundary`,
  `unitBall_add_verticalLine_c1Alpha_domain_R2`,
  `doubleWell_R2_c11Loc_and_convexEnvelope`: concrete non-degenerate witnesses on $\mathbb{R}^n$ and
  $\mathbb{R}^2$.

## Source correspondence

- Section 1 & Section 5 (`\label{cor1}`, `\eqref{eq 55}`, lines 199–206, 681–708):
  `isC1AlphaLoc_of_epigraphSatisfiesAIB_closedBall`,
  `isC1AlphaLoc_iff_epigraphSatisfiesAIB_closedBall_of_convexOn`.
- Section 1 & Section 6 (`\label{thm2}`, lines 211–214, 777–779):
  `isC1AlphaLoc_convexEnvelope`.
- Section 1 & Section 7 (`\label{thm3}`, lines 217–220, 781–789):
  `isClosedConvexDomain_add_of_isConvexBody`, `satisfiesAIB_add_of_isClosed`,
  `isClosedConvexDomain_and_isC1AlphaHypersurfaceBoundary_add`,
  `isConvexDomain_and_isC1AlphaHypersurfaceBoundary_add`.
-/

public section
open scoped InnerProductSpace Pointwise Topology
namespace Papers.arxiv_2610_36238

/-! ### 1. Converse Epigraph Regularity and Full Convex-Function Equivalence -/

/-- The isometric image of the epigraph of a globally convex function $f : \mathbb{R}^n \to
\mathbb{R}$ in $\mathbb{R}^{n+1}$ is a closed convex domain. -/
private theorem isClosedConvexDomain_image_epigraph {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) :
    IsClosedConvexDomain (epigraphSpaceEquiv n '' epigraph Set.univ f) := by
  let Φ := epigraphSpaceEquiv n
  have hf_cont : Continuous f := hf_conv.locallyLipschitz.continuous
  have hcl : IsClosed (Φ '' epigraph Set.univ f) :=
    Φ.toHomeomorph.isClosed_image.mpr (isClosed_epigraph_univ hf_cont)
  have hconv : Convex ℝ (Φ '' epigraph Set.univ f) :=
    ((convexOn_iff_convex_epigraph convex_univ).mp hf_conv).linear_image Φ.toLinearMap
  obtain ⟨δ, hδ, hδ_near⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (1 / 2) (by positivity)
  let r₀ : ℝ := min δ (1 / 2)
  have hr₀ : 0 < r₀ := lt_min hδ (by positivity)
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (0, f 0 + 1)
  have hball_sub : Metric.ball (Φ p₀) r₀ ⊆ Φ '' epigraph Set.univ f := by
    intro w hw
    let q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := Φ.symm w
    have hqp₀ : ‖q - p₀‖ < r₀ := by
      have heq : q - p₀ = Φ.symm (w - Φ p₀) := by simp [q, map_sub]
      rw [heq, Φ.symm.norm_map]
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hfst_le : ‖q.fst‖ ≤ ‖q - p₀‖ := by
      have hsq : ‖q.fst‖ ^ 2 ≤ ‖q - p₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [p₀, WithLp.sub_fst, WithLp.toLp_fst, sub_zero]
        linarith [sq_nonneg ‖(q - p₀).snd‖]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hsnd_le : |q.snd - (f 0 + 1)| ≤ ‖q - p₀‖ := by
      have hsq : |q.snd - (f 0 + 1)| ^ 2 ≤ ‖q - p₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [p₀, WithLp.sub_snd, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg ‖(q - p₀).fst‖]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hf_lt : f q.fst - f 0 < 1 / 2 := by
      have hdist_q : dist q.fst 0 < δ := by
        rw [dist_zero_right]
        exact (hfst_le.trans_lt hqp₀).trans_le (min_le_left _ _)
      have h := Real.dist_eq (f q.fst) (f 0) ▸ hδ_near hdist_q
      exact (abs_lt.mp h).2
    have hsnd_gt : f 0 + 1 / 2 < q.snd := by
      have h := (abs_lt.mp (hsnd_le.trans_lt (hqp₀.trans_le (min_le_right _ _)))).1
      linarith
    refine ⟨q, mem_epigraph_iff.mpr ⟨trivial, by linarith⟩, Φ.apply_symm_apply w⟩
  refine isClosedConvexDomain_iff.mpr ⟨hcl, hconv, ⟨Φ p₀, ?_⟩⟩
  exact interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self hr₀)

/-- Every graph point $\Gamma_f(x)$ maps onto the topological frontier of the embedded epigraph in
$\mathbb{R}^{n+1}$. -/
private theorem image_graphPoint_mem_frontier_epigraph {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    epigraphSpaceEquiv n (graphPoint f x) ∈
      frontier (epigraphSpaceEquiv n '' epigraph Set.univ f) := by
  let Φ := epigraphSpaceEquiv n
  rw [frontier, Set.mem_sdiff]
  refine ⟨subset_closure ⟨graphPoint f x, graphPoint_mem_epigraph trivial, rfl⟩, fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
  let q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (x, f x - δ / 2)
  have hdist : dist (Φ q) (Φ (graphPoint f x)) < δ := by
    rw [dist_eq_norm, ← map_sub, Φ.norm_map]
    have hnorm : ‖q - graphPoint f x‖ = δ / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (half_pos hδ).le, WithLp.prod_norm_sq_eq_of_L2]
      simp only [q, graphPoint_def, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, sub_self, norm_zero, Real.norm_eq_abs, sq_abs]
      ring
    linarith
  have hmem : Φ q ∈ Φ '' epigraph Set.univ f := interior_subset (hball hdist)
  rcases hmem with ⟨q', hq'_epi, hq'_eq⟩
  have hqq' : q' = q := Φ.injective hq'_eq
  subst hqq'
  have hle : f x ≤ f x - δ / 2 := (mem_epigraph_iff.mp hq'_epi).2
  linarith

private noncomputable def epigraphNormalLift {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
  ((1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))) • WithLp.toLp 2 (-g, 1)

private theorem norm_epigraphNormalLift_eq_one {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    ‖epigraphNormalLift g‖ = 1 := by
  let c : ℝ := (1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 * (1 + ‖g‖ ^ 2) = 1 := by
    have hpos : 0 < 1 + ‖g‖ ^ 2 := by positivity
    have hpow : c ^ 2 = (1 + ‖g‖ ^ 2) ^ (-1 : ℝ) := by
      have : ((1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) = (1 + ‖g‖ ^ 2) ^ (-1 : ℝ) := by
        rw [← Real.rpow_mul hpos.le]; norm_num
      simpa only [c, Real.rpow_two] using this
    rw [hpow, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hpos.ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, epigraphNormalLift,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, smul_neg, norm_neg, norm_smul, smul_eq_mul, mul_one,
    Real.norm_of_nonneg hc_pos.le, mul_pow]
  linear_combination hc_sq

private theorem isInwardUnitNormal_epigraph_of_forall_add_inner_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ z, f x + ⟪z - x, g⟫_ℝ ≤ f z) :
    IsInwardUnitNormal (epigraphSpaceEquiv n '' epigraph Set.univ f)
      (epigraphSpaceEquiv n (graphPoint f x)) (epigraphSpaceEquiv n (epigraphNormalLift g)) := by
  let Φ := epigraphSpaceEquiv n
  let c : ℝ := (1 + ‖g‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := by positivity
  rw [isInwardUnitNormal_iff]
  refine ⟨?_, ?_⟩
  · simp [norm_epigraphNormalLift_eq_one]
  · rintro _ ⟨q, hq_epi, rfl⟩
    have hq_le : f q.fst ≤ q.snd := (mem_epigraph_iff.mp hq_epi).2
    have hsubg := hg q.fst
    have hdiff_eq : q - graphPoint f x = WithLp.toLp 2 (q.fst - x, q.snd - f x) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    rw [← map_sub, Φ.inner_map_map, hdiff_eq, epigraphNormalLift, inner_smul_right,
      WithLp.prod_inner_apply]
    simp only [inner_neg_right, RCLike.inner_apply, conj_trivial]
    have hineq : 0 ≤ -⟪q.fst - x, g⟫_ℝ + 1 * (q.snd - f x) := by linarith
    exact mul_nonneg hc_pos.le hineq

private theorem norm_epigraphSlope_sub_le {n : ℕ} {c : ℝ} (hc : 0 < c)
    {z w : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hw1 : ‖w‖ ≤ 1) (hzc : c ≤ z.snd) (hwc : c ≤ w.snd) :
    ‖(-(z.snd⁻¹) • z.fst) - (-(w.snd⁻¹) • w.fst)‖ ≤ (2 / c ^ 2) * ‖z - w‖ := by
  have hz_pos : 0 < z.snd := hc.trans_le hzc
  have hw_pos : 0 < w.snd := hc.trans_le hwc
  have hfst_le : ‖z.fst - w.fst‖ ≤ ‖z - w‖ := by
    have hsq : ‖z.fst - w.fst‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (z.snd - w.snd)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsnd_le : |z.snd - w.snd| ≤ ‖z - w‖ := by
    have hsq : |z.snd - w.snd| ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖z.fst - w.fst‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hwfst_le : ‖w.fst‖ ≤ 1 := by
    have hsq : ‖w.fst‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.snd‖]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hw1
  have hwsnd_le : w.snd ≤ 1 := by
    have hsq : w.snd ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg ‖w.fst‖]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hw1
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
      ≤ (1 / c ^ 2) * (2 * ‖z - w‖) := mul_le_mul hden hnum (norm_nonneg _) (by positivity)
    _ = (2 / c ^ 2) * ‖z - w‖ := by ring

private theorem norm_sub_le_of_epigraphNormalLift {n : ℕ} {B : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n)} (hg₁ : ‖g₁‖ ≤ B) (hg₂ : ‖g₂‖ ≤ B) :
    let cB : ℝ := (1 + B ^ 2) ^ (-(1 / 2 : ℝ))
    ‖g₁ - g₂‖ ≤ (2 / cB ^ 2) *
      ‖epigraphSpaceEquiv n (epigraphNormalLift g₁) -
        epigraphSpaceEquiv n (epigraphNormalLift g₂)‖ := by
  intro cB
  have hcB_pos : 0 < cB := by positivity
  let z := epigraphNormalLift g₁
  let w := epigraphNormalLift g₂
  let c₁ : ℝ := (1 + ‖g₁‖ ^ 2) ^ (-(1 / 2 : ℝ))
  let c₂ : ℝ := (1 + ‖g₂‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hc₁_ne : c₁ ≠ 0 := by positivity
  have hc₂_ne : c₂ ≠ 0 := by positivity
  have hg₁_eq : g₁ = -(z.snd⁻¹) • z.fst := by
    change g₁ = -((c₁ * 1)⁻¹) • (c₁ • (-g₁))
    rw [mul_one, smul_smul, neg_mul, inv_mul_cancel₀ hc₁_ne, neg_one_smul, neg_neg]
  have hg₂_eq : g₂ = -(w.snd⁻¹) • w.fst := by
    change g₂ = -((c₂ * 1)⁻¹) • (c₂ • (-g₂))
    rw [mul_one, smul_smul, neg_mul, inv_mul_cancel₀ hc₂_ne, neg_one_smul, neg_neg]
  have hw1 : ‖w‖ ≤ 1 := (norm_epigraphNormalLift_eq_one g₂).le
  have hzc : cB ≤ z.snd := by
    simp only [z, epigraphNormalLift, WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_one, cB]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    linarith [pow_le_pow_left₀ (norm_nonneg g₁) hg₁ 2]
  have hwc : cB ≤ w.snd := by
    simp only [w, epigraphNormalLift, WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_one, cB]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    linarith [pow_le_pow_left₀ (norm_nonneg g₂) hg₂ 2]
  have hslope := norm_epigraphSlope_sub_le hcB_pos hw1 hzc hwc
  rw [← hg₁_eq, ← hg₂_eq] at hslope
  have hnorm_eq : ‖z - w‖ = ‖epigraphSpaceEquiv n z - epigraphSpaceEquiv n w‖ := by
    rw [← map_sub, (epigraphSpaceEquiv n).norm_map]
  rwa [hnorm_eq] at hslope

/-- Converse local epigraph characterization for globally convex functions: if $\alpha > 0$,
$f : \mathbb{R}^n \to \mathbb{R}$ is convex, and for every $x \in \mathbb{R}^n$ and $r > 0$ there
exist $C, \varepsilon_0 > 0$ such that $\mathrm{epi}(f)$ satisfies
$\mathrm{AIB}_{\overline{B}(x, r)}(C \varepsilon^\beta, \varepsilon)$ for every
$0 < \varepsilon \le \varepsilon_0$, where $\beta = (1 - \alpha)/(1 + \alpha)$, then
$f \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$. -/
theorem isC1AlphaLoc_of_epigraphSatisfiesAIB_closedBall {n : ℕ} {α : ℝ} (hα₀ : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (haib : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        EpigraphSatisfiesAIB Set.univ f (Metric.closedBall x r)
          (C * ε ^ holderDualExp α) ε) :
    IsC1AlphaLoc α f := by
  classical
  let Φ := epigraphSpaceEquiv n
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := Φ '' epigraph Set.univ f
  have hK : IsClosedConvexDomain K := isClosedConvexDomain_image_epigraph hf_conv
  have hf_cont : Continuous f := hf_conv.locallyLipschitz.continuous
  let F : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ (f z : EReal)
  have hF_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | F p.1 ≤ p.2} := by
    simpa only [F, Set.mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.mp
      hf_conv
  have hF_bot : ∀ z, F z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot (f z)
  have hF_dom : {z | F z ≠ ⊤} = Set.univ := by
    ext z; simp [F]
  have hG_ex : ∀ z : EuclideanSpace ℝ (Fin n),
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) F z).Nonempty := fun z ↦
    TauCeti.nonempty_subdifferential_of_mem_interior hF_conv hF_bot (by simp [hF_dom])
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ Classical.choose (hG_ex z)
  have hG_mem : ∀ z, G z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) F z :=
    fun z ↦ Classical.choose_spec (hG_ex z)
  have hG_ineq : ∀ x z, f x + ⟪z - x, G x⟫_ℝ ≤ f z := fun x z ↦ by
    have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) (hG_mem x) (EReal.coe_ne_top (f z))
    simpa only [F, EReal.toReal_coe, innerₗ_apply_apply] using hle
  have hG_norm : ∀ x, IsInwardUnitNormal K (Φ (graphPoint f x)) (Φ (epigraphNormalLift (G x))) :=
    fun x ↦ isInwardUnitNormal_epigraph_of_forall_add_inner_le (hG_ineq x)
  refine isC1AlphaLoc_iff_forall_ball.mpr fun a r hr ↦ ?_
  have h2r : 0 < 2 * r := by positivity
  obtain ⟨C, hC, ε₀, hε₀, hε_aib⟩ := haib a (2 * r) h2r
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (fun x ↦ Φ (graphPoint f x)) '' Metric.closedBall a (2 * r)
  have hS_fr : S ⊆ frontier K := by
    rintro _ ⟨x, -, rfl⟩
    exact image_graphPoint_mem_frontier_epigraph f x
  have h_lift_aib : ∀ ε, 0 < ε → ε ≤ ε₀ →
      (innerParallel K (C * ε ^ holderDualExp α)).Nonempty ∧
        ∀ p ∈ S, Metric.infDist p (innerBallUnion K (C * ε ^ holderDualExp α)) ≤ ε := by
    intro ε hε hε_le
    let R : ℝ := C * ε ^ holderDualExp α
    have hR_pos : 0 < R := mul_pos hC (Real.rpow_pos_of_pos hε _)
    have hpt : ∀ y ∈ Metric.closedBall a (2 * r),
        ∃ c ∈ innerParallel K R, Metric.infDist (Φ (graphPoint f y)) (innerBallUnion K R) ≤ ε := by
      intro y hy
      obtain ⟨h, hh_sub, hh_dist⟩ := epigraphSatisfiesAIB_iff.mp (hε_aib ε hε hε_le) y hy
      have himg : Φ '' Metric.closedBall h R = Metric.closedBall (Φ h) R :=
        Φ.toIsometryEquiv.image_closedBall h R
      have hc_par : Φ h ∈ innerParallel K R := by
        rw [mem_innerParallel_iff_subset hR_pos.le, ← himg]
        exact Set.image_mono hh_sub
      have hball_u : Metric.closedBall (Φ h) R ⊆ innerBallUnion K R :=
        fun w hw ↦ mem_innerBallUnion_iff.mpr ⟨Φ h, hc_par, hw⟩
      have hdist_eq : Metric.infDist (Φ (graphPoint f y)) (Metric.closedBall (Φ h) R) =
          Metric.infDist (graphPoint f y) (Metric.closedBall h R) := by
        rw [← himg, Metric.infDist_image Φ.isometry]
      refine ⟨Φ h, hc_par, ?_⟩
      exact (Metric.infDist_le_infDist_of_subset hball_u
        (Metric.nonempty_closedBall.mpr hR_pos.le)).trans (hdist_eq.trans_le hh_dist)
    obtain ⟨c₀, hc₀, -⟩ := hpt a (Metric.mem_closedBall_self h2r.le)
    refine ⟨⟨c₀, hc₀⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hpt y hy).choose_spec.2
  obtain ⟨-, L₀, hL₀, hhold₀⟩ :=
    unique_and_holder_inwardUnitNormal_on_subset_of_infDist_le hK hS_fr hα₀ hC hε₀
      (fun ε hε hε_le ↦ (h_lift_aib ε hε hε_le).1)
      (fun ε hε hε_le p hp ↦ (h_lift_aib ε hε hε_le).2 p hp)
  have hG_hold_closedBall : ∀ x ∈ Metric.closedBall a (2 * r), ∀ y ∈ Metric.closedBall a (2 * r),
      ‖Φ (epigraphNormalLift (G x)) - Φ (epigraphNormalLift (G y))‖ ≤
        L₀ * ‖Φ (graphPoint f x) - Φ (graphPoint f y)‖ ^ α :=
    fun x hx y hy ↦ hhold₀ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ _ (hG_norm x) (hG_norm y)
  have hG_contAt : ∀ x ∈ Metric.ball a (2 * r), ContinuousAt G x := by
    intro x hx
    obtain ⟨δ, hδ, hδ_sub⟩ : ∃ δ > 0, Metric.closedBall x δ ⊆ Metric.ball a (2 * r) :=
      Metric.nhds_basis_closedBall.mem_iff.mp (Metric.isOpen_ball.mem_nhds hx)
    obtain ⟨B₀, hB₀⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hF_conv hF_bot
      (isCompact_closedBall x δ) (by simp [hF_dom])
    let B : ℝ := max B₀ 1
    have hG_bd : ∀ z ∈ Metric.closedBall x δ, ‖G z‖ ≤ B := fun z hz ↦
      (hB₀ z hz (G z) (hG_mem z)).trans (le_max_left _ _)
    let cB : ℝ := (1 + B ^ 2) ^ (-(1 / 2 : ℝ))
    let K_B : ℝ := (2 / cB ^ 2) * L₀
    have hmaj_tend : Filter.Tendsto
        (fun z ↦ K_B * ‖Φ (graphPoint f z) - Φ (graphPoint f x)‖ ^ α) (𝓝 x) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun z ↦ ‖Φ (graphPoint f z) - Φ (graphPoint f x)‖)
          (𝓝 x) (𝓝 0) := by
        have hfun : (fun z ↦ ‖Φ (graphPoint f z) - Φ (graphPoint f x)‖) =
            fun z ↦ Real.sqrt (‖z - x‖ ^ 2 + (f z - f x) ^ 2) := by
          ext z
          rw [← map_sub, Φ.norm_map, ← Real.sqrt_sq (norm_nonneg _), norm_graphPoint_sub_sq]
        rw [hfun]
        exact Continuous.tendsto' (by fun_prop) x 0 (by simp)
      have h2 : Filter.Tendsto (fun z ↦ ‖Φ (graphPoint f z) - Φ (graphPoint f x)‖ ^ α)
          (𝓝 x) (𝓝 ((0 : ℝ) ^ α)) :=
        (Real.continuousAt_rpow_const 0 α (Or.inr hα₀.le)).tendsto.comp h1
      rw [Real.zero_rpow hα₀.ne'] at h2
      simpa using h2.const_mul K_B
    have hnorm_tend : Filter.Tendsto (fun z ↦ ‖G z - G x‖) (𝓝 x) (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_tend
      filter_upwards [Metric.closedBall_mem_nhds x hδ] with z hz
      have hzx : z ∈ Metric.closedBall a (2 * r) :=
        Metric.ball_subset_closedBall (hδ_sub hz)
      have hxx : x ∈ Metric.closedBall a (2 * r) := Metric.ball_subset_closedBall hx
      have h1 := norm_sub_le_of_epigraphNormalLift (hG_bd z hz)
        (hG_bd x (Metric.mem_closedBall_self hδ.le))
      have h2 := hG_hold_closedBall z hzx x hxx
      calc ‖G z - G x‖
          ≤ (2 / cB ^ 2) * ‖Φ (epigraphNormalLift (G z)) - Φ (epigraphNormalLift (G x))‖ := h1
        _ ≤ (2 / cB ^ 2) * (L₀ * ‖Φ (graphPoint f z) - Φ (graphPoint f x)‖ ^ α) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K_B * ‖Φ (graphPoint f z) - Φ (graphPoint f x)‖ ^ α := by simp only [K_B]; ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend
  have hgrad_at : ∀ x ∈ Metric.ball a (2 * r), HasGradientAt f (G x) x := by
    intro x hx
    have htoReal := TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient (hG_contAt x hx)
      (Filter.Eventually.of_forall hG_mem)
    simpa only [F, EReal.toReal_coe] using htoReal
  have hf_c1_2r : ContDiffOn ℝ 1 f (Metric.ball a (2 * r)) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx ↦ (hgrad_at x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hG_contOn : ContinuousOn G (Metric.ball a (2 * r)) :=
      fun x hx ↦ (hG_contAt x hx).continuousWithinAt
    have hfderiv_eq : Set.EqOn (fderiv ℝ f)
        (fun x ↦ InnerProductSpace.toDual ℝ _ (G x)) (Metric.ball a (2 * r)) :=
      fun x hx ↦ (hgrad_at x hx).hasFDerivAt.fderiv
    exact ((InnerProductSpace.toDual ℝ _).continuous.comp_continuousOn hG_contOn).congr hfderiv_eq
  have hf_c1_r : ContDiffOn ℝ 1 f (Metric.ball a r) :=
    hf_c1_2r.mono (Metric.ball_subset_ball (by linarith))
  obtain ⟨A₀, hA₀⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hF_conv hF_bot
    (isCompact_closedBall a r) (by simp [hF_dom])
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_bd_r : ∀ x ∈ Metric.ball a r, ‖G x‖ ≤ A := fun x hx ↦
    (hA₀ x (Metric.ball_subset_closedBall hx) (G x) (hG_mem x)).trans (le_max_left _ _)
  have hgrad_eq_r : ∀ x ∈ Metric.ball a r, gradient f x = G x := fun x hx ↦
    (hgrad_at x (Metric.ball_subset_ball (by linarith) hx)).gradient
  let cA : ℝ := (1 + A ^ 2) ^ (-(1 / 2 : ℝ))
  let L : ℝ := (2 / cA ^ 2) * L₀ * (Real.sqrt (1 + A ^ 2)) ^ α
  have hL_pos : 0 < L := by positivity
  refine isC1AlphaOn_iff.mpr ⟨hf_c1_r, L, hL_pos, fun x hx y hy ↦ ?_⟩
  have hdiff_f : |f x - f y| ≤ A * ‖x - y‖ := by
    refine (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hf_c1_r.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hw))
      (fun w hw ↦ ?_) hy hx
    rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.norm_map, hgrad_eq_r w hw]
    exact hG_bd_r w hw
  have hgp_lip : ‖Φ (graphPoint f x) - Φ (graphPoint f y)‖ ≤
      Real.sqrt (1 + A ^ 2) * ‖x - y‖ := by
    rw [← map_sub, Φ.norm_map]
    have hsq : ‖graphPoint f x - graphPoint f y‖ ^ 2 ≤
        (Real.sqrt (1 + A ^ 2) * ‖x - y‖) ^ 2 := by
      rw [norm_graphPoint_sub_sq, mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_diff : (f x - f y) ^ 2 ≤ A ^ 2 * ‖x - y‖ ^ 2 := by
        have hneg : -(A * ‖x - y‖) ≤ |f x - f y| := by
          linarith [abs_nonneg (f x - f y), mul_nonneg hA_pos.le (norm_nonneg (x - y))]
        have h1 : |f x - f y| ^ 2 ≤ (A * ‖x - y‖) ^ 2 := sq_le_sq' hneg hdiff_f
        rwa [sq_abs, mul_pow] at h1
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hgp_pow : ‖Φ (graphPoint f x) - Φ (graphPoint f y)‖ ^ α ≤
      (Real.sqrt (1 + A ^ 2)) ^ α * ‖x - y‖ ^ α := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hgp_lip hα₀.le
  have hx_2r : x ∈ Metric.closedBall a (2 * r) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
  have hy_2r : y ∈ Metric.closedBall a (2 * r) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy)
  rw [hgrad_eq_r x hx, hgrad_eq_r y hy]
  calc ‖G x - G y‖
      ≤ (2 / cA ^ 2) * ‖Φ (epigraphNormalLift (G x)) - Φ (epigraphNormalLift (G y))‖ :=
        norm_sub_le_of_epigraphNormalLift (hG_bd_r x hx) (hG_bd_r y hy)
    _ ≤ (2 / cA ^ 2) * (L₀ * ‖Φ (graphPoint f x) - Φ (graphPoint f y)‖ ^ α) :=
        mul_le_mul_of_nonneg_left (hG_hold_closedBall x hx_2r y hy_2r) (by positivity)
    _ ≤ (2 / cA ^ 2) * (L₀ * ((Real.sqrt (1 + A ^ 2)) ^ α * ‖x - y‖ ^ α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgp_pow hL₀.le) (by positivity)
    _ = L * ‖x - y‖ ^ α := by simp only [L]; ring

/-- Full local epigraph approximate inner ball characterization for globally convex functions: for
$0 < \alpha \le 1$, $\beta = (1 - \alpha)/(1 + \alpha)$, and a convex function
$f : \mathbb{R}^n \to \mathbb{R}$, $f \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$ if and only if
for every $x \in \mathbb{R}^n$ and $r > 0$ there exist $C, \varepsilon_0 > 0$ such that
$\mathrm{epi}(f)$ satisfies $\mathrm{AIB}_{\overline{B}(x, r)}(C \varepsilon^\beta, \varepsilon)$
for every $0 < \varepsilon \le \varepsilon_0$. -/
theorem isC1AlphaLoc_iff_epigraphSatisfiesAIB_closedBall_of_convexOn {n : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) :
    IsC1AlphaLoc α f ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
          EpigraphSatisfiesAIB Set.univ f (Metric.closedBall x r)
            (C * ε ^ holderDualExp α) ε :=
  ⟨fun hf x r hr ↦ exists_epigraphSatisfiesAIB_closedBall_of_isC1AlphaLoc hα₀ hα₁ hf x r hr,
    isC1AlphaLoc_of_epigraphSatisfiesAIB_closedBall hα₀ hf_conv⟩

/-! ### 2. $C^{1,\alpha}_{\mathrm{loc}}$ Regularity of the Convex Envelope -/

private theorem continuous_of_isC1AlphaLoc {n : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC1AlphaLoc α f) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hc1 := (isC1AlphaOn_iff.mp ((isC1AlphaLoc_iff_forall_ball.mp hf) x 1 one_pos)).1
  exact hc1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- Regularity of the convex envelope: if $0 < \alpha \le 1$, $f \in
C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$, and $f$ is coercive at infinity, then
$\mathrm{conv}(f) \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$. -/
theorem isC1AlphaLoc_convexEnvelope {n : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC1AlphaLoc α f) (hcoer : IsCoercive f) :
    IsC1AlphaLoc α (convexEnvelope f) := by
  have hcont : Continuous f := continuous_of_isC1AlphaLoc hf
  have hconv_env : ConvexOn ℝ Set.univ (convexEnvelope f) :=
    convexOn_convexEnvelope (hcoer.hasAffineMinorant_of_continuous hcont)
  refine isC1AlphaLoc_of_epigraphSatisfiesAIB_closedBall hα₀ hconv_env fun x r hr ↦ ?_
  obtain ⟨M, hM_pos, htransfer⟩ :=
    exists_radius_epigraphSatisfiesAIB_convexEnvelope hcont hcoer
      (Metric.nonempty_closedBall.mpr hr.le) (isCompact_closedBall x r)
  obtain ⟨C, hC_pos, ε₀, hε₀_pos, haib_f⟩ :=
    exists_epigraphSatisfiesAIB_closedBall_of_isC1AlphaLoc hα₀ hα₁ hf 0 M hM_pos
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine ⟨C / (n + 1 : ℝ), div_pos hC_pos hn_pos, ε₀, hε₀_pos, fun ε hε hε_le ↦ ?_⟩
  have hR_nonneg : 0 ≤ C * ε ^ holderDualExp α :=
    mul_nonneg hC_pos.le (Real.rpow_nonneg hε.le _)
  have hrad_eq : (C / (n + 1 : ℝ)) * ε ^ holderDualExp α =
      (C * ε ^ holderDualExp α) / (n + 1 : ℝ) := div_mul_eq_mul_div C (n + 1 : ℝ) _
  rw [hrad_eq]
  exact htransfer (C * ε ^ holderDualExp α) hR_nonneg ε (haib_f ε hε hε_le)

/-! ### 3. Regularity of Minkowski Sums of Convex Bodies and Closed Convex Sets -/

/-- The Minkowski sum $A + B$ of a convex body $A \subseteq \mathbb{R}^n$ and a nonempty closed
convex set $B \subseteq \mathbb{R}^n$ is a closed convex domain. -/
theorem isClosedConvexDomain_add_of_isConvexBody {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsConvexBody A)
    (hB_ne : B.Nonempty) (hB_cl : IsClosed B) (hB_conv : Convex ℝ B) :
    IsClosedConvexDomain (A + B) := by
  rcases isConvexBody_iff.mp hA with ⟨hA_conv, hA_comp, ⟨a₀, ha₀⟩⟩
  rcases hB_ne with ⟨b₀, hb₀⟩
  obtain ⟨δ, hδ, hball_A⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ha₀)
  have hball_sum : Metric.ball (a₀ + b₀) δ ⊆ A + B := by
    intro z hz
    have hzb : z - b₀ ∈ Metric.ball a₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have heq : z - b₀ - a₀ = z - (a₀ + b₀) := by abel
      rwa [heq]
    exact ⟨z - b₀, interior_subset (hball_A hzb), b₀, hb₀, sub_add_cancel z b₀⟩
  refine isClosedConvexDomain_iff.mpr
    ⟨hB_cl.add_left_of_isCompact hA_comp, hA_conv.add hB_conv, ⟨a₀ + b₀, ?_⟩⟩
  exact interior_maximal hball_sum Metric.isOpen_ball (Metric.mem_ball_self hδ)

/-- Inheritance of the global approximate inner ball condition under Minkowski addition: if
$A \subseteq \mathbb{R}^n$ is closed and satisfies $\mathrm{AIB}(R, \varepsilon)$ ($R \ge 0$) and
$B \subseteq \mathbb{R}^n$ is nonempty, then $A + B$ satisfies $\mathrm{AIB}(R, \varepsilon)$. -/
theorem satisfiesAIB_add_of_isClosed {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA_cl : IsClosed A)
    {R ε : ℝ} (hR : 0 ≤ R) (haib : SatisfiesAIB A R ε) (hB_ne : B.Nonempty) :
    SatisfiesAIB (A + B) R ε := by
  rcases (satisfiesAIB_iff_exists_closedBall hA_cl hR).mp haib with ⟨⟨h₀, hh₀⟩, hball_A⟩
  rcases hB_ne with ⟨b₀, hb₀⟩
  have hpar_add : ∀ {h b}, h ∈ innerParallel A R → b ∈ B → h + b ∈ innerParallel (A + B) R := by
    intro h b hh hb
    rw [mem_innerParallel_iff] at hh
    refine (mem_innerParallel_iff_subset hR).mpr fun u hu ↦ ?_
    have hub : u - b ∈ Metric.closedBall h R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      have heq : u - b - h = u - (h + b) := by abel
      rwa [heq]
    exact ⟨u - b, hh.2 hub, b, hb, sub_add_cancel u b⟩
  rw [satisfiesAIB_iff]
  refine ⟨⟨h₀ + b₀, hpar_add hh₀ hb₀⟩, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨h, hh_par, hdist_a⟩ := hball_A a ha
  have hhb_par : h + b ∈ innerParallel (A + B) R := hpar_add hh_par hb
  have hball_sub : Metric.closedBall (h + b) R ⊆ innerBallUnion (A + B) R :=
    fun w hw ↦ mem_innerBallUnion_iff.mpr ⟨h + b, hhb_par, hw⟩
  let τ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) := IsometryEquiv.addRight b
  have hdist_shift : Metric.infDist (a + b) (Metric.closedBall (h + b) R) =
      Metric.infDist a (Metric.closedBall h R) := by
    have himg : τ '' Metric.closedBall h R = Metric.closedBall (h + b) R := τ.image_closedBall h R
    change Metric.infDist (τ a) (Metric.closedBall (h + b) R) =
      Metric.infDist a (Metric.closedBall h R)
    rw [← himg, Metric.infDist_image τ.isometry]
  exact (Metric.infDist_le_infDist_of_subset hball_sub
    (Metric.nonempty_closedBall.mpr hR)).trans (hdist_shift.trans_le hdist_a)

/-- If $A \subseteq \mathbb{R}^n$ is a convex body with boundary of class $C^{1,\alpha}$
($0 < \alpha \le 1$) and $B \subseteq \mathbb{R}^n$ is a nonempty closed convex set, then $A + B$
is a closed convex domain whose boundary is a $C^{1,\alpha}$ hypersurface. -/
theorem isClosedConvexDomain_and_isC1AlphaHypersurfaceBoundary_add {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsConvexBody A)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hA_reg : IsC1AlphaHypersurfaceBoundary α A)
    (hB_ne : B.Nonempty) (hB_cl : IsClosed B) (hB_conv : Convex ℝ B) :
    IsClosedConvexDomain (A + B) ∧ IsC1AlphaHypersurfaceBoundary α (A + B) := by
  have hdom : IsClosedConvexDomain (A + B) :=
    isClosedConvexDomain_add_of_isConvexBody hA hB_ne hB_cl hB_conv
  have hA_cl : IsClosed A := (isConvexBody_iff.mp hA).2.1.isClosed
  obtain ⟨C, hC, ε₀, hε₀, haib_A⟩ :=
    exists_satisfiesAIB_of_isC1AlphaHypersurfaceBoundary hA hα₀ hα₁ hA_reg
  refine ⟨hdom, isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB hdom hα₀
    ⟨C, hC, ε₀, hε₀, fun ε hε hε_le ↦ ?_⟩⟩
  have hR_nonneg : 0 ≤ C * ε ^ holderDualExp α :=
    mul_nonneg hC.le (Real.rpow_nonneg hε.le _)
  exact satisfiesAIB_add_of_isClosed hA_cl hR_nonneg (haib_A ε hε hε_le) hB_ne

/-- If $A \subseteq \mathbb{R}^n$ is a convex body with boundary of class $C^{1,\alpha}$
($0 < \alpha \le 1$) and $B \subseteq \mathbb{R}^n$ is any nonempty closed convex set, then $A + B$
is a convex domain with boundary of class $C^{1,\alpha}$. -/
theorem isConvexDomain_and_isC1AlphaHypersurfaceBoundary_add {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsConvexBody A)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hA_reg : IsC1AlphaHypersurfaceBoundary α A)
    (hB_ne : B.Nonempty) (hB_cl : IsClosed B) (hB_conv : Convex ℝ B) :
    IsConvexDomain (A + B) ∧ IsC1AlphaHypersurfaceBoundary α (A + B) := by
  have h := isClosedConvexDomain_and_isC1AlphaHypersurfaceBoundary_add
    hA hα₀ hα₁ hA_reg hB_ne hB_cl hB_conv
  exact ⟨h.1.isConvexDomain, h.2⟩

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- The closed Euclidean unit ball $\overline{B}(0, 1) \subseteq \mathbb{R}^n$ is a convex body
whose boundary is a $C^{1,\alpha}$ hypersurface for every $0 < \alpha \le 1$. -/
theorem closedUnitBall_isConvexBody_and_isC1AlphaHypersurfaceBoundary (n : ℕ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      IsC1AlphaHypersurfaceBoundary α (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hbody : IsConvexBody K :=
    isConvexBody_iff.mpr ⟨convex_closedBall 0 1, isCompact_closedBall 0 1,
      ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self one_pos)⟩⟩
  refine ⟨hbody, isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB
    hbody.isClosedConvexDomain hα₀ ⟨1, one_pos, 1, one_pos, fun ε hε hε_le ↦ ?_⟩⟩
  have h0_par : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerParallel K 1 :=
    mem_innerParallel_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one, Set.Subset.rfl⟩
  have haib_one : SatisfiesAIB K 1 ε := by
    rw [satisfiesAIB_iff]
    refine ⟨⟨0, h0_par⟩, fun x hx ↦ ?_⟩
    have hx_u : x ∈ innerBallUnion K 1 := mem_innerBallUnion_iff.mpr ⟨0, h0_par, hx⟩
    rw [Metric.infDist_zero_of_mem hx_u]
    exact hε.le
  have hβ_nonneg : 0 ≤ holderDualExp α := holderDualExp_nonneg hα₀ hα₁
  have hrad_pos : 0 < 1 * ε ^ holderDualExp α := mul_pos one_pos (Real.rpow_pos_of_pos hε _)
  have hrad_le : 1 * ε ^ holderDualExp α ≤ 1 := by
    rw [one_mul]
    calc ε ^ holderDualExp α ≤ (1 : ℝ) ^ holderDualExp α :=
          Real.rpow_le_rpow hε.le hε_le hβ_nonneg
      _ = 1 := Real.one_rpow _
  exact haib_one.mono_radius_anti hrad_pos hrad_le le_rfl

/-- Concrete planar Minkowski sum witness: the sum of the unit disk $A = \overline{B}(0, 1)
\subseteq \mathbb{R}^2$ and the unbounded vertical axis $B = \{x \in \mathbb{R}^2 : x_0 = 0\}$ is
an unbounded closed convex strip domain $[-1, 1] \times \mathbb{R}$ with $C^{1,\alpha}$ boundary for
every $0 < \alpha \le 1$. -/
theorem unitBall_add_verticalLine_c1Alpha_domain_R2 {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}
    IsConvexBody A ∧ IsC1AlphaHypersurfaceBoundary α A ∧
      B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧ ¬ IsCompact B ∧
      IsClosedConvexDomain (A + B) ∧ IsC1AlphaHypersurfaceBoundary α (A + B) := by
  intro A B
  obtain ⟨hA_body, hA_reg⟩ :=
    closedUnitBall_isConvexBody_and_isC1AlphaHypersurfaceBoundary 2 hα₀ hα₁
  have hB_ne : B.Nonempty := ⟨0, by simp [B]⟩
  have hB_cl : IsClosed B := by
    have heq : B = {x : EuclideanSpace ℝ (Fin 2) |
        ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0} := by
      ext x
      simp [B, PiLp.inner_apply, EuclideanSpace.single]
    rw [heq]
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hB_conv : Convex ℝ B := fun x hx y hy a b _ _ _ ↦ by
    change (a • x + b • y) 0 = 0
    have hx0 : x 0 = 0 := hx
    have hy0 : y 0 = 0 := hy
    simp [hx0, hy0]
  have hB_not_comp : ¬ IsCompact B := by
    intro hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
    let t : ℝ := max R 0 + 1
    have ht_pos : 0 < t := by positivity
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁_mem : t • e₁ ∈ B := by
      change (t • e₁) 0 = 0
      simp [e₁, EuclideanSpace.single]
    have hle : ‖t • e₁‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR he₁_mem
    have hnorm : ‖t • e₁‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      simp [e₁]
    linarith [le_max_left R 0]
  obtain ⟨hAB_dom, hAB_reg⟩ := isClosedConvexDomain_and_isC1AlphaHypersurfaceBoundary_add
    hA_body hα₀ hα₁ hA_reg hB_ne hB_cl hB_conv
  exact ⟨hA_body, hA_reg, hB_ne, hB_cl, hB_conv, hB_not_comp, hAB_dom, hAB_reg⟩

private theorem hasGradientAt_doubleWell {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2 - 1) ^ 2)
      ((4 * (‖x‖ ^ 2 - 1)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
  let C_x : ℝ := 2 * |‖x‖ ^ 2 - 1| + (2 * ‖x‖ + 1) ^ 2 + 1
  have hCx_pos : 0 < C_x := by positivity
  let δ : ℝ := min 1 (ε / C_x)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hCx_pos)
  filter_upwards [Metric.ball_mem_nhds x hδ_pos] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set u := ‖z - x‖
  have hu_le_one : u ≤ 1 := hz.le.trans (min_le_left _ _)
  have hu_le_div : u ≤ ε / C_x := hz.le.trans (min_le_right _ _)
  have hnorm_z : ‖z‖ ^ 2 - 1 = (‖x‖ ^ 2 - 1) + 2 * ⟪z - x, x⟫_ℝ + u ^ 2 := by
    have hadd : ‖z‖ ^ 2 = ‖(z - x) + x‖ ^ 2 := by abel_nf
    rw [hadd, norm_add_sq_real]
    ring
  have hid : (‖z‖ ^ 2 - 1) ^ 2 - (‖x‖ ^ 2 - 1) ^ 2 -
      (InnerProductSpace.toDual ℝ _ ((4 * (‖x‖ ^ 2 - 1)) • x)) (z - x) =
      2 * (‖x‖ ^ 2 - 1) * u ^ 2 + (2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2 := by
    rw [hnorm_z, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      real_inner_comm x (z - x)]
    simp only [RCLike.conj_to_real]
    ring
  have hcs : |2 * ⟪z - x, x⟫_ℝ + u ^ 2| ≤ (2 * ‖x‖ + 1) * u := by
    have h1 : |⟪z - x, x⟫_ℝ| ≤ u * ‖x‖ := abs_real_inner_le_norm (z - x) x
    have h2 : u ^ 2 ≤ u := by nlinarith [norm_nonneg (z - x)]
    calc |2 * ⟪z - x, x⟫_ℝ + u ^ 2|
        ≤ |2 * ⟪z - x, x⟫_ℝ| + |u ^ 2| := abs_add_le _ _
      _ = 2 * |⟪z - x, x⟫_ℝ| + u ^ 2 := by
          rw [abs_mul, abs_of_nonneg two_pos.le, abs_of_nonneg (sq_nonneg u)]
      _ ≤ 2 * (u * ‖x‖) + u := by linarith
      _ = (2 * ‖x‖ + 1) * u := by ring
  have hsq_term : (2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2 ≤ (2 * ‖x‖ + 1) ^ 2 * u ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs, mul_pow] at h
  have habs_rem : |2 * (‖x‖ ^ 2 - 1) * u ^ 2 + (2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2| ≤ C_x * u ^ 2 := by
    calc |2 * (‖x‖ ^ 2 - 1) * u ^ 2 + (2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2|
        ≤ |2 * (‖x‖ ^ 2 - 1) * u ^ 2| + |(2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2| := abs_add_le _ _
      _ = 2 * |‖x‖ ^ 2 - 1| * u ^ 2 + (2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2 := by
          rw [abs_mul (2 * (‖x‖ ^ 2 - 1)) (u ^ 2), abs_mul 2 (‖x‖ ^ 2 - 1),
            abs_of_nonneg two_pos.le, abs_of_nonneg (sq_nonneg u),
            abs_of_nonneg (a := (2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2) (sq_nonneg _)]
      _ ≤ 2 * |‖x‖ ^ 2 - 1| * u ^ 2 + (2 * ‖x‖ + 1) ^ 2 * u ^ 2 := add_le_add le_rfl hsq_term
      _ ≤ C_x * u ^ 2 := by simp only [C_x]; nlinarith [sq_nonneg u]
  have hCu_le : C_x * u ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hCx_pos).mp hu_le_div
  rw [hid, Real.norm_eq_abs]
  calc |2 * (‖x‖ ^ 2 - 1) * u ^ 2 + (2 * ⟪z - x, x⟫_ℝ + u ^ 2) ^ 2|
      ≤ (C_x * u) * u := by linarith [habs_rem, show C_x * u ^ 2 = (C_x * u) * u by ring]
    _ ≤ ε * u := mul_le_mul_of_nonneg_right hCu_le (norm_nonneg _)

/-- Concrete non-convex coercive planar witness: the quartic radial double-well potential
$f(x) = (\|x\|^2 - 1)^2$ on $\mathbb{R}^2$ belongs to $C^{1,1}_{\mathrm{loc}}(\mathbb{R}^2)$, is
coercive at infinity, is not globally convex, and has convex envelope
$\mathrm{conv}(f) \in C^{1,1}_{\mathrm{loc}}(\mathbb{R}^2)$. -/
theorem doubleWell_R2_c11Loc_and_convexEnvelope :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
    IsC1AlphaLoc 1 f ∧ IsCoercive f ∧ ¬ ConvexOn ℝ Set.univ f ∧
      IsC1AlphaLoc 1 (convexEnvelope f) := by
  intro f
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (4 * (‖x‖ ^ 2 - 1)) • x
  have hgrad_at : ∀ x, HasGradientAt f (g x) x := hasGradientAt_doubleWell
  have hgrad_eq : ∀ x, gradient f x = g x := fun x ↦ (hgrad_at x).gradient
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hf_c1_univ : ContDiffOn ℝ 1 f Set.univ := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ]
    refine ⟨fun x _ ↦ (hgrad_at x).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hfderiv_eq : Set.EqOn (fderiv ℝ f)
        (fun x ↦ InnerProductSpace.toDual ℝ _ (g x)) Set.univ :=
      fun x _ ↦ (hgrad_at x).hasFDerivAt.fderiv
    exact ((InnerProductSpace.toDual ℝ _).continuous.comp hg_cont).continuousOn.congr hfderiv_eq
  have hf_c11 : IsC1AlphaLoc 1 f := by
    refine isC1AlphaLoc_iff_forall_ball.mpr fun a δ hδ ↦ ?_
    let R : ℝ := ‖a‖ + δ
    have hR_nonneg : 0 ≤ R := by positivity
    let L : ℝ := 12 * R ^ 2 + 4
    have hL_pos : 0 < L := by positivity
    refine isC1AlphaOn_iff.mpr ⟨hf_c1_univ.mono (Set.subset_univ _), L, hL_pos, fun x hx y hy ↦ ?_⟩
    have hx_le : ‖x‖ ≤ R := by
      have hxa : ‖x - a‖ ≤ δ := (Metric.mem_ball.mp hx).le
      calc ‖x‖ = ‖a + (x - a)‖ := by abel_nf
        _ ≤ ‖a‖ + ‖x - a‖ := norm_add_le _ _
        _ ≤ ‖a‖ + δ := add_le_add le_rfl hxa
    have hy_le : ‖y‖ ≤ R := by
      have hya : ‖y - a‖ ≤ δ := (Metric.mem_ball.mp hy).le
      calc ‖y‖ = ‖a + (y - a)‖ := by abel_nf
        _ ≤ ‖a‖ + ‖y - a‖ := norm_add_le _ _
        _ ≤ ‖a‖ + δ := add_le_add le_rfl hya
    rw [hgrad_eq x, hgrad_eq y, Real.rpow_one]
    have hsplit : g x - g y =
        (4 * (‖x‖ ^ 2 - 1)) • (x - y) + (4 * (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖)) • y := by
      dsimp only [g]
      have hcoef : 4 * (‖x‖ ^ 2 - 1) - 4 * (‖y‖ ^ 2 - 1) =
          4 * (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
      rw [smul_sub, ← hcoef, sub_smul]
      abel
    have hterm1 : ‖(4 * (‖x‖ ^ 2 - 1)) • (x - y)‖ ≤ (4 * R ^ 2 + 4) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |4 * (‖x‖ ^ 2 - 1)| ≤ 4 * R ^ 2 + 4 := by
        have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖x‖, sq_nonneg R], by linarith⟩
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    have hterm2 : ‖(4 * (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖)) • y‖ ≤ 8 * R ^ 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 4 * (‖x‖ + ‖y‖))]
      have hsum : 4 * (‖x‖ + ‖y‖) ≤ 8 * R := by linarith
      have hdiff : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
      have h1 : 4 * (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| ≤ 8 * R * ‖x - y‖ :=
        mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      calc (4 * (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖|) * ‖y‖
          ≤ (8 * R * ‖x - y‖) * R := mul_le_mul h1 hy_le (norm_nonneg _) (by positivity)
        _ = 8 * R ^ 2 * ‖x - y‖ := by ring
    calc ‖g x - g y‖
        ≤ ‖(4 * (‖x‖ ^ 2 - 1)) • (x - y)‖ + ‖(4 * (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖)) • y‖ :=
          hsplit ▸ norm_add_le _ _
      _ ≤ (4 * R ^ 2 + 4) * ‖x - y‖ + 8 * R ^ 2 * ‖x - y‖ := add_le_add hterm1 hterm2
      _ = L * ‖x - y‖ := by simp only [L]; ring
  have hcoer : IsCoercive f := by
    rw [isCoercive_iff_norm]
    intro A
    refine ⟨max |A| 0 + 2, by positivity, fun x hx ↦ ?_⟩
    have h1 : |A| + 2 ≤ ‖x‖ := by linarith [le_max_left |A| 0]
    have h2 : 0 ≤ |A| := abs_nonneg A
    have hA : A ≤ |A| := le_abs_self A
    have hsq : |A| + 2 ≤ ‖x‖ ^ 2 - 1 := by nlinarith
    dsimp [f]
    nlinarith
  have hnot_conv : ¬ ConvexOn ℝ Set.univ f := by
    intro hconv
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hineq : f ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀)) ≤
        (1 / 2 : ℝ) • f e₀ + (1 / 2 : ℝ) • f (-e₀) :=
      hconv.2 (Set.mem_univ e₀) (Set.mem_univ (-e₀)) (by norm_num) (by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [hmid] at hineq
    simp [f, he₀] at hineq
    linarith
  exact ⟨hf_c11, hcoer, hnot_conv, isC1AlphaLoc_convexEnvelope one_pos le_rfl hf_c11 hcoer⟩

end Papers.arxiv_2610_36238
