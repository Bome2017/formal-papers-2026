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
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Monotone

/-!
# Paraboloid and Local Epigraph Approximate Inner Ball Regularity

Boundary reduction of the approximate inner ball condition on convex bodies, Taylor paraboloid
majorants for $C^{1,\alpha}$ functions, the uniform inner ball condition for quadratic paraboloids,
and the local epigraph approximate inner ball condition $\mathrm{AIB}_V(C \varepsilon^\beta,
\varepsilon)$ under standard Lean axioms.

## Main declarations

- `frontier_nonempty_of_isConvexBody`, `convexHull_frontier_eq_self`: nonemptiness of the boundary
  $\partial K$ and the identity $\mathrm{co}(\partial K) = K$ for a convex body $K \subseteq
  \mathbb{R}^n$ ($n \ge 1$).
- `satisfiesAIB_of_frontier_infDist_le`, `satisfiesAIB_of_sSup_frontier_infDist_le`: boundary
  reduction of the global condition $\mathrm{AIB}(R, \varepsilon)$ for convex bodies.
- `le_holder_paraboloid_of_gradient_holder`, `le_holder_paraboloid_of_isC1AlphaOn`: $(1+\alpha)$-
  paraboloid Taylor upper bound for functions with $\alpha$-Hölder continuous gradient on a ball.
- `exists_closedBall_subset_epigraph_paraboloid`: uniform inner closed ball of radius $1/(2a)$ in
  the epigraph of a quadratic paraboloid $p(y) = a \|y\|^2 + \langle b, y \rangle + c$ ($a > 0$)
  touching each graph point $\Gamma_p(x)$.
- `exists_closedBall_epigraph_and_norm_sub_le_of_isC1AlphaOn_ball`,
  `exists_epigraphSatisfiesAIB_of_isC1AlphaOn_ball`: quantitative local epigraph inner ball bounds
  and $\mathrm{AIB}_{B(0, r)}(C \varepsilon^\beta, \varepsilon)$ for $f \in C^{1,\alpha}(B(0, 2r))$.
- `exists_epigraphSatisfiesAIB_closedBall_of_isC1AlphaLoc`: local epigraph approximate inner ball
  condition $\mathrm{AIB}_{\overline{B}(x, r)}(C \varepsilon^\beta, \varepsilon)$ on closed balls
  for $f \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$.

## Source correspondence

- Section 3 (`\label{prop3}`, lines 439–449): `frontier_nonempty_of_isConvexBody`,
  `convexHull_frontier_eq_self`, `satisfiesAIB_of_frontier_infDist_le`,
  `satisfiesAIB_of_sSup_frontier_infDist_le`.
- Section 3 (`\label{lem1}`, lines 452–474): `le_holder_paraboloid_of_gradient_holder`,
  `le_holder_paraboloid_of_isC1AlphaOn`.
- Section 3 (`\label{lem 16}`, lines 476–483): `exists_closedBall_subset_epigraph_paraboloid`.
- Section 3 (`\label{lem 17}`, `\eqref{eq 31}`, lines 486–555, 582–588):
  `exists_closedBall_epigraph_and_norm_sub_le_of_isC1AlphaOn_ball`,
  `exists_epigraphSatisfiesAIB_of_isC1AlphaOn_ball`.
- Section 1 & Section 5 (`\label{cor1}`(a), lines 203, 684–686):
  `exists_epigraphSatisfiesAIB_closedBall_of_isC1AlphaLoc`.
-/

public section
open scoped InnerProductSpace Pointwise
namespace Papers.arxiv_2610_36238

/-! ### 1. Boundary Convex Hull and Reduction of Global AIB to the Frontier -/

/-- Every point of a compact set $K \subseteq \mathbb{R}^n$ ($n \ge 1$) lies on a segment between
two boundary points of $K$ along the first coordinate direction. -/
private theorem exists_frontier_segment_of_isCompact {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ K) :
    ∃ y₁ ∈ frontier K, ∃ y₂ ∈ frontier K, x ∈ segment ℝ y₁ y₂ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let S : Set ℝ := {t : ℝ | x + t • e₀ ∈ K}
  have h0_mem : (0 : ℝ) ∈ S := by simpa [S] using hx
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_closed : IsClosed S := hK.isClosed.preimage (by fun_prop)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hS_bdd_abs : ∀ t ∈ S, |t| ≤ R + ‖x‖ := by
    intro t ht
    have hmem : x + t • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR ht
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have htri : ‖t • e₀‖ ≤ ‖x + t • e₀‖ + ‖x‖ := by
      calc ‖t • e₀‖ = ‖(x + t • e₀) - x‖ := by abel_nf
        _ ≤ ‖x + t • e₀‖ + ‖x‖ := norm_sub_le _ _
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs] at htri
    linarith
  have hS_bddBelow : BddBelow S := ⟨-(R + ‖x‖), fun t ht ↦ neg_le_of_abs_le (hS_bdd_abs t ht)⟩
  have hS_bddAbove : BddAbove S := ⟨R + ‖x‖, fun t ht ↦ le_of_abs_le (hS_bdd_abs t ht)⟩
  let t₁ := sInf S
  let t₂ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bddBelow
  have ht₂_mem : t₂ ∈ S := hS_closed.csSup_mem hS_ne hS_bddAbove
  have ht₁_le : t₁ ≤ 0 := csInf_le hS_bddBelow h0_mem
  have ht₂_ge : 0 ≤ t₂ := le_csSup hS_bddAbove h0_mem
  have ht₁_fr : x + t₁ • e₀ ∈ frontier K := by
    rw [frontier, Set.mem_sdiff]
    refine ⟨subset_closure ht₁_mem, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hmem_sub : t₁ - δ / 2 ∈ S := by
      change x + (t₁ - δ / 2) • e₀ ∈ K
      apply interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x + (t₁ - δ / 2) • e₀ - (x + t₁ • e₀) = -(δ / 2) • e₀ := by
        rw [sub_smul, neg_smul]; abel
      rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hδ)]
      linarith
    linarith [csInf_le hS_bddBelow hmem_sub]
  have ht₂_fr : x + t₂ • e₀ ∈ frontier K := by
    rw [frontier, Set.mem_sdiff]
    refine ⟨subset_closure ht₂_mem, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hmem_add : t₂ + δ / 2 ∈ S := by
      change x + (t₂ + δ / 2) • e₀ ∈ K
      apply interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x + (t₂ + δ / 2) • e₀ - (x + t₂ • e₀) = (δ / 2) • e₀ := by
        rw [add_smul]; abel
      rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    linarith [le_csSup hS_bddAbove hmem_add]
  refine ⟨x + t₁ • e₀, ht₁_fr, x + t₂ • e₀, ht₂_fr, ?_⟩
  by_cases hlen : t₁ = t₂
  · have ht₁0 : t₁ = 0 := le_antisymm ht₁_le (hlen ▸ ht₂_ge)
    have ht₂0 : t₂ = 0 := hlen.symm.trans ht₁0
    rw [ht₁0, ht₂0, zero_smul, add_zero]
    exact left_mem_segment ℝ x x
  · have hpos : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne (ht₁_le.trans ht₂_ge) hlen)
    refine ⟨t₂ / (t₂ - t₁), (-t₁) / (t₂ - t₁), div_nonneg ht₂_ge hpos.le,
      div_nonneg (neg_nonneg.mpr ht₁_le) hpos.le, ?_, ?_⟩
    · field_simp [hpos.ne']; ring
    · have hcomb : (t₂ / (t₂ - t₁)) * t₁ + ((-t₁) / (t₂ - t₁)) * t₂ = 0 := by
        field_simp [hpos.ne']; ring
      calc (t₂ / (t₂ - t₁)) • (x + t₁ • e₀) + ((-t₁) / (t₂ - t₁)) • (x + t₂ • e₀)
          = (t₂ / (t₂ - t₁) + (-t₁) / (t₂ - t₁)) • x +
              ((t₂ / (t₂ - t₁)) * t₁ + ((-t₁) / (t₂ - t₁)) * t₂) • e₀ := by
            simp only [smul_add, add_smul, smul_smul]; abel
        _ = x := by
          have h1 : t₂ / (t₂ - t₁) + (-t₁) / (t₂ - t₁) = 1 := by field_simp [hpos.ne']; ring
          rw [h1, hcomb, one_smul, zero_smul, add_zero]

/-- The topological frontier $\partial K$ of a convex body $K \subseteq \mathbb{R}^n$ ($n \ge 1$)
is nonempty. -/
theorem frontier_nonempty_of_isConvexBody {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    (frontier K).Nonempty := by
  rw [isConvexBody_iff] at hK
  rcases hK with ⟨-, hcomp, ⟨x₀, hx₀⟩⟩
  obtain ⟨y₁, hy₁, -⟩ := exists_frontier_segment_of_isCompact hcomp (interior_subset hx₀)
  exact ⟨y₁, hy₁⟩

/-- For any convex body $K \subseteq \mathbb{R}^n$ ($n \ge 1$), the convex hull of its boundary
equals $K$: $\mathrm{co}(\partial K) = K$. -/
theorem convexHull_frontier_eq_self {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    convexHull ℝ (frontier K) = K := by
  rw [isConvexBody_iff] at hK
  rcases hK with ⟨hconv, hcomp, -⟩
  refine Set.Subset.antisymm ?_ (fun x hx ↦ ?_)
  · exact convexHull_min (frontier_subset_iff_isClosed.mpr hcomp.isClosed) hconv
  · obtain ⟨y₁, hy₁, y₂, hy₂, hseg⟩ := exists_frontier_segment_of_isCompact hcomp hx
    exact segment_subset_convexHull hy₁ hy₂ hseg

/-- Boundary reduction of $\mathrm{AIB}(R, \varepsilon)$: if $K \subseteq \mathbb{R}^n$ ($n \ge 1$)
is a convex body, $R > 0$ satisfies $K_R \neq \emptyset$, and every $x \in \partial K$ satisfies
$\mathrm{dist}(x, K(R)) \le \varepsilon$, then $K$ satisfies $\mathrm{AIB}(R, \varepsilon)$. -/
theorem satisfiesAIB_of_frontier_infDist_le {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {R ε : ℝ}
    (hR : 0 < R) (hne : (innerParallel K R).Nonempty)
    (hbd : ∀ x ∈ frontier K, Metric.infDist x (innerBallUnion K R) ≤ ε) :
    SatisfiesAIB K R ε := by
  have hconv_body := hK
  rw [isConvexBody_iff] at hK
  rcases hK with ⟨hconv, hcomp, -⟩
  obtain ⟨x₀, hx₀⟩ := frontier_nonempty_of_isConvexBody hconv_body
  have hε : 0 ≤ ε := Metric.infDist_nonneg.trans (hbd x₀ hx₀)
  have hne_u : (innerBallUnion K R).Nonempty := (innerBallUnion_nonempty_iff hR.le).mpr hne
  have hclosed_u : IsClosed (innerBallUnion K R) := isClosed_innerBallUnion hcomp.isClosed
  have hfr_sub : frontier K ⊆ innerBallUnion K R + Metric.closedBall 0 ε := by
    intro x hx
    obtain ⟨z, hz, hdist⟩ := hclosed_u.exists_infDist_eq_dist hne_u x
    refine ⟨z, hz, x - z, ?_, add_sub_cancel z x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, ← hdist]
    exact hbd x hx
  have hconv_sum : Convex ℝ (innerBallUnion K R + Metric.closedBall 0 ε) :=
    (convex_innerBallUnion hconv hR.le).add (convex_closedBall 0 ε)
  have hK_sub : K ⊆ innerBallUnion K R + Metric.closedBall 0 ε := by
    have hmin := convexHull_min hfr_sub hconv_sum
    rwa [convexHull_frontier_eq_self hconv_body] at hmin
  rw [satisfiesAIB_iff]
  refine ⟨hne, fun x hx ↦ ?_⟩
  rcases hK_sub hx with ⟨z, hz, w, hw, rfl⟩
  calc Metric.infDist (z + w) (innerBallUnion K R)
      ≤ dist (z + w) z := Metric.infDist_le_dist_of_mem hz
    _ = ‖w‖ := by simp [dist_eq_norm]
    _ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hw

/-- Supremum form of the boundary reduction of $\mathrm{AIB}(R, \varepsilon)$: if $K \subseteq
\mathbb{R}^n$ ($n \ge 1$) is a convex body, $R > 0$ satisfies $K_R \neq \emptyset$, and
$\sup_{x \in \partial K} \mathrm{dist}(x, K(R)) \le \varepsilon$, then $K$ satisfies
$\mathrm{AIB}(R, \varepsilon)$. -/
theorem satisfiesAIB_of_sSup_frontier_infDist_le {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {R ε : ℝ}
    (hR : 0 < R) (hne : (innerParallel K R).Nonempty)
    (hsup : sSup ((fun x ↦ Metric.infDist x (innerBallUnion K R)) '' frontier K) ≤ ε) :
    SatisfiesAIB K R ε := by
  have hcomp_fr : IsCompact (frontier K) := by
    have hcomp := (isConvexBody_iff.mp hK).2.1
    exact hcomp.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr
      hcomp.isClosed)
  have hbdd : BddAbove ((fun x ↦ Metric.infDist x (innerBallUnion K R)) '' frontier K) :=
    (hcomp_fr.image (Metric.continuous_infDist_pt (innerBallUnion K R))).bddAbove
  refine satisfiesAIB_of_frontier_infDist_le hK hR hne (fun x hx ↦ ?_)
  exact (le_csSup hbdd (Set.mem_image_of_mem _ hx)).trans hsup

/-! ### 2. $(1 + \alpha)$-Paraboloid Majorant for Hölder-Gradient Functions -/

/-- For $f \in C^1(B(z, r))$ whose gradient satisfies $\|\nabla f(x) - \nabla f(y)\| \le L
\|x - y\|^\alpha$ ($L \ge 0$, $\alpha > 0$) on $B(z, r)$, every pair $x, y \in B(z, r)$ obeys the
$(1+\alpha)$-paraboloid Taylor upper bound
$f(x) \le \frac{L}{1+\alpha} \|x - y\|^{1+\alpha} + \langle \nabla f(y), x - y \rangle + f(y)$. -/
theorem le_holder_paraboloid_of_gradient_holder {n : ℕ} {α r L : ℝ} (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball z r)) (hL : 0 ≤ L)
    (hgrad : ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
      ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball z r) (hy : y ∈ Metric.ball z r) :
    f x ≤ (L / (1 + α)) * ‖x - y‖ ^ (1 + α) + ⟪gradient f y, x - y⟫_ℝ + f y := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • (x - y)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball z r := by
    intro t ht
    have hconv := convex_ball z r hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • y + t • x = γ t := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rwa [← heq]
  have hdiff_ball : DifferentiableOn ℝ f (Metric.ball z r) :=
    hf.differentiableOn one_ne_zero
  let φ : ℝ → ℝ := fun t ↦ f (γ t) - f y - t * ⟪gradient f y, x - y⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient f (γ t) - gradient f y, x - y⟫_ℝ
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hγ_deriv : HasDerivAt γ (x - y) t := by
      have hsmul : HasDerivAt (fun s : ℝ ↦ s • (x - y)) (x - y) t := by
        simpa [one_smul] using (hasDerivAt_id t).smul_const (x - y)
      exact hsmul.const_add y
    have hf_at : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hdiff_ball.differentiableAt
        (Metric.isOpen_ball.mem_nhds (hγ_mem t ht))).hasFDerivAt
    have hcomp : HasDerivAt (fun s ↦ f (γ s)) (⟪gradient f (γ t), x - y⟫_ℝ) t := by
      rw [inner_gradient_left]
      exact HasFDerivAt.comp_hasDerivAt (x := t) hf_at hγ_deriv
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f y, x - y⟫_ℝ)
        (⟪gradient f y, x - y⟫_ℝ) t := by
      simpa [one_mul] using (hasDerivAt_id t).mul_const (⟪gradient f y, x - y⟫_ℝ)
    have hsub : HasDerivAt (fun s ↦ (f (γ s) - f y) - s * ⟪gradient f y, x - y⟫_ℝ)
        (⟪gradient f (γ t), x - y⟫_ℝ - ⟪gradient f y, x - y⟫_ℝ) t :=
      (hcomp.sub_const (f y)).sub hlin
    simpa only [φ, φ', inner_sub_left] using hsub
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  let B : ℝ → ℝ := fun t ↦ (L * ‖x - y‖ ^ (1 + α) / (1 + α)) * t ^ (1 + α)
  let B' : ℝ → ℝ := fun t ↦ (L * ‖x - y‖ ^ (1 + α)) * t ^ α
  have h1α : 1 ≤ 1 + α := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have hB_nonneg_at_one : 0 ≤ B 1 := by
    simp only [B, Real.one_rpow, mul_one]
    exact div_nonneg (mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _)) h1α_pos.le
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have hrpow := Real.hasDerivAt_rpow_const (x := t) (p := 1 + α) (Or.inr h1α)
    have hmul := hrpow.const_mul (L * ‖x - y‖ ^ (1 + α) / (1 + α))
    refine hmul.congr_deriv ?_
    simp only [B']
    have hexp : 1 + α - 1 = α := by ring
    rw [hexp]
    field_simp [h1α_pos.ne']
  have hB_cont : ContinuousOn B (Set.Icc 0 1) :=
    fun t _ ↦ (hB_deriv t).continuousAt.continuousWithinAt
  have hφ0 : φ 0 ≤ B 0 := by
    simp [φ, γ, B, Real.zero_rpow h1α_pos.ne']
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, φ' t ≤ B' t := by
    intro t ht
    have hγ_sub : γ t - y = t • (x - y) := by simp [γ]
    calc φ' t ≤ ‖gradient f (γ t) - gradient f y‖ * ‖x - y‖ :=
          real_inner_le_norm _ _
      _ ≤ (L * ‖γ t - y‖ ^ α) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hgrad (γ t) (hγ_mem t ⟨ht.1, ht.2.le⟩) y hy) (norm_nonneg _)
      _ = (L * (t * ‖x - y‖) ^ α) * ‖x - y‖ := by
          rw [hγ_sub, norm_smul, Real.norm_of_nonneg ht.1]
      _ = L * (t ^ α * (‖x - y‖ ^ α * ‖x - y‖)) := by
          rw [Real.mul_rpow ht.1 (norm_nonneg _)]; ring
      _ = B' t := by
          have hα1_ne : α + 1 ≠ 0 := by linarith
          have hpow : ‖x - y‖ ^ α * ‖x - y‖ = ‖x - y‖ ^ (1 + α) := by
            rw [add_comm 1 α, Real.rpow_add_one' (norm_nonneg _) hα1_ne]
          rw [hpow]; simp only [B']; ring
  have hle1 : φ 1 ≤ B 1 :=
    image_le_of_deriv_right_le_deriv_boundary hφ_cont
      (fun t ht ↦ (hφ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hφ0 hB_cont
      (fun t _ ↦ (hB_deriv t).hasDerivWithinAt) hbound
      ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = x := by simp [γ]
  have hφ1_eq : φ 1 = f x - f y - ⟪gradient f y, x - y⟫_ℝ := by simp [φ, hγ1]
  have hB1_eq : B 1 = (L / (1 + α)) * ‖x - y‖ ^ (1 + α) := by
    simp only [B, Real.one_rpow, mul_one]; ring
  linarith [hB_nonneg_at_one]

/-- Paraboloid Taylor estimate in supremum-quotient form: if $f \in C^{1,\alpha}(B(z, r))$
($\alpha > 0$) satisfies
$\sup\{\|\nabla f(x) - \nabla f(y)\| / \|x - y\|^\alpha : x, y \in B(z, r),\, x \neq y\} \le L$,
then $f(x) \le \frac{L}{1+\alpha} \|x - y\|^{1+\alpha} + \langle \nabla f(y), x - y \rangle + f(y)$
for all $x, y \in B(z, r)$. -/
theorem le_holder_paraboloid_of_isC1AlphaOn {n : ℕ} {α r L : ℝ} (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1AlphaOn α f (Metric.ball z r))
    (hsup : sSup {q : ℝ | ∃ x ∈ Metric.ball z r, ∃ y ∈ Metric.ball z r,
      x ≠ y ∧ q = ‖gradient f x - gradient f y‖ / ‖x - y‖ ^ α} ≤ L)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball z r) (hy : y ∈ Metric.ball z r) :
    f x ≤ (L / (1 + α)) * ‖x - y‖ ^ (1 + α) + ⟪gradient f y, x - y⟫_ℝ + f y := by
  have h1α_pos : 0 < 1 + α := by linarith
  by_cases hxy : x = y
  · subst hxy
    simp [Real.zero_rpow h1α_pos.ne']
  · rw [isC1AlphaOn_iff] at hf
    rcases hf with ⟨hf_diff, L₀, -, hgrad₀⟩
    let Q : Set ℝ := {q : ℝ | ∃ u ∈ Metric.ball z r, ∃ v ∈ Metric.ball z r,
      u ≠ v ∧ q = ‖gradient f u - gradient f v‖ / ‖u - v‖ ^ α}
    have hQ_bdd : BddAbove Q := by
      refine ⟨L₀, ?_⟩
      rintro q ⟨u, hu, v, hv, huv, rfl⟩
      have hpos : 0 < ‖u - v‖ ^ α := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr huv) α
      exact (div_le_iff₀ hpos).mpr (hgrad₀ u hu v hv)
    have hxy_mem : ‖gradient f x - gradient f y‖ / ‖x - y‖ ^ α ∈ Q :=
      ⟨x, hx, y, hy, hxy, rfl⟩
    have hL_nonneg : 0 ≤ L := by
      have hq_nonneg : 0 ≤ ‖gradient f x - gradient f y‖ / ‖x - y‖ ^ α :=
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      exact (hq_nonneg.trans (le_csSup hQ_bdd hxy_mem)).trans hsup
    refine le_holder_paraboloid_of_gradient_holder hα hf_diff hL_nonneg (fun u hu v hv ↦ ?_) hx hy
    by_cases huv : u = v
    · subst huv
      simp [Real.zero_rpow hα.ne']
    · have hpos : 0 < ‖u - v‖ ^ α := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr huv) α
      have hq_le : ‖gradient f u - gradient f v‖ / ‖u - v‖ ^ α ≤ L :=
        (le_csSup hQ_bdd ⟨u, hu, v, hv, huv, rfl⟩).trans hsup
      exact (div_le_iff₀ hpos).mp hq_le

/-! ### 3. Uniform Inner Ball Condition for Quadratic Paraboloids -/

/-- Scalar polynomial inequality underlying the uniform inner ball condition for homogeneous
quadratic paraboloids: if $u \ge 0$, $s \ge 1$ satisfies $s^2 = 1 + u^2$, $r \ge 0$, and
$(r - (1 - 1/s) u)^2 + (T - (u^2 / 2 + 1 / s))^2 \le 1$, then $r^2 / 2 \le T$. -/
private theorem paraboloid_centered_scalar_bound {u s r T : ℝ}
    (hu : 0 ≤ u) (hs_ge : 1 ≤ s) (hs_sq : s ^ 2 = 1 + u ^ 2) (hr : 0 ≤ r)
    (hineq : (r - (1 - 1 / s) * u) ^ 2 + (T - (u ^ 2 / 2 + 1 / s)) ^ 2 ≤ 1) :
    r ^ 2 / 2 ≤ T := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have h1s_nonneg : 0 ≤ 1 - 1 / s := sub_nonneg.mpr (div_le_one_of_le₀ hs_ge hs_pos.le)
  let δ : ℝ := r - u
  have hrad_comb : u / s + δ = r - (1 - 1 / s) * u := by simp only [δ]; ring
  have hineq1 : (u / s + δ) ^ 2 + (T - (u ^ 2 / 2 + 1 / s)) ^ 2 ≤ 1 := by
    rw [hrad_comb]; exact hineq
  have hpoly : (u ^ 2 / 2 + 1 / s - (u + δ) ^ 2 / 2) ^ 2 + (u / s + δ) ^ 2 - 1 =
      δ ^ 2 * ((u + δ / 2) ^ 2 + (1 - 1 / s)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs_ne)
    calc s ^ 2 * ((u ^ 2 / 2 + 1 / s - (u + δ) ^ 2 / 2) ^ 2 + (u / s + δ) ^ 2 - 1)
        = (s * (u ^ 2 / 2 - (u + δ) ^ 2 / 2) + 1) ^ 2 + (u + s * δ) ^ 2 - s ^ 2 := by
          field_simp [hs_ne]; ring
      _ = s ^ 2 * (-u * δ - δ ^ 2 / 2) ^ 2 + 2 * s * (-u * δ - δ ^ 2 / 2) +
            (1 + u ^ 2 - s ^ 2) + 2 * u * s * δ + s ^ 2 * δ ^ 2 := by ring
      _ = s ^ 2 * (-u * δ - δ ^ 2 / 2) ^ 2 - s * δ ^ 2 + s ^ 2 * δ ^ 2 := by
          rw [← hs_sq]; ring
      _ = s ^ 2 * (δ ^ 2 * ((u + δ / 2) ^ 2 + (1 - 1 / s))) := by
          field_simp [hs_ne]; ring
  have hpoly_nonneg : 0 ≤ (u ^ 2 / 2 + 1 / s - r ^ 2 / 2) ^ 2 + (u / s + δ) ^ 2 - 1 := by
    have hr_eq : u + δ = r := by simp only [δ]; ring
    rw [← hr_eq, hpoly]
    exact mul_nonneg (sq_nonneg δ) (add_nonneg (sq_nonneg _) h1s_nonneg)
  have hsq_cmp : (T - (u ^ 2 / 2 + 1 / s)) ^ 2 ≤ (u ^ 2 / 2 + 1 / s - r ^ 2 / 2) ^ 2 := by
    linarith
  have hpos_mid : 0 ≤ u ^ 2 / 2 + 1 / s - r ^ 2 / 2 := by
    have habs_le : u / s + δ ≤ 1 := by nlinarith [sq_nonneg (T - (u ^ 2 / 2 + 1 / s))]
    have hr_le : r ≤ u - u / s + 1 := by simp only [δ] at habs_le; linarith
    have hr_sq_le : r ^ 2 ≤ (u - u / s + 1) ^ 2 := pow_le_pow_left₀ hr hr_le 2
    have hle_top : (u - u / s + 1) ^ 2 ≤ u ^ 2 + 2 / s := by
      have hsu_pos : 0 < s + u := by linarith
      have hid : (s + u) * (s ^ 2 * (u ^ 2 + 2 / s - (u - u / s + 1) ^ 2)) =
          2 * u ^ 2 + u + 2 - s := by
        have h1 : s ^ 2 * (u ^ 2 + 2 / s - (u - u / s + 1) ^ 2) =
            2 * s * u ^ 2 - u ^ 2 - 2 * s ^ 2 * u + 2 * s * u + 2 * s - s ^ 2 := by
          field_simp [hs_ne]; ring
        have h2 : 2 * s * u ^ 2 - u ^ 2 - 2 * s ^ 2 * u + 2 * s * u + 2 * s - s ^ 2 =
            2 * (u ^ 2 + u + 1) * (s - u) - 1 := by
          rw [hs_sq]; ring
        calc (s + u) * (s ^ 2 * (u ^ 2 + 2 / s - (u - u / s + 1) ^ 2))
            = (s + u) * (2 * (u ^ 2 + u + 1) * (s - u) - 1) := by rw [h1, h2]
          _ = 2 * (u ^ 2 + u + 1) * (s ^ 2 - u ^ 2) - (s + u) := by ring
          _ = 2 * u ^ 2 + u + 2 - s := by rw [hs_sq]; ring
      have hs_le_u1 : s ≤ u + 1 := by
        have hsq_le : s ^ 2 ≤ (u + 1) ^ 2 := by rw [hs_sq]; linarith
        exact (sq_le_sq₀ hs_pos.le (by positivity)).mp hsq_le
      have hrhs_pos : 0 ≤ (s + u) * (s ^ 2 * (u ^ 2 + 2 / s - (u - u / s + 1) ^ 2)) := by
        rw [hid]; linarith [sq_nonneg u]
      have hmid_nonneg : 0 ≤ s ^ 2 * (u ^ 2 + 2 / s - (u - u / s + 1) ^ 2) :=
        nonneg_of_mul_nonneg_right hrhs_pos hsu_pos
      have hdiff_nonneg : 0 ≤ u ^ 2 + 2 / s - (u - u / s + 1) ^ 2 :=
        nonneg_of_mul_nonneg_right hmid_nonneg (sq_pos_of_pos hs_pos)
      linarith
    have h2_mid : 2 * (u ^ 2 / 2 + 1 / s - r ^ 2 / 2) = u ^ 2 + 2 / s - r ^ 2 := by ring
    linarith
  have habs_cmp : |T - (u ^ 2 / 2 + 1 / s)| ≤ u ^ 2 / 2 + 1 / s - r ^ 2 / 2 := by
    rw [← sq_abs (T - (u ^ 2 / 2 + 1 / s))] at hsq_cmp
    exact (sq_le_sq₀ (abs_nonneg _) hpos_mid).mp hsq_cmp
  linarith [neg_abs_le (T - (u ^ 2 / 2 + 1 / s))]

/-- Uniform inner ball condition for the centered homogeneous paraboloid $p_0(y) = a \|y\|^2$
($a > 0$) at any point $x_0 \in \mathbb{R}^n$. -/
private theorem exists_closedBall_subset_epigraph_paraboloid_centered {n : ℕ} {a : ℝ} (ha : 0 < a)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ h ∈ epigraph Set.univ (fun y ↦ a * ‖y‖ ^ 2),
      graphPoint (fun y ↦ a * ‖y‖ ^ 2) x₀ ∈ Metric.closedBall h (1 / (2 * a)) ∧
      Metric.closedBall h (1 / (2 * a)) ⊆ epigraph Set.univ (fun y ↦ a * ‖y‖ ^ 2) := by
  let u : ℝ := 2 * a * ‖x₀‖
  have hu_nonneg : 0 ≤ u := by positivity
  let s : ℝ := Real.sqrt (1 + u ^ 2)
  have hs_sq : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ge_one : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
    have hsqrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at hsqrt
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_one
  have h1s_nonneg : 0 ≤ 1 - 1 / s := sub_nonneg.mpr (div_le_one_of_le₀ hs_ge_one hs_pos.le)
  let h : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    WithLp.toLp 2 ((1 - 1 / s) • x₀, a * ‖x₀‖ ^ 2 + 1 / (2 * a * s))
  have hh_epi : h ∈ epigraph Set.univ (fun y ↦ a * ‖y‖ ^ 2) := by
    rw [mem_epigraph_iff]
    refine ⟨trivial, ?_⟩
    change a * ‖(1 - 1 / s) • x₀‖ ^ 2 ≤ a * ‖x₀‖ ^ 2 + 1 / (2 * a * s)
    have h1s_le : 1 - 1 / s ≤ 1 := sub_le_self 1 (by positivity)
    have hsq_le : (1 - 1 / s) ^ 2 ≤ 1 := by
      have hp := pow_le_pow_left₀ h1s_nonneg h1s_le 2
      simpa using hp
    rw [norm_smul, Real.norm_of_nonneg h1s_nonneg, mul_pow]
    have hle_x : (1 - 1 / s) ^ 2 * ‖x₀‖ ^ 2 ≤ 1 * ‖x₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hle : a * ((1 - 1 / s) ^ 2 * ‖x₀‖ ^ 2) ≤ a * ‖x₀‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hle_x ha.le
    have hpos_term : 0 ≤ 1 / (2 * a * s) := by positivity
    linarith
  have hgp_mem :
      graphPoint (fun y ↦ a * ‖y‖ ^ 2) x₀ ∈ Metric.closedBall h (1 / (2 * a)) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hrad_nonneg : 0 ≤ 1 / (2 * a) := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hrad_nonneg, WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (graphPoint (fun y ↦ a * ‖y‖ ^ 2) x₀ - h).fst = (1 / s) • x₀ := by
      rw [WithLp.sub_fst, graphPoint_fst]
      change x₀ - (1 - 1 / s) • x₀ = (1 / s) • x₀
      rw [sub_smul, one_smul]; abel
    have hsnd : (graphPoint (fun y ↦ a * ‖y‖ ^ 2) x₀ - h).snd = -(1 / (2 * a * s)) := by
      rw [WithLp.sub_snd, graphPoint_snd]
      change a * ‖x₀‖ ^ 2 - (a * ‖x₀‖ ^ 2 + 1 / (2 * a * s)) = -(1 / (2 * a * s))
      ring
    rw [hfst, hsnd, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
    have hcalc : ((1 / s) * ‖x₀‖) ^ 2 + (-(1 / (2 * a * s))) ^ 2 = (1 / (2 * a)) ^ 2 := by
      have ha_ne : a ≠ 0 := ha.ne'
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hu_eq : 4 * a ^ 2 * ‖x₀‖ ^ 2 = s ^ 2 - 1 := by
        have : u ^ 2 = 4 * a ^ 2 * ‖x₀‖ ^ 2 := by simp only [u]; ring
        linarith [hs_sq]
      field_simp [ha_ne, hs_ne]
      linarith [hu_eq]
    exact hcalc.le
  refine ⟨h, hh_epi, hgp_mem, fun q hq ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hq
  rw [mem_epigraph_iff]
  refine ⟨trivial, ?_⟩
  let y := q.fst
  let t := q.snd
  change a * ‖y‖ ^ 2 ≤ t
  have hrad_nonneg : 0 ≤ 1 / (2 * a) := by positivity
  have hnorm_sq : ‖q - h‖ ^ 2 ≤ (1 / (2 * a)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hrad_nonneg).mpr hq
  rw [WithLp.prod_norm_sq_eq_of_L2] at hnorm_sq
  have hq_fst : (q - h).fst = y - (1 - 1 / s) • x₀ := rfl
  have hq_snd : (q - h).snd = t - (a * ‖x₀‖ ^ 2 + 1 / (2 * a * s)) := rfl
  rw [hq_fst, hq_snd, Real.norm_eq_abs, sq_abs] at hnorm_sq
  let r : ℝ := 2 * a * ‖y‖
  let T : ℝ := 2 * a * t
  have hr_nonneg : 0 ≤ r := by positivity
  have hscaled : (2 * a) ^ 2 * ‖y - (1 - 1 / s) • x₀‖ ^ 2 +
      (T - (u ^ 2 / 2 + 1 / s)) ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg (2 * a))
    have h1 : (2 * a) ^ 2 * (1 / (2 * a)) ^ 2 = 1 := by field_simp [ha.ne']
    have h2 : (2 * a) ^ 2 * (t - (a * ‖x₀‖ ^ 2 + 1 / (2 * a * s))) ^ 2 =
        (T - (u ^ 2 / 2 + 1 / s)) ^ 2 := by
      have hlin_t : 2 * a * (t - (a * ‖x₀‖ ^ 2 + 1 / (2 * a * s))) =
          T - (u ^ 2 / 2 + 1 / s) := by
        simp only [T, u]
        field_simp [ha.ne', hs_pos.ne']
      calc (2 * a) ^ 2 * (t - (a * ‖x₀‖ ^ 2 + 1 / (2 * a * s))) ^ 2
          = (2 * a * (t - (a * ‖x₀‖ ^ 2 + 1 / (2 * a * s)))) ^ 2 := by ring
        _ = (T - (u ^ 2 / 2 + 1 / s)) ^ 2 := by rw [hlin_t]
    linarith
  have hcs : (r - (1 - 1 / s) * u) ^ 2 ≤ (2 * a) ^ 2 * ‖y - (1 - 1 / s) • x₀‖ ^ 2 := by
    have htri : |‖y‖ - ‖(1 - 1 / s) • x₀‖| ≤ ‖y - (1 - 1 / s) • x₀‖ :=
      abs_norm_sub_norm_le _ _
    have htri_sq : (‖y‖ - (1 - 1 / s) * ‖x₀‖) ^ 2 ≤ ‖y - (1 - 1 / s) • x₀‖ ^ 2 := by
      have hnorm_smul : ‖(1 - 1 / s) • x₀‖ = (1 - 1 / s) * ‖x₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1s_nonneg]
      rw [← hnorm_smul, ← sq_abs (‖y‖ - ‖(1 - 1 / s) • x₀‖)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr htri
    have hlhs : (2 * a) ^ 2 * (‖y‖ - (1 - 1 / s) * ‖x₀‖) ^ 2 = (r - (1 - 1 / s) * u) ^ 2 := by
      simp only [r, u]; ring
    linarith [mul_le_mul_of_nonneg_left htri_sq (sq_nonneg (2 * a))]
  have hT_ge : r ^ 2 / 2 ≤ T :=
    paraboloid_centered_scalar_bound hu_nonneg hs_ge_one hs_sq hr_nonneg (by linarith)
  have hT_def : r ^ 2 / 2 = 2 * a * (a * ‖y‖ ^ 2) := by simp only [r]; ring
  rw [hT_def] at hT_ge
  exact le_of_mul_le_mul_left hT_ge (by positivity : 0 < 2 * a)

/-- Uniform inner ball condition for quadratic paraboloids: for $a > 0$, $b \in \mathbb{R}^n$,
$c \in \mathbb{R}$, and $p(y) = a \|y\|^2 + \langle b, y \rangle + c$, every graph point
$\Gamma_p(x)$ belongs to a closed ball $\overline{B}(h, 1/(2a)) \subseteq \mathrm{epi}(p)$ centered
at a point $h \in \mathrm{epi}(p)$. -/
theorem exists_closedBall_subset_epigraph_paraboloid {n : ℕ} {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ h ∈ epigraph Set.univ (fun y ↦ a * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ + c),
      graphPoint (fun y ↦ a * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ + c) x ∈ Metric.closedBall h (1 / (2 * a)) ∧
      Metric.closedBall h (1 / (2 * a)) ⊆
        epigraph Set.univ (fun y ↦ a * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ + c) := by
  let p : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ a * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ + c
  let p₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ a * ‖y‖ ^ 2
  let v₀ : EuclideanSpace ℝ (Fin n) := (1 / (2 * a)) • b
  let c₀ : ℝ := c - ‖b‖ ^ 2 / (4 * a)
  have hcomp_sq : ∀ y : EuclideanSpace ℝ (Fin n), p y = p₀ (y + v₀) + c₀ := by
    intro y
    simp only [p, p₀, v₀, c₀]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcomm : ⟪y, b⟫_ℝ = ⟪b, y⟫_ℝ := real_inner_comm b y
    rw [hcomm]
    field_simp [ha.ne']
    ring
  obtain ⟨h₀, hh₀_epi, hgp₀_mem, hball₀_sub⟩ :=
    exists_closedBall_subset_epigraph_paraboloid_centered ha (x + v₀)
  let shift : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (-v₀, c₀)
  let h : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := h₀ + shift
  have hshift_epi : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ),
      q ∈ epigraph Set.univ p₀ → q + shift ∈ epigraph Set.univ p := by
    intro q hq
    rw [mem_epigraph_iff] at hq ⊢
    refine ⟨trivial, ?_⟩
    have hfst : (q + shift).fst = q.fst - v₀ := by
      simp [shift, sub_eq_add_neg]
    have hsnd : (q + shift).snd = q.snd + c₀ := rfl
    rw [hfst, hsnd, hcomp_sq (q.fst - v₀), sub_add_cancel]
    exact add_le_add hq.2 le_rfl
  have hgp_eq : graphPoint p x = graphPoint p₀ (x + v₀) + shift := by
    rw [graphPoint_def, graphPoint_def]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [shift]) (by simp [shift, hcomp_sq x]))
  refine ⟨h, hshift_epi h₀ hh₀_epi, ?_, fun q hq ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, hgp_eq]
    simpa [h, Metric.mem_closedBall, dist_eq_norm] using hgp₀_mem
  · have hq₀ : q - shift ∈ Metric.closedBall h₀ (1 / (2 * a)) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hq ⊢
      have heq : q - shift - h₀ = q - h := by simp only [h]; abel
      rwa [heq]
    have hmem := hshift_epi (q - shift) (hball₀_sub hq₀)
    rwa [sub_add_cancel] at hmem

/-! ### 4. Local Epigraph Approximate Inner Ball Condition on $C^{1,\alpha}$ Balls -/

/-- Young-type $(1+\alpha)$-paraboloid majorization: for $0 < \alpha \le 1$, $\beta =
(1 - \alpha)/(1 + \alpha)$, $L > 0$, $\varepsilon > 0$, and $t \ge 0$,
$\frac{L}{1+\alpha} t^{1+\alpha} \le \frac{L^{1+\beta}}{(1+\alpha)\varepsilon^\beta} t^2 +
\varepsilon$. -/
private theorem holder_paraboloid_le_quadratic_add_eps {α L ε t : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hL : 0 < L) (hε : 0 < ε) (ht : 0 ≤ t) :
    (L / (1 + α)) * t ^ (1 + α) ≤
      (L ^ (1 + holderDualExp α) / ((1 + α) * ε ^ holderDualExp α)) * t ^ 2 + ε := by
  let β := holderDualExp α
  have h1α_pos : 0 < 1 + α := by linarith
  have hβ_nonneg : 0 ≤ β := holderDualExp_nonneg hα₀ hα₁
  have hL_pow_pos : 0 < L ^ (1 + β) := Real.rpow_pos_of_pos hL _
  have hε_pow_pos : 0 < ε ^ β := Real.rpow_pos_of_pos hε _
  have hquad_nonneg : 0 ≤ (L ^ (1 + β) / ((1 + α) * ε ^ β)) * t ^ 2 := by positivity
  by_cases ht_small : t ≤ (ε / L) ^ (1 / (1 + α))
  · have hpow_le : t ^ (1 + α) ≤ ε / L := by
      calc t ^ (1 + α) ≤ ((ε / L) ^ (1 / (1 + α))) ^ (1 + α) :=
            Real.rpow_le_rpow ht ht_small h1α_pos.le
        _ = (ε / L) ^ ((1 / (1 + α)) * (1 + α)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = ε / L := by
            rw [one_div_mul_cancel h1α_pos.ne', Real.rpow_one]
    have hprod_le : L * t ^ (1 + α) ≤ ε := by
      have hmul := mul_le_mul_of_nonneg_left hpow_le hL.le
      rwa [mul_div_cancel₀ ε hL.ne'] at hmul
    have hdiv_le : (L / (1 + α)) * t ^ (1 + α) ≤ ε / (1 + α) := by
      calc (L / (1 + α)) * t ^ (1 + α) = (L * t ^ (1 + α)) / (1 + α) := by ring
        _ ≤ ε / (1 + α) := div_le_div_of_nonneg_right hprod_le h1α_pos.le
    have hε_div_le : ε / (1 + α) ≤ ε :=
      div_le_self hε.le (by linarith)
    linarith
  · push Not at ht_small
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hε hL) _) ht_small.le
    have ht_ge : (ε / L) ^ (1 / (1 + α)) ≤ t := ht_small.le
    have hneg_exp : α - 1 ≤ 0 := by linarith
    have hrpow_le : t ^ (α - 1) ≤ ((ε / L) ^ (1 / (1 + α))) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos hε hL) _) ht_ge hneg_exp
    have hrhs_eq : ((ε / L) ^ (1 / (1 + α))) ^ (α - 1) = L ^ β / ε ^ β := by
      rw [← Real.rpow_mul (by positivity)]
      have hexp : (1 / (1 + α)) * (α - 1) = -β := by
        simp only [β]
        rw [holderDualExp_def]
        field_simp [h1α_pos.ne']
        ring
      rw [hexp, Real.rpow_neg (by positivity), inv_eq_one_div,
        Real.div_rpow hε.le hL.le, one_div_div]
    rw [hrhs_eq] at hrpow_le
    have ht_split : t ^ (1 + α) = t ^ (α - 1) * t ^ 2 := by
      have hexp : (1 + α : ℝ) = (α - 1) + 2 := by ring
      rw [hexp, Real.rpow_add ht_pos, Real.rpow_two]
    have hL_combine : L * (L ^ β / ε ^ β) = L ^ (1 + β) / ε ^ β := by
      have hL1 : L * L ^ β = L ^ (1 + β) := by
        rw [Real.rpow_add hL, Real.rpow_one]
      rw [← mul_div_assoc, hL1]
    have hmain : (L / (1 + α)) * t ^ (1 + α) ≤
        (L ^ (1 + β) / ((1 + α) * ε ^ β)) * t ^ 2 := by
      rw [ht_split]
      calc (L / (1 + α)) * (t ^ (α - 1) * t ^ 2)
          = (L / (1 + α)) * t ^ (α - 1) * t ^ 2 := by ring
        _ ≤ (L / (1 + α)) * (L ^ β / ε ^ β) * t ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
            exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = ((L * (L ^ β / ε ^ β)) / (1 + α)) * t ^ 2 := by ring
        _ = (L ^ (1 + β) / ((1 + α) * ε ^ β)) * t ^ 2 := by
            rw [hL_combine, div_div, mul_comm (ε ^ β) (1 + α)]
    linarith

/-- Quantitative local epigraph inner ball lemma: for $0 < \alpha \le 1$, $r > 0$, and
$f \in C^{1,\alpha}(B(0, 2r))$, there exist $C > 0$ and $\varepsilon_0 > 0$ such that for every
$0 < \varepsilon \le \varepsilon_0$ and $y \in B(0, r)$ there is a closed ball
$\overline{B}(h, C \varepsilon^\beta) \subseteq \mathrm{epi}(f|_{B(0, 2r)})$ satisfying both
$\mathrm{dist}(\Gamma_f(y), \overline{B}(h, C \varepsilon^\beta)) \le \varepsilon$ and
$\|z - \Gamma_f(y)\| \le \varepsilon + 2 C \varepsilon^\beta$ for all
$z \in \overline{B}(h, C \varepsilon^\beta)$. -/
theorem exists_closedBall_epigraph_and_norm_sub_le_of_isC1AlphaOn_ball {d : ℕ} {α r : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsC1AlphaOn α f (Metric.ball 0 (2 * r))) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ∃ h : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ),
          Metric.closedBall h (C * ε ^ holderDualExp α) ⊆ epigraph (Metric.ball 0 (2 * r)) f ∧
          Metric.infDist (graphPoint f y) (Metric.closedBall h (C * ε ^ holderDualExp α)) ≤ ε ∧
          ∀ z ∈ Metric.closedBall h (C * ε ^ holderDualExp α),
            ‖z - graphPoint f y‖ ≤ ε + 2 * C * ε ^ holderDualExp α := by
  rw [isC1AlphaOn_iff] at hf
  rcases hf with ⟨hf_diff, L, hL_pos, hgrad⟩
  let β := holderDualExp α
  have h1α_pos : 0 < 1 + α := by linarith
  have hβ_nonneg : 0 ≤ β := holderDualExp_nonneg hα₀ hα₁
  let C₀ : ℝ := (1 + α) / (2 * L ^ (1 + β))
  have hL_pow_pos : 0 < L ^ (1 + β) := Real.rpow_pos_of_pos hL_pos _
  have hC₀_pos : 0 < C₀ := div_pos h1α_pos (mul_pos two_pos hL_pow_pos)
  let C : ℝ := min C₀ (r / 4)
  have hC_pos : 0 < C := lt_min hC₀_pos (by linarith)
  have hC_le_C₀ : C ≤ C₀ := min_le_left _ _
  have hC_le_r4 : C ≤ r / 4 := min_le_right _ _
  have hex_ε₀ : ∃ ε₀ > 0, ε₀ + 2 * C * ε₀ ^ β < r := by
    rcases lt_or_eq_of_le hα₁ with hα_lt | rfl
    · have hβ_pos : 0 < β := holderDualExp_pos hα₀ hα_lt
      let δ₁ : ℝ := min (r / 4) ((r / (4 * C)) ^ (1 / β))
      have hδ₁_pos : 0 < δ₁ :=
        lt_min (by linarith) (Real.rpow_pos_of_pos (div_pos hr (by positivity)) _)
      refine ⟨δ₁, hδ₁_pos, ?_⟩
      have h1 : δ₁ ≤ r / 4 := min_le_left _ _
      have h2 : δ₁ ≤ (r / (4 * C)) ^ (1 / β) := min_le_right _ _
      have hpow : δ₁ ^ β ≤ r / (4 * C) := by
        calc δ₁ ^ β ≤ (((r / (4 * C)) ^ (1 / β))) ^ β :=
              Real.rpow_le_rpow hδ₁_pos.le h2 hβ_pos.le
          _ = (r / (4 * C)) ^ ((1 / β) * β) :=
              (Real.rpow_mul (by positivity) _ _).symm
          _ = r / (4 * C) := by rw [one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      have hmul : 2 * C * δ₁ ^ β ≤ r / 2 := by
        have hle := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * C)
        have hsimp : 2 * C * (r / (4 * C)) = r / 2 := by field_simp [hC_pos.ne']; ring
        linarith
      linarith
    · refine ⟨r / 4, by linarith, ?_⟩
      have hβ0 : β = 0 := holderDualExp_one
      rw [hβ0, Real.rpow_zero, mul_one]
      linarith
  obtain ⟨ε₀, hε₀_pos, hε₀_lt⟩ := hex_ε₀
  refine ⟨C, hC_pos, ε₀, hε₀_pos, fun ε hε_pos hε_le y hy ↦ ?_⟩
  have hy_2r : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r) :=
    Metric.ball_subset_ball (by linarith) hy
  have hε_pow_pos : 0 < ε ^ β := Real.rpow_pos_of_pos hε_pos _
  let a : ℝ := L ^ (1 + β) / ((1 + α) * ε ^ β)
  have ha_pos : 0 < a := div_pos hL_pow_pos (mul_pos h1α_pos hε_pow_pos)
  have hrad_eq : 1 / (2 * a) = C₀ * ε ^ β := by
    simp only [a, C₀]
    field_simp [hL_pow_pos.ne', h1α_pos.ne', hε_pow_pos.ne']
  let q_par : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ a * ‖w‖ ^ 2 + ⟪gradient f y, w⟫_ℝ + (f y + ε)
  obtain ⟨h₀, hh₀_epi, hgp₀_mem, hball₀_sub⟩ :
      ∃ h₀ ∈ epigraph Set.univ q_par,
        graphPoint q_par 0 ∈ Metric.closedBall h₀ (1 / (2 * a)) ∧
        Metric.closedBall h₀ (1 / (2 * a)) ⊆ epigraph Set.univ q_par :=
    exists_closedBall_subset_epigraph_paraboloid ha_pos (gradient f y) (f y + ε) 0
  let p_shift : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := WithLp.toLp 2 (y, 0)
  let h₁ : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := h₀ + p_shift
  let p_touch : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := WithLp.toLp 2 (y, f y + ε)
  have hp_touch_eq : p_touch = graphPoint q_par 0 + p_shift := by
    rw [graphPoint_def]
    exact WithLp.ofLp_injective 2
      (Prod.ext (by simp [p_touch, p_shift]) (by simp [p_touch, p_shift, q_par]))
  have hp_touch_mem₀ : p_touch ∈ Metric.closedBall h₁ (C₀ * ε ^ β) := by
    rw [hp_touch_eq, ← hrad_eq, Metric.mem_closedBall, dist_eq_norm]
    have hdiff : graphPoint q_par 0 + p_shift - h₁ = graphPoint q_par 0 - h₀ := by
      simp only [h₁]; abel
    rw [hdiff, ← dist_eq_norm, ← Metric.mem_closedBall]
    exact hgp₀_mem
  let R₀ : ℝ := C₀ * ε ^ β
  let R : ℝ := C * ε ^ β
  have hR_pos : 0 < R := mul_pos hC_pos hε_pow_pos
  have hR₀_pos : 0 < R₀ := mul_pos hC₀_pos hε_pow_pos
  have hR_le_R₀ : R ≤ R₀ := mul_le_mul_of_nonneg_right hC_le_C₀ hε_pow_pos.le
  let θ : ℝ := R / R₀
  have hθ_pos : 0 < θ := div_pos hR_pos hR₀_pos
  have hθ_le_one : θ ≤ 1 := (div_le_one hR₀_pos).mpr hR_le_R₀
  have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le_one
  let h : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := (1 - θ) • p_touch + θ • h₁
  have hp_touch_mem : p_touch ∈ Metric.closedBall h R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : p_touch - h = θ • (p_touch - h₁) := by
      simp only [h, sub_smul, one_smul, smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hθ_pos.le]
    have hp_norm : ‖p_touch - h₁‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, R₀] using hp_touch_mem₀
    calc θ * ‖p_touch - h₁‖ ≤ θ * R₀ := mul_le_mul_of_nonneg_left hp_norm hθ_pos.le
      _ = R := div_mul_cancel₀ R hR₀_pos.ne'
  have hball_sub_ball₁ : Metric.closedBall h R ⊆ Metric.closedBall h₁ R₀ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hsplit : z - h₁ = (z - h) + (1 - θ) • (p_touch - h₁) := by
      simp only [h, sub_smul, one_smul, smul_sub]; abel
    have hp_norm : ‖p_touch - h₁‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, R₀] using hp_touch_mem₀
    calc ‖z - h₁‖ ≤ ‖z - h‖ + ‖(1 - θ) • (p_touch - h₁)‖ := hsplit ▸ norm_add_le _ _
      _ = ‖z - h‖ + (1 - θ) * ‖p_touch - h₁‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1θ_nonneg]
      _ ≤ R + (1 - θ) * R₀ :=
          add_le_add hz (mul_le_mul_of_nonneg_left hp_norm h1θ_nonneg)
      _ = R₀ := by simp only [θ]; field_simp [hR₀_pos.ne']; ring
  have hdist_gp_touch : ‖p_touch - graphPoint f y‖ = ε := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hε_pos.le, WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (p_touch - graphPoint f y).fst = 0 := by
      rw [WithLp.sub_fst, graphPoint_fst]; simp [p_touch]
    have hsnd : (p_touch - graphPoint f y).snd = ε := by
      rw [WithLp.sub_snd, graphPoint_snd]; simp [p_touch]
    rw [hfst, hsnd, norm_zero, Real.norm_of_nonneg hε_pos.le]; ring
  have hinfDist : Metric.infDist (graphPoint f y) (Metric.closedBall h R) ≤ ε := by
    calc Metric.infDist (graphPoint f y) (Metric.closedBall h R)
        ≤ dist (graphPoint f y) p_touch := Metric.infDist_le_dist_of_mem hp_touch_mem
      _ = ‖p_touch - graphPoint f y‖ := by rw [dist_comm, dist_eq_norm]
      _ = ε := hdist_gp_touch
  have hnorm_z : ∀ z ∈ Metric.closedBall h R,
      ‖z - graphPoint f y‖ ≤ ε + 2 * C * ε ^ β := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have htri1 : ‖z - p_touch‖ ≤ 2 * R := by
      have hp_norm : ‖p_touch - h‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp_touch_mem
      calc ‖z - p_touch‖ = ‖(z - h) - (p_touch - h)‖ := by abel_nf
        _ ≤ ‖z - h‖ + ‖p_touch - h‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hz hp_norm
        _ = 2 * R := by ring
    calc ‖z - graphPoint f y‖
        = ‖(z - p_touch) + (p_touch - graphPoint f y)‖ := by abel_nf
      _ ≤ ‖z - p_touch‖ + ‖p_touch - graphPoint f y‖ := norm_add_le _ _
      _ ≤ 2 * R + ε := add_le_add htri1 hdist_gp_touch.le
      _ = ε + 2 * C * ε ^ β := by simp only [R]; ring
  have hrad_sum_lt_r : ε + 2 * C * ε ^ β < r := by
    have hpow_mono : ε ^ β ≤ ε₀ ^ β := Real.rpow_le_rpow hε_pos.le hε_le hβ_nonneg
    have hmul_mono : 2 * C * ε ^ β ≤ 2 * C * ε₀ ^ β :=
      mul_le_mul_of_nonneg_left hpow_mono (by positivity)
    linarith
  refine ⟨h, fun z hz ↦ ?_, hinfDist, hnorm_z⟩
  have hz_norm := hnorm_z z hz
  have hz_fst_lt : z.fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hfst_le : ‖z.fst - y‖ ≤ ‖z - graphPoint f y‖ := by
      have hsq : ‖z.fst - y‖ ^ 2 ≤ ‖z - graphPoint f y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hfst_eq : (z - graphPoint f y).fst = z.fst - y := by
          rw [WithLp.sub_fst, graphPoint_fst]
        rw [hfst_eq]
        linarith [sq_nonneg ‖(z - graphPoint f y).snd‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hy_norm : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    calc ‖z.fst‖ = ‖(z.fst - y) + y‖ := by abel_nf
      _ ≤ ‖z.fst - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ ‖z - graphPoint f y‖ + ‖y‖ := add_le_add hfst_le le_rfl
      _ < r + r := add_lt_add (hz_norm.trans_lt hrad_sum_lt_r) hy_norm
      _ = 2 * r := by ring
  have hz_in_ball₁ : z ∈ Metric.closedBall h₁ (1 / (2 * a)) := by
    rw [hrad_eq]
    exact hball_sub_ball₁ hz
  have hz_shift : z - p_shift ∈ Metric.closedBall h₀ (1 / (2 * a)) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_in_ball₁ ⊢
    have heq : z - p_shift - h₀ = z - h₁ := by simp only [h₁]; abel
    rwa [heq]
  have hz_qpar := (mem_epigraph_iff.mp (hball₀_sub hz_shift)).2
  have hzfst_sub : (z - p_shift).fst = z.fst - y := by simp [p_shift]
  have hzsnd_sub : (z - p_shift).snd = z.snd := by simp [p_shift]
  rw [hzfst_sub, hzsnd_sub] at hz_qpar
  have htaylor := le_holder_paraboloid_of_gradient_holder hα₀ hf_diff hL_pos.le hgrad
    hz_fst_lt hy_2r
  have hyoung := holder_paraboloid_le_quadratic_add_eps hα₀ hα₁ hL_pos hε_pos
    (norm_nonneg (z.fst - y))
  rw [mem_epigraph_iff]
  refine ⟨hz_fst_lt, ?_⟩
  have hqpar_val : q_par (z.fst - y) =
      (L ^ (1 + holderDualExp α) / ((1 + α) * ε ^ holderDualExp α)) * ‖z.fst - y‖ ^ 2 +
        ⟪gradient f y, z.fst - y⟫_ℝ + (f y + ε) := rfl
  rw [hqpar_val] at hz_qpar
  linarith

/-- Local epigraph approximate inner ball condition on balls: for $0 < \alpha \le 1$, $r > 0$, and
$f \in C^{1,\alpha}(B(0, 2r))$, there exist $C > 0$ and $\varepsilon_0 > 0$ such that
$\mathrm{epi}(f|_{B(0, 2r)})$ satisfies $\mathrm{AIB}_{B(0, r)}(C \varepsilon^\beta, \varepsilon)$
for all $0 < \varepsilon \le \varepsilon_0$, where $\beta = (1 - \alpha)/(1 + \alpha)$. -/
theorem exists_epigraphSatisfiesAIB_of_isC1AlphaOn_ball {d : ℕ} {α r : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsC1AlphaOn α f (Metric.ball 0 (2 * r))) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      EpigraphSatisfiesAIB (Metric.ball 0 (2 * r)) f (Metric.ball 0 r)
        (C * ε ^ holderDualExp α) ε := by
  obtain ⟨C, hC, ε₀, hε₀, hmain⟩ :=
    exists_closedBall_epigraph_and_norm_sub_le_of_isC1AlphaOn_ball hα₀ hα₁ hr hf
  refine ⟨C, hC, ε₀, hε₀, fun ε hε_pos hε_le ↦ ?_⟩
  rw [epigraphSatisfiesAIB_iff]
  intro y hy
  obtain ⟨h, hsub, hdist, -⟩ := hmain ε hε_pos hε_le y hy
  exact ⟨h, hsub, hdist⟩

/-! ### 5. Local Epigraph Approximate Inner Ball Condition for $C^{1,\alpha}_{\mathrm{loc}}$ -/

/-- Forward local epigraph characterization on $\mathbb{R}^n$: if $0 < \alpha \le 1$ and
$f \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$, then for every $x \in \mathbb{R}^n$ and $r > 0$
there exist $C > 0$ and $\varepsilon_0 > 0$ such that $\mathrm{epi}(f)$ satisfies
$\mathrm{AIB}_{\overline{B}(x, r)}(C \varepsilon^\beta, \varepsilon)$ for every
$0 < \varepsilon \le \varepsilon_0$, where $\beta = (1 - \alpha)/(1 + \alpha)$. -/
theorem exists_epigraphSatisfiesAIB_closedBall_of_isC1AlphaLoc {n : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1AlphaLoc α f) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      EpigraphSatisfiesAIB Set.univ f (Metric.closedBall x r) (C * ε ^ holderDualExp α) ε := by
  let R : ℝ := ‖x‖ + r + 1
  have hR_pos : 0 < R := by positivity
  have h2R_pos : 0 < 2 * R := by positivity
  have hf_ball : IsC1AlphaOn α f (Metric.ball 0 (2 * R)) :=
    (isC1AlphaLoc_iff_forall_ball.mp hf) 0 (2 * R) h2R_pos
  obtain ⟨C, hC, ε₀, hε₀, haib⟩ :=
    exists_epigraphSatisfiesAIB_of_isC1AlphaOn_ball hα₀ hα₁ hR_pos hf_ball
  have hsub : Metric.closedBall x r ⊆ Metric.ball 0 R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ r + ‖x‖ := add_le_add hy le_rfl
      _ < R := by simp only [R]; linarith
  refine ⟨C, hC, ε₀, hε₀, fun ε hε_pos hε_le ↦ ?_⟩
  exact ((haib ε hε_pos hε_le).mono_set hsub).mono_domain (Set.subset_univ _)

end Papers.arxiv_2610_36238
