module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999, https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Differentiability, Generalized Gradient, Jung's Inequality, and Normal Projections

This module proves the foundational geometric results on the distance function `Metric.infDist`
and Lieutier's generalized gradient `generalizedGrad` from Borrelli–Follet–Thibert
(*Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach*, arXiv:2602.12999):

- **Differentiability of `d_K`**: `differentiableAt_infDist_iff_mem_unpSet`,
  `hasFDerivAt_infDist_of_mem_unpSet`, and `hasGradientAt_infDist_of_mem_unpSet`;
- **Norm formula and convex-hull geometry**: `norm_sub_minBallCenter_sq_add_minBallRadius_sq`,
  `prop_expression_grad_g_rayon`, `norm_generalizedGrad_sq`, `norm_generalizedGrad_le_one`,
  `norm_generalizedGrad_eq_one_iff`, `inner_sub_minBallCenter_nonneg_of_mem_metricProjSet`, and
  `norm_sub_ge_norm_minBallCenter_sub_of_mem_convexHull`;
- **$\mu$-reach monotonicity and equivalence at $\mu = 1$**: `muReach_mono`,
  `muReach_one_eq_medialReachEdist`, and `muReach_one_eq_federerReachEdist`;
- **Jung's inequality and its consequence on the medial axis**: `theo_jung`,
  `lem_consequence_jung_sin`, and `lem_consequence_jung`;
- **Orthogonality of shortest-distance segments to $C^1$ submanifolds**:
  `lem_normale_distance_min_variete` and `lem_normale_distance_min_variete_of_sliceChart`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

variable {n : ℕ}

/-- For a closed nonempty set $K \subseteq \mathbb{E}^n$, any point $p \notin K$ has strictly
positive distance to $K$. -/
lemma infDist_pos_of_notMem {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)} (hpK : p ∉ K) :
    0 < Metric.infDist p K := by
  refine lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ hpK ?_
  exact hK.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hK_ne).mpr h0.symm

/-- If $p$ has a unique nearest point in $K$, the smallest enclosing ball center of $\Gamma_K(p)$
is that unique nearest point. -/
lemma minBallCenter_eq_nearestPointProj_of_mem_unpSet {K : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.unpSet K) :
    minBallCenter K p = Metric.nearestPointProj K p := by
  have hne := Metric.metricProjSet_nonempty_of_mem_unpSet hp
  rw [minBallCenter_eq_circumcenter hne]
  symm
  refine Metric.eq_circumcenter_of_isCircumcenter hne (isBounded_metricProjSet K p) ?_
  rw [Metric.isCircumcenter_iff, Metric.metricProjSet_eq_singleton_of_mem_unpSet hp]
  intro x
  rw [Metric.circumradius_singleton, Metric.circumradius_singleton, dist_self]
  exact dist_nonneg

/-- If $p$ has a unique nearest point in $K$, the smallest enclosing ball of $\Gamma_K(p)$ has
radius $0$. -/
lemma minBallRadius_eq_zero_of_mem_unpSet {K : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.unpSet K) :
    minBallRadius K p = 0 := by
  rw [minBallRadius_def, minBallCenter_eq_nearestPointProj_of_mem_unpSet hp,
    Metric.metricProjSet_eq_singleton_of_mem_unpSet hp, Metric.circumradius_singleton, dist_self]

/-- On the unique nearest point set, the generalized gradient equals the unit vector from the
projection $\pi_K(p)$ to $p$. -/
lemma generalizedGrad_eq_of_mem_unpSet {K : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.unpSet K) :
    generalizedGrad K p =
      (‖p - Metric.nearestPointProj K p‖)⁻¹ • (p - Metric.nearestPointProj K p) := by
  rw [generalizedGrad_def, minBallCenter_eq_nearestPointProj_of_mem_unpSet hp,
    ← Metric.dist_nearestPointProj_of_mem_unpSet hp, dist_eq_norm]

/-- At any point $p \notin K$ with a unique nearest point in a closed nonempty set $K$, the
distance function $d_K$ has Fréchet derivative given by the inner product with
$\frac{p - \pi_K(p)}{d_K(p)}$. -/
theorem hasFDerivAt_infDist_of_mem_unpSet {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)}
    (hpK : p ∉ K) (hp : p ∈ Metric.unpSet K) :
    HasFDerivAt (fun x ↦ Metric.infDist x K)
      (innerSL ℝ ((Metric.infDist p K)⁻¹ • (p - Metric.nearestPointProj K p))) p := by
  have hpos := infDist_pos_of_notMem hK_ne hK hpK
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt p
    (Metric.hasFDerivAt_infDist_sq hK_ne hK hp)
  have hfun : (fun x ↦ Real.sqrt (Metric.infDist x K ^ 2)) = fun x ↦ Metric.infDist x K :=
    funext fun _ ↦ Real.sqrt_sq Metric.infDist_nonneg
  have hderiv :
      (1 / (2 * Real.sqrt (Metric.infDist p K ^ 2))) •
        ((2 : ℝ) • innerSL ℝ (p - Metric.nearestPointProj K p)) =
      innerSL ℝ ((Metric.infDist p K)⁻¹ • (p - Metric.nearestPointProj K p)) := by
    rw [Real.sqrt_sq hpos.le, smul_smul, map_smul]; congr 1; field_simp [hpos.ne']
  simpa only [Function.comp_def, hfun, hderiv] using hcomp

/-- At any point $p \notin K$ with a unique nearest point in a closed nonempty set $K$, the
distance function $d_K$ has gradient $\frac{p - \pi_K(p)}{\|p - \pi_K(p)\|}$. -/
theorem hasGradientAt_infDist_of_mem_unpSet {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)}
    (hpK : p ∉ K) (hp : p ∈ Metric.unpSet K) :
    HasGradientAt (fun x ↦ Metric.infDist x K)
      ((‖p - Metric.nearestPointProj K p‖)⁻¹ • (p - Metric.nearestPointProj K p)) p := by
  rw [hasGradientAt_iff_hasFDerivAt, ← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hp]
  exact hasFDerivAt_infDist_of_mem_unpSet hK_ne hK hpK hp

/-- At any point $p \notin K$ with a unique nearest point in a closed nonempty set $K$, the
classical gradient of $d_K$ agrees with `generalizedGrad K p`. -/
theorem hasGradientAt_infDist_generalizedGrad_of_mem_unpSet {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)}
    (hpK : p ∉ K) (hp : p ∈ Metric.unpSet K) :
    HasGradientAt (fun x ↦ Metric.infDist x K) (generalizedGrad K p) p := by
  rw [generalizedGrad_eq_of_mem_unpSet hp]
  exact hasGradientAt_infDist_of_mem_unpSet hK_ne hK hpK hp

private lemma hasDerivAt_line_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {p v : E} (hL : HasFDerivAt f L p) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • v)) (L v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp0 : p + (0 : ℝ) • v = p := by simp
  exact (hp0.symm ▸ hL).comp_hasDerivAt (0 : ℝ) hline

private lemma slope_tendsto_of_hasDerivAt {g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have h1 : Tendsto (fun t : ℝ ↦ slope g 0 t) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt hx)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope_def_field, div_eq_inv_mul]

/-- For a closed nonempty set $K \subseteq \mathbb{E}^n$ and $p \notin K$, the distance function
$d_K$ is differentiable at $p$ if and only if $p$ has a unique nearest point in $K$. -/
theorem differentiableAt_infDist_iff_mem_unpSet {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)} (hpK : p ∉ K) :
    DifferentiableAt ℝ (fun x ↦ Metric.infDist x K) p ↔ p ∈ Metric.unpSet K := by
  constructor
  · intro hdiff
    set L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fderiv ℝ (fun x ↦ Metric.infDist x K) p
    have hL : HasFDerivAt (fun x ↦ Metric.infDist x K) L p := hdiff.hasFDerivAt
    set g : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm L
    have hLg : ∀ v, L v = ⟪g, v⟫ := fun v ↦ by simp [g]
    have hg_le : ‖g‖ ≤ 1 := by
      have htend := slope_tendsto_of_hasDerivAt (hasDerivAt_line_of_hasFDerivAt (v := g) hL)
      simp only [zero_smul, add_zero] at htend
      have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t⁻¹ * (Metric.infDist (p + t • g) K - Metric.infDist p K) ≤ ‖g‖ := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have htri : Metric.infDist (p + t • g) K ≤ Metric.infDist p K + dist (p + t • g) p :=
          Metric.infDist_le_infDist_add_dist
        have hdist : dist (p + t • g) p = t * ‖g‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        rw [hdist] at htri
        calc t⁻¹ * (Metric.infDist (p + t • g) K - Metric.infDist p K)
            ≤ t⁻¹ * (t * ‖g‖) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
          _ = ‖g‖ := by field_simp [ht.ne']
      have hle : L g ≤ ‖g‖ := le_of_tendsto htend hbound
      rw [hLg g, real_inner_self_eq_norm_sq] at hle
      by_cases hg0 : ‖g‖ = 0
      · linarith
      · have : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0); nlinarith
    set d : ℝ := Metric.infDist p K
    have hd_pos : 0 < d := infDist_pos_of_notMem hK_ne hK hpK
    have huniq : ∀ q ∈ Metric.metricProjSet K p, q = p - d • g := by
      intro q hq
      have hqK : q ∈ K := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).1
      have hqd : ‖p - q‖ = d := by
        rw [← dist_eq_norm]; exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2
      have htend := slope_tendsto_of_hasDerivAt (hasDerivAt_line_of_hasFDerivAt (v := q - p) hL)
      simp only [zero_smul, add_zero] at htend
      have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t⁻¹ * (Metric.infDist (p + t • (q - p)) K - d) ≤ -d := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hinf_le := Metric.infDist_le_dist_of_mem (x := p + t • (q - p)) hqK
        have hdist : dist (p + t • (q - p)) q = (1 - t) * d := by
          rw [dist_eq_norm, show p + t • (q - p) - q = (1 - t) • (p - q) by module,
            norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), hqd]
        rw [hdist] at hinf_le
        calc t⁻¹ * (Metric.infDist (p + t • (q - p)) K - d)
            ≤ t⁻¹ * (-t * d) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.1.le)
          _ = -d := by field_simp [ht.1.ne']
      have hle : L (q - p) ≤ -d := le_of_tendsto htend hbound
      have hinner : d ≤ ⟪g, p - q⟫ := by
        rw [hLg (q - p)] at hle
        have hneg : ⟪g, q - p⟫ = -⟪g, p - q⟫ := by rw [← inner_neg_right, neg_sub]
        linarith
      have hsq_le : ‖(p - q) - d • g‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hd_pos.le, inner_smul_right,
          real_inner_comm g (p - q), hqd]
        have hg_sq : ‖g‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g]
        nlinarith [sq_nonneg d]
      have hpq : p - q = d • g := sub_eq_zero.mp <| norm_eq_zero.mp <| by
        nlinarith [norm_nonneg ((p - q) - d • g)]
      calc q = p - (p - q) := by abel
        _ = p - d • g := by rw [hpq]
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
    obtain ⟨q₀, hq₀⟩ := Metric.metricProjSet_nonempty hK_ne hK p
    exact ⟨q₀, hq₀, fun q hq ↦ by rw [huniq q hq, huniq q₀ hq₀]⟩
  · intro hp
    exact (hasFDerivAt_infDist_of_mem_unpSet hK_ne hK hpK hp).differentiableAt

/-- Pythagorean relation between the distance $d_K(p)$, the center $\Omega_K(p)$ of the smallest
enclosing ball of $\Gamma_K(p)$, and its radius $\mathscr{R}_K(p)$:
$\|p - \Omega_K(p)\|^2 + \mathscr{R}_K(p)^2 = d_K(p)^2$. -/
theorem norm_sub_minBallCenter_sq_add_minBallRadius_sq
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK : IsClosed K)
    (p : EuclideanSpace ℝ (Fin n)) :
    ‖p - minBallCenter K p‖ ^ 2 + minBallRadius K p ^ 2 = Metric.infDist p K ^ 2 := by
  set S := Metric.metricProjSet K p
  set c := minBallCenter K p
  set R := minBallRadius K p
  set d := Metric.infDist p K
  have hc_hull : c ∈ convexHull ℝ (Metric.circumcenterContactSet S c) :=
    (Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet
      (Metric.metricProjSet_nonempty hK_ne hK p) (isCompact_metricProjSet hK p)).mp
      (isCircumcenter_minBallCenter hK_ne hK p)
  set val : ℝ := (d ^ 2 - R ^ 2 - ‖c - p‖ ^ 2) / 2
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪x - c, c - p⟫ = val}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b _ _ hab
    change ⟪(a • x + b • y) - c, c - p⟫ = val
    have hsplit : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by module
    rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have hx' : ⟪x - c, c - p⟫ = val := hx
    have hy' : ⟪y - c, c - p⟫ = val := hy
    rw [hx', hy', ← add_mul, hab, one_mul]
  have hsub : Metric.circumcenterContactSet S c ⊆ H := by
    intro q hq
    rw [Metric.mem_circumcenterContactSet] at hq
    have hqd : ‖q - p‖ = d := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq.1).2
    have hqR : ‖q - c‖ = R := by
      rw [← dist_eq_norm, dist_comm, show R = Metric.circumradius S c from minBallRadius_def K p]
      exact hq.2
    have hexp : ‖q - p‖ ^ 2 = ‖q - c‖ ^ 2 + 2 * ⟪q - c, c - p⟫ + ‖c - p‖ ^ 2 := by
      rw [show q - p = (q - c) + (c - p) by abel, norm_add_sq_real]
    rw [hqd, hqR] at hexp
    change ⟪q - c, c - p⟫ = val
    simp only [val]; linarith
  have hzero : 0 = val := by
    simpa [H, sub_self, inner_zero_left] using convexHull_min hsub hH_conv hc_hull
  rw [norm_sub_rev]; simp only [val] at hzero; linarith

/-- Squared-norm identity for the generalized gradient at $p \notin K$. -/
theorem norm_generalizedGrad_sq {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)} (hpK : p ∉ K) :
    ‖generalizedGrad K p‖ ^ 2 = 1 - (minBallRadius K p / Metric.infDist p K) ^ 2 := by
  have hd := infDist_pos_of_notMem hK_ne hK hpK
  have hpyth := norm_sub_minBallCenter_sq_add_minBallRadius_sq hK_ne hK p
  rw [generalizedGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    mul_pow, inv_pow, div_pow,
    show ‖p - minBallCenter K p‖ ^ 2 = Metric.infDist p K ^ 2 - minBallRadius K p ^ 2 by linarith]
  field_simp [hd.ne']

/-- Norm formula for Lieutier's generalized gradient:
$\|\nabla d_K(p)\| = \sqrt{1 - (\mathscr{R}_K(p) / d_K(p))^2}$. -/
theorem prop_expression_grad_g_rayon {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)} (hpK : p ∉ K) :
    ‖generalizedGrad K p‖ =
      Real.sqrt (1 - (minBallRadius K p / Metric.infDist p K) ^ 2) := by
  rw [← norm_generalizedGrad_sq hK_ne hK hpK, Real.sqrt_sq (norm_nonneg _)]

/-- The generalized gradient always has norm at most $1$. -/
theorem norm_generalizedGrad_le_one {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK : IsClosed K) (p : EuclideanSpace ℝ (Fin n)) :
    ‖generalizedGrad K p‖ ≤ 1 := by
  by_cases hpK : p ∈ K
  · simp [generalizedGrad_def, Metric.infDist_zero_of_mem hpK]
  · have hle1 : ‖generalizedGrad K p‖ ^ 2 ≤ 1 := by
      rw [norm_generalizedGrad_sq hK_ne hK hpK]
      linarith [sq_nonneg (minBallRadius K p / Metric.infDist p K)]
    nlinarith [norm_nonneg (generalizedGrad K p)]

/-- For a closed nonempty set $K$ and $p \notin K$, $\|\nabla d_K(p)\| = 1$ if and only if $p$
has a unique nearest point in $K$. -/
theorem norm_generalizedGrad_eq_one_iff {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)} (hpK : p ∉ K) :
    ‖generalizedGrad K p‖ = 1 ↔ p ∈ Metric.unpSet K := by
  have hd := infDist_pos_of_notMem hK_ne hK hpK
  constructor
  · intro h1
    have hsq := norm_generalizedGrad_sq hK_ne hK hpK
    rw [h1, one_pow] at hsq
    have hR0 : minBallRadius K p = 0 := by
      have h0 : minBallRadius K p / Metric.infDist p K = 0 := sq_eq_zero_iff.mp (by linarith)
      exact (div_eq_zero_iff.mp h0).resolve_right hd.ne'
    have hall : ∀ q ∈ Metric.metricProjSet K p, q = minBallCenter K p := by
      intro q hq
      have hle : dist (minBallCenter K p) q ≤ minBallRadius K p := by
        rw [minBallRadius_def]
        exact Metric.dist_le_circumradius (isBounded_metricProjSet K p) hq (minBallCenter K p)
      rw [hR0] at hle
      exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
    obtain ⟨q₀, hq₀⟩ := Metric.metricProjSet_nonempty hK_ne hK p
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
    exact ⟨q₀, hq₀, fun q hq ↦ by rw [hall q hq, hall q₀ hq₀]⟩
  · intro hp
    rw [prop_expression_grad_g_rayon hK_ne hK hpK,
      minBallRadius_eq_zero_of_mem_unpSet hp, zero_div, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_one]

/-- For a closed nonempty set $K$ and $p \notin K$, $\|\nabla d_K(p)\| = 1$ if and only if $d_K$
is differentiable at $p$. -/
theorem norm_generalizedGrad_eq_one_iff_differentiableAt {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)} (hpK : p ∉ K) :
    ‖generalizedGrad K p‖ = 1 ↔ DifferentiableAt ℝ (fun x ↦ Metric.infDist x K) p :=
  (norm_generalizedGrad_eq_one_iff hK_ne hK hpK).trans
    (differentiableAt_infDist_iff_mem_unpSet hK_ne hK hpK).symm

/-- Every projection $q \in \Gamma_K(p)$ lies in the closed half-space
$\{x \mid \langle x - \Omega_K(p), \Omega_K(p) - p \rangle \ge 0\}$. -/
theorem inner_sub_minBallCenter_nonneg_of_mem_metricProjSet
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK : IsClosed K)
    {p q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Metric.metricProjSet K p) :
    0 ≤ ⟪q - minBallCenter K p, minBallCenter K p - p⟫ := by
  have hpyth := norm_sub_minBallCenter_sq_add_minBallRadius_sq hK_ne hK p
  have hqd : ‖q - p‖ = Metric.infDist p K := by
    rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2
  have hqR : ‖q - minBallCenter K p‖ ≤ minBallRadius K p := by
    rw [← dist_eq_norm, dist_comm, minBallRadius_def]
    exact Metric.dist_le_circumradius (isBounded_metricProjSet K p) hq (minBallCenter K p)
  have hqR_sq : ‖q - minBallCenter K p‖ ^ 2 ≤ minBallRadius K p ^ 2 := by
    nlinarith [norm_nonneg (q - minBallCenter K p), minBallRadius_nonneg K p]
  have hexp : ‖q - p‖ ^ 2 = ‖q - minBallCenter K p‖ ^ 2 +
      2 * ⟪q - minBallCenter K p, minBallCenter K p - p⟫ + ‖minBallCenter K p - p‖ ^ 2 := by
    rw [show q - p = (q - minBallCenter K p) + (minBallCenter K p - p) by abel, norm_add_sq_real]
  rw [hqd, norm_sub_rev (minBallCenter K p) p] at hexp
  linarith

/-- Every point $c' \in \mathrm{conv}(\Gamma_K(p))$ lies in the closed half-space
$\{x \mid \langle x - \Omega_K(p), \Omega_K(p) - p \rangle \ge 0\}$. -/
theorem inner_sub_minBallCenter_nonneg_of_mem_convexHull
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK : IsClosed K)
    {p c' : EuclideanSpace ℝ (Fin n)} (hc' : c' ∈ convexHull ℝ (Metric.metricProjSet K p)) :
    0 ≤ ⟪c' - minBallCenter K p, minBallCenter K p - p⟫ := by
  set c := minBallCenter K p
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ ⟪x - c, c - p⟫}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ ⟪(a • x + b • y) - c, c - p⟫
    have hsplit : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by module
    rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have hx' : 0 ≤ ⟪x - c, c - p⟫ := hx
    have hy' : 0 ≤ ⟪y - c, c - p⟫ := hy
    positivity
  exact convexHull_min
    (fun _ hq ↦ inner_sub_minBallCenter_nonneg_of_mem_metricProjSet hK_ne hK hq) hH_conv hc'

/-- The smallest enclosing ball center $\Omega_K(p)$ is the closest point to $p$ in
$\mathrm{conv}(\Gamma_K(p))$. -/
theorem norm_sub_ge_norm_minBallCenter_sub_of_mem_convexHull
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK : IsClosed K)
    {p c' : EuclideanSpace ℝ (Fin n)} (hc' : c' ∈ convexHull ℝ (Metric.metricProjSet K p)) :
    ‖minBallCenter K p - p‖ ≤ ‖c' - p‖ := by
  have hinner := inner_sub_minBallCenter_nonneg_of_mem_convexHull hK_ne hK hc'
  have hexp : ‖c' - p‖ ^ 2 = ‖c' - minBallCenter K p‖ ^ 2 +
      2 * ⟪c' - minBallCenter K p, minBallCenter K p - p⟫ + ‖minBallCenter K p - p‖ ^ 2 := by
    rw [show c' - p = (c' - minBallCenter K p) + (minBallCenter K p - p) by abel, norm_add_sq_real]
  have hsq : ‖minBallCenter K p - p‖ ^ 2 ≤ ‖c' - p‖ ^ 2 := by
    nlinarith [sq_nonneg ‖c' - minBallCenter K p‖]
  nlinarith [norm_nonneg (minBallCenter K p - p), norm_nonneg (c' - p)]

/-- Inner-product lower bound for any point $c' \in \mathrm{conv}(\Gamma_K(p))$ against
$p - \Omega_K(p)$. -/
theorem inner_sub_le_neg_norm_minBallCenter_sub_sq_of_mem_convexHull
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK : IsClosed K)
    {p c' : EuclideanSpace ℝ (Fin n)} (hc' : c' ∈ convexHull ℝ (Metric.metricProjSet K p)) :
    ⟪c' - p, p - minBallCenter K p⟫ ≤ -‖minBallCenter K p - p‖ ^ 2 := by
  have hinner := inner_sub_minBallCenter_nonneg_of_mem_convexHull hK_ne hK hc'
  have hdecomp : ⟪c' - p, p - minBallCenter K p⟫ =
      -⟪c' - minBallCenter K p, minBallCenter K p - p⟫ - ‖minBallCenter K p - p‖ ^ 2 := by
    rw [show c' - p = (c' - minBallCenter K p) + (minBallCenter K p - p) by abel,
      show p - minBallCenter K p = -(minBallCenter K p - p) by abel,
      inner_add_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  linarith

/-- The $\mu$-reach is antitone in $\mu$: if $\mu_1 \le \mu_2$, then
$\mathrm{reach}_{\mu_2}(K) \le \mathrm{reach}_{\mu_1}(K)$. -/
theorem muReach_mono {K : Set (EuclideanSpace ℝ (Fin n))} {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    muReach μ₂ K ≤ muReach μ₁ K := by
  rw [muReach_def, muReach_def]
  exact sSup_le_sSup fun r hr p hpK hdist ↦ hμ.trans (hr p hpK hdist)

private lemma notMem_of_mem_medialAxisCore {K : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.medialAxisCore K) : p ∉ K := by
  intro hpK
  rw [Metric.mem_medialAxisCore_iff] at hp
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := hp
  rw [Metric.metricProjSet_eq_singleton_of_mem hpK] at hq₁ hq₂
  exact hne (hq₁.trans hq₂.symm)

private lemma mem_unpSet_of_notMem_medialAxisCore {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∉ Metric.medialAxisCore K) : p ∈ Metric.unpSet K := by
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
  obtain ⟨q₀, hq₀⟩ := Metric.metricProjSet_nonempty hK_ne hK p
  refine ⟨q₀, hq₀, fun q hq ↦ ?_⟩
  by_contra hne
  exact hp (Metric.mem_medialAxisCore_iff.mpr ⟨q, hq, q₀, hq₀, hne⟩)

/-- At $\mu = 1$, the $\mu$-reach coincides with the medial reach $\mathrm{reach}(K)$. -/
theorem muReach_one_eq_medialReachEdist {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) :
    muReach 1 K = Metric.medialReachEdist K := by
  apply le_antisymm
  · rw [muReach_def, Metric.medialReachEdist_eq_iInf_medialAxisCore_infEDist]
    refine sSup_le fun r hr ↦ le_iInf₂ fun x hx ↦ ?_
    by_contra hlt
    push Not at hlt
    have hxK : x ∉ K := notMem_of_mem_medialAxisCore hx
    have hge1 : 1 ≤ ‖generalizedGrad K x‖ := hr x hxK hlt.le
    have heq1 : ‖generalizedGrad K x‖ = 1 :=
      le_antisymm (norm_generalizedGrad_le_one hK_ne hK x) hge1
    have hxunp : x ∈ Metric.unpSet K := (norm_generalizedGrad_eq_one_iff hK_ne hK hxK).mp heq1
    exact Metric.notMem_medialAxisCore_of_mem_unpSet hxunp hx
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    refine le_muReach_of_forall fun p hpK hdist ↦ ?_
    have hp_not_med : p ∉ Metric.medialAxisCore K := by
      intro hp_med
      have hreach_le : Metric.medialReachEdist K ≤ Metric.infEDist p K := by
        rw [Metric.medialReachEdist_eq_iInf_medialAxisCore_infEDist]
        exact iInf₂_le p hp_med
      exact not_lt_of_ge (hreach_le.trans hdist) hr
    have hpunp : p ∈ Metric.unpSet K := mem_unpSet_of_notMem_medialAxisCore hK_ne hK hp_not_med
    exact ((norm_generalizedGrad_eq_one_iff hK_ne hK hpK).mpr hpunp).ge

/-- At $\mu = 1$, the $\mu$-reach coincides with Federer's reach `Metric.federerReachEdist K`. -/
theorem muReach_one_eq_federerReachEdist {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) :
    muReach 1 K = Metric.federerReachEdist K := by
  rw [muReach_one_eq_medialReachEdist hK_ne hK, Metric.medialReachEdist_eq_federerReachEdist hK]

/-! ### Jung's inequality and its consequence on the medial axis -/

/-- Jung's inequality in $\mathbb{E}^n$ ($n \ge 1$):
$\sqrt{2(1 + n^{-1})} \cdot \mathrm{Radius}(X) \le \mathrm{Diam}(X)$. -/
theorem theo_jung (hn : 1 ≤ n) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : X.Nonempty) (hbdd : Bornology.IsBounded X) :
    Real.sqrt (2 * (1 + (n : ℝ)⁻¹)) * Metric.circumradius X (Metric.circumcenter hX hbdd) ≤
      Metric.diam X := by
  have hsq := Metric.jung_sq_le hX hbdd
  rw [finrank_euclideanSpace_fin] at hsq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv : 2 * (1 + (n : ℝ)⁻¹) *
      Metric.circumradius X (Metric.circumcenter hX hbdd) ^ 2 ≤ Metric.diam X ^ 2 := by
    have hfac : 2 * ((n : ℝ) + 1) = (n : ℝ) * (2 * (1 + (n : ℝ)⁻¹)) := by
      field_simp [hn_pos.ne']
    rw [hfac] at hsq
    nlinarith
  have hcoeff_nonneg : 0 ≤ 2 * (1 + (n : ℝ)⁻¹) := by positivity
  have hR_nonneg : 0 ≤ Metric.circumradius X (Metric.circumcenter hX hbdd) :=
    Metric.circumradius_nonneg _ _
  have hprod_nonneg : 0 ≤ Real.sqrt (2 * (1 + (n : ℝ)⁻¹)) *
      Metric.circumradius X (Metric.circumcenter hX hbdd) := by positivity
  have hprod_sq : (Real.sqrt (2 * (1 + (n : ℝ)⁻¹)) *
      Metric.circumradius X (Metric.circumcenter hX hbdd)) ^ 2 ≤ Metric.diam X ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcoeff_nonneg]
    exact hdiv
  nlinarith [Metric.diam_nonneg (s := X)]

/-- Semi-angle form of the Jung lower bound on $\|\nabla d_K(p)\|^2$ for any $p \notin K$ and
any pair of points $q_1, q_2$ realizing the diameter of $\Gamma_K(p)$. -/
theorem lem_consequence_jung_sin_of_notMem (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hpK : p ∉ K) (hdiam : dist q₁ q₂ = Metric.diam (Metric.metricProjSet K p)) :
    1 - 2 / (1 + (n : ℝ)⁻¹) * (dist q₁ q₂ / (2 * Metric.infDist p K)) ^ 2 ≤
      ‖generalizedGrad K p‖ ^ 2 := by
  have hd_pos : 0 < Metric.infDist p K := infDist_pos_of_notMem hK_ne hK hpK
  have hSne : (Metric.metricProjSet K p).Nonempty := Metric.metricProjSet_nonempty hK_ne hK p
  have hSbdd : Bornology.IsBounded (Metric.metricProjSet K p) := isBounded_metricProjSet K p
  have hjung := theo_jung hn hSne hSbdd
  rw [← minBallCenter_eq_circumcenter hSne, ← minBallRadius_def, ← hdiam] at hjung
  have hcoeff_pos : 0 < 2 * (1 + (n : ℝ)⁻¹) := by positivity
  have hR_sq : 2 * (1 + (n : ℝ)⁻¹) * minBallRadius K p ^ 2 ≤ dist q₁ q₂ ^ 2 := by
    have hnonneg : 0 ≤ Real.sqrt (2 * (1 + (n : ℝ)⁻¹)) * minBallRadius K p :=
      mul_nonneg (Real.sqrt_nonneg _) (minBallRadius_nonneg K p)
    have hsq := pow_le_pow_left₀ hnonneg hjung 2
    rwa [mul_pow, Real.sq_sqrt hcoeff_pos.le] at hsq
  have hR_le : minBallRadius K p ^ 2 ≤ dist q₁ q₂ ^ 2 / (2 * (1 + (n : ℝ)⁻¹)) :=
    (le_div_iff₀' hcoeff_pos).mpr hR_sq
  have hdiv_le : (minBallRadius K p / Metric.infDist p K) ^ 2 ≤
      2 / (1 + (n : ℝ)⁻¹) * (dist q₁ q₂ / (2 * Metric.infDist p K)) ^ 2 := by
    rw [div_pow]
    have h1 : minBallRadius K p ^ 2 / Metric.infDist p K ^ 2 ≤
        dist q₁ q₂ ^ 2 / (2 * (1 + (n : ℝ)⁻¹)) / Metric.infDist p K ^ 2 :=
      div_le_div_of_nonneg_right hR_le (sq_nonneg _)
    have h2 : dist q₁ q₂ ^ 2 / (2 * (1 + (n : ℝ)⁻¹)) / Metric.infDist p K ^ 2 =
        2 / (1 + (n : ℝ)⁻¹) * (dist q₁ q₂ / (2 * Metric.infDist p K)) ^ 2 := by
      have hden : 1 + (n : ℝ)⁻¹ ≠ 0 := by positivity
      field_simp [hd_pos.ne', hden]
    linarith
  rw [norm_generalizedGrad_sq hK_ne hK hpK]
  linarith

/-- Semi-angle form of the Jung lower bound on the medial axis $\mathscr{M}(K)$. -/
theorem lem_consequence_jung_sin (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Metric.medialAxisCore K)
    (hdiam : dist q₁ q₂ = Metric.diam (Metric.metricProjSet K p)) :
    1 - 2 / (1 + (n : ℝ)⁻¹) * (dist q₁ q₂ / (2 * Metric.infDist p K)) ^ 2 ≤
      ‖generalizedGrad K p‖ ^ 2 :=
  lem_consequence_jung_sin_of_notMem hn hK_ne hK (notMem_of_mem_medialAxisCore hp) hdiam

/-- Inner-product form of the Jung lower bound on $\|\nabla d_K(p)\|^2$ for any $p \notin K$ and
diameter-realizing projections $q_1, q_2 \in \Gamma_K(p)$. -/
theorem lem_consequence_jung_of_notMem (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hpK : p ∉ K) (hq₁ : q₁ ∈ Metric.metricProjSet K p) (hq₂ : q₂ ∈ Metric.metricProjSet K p)
    (hdiam : dist q₁ q₂ = Metric.diam (Metric.metricProjSet K p)) :
    let n₁ := (‖p - q₁‖)⁻¹ • (p - q₁)
    let n₂ := (‖p - q₂‖)⁻¹ • (p - q₂)
    1 - (1 - ⟪n₁, n₂⟫) / (1 + (n : ℝ)⁻¹) ≤ ‖generalizedGrad K p‖ ^ 2 := by
  intro n₁ n₂
  have hd_pos : 0 < Metric.infDist p K := infDist_pos_of_notMem hK_ne hK hpK
  have h1 : ‖p - q₁‖ = Metric.infDist p K := by
    rw [← dist_eq_norm]
    exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq₁).2
  have h2 : ‖p - q₂‖ = Metric.infDist p K := by
    rw [← dist_eq_norm]
    exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq₂).2
  have hdist_sq : dist q₁ q₂ ^ 2 = 2 * Metric.infDist p K ^ 2 * (1 - ⟪n₁, n₂⟫) := by
    rw [dist_eq_norm]
    have hvec : q₁ - q₂ = (p - q₂) - (p - q₁) := by abel
    rw [hvec, norm_sub_sq_real, h1, h2]
    have hinner : ⟪n₁, n₂⟫ = (Metric.infDist p K ^ 2)⁻¹ * ⟪p - q₁, p - q₂⟫ := by
      simp only [n₁, n₂, h1, h2, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hinner, real_inner_comm (p - q₂) (p - q₁)]
    field_simp [hd_pos.ne']
    ring
  have hsin := lem_consequence_jung_sin_of_notMem hn hK_ne hK hpK hdiam
  have heq : 2 / (1 + (n : ℝ)⁻¹) * (dist q₁ q₂ / (2 * Metric.infDist p K)) ^ 2 =
      (1 - ⟪n₁, n₂⟫) / (1 + (n : ℝ)⁻¹) := by
    rw [div_pow, hdist_sq]
    have hden : 1 + (n : ℝ)⁻¹ ≠ 0 := by positivity
    field_simp [hd_pos.ne', hden]
  linarith

/-- Jung lower bound on $\|\nabla d_K(p)\|^2$ for $p \in \mathscr{M}(K)$ in terms of unit
vectors $n_i = (p - q_i) / \|p - q_i\|$ toward diameter-realizing projections $q_1, q_2$. -/
theorem lem_consequence_jung (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) {p q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Metric.medialAxisCore K) (hq₁ : q₁ ∈ Metric.metricProjSet K p)
    (hq₂ : q₂ ∈ Metric.metricProjSet K p)
    (hdiam : dist q₁ q₂ = Metric.diam (Metric.metricProjSet K p)) :
    let n₁ := (‖p - q₁‖)⁻¹ • (p - q₁)
    let n₂ := (‖p - q₂‖)⁻¹ • (p - q₂)
    1 - (1 - ⟪n₁, n₂⟫) / (1 + (n : ℝ)⁻¹) ≤ ‖generalizedGrad K p‖ ^ 2 :=
  lem_consequence_jung_of_notMem hn hK_ne hK (notMem_of_mem_medialAxisCore hp) hq₁ hq₂ hdiam

/-! ### Normal projection onto $C^1$ submanifolds -/

/-- Local slice-chart version of normal projection orthogonality (covering interior points of $C^1$
submanifolds with boundary): if $q \in \Gamma_M(p)$ admits a $C^1$ boundaryless slice chart
flattening $M$ onto $\mathbb{E}^d \times \{0\}$, then $p - q$ belongs to $N_q M$. -/
theorem lem_normale_distance_min_variete_of_sliceChart {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {p q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Metric.metricProjSet M p)
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))}
    (hqe : q ∈ e.source) (he : ContDiffOn ℝ 1 e e.source)
    (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    (hslice : ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) :
    p - q ∈ normalSubspace M q := by
  have hqM : q ∈ M := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).1
  have hslice' : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin (n - d))))) M := by
    rw [TauCeti.isSliceChart_iff]
    intro z hz
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact hslice z hz
  have htan : tangentSubspace M q =
      LinearMap.ker ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin (n - d)))).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) e q)).toLinearMap := by
    rw [tangentSubspace_def]
    exact Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (r := 1) le_rfl hqe hqM hslice'
      ((contMDiffOn_iff_contDiffOn).2 he) ((contMDiffOn_iff_contDiffOn).2 hesymm)
  have he_diff : DifferentiableAt ℝ e q :=
    (he.differentiableOn one_ne_zero).differentiableAt (e.open_source.mem_nhds hqe)
  have hye : e q ∈ e.target := e.map_source hqe
  have hsymm_diff : DifferentiableAt ℝ e.symm (e q) :=
    (hesymm.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hye)
  have hcomp_id : (fderiv ℝ e.symm (e q)).comp (fderiv ℝ e q) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hcomp := hsymm_diff.hasFDerivAt.comp q he_diff.hasFDerivAt
    have hev : (e.symm ∘ e) =ᶠ[𝓝 q] id := by
      filter_upwards [e.open_source.mem_nhds hqe] with z hz
      exact e.left_inv hz
    exact hcomp.unique ((hasFDerivAt_id q).congr_of_eventuallyEq hev)
  rw [mem_normalSubspace_iff]
  intro t ht
  have ht_ker : ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin (n - d)))).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) e q)) t = 0 := by
    rw [htan] at ht
    exact ht
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) e q = fderiv ℝ e q :=
    mfderiv_eq_fderiv
  have ht_snd : ((fderiv ℝ e q) t).2 = 0 := by
    rw [hmf] at ht_ker
    exact ht_ker
  let v : EuclideanSpace ℝ (Fin d) := ((fderiv ℝ e q) t).1
  let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) := (v, 0)
  have hft : (fderiv ℝ e q) t = w := Prod.ext rfl ht_snd
  have hsymm_v : (fderiv ℝ e.symm (e q)) w = t := by
    rw [← hft]
    exact DFunLike.congr_fun hcomp_id t
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ e.symm (e q + s • w)
  have hγ0 : γ 0 = q := by
    simp only [γ, zero_smul, add_zero]
    exact e.left_inv hqe
  have hγ_deriv : HasDerivAt γ t 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ e q + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (e q)
    have h0 : e q + (0 : ℝ) • w = e q := by simp
    have hcomp := (h0.symm ▸ hsymm_diff.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    rw [h0, hsymm_v] at hcomp
    exact hcomp
  have hγ_mem : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ M := by
    have hcont : ContinuousAt (fun s : ℝ ↦ e q + s • w) 0 := by fun_prop
    have htgt : ∀ᶠ s in 𝓝 (0 : ℝ), e q + s • w ∈ e.target :=
      hcont.eventually (by simpa using e.open_target.mem_nhds hye)
    have hq_snd : (e q).2 = 0 := (hslice q hqe).mp hqM
    filter_upwards [htgt] with s hs
    rw [hslice (γ s) (e.map_target hs)]
    have hinv : e (γ s) = e q + s • w := e.right_inv hs
    simp [hinv, w, hq_snd]
  have hmin : IsLocalMin (fun s : ℝ ↦ ‖γ s - p‖ ^ 2) 0 := by
    filter_upwards [hγ_mem] with s hs
    have hle : ‖p - q‖ ≤ ‖p - γ s‖ := (Metric.mem_metricProjSet_iff_norm.mp hq).2 (γ s) hs
    rw [hγ0, norm_sub_rev q p, norm_sub_rev (γ s) p]
    nlinarith [norm_nonneg (p - q), norm_nonneg (p - γ s)]
  have hf_deriv : HasDerivAt (fun s : ℝ ↦ ‖γ s - p‖ ^ 2) (2 * ⟪q - p, t⟫) 0 := by
    simpa [hγ0] using (hγ_deriv.sub_const p).norm_sq
  have hinner : ⟪q - p, t⟫ = 0 := by linarith [hmin.hasDerivAt_eq_zero hf_deriv]
  rw [real_inner_comm, ← neg_sub q p, inner_neg_left, hinner, neg_zero]

/-- For a $C^1$ embedded submanifold $M \subseteq \mathbb{E}^n$ without boundary and any
projection $q \in \Gamma_M(p)$, the vector $p - q$ belongs to the normal subspace $N_q M$. -/
theorem lem_normale_distance_min_variete {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    {p q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Metric.metricProjSet M p) :
    p - q ∈ normalSubspace M q := by
  have hqM : q ∈ M := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hfd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hfc : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - d))) = n - d := finrank_euclideanSpace_fin
  have hd : d ≤ n := hfin ▸ ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM).1
  have hiff := (Manifold.isEmbeddedSubmanifold_iff_of_finrank
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (F := EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin (n - d))) hfd (by rw [hfd, hfc, hfin]; omega)).mp hM
  obtain ⟨e, hqe, hslice, he, hesymm⟩ := hiff q hqM
  refine lem_normale_distance_min_variete_of_sliceChart hq hqe
    ((contMDiffOn_iff_contDiffOn).1 he) ((contMDiffOn_iff_contDiffOn).1 hesymm) fun z hz ↦ ?_
  have := (TauCeti.isSliceChart_iff.mp hslice) z hz
  simpa only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] using this

/-- Orthogonality form of `lem_normale_distance_min_variete`: for any tangent vector $t \in T_q M$,
$\langle q - p, t \rangle = 0$. -/
theorem inner_sub_tangent_eq_zero_of_mem_metricProjSet {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    {p q t : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Metric.metricProjSet M p)
    (ht : t ∈ tangentSubspace M q) :
    ⟪q - p, t⟫ = 0 := by
  have hnorm := mem_normalSubspace_iff.mp (lem_normale_distance_min_variete hM hq) t ht
  rw [real_inner_comm, ← neg_sub p q, inner_neg_right, hnorm, neg_zero]

end Papers.arxiv_2602_12999
