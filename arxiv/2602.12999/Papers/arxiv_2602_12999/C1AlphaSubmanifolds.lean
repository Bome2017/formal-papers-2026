module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Papers.arxiv_2602_12999.C1AlphaAnalysis
import Papers.arxiv_2602_12999.C1MuReach
import Papers.arxiv_2602_12999.DistanceGradient
import Papers.arxiv_2602_12999.LocalGraph
import Papers.arxiv_2602_12999.OffsetReach
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Quantitative Critical Function Bounds for Compact $C^{1,\alpha}$ Submanifolds

This module formalizes the quantitative convergence-rate results for the critical function
$\chi_M(d)$ of compact $C^{1,\alpha}$ submanifolds $M \subseteq \mathbb{E}^n$ without boundary
from Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$ and sets with positive
$\mu$-reach*, arXiv:2602.12999v1):

- **Proposition 4.9** (`prop_lien_c1alpha_grad_g`): near $M$, for
  $p \in \mathscr{M}(M) \cap M^{d_0}$ and diameter-realizing projections
  $q_1, q_2 \in \Gamma_M(p)$, $1 - \|\nabla d_M(p)\|^2 \le C \|q_1 - q_2\|^{2\alpha}$;
- **Theorem 1.3** (`theo_majoration_fonction_critique`): global inequality
  $1 - \|\nabla d_M(p)\|^2 \le C d_M(p)^{2\alpha} (1 - \|\nabla d_M(p)\|^2)^\alpha$ on
  $\mathbb{E}^n \setminus M$, yielding $O(d_M(p)^{2\alpha/(1-\alpha)})$ decay for $\alpha < 1$
  and positive Federer reach (`federerReachEdist_pos_of_isC1AlphaSubmanifold_one`) for
  $\alpha = 1$;
- **Corollary 4.1** (`coro_majoration_fonction_critique`,
  `hasDerivWithinAt_criticalFunction_zero_of_c1alpha`): decay of $1 - \chi_M(d)^2$ and
  right-differentiability $\chi_M'(0^+) = 0$ for $\alpha \in (1/3, 1]$;
- **Joint Non-Vacuity Witness** (`nonvacuity_unitCircle_c1alpha`): unconditional verification of all
  hypotheses on the unit circle $S^1 \subseteq \mathbb{E}^2$.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

/-! ### Proposition 4.9: Generalized gradient bound on the medial axis -/

section MedialAxisBound

private lemma exists_uniform_normal_proj_bound {n d : ℕ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1AlphaSubmanifold α d M) (hM_comp : IsCompact M) (hM_ne : M.Nonempty) :
    ∃ (R K : ℝ), 0 < R ∧ 0 < K ∧
      ∀ q₁ ∈ M, ∀ q₂ ∈ M ∩ Metric.ball q₁ R,
        ‖(normalSubspace M q₁).orthogonalProjectionOnto (q₂ - q₁)‖ ≤
          (K / (1 + α)) * ‖q₂ - q₁‖ ^ (1 + α) := by
  choose R K hR_pos hK_pos hball using fun x : M ↦ prop_graph_uniform_ball hα hM x.2
  obtain ⟨t, ht_cov⟩ := hM_comp.elim_finite_subcover
    (fun x : M ↦ Metric.ball x.1 (R x)) (fun _ ↦ Metric.isOpen_ball)
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hR_pos ⟨q, hq⟩)⟩)
  obtain ⟨q₀, hq₀⟩ := hM_ne
  obtain ⟨x₀, hx₀, _⟩ := Set.mem_iUnion₂.mp (ht_cov hq₀)
  have ht_ne : t.Nonempty := ⟨x₀, hx₀⟩
  set R₀ : ℝ := t.inf' ht_ne R
  set K₀ : ℝ := t.sup' ht_ne K
  have hK₀_pos : 0 < K₀ := (hK_pos x₀).trans_le (Finset.le_sup' K hx₀)
  refine ⟨R₀, K₀, (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hR_pos x, hK₀_pos,
    fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  obtain ⟨x, hx, hq₁x⟩ := Set.mem_iUnion₂.mp (ht_cov hq₁)
  have hloc := hball x q₁ ⟨hq₁, hq₁x⟩ q₂
    ⟨hq₂.1, Metric.ball_subset_ball (Finset.inf'_le R hx) hq₂.2⟩
  have h1α_pos : 0 < 1 + α := by linarith [hα.1]
  have hrpow := Real.rpow_le_rpow (norm_nonneg _)
    ((tangentSubspace M q₁).norm_starProjection_apply_le (q₂ - q₁)) h1α_pos.le
  calc ‖(normalSubspace M q₁).orthogonalProjectionOnto (q₂ - q₁)‖
      ≤ (K x / (1 + α)) *
          ‖(tangentSubspace M q₁).orthogonalProjectionOnto (q₂ - q₁)‖ ^ (1 + α) := hloc
    _ ≤ (K₀ / (1 + α)) * ‖q₂ - q₁‖ ^ (1 + α) :=
        mul_le_mul (div_le_div_of_nonneg_right (Finset.le_sup' K hx) h1α_pos.le)
          hrpow (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)

/-- For a compact $C^{1,\alpha}$ submanifold $M \subseteq \mathbb{E}^n$ ($n \ge 1$,
$\alpha \in [0, 1]$) without boundary, there exist $d_0 > 0$ and $C > 0$ such that for every
$p \in \mathscr{M}(M) \cap M^{d_0}$ and any diameter-realizing projections
$q_1, q_2 \in \Gamma_M(p)$, $1 - \|\nabla d_M(p)\|^2 \le C \|q_1 - q_2\|^{2\alpha}$. -/
theorem prop_lien_c1alpha_grad_g {n d : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsC1AlphaSubmanifold α d M)
    (hM_comp : IsCompact M) :
    ∃ d₀ > 0, ∃ C > 0,
      ∀ p ∈ Metric.medialAxisCore M ∩ offsetSet M d₀,
        ∀ q₁ ∈ Metric.metricProjSet M p, ∀ q₂ ∈ Metric.metricProjSet M p,
          dist q₁ q₂ = Metric.diam (Metric.metricProjSet M p) →
          1 - ‖generalizedGrad M p‖ ^ 2 ≤ C * ‖q₁ - q₂‖ ^ (2 * α) := by
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ hq₁ ↦
      False.elim ((Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq₁).1)⟩
  have hM_closed : IsClosed M := hM_comp.isClosed
  obtain ⟨R₀, K₀, hR₀_pos, hK₀_pos, hunif⟩ :=
    exists_uniform_normal_proj_bound hα hM hM_comp hM_ne
  have h1α_pos : 0 < 1 + α := by linarith [hα.1]
  have hn_den_pos : (0 : ℝ) < 1 + (n : ℝ)⁻¹ := by positivity
  set d₀ : ℝ := R₀ / 4
  set C : ℝ := (2 / (1 + (n : ℝ)⁻¹)) * (K₀ / (1 + α)) ^ 2
  refine ⟨d₀, by positivity, C, by positivity, fun p hp q₁ hq₁ q₂ hq₂ hdiam ↦ ?_⟩
  obtain ⟨hq₁M, hpq₁_d⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq₁
  obtain ⟨hq₂M, hpq₂_d⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq₂
  have hpq₁_norm : ‖p - q₁‖ = Metric.infDist p M := by rw [← dist_eq_norm, hpq₁_d]
  have hpq₂_norm : ‖p - q₂‖ = Metric.infDist p M := by rw [← dist_eq_norm, hpq₂_d]
  have hpM : p ∉ M := fun hmem ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Metric.mem_medialAxisCore_iff.mp hp.1
    rw [Metric.metricProjSet_eq_singleton_of_mem hmem] at ha hb
    exact hab (ha.trans hb.symm)
  have hd_pos : 0 < Metric.infDist p M := infDist_pos_of_notMem hM_ne hM_closed hpM
  have hq_ne : q₁ ≠ q₂ := by
    rintro rfl
    obtain ⟨a, ha, b, hb, hab⟩ := Metric.mem_medialAxisCore_iff.mp hp.1
    have hle := Metric.dist_le_diam_of_mem (isBounded_metricProjSet M p) ha hb
    rw [← hdiam, dist_self] at hle
    exact hab (dist_eq_zero.mp (le_antisymm hle dist_nonneg))
  have hq_norm_pos : 0 < ‖q₂ - q₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne.symm)
  have hq₂_ball : q₂ ∈ Metric.ball q₁ R₀ := by
    rw [Metric.mem_ball]
    have htri := dist_triangle q₂ p q₁
    rw [dist_comm q₂ p, hpq₁_d, hpq₂_d] at htri
    linarith [mem_offsetSet_iff.mp hp.2, show d₀ = R₀ / 4 from rfl]
  have hproj_bd := hunif q₁ hq₁M q₂ ⟨hq₂M, hq₂_ball⟩
  have hiso : 2 * ⟪p - q₁, q₂ - q₁⟫ = ‖q₂ - q₁‖ ^ 2 := by
    have hexp : ‖p - q₂‖ ^ 2 = ‖p - q₁‖ ^ 2 - 2 * ⟪p - q₁, q₂ - q₁⟫ + ‖q₂ - q₁‖ ^ 2 := by
      rw [show p - q₂ = (p - q₁) - (q₂ - q₁) by abel, norm_sub_sq_real]
    rw [hpq₁_norm, hpq₂_norm] at hexp; linarith
  have hinner_le :
      ⟪p - q₁, q₂ - q₁⟫ ≤
        Metric.infDist p M * ‖(normalSubspace M q₁).orthogonalProjectionOnto (q₂ - q₁)‖ := by
    set N := normalSubspace M q₁
    have horth : ⟪p - q₁, (q₂ - q₁) - N.starProjection (q₂ - q₁)⟫ = 0 :=
      (N.mem_orthogonal _).mp (N.sub_starProjection_mem_orthogonal (q₂ - q₁)) (p - q₁)
        (lem_normale_distance_min_variete hM.isEmbeddedSubmanifold hq₁)
    rw [inner_sub_right] at horth
    rw [show ⟪p - q₁, q₂ - q₁⟫ = ⟪p - q₁, N.starProjection (q₂ - q₁)⟫ by linarith, ← hpq₁_norm]
    exact real_inner_le_norm (p - q₁) (N.starProjection (q₂ - q₁))
  have hq_le : ‖q₂ - q₁‖ ≤ 2 * Metric.infDist p M * ((K₀ / (1 + α)) * ‖q₂ - q₁‖ ^ α) := by
    refine le_of_mul_le_mul_right ?_ hq_norm_pos
    have h1 : ‖q₂ - q₁‖ ^ 2 ≤
        2 * Metric.infDist p M * ((K₀ / (1 + α)) * (‖q₂ - q₁‖ * ‖q₂ - q₁‖ ^ α)) := by
      rw [← Real.rpow_one_add' hq_norm_pos.le h1α_pos.ne']; nlinarith
    nlinarith
  have hsin : dist q₁ q₂ / (2 * Metric.infDist p M) ≤ (K₀ / (1 + α)) * ‖q₁ - q₂‖ ^ α := by
    rw [dist_eq_norm, norm_sub_rev q₁ q₂, div_le_iff₀ (by positivity)]; linarith
  have hsin_sq := pow_le_pow_left₀ (by positivity) hsin 2
  rw [mul_pow, ← Real.rpow_natCast (‖q₁ - q₂‖ ^ α) 2, ← Real.rpow_mul (norm_nonneg _),
    Nat.cast_ofNat, mul_comm α 2] at hsin_sq
  have hjung := lem_consequence_jung_sin hn hM_ne hM_closed hp.1 hdiam
  calc 1 - ‖generalizedGrad M p‖ ^ 2
      ≤ 2 / (1 + (n : ℝ)⁻¹) * (dist q₁ q₂ / (2 * Metric.infDist p M)) ^ 2 := by linarith
    _ ≤ C * ‖q₁ - q₂‖ ^ (2 * α) := by
        rw [show C = 2 / (1 + (n : ℝ)⁻¹) * (K₀ / (1 + α)) ^ 2 by rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsin_sq (by positivity)

end MedialAxisBound

/-! ### Theorem 1.3 and Corollary 4.1: Critical function decay and differentiability at zero -/

section CriticalFunctionBounds

/-- Let $M \subseteq \mathbb{E}^n$ ($n \ge 1$) be a compact nonempty $C^{1,\alpha}$ submanifold
without boundary with $\alpha \in [0, 1]$. Then there exists $C > 0$ such that
$1 - \|\nabla d_M(p)\|^2 \le C d_M(p)^{2\alpha} (1 - \|\nabla d_M(p)\|^2)^\alpha$ for all
$p \in \mathbb{E}^n \setminus M$. In particular, for $\alpha < 1$,
$1 - \|\nabla d_M(p)\|^2 \le C^{1/(1-\alpha)} d_M(p)^{2\alpha/(1-\alpha)}$ on
$\mathbb{E}^n \setminus M$, while for $\alpha = 1$, $\|\nabla d_M(p)\| = 1$ whenever
$d_M(p) < 1 / \sqrt{C}$. -/
theorem theo_majoration_fonction_critique {n d : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1AlphaSubmanifold α d M) (hM_comp : IsCompact M) (hM_ne : M.Nonempty) :
    ∃ C > 0,
      (∀ p, p ∉ M →
        1 - ‖generalizedGrad M p‖ ^ 2 ≤
          C * Metric.infDist p M ^ (2 * α) * (1 - ‖generalizedGrad M p‖ ^ 2) ^ α) ∧
      (α < 1 → ∀ p, p ∉ M →
        1 - ‖generalizedGrad M p‖ ^ 2 ≤
          C ^ ((1 - α)⁻¹) * Metric.infDist p M ^ (2 * α / (1 - α))) ∧
      (α = 1 → ∀ p, p ∉ M → Metric.infDist p M < 1 / Real.sqrt C →
        ‖generalizedGrad M p‖ = 1) := by
  have hM_closed : IsClosed M := hM_comp.isClosed
  obtain ⟨d₀, hd₀_pos, C', hC'_pos, hprop⟩ := prop_lien_c1alpha_grad_g hn hα hM hM_comp
  set C : ℝ := max ((4 : ℝ) ^ α * C') ((d₀ ^ (2 * α))⁻¹)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC'_pos) (le_max_left _ _)
  have hpart1 :
      ∀ p, p ∉ M →
        1 - ‖generalizedGrad M p‖ ^ 2 ≤
          C * Metric.infDist p M ^ (2 * α) * (1 - ‖generalizedGrad M p‖ ^ 2) ^ α := by
    intro p hpM
    set u : ℝ := 1 - ‖generalizedGrad M p‖ ^ 2
    have hnorm_le : ‖generalizedGrad M p‖ ≤ 1 := norm_generalizedGrad_le_one hM_ne hM_closed p
    have hu_nonneg : 0 ≤ u := by nlinarith [norm_nonneg (generalizedGrad M p)]
    have hu_le_one : u ≤ 1 := by nlinarith [norm_nonneg (generalizedGrad M p)]
    have hd_pos : 0 < Metric.infDist p M := infDist_pos_of_notMem hM_ne hM_closed hpM
    by_cases hp_med : p ∈ Metric.medialAxisCore M
    · by_cases hd_le : Metric.infDist p M ≤ d₀
      · obtain ⟨q₁, hq₁, q₂, hq₂, hdiam⟩ := exists_diam_metricProjSet hM_ne hM_closed p
        have hbd := hprop p ⟨hp_med, mem_offsetSet_iff.mpr hd_le⟩ q₁ hq₁ q₂ hq₂ hdiam
        have hq_norm_le : ‖q₁ - q₂‖ ≤ 2 * minBallRadius M p := by
          rw [← dist_eq_norm, minBallRadius_def]
          have h1 := Metric.dist_le_circumradius (isBounded_metricProjSet M p) hq₁
            (minBallCenter M p)
          have h2 := Metric.dist_le_circumradius (isBounded_metricProjSet M p) hq₂
            (minBallCenter M p)
          linarith [dist_triangle q₁ (minBallCenter M p) q₂, dist_comm q₁ (minBallCenter M p)]
        have hrad_sq : minBallRadius M p ^ 2 = Metric.infDist p M ^ 2 * u := by
          have hgrad_sq := norm_generalizedGrad_sq hM_ne hM_closed hpM
          have h1 : (minBallRadius M p / Metric.infDist p M) ^ 2 = u := by linarith
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hd_pos.ne')] at h1; linarith
        have hq_sq_le : ‖q₁ - q₂‖ ^ 2 ≤ 4 * Metric.infDist p M ^ 2 * u := by
          nlinarith [norm_nonneg (q₁ - q₂), minBallRadius_nonneg M p]
        have hq_rpow := Real.rpow_le_rpow (sq_nonneg _) hq_sq_le hα.1
        rw [← Real.rpow_natCast ‖q₁ - q₂‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          Real.mul_rpow (by positivity) hu_nonneg, Real.mul_rpow (by norm_num) (sq_nonneg _),
          ← Real.rpow_natCast (Metric.infDist p M) 2, ← Real.rpow_mul hd_pos.le,
          Nat.cast_ofNat] at hq_rpow
        have hle_max : (4 : ℝ) ^ α * C' ≤ C := le_max_left _ _
        nlinarith [show 0 ≤ Metric.infDist p M ^ (2 * α) * u ^ α by positivity]
      · have hd_ge : d₀ ≤ Metric.infDist p M := le_of_not_ge hd_le
        have hu_rpow : u ≤ u ^ α := by
          rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
          · rw [← hu0]; exact Real.rpow_nonneg le_rfl _
          · exact (Real.rpow_one u).symm.trans_le
              (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le_one hα.2)
        have hd_pow_pos : 0 < d₀ ^ (2 * α) := Real.rpow_pos_of_pos hd₀_pos _
        have hinv_le : 1 ≤ (d₀ ^ (2 * α))⁻¹ * Metric.infDist p M ^ (2 * α) := by
          rw [← inv_mul_cancel₀ hd_pow_pos.ne']
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hd₀_pos.le hd_ge (by linarith [hα.1]))
            (inv_nonneg.mpr hd_pow_pos.le)
        have huα_nonneg : 0 ≤ u ^ α := Real.rpow_nonneg hu_nonneg _
        have hle_max : (d₀ ^ (2 * α))⁻¹ ≤ C := le_max_right _ _
        nlinarith [show 0 ≤ Metric.infDist p M ^ (2 * α) * u ^ α by positivity]
    · obtain ⟨q₀, hq₀⟩ := Metric.metricProjSet_nonempty hM_ne hM_closed p
      have hunp : p ∈ Metric.unpSet M :=
        Metric.mem_unpSet_iff.mpr <| Metric.hasUniqueNearestPoint_iff.mpr
          ⟨q₀, hq₀, fun q hq ↦ by_contra fun hne ↦
            hp_med (Metric.mem_medialAxisCore_iff.mpr ⟨q, hq, q₀, hq₀, hne⟩)⟩
      have hu0 : u = 0 := by
        simp [u, (norm_generalizedGrad_eq_one_iff hM_ne hM_closed hpM).mpr hunp]
      rw [hu0]; positivity
  refine ⟨C, hC_pos, hpart1, fun hα_lt p hpM ↦ ?_, fun hα_eq p hpM hd_lt ↦ ?_⟩
  · set u : ℝ := 1 - ‖generalizedGrad M p‖ ^ 2
    have hnorm_le : ‖generalizedGrad M p‖ ≤ 1 := norm_generalizedGrad_le_one hM_ne hM_closed p
    have hu_nonneg : 0 ≤ u := by nlinarith [norm_nonneg (generalizedGrad M p)]
    have hd_pos : 0 < Metric.infDist p M := infDist_pos_of_notMem hM_ne hM_closed hpM
    rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
    · rw [← hu0]; positivity
    · have h1 : u ^ (1 - α) * u ^ α ≤ C * Metric.infDist p M ^ (2 * α) * u ^ α := by
        rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]; exact hpart1 p hpM
      have h2 := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hu_pos α)
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) h2 (inv_pos.mpr h1α_pos).le
      rw [← Real.rpow_mul hu_pos.le, mul_inv_cancel₀ h1α_pos.ne', Real.rpow_one,
        Real.mul_rpow hC_pos.le (Real.rpow_nonneg hd_pos.le _),
        ← Real.rpow_mul hd_pos.le, ← div_eq_mul_inv] at h3
      exact h3
  · subst hα_eq
    set u : ℝ := 1 - ‖generalizedGrad M p‖ ^ 2
    have hnorm_le : ‖generalizedGrad M p‖ ≤ 1 := norm_generalizedGrad_le_one hM_ne hM_closed p
    have hu_nonneg : 0 ≤ u := by nlinarith [norm_nonneg (generalizedGrad M p)]
    have h1 : u ≤ C * Metric.infDist p M ^ 2 * u := by simpa [u] using hpart1 p hpM
    have hCd2_lt : C * Metric.infDist p M ^ 2 < 1 := by
      have hd_sq := sq_lt_sq' (by linarith [Metric.infDist_nonneg (x := p) (s := M)]) hd_lt
      rw [div_pow, one_pow, Real.sq_sqrt hC_pos.le] at hd_sq
      calc C * Metric.infDist p M ^ 2 < C * (1 / C) := mul_lt_mul_of_pos_left hd_sq hC_pos
        _ = 1 := mul_one_div_cancel hC_pos.ne'
    have hu0 : u = 0 := by
      by_contra hu_ne
      have hlt : C * Metric.infDist p M ^ 2 * u < u :=
        mul_lt_of_lt_one_left (lt_of_le_of_ne hu_nonneg (Ne.symm hu_ne)) hCd2_lt
      linarith
    have hsq1 : ‖generalizedGrad M p‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (generalizedGrad M p)]

/-- Every compact $C^{1,1}$ embedded submanifold $M \subseteq \mathbb{E}^n$ ($n \ge 1$) without
boundary has strictly positive Federer reach. -/
theorem federerReachEdist_pos_of_isC1AlphaSubmanifold_one {n d : ℕ} (hn : 1 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsC1AlphaSubmanifold 1 d M)
    (hM_comp : IsCompact M) :
    0 < Metric.federerReachEdist M := by
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · rw [Metric.federerReachEdist_empty]; exact ENNReal.zero_lt_top
  obtain ⟨C, hC_pos, _, _, h3⟩ :=
    theo_majoration_fonction_critique hn (Set.right_mem_Icc.mpr zero_le_one) hM hM_comp hM_ne
  set r : ℝ := 1 / Real.sqrt C
  have hr_pos : 0 < r := div_pos one_pos (Real.sqrt_pos.mpr hC_pos)
  have hreach_ge : ENNReal.ofReal r ≤ Metric.federerReachEdist M := by
    rw [← muReach_one_eq_federerReachEdist hM_ne hM_comp.isClosed]
    refine le_of_forall_lt_imp_le_of_dense fun s hs ↦ le_muReach_of_forall fun p hpM hdist ↦ ?_
    have hinf_eq : ENNReal.ofReal (Metric.infDist p M) = Metric.infEDist p M :=
      ENNReal.ofReal_toReal (Metric.infEDist_ne_top hM_ne)
    exact (h3 rfl p hpM ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg Metric.infDist_nonneg).mp
      (hinf_eq ▸ hdist.trans_lt hs))).ge
  exact (ENNReal.ofReal_pos.mpr hr_pos).trans_le hreach_ge

private lemma criticalFunction_bounds_of_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {r : ℝ} (hr_pos : 0 < r) (hne : (offsetBoundary K r).Nonempty) :
    0 ≤ criticalFunction K r ∧ criticalFunction K r ≤ 1 := by
  rw [criticalFunction_of_ne_zero K hr_pos.ne']
  set S : Set ℝ := (fun p ↦ ‖generalizedGrad K p‖) '' offsetBoundary K r
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _⟩
  refine ⟨Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _, ?_⟩
  obtain ⟨y₀, ⟨p₀, hp₀, rfl⟩⟩ := hne.image (fun p ↦ ‖generalizedGrad K p‖)
  exact (csInf_le hS_bdd ⟨p₀, hp₀, rfl⟩).trans
    (norm_generalizedGrad_le_one hK_ne hK_comp.isClosed p₀)

/-- For a compact nonempty $C^{1,\alpha}$ submanifold $M \subseteq \mathbb{E}^n$ ($n \ge 1$) with
$\alpha \in [0, 1)$, there exists $C > 0$ such that
$0 \le 1 - \chi_M(r)^2 \le C r^{2\alpha/(1-\alpha)}$ for all $r \ge 0$. -/
theorem coro_majoration_fonction_critique {n d : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1AlphaSubmanifold α d M) (hM_comp : IsCompact M) (hM_ne : M.Nonempty) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      0 ≤ 1 - criticalFunction M r ^ 2 ∧
      1 - criticalFunction M r ^ 2 ≤ C * r ^ (2 * α / (1 - α)) := by
  obtain ⟨C₀, hC₀_pos, _, h2, _⟩ :=
    theo_majoration_fonction_critique hn ⟨hα.1, hα.2.le⟩ hM hM_comp hM_ne
  set C : ℝ := C₀ ^ ((1 - α)⁻¹)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC₀_pos _
  refine ⟨C, hC_pos, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [criticalFunction_zero, one_pow, sub_self, le_refl, true_and]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg le_rfl _)
  · have hne_bd := nonempty_offsetBoundary hn hM_ne hM_comp hr_pos
    obtain ⟨hchi_nonneg, hchi_le⟩ := criticalFunction_bounds_of_pos hM_ne hM_comp hr_pos hne_bd
    refine ⟨by nlinarith, ?_⟩
    set B : ℝ := 1 - C * r ^ (2 * α / (1 - α))
    suffices hB : B ≤ criticalFunction M r ^ 2 by linarith
    rcases le_or_gt B 0 with hB_le | hB_pos
    · exact hB_le.trans (sq_nonneg _)
    · rw [criticalFunction_of_ne_zero M hr_pos.ne']
      have hm_le :
          Real.sqrt B ≤ sInf ((fun p ↦ ‖generalizedGrad M p‖) '' offsetBoundary M r) := by
        refine le_csInf (hne_bd.image _) fun y ⟨p, hp, hy⟩ ↦ ?_
        have hp_dist : Metric.infDist p M = r := mem_offsetBoundary_iff.mp hp
        have hpM : p ∉ M := fun hmem ↦ by
          rw [Metric.infDist_zero_of_mem hmem] at hp_dist; linarith
        have hp_bd := h2 hα.2 p hpM
        rw [hp_dist] at hp_bd
        simpa [← hy, Real.sqrt_sq (norm_nonneg _)] using
          Real.sqrt_le_sqrt (by simp only [B]; linarith : B ≤ ‖generalizedGrad M p‖ ^ 2)
      calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB_pos.le).symm
        _ ≤ sInf ((fun p ↦ ‖generalizedGrad M p‖) '' offsetBoundary M r) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hm_le 2

/-- For a compact nonempty $C^{1,\alpha}$ submanifold $M \subseteq \mathbb{E}^n$ ($n \ge 1$) with
$\alpha \in (1/3, 1]$, the critical function $\chi_M$ is right-differentiable at $0$ with
$\chi_M'(0^+) = 0$. -/
theorem hasDerivWithinAt_criticalFunction_zero_of_c1alpha {n d : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioc (1 / 3 : ℝ) 1) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1AlphaSubmanifold α d M) (hM_comp : IsCompact M) (hM_ne : M.Nonempty) :
    HasDerivWithinAt (criticalFunction M) 0 (Set.Ici (0 : ℝ)) 0 := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · obtain ⟨C, hC_pos, _, _, h3⟩ :=
      theo_majoration_fonction_critique hn (Set.right_mem_Icc.mpr zero_le_one) hM hM_comp hM_ne
    have hδ_pos : 0 < 1 / Real.sqrt C := div_pos one_pos (Real.sqrt_pos.mpr hC_pos)
    have hev : (criticalFunction M) =ᶠ[𝓝[≥] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ico_mem_nhdsGE hδ_pos] with r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · exact criticalFunction_zero M
      · rw [criticalFunction_of_ne_zero M hr_pos.ne']
        have hS1 : (fun p ↦ ‖generalizedGrad M p‖) '' offsetBoundary M r = {1} := by
          refine Set.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨(nonempty_offsetBoundary hn hM_ne hM_comp hr_pos).image _, fun y ⟨p, hp, hy⟩ ↦ ?_⟩
          have hp_dist : Metric.infDist p M = r := mem_offsetBoundary_iff.mp hp
          have hpM : p ∉ M := fun hmem ↦ by
            rw [Metric.infDist_zero_of_mem hmem] at hp_dist; linarith
          exact hy ▸ h3 rfl p hpM (hp_dist.symm ▸ hr.2)
        rw [hS1, csInf_singleton]
    exact (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (1 : ℝ)).congr_of_eventuallyEq hev
      (criticalFunction_zero M)
  · obtain ⟨C, hC_pos, hcor⟩ :=
      coro_majoration_fonction_critique hn ⟨by linarith [hα.1], hα_lt⟩ hM hM_comp hM_ne
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]]
    set β : ℝ := (3 * α - 1) / (1 - α)
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    have hβ_pos : 0 < β := div_pos (by linarith [hα.1]) h1α_pos
    have htend_rhs : Tendsto (fun r : ℝ ↦ C * r ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun r : ℝ ↦ r ^ β) (Set.Ioi 0) 0 :=
        (Real.continuous_rpow_const hβ_pos.le).continuousAt.continuousWithinAt
      simpa [Real.zero_rpow hβ_pos.ne'] using hc.tendsto.const_mul C
    refine squeeze_zero_norm' ?_ htend_rhs
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨hchi_nonneg, _⟩ := criticalFunction_bounds_of_pos hM_ne hM_comp hr
      (nonempty_offsetBoundary hn hM_ne hM_comp hr)
    obtain ⟨_, hsq_le⟩ := hcor r hr.le
    have hfac : (1 + criticalFunction M r) * (1 - criticalFunction M r) =
        1 - criticalFunction M r ^ 2 := by ring
    have h1_sub_nonneg : 0 ≤ 1 - criticalFunction M r := by nlinarith
    have h1_sub_le : 1 - criticalFunction M r ≤ C * r ^ (2 * α / (1 - α)) := by nlinarith
    rw [slope_def_field, sub_zero, criticalFunction_zero, Real.norm_eq_abs, abs_div,
      abs_of_pos hr, abs_sub_comm, abs_of_nonneg h1_sub_nonneg]
    calc (1 - criticalFunction M r) / r
        ≤ (C * r ^ (2 * α / (1 - α))) / r := div_le_div_of_nonneg_right h1_sub_le hr.le
      _ = C * (r ^ (2 * α / (1 - α)) / r) := by ring
      _ = C * r ^ β := by
          rw [← Real.rpow_sub_one hr.ne']
          congr 2; have hβ_eq : β = (3 * α - 1) / (1 - α) := rfl
          rw [hβ_eq]; field_simp [h1α_pos.ne']; ring

end CriticalFunctionBounds

/-! ### Joint Non-Vacuity Witness: The Unit Circle $S^1 \subseteq \mathbb{E}^2$ -/

section NonVacuityWitness

/-- The unit circle $S^1 = \{x \in \mathbb{E}^2 \mid \|x\| = 1\}$. -/
def S1 : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ = 1}

/-- Unfolding formula for `S1`. -/
lemma S1_def : S1 = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1} := by rfl

/-- Membership characterization of `S1`. -/
@[simp]
lemma mem_S1_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ S1 ↔ ‖x‖ = 1 := by rfl

/-- The unit circle $S^1 \subseteq \mathbb{E}^2$ is nonempty. -/
lemma nonempty_S1 : S1.Nonempty := by
  refine ⟨!₂[(1 : ℝ), 0], ?_⟩
  rw [mem_S1_iff, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

/-- The unit circle $S^1 \subseteq \mathbb{E}^2$ is compact. -/
lemma isCompact_S1 : IsCompact S1 := by
  have hsp : S1 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by ext x; simp
  rw [hsp]; exact isCompact_sphere 0 1

private lemma isC1AlphaOn_univ_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {f : E → F} (hf : ContDiff ℝ 2 f) :
    IsC1AlphaOn α f Set.univ := by
  rw [isC1AlphaOn_iff, isLocallyHolderOn_iff]
  refine ⟨hf.contDiffOn.of_le (by norm_num), fun x _ ↦ ?_⟩
  have hg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hstrict := hg.contDiffAt.hasStrictFDerivAt
    (hg.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
  obtain ⟨K, s, hs_nhds, hK_lip⟩ := hstrict.exists_lipschitzOnWith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  refine ⟨Metric.ball x (min r (1 / 2)), Metric.ball_mem_nhds x (lt_min hr_pos (by norm_num)),
    Set.subset_univ _, isHolderOn_iff.mpr ⟨(K : ℝ) + 1, by positivity, fun y hy z hz ↦ ?_⟩⟩
  have hlip_yz : ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ (K : ℝ) * ‖y - z‖ := by
    simpa only [dist_eq_norm] using hK_lip.dist_le_mul y
      (hr_sub (Metric.ball_subset_ball (min_le_left _ _) hy)) z
      (hr_sub (Metric.ball_subset_ball (min_le_left _ _) hz))
  have hyz_lt : ‖y - z‖ < 1 := by
    have hy_lt : dist y x < 1 / 2 := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    have hz_lt : dist z x < 1 / 2 := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    rw [← dist_eq_norm]; linarith [dist_triangle y x z, dist_comm x z]
  have hyz_pow : ‖y - z‖ ≤ ‖y - z‖ ^ α := by
    rcases eq_or_lt_of_le (norm_nonneg (y - z)) with h0 | hpos
    · rw [← h0]; exact Real.rpow_nonneg le_rfl _
    · exact (Real.rpow_one ‖y - z‖).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hpos hyz_lt.le hα.2)
  calc ‖fderiv ℝ f y - fderiv ℝ f z‖
      ≤ (K : ℝ) * ‖y - z‖ := hlip_yz
    _ ≤ ((K : ℝ) + 1) * ‖y - z‖ ^ α :=
        mul_le_mul (by linarith) hyz_pow (norm_nonneg _) (by positivity)

private lemma exists_sliceChart_S1_of_coord_ne_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 2)} {i j : Fin 2} (hij : i ≠ j) (hpi : p i ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (2 - 1))),
      p ∈ e.source ∧ (∀ z ∈ e.source, z ∈ S1 ↔ (e z).2 = 0) ∧ IsC1AlphaDiffeoOn α e := by
  let u₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j) u₁
  let s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 - 1)) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u₁
  let F : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (2 - 1)) :=
    fun z ↦ (L₁ z, s (‖z‖ ^ 2 - 1))
  have hF_c1a : IsC1AlphaOn α F Set.univ :=
    isC1AlphaOn_univ_of_contDiff hα
      (L₁.contDiff.prodMk (s.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)))
  let basis (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun m ↦ if m = k then 1 else 0)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (2 - 1)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦ (L₁ v, s (2 * (p i * v i + p j * v j)))
        map_add' := fun u v ↦ by ext k <;> fin_cases k <;> simp [L₁, s] <;> ring
        map_smul' := fun r v ↦ by ext k <;> fin_cases k <;> simp [L₁, s]; ring
        invFun := fun w ↦ ((w.2 0 - 2 * p j * w.1 0) / (2 * p i)) • basis i + w.1 0 • basis j
        left_inv := fun v ↦ by
          have hcoeff : (2 * (p i * v i + p j * v j) - 2 * p j * v j) / (2 * p i) = v i := by
            field_simp [hpi]; ring
          ext k
          change ((2 * (p i * v i + p j * v j) * 1 - 2 * p j * (v j * 1)) / (2 * p i)) *
            basis i k + (v j * 1) * basis j k = v k
          simp only [mul_one]; rw [hcoeff]
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [basis]
        right_inv := fun w ↦ by
          set v := ((w.2 0 - 2 * p j * w.1 0) / (2 * p i)) • basis i + w.1 0 • basis j
          have hvj : v j = w.1 0 := by
            change ((w.2 0 - 2 * p j * w.1 0) / (2 * p i)) * (if j = i then 1 else 0) +
              w.1 0 * (if j = j then 1 else 0) = w.1 0
            simp [hij.symm]
          have hvi : v i = (w.2 0 - 2 * p j * w.1 0) / (2 * p i) := by
            change ((w.2 0 - 2 * p j * w.1 0) / (2 * p i)) * (if i = i then 1 else 0) +
              w.1 0 * (if i = j then 1 else 0) = _
            simp [hij]
          have hlin : 2 * (p i * v i + p j * v j) = w.2 0 := by
            rw [hvi, hvj]; field_simp [hpi]; ring
          ext k <;> fin_cases k
          · change v j * 1 = w.1 0; linarith
          · change 2 * (p i * v i + p j * v j) * 1 = w.2 0; linarith }
  have hF_fderiv : fderiv ℝ F p = (L : _ →L[ℝ] _) := by
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ s (‖z‖ ^ 2 - 1))
        (s.comp (2 • innerSL ℝ p ∘SL ContinuousLinearMap.id ℝ _)) p :=
      s.hasFDerivAt.comp p ((hasFDerivAt_id p).norm_sq.sub_const 1)
    rw [(L₁.hasFDerivAt.prodMk h2).fderiv]
    ext v : 1; apply Prod.ext; · rfl
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, smul_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, L]
      congr 1; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring
  obtain ⟨e, hpe, _, he_eq, he_diffeo⟩ :=
    theo_inverse_function_c1alpha isOpen_univ hα hF_c1a (Set.mem_univ p) hF_fderiv
  refine ⟨e, hpe, fun z hz ↦ ?_, he_diffeo⟩
  rw [he_eq hz, mem_S1_iff]
  constructor
  · intro hnorm; ext k; fin_cases k; simp [F, s, hnorm]
  · intro h0
    have h0' : (‖z‖ ^ 2 - 1) * 1 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin (2 - 1)) ↦ v 0) h0
    rw [mul_one, sub_eq_zero] at h0'; nlinarith [norm_nonneg z]

/-- For every $\alpha \in [0, 1]$, the unit circle $S^1 \subseteq \mathbb{E}^2$ is a
$1$-dimensional $C^{1,\alpha}$ embedded submanifold without boundary. -/
theorem isC1AlphaSubmanifold_S1 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsC1AlphaSubmanifold α 1 S1 := by
  rw [isC1AlphaSubmanifold_iff]
  refine ⟨by decide, fun p hp ↦ ?_⟩
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 := by rw [mem_S1_iff.mp hp, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  by_cases hp0 : p 0 ≠ 0
  · exact exists_sliceChart_S1_of_coord_ne_zero hα (by decide : (0 : Fin 2) ≠ 1) hp0
  · push Not at hp0
    have hp1 : p 1 ≠ 0 := fun h ↦ by rw [hp0, h] at hp_sq; norm_num at hp_sq
    exact exists_sliceChart_S1_of_coord_ne_zero hα (by decide : (1 : Fin 2) ≠ 0) hp1

/-- **Joint Non-Vacuity Witness**: The unit circle $S^1 \subseteq \mathbb{E}^2$ is a nonempty,
compact $1$-dimensional $C^{1,\alpha}$ embedded submanifold without boundary for all
$\alpha \in [0, 1]$, unconditionally witnessing the joint hypotheses and conclusions of
`theo_c1_implique_continuite_fonction_crit`, `coro_offsets_have_positive_reach`,
`prop_graph_constant_holder_global`, `prop_lien_c1alpha_grad_g`,
`theo_majoration_fonction_critique`, and `coro_majoration_fonction_critique`. -/
theorem nonvacuity_unitCircle_c1alpha :
    S1.Nonempty ∧ IsCompact S1 ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, IsC1AlphaSubmanifold α 1 S1) ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 1 S1 ∧
    IsC1SubmanifoldWithBoundary 1 S1 ∧
    (∀ μ : ℝ, μ < 1 → 0 < muReach μ S1) ∧
    (∀ μ : ℝ, 0 < μ → μ < 1 → 0 < muReach μ S1 ∧
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r < muReach μ S1 →
        ENNReal.ofReal (μ * r) ≤ Metric.federerReachEdist (offsetComplClosure S1 r) ∧
        frontier (offsetComplClosure S1 r) = frontier (offsetSet S1 r) ∧
        IsLipschitzSubmanifold (2 - 1) (frontier (offsetComplClosure S1 r)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) (μ * r),
          IsC1AlphaSubmanifold 1 (2 - 1) (frontier (doubleOffset S1 r t)) ∧
          ENNReal.ofReal (min t (μ * r - t)) ≤
            Metric.federerReachEdist (frontier (doubleOffset S1 r t))) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ q₀ ∈ S1,
      ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ), IsOpen U ∧ q₀ ∈ U ∧ 0 < K ∧
        ∀ q ∈ S1 ∩ U, ∃ (V_q : Set (tangentSubspace S1 q))
          (h_q : tangentSubspace S1 q → normalSubspace S1 q),
          IsOpen V_q ∧ (0 : tangentSubspace S1 q) ∈ V_q ∧ h_q 0 = 0 ∧ fderiv ℝ h_q 0 = 0 ∧
          IsC1AlphaOn α h_q V_q ∧ IsHolderOnWith K α (fderiv ℝ h_q) V_q ∧
          S1 ∩ U = (fun x : tangentSubspace S1 q ↦ q + (x : EuclideanSpace ℝ (Fin 2)) +
            (h_q x : EuclideanSpace ℝ (Fin 2))) '' V_q) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∃ d₀ > 0, ∃ C > 0,
      ∀ p ∈ Metric.medialAxisCore S1 ∩ offsetSet S1 d₀,
        ∀ q₁ ∈ Metric.metricProjSet S1 p, ∀ q₂ ∈ Metric.metricProjSet S1 p,
          dist q₁ q₂ = Metric.diam (Metric.metricProjSet S1 p) →
          1 - ‖generalizedGrad S1 p‖ ^ 2 ≤ C * ‖q₁ - q₂‖ ^ (2 * α)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∃ C > 0,
      (∀ p, p ∉ S1 → 1 - ‖generalizedGrad S1 p‖ ^ 2 ≤
        C * Metric.infDist p S1 ^ (2 * α) * (1 - ‖generalizedGrad S1 p‖ ^ 2) ^ α) ∧
      (α < 1 → ∀ p, p ∉ S1 → 1 - ‖generalizedGrad S1 p‖ ^ 2 ≤
        C ^ ((1 - α)⁻¹) * Metric.infDist p S1 ^ (2 * α / (1 - α))) ∧
      (α = 1 → ∀ p, p ∉ S1 → Metric.infDist p S1 < 1 / Real.sqrt C →
        ‖generalizedGrad S1 p‖ = 1)) ∧
    (∀ α ∈ Set.Ico (0 : ℝ) 1, ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      0 ≤ 1 - criticalFunction S1 r ^ 2 ∧
      1 - criticalFunction S1 r ^ 2 ≤ C * r ^ (2 * α / (1 - α))) := by
  have hne : S1.Nonempty := nonempty_S1
  have hcomp : IsCompact S1 := isCompact_S1
  have hc1a : ∀ α ∈ Set.Icc (0 : ℝ) 1, IsC1AlphaSubmanifold α 1 S1 :=
    fun _ hα ↦ isC1AlphaSubmanifold_S1 hα
  have hemb : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 1 S1 :=
    (hc1a 1 (Set.right_mem_Icc.mpr zero_le_one)).isEmbeddedSubmanifold
  refine ⟨hne, hcomp, hc1a, hemb, isC1SubmanifoldWithBoundary_of_isEmbeddedSubmanifold hemb,
    fun _ hμ ↦ theo_c1_implique_continuite_fonction_crit hemb hcomp hμ,
    fun _ hμ0 hμ1 ↦ coro_offsets_have_positive_reach (by decide) hemb hcomp hne hμ0 hμ1,
    fun _ hα _ hq₀ ↦ prop_graph_constant_holder_global hα (hc1a _ hα) hq₀,
    fun _ hα ↦ prop_lien_c1alpha_grad_g (by decide) hα (hc1a _ hα) hcomp,
    fun _ hα ↦ theo_majoration_fonction_critique (by decide) hα (hc1a _ hα) hcomp hne,
    fun _ hα ↦ coro_majoration_fonction_critique (by decide) hα (hc1a _ ⟨hα.1, hα.2.le⟩)
      hcomp hne⟩

end NonVacuityWitness

end Papers.arxiv_2602_12999
