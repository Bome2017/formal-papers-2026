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
public import Papers.arxiv_2602_12999.DistanceGradient
public import Papers.arxiv_2602_12999.C1AlphaAnalysis
public import Papers.arxiv_2602_12999.C1MuReach

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Positive Reach of Complementary and Double Offsets (Corollary 1.2)

This module formalizes Corollary 1.2 (`coro_offsets_have_positive_reach`) of
Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach*,
arXiv:2602.12999) completely under standard Lean axioms (zero megatheorems):

- **Chazal–Lieutier (2007), Theorem 4.1** (`offsetComplClosure_eq_of_lt_muReach`,
  `frontier_offsetComplClosure_eq`, `ofReal_mul_le_federerReachEdist_offsetComplClosure`):
  for a closed nonempty set $K \subseteq \mathbb{E}^n$ with $0 < r < \mathrm{reach}_\mu(K)$,
  the complementary offset $L = \overline{\mathbb{E}^n \setminus K^r}$ has
  $\mathrm{reach}(L) \ge \mu r$ and $\partial L = \partial K^r = \{d_K = r\}$;
- **Fu (1985)** (`isLipschitzSubmanifold_offsetBoundary`): $\partial K^r$ is a Lipschitz
  $(n - 1)$-submanifold of $\mathbb{E}^n$;
- **Double-offset regularity and reach** (`isC1AlphaOn_infDist_of_le_federerReachEdist`,
  `isC1AlphaSubmanifold_offsetBoundary_of_le_federerReachEdist`,
  `reach_offsetBoundary_ge_of_le_federerReachEdist`): for any closed nonempty $L$ with
  $\mathrm{reach}(L) \ge \rho$ and $0 < t < \rho$, $\partial L^t$ is a $C^{1,1}$
  $(n - 1)$-submanifold with $\mathrm{reach}(\partial L^t) \ge \min(t, \rho - t)$;
- **Corollary 1.2** (`coro_offsets_have_positive_reach`): combines these results for any compact
  nonempty $C^1$ embedded submanifold $M \subseteq \mathbb{E}^n$.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

/-! ### Compactness, directional distance growth, and tangent-cone helpers -/

section DistanceHelpers

variable {n : ℕ}

/-- Upper semicontinuity of $\Gamma_K$: a strict lower bound $\langle u_0, p_0 - q \rangle > c$
on $\Gamma_K(p_0)$ persists on a neighborhood of $p_0$. -/
private lemma exists_ball_forall_inner_gt {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) {p₀ u₀ : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hgt : ∀ q ∈ Metric.metricProjSet K p₀, c < ⟪u₀, p₀ - q⟫) :
    ∃ δ > 0, ∀ p ∈ Metric.ball p₀ δ, ∀ q ∈ Metric.metricProjSet K p, c < ⟪u₀, p - q⟫ := by
  by_contra hnot; push Not at hnot
  choose p hp_ball q hq_proj hq_le using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  have hp_tend : Tendsto p atTop (𝓝 p₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.mp (hp_ball k)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  set R : ℝ := Metric.infDist p₀ K + 2
  have hq_mem : ∀ k : ℕ, q k ∈ K ∩ Metric.closedBall p₀ R := fun k ↦ by
    have hqK := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq_proj k)).1
    have hqp := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq_proj k)).2
    have hpk : dist (p k) p₀ < 1 :=
      (Metric.mem_ball.mp (hp_ball k)).trans_le ((div_le_one (by positivity)).mpr (by linarith))
    have hinf_le : Metric.infDist (p k) K ≤ Metric.infDist p₀ K + dist (p k) p₀ :=
      Metric.infDist_le_infDist_add_dist
    have hdist : dist (q k) p₀ ≤ R := by
      have htri := dist_triangle (q k) (p k) p₀
      rw [dist_comm (q k) (p k), hqp] at htri
      simp only [R]; linarith
    exact ⟨hqK, Metric.mem_closedBall.mpr hdist⟩
  obtain ⟨q₀, ⟨hq₀K, _⟩, φ, hφ_mono, hq_tend⟩ :=
    ((isCompact_closedBall p₀ R).inter_left hK_closed).tendsto_subseq hq_mem
  have hpφ : Tendsto (p ∘ φ) atTop (𝓝 p₀) := hp_tend.comp hφ_mono.tendsto_atTop
  have hdist_eq : dist p₀ q₀ = Metric.infDist p₀ K := by
    have h1 := hpφ.dist hq_tend
    have h2 := ((Metric.continuous_infDist_pt K).tendsto p₀).comp hpφ
    have heq : (fun k ↦ dist (p (φ k)) (q (φ k))) = fun k ↦ Metric.infDist (p (φ k)) K :=
      funext fun k ↦ (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq_proj (φ k))).2
    exact tendsto_nhds_unique h1 (heq ▸ h2)
  have hq₀_proj : q₀ ∈ Metric.metricProjSet K p₀ :=
    Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hq₀K, hdist_eq⟩
  have hle : ⟪u₀, p₀ - q₀⟫ ≤ c :=
    le_of_tendsto (tendsto_const_nhds.inner (hpφ.sub hq_tend))
      (Eventually.of_forall fun k ↦ hq_le (φ k))
  linarith [hgt q₀ hq₀_proj]

/-- If $\langle w, p - q \rangle > 0$ for every $q \in \Gamma_K(p)$, then moving along $p + s w$
strictly increases $d_K$ for all sufficiently small $s > 0$. -/
private lemma exists_pos_infDist_gt_of_forall_inner_pos {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) {p w : EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ q ∈ Metric.metricProjSet K p, 0 < ⟪w, p - q⟫) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, Metric.infDist p K < Metric.infDist (p + s • w) K := by
  obtain ⟨qₘ, hqₘ, hmin⟩ := (isCompact_metricProjSet hK_closed p).exists_isMinOn
    (Metric.metricProjSet_nonempty hK_ne hK_closed p)
    ((continuous_const (y := w)).inner (continuous_const.sub continuous_id) :
      Continuous (fun q : EuclideanSpace ℝ (Fin n) ↦ ⟪w, p - q⟫)).continuousOn
  set c : ℝ := ⟪w, p - qₘ⟫ / 2
  have hc_pos : 0 < c := half_pos (hpos qₘ hqₘ)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_ball_forall_inner_gt hK_closed
    (fun q hq ↦ by
      have hmin_q : ⟪w, p - qₘ⟫ ≤ ⟪w, p - q⟫ := isMinOn_iff.mp hmin q hq
      have hhalf : c < ⟪w, p - qₘ⟫ := half_lt_self (hpos qₘ hqₘ)
      exact hhalf.trans_le hmin_q)
  set δ : ℝ := min (δ₀ / (‖w‖ + 1)) (c / (‖w‖ ^ 2 + 1))
  refine ⟨δ, lt_min (div_pos hδ₀_pos (by positivity)) (div_pos hc_pos (by positivity)),
    fun s hs ↦ ?_⟩
  have hball : p + s • w ∈ Metric.ball p δ₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.1.le]
    have h1 := (lt_div_iff₀ (by positivity)).mp (hs.2.trans_le (min_le_left _ _))
    nlinarith [norm_nonneg w]
  obtain ⟨q, hq⟩ := Metric.metricProjSet_nonempty hK_ne hK_closed (p + s • w)
  have hqK := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).1
  have hqd : ‖(p + s • w) - q‖ = Metric.infDist (p + s • w) K := by
    rw [← dist_eq_norm]; exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2
  have hinner : c < ⟪w, (p + s • w) - q⟫ := hδ₀ (p + s • w) hball q hq
  have hs2 : s * ‖w‖ ^ 2 < c := by
    have h1 := (lt_div_iff₀ (by positivity)).mp (hs.2.trans_le (min_le_right _ _))
    nlinarith [hs.1]
  have hpq : Metric.infDist p K ≤ ‖p - q‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hqK
  have hexp : ‖p - q‖ ^ 2 =
      ‖(p + s • w) - q‖ ^ 2 - 2 * s * ⟪(p + s • w) - q, w⟫ + s ^ 2 * ‖w‖ ^ 2 := by
    rw [show p - q = ((p + s • w) - q) - s • w by abel, norm_sub_sq_real, inner_smul_right,
      norm_smul, Real.norm_of_nonneg hs.1.le, mul_pow]; ring
  have hsq : Metric.infDist p K ^ 2 < Metric.infDist (p + s • w) K ^ 2 := by
    have h1 := pow_le_pow_left₀ Metric.infDist_nonneg hpq 2
    rw [hqd, real_inner_comm] at hexp; nlinarith [hs.1]
  nlinarith [Metric.infDist_nonneg (x := p) (s := K),
    Metric.infDist_nonneg (x := p + s • w) (s := K)]

/-- If a positive ray $p + s w$ lies in $S$ for all small $s > 0$, then
$w \in \mathrm{tangentConeAt}\, \mathbb{R}_{\ge 0}\, S\, p$. -/
private lemma mem_posTangentConeAt_of_ray {S : Set (EuclideanSpace ℝ (Fin n))}
    {p w : EuclideanSpace ℝ (Fin n)}
    (hray : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, p + s • w ∈ S) :
    w ∈ tangentConeAt ℝ≥0 S p := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hray
  refine mem_tangentConeAt_of_seq atTop
    (fun k : ℕ ↦ ((k : ℝ≥0) + 1)) (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • w) ?_ ?_ ?_
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • w‖) =
        fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) * ‖w‖ := by
      ext k; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div]
    rw [hnorm]
    simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖w‖
  · obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk_gt : δ⁻¹ < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
    exact hδ _ ⟨by positivity,
      (inv_lt_comm₀ hδ_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hk_gt⟩
  · have heq : (fun k : ℕ ↦ ((k : ℝ≥0) + 1) • (((k : ℝ) + 1)⁻¹ • w)) = fun _ ↦ w := by
      ext k; rw [NNReal.smul_def, smul_smul]; push_cast
      rw [mul_inv_cancel₀ (by positivity), one_smul]
    rw [heq]; exact tendsto_const_nhds

end DistanceHelpers

/-! ### Chazal–Lieutier (2007) Theorem 4.1: reach of the complementary offset -/

section ChazalLieutier

variable {n : ℕ}

/-- Below the $\mu$-reach, the closure of the complement of the $r$-offset coincides with the
superlevel set $\{x \mid r \le d_K(x)\}$. -/
theorem offsetComplClosure_eq_of_lt_muReach {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) {μ r : ℝ} (hμ_pos : 0 < μ) (hr_pos : 0 < r)
    (hr_lt : ENNReal.ofReal r < muReach μ K) :
    offsetComplClosure K r = {x | r ≤ Metric.infDist x K} := by
  rw [offsetComplClosure_def]
  have hcompl : (offsetSet K r)ᶜ = {x | r < Metric.infDist x K} := by ext x; simp [not_le]
  rw [hcompl]
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ (hx : r < Metric.infDist _ K) ↦ le_of_lt hx)
      (isClosed_le continuous_const (Metric.continuous_infDist_pt K))
  · intro p (hp : r ≤ Metric.infDist p K)
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact subset_closure hlt
    · have hpK : p ∉ K := fun hmem ↦ by rw [Metric.infDist_zero_of_mem hmem] at heq; linarith
      have hgrad_ge := mu_le_norm_generalizedGrad_of_lt_muReach hr_lt hpK heq.symm.le hK_ne
      set v₀ : EuclideanSpace ℝ (Fin n) := p - minBallCenter K p
      have hv₀_norm : ‖v₀‖ = r * ‖generalizedGrad K p‖ := by
        rw [generalizedGrad_def, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr Metric.infDist_nonneg), ← heq]
        simp only [v₀]; field_simp [hr_pos.ne']
      have hv₀_pos : 0 < ‖v₀‖ := by rw [hv₀_norm]; nlinarith
      have hinner_pos : ∀ q ∈ Metric.metricProjSet K p, 0 < ⟪v₀, p - q⟫ := fun q hq ↦ by
        have hle := inner_sub_le_neg_norm_minBallCenter_sub_sq_of_mem_convexHull hK_ne hK_closed
          (subset_convexHull ℝ _ hq)
        have hcomm : ⟪v₀, p - q⟫ = -⟪q - p, p - minBallCenter K p⟫ := by
          rw [real_inner_comm, ← inner_neg_left, neg_sub]
        rw [norm_sub_rev] at hle; linarith [sq_pos_of_pos hv₀_pos]
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        exists_pos_infDist_gt_of_forall_inner_pos hK_ne hK_closed hinner_pos
      rw [Metric.mem_closure_iff]
      intro ε hε
      set s : ℝ := min (δ / 2) (ε / (2 * (‖v₀‖ + 1)))
      have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (div_pos hε (by positivity))
      refine ⟨p + s • v₀, heq.trans_lt (hδ s ⟨hs_pos,
        (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩), ?_⟩
      rw [dist_eq_norm, show p - (p + s • v₀) = -(s • v₀) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hs_pos.le]
      have hmul := (le_div_iff₀ (by positivity)).mp (min_le_right (δ / 2) (ε / (2 * (‖v₀‖ + 1))))
      nlinarith [norm_nonneg v₀]

/-- Below the $\mu$-reach, the boundaries of the complementary offset $L = \overline{(K^r)^c}$
and of the $r$-offset $K^r$ both coincide with the level set $\partial K^r = \{d_K = r\}$. -/
theorem frontier_offsetComplClosure_eq {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) {μ r : ℝ} (hμ_pos : 0 < μ) (hr_pos : 0 < r)
    (hr_lt : ENNReal.ofReal r < muReach μ K) :
    frontier (offsetComplClosure K r) = offsetBoundary K r ∧
      frontier (offsetSet K r) = offsetBoundary K r := by
  have hL_eq := offsetComplClosure_eq_of_lt_muReach hK_ne hK_closed hμ_pos hr_pos hr_lt
  have hL_closed : IsClosed (offsetComplClosure K r) := by
    rw [offsetComplClosure_def]; exact isClosed_closure
  have hK_off_closed : IsClosed (offsetSet K r) := by
    rw [offsetSet_def]; exact isClosed_le (Metric.continuous_infDist_pt K) continuous_const
  have hL_int : interior (offsetComplClosure K r) = {x | r < Metric.infDist x K} := by
    apply Set.Subset.antisymm
    · intro p hp
      have hpL : r ≤ Metric.infDist p K := by
        have h := interior_subset hp; rw [hL_eq] at h; exact h
      rcases lt_or_eq_of_le hpL with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
        obtain ⟨q, hq⟩ := Metric.metricProjSet_nonempty hK_ne hK_closed p
        have hqK := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).1
        have hqd : ‖p - q‖ = r := by
          rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2, ← heq]
        set s : ℝ := min (1 / 2) (ε / (2 * r))
        have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε_pos (by positivity))
        have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
        set x : EuclideanSpace ℝ (Fin n) := (1 - s) • p + s • q
        have hxp : dist x p < ε := by
          rw [dist_eq_norm, show x - p = (-s) • (p - q) by simp only [x]; module,
            norm_smul, norm_neg, Real.norm_of_nonneg hs_pos.le, hqd]
          have hs2 := (le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2) (ε / (2 * r)))
          nlinarith
        have hxL : r ≤ Metric.infDist x K := by
          have h := interior_subset (hε hxp); rw [hL_eq] at h; exact h
        have hxq : Metric.infDist x K ≤ (1 - s) * r := by
          calc Metric.infDist x K ≤ dist x q := Metric.infDist_le_dist_of_mem hqK
            _ = (1 - s) * r := by
              rw [dist_eq_norm, show x - q = (1 - s) • (p - q) by simp only [x]; module,
                norm_smul, Real.norm_of_nonneg (by linarith), hqd]
        nlinarith
    · exact interior_maximal (fun _ (hx : r < Metric.infDist _ K) ↦ by
        rw [hL_eq]; exact le_of_lt hx) (isOpen_lt continuous_const (Metric.continuous_infDist_pt K))
  have hK_int : interior (offsetSet K r) = {x | Metric.infDist x K < r} := by
    apply Set.Subset.antisymm
    · intro p hp
      have hp_le : Metric.infDist p K ≤ r := mem_offsetSet_iff.mp (interior_subset hp)
      rcases lt_or_eq_of_le hp_le with hlt | heq
      · exact hlt
      · exfalso
        have hpL : p ∈ closure (offsetSet K r)ᶜ := by
          rw [← offsetComplClosure_def, hL_eq]; exact heq.symm.le
        obtain ⟨y, hy_int, hy_compl⟩ :=
          (_root_.mem_closure_iff.mp hpL) (interior (offsetSet K r)) isOpen_interior hp
        exact hy_compl (interior_subset hy_int)
    · exact interior_maximal (fun _ (hx : Metric.infDist _ K < r) ↦ mem_offsetSet_iff.mpr hx.le)
        (isOpen_lt (Metric.continuous_infDist_pt K) continuous_const)
  constructor
  · rw [frontier, hL_closed.closure_eq, hL_int, hL_eq]
    ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, mem_offsetBoundary_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.symm.le, h.le⟩⟩
  · rw [frontier, hK_off_closed.closure_eq, hK_int, offsetSet_def]
    ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, mem_offsetBoundary_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.symm.le⟩⟩

/-- Chazal–Lieutier (2007), Theorem 4.1: for a closed nonempty set $K \subseteq \mathbb{E}^n$,
$0 < \mu$, and $0 < r < \mathrm{reach}_\mu(K)$, the complementary offset
$L = \overline{\mathbb{E}^n \setminus K^r}$ has Federer reach at least $\mu r$. -/
theorem ofReal_mul_le_federerReachEdist_offsetComplClosure
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {μ r : ℝ} (hμ_pos : 0 < μ) (hr_pos : 0 < r)
    (hr_lt : ENNReal.ofReal r < muReach μ K) :
    ENNReal.ofReal (μ * r) ≤ Metric.federerReachEdist (offsetComplClosure K r) := by
  have hμr_pos : 0 < μ * r := mul_pos hμ_pos hr_pos
  have hL_eq := offsetComplClosure_eq_of_lt_muReach hK_ne hK_closed hμ_pos hr_pos hr_lt
  rw [Metric.ofReal_le_federerReachEdist_iff_disjoint_ball hμr_pos]
  intro p hpL u hu_cone hu_norm
  have hp_ge : r ≤ Metric.infDist p K := by rw [hL_eq] at hpL; exact hpL
  have hp_eq : Metric.infDist p K = r := by
    rcases lt_or_eq_of_le hp_ge with hlt | heq
    · exfalso
      obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const (Metric.continuous_infDist_pt K)) p hlt
      have hu_tan : u ∈ tangentConeAt ℝ≥0 (offsetComplClosure K r) p :=
        mem_posTangentConeAt_of_ray ⟨ε, hε_pos, fun s hs ↦ by
          have hball : p + s • u ∈ Metric.ball p ε := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
              Real.norm_of_nonneg hs.1.le]; exact hs.2
          rw [hL_eq]; exact le_of_lt (hε hball)⟩
      have hle := (Metric.mem_federerNormalCone_iff.mp hu_cone) u hu_tan
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow] at hle; linarith
    · exact heq.symm
  have hpK : p ∉ K := fun hmem ↦ by rw [Metric.infDist_zero_of_mem hmem] at hp_eq; linarith
  have hgrad_ge := mu_le_norm_generalizedGrad_of_lt_muReach hr_lt hpK hp_eq.le hK_ne
  set v₀ : EuclideanSpace ℝ (Fin n) := p - minBallCenter K p
  have hv₀_norm : ‖v₀‖ = r * ‖generalizedGrad K p‖ := by
    rw [generalizedGrad_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr Metric.infDist_nonneg), hp_eq]
    simp only [v₀]; field_simp [hr_pos.ne']
  have hv₀_ge : μ * r ≤ ‖v₀‖ := by rw [hv₀_norm]; nlinarith
  have hv₀_pos : 0 < ‖v₀‖ := hμr_pos.trans_le hv₀_ge
  set C : Set (EuclideanSpace ℝ (Fin n)) :=
    convexHull ℝ ((fun q ↦ q - p) '' Metric.metricProjSet K p)
  have hC_eq : C = (fun q ↦ q - p) '' convexHull ℝ (Metric.metricProjSet K p) := by
    have haff : (fun q : EuclideanSpace ℝ (Fin n) ↦ q - p) =
        ⇑(AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-p)) := by
      ext q; simp [sub_eq_neg_add]
    simp only [C, haff]
    exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-p)).toAffineMap.image_convexHull
      (Metric.metricProjSet K p)).symm
  have hC_comp : IsCompact C :=
    ((isCompact_metricProjSet hK_closed p).image (continuous_id.sub continuous_const)).convexHull
  have hC_ne : C.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := Metric.metricProjSet_nonempty hK_ne hK_closed p
    exact ⟨q₀ - p, subset_convexHull ℝ _ ⟨q₀, hq₀, rfl⟩⟩
  have hC_lb : ∀ w ∈ C, μ * r ≤ ‖w‖ := fun w hw ↦ by
    rw [hC_eq] at hw; obtain ⟨z, hz, rfl⟩ := hw
    have h1 := norm_sub_ge_norm_minBallCenter_sub_of_mem_convexHull hK_ne hK_closed hz
    rw [norm_sub_rev] at h1; exact hv₀_ge.trans h1
  set Kcone : Set (EuclideanSpace ℝ (Fin n)) := {y | ∃ t : ℝ, 0 ≤ t ∧ ∃ w ∈ C, y = t • w}
  have hKcone_conv : Convex ℝ Kcone := by
    rintro y₁ ⟨t₁, ht₁, w₁, hw₁, rfl⟩ y₂ ⟨t₂, ht₂, w₂, hw₂, rfl⟩ a b ha hb hab
    set T : ℝ := a * t₁ + b * t₂
    rcases eq_or_lt_of_le (by positivity : 0 ≤ T) with hT0 | hT_pos
    · refine ⟨0, le_rfl, w₁, hw₁, ?_⟩
      rw [smul_smul, smul_smul, show a * t₁ = 0 by nlinarith, show b * t₂ = 0 by nlinarith,
        zero_smul, zero_smul, add_zero]
    · refine ⟨T, hT_pos.le, (a * t₁ / T) • w₁ + (b * t₂ / T) • w₂,
        (convex_convexHull ℝ _) hw₁ hw₂ (by positivity) (by positivity)
          (by rw [← add_div, div_self hT_pos.ne']), ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [hT_pos.ne']
  have hKcone_closed : IsClosed Kcone := by
    rw [← isSeqClosed_iff_isClosed]
    intro y y₀ hy hy_tend
    choose t ht w hw hy_eq using hy
    obtain ⟨M, hM⟩ := hy_tend.norm.bddAbove_range
    set M' : ℝ := max M 0
    have hmem_prod : ∀ k : ℕ, (t k, w k) ∈ Set.Icc (0 : ℝ) (M' / (μ * r)) ×ˢ C := fun k ↦ by
      refine ⟨⟨ht k, ?_⟩, hw k⟩
      have hnorm_y : ‖y k‖ ≤ M' := (hM ⟨k, rfl⟩).trans (le_max_left _ _)
      have hnorm_eq : ‖y k‖ = t k * ‖w k‖ := by
        rw [hy_eq k, norm_smul, Real.norm_of_nonneg (ht k)]
      have hwk := hC_lb (w k) (hw k)
      rw [le_div_iff₀ hμr_pos]; nlinarith [ht k]
    obtain ⟨⟨t₀, w₀⟩, ⟨⟨ht₀, _⟩, hw₀⟩, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_Icc.prod hC_comp).tendsto_subseq hmem_prod
    have htw := ((continuous_fst.tendsto _).comp hφ_tend).smul
      ((continuous_snd.tendsto _).comp hφ_tend)
    exact ⟨t₀, ht₀, w₀, hw₀, tendsto_nhds_unique (hy_tend.comp hφ_mono.tendsto_atTop)
      (htw.congr fun k ↦ (hy_eq (φ k)).symm)⟩
  have hu_mem : u ∈ Kcone := by
    by_contra hu_not
    obtain ⟨f, c, hf_u, hc_lt⟩ :=
      geometric_hahn_banach_point_closed hKcone_conv hKcone_closed hu_not
    obtain ⟨w₀, hw₀⟩ := hC_ne
    have hc_neg : c < 0 := by simpa using hc_lt 0 ⟨0, le_rfl, w₀, hw₀, by simp⟩
    have hf_nonneg : ∀ y ∈ Kcone, 0 ≤ f y := fun y hy ↦ by
      by_contra hneg; push Not at hneg
      obtain ⟨t, ht, w, hw, rfl⟩ := hy
      set s : ℝ := (c - 1) / f (t • w)
      have hs_pos : 0 < s := div_pos_of_neg_of_neg (by linarith) hneg
      have hgt := hc_lt (s • (t • w))
        ⟨s * t, mul_nonneg hs_pos.le ht, w, hw, by rw [smul_smul]⟩
      rw [map_smul, smul_eq_mul] at hgt
      have heq : s * f (t • w) = c - 1 := div_mul_cancel₀ (c - 1) hneg.ne
      linarith
    set g : EuclideanSpace ℝ (Fin n) := -((InnerProductSpace.toDual ℝ _).symm f)
    have hfg : ∀ v, -f v = ⟪g, v⟫ := fun v ↦ by simp [g]
    have hgu_pos : 0 < ⟪g, u⟫ := by rw [← hfg u]; linarith
    set δ : ℝ := ⟪g, u⟫ / (2 * (‖v₀‖ + 1))
    have hδ_pos : 0 < δ := div_pos hgu_pos (by positivity)
    set wδ : EuclideanSpace ℝ (Fin n) := g + δ • v₀
    have hwδ_u : 0 < ⟪wδ, u⟫ := by
      rw [inner_add_left, inner_smul_left, conj_trivial]
      have hge : -‖v₀‖ ≤ ⟪v₀, u⟫ :=
        (abs_le.mp (by simpa [hu_norm] using abs_real_inner_le_norm v₀ u)).1
      have hmul : δ * (2 * (‖v₀‖ + 1)) = ⟪g, u⟫ := by
        simp only [δ]; field_simp [show 2 * (‖v₀‖ + 1) ≠ 0 by positivity]
      nlinarith
    have hwδ_proj : ∀ q ∈ Metric.metricProjSet K p, 0 < ⟪wδ, p - q⟫ := fun q hq ↦ by
      have hg_le : ⟪g, q - p⟫ ≤ 0 := by
        rw [← hfg (q - p)]
        have h1 := hf_nonneg (q - p) ⟨1, zero_le_one, q - p,
          subset_convexHull ℝ _ ⟨q, hq, rfl⟩, by simp⟩
        linarith
      have hg_ge : 0 ≤ ⟪g, p - q⟫ := by
        rw [show p - q = -(q - p) by abel, inner_neg_right]; linarith
      have hv₀_le := inner_sub_le_neg_norm_minBallCenter_sub_sq_of_mem_convexHull hK_ne hK_closed
        (subset_convexHull ℝ _ hq)
      have hv₀_ge_sq : ‖v₀‖ ^ 2 ≤ ⟪v₀, p - q⟫ := by
        rw [real_inner_comm, show p - q = -(q - p) by abel, inner_neg_left]
        rw [norm_sub_rev] at hv₀_le; linarith
      rw [inner_add_left, inner_smul_left, conj_trivial]
      nlinarith [sq_pos_of_pos hv₀_pos]
    obtain ⟨δ', hδ'_pos, hδ'⟩ :=
      exists_pos_infDist_gt_of_forall_inner_pos hK_ne hK_closed hwδ_proj
    have hwδ_tan : wδ ∈ tangentConeAt ℝ≥0 (offsetComplClosure K r) p :=
      mem_posTangentConeAt_of_ray ⟨δ', hδ'_pos, fun s hs ↦ by
        rw [hL_eq]; exact le_of_lt (hp_eq ▸ hδ' s hs)⟩
    have hcontra := (Metric.mem_federerNormalCone_iff.mp hu_cone) wδ hwδ_tan
    rw [real_inner_comm] at hcontra; linarith
  obtain ⟨t, ht_nonneg, w, hwC, hu_eq⟩ := hu_mem
  rw [hC_eq] at hwC; obtain ⟨z, hz_hull, rfl⟩ := hwC
  have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg fun h0 ↦ by
    rw [← h0, zero_smul] at hu_eq; rw [hu_eq, norm_zero] at hu_norm; norm_num at hu_norm
  set s : ℝ := t⁻¹
  have hs_eq : s = ‖z - p‖ := by
    have h1 : 1 = t * ‖z - p‖ := by
      rw [← hu_norm, hu_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    simp only [s]; field_simp [ht_pos.ne']; linarith
  have hs_ge : μ * r ≤ s := by
    rw [hs_eq]
    have h1 := norm_sub_ge_norm_minBallCenter_sub_of_mem_convexHull hK_ne hK_closed hz_hull
    rw [norm_sub_rev] at h1; exact hv₀_ge.trans h1
  have hsu : s • u = z - p := by
    rw [hu_eq, smul_smul, show s * t = 1 by simp only [s]; exact inv_mul_cancel₀ ht_pos.ne',
      one_smul]
  rw [Set.disjoint_left]
  intro x hx_ball hxL
  have hx_lt : ‖(x - p) - (μ * r) • u‖ < μ * r := by
    have h1 := Metric.mem_ball.mp hx_ball
    rwa [dist_eq_norm, show x - (p + (μ * r) • u) = (x - p) - (μ * r) • u by abel] at h1
  have hx_sq : ‖x - p‖ ^ 2 < 2 * (μ * r) * ⟪x - p, u⟫ := by
    have hsq := pow_lt_pow_left₀ hx_lt (norm_nonneg _) two_ne_zero
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg hμr_pos.le] at hsq; linarith
  have hx_z : ‖x - p‖ ^ 2 < 2 * ⟪x - p, z - p⟫ := by
    have hinner_u_pos : 0 < ⟪x - p, u⟫ := by nlinarith [sq_nonneg ‖x - p‖]
    have h2 : 2 * s * ⟪x - p, u⟫ = 2 * ⟪x - p, z - p⟫ := by rw [← hsu, inner_smul_right]; ring
    nlinarith
  have hex_q : ∃ q ∈ Metric.metricProjSet K p, ‖x - p‖ ^ 2 < 2 * ⟪x - p, q - p⟫ := by
    by_contra hnot; push Not at hnot
    have hH_conv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | 2 * ⟪x - p, y - p⟫ ≤ ‖x - p‖ ^ 2} :=
      fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
        change 2 * ⟪x - p, (a • y₁ + b • y₂) - p⟫ ≤ ‖x - p‖ ^ 2
        have hsplit : (a • y₁ + b • y₂) - p = a • (y₁ - p) + b • (y₂ - p) := by
          calc (a • y₁ + b • y₂) - p = (a • y₁ + b • y₂) - (a + b) • p := by rw [hab, one_smul]
            _ = a • (y₁ - p) + b • (y₂ - p) := by module
        rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
        have hy₁' : 2 * ⟪x - p, y₁ - p⟫ ≤ ‖x - p‖ ^ 2 := hy₁
        have hy₂' : 2 * ⟪x - p, y₂ - p⟫ ≤ ‖x - p‖ ^ 2 := hy₂
        nlinarith
    exact not_lt_of_ge (convexHull_min (fun q hq ↦ hnot q hq) hH_conv hz_hull) hx_z
  obtain ⟨q, hq_proj, hq_lt⟩ := hex_q
  have hqK := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq_proj).1
  have hqp : ‖q - p‖ = r := by
    rw [← dist_eq_norm, dist_comm,
      (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq_proj).2, hp_eq]
  have hxq_sq : ‖x - q‖ ^ 2 < r ^ 2 := by
    rw [show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real, hqp]; linarith
  have hxq : dist x q < r := by rw [dist_eq_norm]; nlinarith [norm_nonneg (x - q)]
  have hxL' : r ≤ Metric.infDist x K := by rw [hL_eq] at hxL; exact hxL
  exact not_le_of_gt ((Metric.infDist_le_dist_of_mem hqK).trans_lt hxq) hxL'

end ChazalLieutier

/-! ### Orthogonal splitting of $\mathbb{E}^n$ along a unit vector -/

section OrthoSplit

/-- Given $n \ge 1$ and a unit vector $u_0 \in \mathbb{E}^n$, construct a continuous linear
equivalence $\Phi : \mathbb{E}^{n-1} \times \mathbb{E}^{n - (n - 1)} \simeq_L \mathbb{E}^n$
splitting $\mathbb{E}^n$ orthogonally into $(\mathbb{R} u_0)^\perp \oplus \mathbb{R} u_0$. -/
private lemma exists_ortho_split {n : ℕ} (hn : 1 ≤ n) {u₀ : EuclideanSpace ℝ (Fin n)}
    (hu₀ : ‖u₀‖ = 1) :
    let i₀ : Fin (n - (n - 1)) := ⟨0, by omega⟩
    ∃ Φ : (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n),
      (∀ y z, ‖Φ (y, z)‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2) ∧
      (∀ z, Φ (0, z) = (z i₀) • u₀) ∧
      (∀ x, (Φ.symm x).2 i₀ = ⟪u₀, x⟫) ∧
      (∀ y, ⟪u₀, Φ (y, 0)⟫ = 0) := by
  intro i₀
  have hi₀_uniq : ∀ i : Fin (n - (n - 1)), i = i₀ := fun i ↦ Fin.ext (by omega)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀; norm_num at hu₀
  have hfin_orth : Module.finrank ℝ (ℝ ∙ u₀)ᗮ = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hu₀_ne] at hsum; omega
  set e_orth : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ u₀)ᗮ).reindex (finCongr hfin_orth)).repr.symm
  have hu₀_orth : ∀ w : (ℝ ∙ u₀)ᗮ, ⟪u₀, (w : EuclideanSpace ℝ (Fin n))⟫ = 0 := fun w ↦
    (Submodule.mem_orthogonal _ _).mp w.2 u₀ (Submodule.mem_span_singleton_self u₀)
  have hproj_mem : ∀ x : EuclideanSpace ℝ (Fin n), x - ⟪u₀, x⟫ • u₀ ∈ (ℝ ∙ u₀)ᗮ := fun x ↦ by
    rw [Submodule.mem_orthogonal]; intro v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [inner_smul_left, conj_trivial, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, sub_self, mul_zero]
  let fwd : (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ (e_orth p.1 : EuclideanSpace ℝ (Fin n)) + (p.2 i₀) • u₀
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul_of_tower,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  let inv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) :=
    { toFun := fun x ↦
        (e_orth.symm ⟨x - ⟪u₀, x⟫ • u₀, hproj_mem x⟩, EuclideanSpace.single i₀ ⟪u₀, x⟫)
      map_add' := fun x y ↦ by
        apply Prod.ext
        · simp only [Prod.fst_add, ← map_add]; congr 1; apply Subtype.ext
          simp only [Submodule.coe_add, inner_add_right, add_smul]; abel
        · ext i; rw [hi₀_uniq i]; simp [inner_add_right]
      map_smul' := fun c x ↦ by
        apply Prod.ext
        · simp only [Prod.smul_fst, ← map_smul]; congr 1; apply Subtype.ext
          simp only [Submodule.coe_smul_of_tower, inner_smul_right, smul_sub, smul_smul,
            RingHom.id_apply]
        · ext i; rw [hi₀_uniq i]; simp [inner_smul_right] }
  have hleft : Function.LeftInverse inv fwd := by
    rintro ⟨y, z⟩
    have hinner : ⟪u₀, (e_orth y : EuclideanSpace ℝ (Fin n)) + (z i₀) • u₀⟫ = z i₀ := by
      rw [inner_add_right, hu₀_orth, zero_add, inner_smul_right, real_inner_self_eq_norm_sq,
        hu₀, one_pow, mul_one]
    apply Prod.ext
    · change e_orth.symm ⟨_, _⟩ = y
      convert e_orth.symm_apply_apply y
      simp [fwd, hinner]
    · ext i; rw [hi₀_uniq i]
      have hfwd : fwd (y, z) = (e_orth y : EuclideanSpace ℝ (Fin n)) + (z i₀) • u₀ := rfl
      change (EuclideanSpace.single i₀ ⟪u₀, fwd (y, z)⟫) i₀ = z i₀
      rw [hfwd, hinner]; simp
  have hright : Function.RightInverse inv fwd := fun x ↦ by
    change (e_orth (e_orth.symm ⟨x - ⟪u₀, x⟫ • u₀, hproj_mem x⟩) : EuclideanSpace ℝ (Fin n)) +
      ((EuclideanSpace.single i₀ ⟪u₀, x⟫) i₀) • u₀ = x
    rw [LinearIsometryEquiv.apply_symm_apply]; simp
  let e_lin : (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fwd
      invFun := inv
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul
      left_inv := hleft
      right_inv := hright }
  refine ⟨e_lin.toContinuousLinearEquiv, ?_, ?_, ?_, ?_⟩
  · intro y z
    change ‖(e_orth y : EuclideanSpace ℝ (Fin n)) + (z i₀) • u₀‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2
    have he_norm : ‖(e_orth y : EuclideanSpace ℝ (Fin n))‖ = ‖y‖ := e_orth.norm_map y
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm u₀ _,
      hu₀_orth, mul_zero, mul_zero, add_zero, norm_smul, hu₀, mul_one, Real.norm_eq_abs, sq_abs,
      he_norm]
    have hnorm_z : ‖z‖ ^ 2 = (z i₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi₀_uniq j) hj)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp [Real.norm_eq_abs]
    rw [hnorm_z]
  · intro z; change (e_orth 0 : EuclideanSpace ℝ (Fin n)) + (z i₀) • u₀ = (z i₀) • u₀; simp
  · intro x; change (EuclideanSpace.single i₀ ⟪u₀, x⟫) i₀ = ⟪u₀, x⟫; simp
  · intro y
    change ⟪u₀, (e_orth y : EuclideanSpace ℝ (Fin n)) +
      ((0 : EuclideanSpace ℝ (Fin (n - (n - 1)))) i₀) • u₀⟫ = 0
    simp [hu₀_orth]

end OrthoSplit

/-! ### Fu (1985): $\partial K^r$ is a Lipschitz $(n - 1)$-submanifold -/

section LipschitzOffsetBoundary

variable {n : ℕ}

/-- Given a $(6/\mu)$-Lipschitz graph function $\varphi$ on
$B(0, \delta_2) \subseteq \mathbb{E}^{n-1}$ cutting out $S$ inside the split cylinder,
build a bi-Lipschitz `OpenPartialHomeomorph` slice chart. -/
private lemma openPartialHomeomorph_of_lipschitz_graph (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {p₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n))
    {δ₁ δ₂ Lφ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₂_pos : 0 < δ₂) (hLφ_nonneg : 0 ≤ Lφ)
    (φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hφ0 : φ 0 = 0)
    (hφ_lip : ∀ y₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      ∀ y₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
        |φ y₁ - φ y₂| ≤ Lφ * ‖y₁ - y₂‖)
    (hφ_bound : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂, |φ y| < δ₁ / 2)
    (hslice : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      ∀ s ∈ Set.Icc (-δ₁) δ₁,
        p₀ + Φ (y, EuclideanSpace.single ⟨0, by omega⟩ s) ∈ S ↔ s = φ y) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))),
      p₀ ∈ e.source ∧
      (∀ z ∈ e.source, z ∈ S ↔ (e z).2 = 0) ∧
      (∃ C : ℝ≥0, LipschitzOnWith C e e.source) ∧
      (∃ C' : ℝ≥0, LipschitzOnWith C' e.symm e.target) := by
  let i₀ : Fin (n - (n - 1)) := ⟨0, by omega⟩
  have hi₀_uniq : ∀ i : Fin (n - (n - 1)), i = i₀ := fun i ↦ Fin.ext (by omega)
  have hnorm_single : ∀ s : ℝ, ‖EuclideanSpace.single i₀ s‖ = |s| := fun s ↦ by
    have hsq : ‖EuclideanSpace.single i₀ s‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi₀_uniq j) hj)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (EuclideanSpace.single i₀ s), abs_nonneg s, sq_abs s]
  set B₁ : Set (EuclideanSpace ℝ (Fin (n - 1))) := Metric.ball 0 δ₂
  set B₂ : Set (EuclideanSpace ℝ (Fin (n - (n - 1)))) := Metric.ball 0 (δ₁ / 2)
  set U_tgt := B₁ ×ˢ B₂
  let toF : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) := fun x ↦
    ((Φ.symm (x - p₀)).1, (Φ.symm (x - p₀)).2 - EuclideanSpace.single i₀ (φ (Φ.symm (x - p₀)).1))
  let invF : (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) →
      EuclideanSpace ℝ (Fin n) := fun yz ↦
    p₀ + Φ (yz.1, yz.2 + EuclideanSpace.single i₀ (φ yz.1))
  set U_src : Set (EuclideanSpace ℝ (Fin n)) := toF ⁻¹' U_tgt
  have hφ_lipOn : LipschitzOnWith (Real.toNNReal Lφ) φ B₁ :=
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [Real.coe_toNNReal _ hLφ_nonneg, Real.dist_eq, dist_eq_norm]; exact hφ_lip y₁ hy₁ y₂ hy₂
  have hsingle_lip : LipschitzWith 1 (fun s : ℝ ↦ EuclideanSpace.single i₀ s) :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq,
        show EuclideanSpace.single i₀ s₁ - EuclideanSpace.single i₀ s₂ =
          EuclideanSpace.single i₀ (s₁ - s₂) by ext i; rw [hi₀_uniq i]; simp, hnorm_single]
  have htoF_lip : ∃ C : ℝ≥0, LipschitzOnWith C toF U_src := by
    have hL1 : LipschitzWith ‖Φ.symm.toContinuousLinearMap‖₊ (fun x ↦ Φ.symm (x - p₀)) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, show x₁ - p₀ - (x₂ - p₀) = x₁ - x₂ by abel]
        exact Φ.symm.toContinuousLinearMap.le_opNorm (x₁ - x₂)
    have hL_fst := (LipschitzWith.prod_fst.comp hL1).lipschitzOnWith (s := U_src)
    have hL_snd := (LipschitzWith.prod_snd.comp hL1).lipschitzOnWith (s := U_src)
    have hL_sphi := (hsingle_lip.lipschitzOnWith (s := Set.univ)).comp
      (hφ_lipOn.comp hL_fst fun _ hx ↦ hx.1) (Set.mapsTo_univ _ _)
    exact ⟨_, hL_fst.prodMk (hL_snd.sub hL_sphi)⟩
  have hinvF_lip : ∃ C' : ℝ≥0, LipschitzOnWith C' invF U_tgt := by
    have hL_fst := LipschitzWith.prod_fst.lipschitzOnWith (s := U_tgt)
    have hL_snd := LipschitzWith.prod_snd.lipschitzOnWith (s := U_tgt)
    have hL_sphi := (hsingle_lip.lipschitzOnWith (s := Set.univ)).comp
      (hφ_lipOn.comp hL_fst fun _ h ↦ h.1) (Set.mapsTo_univ _ _)
    have hL_Φ : LipschitzWith ‖Φ.toContinuousLinearMap‖₊ (fun w ↦ p₀ + Φ w) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
        exact Φ.toContinuousLinearMap.le_opNorm (w₁ - w₂)
    exact ⟨_, (hL_Φ.lipschitzOnWith (s := Set.univ)).comp
      (hL_fst.prodMk (hL_snd.add hL_sphi)) (Set.mapsTo_univ _ _)⟩
  have hU_tgt_open : IsOpen U_tgt := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU_src_open : IsOpen U_src := by
    set V : Set (EuclideanSpace ℝ (Fin n)) := {x | (Φ.symm (x - p₀)).1 ∈ B₁}
    have hV_open : IsOpen V := Metric.isOpen_ball.preimage
      (continuous_fst.comp (Φ.symm.continuous.comp (continuous_id.sub continuous_const)))
    have htoF_contV : ContinuousOn toF V := by
      have h1 : ContinuousOn (fun x ↦ (Φ.symm (x - p₀)).1) V :=
        (continuous_fst.comp
          (Φ.symm.continuous.comp (continuous_id.sub continuous_const))).continuousOn
      have h2 : ContinuousOn (fun x ↦ (Φ.symm (x - p₀)).2) V :=
        (continuous_snd.comp
          (Φ.symm.continuous.comp (continuous_id.sub continuous_const))).continuousOn
      have h3 : ContinuousOn (fun x ↦ EuclideanSpace.single i₀ (φ (Φ.symm (x - p₀)).1)) V :=
        hsingle_lip.continuous.comp_continuousOn (hφ_lipOn.continuousOn.comp h1 fun _ hx ↦ hx)
      exact h1.prodMk (h2.sub h3)
    have hEq : U_src = V ∩ toF ⁻¹' U_tgt := by ext x; exact ⟨fun hx ↦ ⟨hx.1, hx⟩, fun hx ↦ hx.2⟩
    rw [hEq]; exact htoF_contV.isOpen_inter_preimage hV_open hU_tgt_open
  have hleft : ∀ x, invF (toF x) = x := fun x ↦ by
    simp only [invF, toF, sub_add_cancel, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply,
      add_sub_cancel]
  have hright : ∀ yz, toF (invF yz) = yz := fun ⟨y, z⟩ ↦ by
    simp only [toF, invF, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply,
      add_sub_cancel_right]
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) :=
    { toFun := toF, invFun := invF, source := U_src, target := U_tgt
      map_source' := fun _ hx ↦ hx
      map_target' := fun yz hyz ↦ by change toF (invF yz) ∈ U_tgt; rwa [hright]
      left_inv' := fun x _ ↦ hleft x, right_inv' := fun yz _ ↦ hright yz
      open_source := hU_src_open, open_target := hU_tgt_open
      continuousOn_toFun := htoF_lip.choose_spec.continuousOn
      continuousOn_invFun := hinvF_lip.choose_spec.continuousOn }
  refine ⟨e, ?_, ?_, htoF_lip, hinvF_lip⟩
  · change toF p₀ ∈ U_tgt
    have hsingle0 : EuclideanSpace.single i₀ (0 : ℝ) = 0 := by ext i; simp
    simp only [toF, sub_self, map_zero, Prod.fst_zero, Prod.snd_zero, hφ0, hsingle0]
    exact ⟨Metric.mem_ball_self hδ₂_pos, Metric.mem_ball_self (half_pos hδ₁_pos)⟩
  · intro x hx
    change x ∈ S ↔ (toF x).2 = 0
    set y := (Φ.symm (x - p₀)).1; set z := (Φ.symm (x - p₀)).2
    have hdiff_lt : |z i₀ - φ y| < δ₁ / 2 := by
      have h1 : ‖z - EuclideanSpace.single i₀ (φ y)‖ < δ₁ / 2 := by
        simpa [B₂, Metric.mem_ball] using hx.2
      have h2 : ‖z - EuclideanSpace.single i₀ (φ y)‖ = |z i₀ - φ y| := by
        rw [show z - EuclideanSpace.single i₀ (φ y) = EuclideanSpace.single i₀ (z i₀ - φ y) by
          ext i; rw [hi₀_uniq i]; simp, hnorm_single]
      linarith
    have hz0_abs : |z i₀| < δ₁ := by
      have hphi := hφ_bound y hx.1
      have htri : |z i₀| ≤ |z i₀ - φ y| + |φ y| := by
        simpa [sub_add_cancel] using abs_add_le (z i₀ - φ y) (φ y)
      linarith
    have hx_pt : x = p₀ + Φ (y, EuclideanSpace.single i₀ (z i₀)) := by
      have hz_eq : z = EuclideanSpace.single i₀ (z i₀) := by ext i; rw [hi₀_uniq i]; simp
      have hΦx : Φ (y, z) = x - p₀ := Φ.apply_symm_apply (x - p₀)
      rw [← hz_eq, hΦx, add_sub_cancel]
    have htoF_eq : (toF x).2 = z - EuclideanSpace.single i₀ (φ y) := rfl
    rw [htoF_eq, hx_pt, hslice y hx.1 (z i₀) (abs_le.mp hz0_abs.le)]
    constructor
    · intro hEq; ext i; rw [hi₀_uniq i]; simp [hEq]
    · intro hEq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n - (n - 1))) ↦ v i₀) hEq
      simp only [PiLp.sub_apply, PiLp.single_apply, ite_true, PiLp.zero_apply] at h0
      linarith

/-- Fu (1985): for $n \ge 1$, a closed nonempty set $K \subseteq \mathbb{E}^n$, $0 < \mu \le 1$,
and $0 < r < \mathrm{reach}_\mu(K)$, the offset boundary $\partial K^r = \{d_K = r\}$ is a
Lipschitz $(n - 1)$-submanifold of $\mathbb{E}^n$. -/
theorem isLipschitzSubmanifold_offsetBoundary (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {μ r : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) (hr_pos : 0 < r)
    (hr_lt : ENNReal.ofReal r < muReach μ K) :
    IsLipschitzSubmanifold (n - 1) (offsetBoundary K r) := by
  rw [isLipschitzSubmanifold_def]
  refine ⟨Nat.sub_le n 1, fun p₀ hp₀ ↦ ?_⟩
  let i₀ : Fin (n - (n - 1)) := ⟨0, by omega⟩
  have hi₀_uniq : ∀ i : Fin (n - (n - 1)), i = i₀ := fun i ↦ Fin.ext (by omega)
  have hp₀_dist : Metric.infDist p₀ K = r := mem_offsetBoundary_iff.mp hp₀
  have hp₀K : p₀ ∉ K := fun hmem ↦ by rw [Metric.infDist_zero_of_mem hmem] at hp₀_dist; linarith
  have hgrad_ge := mu_le_norm_generalizedGrad_of_lt_muReach hr_lt hp₀K hp₀_dist.le hK_ne
  set v₀ : EuclideanSpace ℝ (Fin n) := p₀ - minBallCenter K p₀
  have hv₀_norm : ‖v₀‖ = r * ‖generalizedGrad K p₀‖ := by
    simp only [v₀, generalizedGrad_def, norm_smul, hp₀_dist, norm_inv,
      Real.norm_of_nonneg hr_pos.le]
    field_simp [hr_pos.ne']
  have hv₀_ge : μ * r ≤ ‖v₀‖ := by rw [hv₀_norm]; nlinarith
  have hv₀_pos : 0 < ‖v₀‖ := (mul_pos hμ_pos hr_pos).trans_le hv₀_ge
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖v₀‖⁻¹ • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv₀_pos.ne']
  have hgt_p₀ : ∀ q ∈ Metric.metricProjSet K p₀, (μ * r) / 2 < ⟪u₀, p₀ - q⟫ := fun q hq ↦ by
    have hle := inner_sub_le_neg_norm_minBallCenter_sub_sq_of_mem_convexHull hK_ne hK_closed
      (subset_convexHull ℝ _ hq)
    have hv₀_inner : ‖v₀‖ ^ 2 ≤ ⟪v₀, p₀ - q⟫ := by
      rw [real_inner_comm, show p₀ - q = -(q - p₀) by abel, inner_neg_left]
      rw [norm_sub_rev] at hle; linarith
    have hu₀_inner : ‖v₀‖ ≤ ⟪u₀, p₀ - q⟫ := by
      rw [show ⟪u₀, p₀ - q⟫ = ‖v₀‖⁻¹ * ⟪v₀, p₀ - q⟫ by
        simp only [u₀, inner_smul_left, conj_trivial]]
      have hmul := mul_le_mul_of_nonneg_left hv₀_inner (inv_nonneg.mpr hv₀_pos.le)
      have heq : ‖v₀‖⁻¹ * ‖v₀‖ ^ 2 = ‖v₀‖ := by field_simp [hv₀_pos.ne']
      linarith
    nlinarith [mul_pos hμ_pos hr_pos]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_ball_forall_inner_gt hK_closed hgt_p₀
  obtain ⟨Φ, hΦ_norm, hΦ_vert, _, _⟩ := exists_ortho_split hn hu₀_norm
  set δ₁ : ℝ := min (min (δ₀ / 4) (r / 4)) ((μ * r) / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set δ₂ : ℝ := (μ / 12) * δ₁ with hδ₂_def
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂_lt : δ₂ < δ₁ := by nlinarith
  let pt : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun y s ↦ p₀ + Φ (y, EuclideanSpace.single i₀ s)
  have hnorm_single : ∀ s : ℝ, ‖EuclideanSpace.single i₀ s‖ ^ 2 = s ^ 2 := fun s ↦ by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi₀_uniq j) hj)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp [Real.norm_eq_abs]
  have hpt_add : ∀ y s₁ s₂, pt y s₂ = pt y s₁ + (s₂ - s₁) • u₀ := fun y s₁ s₂ ↦ by
    have h1 : (y, EuclideanSpace.single i₀ s₂) =
        (y, EuclideanSpace.single i₀ s₁) + (0, EuclideanSpace.single i₀ (s₂ - s₁)) := by
      apply Prod.ext; · simp
      · ext i; rw [hi₀_uniq i]; simp
    simp only [pt, h1, map_add, hΦ_vert, PiLp.single_apply]; abel
  have hpt_dist_y : ∀ y₁ y₂ s, dist (pt y₁ s) (pt y₂ s) = ‖y₁ - y₂‖ := fun y₁ y₂ s ↦ by
    rw [dist_eq_norm, show pt y₁ s - pt y₂ s = Φ (y₁ - y₂, 0) by
      simp only [pt, add_sub_add_left_eq_sub, ← map_sub, Prod.mk_sub_mk, sub_self]]
    have hsq := hΦ_norm (y₁ - y₂) 0
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [norm_nonneg (Φ (y₁ - y₂, 0)), norm_nonneg (y₁ - y₂)]
  have hpt_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      ∀ s ∈ Set.Icc (-δ₁) δ₁,
        pt y s ∈ Metric.ball p₀ δ₀ ∧ Metric.infDist (pt y s) K ≤ 3 * r / 2 := fun y hy s hs ↦ by
    have hy_norm : ‖y‖ < δ₂ := by simpa [Metric.mem_ball] using hy
    have hsq : ‖pt y s - p₀‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
      simp only [pt, add_sub_cancel_left]; rw [hΦ_norm, hnorm_single]
    have h2 : s ^ 2 ≤ δ₁ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hδ₁_pos]; exact abs_le.mpr ⟨hs.1, hs.2⟩)
    have hnorm_le : ‖pt y s - p₀‖ < 2 * δ₁ := by
      have h1 : ‖y‖ ^ 2 < δ₁ ^ 2 := by nlinarith [norm_nonneg y]
      nlinarith [norm_nonneg (pt y s - p₀)]
    have hδ₁_le1 : δ₁ ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₁_le2 : δ₁ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, ?_⟩
    have htri := Metric.infDist_le_infDist_add_dist (x := pt y s) (y := p₀) (s := K)
    rw [hp₀_dist, dist_eq_norm] at htri; linarith
  have hslope : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      ∀ s₁ ∈ Set.Icc (-δ₁) δ₁, ∀ s₂ ∈ Set.Icc (-δ₁) δ₁, s₁ ≤ s₂ →
        (μ / 6) * (s₂ - s₁) ≤ Metric.infDist (pt y s₂) K - Metric.infDist (pt y s₁) K := by
    intro y hy s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt; · simp
    have hds_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
    have hds_le : s₂ - s₁ ≤ (μ * r) / 2 := by
      have : δ₁ ≤ (μ * r) / 4 := min_le_right _ _; linarith [hs₁.1, hs₂.2]
    obtain ⟨q, hq⟩ := Metric.metricProjSet_nonempty hK_ne hK_closed (pt y s₂)
    have hqK := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).1
    have hqd : ‖pt y s₂ - q‖ = Metric.infDist (pt y s₂) K := by
      rw [← dist_eq_norm]; exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2
    have hinner := hδ₀ (pt y s₂) (hpt_ball y hy s₂ hs₂).1 q hq
    have h1_le : Metric.infDist (pt y s₁) K ≤ ‖pt y s₁ - q‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hqK
    have hexp : ‖pt y s₁ - q‖ ^ 2 =
        Metric.infDist (pt y s₂) K ^ 2 - 2 * (s₂ - s₁) * ⟪u₀, pt y s₂ - q⟫ + (s₂ - s₁) ^ 2 := by
      rw [show pt y s₁ - q = (pt y s₂ - q) - (s₂ - s₁) • u₀ by rw [hpt_add y s₁ s₂]; abel,
        norm_sub_sq_real, hqd, inner_smul_right, real_inner_comm _ u₀, norm_smul, hu₀_norm,
        mul_one, Real.norm_of_nonneg hds_pos.le]; ring
    have hsq_diff : (s₂ - s₁) * ((μ * r) / 2) ≤
        Metric.infDist (pt y s₂) K ^ 2 - Metric.infDist (pt y s₁) K ^ 2 := by
      have hpow := pow_le_pow_left₀ Metric.infDist_nonneg h1_le 2; nlinarith
    have hsum_le : Metric.infDist (pt y s₂) K + Metric.infDist (pt y s₁) K ≤ 3 * r := by
      linarith [(hpt_ball y hy s₁ hs₁).2, (hpt_ball y hy s₂ hs₂).2]
    have hdiff_nn : 0 ≤ Metric.infDist (pt y s₂) K - Metric.infDist (pt y s₁) K := by
      nlinarith [Metric.infDist_nonneg (x := pt y s₂) (s := K),
        Metric.infDist_nonneg (x := pt y s₁) (s := K)]
    nlinarith
  have hsingle0 : EuclideanSpace.single i₀ (0 : ℝ) = 0 := by ext i; simp
  have hex_phi : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      ∃ s ∈ Set.Ioo (-δ₁) δ₁, Metric.infDist (pt y s) K = r := fun y hy ↦ by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball 0 δ₂ :=
      Metric.mem_ball_self hδ₂_pos
    have hy_norm : ‖y‖ < δ₂ := by simpa [Metric.mem_ball] using hy
    have hpt00 : pt 0 0 = p₀ := by
      simp only [pt, hsingle0, Prod.mk_zero_zero, map_zero, add_zero]
    have htop0 : r + (μ / 6) * δ₁ ≤ Metric.infDist (pt 0 δ₁) K := by
      have h := hslope 0 h0_mem 0 ⟨by linarith, hδ₁_pos.le⟩ δ₁ ⟨by linarith, le_rfl⟩ hδ₁_pos.le
      rw [hpt00, hp₀_dist] at h; linarith
    have hbot0 : Metric.infDist (pt 0 (-δ₁)) K ≤ r - (μ / 6) * δ₁ := by
      have h := hslope 0 h0_mem (-δ₁) ⟨le_rfl, by linarith⟩
        0 ⟨by linarith, hδ₁_pos.le⟩ (by linarith)
      rw [hpt00, hp₀_dist] at h; linarith
    have htop : r < Metric.infDist (pt y δ₁) K := by
      have htri := Metric.infDist_le_infDist_add_dist (x := pt 0 δ₁) (y := pt y δ₁) (s := K)
      rw [dist_comm, hpt_dist_y y 0 δ₁, sub_zero] at htri; linarith
    have hbot : Metric.infDist (pt y (-δ₁)) K < r := by
      have htri := Metric.infDist_le_infDist_add_dist (x := pt y (-δ₁)) (y := pt 0 (-δ₁)) (s := K)
      rw [hpt_dist_y y 0 (-δ₁), sub_zero] at htri; linarith
    set e1 : EuclideanSpace ℝ (Fin (n - (n - 1))) := EuclideanSpace.single i₀ (1 : ℝ)
    have hcont_s : Continuous (fun s : ℝ ↦ EuclideanSpace.single i₀ s) :=
      (continuous_id.smul (continuous_const (y := e1))).congr fun s ↦ by
        ext i; rw [hi₀_uniq i]; simp [e1]
    have hcont : Continuous (fun s : ℝ ↦ Metric.infDist (pt y s) K) :=
      (Metric.continuous_infDist_pt K).comp
        (continuous_const.add (Φ.continuous.comp (continuous_const.prodMk hcont_s)))
    obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (by linarith : -δ₁ ≤ δ₁)
      hcont.continuousOn ⟨hbot.le, htop.le⟩
    exact ⟨s, ⟨lt_of_le_of_ne hs_Icc.1 (fun h ↦ by rw [← h] at hs_eq; linarith),
      lt_of_le_of_ne hs_Icc.2 (fun h ↦ by rw [h] at hs_eq; linarith)⟩, hs_eq⟩
  classical
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y ↦
    if hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂ then
      (hex_phi y hy).choose
    else 0
  have hφ_mem : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      φ y ∈ Set.Ioo (-δ₁) δ₁ ∧ Metric.infDist (pt y (φ y)) K = r := fun y hy ↦ by
    simp only [φ, dite_eq_left hy]; exact (hex_phi y hy).choose_spec
  have hφ_uniq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      ∀ s ∈ Set.Icc (-δ₁) δ₁, Metric.infDist (pt y s) K = r ↔ s = φ y := fun y hy s hs ↦ by
    obtain ⟨hφ_Ioo, hφ_eq⟩ := hφ_mem y hy
    refine ⟨fun hEq ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hφ_eq⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hslope y hy s hs (φ y) ⟨hφ_Ioo.1.le, hφ_Ioo.2.le⟩ hlt.le
      rw [hEq, hφ_eq, sub_self] at h; nlinarith
    · have h := hslope y hy (φ y) ⟨hφ_Ioo.1.le, hφ_Ioo.2.le⟩ s hs hgt.le
      rw [hEq, hφ_eq, sub_self] at h; nlinarith
  have hφ0 : φ 0 = 0 := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball 0 δ₂ :=
      Metric.mem_ball_self hδ₂_pos
    have h0 : Metric.infDist (pt 0 0) K = r := by
      simp only [pt, hsingle0, Prod.mk_zero_zero, map_zero, add_zero, hp₀_dist]
    exact ((hφ_uniq 0 h0_mem 0 ⟨by linarith, hδ₁_pos.le⟩).mp h0).symm
  have hφ_lip : ∀ y₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
      ∀ y₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
        |φ y₁ - φ y₂| ≤ (6 / μ) * ‖y₁ - y₂‖ := by
    have hhalf : ∀ y₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
        ∀ y₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂,
          φ y₁ ≤ φ y₂ → φ y₂ - φ y₁ ≤ (6 / μ) * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ hle ↦ by
      obtain ⟨h1_Ioo, h1_eq⟩ := hφ_mem y₁ hy₁
      obtain ⟨h2_Ioo, h2_eq⟩ := hφ_mem y₂ hy₂
      have hs := hslope y₂ hy₂ (φ y₁) ⟨h1_Ioo.1.le, h1_Ioo.2.le⟩
        (φ y₂) ⟨h2_Ioo.1.le, h2_Ioo.2.le⟩ hle
      have htri := Metric.infDist_le_infDist_add_dist
        (x := pt y₁ (φ y₁)) (y := pt y₂ (φ y₁)) (s := K)
      rw [h1_eq, hpt_dist_y y₁ y₂ (φ y₁)] at htri
      rw [h2_eq] at hs
      have hlin : (μ / 6) * (φ y₂ - φ y₁) ≤ ‖y₁ - y₂‖ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlin (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hμ_pos.le)
      have heq : (6 / μ) * ((μ / 6) * (φ y₂ - φ y₁)) = φ y₂ - φ y₁ := by field_simp [hμ_pos.ne']
      linarith
    intro y₁ hy₁ y₂ hy₂
    rcases le_total (φ y₁) (φ y₂) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hhalf y₁ hy₁ y₂ hy₂ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), norm_sub_rev]; exact hhalf y₂ hy₂ y₁ hy₁ hle
  have hφ_bound : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) δ₂, |φ y| < δ₁ / 2 :=
    fun y hy ↦ by
      have hlip := hφ_lip y hy 0 (Metric.mem_ball_self hδ₂_pos)
      rw [hφ0, sub_zero, sub_zero] at hlip
      have hy_norm : ‖y‖ < δ₂ := by simpa [Metric.mem_ball] using hy
      have hprod : (6 / μ) * δ₂ = δ₁ / 2 := by rw [hδ₂_def]; field_simp [hμ_pos.ne']; ring
      have hlt := mul_lt_mul_of_pos_left hy_norm (div_pos (by norm_num : (0 : ℝ) < 6) hμ_pos)
      linarith
  exact openPartialHomeomorph_of_lipschitz_graph hn Φ hδ₁_pos hδ₂_pos (by positivity) φ hφ0
    hφ_lip hφ_bound fun y hy s hs ↦ by
      rw [mem_offsetBoundary_iff]; exact hφ_uniq y hy s hs

end LipschitzOffsetBoundary

/-! ### $C^{1,1}$ regularity and Federer reach of offsets of positive-reach sets -/

section DoubleOffsetRegularity

variable {n : ℕ}

/-- Pairing two $C^{1,\alpha}$ maps into a product is $C^{1,\alpha}$. -/
private lemma isC1AlphaOn_prodMk {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U : Set E} (hU : IsOpen U) {α : ℝ} {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : IsC1AlphaOn α f₁ U) (hf₂ : IsC1AlphaOn α f₂ U) :
    IsC1AlphaOn α (fun x ↦ (f₁ x, f₂ x)) U := by
  rw [isC1AlphaOn_iff] at hf₁ hf₂ ⊢
  refine ⟨hf₁.1.prodMk hf₂.1, isLocallyHolderOn_iff.mpr fun a ha ↦ ?_⟩
  obtain ⟨V₁, hV₁_nhds, hV₁U, hHold₁⟩ := (isLocallyHolderOn_iff.mp hf₁.2) a ha
  obtain ⟨V₂, hV₂_nhds, hV₂U, hHold₂⟩ := (isLocallyHolderOn_iff.mp hf₂.2) a ha
  obtain ⟨C₁, hC₁, hH₁⟩ := isHolderOn_iff.mp hHold₁
  obtain ⟨C₂, hC₂, hH₂⟩ := isHolderOn_iff.mp hHold₂
  refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁_nhds hV₂_nhds, Set.inter_subset_left.trans hV₁U,
    isHolderOn_iff.mpr ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x hx y hy ↦ ?_⟩⟩
  have h1x := ((hf₁.1.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (hV₁U hx.1))).hasFDerivAt
  have h2x := ((hf₂.1.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (hV₂U hx.2))).hasFDerivAt
  have h1y := ((hf₁.1.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (hV₁U hy.1))).hasFDerivAt
  have h2y := ((hf₂.1.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (hV₂U hy.2))).hasFDerivAt
  rw [(h1x.prodMk h2x).fderiv, (h1y.prodMk h2y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (le_max_of_le_left hC₁.le) (Real.rpow_nonneg (norm_nonneg _) _)) fun v ↦ ?_
  rw [sub_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    Prod.mk_sub_mk, Prod.norm_def]
  have hp1 : ‖fderiv ℝ f₁ x v - fderiv ℝ f₁ y v‖ ≤ max C₁ C₂ * ‖x - y‖ ^ α * ‖v‖ :=
    calc ‖(fderiv ℝ f₁ x - fderiv ℝ f₁ y) v‖
        ≤ ‖fderiv ℝ f₁ x - fderiv ℝ f₁ y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₁ * ‖x - y‖ ^ α) * ‖v‖ := mul_le_mul_of_nonneg_right (hH₁ x hx.1 y hy.1) (norm_nonneg _)
      _ ≤ (max C₁ C₂ * ‖x - y‖ ^ α) * ‖v‖ := by gcongr; exact le_max_left _ _
  have hp2 : ‖fderiv ℝ f₂ x v - fderiv ℝ f₂ y v‖ ≤ max C₁ C₂ * ‖x - y‖ ^ α * ‖v‖ :=
    calc ‖(fderiv ℝ f₂ x - fderiv ℝ f₂ y) v‖
        ≤ ‖fderiv ℝ f₂ x - fderiv ℝ f₂ y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₂ * ‖x - y‖ ^ α) * ‖v‖ := mul_le_mul_of_nonneg_right (hH₂ x hx.2 y hy.2) (norm_nonneg _)
      _ ≤ (max C₁ C₂ * ‖x - y‖ ^ α) * ‖v‖ := by gcongr; exact le_max_right _ _
  exact max_le hp1 hp2

/-- For a closed nonempty set $L \subseteq \mathbb{E}^n$ with $\mathrm{reach}(L) \ge \rho > 0$,
the distance function $d_L$ is of class $C^{1,1}$ on $\{x \mid 0 < d_L(x) < \rho\}$. -/
theorem isC1AlphaOn_infDist_of_le_federerReachEdist {L : Set (EuclideanSpace ℝ (Fin n))}
    (hL_ne : L.Nonempty) (hL_closed : IsClosed L) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hreach : ENNReal.ofReal ρ ≤ Metric.federerReachEdist L) :
    IsC1AlphaOn 1 (fun x ↦ Metric.infDist x L)
      {x | 0 < Metric.infDist x L ∧ Metric.infDist x L < ρ} := by
  set W : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < Metric.infDist x L ∧ Metric.infDist x L < ρ}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt L)).inter
      (isOpen_lt (Metric.continuous_infDist_pt L) continuous_const)
  have hfderiv : ∀ x ∈ W,
      HasFDerivAt (fun y ↦ Metric.infDist y L)
        (innerSL ℝ ((Metric.infDist x L)⁻¹ • (x - Metric.nearestPointProj L x))) x := fun x hx ↦ by
    have hxL : x ∉ L := fun hmem ↦ by
      have h1 : 0 < Metric.infDist x L := hx.1
      rw [Metric.infDist_zero_of_mem hmem] at h1; linarith
    exact hasFDerivAt_infDist_of_mem_unpSet hL_ne hL_closed hxL
      (Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hL_ne hL_closed hreach hx.2)
  have hloc : IsLocallyHolderOn 1 (fderiv ℝ (fun y ↦ Metric.infDist y L)) W := by
    rw [isLocallyHolderOn_iff]
    intro a ha
    set d₀ : ℝ := Metric.infDist a L
    have hd₀_pos : 0 < d₀ := ha.1
    set r₁ : ℝ := min (d₀ / 2) ((ρ - d₀) / 2)
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hd₀_pos) (half_pos (sub_pos.mpr ha.2))
    set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball a r₁
    have hB_bounds : ∀ x ∈ B, d₀ / 2 ≤ Metric.infDist x L ∧ Metric.infDist x L ≤ d₀ + r₁ :=
      fun x hx ↦ by
        have hdist : dist x a < r₁ := Metric.mem_ball.mp hx
        have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := a) (s := L)
        have h2 := Metric.infDist_le_infDist_add_dist (x := a) (y := x) (s := L)
        rw [dist_comm] at h2
        have : r₁ ≤ d₀ / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩
    have hr_max_lt : d₀ + r₁ < ρ := by
      have : r₁ ≤ (ρ - d₀) / 2 := min_le_right _ _; linarith [ha.2]
    have hB_W : B ⊆ W := fun x hx ↦
      ⟨(half_pos hd₀_pos).trans_le (hB_bounds x hx).1, (hB_bounds x hx).2.trans_lt hr_max_lt⟩
    set Kproj : ℝ := ρ / (ρ - (d₀ + r₁))
    have hKproj_pos : 0 < Kproj := div_pos hρ_pos (sub_pos.mpr hr_max_lt)
    set C : ℝ := (2 / d₀) * (1 + Kproj) + (4 / d₀ ^ 2) * (d₀ + r₁)
    refine ⟨B, Metric.ball_mem_nhds a hr₁_pos, hB_W,
      isHolderOn_iff.mpr ⟨C, by positivity, fun x hx y hy ↦ ?_⟩⟩
    rw [(hfderiv x (hB_W hx)).fderiv, (hfderiv y (hB_W hy)).fderiv, ← map_sub, innerSL_apply_norm]
    set dx := Metric.infDist x L; set dy := Metric.infDist y L
    set ux := x - Metric.nearestPointProj L x; set uy := y - Metric.nearestPointProj L y
    have hdx_ge : d₀ / 2 ≤ dx := (hB_bounds x hx).1
    have hdy_ge : d₀ / 2 ≤ dy := (hB_bounds y hy).1
    have hdy_le : dy ≤ d₀ + r₁ := (hB_bounds y hy).2
    have hdx_pos : 0 < dx := (half_pos hd₀_pos).trans_le hdx_ge
    have hdy_pos : 0 < dy := (half_pos hd₀_pos).trans_le hdy_ge
    have huy_norm : ‖uy‖ = dy := by
      have hy_unp :=
        Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hL_ne hL_closed hreach (hB_W hy).2
      rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hy_unp]
    have hproj_lip :
        ‖Metric.nearestPointProj L x - Metric.nearestPointProj L y‖ ≤ Kproj * ‖x - y‖ :=
      Metric.norm_nearestPointProj_sub_le_of_le_federerReachEdist hL_ne hL_closed hρ_pos hreach
        hr_max_lt x (hB_bounds x hx).2 y (hB_bounds y hy).2
    have hu_diff : ‖ux - uy‖ ≤ (1 + Kproj) * ‖x - y‖ := by
      rw [show ux - uy = (x - y) - (Metric.nearestPointProj L x - Metric.nearestPointProj L y) by
        simp only [ux, uy]; abel]
      linarith [norm_sub_le (x - y) (Metric.nearestPointProj L x - Metric.nearestPointProj L y)]
    have hd_diff : |dx - dy| ≤ ‖x - y‖ := by
      rw [← dist_eq_norm, ← Real.dist_eq]
      simpa using (Metric.lipschitz_infDist_pt L).dist_le_mul x y
    have hinv_diff : |dx⁻¹ - dy⁻¹| ≤ (4 / d₀ ^ 2) * ‖x - y‖ := by
      rw [show dx⁻¹ - dy⁻¹ = (dy - dx) / (dx * dy) by field_simp [hdx_pos.ne', hdy_pos.ne'],
        abs_div, abs_sub_comm, abs_of_pos (mul_pos hdx_pos hdy_pos), div_eq_mul_inv,
        mul_comm |dx - dy|]
      have hden_ge : d₀ ^ 2 / 4 ≤ dx * dy := by nlinarith
      have hinv_le : (dx * dy)⁻¹ ≤ 4 / d₀ ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hdx_pos hdy_pos) (sq_pos_of_pos hd₀_pos)]
        linarith
      calc (dx * dy)⁻¹ * |dx - dy| ≤ (4 / d₀ ^ 2) * |dx - dy| :=
            mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        _ ≤ (4 / d₀ ^ 2) * ‖x - y‖ := mul_le_mul_of_nonneg_left hd_diff (by positivity)
    have hdx_inv_le : dx⁻¹ ≤ 2 / d₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hdx_pos hd₀_pos]; linarith
    have hsplit : dx⁻¹ • ux - dy⁻¹ • uy = dx⁻¹ • (ux - uy) + (dx⁻¹ - dy⁻¹) • uy := by module
    rw [hsplit, Real.rpow_one]
    have h1 : ‖dx⁻¹ • (ux - uy)‖ ≤ (2 / d₀) * (1 + Kproj) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdx_pos.le)]
      calc dx⁻¹ * ‖ux - uy‖ ≤ (2 / d₀) * ((1 + Kproj) * ‖x - y‖) :=
            mul_le_mul hdx_inv_le hu_diff (norm_nonneg _) (by positivity)
        _ = (2 / d₀) * (1 + Kproj) * ‖x - y‖ := by ring
    have h2 : ‖(dx⁻¹ - dy⁻¹) • uy‖ ≤ (4 / d₀ ^ 2) * (d₀ + r₁) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, huy_norm]
      calc |dx⁻¹ - dy⁻¹| * dy ≤ ((4 / d₀ ^ 2) * ‖x - y‖) * (d₀ + r₁) :=
            mul_le_mul hinv_diff hdy_le hdy_pos.le (by positivity)
        _ = (4 / d₀ ^ 2) * (d₀ + r₁) * ‖x - y‖ := by ring
    calc ‖dx⁻¹ • (ux - uy) + (dx⁻¹ - dy⁻¹) • uy‖
        ≤ ‖dx⁻¹ • (ux - uy)‖ + ‖(dx⁻¹ - dy⁻¹) • uy‖ := norm_add_le _ _
      _ ≤ C * ‖x - y‖ := by simp only [C]; linarith
  have hcont_fderiv : ContinuousOn (fderiv ℝ (fun y ↦ Metric.infDist y L)) W := fun a ha ↦ by
    obtain ⟨V, hV_nhds, _, hHold⟩ := (isLocallyHolderOn_iff.mp hloc) a ha
    obtain ⟨C, hC_pos, hH⟩ := isHolderOn_iff.mp hHold
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hV_nhds
    refine ⟨min δ₀ (ε / C), lt_min hδ₀_pos (div_pos hε hC_pos), fun x hx ↦ ?_⟩
    have hlt : dist x a < ε / C := hx.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at hlt ⊢
    have h1 := hH x (hδ₀ (hx.trans_le (min_le_left _ _))) a (mem_of_mem_nhds hV_nhds)
    rw [Real.rpow_one] at h1
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hlt hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))
  have hcd : ContDiffOn ℝ 1 (fun y ↦ Metric.infDist y L) W := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hW_open]
    exact ⟨fun x hx ↦ (hfderiv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), contDiffOn_zero.mpr hcont_fderiv⟩
  exact isC1AlphaOn_iff.mpr ⟨hcd, hloc⟩

/-- Local $C^{1,1}$ slice chart around a point $p_0 \in \partial L^t$ aligned with the outward unit
gradient $u_0 = (p_0 - \pi_L(p_0)) / t$. -/
private lemma exists_c11_sliceChart_offsetBoundary (hn : 1 ≤ n)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL_ne : L.Nonempty) (hL_closed : IsClosed L)
    {ρ t : ℝ} (hρ_pos : 0 < ρ) (hreach : ENNReal.ofReal ρ ≤ Metric.federerReachEdist L)
    (ht_pos : 0 < t) (ht_lt : t < ρ)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ offsetBoundary L t) :
    let u₀ : EuclideanSpace ℝ (Fin n) := t⁻¹ • (p₀ - Metric.nearestPointProj L p₀)
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))))
      (Φ : (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n)),
      p₀ ∈ e.source ∧
      e p₀ = (0, 0) ∧
      (∀ z ∈ e.source, z ∈ offsetBoundary L t ↔ (e z).2 = 0) ∧
      IsC1AlphaDiffeoOn 1 e ∧
      HasFDerivAt e (Φ.symm : _ →L[ℝ] _) p₀ ∧
      (∀ x, (Φ.symm x).2 ⟨0, by omega⟩ = ⟪u₀, x⟫) := by
  intro u₀
  let i₀ : Fin (n - (n - 1)) := ⟨0, by omega⟩
  have hi₀_uniq : ∀ i : Fin (n - (n - 1)), i = i₀ := fun i ↦ Fin.ext (by omega)
  set W : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < Metric.infDist x L ∧ Metric.infDist x L < ρ}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt L)).inter
      (isOpen_lt (Metric.continuous_infDist_pt L) continuous_const)
  have hd_c11 := isC1AlphaOn_infDist_of_le_federerReachEdist hL_ne hL_closed hρ_pos hreach
  have hp₀_dist : Metric.infDist p₀ L = t := mem_offsetBoundary_iff.mp hp₀
  have hp₀W : p₀ ∈ W := ⟨hp₀_dist.symm ▸ ht_pos, hp₀_dist.symm ▸ ht_lt⟩
  have hp₀L : p₀ ∉ L := fun hmem ↦ by rw [Metric.infDist_zero_of_mem hmem] at hp₀_dist; linarith
  have hp₀_unp :=
    Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hL_ne hL_closed hreach hp₀W.2
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp only [u₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← dist_eq_norm,
      Metric.dist_nearestPointProj_of_mem_unpSet hp₀_unp, hp₀_dist, inv_mul_cancel₀ ht_pos.ne']
  obtain ⟨Φ, _, _, hΦ_symm2, _⟩ := exists_ortho_split hn hu₀_norm
  let singleCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n - (n - 1))) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single i₀ (1 : ℝ))
  have hsingle_apply : ∀ s : ℝ, singleCLM s = EuclideanSpace.single i₀ s := fun s ↦ by
    ext i; rw [hi₀_uniq i]; simp [singleCLM]
  let F : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - (n - 1)))) := fun x ↦
    ((Φ.symm (x - p₀)).1, singleCLM (Metric.infDist x L - t))
  have hF_c11 : IsC1AlphaOn 1 F W := by
    have hF1 : IsC1AlphaOn 1 (fun x ↦ (Φ.symm (x - p₀)).1) W := by
      have hlin : (fun x ↦ (Φ.symm (x - p₀)).1) =
          fun x ↦ ((ContinuousLinearMap.fst ℝ _ _).comp Φ.symm.toContinuousLinearMap) x +
            (-(Φ.symm p₀).1) := by ext x; simp [sub_eq_add_neg]
      rw [hlin]
      exact isC1AlphaOn_add hW_open (isC1AlphaOn_continuousLinearMap hW_open 1 _)
        (isC1AlphaOn_const hW_open 1 _)
    have hF2 : IsC1AlphaOn 1 (fun x ↦ singleCLM (Metric.infDist x L - t)) W := by
      have hsub := isC1AlphaOn_add hW_open hd_c11 (isC1AlphaOn_const hW_open 1 (-t))
      simpa only [Function.comp_def, sub_eq_add_neg] using
        isC1AlphaOn_comp hW_open isOpen_univ (by norm_num) hsub
          (isC1AlphaOn_continuousLinearMap isOpen_univ 1 singleCLM) (Set.mapsTo_univ _ _)
    exact isC1AlphaOn_prodMk hW_open hF1 hF2
  have hF_fderiv : fderiv ℝ F p₀ = (Φ.symm : _ →L[ℝ] _) := by
    have h1 : HasFDerivAt (fun x ↦ (Φ.symm (x - p₀)).1)
        ((ContinuousLinearMap.fst ℝ _ _).comp Φ.symm.toContinuousLinearMap) p₀ := by
      have hsub : HasFDerivAt (fun x ↦ x - p₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p₀ :=
        (hasFDerivAt_id (𝕜 := ℝ) p₀).sub_const p₀
      exact ((ContinuousLinearMap.fst ℝ _ _).comp
        Φ.symm.toContinuousLinearMap).hasFDerivAt.comp p₀ hsub
    have h2 : HasFDerivAt (fun x ↦ singleCLM (Metric.infDist x L - t))
        (singleCLM.comp (innerSL ℝ u₀)) p₀ := by
      have hd := (hasFDerivAt_infDist_of_mem_unpSet hL_ne hL_closed hp₀L hp₀_unp).sub_const t
      rw [hp₀_dist] at hd; exact singleCLM.hasFDerivAt.comp p₀ hd
    rw [(h1.prodMk h2).fderiv]
    ext v : 1
    apply Prod.ext; · rfl
    · ext i; rw [hi₀_uniq i]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hsingle_apply,
        PiLp.single_apply, ite_true, innerSL_apply_apply]
      exact (hΦ_symm2 v).symm
  obtain ⟨e, hp₀e, _, he_eq, he_diffeo⟩ :=
    theo_inverse_function_c1alpha hW_open (by norm_num) hF_c11 hp₀W hF_fderiv
  have hfe : HasFDerivAt e (Φ.symm : _ →L[ℝ] _) p₀ := by
    have hFd := (((isC1AlphaOn_iff.mp hF_c11).1.differentiableOn one_ne_zero).differentiableAt
      (hW_open.mem_nhds hp₀W)).hasFDerivAt
    rw [hF_fderiv] at hFd
    exact hFd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hp₀e) he_eq)
  refine ⟨e, Φ, hp₀e, ?_, ?_, he_diffeo, hfe, hΦ_symm2⟩
  · rw [he_eq hp₀e]; simp [F, hp₀_dist, hsingle_apply]
  · intro z hz
    rw [he_eq hz, mem_offsetBoundary_iff]
    change Metric.infDist z L = t ↔ singleCLM (Metric.infDist z L - t) = 0
    rw [hsingle_apply]
    have hsingle0 : EuclideanSpace.single i₀ (0 : ℝ) = 0 := by ext i; simp
    refine ⟨fun h ↦ by rw [h, sub_self, hsingle0], fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n - (n - 1))) ↦ v i₀) h
    simp only [PiLp.single_apply, ite_true, PiLp.zero_apply] at h0; linarith

/-- For a closed nonempty set $L \subseteq \mathbb{E}^n$ ($n \ge 1$) with
$\mathrm{reach}(L) \ge \rho > 0$ and $0 < t < \rho$, the level set $\partial L^t = \{d_L = t\}$
is a $C^{1,1}$ $(n - 1)$-submanifold of $\mathbb{E}^n$. -/
theorem isC1AlphaSubmanifold_offsetBoundary_of_le_federerReachEdist (hn : 1 ≤ n)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL_ne : L.Nonempty) (hL_closed : IsClosed L)
    {ρ t : ℝ} (hρ_pos : 0 < ρ) (hreach : ENNReal.ofReal ρ ≤ Metric.federerReachEdist L)
    (ht_pos : 0 < t) (ht_lt : t < ρ) :
    IsC1AlphaSubmanifold 1 (n - 1) (offsetBoundary L t) := by
  rw [isC1AlphaSubmanifold_iff]
  refine ⟨Nat.sub_le n 1, fun p₀ hp₀ ↦ ?_⟩
  obtain ⟨e, _, hp₀e, _, hslice, he_diffeo, _, _⟩ :=
    exists_c11_sliceChart_offsetBoundary hn hL_ne hL_closed hρ_pos hreach ht_pos ht_lt hp₀
  exact ⟨e, hp₀e, hslice, he_diffeo⟩

/-- For a closed nonempty set $L \subseteq \mathbb{E}^n$ ($n \ge 1$) with
$\mathrm{reach}(L) \ge \rho > 0$ and $0 < t < \rho$, the offset boundary $\partial L^t$ has
Federer reach at least $\min(t, \rho - t)$. -/
theorem reach_offsetBoundary_ge_of_le_federerReachEdist (hn : 1 ≤ n)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL_ne : L.Nonempty) (hL_closed : IsClosed L)
    {ρ t : ℝ} (hρ_pos : 0 < ρ) (hreach : ENNReal.ofReal ρ ≤ Metric.federerReachEdist L)
    (ht_pos : 0 < t) (ht_lt : t < ρ) :
    ENNReal.ofReal (min t (ρ - t)) ≤ Metric.federerReachEdist (offsetBoundary L t) := by
  set τ : ℝ := min t (ρ - t)
  have hτ_pos : 0 < τ := lt_min ht_pos (sub_pos.mpr ht_lt)
  have hτ_le_t : τ ≤ t := min_le_left _ _
  have hτ_le_sub : τ ≤ ρ - t := min_le_right _ _
  let i₀ : Fin (n - (n - 1)) := ⟨0, by omega⟩
  have hi₀_uniq : ∀ i : Fin (n - (n - 1)), i = i₀ := fun i ↦ Fin.ext (by omega)
  rw [Metric.ofReal_le_federerReachEdist_iff_disjoint_ball hτ_pos]
  intro p hp u hu_cone hu_norm
  have hp_dist : Metric.infDist p L = t := mem_offsetBoundary_iff.mp hp
  have hp_unp := Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hL_ne hL_closed hreach
    (hp_dist.symm ▸ ht_lt)
  set q : EuclideanSpace ℝ (Fin n) := Metric.nearestPointProj L p
  have hq_proj : q ∈ Metric.metricProjSet L p :=
    Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr
      ⟨Metric.nearestPointProj_mem_of_mem_unpSet hp_unp,
        Metric.dist_nearestPointProj_of_mem_unpSet hp_unp⟩
  have hqL := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq_proj).1
  have hpq_norm : ‖p - q‖ = t := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hp_unp, hp_dist]
  set v₀ : EuclideanSpace ℝ (Fin n) := t⁻¹ • (p - q)
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), hpq_norm,
      inv_mul_cancel₀ ht_pos.ne']
  have hpq_eq : p - q = t • v₀ := by
    simp only [v₀, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hu_pm : u = v₀ ∨ u = -v₀ := by
    obtain ⟨e, Φ, hpe, hep, hslice, he_diffeo, hfe, hΦ_symm2⟩ :=
      exists_c11_sliceChart_offsetBoundary hn hL_ne hL_closed hρ_pos hreach ht_pos ht_lt hp
    have hfsymm : HasFDerivAt e.symm (Φ : _ →L[ℝ] _) (0, 0) := by
      have hdiff := (((isC1AlphaOn_iff.mp (isC1AlphaDiffeoOn_iff.mp he_diffeo).2).1.differentiableOn
        one_ne_zero).differentiableAt (e.open_target.mem_nhds (hep ▸ e.mapsTo hpe))).hasFDerivAt
      have hcomp := (hep.symm ▸ hdiff).comp p hfe
      have hev : (e.symm ∘ e) =ᶠ[𝓝 p] id :=
        Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hpe) fun z hz ↦ e.left_inv hz
      have hid := hcomp.unique ((hasFDerivAt_id p).congr_of_eventuallyEq hev)
      have heqL : fderiv ℝ e.symm (0, 0) = (Φ : _ →L[ℝ] _) := by
        refine ContinuousLinearMap.ext fun w ↦ ?_
        have h1 := DFunLike.congr_fun hid (Φ w)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
        rwa [hep] at h1
      exact heqL ▸ hdiff
    let g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) := fun y ↦ e.symm (y, 0)
    have hg_deriv : HasFDerivAt g
        (Φ.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n - 1)))
            (EuclideanSpace ℝ (Fin (n - (n - 1)))))) 0 := by
      have hinl : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
            (y, (0 : EuclideanSpace ℝ (Fin (n - (n - 1))))))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n - 1)))
            (EuclideanSpace ℝ (Fin (n - (n - 1))))) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin (n - 1)))).prodMk
          (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin (n - (n - 1))))
            (0 : EuclideanSpace ℝ (Fin (n - 1))))
      exact HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin (n - 1))) hfsymm hinl
    have hg0 : g 0 = p := by change e.symm (0, 0) = p; rw [← hep, e.left_inv hpe]
    have hg_mem : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (n - 1))), g y ∈ offsetBoundary L t := by
      have hcont : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ (y, (0 : EuclideanSpace ℝ (Fin (n - (n - 1))))))
          0 := continuousAt_id.prodMk continuousAt_const
      have hmem0 : ((0 : EuclideanSpace ℝ (Fin (n - 1))),
          (0 : EuclideanSpace ℝ (Fin (n - (n - 1))))) ∈ e.target := by
        rw [← hep]; exact e.mapsTo hpe
      filter_upwards [hcont.eventually (e.open_target.mem_nhds hmem0)] with y hy
      rw [hslice (g y) (e.map_target hy), e.right_inv hy]
    have hu_orth :=
      Metric.federerNormalCone_subset_orthogonal_range_fderiv hg_deriv hg0 hg_mem hu_cone
    set w : EuclideanSpace ℝ (Fin n) := u - ⟪v₀, u⟫ • v₀
    have hw_orth : ⟪v₀, w⟫ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv₀_norm,
        one_pow, mul_one, sub_self]
    have hw_range : w ∈ LinearMap.range
        ((Φ.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n - 1)))
            (EuclideanSpace ℝ (Fin (n - (n - 1)))))).toLinearMap) := by
      refine ⟨(Φ.symm w).1, ?_⟩
      change Φ ((Φ.symm w).1, 0) = w
      have h2 : (Φ.symm w).2 = 0 := by ext i; rw [hi₀_uniq i, hΦ_symm2 w, hw_orth]; rfl
      rw [← h2, Prod.mk.eta, Φ.apply_symm_apply]
    have huw : ⟪w, u⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hu_orth w hw_range
    have hsq_eq : ‖u‖ ^ 2 - ⟪v₀, u⟫ ^ 2 = 0 := by
      have h1 : ⟪w, u⟫ = ‖u‖ ^ 2 - ⟪v₀, u⟫ ^ 2 := by
        simp only [w, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        ring
      linarith
    rw [hu_norm, one_pow] at hsq_eq
    rcases sq_eq_one_iff.mp (by linarith : ⟪v₀, u⟫ ^ 2 = 1) with hpos1 | hneg1
    · left
      have h0 : ‖u - v₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu_norm, hv₀_norm, real_inner_comm v₀ u, hpos1]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · right
      have h0 : ‖u - (-v₀)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_neg, inner_neg_right, hu_norm, hv₀_norm,
          real_inner_comm v₀ u, hneg1]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  rw [Set.disjoint_left]
  intro x hx_ball hx_bd
  have hx_dist : Metric.infDist x L = t := mem_offsetBoundary_iff.mp hx_bd
  rcases hu_pm with rfl | rfl
  · have hv₀_cone : v₀ ∈ Metric.federerNormalCone L q := by
      have hsub := Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hq_proj
      rw [Metric.federerNormalCone_def] at hsub ⊢
      exact Metric.smul_mem_polarCone (inv_nonneg.mpr ht_pos.le) hsub
    have hdisj :=
      (Metric.ofReal_le_federerReachEdist_iff_disjoint_ball hρ_pos).mp hreach
        q hqL v₀ hv₀_cone hv₀_norm
    obtain ⟨y, hy_proj⟩ := Metric.metricProjSet_nonempty hL_ne hL_closed x
    have hyL := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hy_proj).1
    have hxy : dist x y = t := by
      rw [(Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hy_proj).2, hx_dist]
    have hy_ge : ρ ≤ dist y (q + ρ • v₀) := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp hdisj (Metric.mem_ball.mpr hlt) hyL
    have hcenter_dist : dist (p + τ • v₀) (q + ρ • v₀) = ρ - (t + τ) := by
      rw [dist_eq_norm, show p + τ • v₀ - (q + ρ • v₀) = (p - q) - (ρ - τ) • v₀ by module,
        hpq_eq, show t • v₀ - (ρ - τ) • v₀ = (-(ρ - (t + τ))) • v₀ by module,
        norm_smul, norm_neg, hv₀_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    have hx_lt : dist x (p + τ • v₀) < τ := Metric.mem_ball.mp hx_ball
    have htri1 := dist_triangle y x (q + ρ • v₀)
    have htri2 := dist_triangle x (p + τ • v₀) (q + ρ • v₀)
    rw [dist_comm y x, hxy] at htri1
    rw [hcenter_dist] at htri2
    linarith
  · have hcenter_dist : dist (p + τ • (-v₀)) q = t - τ := by
      rw [dist_eq_norm, show p + τ • (-v₀) - q = (p - q) - τ • v₀ by module,
        hpq_eq, show t • v₀ - τ • v₀ = (t - τ) • v₀ by module,
        norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    have hx_lt : dist x (p + τ • (-v₀)) < τ := Metric.mem_ball.mp hx_ball
    have hxq : dist x q < t := by linarith [dist_triangle x (p + τ • (-v₀)) q, hcenter_dist]
    linarith [(Metric.infDist_le_dist_of_mem hqL).trans_lt hxq]

end DoubleOffsetRegularity

/-! ### Corollary 1.2: offsets and double offsets of compact $C^1$ submanifolds -/

section Corollary12

/-- Offset and double-offset reach and regularity for any compact nonempty set
$K \subseteq \mathbb{E}^n$ ($n \ge 1$) with $0 < \mu < 1$ and $0 < r < \mathrm{reach}_\mu(K)$. -/
theorem offsets_have_positive_reach_of_lt_muReach {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {μ r : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1)
    (hr_pos : 0 < r) (hr_lt : ENNReal.ofReal r < muReach μ K) :
    ENNReal.ofReal (μ * r) ≤ Metric.federerReachEdist (offsetComplClosure K r) ∧
    frontier (offsetComplClosure K r) = frontier (offsetSet K r) ∧
    IsLipschitzSubmanifold (n - 1) (frontier (offsetComplClosure K r)) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) (μ * r),
      IsC1AlphaSubmanifold 1 (n - 1) (frontier (doubleOffset K r t)) ∧
      ENNReal.ofReal (min t (μ * r - t)) ≤
        Metric.federerReachEdist (frontier (doubleOffset K r t)) := by
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hreachL :=
    ofReal_mul_le_federerReachEdist_offsetComplClosure hK_ne hK_closed hμ_pos hr_pos hr_lt
  obtain ⟨hfrL, hfrK⟩ := frontier_offsetComplClosure_eq hK_ne hK_closed hμ_pos hr_pos hr_lt
  have hL_closed : IsClosed (offsetComplClosure K r) := by
    rw [offsetComplClosure_def]; exact isClosed_closure
  have hL_ne : (offsetComplClosure K r).Nonempty := by
    obtain ⟨p, hp⟩ := nonempty_offsetBoundary hn hK_ne hK_comp hr_pos
    exact ⟨p, (offsetComplClosure_eq_of_lt_muReach hK_ne hK_closed hμ_pos hr_pos hr_lt) ▸
      (mem_offsetBoundary_iff.mp hp).symm.le⟩
  refine ⟨hreachL, hfrL.trans hfrK.symm, ?_, fun t ht ↦ ?_⟩
  · rw [hfrL]
    exact isLipschitzSubmanifold_offsetBoundary hn hK_ne hK_closed hμ_pos hμ_lt.le hr_pos hr_lt
  · have hμr_pos : 0 < μ * r := mul_pos hμ_pos hr_pos
    have hfr_dbl : frontier (doubleOffset K r t) = offsetBoundary (offsetComplClosure K r) t := by
      rw [doubleOffset_def]
      have ht_lt_mu : ENNReal.ofReal t < muReach 1 (offsetComplClosure K r) := by
        rw [muReach_one_eq_federerReachEdist hL_ne hL_closed]
        exact ((ENNReal.ofReal_lt_ofReal_iff hμr_pos).mpr ht.2).trans_le hreachL
      exact (frontier_offsetComplClosure_eq hL_ne hL_closed one_pos ht.1 ht_lt_mu).2
    rw [hfr_dbl]
    exact ⟨isC1AlphaSubmanifold_offsetBoundary_of_le_federerReachEdist hn hL_ne hL_closed
        hμr_pos hreachL ht.1 ht.2,
      reach_offsetBoundary_ge_of_le_federerReachEdist hn hL_ne hL_closed
        hμr_pos hreachL ht.1 ht.2⟩

/-- Corollary 1.2: Let $M \subseteq \mathbb{E}^n$ ($n \ge 1$) be a compact nonempty $C^1$ embedded
submanifold and $0 < \mu < 1$. Then $\mathrm{reach}_\mu(M) > 0$, and for every
$0 < r < \mathrm{reach}_\mu(M)$:
1. the complementary offset $L = \overline{\mathbb{E}^n \setminus M^r}$ has
   $\mathrm{reach}(L) \ge \mu r$;
2. $\partial L = \partial M^r$ is a Lipschitz $(n - 1)$-submanifold;
3. for every $t \in (0, \mu r)$, the double-offset boundary $\partial M^{r,t}$ is a $C^{1,1}$
   $(n - 1)$-submanifold with $\mathrm{reach}(\partial M^{r,t}) \ge \min(t, \mu r - t)$. -/
theorem coro_offsets_have_positive_reach {n d : ℕ} (hn : 1 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    (hM_comp : IsCompact M) (hM_ne : M.Nonempty)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1) :
    0 < muReach μ M ∧
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < muReach μ M →
      ENNReal.ofReal (μ * r) ≤ Metric.federerReachEdist (offsetComplClosure M r) ∧
      frontier (offsetComplClosure M r) = frontier (offsetSet M r) ∧
      IsLipschitzSubmanifold (n - 1) (frontier (offsetComplClosure M r)) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) (μ * r),
        IsC1AlphaSubmanifold 1 (n - 1) (frontier (doubleOffset M r t)) ∧
        ENNReal.ofReal (min t (μ * r - t)) ≤
          Metric.federerReachEdist (frontier (doubleOffset M r t)) :=
  ⟨theo_c1_implique_continuite_fonction_crit hM_sub hM_comp hμ_lt,
    fun _ hr_pos hr_lt ↦
      offsets_have_positive_reach_of_lt_muReach hn hM_comp hM_ne hμ_pos hμ_lt hr_pos hr_lt⟩

/-- Existence form of Corollary 1.2: for every compact nonempty $C^1$ embedded submanifold
$M \subseteq \mathbb{E}^n$ ($n \ge 1$) and $0 < \mu < 1$, Theorem 1.1 yields a strictly positive
radius $R > 0$ below $\mathrm{reach}_\mu(M)$ for which all offset and double-offset conclusions
of `coro_offsets_have_positive_reach` hold on $(0, R)$. -/
theorem exists_pos_coro_offsets_have_positive_reach {n d : ℕ} (hn : 1 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    (hM_comp : IsCompact M) (hM_ne : M.Nonempty)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1) :
    ∃ R > 0, ∀ r ∈ Set.Ioo (0 : ℝ) R,
      ENNReal.ofReal (μ * r) ≤ Metric.federerReachEdist (offsetComplClosure M r) ∧
      frontier (offsetComplClosure M r) = frontier (offsetSet M r) ∧
      IsLipschitzSubmanifold (n - 1) (frontier (offsetComplClosure M r)) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) (μ * r),
        IsC1AlphaSubmanifold 1 (n - 1) (frontier (doubleOffset M r t)) ∧
        ENNReal.ofReal (min t (μ * r - t)) ≤
          Metric.federerReachEdist (frontier (doubleOffset M r t)) := by
  obtain ⟨hpos, hall⟩ :=
    coro_offsets_have_positive_reach hn hM_sub hM_comp hM_ne hμ_pos hμ_lt
  obtain ⟨R, hR_pos, hR_lt⟩ : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R < muReach μ M := by
    rcases eq_or_ne (muReach μ M) ⊤ with htop | hne
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hto_pos : 0 < (muReach μ M).toReal := ENNReal.toReal_pos hpos.ne' hne
      refine ⟨(muReach μ M).toReal / 2, half_pos hto_pos, ?_⟩
      calc ENNReal.ofReal ((muReach μ M).toReal / 2)
          < ENNReal.ofReal (muReach μ M).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hto_pos).mpr (half_lt_self hto_pos)
        _ = muReach μ M := ENNReal.ofReal_toReal hne
  exact ⟨R, hR_pos, fun r hr ↦
    hall r hr.1 (((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hr.2).trans hR_lt)⟩

end Corollary12

end Papers.arxiv_2602_12999
