module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Santilli,
"When all parallel sets of a C^1-hypersurface are nowhere C^1-regular",
arXiv:2604.26764 (v1), https://arxiv.org/abs/2604.26764.
Original paper copyright (c) 2026 Mario Santilli, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.26764/README.md.
-/

public import PaperLib.Geometry.Euclidean.FedererReach
public import Papers.arxiv_2604_26764.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2604_26764.DistanceCalculus
import Papers.arxiv_2604_26764.Hypersurface

/-!
# Characterization of $C^1$-Regular Interior Parallel Sets via the Inner Uniform Ball Condition

This module proves in Lean with standard axioms the main characterization theorem of Mario Santilli,
*When all parallel sets of a $C^1$-hypersurface are nowhere $C^1$-regular* (`arXiv:2604.26764v1`),
for open subsets $\Omega \subseteq \mathbb{R}^n$:

- **Open exterior unique-nearest-point locus from the inner uniform ball condition**:
  `exists_isOpen_nonempty_subset_inter_exteriorUnpSet` gives a self-contained
  proof that if $\Omega \subseteq \mathbb{R}^n$ is open, $\partial \Omega$ is locally a
  $C^1$-hypersurface, and $\Omega$ satisfies `HasInnerUniformBallCondition` on a
  nonempty open subset $W \subseteq \partial \Omega$, then there exists a nonempty open set
  $U \subseteq \Omega \cap \mathrm{Unp}(\partial \Omega)$, whence regular level sets
  $S_r \cap U$ of $d(\cdot, \partial \Omega)$ are $C^1$-hypersurfaces.
- **Two-point boundary projection restriction and invariance-of-domain converse**:
  `metricProjSet_frontier_subset_pair_of_mem_interiorParallelSet` shows that for
  $x \in U \cap S_r$ with unit normal $\nu$, $\Pi_{\partial \Omega}(x) \subseteq \{x + r \nu,
  x - r \nu\}$. Combining multivalued weak continuity of $\Pi_{\partial \Omega}$, normal-cone
  injectivity on small balls of radius $s < r$, and invariance of domain between $(n - 1)$-manifolds
  yields a nonempty open boundary patch satisfying `HasInnerUniformBallCondition`.
- **Main equivalences and planar unit-disk witness**:
  `hasInnerUniformBallCondition_open_iff_of_isLocalC1Hypersurface`,
  `hasInnerUniformBallCondition_open_iff_of_hasC1Boundary`,
  `hasInnerUniformBallCondition_open_iff_of_isC1Hypersurface`, and
  `exists_ambient_isOpen_hasInnerUniformBallCondition_iff_of_hasC1Boundary`
  provide subtype-open and ambient-open formulations, accompanied by concrete positive witnesses on
  the planar unit disk $B(0, 1) \subseteq \mathbb{R}^2$.

## Main declarations

- `exists_isOpen_nonempty_subset_inter_exteriorUnpSet`: existence of a nonempty
  open subset $U \subseteq \Omega \cap \mathrm{Unp}(\partial \Omega)$ from the inner uniform ball
  condition on a nonempty open subset of $\partial \Omega$.
- `metricProjSet_frontier_subset_pair_of_mem_interiorParallelSet`: inclusion
  $\Pi_{\partial \Omega}(x) \subseteq \{x + r \nu, x - r \nu\}$ along an interior parallel set.
- `hasInnerUniformBallCondition_open_iff_of_isLocalC1Hypersurface`,
  `hasInnerUniformBallCondition_open_iff_of_hasC1Boundary`,
  `hasInnerUniformBallCondition_open_iff_of_isC1Hypersurface`: equivalence between
  the inner uniform ball condition on a nonempty open subset of $\partial \Omega$ and existence of a
  $C^1$-regular slice $S_r \cap U$ ($r > 0$, $U \subseteq \Omega$ open).
- `exists_isOpen_hasInnerUniformBallCondition_iff_of_isLocalC1Hypersurface`,
  `exists_ambient_isOpen_hasInnerUniformBallCondition_iff_of_hasC1Boundary`:
  ambient-open neighborhood formulations on $V \cap \partial \Omega$.
- `hasC1Boundary_ball_zero_one_fin_two`,
  `hasInnerUniformBallCondition_ball_zero_one_fin_two`,
  `isC1Hypersurface_interiorParallelSet_ball_zero_one_half_fin_two`: concrete
  planar unit-disk witnesses on $\Omega = B(0, 1) \subseteq \mathbb{R}^2$.

## Source correspondence

- `Level_sets_that_are_nowhere_regular.tex` (`arXiv:2604.26764v1`):
  - Section 2, Theorem 2.6 (`\label{main th}`), forward direction (citing Santilli 2021,
    Theorem 2.8): `exists_isOpen_nonempty_subset_inter_exteriorUnpSet`.
  - Section 2, Theorem 2.6 (`\label{main th}`), Claim (1) (`\label{claim 1}`):
    `metricProjSet_frontier_subset_pair_of_mem_interiorParallelSet`.
  - Section 2, Theorem 2.6 (`\label{main th}`), full equivalence:
    `hasInnerUniformBallCondition_open_iff_of_isLocalC1Hypersurface`,
    `hasInnerUniformBallCondition_open_iff_of_hasC1Boundary`,
    `hasInnerUniformBallCondition_open_iff_of_isC1Hypersurface`,
    `exists_isOpen_hasInnerUniformBallCondition_iff_of_isLocalC1Hypersurface`,
    `exists_ambient_isOpen_hasInnerUniformBallCondition_iff_of_hasC1Boundary`.

## Formalization notes

Notes on `arXiv:2604.26764v1`:
- In the proof of Theorem 2.6 (`\label{main th}`, line 156), the forward implication writes "an open
  subset of $\partial \Omega$"; nonemptiness (stated in the theorem on line 152) is required so that
  $U \subseteq \Omega \cap \mathrm{Unp}(\partial \Omega)$ can be chosen nonempty and yield some
  $r = d(x_0, \partial \Omega) > 0$ with $S_r \cap U \neq \emptyset$.
- In the converse of Theorem 2.6 (`\label{main th}`, line 202), $B(z, s) \cap S_r$ and
  $\partial \Omega$ are referred to as "$n$-dimensional manifolds"; in $\mathbb{R}^n$ ($1 \le n$)
  both hypersurfaces have manifold dimension $n - 1$, and invariance of domain is applied in
  codimension $1$ via
  `IsLocalC1Hypersurface.isOpen_range_of_continuous_injective`.
-/

public section

namespace Papers.arxiv_2604_26764

open Filter Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology

/-! ### Forward direction: open subset of $\Omega \cap \mathrm{Unp}(\partial \Omega)$ -/

section ForwardDirection

private lemma notMem_frontier_of_mem_isOpen {X : Type*} [TopologicalSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) {x : X} (hx : x ∈ Ω) : x ∉ frontier Ω :=
  fun hfr ↦ hfr.2 (hΩ.interior_eq.symm ▸ hx)

private lemma span_singleton_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    (ℝ ∙ (-v) : Submodule ℝ E) = ℝ ∙ v := by
  ext x
  simp only [Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩

private lemma center_eq_add_or_sub_of_ball_subset {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ)
    {a ν c : EuclideanSpace ℝ (Fin n)} (ha_fr : a ∈ frontier Ω) (hν : ‖ν‖ = 1)
    (hcone : Metric.federerNormalCone (frontier Ω) a =
      ((ℝ ∙ ν : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    (hball : Metric.ball c ρ ⊆ Ω) (hdist : ‖a - c‖ = ρ) :
    c = a + ρ • ν ∨ c = a - ρ • ν := by
  have ha_proj : a ∈ Metric.metricProjSet (frontier Ω) c := by
    refine Metric.mem_metricProjSet_iff.mpr ⟨ha_fr, fun q hq ↦ ?_⟩
    have hca : dist c a = ρ := by rw [dist_eq_norm, norm_sub_rev, hdist]
    rw [hca]
    by_contra! hlt
    have hqΩ : q ∈ Ω := hball (Metric.mem_ball.mpr (by rwa [dist_comm]))
    exact notMem_frontier_of_mem_isOpen hΩ hqΩ hq
  have hmem_cone : c - a ∈ Metric.federerNormalCone (frontier Ω) a :=
    Metric.sub_mem_federerNormalCone_of_mem_metricProjSet ha_proj
  rw [hcone, SetLike.mem_coe, Submodule.mem_span_singleton] at hmem_cone
  obtain ⟨t, ht⟩ := hmem_cone
  have ht_abs : |t| = ρ := by
    have h1 : ‖t • ν‖ = ‖c - a‖ := congrArg norm ht
    rw [norm_smul, Real.norm_eq_abs, hν, mul_one, norm_sub_rev, hdist] at h1
    exact h1
  rcases abs_eq hρ.le |>.mp ht_abs with ht_eq | ht_eq
  · left
    calc
      c = a + (c - a) := by abel
      _ = a + t • ν := by rw [← ht]
      _ = a + ρ • ν := by rw [ht_eq]
  · right
    calc
      c = a + (c - a) := by abel
      _ = a + t • ν := by rw [← ht]
      _ = a - ρ • ν := by rw [ht_eq, neg_smul, sub_eq_add_neg]

private lemma ball_add_subset_of_mem_closure {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_cont : ContinuousOn ν S) {a : EuclideanSpace ℝ (Fin n)} (haS : a ∈ S)
    (ha_cl : a ∈ closure {z ∈ S | Metric.ball (z + ρ • ν z) ρ ⊆ Ω}) :
    Metric.ball (a + ρ • ν a) ρ ⊆ Ω := by
  set S_pos : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ S | Metric.ball (z + ρ • ν z) ρ ⊆ Ω}
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z + ρ • ν z
  have hg_cont : ContinuousWithinAt g S_pos a := by
    have hgS : ContinuousOn g S := continuousOn_id.add (hν_cont.const_smul ρ)
    exact (hgS a haS).mono fun _ hz ↦ hz.1
  intro y hy
  have hε : 0 < ρ - dist y (g a) := sub_pos.mpr (Metric.mem_ball.mp hy)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hg_cont (ρ - dist y (g a)) hε
  obtain ⟨b, hb_pos, hab⟩ := Metric.mem_closure_iff.mp ha_cl δ hδ
  have hgb : dist (g b) (g a) < ρ - dist y (g a) := hδ_prop hb_pos (by rwa [dist_comm])
  have hy_ball : y ∈ Metric.ball (g b) ρ := by
    rw [Metric.mem_ball]
    have htri : dist y (g b) ≤ dist y (g a) + dist (g a) (g b) := dist_triangle y (g a) (g b)
    rw [dist_comm (g a) (g b)] at htri
    linarith
  exact hb_pos.2 hy_ball

private lemma exists_consistent_inner_ball {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hV : IsOpen V)
    {a₀ : EuclideanSpace ℝ (Fin n)} (ha₀V : a₀ ∈ V) (ha₀_fr : a₀ ∈ frontier Ω)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ a ∈ V ∩ frontier Ω, ∃ c : EuclideanSpace ℝ (Fin n),
      Metric.ball c ρ ⊆ Ω ∧ ‖a - c‖ = ρ)
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_cont : ContinuousOn ν (V ∩ frontier Ω))
    (hν_norm : ∀ x ∈ V ∩ frontier Ω, ‖ν x‖ = 1)
    (hν_bilat : ∀ x ∈ V ∩ frontier Ω,
      Metric.IsBilateralTangentSubspace (frontier Ω) x (ℝ ∙ ν x)ᗮ)
    (hν_cone : ∀ x ∈ V ∩ frontier Ω, Metric.federerNormalCone (frontier Ω) x =
      ((ℝ ∙ ν x : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (a₁ : EuclideanSpace ℝ (Fin n))
      (ν₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ : ℝ),
      a₁ ∈ frontier Ω ∧ 0 < δ₁ ∧
        ContinuousOn ν₁ (Metric.ball a₁ δ₁ ∩ frontier Ω) ∧
        (∀ x ∈ Metric.ball a₁ δ₁ ∩ frontier Ω, ‖ν₁ x‖ = 1) ∧
        Metric.IsBilateralTangentSubspace (frontier Ω) a₁ (ℝ ∙ ν₁ a₁)ᗮ ∧
        (∀ x ∈ Metric.ball a₁ δ₁ ∩ frontier Ω, Metric.federerNormalCone (frontier Ω) x =
          ((ℝ ∙ ν₁ x : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ x ∈ Metric.ball a₁ δ₁ ∩ frontier Ω, Metric.ball (x + ρ • ν₁ x) ρ ⊆ Ω) := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := V ∩ frontier Ω
  set S_pos : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ S | Metric.ball (z + ρ • ν z) ρ ⊆ Ω}
  have hdichot : ∀ a ∈ S,
      Metric.ball (a + ρ • ν a) ρ ⊆ Ω ∨ Metric.ball (a - ρ • ν a) ρ ⊆ Ω := by
    intro a haS
    obtain ⟨c, hc_sub, hc_dist⟩ := hball a haS
    rcases center_eq_add_or_sub_of_ball_subset hΩ hρ haS.2 (hν_norm a haS)
      (hν_cone a haS) hc_sub hc_dist with rfl | rfl
    · exact Or.inl hc_sub
    · exact Or.inr hc_sub
  by_cases hall : ∀ a ∈ S, a ∈ S_pos
  · obtain ⟨δ₁, hδ₁, hball_V⟩ := Metric.isOpen_iff.mp hV a₀ ha₀V
    have hsub_S : Metric.ball a₀ δ₁ ∩ frontier Ω ⊆ S :=
      fun x hx ↦ ⟨hball_V hx.1, hx.2⟩
    exact ⟨a₀, ν, δ₁, ha₀_fr, hδ₁, hν_cont.mono hsub_S, fun x hx ↦ hν_norm x (hsub_S hx),
      hν_bilat a₀ ⟨ha₀V, ha₀_fr⟩, fun x hx ↦ hν_cone x (hsub_S hx),
      fun x hx ↦ (hall x (hsub_S hx)).2⟩
  · push Not at hall
    obtain ⟨a₁, ha₁S, ha₁_npos⟩ := hall
    have ha₁_ncl : a₁ ∉ closure S_pos := fun hcl ↦
      ha₁_npos ⟨ha₁S, ball_add_subset_of_mem_closure hν_cont ha₁S hcl⟩
    have hopen_compl : IsOpen (V ∩ (closure S_pos)ᶜ) :=
      hV.inter isClosed_closure.isOpen_compl
    obtain ⟨δ₁, hδ₁, hball_compl⟩ :=
      Metric.isOpen_iff.mp hopen_compl a₁ ⟨ha₁S.1, ha₁_ncl⟩
    have hsub_S : Metric.ball a₁ δ₁ ∩ frontier Ω ⊆ S :=
      fun x hx ↦ ⟨(hball_compl hx.1).1, hx.2⟩
    refine ⟨a₁, fun x ↦ -ν x, δ₁, ha₁S.2, hδ₁, (hν_cont.mono hsub_S).neg,
      fun x hx ↦ by rw [norm_neg]; exact hν_norm x (hsub_S hx), ?_, ?_, ?_⟩
    · rw [span_singleton_neg_eq]
      exact hν_bilat a₁ ha₁S
    · intro x hx
      rw [span_singleton_neg_eq]
      exact hν_cone x (hsub_S hx)
    · intro x hx
      have hxS : x ∈ S := hsub_S hx
      have hx_ncl : x ∉ closure S_pos := (hball_compl hx.1).2
      have hx_npos : ¬ Metric.ball (x + ρ • ν x) ρ ⊆ Ω := fun hpos ↦
        hx_ncl (subset_closure ⟨hxS, hpos⟩)
      rcases hdichot x hxS with hpos | hneg
      · exact False.elim (hx_npos hpos)
      · simpa [smul_neg, sub_eq_add_neg] using hneg

private lemma exists_ball_abs_inner_le_of_isBilateralTangentSubspace {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {a ν : EuclideanSpace ℝ (Fin n)}
    (hbilat : Metric.IsBilateralTangentSubspace M a (ℝ ∙ ν)ᗮ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Metric.ball a δ ∩ M, |⟪p - a, ν⟫| ≤ ε * ‖p - a‖ := by
  by_contra! hnot
  have hseq : ∀ k : ℕ, ∃ p : EuclideanSpace ℝ (Fin n),
      p ∈ Metric.ball a (((k : ℝ) + 1)⁻¹) ∩ M ∧ ε * ‖p - a‖ < |⟪p - a, ν⟫| :=
    fun k ↦ hnot (((k : ℝ) + 1)⁻¹) (by positivity)
  choose p hp_mem hp_gt using hseq
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ p k - a
  have hd_pos : ∀ k : ℕ, 0 < ‖d k‖ := fun k ↦ by
    by_contra hle
    have hzero : d k = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    have hgt := hp_gt k
    change ε * ‖d k‖ < |⟪d k, ν⟫| at hgt
    rw [hzero, norm_zero, mul_zero, inner_zero_left, abs_zero] at hgt
    exact lt_irrefl 0 hgt
  let c : ℕ → ℝ≥0 := fun k ↦ ⟨‖d k‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ c k • d k
  have hu_ball : ∀ k : ℕ, u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖‖d k‖⁻¹ • d k‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hd_pos k).ne']
  obtain ⟨w, -, φ, hφ_mono, hu_tend⟩ := (isCompact_closedBall 0 1).tendsto_subseq hu_ball
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    have hk_lt : ‖d k‖ < ((k : ℝ) + 1)⁻¹ := by
      simpa [d, Metric.mem_ball, dist_eq_norm] using (hp_mem k).1
    have hk_le : ((k : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by gcongr)
    exact hk_lt.trans_le (hk_le.trans hN.le)
  have hw_tan : w ∈ tangentConeAt ℝ≥0 M a := by
    refine mem_tangentConeAt_of_seq atTop (c ∘ φ) (d ∘ φ) (hd_tend.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ ?_) hu_tend
    change a + (p (φ k) - a) ∈ M
    rw [add_sub_cancel]
    exact (hp_mem (φ k)).2
  rw [Metric.isBilateralTangentSubspace_iff.mp hbilat, SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_left] at hw_tan
  have hu_ge : ∀ k : ℕ, ε ≤ |⟪u (φ k), ν⟫| := fun k ↦ by
    change ε ≤ |⟪‖d (φ k)‖⁻¹ • d (φ k), ν⟫|
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr (hd_pos (φ k)))]
    have hgt : ε * ‖d (φ k)‖ < |⟪d (φ k), ν⟫| := hp_gt (φ k)
    exact (le_inv_mul_iff₀' (hd_pos (φ k))).mpr hgt.le
  have hcont_abs : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ |⟪z, ν⟫| :=
    continuous_abs.comp (continuous_id.inner continuous_const)
  have hlim_ge : ε ≤ |⟪w, ν⟫| :=
    ge_of_tendsto ((hcont_abs.tendsto w).comp hu_tend) (Eventually.of_forall hu_ge)
  rw [hw_tan, abs_zero] at hlim_ge
  linarith

private lemma chord_inner_le_norm_sq_of_ball_subset {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {p q νp : EuclideanSpace ℝ (Fin n)} (hνp : ‖νp‖ = 1)
    (hball : Metric.ball (p + ρ • νp) ρ ⊆ Ω) (hq_fr : q ∈ frontier Ω) :
    2 * ρ * ⟪νp, q - p⟫ ≤ ‖q - p‖ ^ 2 := by
  have hq_not_ball : q ∉ Metric.ball (p + ρ • νp) ρ := fun hq_in ↦
    notMem_frontier_of_mem_isOpen hΩ (hball hq_in) hq_fr
  have hge : ρ ≤ ‖(q - p) - ρ • νp‖ := by
    rw [Metric.mem_ball, dist_eq_norm, show q - (p + ρ • νp) = (q - p) - ρ • νp by abel]
      at hq_not_ball
    exact not_lt.mp hq_not_ball
  have hsq : ρ ^ 2 ≤ ‖(q - p) - ρ • νp‖ ^ 2 := by gcongr
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hνp, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_comm] at hsq
  linarith

/-- If $\Omega \subseteq \mathbb{R}^n$ is open, $\partial \Omega$ is locally a $C^1$-hypersurface,
and $\Omega$ satisfies `HasInnerUniformBallCondition` on a nonempty open subset
$W \subseteq \partial \Omega$, then there exists a nonempty open subset
$U \subseteq \Omega \cap \mathrm{Unp}(\partial \Omega)$. -/
theorem exists_isOpen_nonempty_subset_inter_exteriorUnpSet {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hbdry : IsLocalC1Hypersurface (frontier Ω)) {W : Set ↥(frontier Ω)}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hball : HasInnerUniformBallCondition Ω (Subtype.val '' W)) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∩ exteriorUnpSet (frontier Ω) := by
  obtain ⟨⟨a₀, ha₀_fr⟩, ha₀_W⟩ := hW_ne
  have hn : 1 ≤ n := hbdry.one_le_of_nonempty ⟨a₀, ha₀_fr⟩
  obtain ⟨V₀, hV₀_open, hV₀_pre⟩ := isOpen_induced_iff.mp hW_open
  have ha₀_V₀ : a₀ ∈ V₀ := by
    change (⟨a₀, ha₀_fr⟩ : ↥(frontier Ω)) ∈ Subtype.val ⁻¹' V₀
    rwa [hV₀_pre]
  obtain ⟨V_ν, ν₀, hV_ν_open, ha₀_V_ν, hν₀_cont, hν₀_norm, hν₀_bilat, hν₀_cone⟩ :=
    hbdry.exists_continuousOn_unitNormal ha₀_fr
  obtain ⟨ρ, hρ, hρ_ball⟩ := (hasInnerUniformBallCondition_iff_sphere hn).mp hball
  let V₁ : Set (EuclideanSpace ℝ (Fin n)) := V₀ ∩ V_ν
  have hV₁_sub_W : V₁ ∩ frontier Ω ⊆ Subtype.val '' W := by
    rintro x ⟨⟨hxV₀, -⟩, hx_fr⟩
    refine ⟨⟨x, hx_fr⟩, ?_, rfl⟩
    rw [← hV₀_pre]
    exact hxV₀
  have hV₁_sub_ν : V₁ ∩ frontier Ω ⊆ V_ν ∩ frontier Ω :=
    fun _ hx ↦ ⟨hx.1.2, hx.2⟩
  obtain ⟨a₁, ν, δ₁, ha₁_fr, hδ₁, hν_cont, hν_norm, hν_bilat, hν_cone, hν_ball⟩ :=
    exists_consistent_inner_ball hΩ (hV₀_open.inter hV_ν_open) ⟨ha₀_V₀, ha₀_V_ν⟩ ha₀_fr hρ
      (fun a ha ↦ hρ_ball a (hV₁_sub_W ha)) (hν₀_cont.mono hV₁_sub_ν)
      (fun x hx ↦ hν₀_norm x (hV₁_sub_ν hx)) (fun x hx ↦ hν₀_bilat x (hV₁_sub_ν hx))
      (fun x hx ↦ hν₀_cone x (hV₁_sub_ν hx))
  have ha₁_mem₁ : a₁ ∈ Metric.ball a₁ δ₁ ∩ frontier Ω := ⟨Metric.mem_ball_self hδ₁, ha₁_fr⟩
  obtain ⟨δ₂, hδ₂, hν_close⟩ :=
    Metric.continuousWithinAt_iff.mp (hν_cont a₁ ha₁_mem₁) (1 / 4) (by norm_num)
  obtain ⟨δ₃, hδ₃, htan_flat⟩ :=
    exists_ball_abs_inner_le_of_isBilateralTangentSubspace hν_bilat (ε := 1 / 4) (by norm_num)
  set δ₀ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hδ₀_le₁ : δ₀ ≤ δ₁ := min_le_left _ _
  have hδ₀_le₂ : δ₀ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_le₃ : δ₀ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  set t₀ : ℝ := min (ρ / 4) (δ₀ / 4)
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀_ρ : t₀ ≤ ρ / 4 := min_le_left _ _
  have ht₀_δ₀ : t₀ ≤ δ₀ / 4 := min_le_right _ _
  set η : ℝ := t₀ / 8
  have hη_def : η = t₀ / 8 := rfl
  have hη_pos : 0 < η := by positivity
  set x₀ : EuclideanSpace ℝ (Fin n) := a₁ + t₀ • ν a₁
  have hνa₁_norm : ‖ν a₁‖ = 1 := hν_norm a₁ ha₁_mem₁
  refine ⟨Metric.ball x₀ η, Metric.isOpen_ball, ⟨x₀, Metric.mem_ball_self hη_pos⟩, ?_⟩
  intro x hxU
  have hx_lt : ‖x - x₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hxU
  have hxΩ : x ∈ Ω := by
    refine hν_ball a₁ ha₁_mem₁ ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show x - (a₁ + ρ • ν a₁) = (x - x₀) - (ρ - t₀) • ν a₁ by
        dsimp [x₀]; rw [sub_smul]; abel]
    have hnorm_sub : ‖(ρ - t₀) • ν a₁‖ = ρ - t₀ := by
      rw [norm_smul, hνa₁_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    have htri := norm_sub_le (x - x₀) ((ρ - t₀) • ν a₁)
    linarith
  have hx_nfr : x ∉ frontier Ω := notMem_frontier_of_mem_isOpen hΩ hxΩ
  refine ⟨hxΩ, mem_exteriorUnpSet_iff.mpr ⟨hx_nfr, ?_⟩⟩
  have hfr_ne : (frontier Ω).Nonempty := ⟨a₁, ha₁_fr⟩
  obtain ⟨p₀, hp₀⟩ := Metric.metricProjSet_nonempty hfr_ne isClosed_frontier x
  set s : ℝ := Metric.infDist x (frontier Ω)
  have hs_pos : 0 < s := (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp hx_nfr
  have hxa₁_lt : ‖x - a₁‖ < t₀ + η := by
    rw [show x - a₁ = (x - x₀) + t₀ • ν a₁ by dsimp [x₀]; abel]
    have htri := norm_add_le (x - x₀) (t₀ • ν a₁)
    rw [norm_smul, hνa₁_norm, mul_one, Real.norm_of_nonneg ht₀_pos.le] at htri
    linarith
  have hs_lt : s < t₀ + η := by
    have hle : s ≤ dist x a₁ := Metric.infDist_le_dist_of_mem ha₁_fr
    rw [dist_eq_norm] at hle
    exact hle.trans_lt hxa₁_lt
  have hs_lt_ρ : s < ρ := by linarith
  have hproj_prop : ∀ p ∈ Metric.metricProjSet (frontier Ω) x,
      p ∈ Metric.ball a₁ δ₁ ∩ frontier Ω ∧ x - p = s • ν p := by
    intro p hp
    obtain ⟨hp_fr, hxp_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp
    have hxp_norm : ‖x - p‖ = s := by rwa [← dist_eq_norm]
    have hpa₁_lt_t₀ : ‖p - a₁‖ < 2 * (t₀ + η) := by
      rw [show p - a₁ = (x - a₁) - (x - p) by abel]
      have htri := norm_sub_le (x - a₁) (x - p)
      linarith
    have hpa₁_lt_δ₀ : ‖p - a₁‖ < δ₀ := by linarith
    have hp_ball₁ : p ∈ Metric.ball a₁ δ₁ ∩ frontier Ω :=
      ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hpa₁_lt_δ₀.trans_le hδ₀_le₁), hp_fr⟩
    have hp_cone : x - p ∈ Metric.federerNormalCone (frontier Ω) p :=
      Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hp
    rw [hν_cone p hp_ball₁, SetLike.mem_coe, Submodule.mem_span_singleton] at hp_cone
    obtain ⟨c, hc⟩ := hp_cone
    have hνp_norm : ‖ν p‖ = 1 := hν_norm p hp_ball₁
    have hc_abs : |c| = s := by
      have h1 : ‖c • ν p‖ = ‖x - p‖ := congrArg norm hc
      rw [norm_smul, Real.norm_eq_abs, hνp_norm, mul_one, hxp_norm] at h1
      exact h1
    have hxp_inner_pos : 0 < ⟪x - p, ν a₁⟫ := by
      have hdecomp : ⟪x - p, ν a₁⟫ = ⟪x - x₀, ν a₁⟫ + t₀ - ⟪p - a₁, ν a₁⟫ := by
        rw [show x - p = (x - x₀) + t₀ • ν a₁ - (p - a₁) by dsimp [x₀]; abel,
          inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hνa₁_norm, one_pow, mul_one]
      have hxx₀_abs : |⟪x - x₀, ν a₁⟫| < η := by
        have hcs := abs_real_inner_le_norm (x - x₀) (ν a₁)
        rw [hνa₁_norm, mul_one] at hcs
        exact hcs.trans_lt hx_lt
      have hp_ball₃ : p ∈ Metric.ball a₁ δ₃ ∩ frontier Ω :=
        ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hpa₁_lt_δ₀.trans_le hδ₀_le₃), hp_fr⟩
      have hpa₁_abs : |⟪p - a₁, ν a₁⟫| ≤ (1 / 4) * ‖p - a₁‖ := htan_flat p hp_ball₃
      linarith [le_abs_self ⟪x - x₀, ν a₁⟫, neg_abs_le ⟪x - x₀, ν a₁⟫,
        le_abs_self ⟪p - a₁, ν a₁⟫]
    have hνp_inner_pos : 0 < ⟪ν p, ν a₁⟫ := by
      have hνp_diff : ‖ν p - ν a₁‖ < 1 / 4 := by
        have h := hν_close hp_ball₁ (by rw [dist_eq_norm]; exact hpa₁_lt_δ₀.trans_le hδ₀_le₂)
        rwa [dist_eq_norm] at h
      have hcs : |⟪ν p - ν a₁, ν a₁⟫| < 1 / 4 := by
        have h1 := abs_real_inner_le_norm (ν p - ν a₁) (ν a₁)
        rw [hνa₁_norm, mul_one] at h1
        exact h1.trans_lt hνp_diff
      have hdecomp : ⟪ν p, ν a₁⟫ = 1 + ⟪ν p - ν a₁, ν a₁⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hνa₁_norm, one_pow]
        ring
      linarith [neg_abs_le ⟪ν p - ν a₁, ν a₁⟫]
    have hc_pos : 0 < c := by
      rw [← hc, real_inner_smul_left] at hxp_inner_pos
      exact pos_of_mul_pos_left hxp_inner_pos hνp_inner_pos.le
    have hcs : c = s := by
      rcases abs_eq hs_pos.le |>.mp hc_abs with hcs_eq | hcs_eq
      · exact hcs_eq
      · linarith
    exact ⟨hp_ball₁, by rw [← hc, hcs]⟩
  refine ⟨p₀, hp₀, fun q hq ↦ ?_⟩
  obtain ⟨hp₀_ball₁, hxp₀⟩ := hproj_prop p₀ hp₀
  obtain ⟨hq_ball₁, hxq⟩ := hproj_prop q hq
  have hineq₁ : 2 * ρ * ⟪ν p₀, q - p₀⟫ ≤ ‖q - p₀‖ ^ 2 :=
    chord_inner_le_norm_sq_of_ball_subset hΩ hρ.le (hν_norm p₀ hp₀_ball₁)
      (hν_ball p₀ hp₀_ball₁) hq_ball₁.2
  have hineq₂ : 2 * ρ * ⟪ν q, p₀ - q⟫ ≤ ‖q - p₀‖ ^ 2 := by
    rw [norm_sub_rev]
    exact chord_inner_le_norm_sq_of_ball_subset hΩ hρ.le (hν_norm q hq_ball₁)
      (hν_ball q hq_ball₁) hp₀_ball₁.2
  have hmul₁ : 2 * ρ * ⟪x - p₀, q - p₀⟫ ≤ s * ‖q - p₀‖ ^ 2 := by
    rw [hxp₀, real_inner_smul_left]
    nlinarith
  have hmul₂ : 2 * ρ * ⟪x - q, p₀ - q⟫ ≤ s * ‖q - p₀‖ ^ 2 := by
    rw [hxq, real_inner_smul_left]
    nlinarith
  have hsum_inner : ⟪x - p₀, q - p₀⟫ + ⟪x - q, p₀ - q⟫ = ‖q - p₀‖ ^ 2 := by
    rw [show p₀ - q = -(q - p₀) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
      show (x - p₀) - (x - q) = q - p₀ by abel, real_inner_self_eq_norm_sq]
  have hsq_zero : ‖q - p₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q - p₀‖]
  have hnorm_zero : ‖q - p₀‖ = 0 := sq_eq_zero_iff.mp hsq_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

end ForwardDirection

/-! ### Converse direction: metric projection pair restriction and invariance of domain -/

section ConverseDirection

/-- For $0 < r$ and $x \in U \cap S_r$, if $\nu$ is a unit vector spanning the Federer normal cone
$N(U \cap S_r, x) = \mathbb{R}\nu$, then every nearest boundary point
$a \in \Pi_{\partial \Omega}(x)$ equals either $x + r \nu$ or $x - r \nu$. -/
theorem metricProjSet_frontier_subset_pair_of_mem_interiorParallelSet {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 0 < r)
    {x ν : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U ∩ interiorParallelSet Ω r)
    (hν : ‖ν‖ = 1)
    (hcone : Metric.federerNormalCone (U ∩ interiorParallelSet Ω r) x =
      ((ℝ ∙ ν : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)))) :
    Metric.metricProjSet (frontier Ω) x ⊆ {x + r • ν, x - r • ν} := by
  intro a ha
  obtain ⟨ha_fr, hxa_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp ha
  have hx_inf : Metric.infDist x (frontier Ω) = r :=
    (mem_interiorParallelSet_iff.mp hx.2).2
  have hxa_norm : ‖x - a‖ = r := by rw [← dist_eq_norm, hxa_dist, hx_inf]
  set η : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - a)
  have hxa_eq : x - a = r • η := by
    dsimp [η]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hη_norm : ‖η‖ = 1 := by
    dsimp [η]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hxa_norm, inv_mul_cancel₀ hr.ne']
  set z : EuclideanSpace ℝ (Fin n) := x - (r / 2) • η
  have hzx_dist : dist z x = r / 2 := by
    rw [dist_eq_norm, show z - x = -((r / 2) • η) by dsimp [z]; abel, norm_neg, norm_smul,
      hη_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hza_dist : dist z a = r / 2 := by
    rw [dist_eq_norm, show z - a = (x - a) - (r / 2) • η by dsimp [z]; abel, hxa_eq,
      ← sub_smul, show r - r / 2 = r / 2 by ring, norm_smul, hη_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hx_proj : x ∈ Metric.metricProjSet (U ∩ interiorParallelSet Ω r) z := by
    refine Metric.mem_metricProjSet_iff.mpr ⟨hx, fun y hy ↦ ?_⟩
    have hy_inf : Metric.infDist y (frontier Ω) = r :=
      (mem_interiorParallelSet_iff.mp hy.2).2
    have hya_ge : r ≤ dist y a := by
      rw [← hy_inf]
      exact Metric.infDist_le_dist_of_mem ha_fr
    have htri : dist y a ≤ dist z y + dist z a := by
      rw [dist_comm z y]
      exact dist_triangle y z a
    rw [hzx_dist]
    linarith
  have hmem_cone : z - x ∈ Metric.federerNormalCone (U ∩ interiorParallelSet Ω r) x :=
    Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hx_proj
  rw [hcone, SetLike.mem_coe, Submodule.mem_span_singleton] at hmem_cone
  obtain ⟨t, ht⟩ := hmem_cone
  have hzx_eq : z - x = -(r / 2) • η := by
    dsimp [z]
    rw [neg_smul]
    abel
  rw [hzx_eq] at ht
  have hη_eq : η = (-(2 / r) * t) • ν := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ (-(2 / r)) • v) ht
    rw [smul_smul, smul_smul, show -(2 / r) * -(r / 2) = (1 : ℝ) by field_simp [hr.ne'],
      one_smul] at h1
    exact h1.symm
  set c : ℝ := -(2 / r) * t
  have hc_abs : |c| = 1 := by
    have h1 : ‖η‖ = ‖c • ν‖ := congrArg norm hη_eq
    rw [hη_norm, norm_smul, Real.norm_eq_abs, hν, mul_one] at h1
    exact h1.symm
  rcases abs_eq zero_le_one |>.mp hc_abs with hc1 | hc_neg1
  · right
    rw [hc1, one_smul] at hη_eq
    rw [hη_eq] at hxa_eq
    calc
      a = x - (x - a) := by abel
      _ = x - r • ν := by rw [hxa_eq]
  · left
    rw [hc_neg1, neg_one_smul] at hη_eq
    rw [hη_eq, smul_neg] at hxa_eq
    calc
      a = x - (x - a) := by abel
      _ = x + r • ν := by rw [hxa_eq, sub_neg_eq_add]

private lemma ball_subset_of_mem_interiorParallelSet {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interiorParallelSet Ω r) :
    Metric.ball x r ⊆ Ω := by
  obtain ⟨hxΩ, hx_inf⟩ := mem_interiorParallelSet_iff.mp hx
  refine (convex_ball x r).isPreconnected.subset_of_closure_inter_subset hΩ
    ⟨x, Metric.mem_ball_self hr, hxΩ⟩ ?_
  rintro y ⟨hy_cl, hy_ball⟩
  rw [closure_eq_self_union_frontier] at hy_cl
  rcases hy_cl with hyΩ | hy_fr
  · exact hyΩ
  · exfalso
    have hge : r ≤ dist x y := by
      rw [← hx_inf]
      exact Metric.infDist_le_dist_of_mem hy_fr
    have hlt : dist x y < r := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hy_ball
    linarith

private lemma exists_local_boundary_selection {n : ℕ}
    {Ω U₁ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hU₁ : IsOpen U₁)
    (hU₁_sub : U₁ ⊆ Ω) (hfr_ne : (frontier Ω).Nonempty) {r : ℝ} (hr : 0 < r)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ U₁ ∩ interiorParallelSet Ω r)
    {ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν₀_cont : ContinuousOn ν₀ (U₁ ∩ interiorParallelSet Ω r))
    (hν₀_norm : ∀ x ∈ U₁ ∩ interiorParallelSet Ω r, ‖ν₀ x‖ = 1)
    (hν₀_cone : ∀ x ∈ U₁ ∩ interiorParallelSet Ω r,
      Metric.federerNormalCone (U₁ ∩ interiorParallelSet Ω r) x =
        ((ℝ ∙ ν₀ x : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (V_D : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n))
      (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen V_D ∧ V_D ⊆ U₁ ∧ z ∈ V_D ∩ interiorParallelSet Ω r ∧
        ContinuousOn ν (V_D ∩ interiorParallelSet Ω r) ∧
        (∀ x ∈ V_D ∩ interiorParallelSet Ω r, ‖ν x‖ = 1) ∧
        (∀ x ∈ V_D ∩ interiorParallelSet Ω r,
          x + r • ν x ∈ Metric.metricProjSet (frontier Ω) x) := by
  set M₁ : Set (EuclideanSpace ℝ (Fin n)) := U₁ ∩ interiorParallelSet Ω r
  by_cases hext : ∃ x₀ ∈ M₁, x₀ ∈ exteriorUnpSet (frontier Ω)
  · obtain ⟨x₀, hx₀M₁, hx₀_ext⟩ := hext
    have hx₀_sing : Metric.metricProjSet (frontier Ω) x₀ =
        {Metric.nearestPointProj (frontier Ω) x₀} :=
      metricProjSet_eq_singleton_nearestPointProj_of_mem_exteriorUnpSet hx₀_ext
    set q₀ : EuclideanSpace ℝ (Fin n) := Metric.nearestPointProj (frontier Ω) x₀
    have hq₀_pair : q₀ ∈ ({x₀ + r • ν₀ x₀, x₀ - r • ν₀ x₀} : Set (EuclideanSpace ℝ (Fin n))) :=
      metricProjSet_frontier_subset_pair_of_mem_interiorParallelSet hr hx₀M₁
        (hν₀_norm x₀ hx₀M₁) (hν₀_cone x₀ hx₀M₁)
        (nearestPointProj_mem_metricProjSet_of_mem_exteriorUnpSet hx₀_ext)
    let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      if q₀ = x₀ + r • ν₀ x₀ then ν₀ else fun x ↦ -ν₀ x
    have hν_cont : ContinuousOn ν M₁ := by
      dsimp [ν]
      split_ifs
      · exact hν₀_cont
      · exact hν₀_cont.neg
    have hν_norm : ∀ x ∈ M₁, ‖ν x‖ = 1 := fun x hx ↦ by
      dsimp [ν]
      split_ifs
      · exact hν₀_norm x hx
      · rw [norm_neg]
        exact hν₀_norm x hx
    have hν_cone : ∀ x ∈ M₁, Metric.federerNormalCone M₁ x =
        ((ℝ ∙ ν x : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦ by
      dsimp [ν]
      split_ifs
      · exact hν₀_cone x hx
      · rw [span_singleton_neg_eq]
        exact hν₀_cone x hx
    have hq₀_eq : q₀ = x₀ + r • ν x₀ := by
      dsimp [ν]
      split_ifs with hq
      · exact hq
      · rcases hq₀_pair with h1 | h2
        · exact False.elim (hq h1)
        · rw [smul_neg, ← sub_eq_add_neg]
          exact h2
    obtain ⟨δ_w, hδ_w, hweak⟩ :=
      (isWeaklyContinuousAt_metricProjSet isClosed_frontier hfr_ne
        x₀).exists_delta_subset_add_ball (ε := r / 2) (by positivity)
    have hg_cont : ContinuousOn (fun x ↦ x - r • ν x) M₁ :=
      continuousOn_id.sub (hν_cont.const_smul r)
    obtain ⟨δ_c, hδ_c, hclose⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀M₁) (r / 2) (by positivity)
    obtain ⟨δ_U, hδ_U, hball_U₁⟩ := Metric.isOpen_iff.mp hU₁ x₀ hx₀M₁.1
    set δ : ℝ := min δ_U (min δ_w δ_c)
    have hδ_pos : 0 < δ := lt_min hδ_U (lt_min hδ_w hδ_c)
    have hball_sub_U₁ : Metric.ball x₀ δ ⊆ U₁ :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball_U₁
    have hsub_M₁ : Metric.ball x₀ δ ∩ interiorParallelSet Ω r ⊆ M₁ :=
      fun x hx ↦ ⟨hball_sub_U₁ hx.1, hx.2⟩
    refine ⟨Metric.ball x₀ δ, x₀, ν, Metric.isOpen_ball, hball_sub_U₁,
      ⟨Metric.mem_ball_self hδ_pos, hx₀M₁.2⟩, hν_cont.mono hsub_M₁,
      fun x hx ↦ hν_norm x (hsub_M₁ hx), ?_⟩
    intro x hx
    have hxM₁ : x ∈ M₁ := hsub_M₁ hx
    have hx_dist : dist x x₀ < δ := Metric.mem_ball.mp hx.1
    have hx_w : ‖x - x₀‖ < δ_w := by
      rw [← dist_eq_norm]
      exact hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx_c : dist x x₀ < δ_c :=
      hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨a, ha⟩ := Metric.metricProjSet_nonempty hfr_ne isClosed_frontier x
    have ha_pair := metricProjSet_frontier_subset_pair_of_mem_interiorParallelSet hr hxM₁
      (hν_norm x hxM₁) (hν_cone x hxM₁) ha
    rcases ha_pair with rfl | rfl
    · exact ha
    · exfalso
      have hmem_add := hweak x hx_w ha
      rw [hx₀_sing, hq₀_eq] at hmem_add
      obtain ⟨p, hp_sing, w, hw_ball, hpw⟩ := Set.mem_add.mp hmem_add
      rw [Set.mem_singleton_iff] at hp_sing
      subst hp_sing
      have hw_norm : ‖(x - r • ν x) - (x₀ + r • ν x₀)‖ < r / 2 := by
        rw [show (x - r • ν x) - (x₀ + r • ν x₀) = w by
          calc
            (x - r • ν x) - (x₀ + r • ν x₀) = ((x₀ + r • ν x₀) + w) - (x₀ + r • ν x₀) := by
              rw [hpw]
            _ = w := add_sub_cancel_left _ _]
        simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      have hc_norm : ‖(x - r • ν x) - (x₀ - r • ν x₀)‖ < r / 2 := by
        rw [← dist_eq_norm]
        exact hclose hxM₁ hx_c
      have h2r : ‖(x₀ + r • ν x₀) - (x₀ - r • ν x₀)‖ = 2 * r := by
        rw [show (x₀ + r • ν x₀) - (x₀ - r • ν x₀) = (2 * r) • ν x₀ by
          rw [two_mul, add_smul]; abel, norm_smul, hν_norm x₀ hx₀M₁, mul_one,
          Real.norm_of_nonneg (by positivity)]
      have htri : ‖(x₀ + r • ν x₀) - (x₀ - r • ν x₀)‖ ≤
          ‖(x - r • ν x) - (x₀ + r • ν x₀)‖ + ‖(x - r • ν x) - (x₀ - r • ν x₀)‖ := by
        rw [norm_sub_rev (x - r • ν x) (x₀ + r • ν x₀)]
        exact norm_sub_le_norm_sub_add_norm_sub (x₀ + r • ν x₀) (x - r • ν x) (x₀ - r • ν x₀)
      linarith
  · push Not at hext
    refine ⟨U₁, p₀, ν₀, hU₁, Subset.rfl, hp₀, hν₀_cont, hν₀_norm, ?_⟩
    intro x hx
    have hxΩ : x ∈ Ω := hU₁_sub hx.1
    have hx_nfr : x ∉ frontier Ω := notMem_frontier_of_mem_isOpen hΩ hxΩ
    obtain ⟨a₁, ha₁⟩ := Metric.metricProjSet_nonempty hfr_ne isClosed_frontier x
    have hnot_uniq : ¬ ∃! a, a ∈ Metric.metricProjSet (frontier Ω) x := fun huniq ↦
      hext x hx (mem_exteriorUnpSet_iff.mpr ⟨hx_nfr, huniq⟩)
    have hex_ne : ∃ a₂ ∈ Metric.metricProjSet (frontier Ω) x, a₂ ≠ a₁ := by
      by_contra! hall_eq
      exact hnot_uniq ⟨a₁, ha₁, hall_eq⟩
    obtain ⟨a₂, ha₂, ha₂_ne⟩ := hex_ne
    have hsub := metricProjSet_frontier_subset_pair_of_mem_interiorParallelSet hr hx
      (hν₀_norm x hx) (hν₀_cone x hx)
    rcases hsub ha₁ with h1 | h1 <;> rcases hsub ha₂ with h2 | h2
    · exact False.elim (ha₂_ne (h2.trans h1.symm))
    · exact h1 ▸ ha₁
    · exact h2 ▸ ha₂
    · exact False.elim (ha₂_ne (h2.trans h1.symm))

private lemma injOn_add_smul_of_mem_metricProjSet {n : ℕ}
    {Ω E_set : Set (EuclideanSpace ℝ (Fin n))} (hbdry : IsLocalC1Hypersurface (frontier Ω))
    {r s : ℝ} (hr : 0 < r) (hs_lt_r : s < r) {z : EuclideanSpace ℝ (Fin n)}
    (hE_ball : ∀ x ∈ E_set, x ∈ Metric.ball z s)
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_norm : ∀ x ∈ E_set, ‖ν x‖ = 1)
    (hν_proj : ∀ x ∈ E_set, x + r • ν x ∈ Metric.metricProjSet (frontier Ω) x) :
    Set.InjOn (fun x ↦ x + r • ν x) E_set := by
  intro x hxE y hyE hxy
  have hxy_val : x + r • ν x = y + r • ν y := hxy
  let q : EuclideanSpace ℝ (Fin n) := x + r • ν x
  have hq_proj_x : q ∈ Metric.metricProjSet (frontier Ω) x := hν_proj x hxE
  have hq_proj_y : q ∈ Metric.metricProjSet (frontier Ω) y := by
    change x + r • ν x ∈ Metric.metricProjSet (frontier Ω) y
    rw [hxy_val]
    exact hν_proj y hyE
  have hq_fr : q ∈ frontier Ω := Metric.metricProjSet_subset (frontier Ω) x hq_proj_x
  obtain ⟨u, hu_norm, -, hu_cone⟩ := hbdry.exists_unit_federerNormalCone hq_fr
  have hxq_cone : x - q ∈ Metric.federerNormalCone (frontier Ω) q :=
    Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hq_proj_x
  have hyq_cone : y - q ∈ Metric.federerNormalCone (frontier Ω) q :=
    Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hq_proj_y
  rw [hu_cone, SetLike.mem_coe, Submodule.mem_span_singleton] at hxq_cone hyq_cone
  obtain ⟨cx, hcx⟩ := hxq_cone
  obtain ⟨cy, hcy⟩ := hyq_cone
  have hxq_norm : ‖x - q‖ = r := by
    dsimp [q]
    rw [sub_add_cancel_left, norm_neg, norm_smul, hν_norm x hxE, mul_one,
      Real.norm_of_nonneg hr.le]
  have hyq_norm : ‖y - q‖ = r := by
    change ‖y - (x + r • ν x)‖ = r
    rw [hxy_val, sub_add_cancel_left, norm_neg, norm_smul, hν_norm y hyE, mul_one,
      Real.norm_of_nonneg hr.le]
  have hcx_abs : |cx| = r := by
    have h1 : ‖cx • u‖ = ‖x - q‖ := congrArg norm hcx
    rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, hxq_norm] at h1
    exact h1
  have hcy_abs : |cy| = r := by
    have h1 : ‖cy • u‖ = ‖y - q‖ := congrArg norm hcy
    rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, hyq_norm] at h1
    exact h1
  have hxy_lt : ‖x - y‖ < 2 * s := by
    rw [← dist_eq_norm]
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    have hxz : dist x z < s := Metric.mem_ball.mp (hE_ball x hxE)
    have hyz : dist z y < s := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hE_ball y hyE)
    linarith
  have hsame : cx = cy := by
    rcases abs_eq hr.le |>.mp hcx_abs with hcx_eq | hcx_eq <;>
      rcases abs_eq hr.le |>.mp hcy_abs with hcy_eq | hcy_eq
    · rw [hcx_eq, hcy_eq]
    · exfalso
      have hdiff : x - y = (2 * r) • u := by
        calc
          x - y = (x - q) - (y - q) := by abel
          _ = cx • u - cy • u := by rw [← hcx, ← hcy]
          _ = r • u - (-r) • u := by rw [hcx_eq, hcy_eq]
          _ = (2 * r) • u := by rw [neg_smul, two_mul, add_smul]; abel
      have hnorm2r : ‖x - y‖ = 2 * r := by
        rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    · exfalso
      have hdiff : x - y = -((2 * r) • u) := by
        calc
          x - y = (x - q) - (y - q) := by abel
          _ = cx • u - cy • u := by rw [← hcx, ← hcy]
          _ = (-r) • u - r • u := by rw [hcx_eq, hcy_eq]
          _ = -((2 * r) • u) := by rw [neg_smul, two_mul, add_smul]; abel
      have hnorm2r : ‖x - y‖ = 2 * r := by
        rw [hdiff, norm_neg, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [hcx_eq, hcy_eq]
  have hsub_eq : x - q = y - q := by rw [← hcx, ← hcy, hsame]
  exact sub_left_inj.mp hsub_eq

private lemma exists_isOpen_range_of_injOn {n : ℕ}
    {M₁ M₂ B : Set (EuclideanSpace ℝ (Fin n))}
    (hM₁ : IsLocalC1Hypersurface M₁) (hM₂ : IsLocalC1Hypersurface M₂)
    (hB_open : IsOpen B) {z : EuclideanSpace ℝ (Fin n)} (hzB : z ∈ B) (hzM₁ : z ∈ M₁)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ_cont : ContinuousOn ξ (B ∩ M₁))
    (hξ_maps : ∀ x ∈ B ∩ M₁, ξ x ∈ M₂)
    (hξ_inj : Set.InjOn ξ (B ∩ M₁)) :
    ∃ W : Set ↥M₂, IsOpen W ∧ W.Nonempty ∧ Subtype.val '' W ⊆ ξ '' (B ∩ M₁) := by
  let W₁ : Set ↥M₁ := Subtype.val ⁻¹' B
  have hW₁_open : IsOpen W₁ := hB_open.preimage continuous_subtype_val
  let g : ↥W₁ → ↥M₂ := fun w ↦ ⟨ξ w.1.1, hξ_maps w.1.1 ⟨w.2, w.1.2⟩⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact hξ_cont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun w ↦ ⟨w.2, w.1.2⟩
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ hgw
    have hval : ξ w₁.1.1 = ξ w₂.1.1 := congrArg Subtype.val hgw
    have heq : w₁.1.1 = w₂.1.1 := hξ_inj ⟨w₁.2, w₁.1.2⟩ ⟨w₂.2, w₂.1.2⟩ hval
    exact Subtype.ext (Subtype.ext heq)
  refine ⟨Set.range g, hM₁.isOpen_range_of_continuous_injective hM₂ hW₁_open hg_cont hg_inj,
    ⟨g ⟨⟨z, hzM₁⟩, hzB⟩, ⟨⟨z, hzM₁⟩, hzB⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨w.1.1, ⟨w.2, w.1.2⟩, rfl⟩

private theorem exists_open_hasInnerUniformBallCondition_of_isC1Hypersurface {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hbdry : IsLocalC1Hypersurface (frontier Ω)) {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_sub : U ⊆ Ω) (hU : IsOpen U)
    (hSr : IsC1Hypersurface (interiorParallelSet Ω r ∩ U)) :
    ∃ W : Set ↥(frontier Ω), IsOpen W ∧ W.Nonempty ∧
      HasInnerUniformBallCondition Ω (Subtype.val '' W) := by
  obtain ⟨p₀, hp₀_Sr, hp₀U⟩ := hSr.nonempty
  have hn : 1 ≤ n := hSr.one_le
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinf := (mem_interiorParallelSet_iff.mp hp₀_Sr).2
    rw [hemp, Metric.infDist_empty] at hinf
    exact hr.ne hinf
  have hM₀ : IsLocalC1Hypersurface (U ∩ interiorParallelSet Ω r) := by
    rw [inter_comm]
    exact hSr.isLocalC1Hypersurface
  obtain ⟨V₁, ν₀, hV₁, hp₀V₁, hν₀_cont, hν₀_norm, -, hν₀_cone⟩ :=
    hM₀.exists_continuousOn_unitNormal (p₀ := p₀) ⟨hp₀U, hp₀_Sr⟩
  have hU₁_open : IsOpen (U ∩ V₁) := hU.inter hV₁
  have hM₁_eq : (U ∩ V₁) ∩ interiorParallelSet Ω r = V₁ ∩ (U ∩ interiorParallelSet Ω r) := by
    ext x
    exact ⟨fun ⟨⟨hxU, hxV⟩, hxS⟩ ↦ ⟨hxV, hxU, hxS⟩,
      fun ⟨hxV, hxU, hxS⟩ ↦ ⟨⟨hxU, hxV⟩, hxS⟩⟩
  have hM₁_local : IsLocalC1Hypersurface ((U ∩ V₁) ∩ interiorParallelSet Ω r) := by
    rw [hM₁_eq]
    exact hM₀.inter_isOpen hV₁
  have hν₀_cont_M₁ : ContinuousOn ν₀ ((U ∩ V₁) ∩ interiorParallelSet Ω r) := by
    rwa [hM₁_eq]
  have hν₀_norm_M₁ : ∀ x ∈ (U ∩ V₁) ∩ interiorParallelSet Ω r, ‖ν₀ x‖ = 1 :=
    fun x hx ↦ hν₀_norm x ⟨hx.1.2, hx.1.1, hx.2⟩
  have hν₀_cone_M₁ : ∀ x ∈ (U ∩ V₁) ∩ interiorParallelSet Ω r,
      Metric.federerNormalCone ((U ∩ V₁) ∩ interiorParallelSet Ω r) x =
        ((ℝ ∙ ν₀ x : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    have htan : tangentConeAt ℝ≥0 ((U ∩ V₁) ∩ interiorParallelSet Ω r) x =
        tangentConeAt ℝ≥0 (U ∩ interiorParallelSet Ω r) x := by
      rw [hM₁_eq, inter_comm]
      exact tangentConeAt_inter_nhds (hV₁.mem_nhds hx.1.2)
    rw [Metric.federerNormalCone_def, htan, ← Metric.federerNormalCone_def]
    exact hν₀_cone x ⟨hx.1.2, hx.1.1, hx.2⟩
  obtain ⟨V_D, z, ν, hV_D_open, hV_D_sub, hz_D, hν_cont, hν_norm, hν_proj⟩ :=
    exists_local_boundary_selection hΩ hU₁_open (inter_subset_left.trans hU_sub) hfr_ne hr
      ⟨⟨hp₀U, hp₀V₁⟩, hp₀_Sr⟩ hν₀_cont_M₁ hν₀_norm_M₁ hν₀_cone_M₁
  obtain ⟨s₀, hs₀_pos, hball_V_D⟩ := Metric.isOpen_iff.mp hV_D_open z hz_D.1
  set s : ℝ := min s₀ (r / 2)
  have hs_pos : 0 < s := lt_min hs₀_pos (by positivity)
  have hs_lt_r : s < r := (min_le_right s₀ (r / 2)).trans_lt (by linarith)
  have hball_sub_V_D : Metric.ball z s ⊆ V_D :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_V_D
  have hE_sub_D : Metric.ball z s ∩ ((U ∩ V₁) ∩ interiorParallelSet Ω r) ⊆
      V_D ∩ interiorParallelSet Ω r :=
    fun x hx ↦ ⟨hball_sub_V_D hx.1, hx.2.2⟩
  have hξ_ball : HasInnerUniformBallCondition Ω
      ((fun x ↦ x + r • ν x) '' (Metric.ball z s ∩ ((U ∩ V₁) ∩ interiorParallelSet Ω r))) := by
    rw [hasInnerUniformBallCondition_iff_sphere hn]
    refine ⟨r, hr, ?_⟩
    rintro a ⟨x, hxE, rfl⟩
    have hxD := hE_sub_D hxE
    refine ⟨x, ball_subset_of_mem_interiorParallelSet hΩ hr hxD.2, ?_⟩
    rw [add_sub_cancel_left, norm_smul, hν_norm x hxD, mul_one, Real.norm_of_nonneg hr.le]
  have hξ_inj : Set.InjOn (fun x ↦ x + r • ν x)
      (Metric.ball z s ∩ ((U ∩ V₁) ∩ interiorParallelSet Ω r)) :=
    injOn_add_smul_of_mem_metricProjSet hbdry hr hs_lt_r inter_subset_left
      (fun x hx ↦ hν_norm x (hE_sub_D hx)) (fun x hx ↦ hν_proj x (hE_sub_D hx))
  have hξ_cont : ContinuousOn (fun x ↦ x + r • ν x)
      (Metric.ball z s ∩ ((U ∩ V₁) ∩ interiorParallelSet Ω r)) :=
    (continuousOn_id.add (hν_cont.const_smul r)).mono hE_sub_D
  obtain ⟨W, hW_open, hW_ne, hW_sub⟩ :=
    exists_isOpen_range_of_injOn hM₁_local hbdry Metric.isOpen_ball (Metric.mem_ball_self hs_pos)
      ⟨hV_D_sub hz_D.1, hz_D.2⟩ hξ_cont
      (fun x hx ↦ Metric.metricProjSet_subset (frontier Ω) x (hν_proj x (hE_sub_D hx))) hξ_inj
  exact ⟨W, hW_open, hW_ne, hξ_ball.mono_right hW_sub⟩

end ConverseDirection

/-! ### Main characterization theorems -/

section MainEquivalence

/-- For an open subset $\Omega \subseteq \mathbb{R}^n$ whose boundary $\partial \Omega$ is locally a
$C^1$-hypersurface, $\Omega$ satisfies `HasInnerUniformBallCondition` on a nonempty open subset of
$\partial \Omega$ if and only if there exist $r > 0$ and an open subset $U \subseteq \Omega$ such
that $S_r \cap U$ is a $C^1$-hypersurface. -/
theorem hasInnerUniformBallCondition_open_iff_of_isLocalC1Hypersurface {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hbdry : IsLocalC1Hypersurface (frontier Ω)) :
    (∃ W : Set ↥(frontier Ω), IsOpen W ∧ W.Nonempty ∧
      HasInnerUniformBallCondition Ω (Subtype.val '' W)) ↔
    (∃ r > 0, ∃ U ⊆ Ω, IsOpen U ∧ IsC1Hypersurface (interiorParallelSet Ω r ∩ U)) := by
  constructor
  · rintro ⟨W, hW_open, hW_ne, hball⟩
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have hfr_ne : (frontier Ω).Nonempty := ⟨w₀.1, w₀.2⟩
    obtain ⟨U, hU_open, ⟨x₀, hx₀U⟩, hU_sub⟩ :=
      exists_isOpen_nonempty_subset_inter_exteriorUnpSet hΩ hbdry hW_open ⟨w₀, hw₀⟩ hball
    have hU_Ω : U ⊆ Ω := fun x hx ↦ (hU_sub hx).1
    have hU_ext : U ⊆ exteriorUnpSet (frontier Ω) := fun x hx ↦ (hU_sub hx).2
    set r : ℝ := Metric.infDist x₀ (frontier Ω)
    have hx₀_nfr : x₀ ∉ frontier Ω :=
      notMem_of_mem_exteriorUnpSet (hU_ext hx₀U)
    have hr_pos : 0 < r :=
      (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp hx₀_nfr
    have hcd : ContDiffOn ℝ 1 (fun y ↦ Metric.infDist y (frontier Ω)) U :=
      contDiffOn_infDist_of_isOpen_subset_exteriorUnpSet isClosed_frontier hU_open hU_ext
    have hgrad : ∀ x ∈ U, ‖gradient (fun y ↦ Metric.infDist y (frontier Ω)) x‖ = 1 :=
      fun x hx ↦ norm_gradient_infDist_eq_one_of_mem_exteriorUnpSet
        isClosed_frontier hfr_ne (hU_ext hx)
    have hset_eq : interiorParallelSet Ω r ∩ U =
        U ∩ {x | Metric.infDist x (frontier Ω) = r} := by
      ext x
      simp only [mem_inter_iff, mem_interiorParallelSet_iff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hx_r⟩, hxU⟩ ↦ ⟨hxU, hx_r⟩, fun ⟨hxU, hx_r⟩ ↦ ⟨⟨hU_Ω hxU, hx_r⟩, hxU⟩⟩
    refine ⟨r, hr_pos, U, hU_Ω, hU_open, ?_⟩
    rw [hset_eq]
    exact isC1Hypersurface_inter_levelSet_of_contDiffOn_norm_gradient_eq_one hU_open hcd hgrad r
      ⟨x₀, hx₀U, rfl⟩
  · rintro ⟨r, hr, U, hU_sub, hU_open, hSr⟩
    exact exists_open_hasInnerUniformBallCondition_of_isC1Hypersurface hΩ hbdry hr hU_sub hU_open
      hSr

/-- For an open subset $\Omega \subseteq \mathbb{R}^n$ with $C^1$-boundary (`HasC1Boundary`),
$\Omega$ satisfies `HasInnerUniformBallCondition` on a nonempty open subset of $\partial \Omega$ if
and only if there exist $r > 0$ and an open subset $U \subseteq \Omega$ such that $S_r \cap U$ is a
$C^1$-hypersurface. -/
theorem hasInnerUniformBallCondition_open_iff_of_hasC1Boundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hbdry : HasC1Boundary Ω) :
    (∃ W : Set ↥(frontier Ω), IsOpen W ∧ W.Nonempty ∧
      HasInnerUniformBallCondition Ω (Subtype.val '' W)) ↔
    (∃ r > 0, ∃ U ⊆ Ω, IsOpen U ∧ IsC1Hypersurface (interiorParallelSet Ω r ∩ U)) :=
  hasInnerUniformBallCondition_open_iff_of_isLocalC1Hypersurface hΩ
    hbdry.isLocalC1Hypersurface_frontier

/-- For an open subset $\Omega \subseteq \mathbb{R}^n$ whose boundary $\partial \Omega$ is a
$C^1$-hypersurface (`IsC1Hypersurface`), $\Omega$ satisfies `HasInnerUniformBallCondition` on a
nonempty open subset of $\partial \Omega$ if and only if there exist $r > 0$ and an open subset
$U \subseteq \Omega$ such that $S_r \cap U$ is a $C^1$-hypersurface. -/
theorem hasInnerUniformBallCondition_open_iff_of_isC1Hypersurface {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hbdry : IsC1Hypersurface (frontier Ω)) :
    (∃ W : Set ↥(frontier Ω), IsOpen W ∧ W.Nonempty ∧
      HasInnerUniformBallCondition Ω (Subtype.val '' W)) ↔
    (∃ r > 0, ∃ U ⊆ Ω, IsOpen U ∧ IsC1Hypersurface (interiorParallelSet Ω r ∩ U)) :=
  hasInnerUniformBallCondition_open_iff_of_isLocalC1Hypersurface hΩ hbdry.isLocalC1Hypersurface

/-- Ambient-open neighborhood equivalence for an open subset $\Omega \subseteq \mathbb{R}^n$ with
locally $C^1$-hypersurface boundary: there exists an ambient open set $V \subseteq \mathbb{R}^n$
meeting $\partial \Omega$ such that $\Omega$ satisfies `HasInnerUniformBallCondition` on
$V \cap \partial \Omega$ if and only if some open slice $S_r \cap U$ ($r > 0$, $U \subseteq \Omega$
open) is a $C^1$-hypersurface. -/
theorem exists_isOpen_hasInnerUniformBallCondition_iff_of_isLocalC1Hypersurface {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hbdry : IsLocalC1Hypersurface (frontier Ω)) :
    (∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ (V ∩ frontier Ω).Nonempty ∧
        HasInnerUniformBallCondition Ω (V ∩ frontier Ω)) ↔
    (∃ r > 0, ∃ U ⊆ Ω, IsOpen U ∧ IsC1Hypersurface (interiorParallelSet Ω r ∩ U)) := by
  rw [← hasInnerUniformBallCondition_open_iff_of_isLocalC1Hypersurface hΩ hbdry]
  constructor
  · rintro ⟨V, hV_open, ⟨a, haV, ha_fr⟩, hball⟩
    let W : Set ↥(frontier Ω) := Subtype.val ⁻¹' V
    have himg : Subtype.val '' W = V ∩ frontier Ω := by
      ext x
      exact ⟨fun ⟨⟨_, hy_fr⟩, hy, rfl⟩ ↦ ⟨hy, hy_fr⟩,
        fun ⟨hxV, hx_fr⟩ ↦ ⟨⟨x, hx_fr⟩, hxV, rfl⟩⟩
    exact ⟨W, hV_open.preimage continuous_subtype_val, ⟨⟨a, ha_fr⟩, haV⟩, himg ▸ hball⟩
  · rintro ⟨W, hW_open, hW_ne, hball⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW_open
    have himg : Subtype.val '' (Subtype.val ⁻¹' V : Set ↥(frontier Ω)) = V ∩ frontier Ω := by
      ext x
      exact ⟨fun ⟨⟨_, hy_fr⟩, hy, rfl⟩ ↦ ⟨hy, hy_fr⟩,
        fun ⟨hxV, hx_fr⟩ ↦ ⟨⟨x, hx_fr⟩, hxV, rfl⟩⟩
    obtain ⟨⟨a, ha_fr⟩, haV⟩ := hW_ne
    exact ⟨V, hV_open, ⟨a, haV, ha_fr⟩, himg ▸ hball⟩

/-- Ambient-open neighborhood equivalence for an open subset $\Omega \subseteq \mathbb{R}^n$ with
$C^1$-boundary (`HasC1Boundary`): there exists an ambient open set $V \subseteq \mathbb{R}^n$
meeting $\partial \Omega$ such that $\Omega$ satisfies `HasInnerUniformBallCondition` on
$V \cap \partial \Omega$ if and only if some open slice $S_r \cap U$ ($r > 0$, $U \subseteq \Omega$
open) is a $C^1$-hypersurface. -/
theorem exists_ambient_isOpen_hasInnerUniformBallCondition_iff_of_hasC1Boundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hbdry : HasC1Boundary Ω) :
    (∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ (V ∩ frontier Ω).Nonempty ∧
        HasInnerUniformBallCondition Ω (V ∩ frontier Ω)) ↔
    (∃ r > 0, ∃ U ⊆ Ω, IsOpen U ∧ IsC1Hypersurface (interiorParallelSet Ω r ∩ U)) :=
  exists_isOpen_hasInnerUniformBallCondition_iff_of_isLocalC1Hypersurface hΩ
    hbdry.isLocalC1Hypersurface_frontier

end MainEquivalence

/-! ### Concrete planar unit-disk witness ($B(0, 1) \subseteq \mathbb{R}^2$) -/

section PlanarUnitDiskWitness

private lemma orthonormal_pair_fin_two {a : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ = 1) :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-a 1, a 0]
    ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 ∧ (∀ z : EuclideanSpace ℝ (Fin 2), ⟪u, z⟫ • u + ⟪a, z⟫ • a = z) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = ⟪u, z⟫ ^ 2 + ⟪a, z⟫ ^ 2) := by
  intro u
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have h1 : ‖a‖ ^ 2 = 1 := by rw [ha, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    exact h1
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hua : ⟪u, a⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨hu_norm, hua, fun z ↦ ?_, fun z ↦ ?_⟩
  · ext i
    fin_cases i
    · simp only [u, Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      linear_combination z 0 * ha_sq
    · simp only [u, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      linear_combination z 1 * ha_sq
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    linear_combination -(z 0 ^ 2 + z 1 ^ 2) * ha_sq

/-- Concrete positive witness: the open unit disk $B(0, 1) \subseteq \mathbb{R}^2$ has
$C^1$-boundary (`HasC1Boundary`). -/
theorem hasC1Boundary_ball_zero_one_fin_two :
    HasC1Boundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [hasC1Boundary_iff]
  intro a ha_fr
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
    dist_zero_right] at ha_fr
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-a 1, a 0]
  obtain ⟨hu_norm, hua, hbasis, hparseval⟩ := orthonormal_pair_fin_two ha_fr
  let τ_fun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ ⟪u, x⟫ • u + (√(1 - ⟪u, x⟫ ^ 2) - ⟪a, x⟫) • a
  have hτ_u : ∀ x, ⟪u, τ_fun x⟫ = ⟪u, x⟫ := fun x ↦ by
    dsimp [τ_fun]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, hua, mul_one, mul_zero, add_zero]
  have hτ_a : ∀ x, ⟪a, τ_fun x⟫ = √(1 - ⟪u, x⟫ ^ 2) - ⟪a, x⟫ := fun x ↦ by
    dsimp [τ_fun]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm u a, hua,
      real_inner_self_eq_norm_sq, ha_fr, one_pow, mul_zero, mul_one, zero_add]
  have hτ_inv : ∀ x, τ_fun (τ_fun x) = x := fun x ↦ by
    calc
      τ_fun (τ_fun x) = ⟪u, τ_fun x⟫ • u + (√(1 - ⟪u, τ_fun x⟫ ^ 2) - ⟪a, τ_fun x⟫) • a := rfl
      _ = ⟪u, x⟫ • u + ⟪a, x⟫ • a := by rw [hτ_u, hτ_a, sub_sub_cancel]
      _ = x := hbasis x
  have hτ_cont : Continuous τ_fun := by
    refine ((innerSL ℝ u).continuous.smul continuous_const).add ?_
    exact ((Real.continuous_sqrt.comp
      (continuous_const.sub ((innerSL ℝ u).continuous.pow 2))).sub
        (innerSL ℝ a).continuous).smul continuous_const
  let τ_homeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := τ_fun
      invFun := τ_fun
      left_inv := hτ_inv
      right_inv := hτ_inv
      continuous_toFun := hτ_cont
      continuous_invFun := hτ_cont }
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {x | |⟪u, x⟫| < 1}
  have hW_open : IsOpen W :=
    isOpen_lt (continuous_abs.comp (innerSL ℝ u).continuous) continuous_const
  have hτ_cd_W : ContDiffOn ℝ 1 τ_fun W := by
    intro x hxW
    have hpos : 0 < 1 - ⟪u, x⟫ ^ 2 := by
      have hlt : |⟪u, x⟫| < 1 := hxW
      have hsq : ⟪u, x⟫ ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ⟪u, x⟫]
      linarith
    have hu_cd : ContDiffAt ℝ 1 (innerSL ℝ u) x := (innerSL ℝ u).contDiff.contDiffAt
    have ha_cd : ContDiffAt ℝ 1 (innerSL ℝ a) x := (innerSL ℝ a).contDiff.contDiffAt
    have hrad_cd : ContDiffAt ℝ 1 (fun z ↦ √(1 - ⟪u, z⟫ ^ 2)) x :=
      (contDiffAt_const.sub (hu_cd.pow 2)).sqrt hpos.ne'
    exact ((hu_cd.smul contDiffAt_const).add
      ((hrad_cd.sub ha_cd).smul contDiffAt_const)).contDiffWithinAt
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | |⟪u, x⟫| < 1 ∧ 0 < ⟪a, x⟫}
  have hU_open : IsOpen U :=
    hW_open.inter (isOpen_lt continuous_const (innerSL ℝ a).continuous)
  have haU : a ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [hua, abs_zero]
      exact zero_lt_one
    · rw [real_inner_self_eq_norm_sq, ha_fr, one_pow]
      exact zero_lt_one
  let σ := τ_homeo.toOpenPartialHomeomorph.restrOpen U hU_open
  have hσ_src : σ.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter]
  have hU_sub_W : U ⊆ W := fun _ hx ↦ hx.1
  have himg_sub_W : σ '' U ⊆ W := by
    rintro _ ⟨x, hxU, rfl⟩
    change |⟪u, τ_fun x⟫| < 1
    rw [hτ_u]
    exact hxU.1
  refine ⟨U, a, σ, hU_open, haU, hσ_src, ha_fr, hτ_cd_W.mono hU_sub_W,
    hτ_cd_W.mono himg_sub_W, ?_, ?_⟩
  · ext y
    simp only [mem_image, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hxU, hx_norm⟩, rfl⟩
      refine ⟨⟨x, hxU, rfl⟩, ?_⟩
      change 0 < ⟪a, τ_fun x⟫
      rw [hτ_a, sub_pos]
      have h1 : ⟪u, x⟫ ^ 2 + ⟪a, x⟫ ^ 2 < 1 := by
        rw [← hparseval x]
        nlinarith [norm_nonneg x]
      have hpos : 0 ≤ 1 - ⟪u, x⟫ ^ 2 := by linarith [sq_nonneg ⟪a, x⟫]
      exact (Real.lt_sqrt hxU.2.le).mpr (by linarith)
    · rintro ⟨⟨x, hxU, rfl⟩, hy_pos⟩
      refine ⟨x, ⟨hxU, ?_⟩, rfl⟩
      change 0 < ⟪a, τ_fun x⟫ at hy_pos
      rw [hτ_a, sub_pos] at hy_pos
      have h1 : 0 ≤ 1 - ⟪u, x⟫ ^ 2 := by
        have hlt : |⟪u, x⟫| < 1 := hxU.1
        rw [← sq_abs]
        nlinarith [abs_nonneg ⟪u, x⟫]
      have hsq : ⟪a, x⟫ ^ 2 < 1 - ⟪u, x⟫ ^ 2 := by
        have hlt := (Real.lt_sqrt hxU.2.le).mp hy_pos
        exact hlt
      have hnorm_sq : ‖x‖ ^ 2 < 1 := by
        rw [hparseval x]
        linarith
      nlinarith [norm_nonneg x]
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    ext y
    simp only [mem_image, mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hxU, hx_norm⟩, rfl⟩
      refine ⟨⟨x, hxU, rfl⟩, ?_⟩
      change ⟪a, τ_fun x⟫ = 0
      rw [hτ_a, sub_eq_zero]
      have h1 : ⟪u, x⟫ ^ 2 + ⟪a, x⟫ ^ 2 = 1 := by
        rw [← hparseval x, hx_norm, one_pow]
      have h2 : 1 - ⟪u, x⟫ ^ 2 = ⟪a, x⟫ ^ 2 := by linarith
      rw [h2, Real.sqrt_sq hxU.2.le]
    · rintro ⟨⟨x, hxU, rfl⟩, hy_zero⟩
      refine ⟨x, ⟨hxU, ?_⟩, rfl⟩
      change ⟪a, τ_fun x⟫ = 0 at hy_zero
      rw [hτ_a, sub_eq_zero] at hy_zero
      have h1 : 0 ≤ 1 - ⟪u, x⟫ ^ 2 := by
        have hlt : |⟪u, x⟫| < 1 := hxU.1
        rw [← sq_abs]
        nlinarith [abs_nonneg ⟪u, x⟫]
      have hsq : ⟪a, x⟫ ^ 2 = 1 - ⟪u, x⟫ ^ 2 := by
        rw [← hy_zero, Real.sq_sqrt h1]
      have hnorm_sq : ‖x‖ ^ 2 = 1 := by
        rw [hparseval x]
        linarith
      nlinarith [norm_nonneg x]

/-- Concrete positive witness: the open unit disk $B(0, 1) \subseteq \mathbb{R}^2$ satisfies
`HasInnerUniformBallCondition` along its entire boundary $\partial B(0, 1)$. -/
theorem hasInnerUniformBallCondition_ball_zero_one_fin_two :
    HasInnerUniformBallCondition (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  rw [hasInnerUniformBallCondition_iff_sphere (by omega : 1 ≤ 2),
    frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
  refine ⟨1, zero_lt_one, fun a ha ↦ ⟨0, Subset.rfl, ?_⟩⟩
  simpa [Metric.mem_sphere, dist_zero_right] using ha

/-- Concrete positive witness: for $\Omega = B(0, 1) \subseteq \mathbb{R}^2$, the interior parallel
set $S_{1/2}$ at distance $1 / 2$ is a $C^1$-hypersurface. -/
theorem isC1Hypersurface_interiorParallelSet_ball_zero_one_half_fin_two :
    IsC1Hypersurface
      (interiorParallelSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2)) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  have hfr : frontier Ω = K := frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  have he₀_K : e₀ ∈ K := by simp [K, he₀_norm]
  have hKne : K.Nonempty := ⟨e₀, he₀_K⟩
  have hrad_mem_dist : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ‖x‖ < 1 →
      ‖x‖⁻¹ • x ∈ K ∧ dist x (‖x‖⁻¹ • x) = 1 - ‖x‖ := by
    intro x hx0 hx_lt
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hp_K : ‖x‖⁻¹ • x ∈ K := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hxp : dist x (‖x‖⁻¹ • x) = 1 - ‖x‖ := by
      rw [dist_eq_norm, show x - ‖x‖⁻¹ • x = -((1 - ‖x‖) • (‖x‖⁻¹ • x)) by
        rw [smul_smul, sub_mul, one_mul, mul_inv_cancel₀ hx_pos.ne', sub_smul, one_smul]; abel,
        norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne', mul_one]
    exact ⟨hp_K, hxp⟩
  have hinf_eq : ∀ x ∈ Ω, Metric.infDist x K = 1 - ‖x‖ := by
    intro x hxΩ
    have hx_lt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hxΩ
    refine le_antisymm ?_ ?_
    · by_cases hx0 : x = 0
      · subst hx0
        rw [norm_zero, sub_zero]
        exact (Metric.infDist_le_dist_of_mem he₀_K).trans_eq (by simp [dist_zero_left, he₀_norm])
      · obtain ⟨hp_K, hxp⟩ := hrad_mem_dist x hx0 hx_lt
        exact (Metric.infDist_le_dist_of_mem hp_K).trans_eq hxp
    · refine (Metric.le_infDist hKne).mpr fun q hq ↦ ?_
      have hq_norm : ‖q‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hq
      have htri : ‖q‖ ≤ ‖x‖ + ‖x - q‖ := by
        rw [norm_sub_rev]
        exact norm_le_insert' q x
      rw [hq_norm, ← dist_eq_norm] at htri
      linarith
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Ω \ {0}
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hU_ext : U ⊆ exteriorUnpSet K := by
    rintro x ⟨hxΩ, hx_ne0⟩
    have hx_lt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hxΩ
    have hx0 : x ≠ 0 := by simpa using hx_ne0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_nK : x ∉ K := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hx_lt.ne
    let p : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
    obtain ⟨hp_K, hxp_dist⟩ := hrad_mem_dist x hx0 hx_lt
    have hp_proj : p ∈ Metric.metricProjSet K x :=
      Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hp_K, hxp_dist.trans (hinf_eq x hxΩ).symm⟩
    refine mem_exteriorUnpSet_iff.mpr ⟨hx_nK, p, hp_proj, fun q hq ↦ ?_⟩
    obtain ⟨hq_K, hq_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq
    rw [hinf_eq x hxΩ, dist_eq_norm] at hq_dist
    have hq_norm : ‖q‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hq_K
    have hp_norm : ‖p‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hp_K
    have hxq_sq : ‖x - q‖ ^ 2 = (1 - ‖x‖) ^ 2 := by rw [hq_dist]
    rw [norm_sub_sq_real, hq_norm] at hxq_sq
    have hinner_xq : ⟪x, q⟫ = ‖x‖ := by linarith
    have hqp_sq : ‖q - p‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hq_norm, hp_norm]
      have hinner_qp : ⟪q, p⟫ = 1 := by
        dsimp [p]
        rw [real_inner_smul_right, real_inner_comm, hinner_xq, inv_mul_cancel₀ hx_pos.ne']
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hqp_sq))
  have hset_eq : interiorParallelSet Ω (1 / 2) = U ∩ {x | Metric.infDist x K = 1 / 2} := by
    ext x
    simp only [mem_interiorParallelSet_iff, hfr, U, mem_inter_iff, Set.mem_sdiff, mem_singleton_iff,
      mem_ofPred_eq]
    refine ⟨fun ⟨hxΩ, hx_inf⟩ ↦ ⟨⟨hxΩ, ?_⟩, hx_inf⟩, fun ⟨⟨hxΩ, _⟩, hx_inf⟩ ↦ ⟨hxΩ, hx_inf⟩⟩
    rintro rfl
    rw [hinf_eq 0 (Metric.mem_ball_self zero_lt_one), norm_zero, sub_zero] at hx_inf
    norm_num at hx_inf
  have hne : (U ∩ {x | Metric.infDist x K = 1 / 2}).Nonempty := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    have hx₀_norm : ‖x₀‖ = 1 / 2 := by
      dsimp [x₀]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    have hx₀_Ω : x₀ ∈ Ω := by
      rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
      norm_num
    have hx₀_ne0 : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    refine ⟨x₀, ⟨hx₀_Ω, hx₀_ne0⟩, ?_⟩
    rw [mem_ofPred_eq, hinf_eq x₀ hx₀_Ω, hx₀_norm]
    norm_num
  rw [hset_eq]
  exact isC1Hypersurface_inter_levelSet_of_contDiffOn_norm_gradient_eq_one hU_open
    (contDiffOn_infDist_of_isOpen_subset_exteriorUnpSet Metric.isClosed_sphere hU_open
      hU_ext)
    (fun x hx ↦ norm_gradient_infDist_eq_one_of_mem_exteriorUnpSet Metric.isClosed_sphere
      hKne (hU_ext hx))
    (1 / 2) hne

end PlanarUnitDiskWitness

end Papers.arxiv_2604_26764

end
