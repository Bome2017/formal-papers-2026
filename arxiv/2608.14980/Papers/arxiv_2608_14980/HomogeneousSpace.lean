module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.IsometricSMul
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.Sard.Meagre
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Group.SigmaCompact
import TauCeti.Topology.MetricSpace.Homogeneous

/-!
# Homogeneous Riemannian Spaces and Orbit-Map Distance Equivalence

Foundational geometry of a homogeneous space `M` acted upon smoothly and transitively by a
connected finite-dimensional Lie group `G`, equipped with a left-invariant Riemannian metric on `G`
and a `G`-invariant Riemannian metric on `M`.

## Main declarations

* `IsLeftInvariantRiemannianMetric`: left-invariance of a Riemannian metric on a Lie group `G`,
  together with metric isometry of left translations and completeness of `G`.
* `IsInvariantRiemannianMetric`: `G`-invariance of a Riemannian metric on a smooth `G`-manifold `M`,
  together with metric isometry of translations and completeness of `M`.
* `sigmaCompactSpace_of_connected_lieGroup`, `lindelofSpace_of_connected_lieGroup`,
  `secondCountableTopology_of_connected_lieGroup` and their counterparts for homogeneous spaces:
  countability and compactness consequences of connectedness and transitivity.
* `surjective_mfderiv_smul_const`, `isSubmersion_smul_const`,
  `exists_contMDiffOn_localSection_smul_const`: every orbit map of a smooth transitive action of a
  connected finite-dimensional Lie group is a smooth submersion admitting smooth local sections.
* `exists_group_map_tendsto_iff_one`, `exists_group_map_tendsto_iff`,
  `exists_tendsto_group_smul_eq`: equivalence between convergence in `M` and convergence of
  transporting group elements in `G`.
* `infEDist_frontier_eq_infEDist_closure_of_notMem_closure`,
  `infDist_frontier_eq_infDist_closure_of_notMem_closure`: on a Riemannian manifold, the distance
  from a point outside the closure of an open set `S` to `closure S` equals its distance to the
  boundary `closure S \ S`.

## Source correspondence

* Section 2 preamble of `arXiv:2608.14980v1`: left-invariant and `G`-invariant Riemannian metrics,
  completeness of `(G, d_G)` and `(M, d)`, and smooth submersion property of orbit maps.
* Proposition `\ref{distance-limit}` of `arXiv:2608.14980v1`: `exists_group_map_tendsto_iff_one`
  (parts (i)–(ii)) and `exists_group_map_tendsto_iff` (part (iii)).
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

/-! ### Left-invariant Riemannian metrics on Lie groups -/

section LeftInvariant

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)]

/-- A Riemannian metric on a group manifold `G` is left-invariant if every left translation
preserves the inner product of tangent vectors. -/
def IsLeftInvariantRiemannianMetric : Prop :=
  ∀ (a x : G) (v w : TangentSpace I_G x),
    inner ℝ (mfderiv I_G I_G (a * ·) x v) (mfderiv I_G I_G (a * ·) x w) = inner ℝ v w

variable {I_G G}

@[simp, grind =]
theorem isLeftInvariantRiemannianMetric_iff :
    IsLeftInvariantRiemannianMetric I_G G ↔
      ∀ (a x : G) (v w : TangentSpace I_G x),
        inner ℝ (mfderiv I_G I_G (a * ·) x v) (mfderiv I_G I_G (a * ·) x w) = inner ℝ v w :=
  Iff.rfl

/-- Left translation by `a` packaged as a smooth Riemannian isometry for a left-invariant
Riemannian metric. -/
private noncomputable def mulLeftRiemannianIsometry [LieGroup I_G ∞ G]
    (hG : IsLeftInvariantRiemannianMetric I_G G) (a : G) :
    RiemannianIsometry I_G I_G G G where
  toFun := (a * ·)
  invFun := (a⁻¹ * ·)
  left_inv := inv_mul_cancel_left a
  right_inv := mul_inv_cancel_left a
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left
  inner_mfderiv' := hG a

end LeftInvariant

section LeftInvariantMetric

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [Group G] [PseudoEMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]

/-- Every left translation of a Lie group with a left-invariant Riemannian metric is an isometry
for its Riemannian distance. -/
theorem IsLeftInvariantRiemannianMetric.isometry_mul_left
    (hG : IsLeftInvariantRiemannianMetric I_G G) (a : G) :
    Isometry (a * ·) :=
  IsometryClass.isometry (mulLeftRiemannianIsometry hG a)

/-- Every finite-dimensional Lie group equipped with a left-invariant Riemannian metric is complete
for its Riemannian extended distance. -/
theorem completeSpace_of_isLeftInvariantRiemannianMetric [FiniteDimensional ℝ E_G]
    (hG : IsLeftInvariantRiemannianMetric I_G G) :
    CompleteSpace G := by
  let _ : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I_G
  let _ : IsIsometricSMul G G := ⟨fun a ↦ hG.isometry_mul_left a⟩
  exact completeSpace_of_isIsometricSMul_of_isPretransitive G G

end LeftInvariantMetric

section LeftInvariantDist

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]

/-- Left translations preserve the Riemannian distance on a Lie group with a left-invariant
Riemannian metric. -/
theorem IsLeftInvariantRiemannianMetric.dist_mul_left
    (hG : IsLeftInvariantRiemannianMetric I_G G) (a g₁ g₂ : G) :
    dist (a * g₁) (a * g₂) = dist g₁ g₂ :=
  (hG.isometry_mul_left a).dist_eq g₁ g₂

/-- On a Lie group with a left-invariant Riemannian metric, the distance from `g⁻¹` to `1` equals
the distance from `g` to `1`. -/
theorem IsLeftInvariantRiemannianMetric.dist_inv_one
    (hG : IsLeftInvariantRiemannianMetric I_G G) (g : G) :
    dist g⁻¹ 1 = dist g 1 := by
  calc
    dist g⁻¹ 1 = dist (g * g⁻¹) (g * 1) := (hG.dist_mul_left g g⁻¹ 1).symm
    _ = dist 1 g := by simp
    _ = dist g 1 := dist_comm 1 g

end LeftInvariantDist

/-! ### `G`-invariant Riemannian metrics on smooth `G`-manifolds -/

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [Group G]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A Riemannian metric on a `G`-manifold `M` is `G`-invariant if the action of every `g : G`
preserves the inner product of tangent vectors. -/
def IsInvariantRiemannianMetric : Prop :=
  ∀ (g : G) (x : M) (v w : TangentSpace I x),
    inner ℝ (mfderiv I I (g • ·) x v) (mfderiv I I (g • ·) x w) = inner ℝ v w

variable {I G M}

@[simp, grind =]
theorem isInvariantRiemannianMetric_iff :
    IsInvariantRiemannianMetric I G M ↔
      ∀ (g : G) (x : M) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I (g • ·) x v) (mfderiv I I (g • ·) x w) = inner ℝ v w :=
  Iff.rfl

/-- Action by `g` packaged as a smooth Riemannian isometry for a `G`-invariant Riemannian metric. -/
private noncomputable def smulRiemannianIsometry
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    [TopologicalSpace G] [ChartedSpace H_G G] [ContMDiffSMul I_G I ∞ G M]
    (hM : IsInvariantRiemannianMetric I G M) (g : G) :
    RiemannianIsometry I I M M where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  contMDiff_toFun := ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) g
  contMDiff_invFun := ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) g⁻¹
  inner_mfderiv' := hM g

end Invariant

section InvariantMetric

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [MulAction G M]
  [ContMDiffSMul I_G I ∞ G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

include I_G in
/-- Every element of `G` acts by an isometry on a smooth `G`-manifold equipped with a
`G`-invariant Riemannian metric. -/
theorem IsInvariantRiemannianMetric.isometry_smul
    (hM : IsInvariantRiemannianMetric I G M) (g : G) :
    Isometry (g • · : M → M) :=
  IsometryClass.isometry (smulRiemannianIsometry I_G hM g)

include I_G in
/-- Every finite-dimensional homogeneous space equipped with a `G`-invariant Riemannian metric is
complete for its Riemannian extended distance. -/
theorem completeSpace_of_isInvariantRiemannianMetric [FiniteDimensional ℝ E]
    [MulAction.IsPretransitive G M]
    (hM : IsInvariantRiemannianMetric I G M) :
    CompleteSpace M := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : IsIsometricSMul G M := ⟨fun g ↦ hM.isometry_smul I_G g⟩
  exact completeSpace_of_isIsometricSMul_of_isPretransitive G M

end InvariantMetric

section InvariantDist

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [MulAction G M]
  [ContMDiffSMul I_G I ∞ G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

include I_G in
/-- The action of `G` preserves the Riemannian distance on a smooth `G`-manifold equipped with a
`G`-invariant Riemannian metric. -/
theorem IsInvariantRiemannianMetric.dist_smul
    (hM : IsInvariantRiemannianMetric I G M) (g : G) (x y : M) :
    dist (g • x) (g • y) = dist x y :=
  (hM.isometry_smul I_G g).dist_eq x y

include I_G in
/-- Every finite-dimensional homogeneous space equipped with a `G`-invariant Riemannian metric is a
proper metric space (every closed ball is compact). -/
theorem properSpace_of_isInvariantRiemannianMetric [FiniteDimensional ℝ E]
    [MulAction.IsPretransitive G M]
    (hM : IsInvariantRiemannianMetric I G M) :
    ProperSpace M := by
  classical
  rcases isEmpty_or_nonempty M with hE | ⟨⟨x₀⟩⟩
  · exact ⟨isEmptyElim⟩
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : IsIsometricSMul G M := ⟨fun g ↦ hM.isometry_smul I_G g⟩
  let _ : IsLengthSpace M := TauCeti.Manifold.isLengthSpace I
  obtain ⟨r_eb, hr_pos, hcompact_eb⟩ :=
    TauCeti.exists_pos_isCompact_closedEBall_of_isPretransitive G M
  obtain ⟨a, ha0, har⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr_pos
  let r₀ : ℝ := a
  have hr₀_pos : 0 < r₀ := by exact_mod_cast ha0
  have hr₀_cpt : ∀ y : M, IsCompact (closedBall y r₀) := fun y ↦ by
    have hsub : closedBall y r₀ ⊆ closedEBall y r_eb := by
      intro z hz
      rw [mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hr₀_pos.le, ← edist_dist] at hz
      have ha_eq : ENNReal.ofReal r₀ = (a : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      exact (mem_closedEBall.mpr (hz.trans (ha_eq ▸ har.le)))
    exact (hcompact_eb y).of_isClosed_subset isClosed_closedBall hsub
  have hstep : ∀ (n : ℕ) (x : M), IsCompact (closedBall x ((n : ℝ) * (r₀ / 2))) := by
    intro n
    induction n with
    | zero =>
      intro x
      simp only [Nat.cast_zero, zero_mul]
      exact (hr₀_cpt x).of_isClosed_subset isClosed_closedBall
        (closedBall_subset_closedBall hr₀_pos.le)
    | succ n ih =>
      intro x
      set R : ℝ := (n : ℝ) * (r₀ / 2)
      have hR_nonneg : 0 ≤ R := by positivity
      have hK_cpt : IsCompact (closedBall x R) := ih x
      obtain ⟨t, -, ht_cov⟩ := hK_cpt.elim_nhds_subcover (fun y : M ↦ ball y (r₀ / 4))
        fun y _ ↦ ball_mem_nhds y (by positivity)
      have hsub : closedBall x (((n + 1 : ℕ) : ℝ) * (r₀ / 2)) ⊆ ⋃ y ∈ t, closedBall y r₀ := by
        intro z hz
        rw [mem_closedBall] at hz
        have hstep_eq : ((n + 1 : ℕ) : ℝ) * (r₀ / 2) = R + r₀ / 2 := by
          dsimp [R]; push_cast; ring
        rw [hstep_eq] at hz
        by_cases hzR : dist x z ≤ R
        · obtain ⟨y, hy_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cov (by rwa [mem_closedBall, dist_comm]))
          exact mem_iUnion₂.mpr ⟨y, hy_t, mem_closedBall.mpr
            ((mem_ball.mp hy_ball).le.trans (by linarith))⟩
        · push Not at hzR
          have hz_lt : dist x z < R + 3 * r₀ / 4 := by linarith [dist_comm x z]
          obtain ⟨γ, hγ, hvar⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal hz_lt
          have hcont_g : ContinuousOn (fun s ↦ dist x (γ s)) (Icc 0 1) :=
            (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
          have hmem_Icc : R ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
            rw [hγ.source, hγ.target, dist_self]
            exact ⟨hR_nonneg, hzR.le⟩
          obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc zero_le_one hcont_g hmem_Icc
          have hvar_add := eVariationOn.Icc_add_Icc γ (s := Icc (0 : ℝ) 1) hs.1 hs.2 hs
          rw [inter_eq_right.mpr (Icc_subset_Icc le_rfl hs.2),
            inter_eq_right.mpr (Icc_subset_Icc hs.1 le_rfl), inter_self] at hvar_add
          have hxw : ENNReal.ofReal R ≤ eVariationOn γ (Icc 0 s) := by
            rw [← hs_eq, ← edist_dist, ← hγ.source]
            exact eVariationOn.edist_le γ (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
          have hwz : edist (γ s) z ≤ eVariationOn γ (Icc s 1) := by
            rw [← hγ.target]
            exact eVariationOn.edist_le γ (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2)
          have hsum_lt : ENNReal.ofReal R + edist (γ s) z <
              ENNReal.ofReal R + ENNReal.ofReal (3 * r₀ / 4) := by
            calc ENNReal.ofReal R + edist (γ s) z
                ≤ eVariationOn γ (Icc 0 s) + eVariationOn γ (Icc s 1) := add_le_add hxw hwz
              _ = eVariationOn γ (Icc 0 1) := hvar_add
              _ < ENNReal.ofReal (R + 3 * r₀ / 4) := hvar
              _ = ENNReal.ofReal R + ENNReal.ofReal (3 * r₀ / 4) :=
                ENNReal.ofReal_add hR_nonneg (by positivity)
          have hed_lt : edist (γ s) z < ENNReal.ofReal (3 * r₀ / 4) :=
            (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum_lt
          have hdwz : dist (γ s) z < 3 * r₀ / 4 := by
            rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hed_lt
          have hwK : γ s ∈ closedBall x R := by
            rw [mem_closedBall, dist_comm]
            exact le_of_eq hs_eq
          obtain ⟨y, hy_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cov hwK)
          refine mem_iUnion₂.mpr ⟨y, hy_t, mem_closedBall.mpr (le_of_lt ?_)⟩
          have hyw : dist (γ s) y < r₀ / 4 := mem_ball.mp hy_ball
          calc dist z y ≤ dist z (γ s) + dist (γ s) y := dist_triangle z (γ s) y
            _ = dist (γ s) z + dist (γ s) y := by rw [dist_comm]
            _ < 3 * r₀ / 4 + r₀ / 4 := add_lt_add hdwz hyw
            _ = r₀ := by ring
      exact (t.finite_toSet.isCompact_biUnion fun y _ ↦ hr₀_cpt y).of_isClosed_subset
        isClosed_closedBall hsub
  refine ProperSpace.of_seq_closedBall (l := atTop) (x := x₀)
    (r := fun n : ℕ ↦ (n : ℝ) * (r₀ / 2)) ?_
    (Eventually.of_forall fun n ↦ hstep n x₀)
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hr₀_pos)

end InvariantDist

/-! ### Topological properties of connected Lie groups and homogeneous spaces -/

section LieGroupTopology

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]

include I_G in
/-- Every connected finite-dimensional Lie group is σ-compact: a compact neighbourhood of the
identity generates the group, and the subgroup generated by a compact set is σ-compact. -/
theorem sigmaCompactSpace_of_connected_lieGroup [ConnectedSpace G] :
    SigmaCompactSpace G := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I_G ∞
  let _ : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I_G
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hgen : Subgroup.closure K = ⊤ := Subgroup.closure_eq_top_of_mem_nhds_one hKnhds
  rw [← isSigmaCompact_univ_iff]
  have hcoe : (Subgroup.closure K : Set G) = univ := by simp [hgen]
  rw [← hcoe]
  exact hK.isSigmaCompact.subgroupClosure

include I_G in
/-- Every connected finite-dimensional Lie group is a Lindelöf space. -/
theorem lindelofSpace_of_connected_lieGroup [ConnectedSpace G] :
    LindelofSpace G := by
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_connected_lieGroup I_G G
  infer_instance

include I_G in
/-- Every connected finite-dimensional Lie group is second-countable. -/
theorem secondCountableTopology_of_connected_lieGroup [ConnectedSpace G] :
    SecondCountableTopology G := by
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_connected_lieGroup I_G G
  let _ : SecondCountableTopology H_G := I_G.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H_G G

end LieGroupTopology

section HomogeneousConnected

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  [ContMDiffSMul I_G I ∞ G M] [ConnectedSpace G] [MulAction.IsPretransitive G M]

include I_G I G in
/-- A nonempty homogeneous space of a connected group acting smoothly is connected, being the
continuous image of the connected group under an orbit map. -/
theorem connectedSpace_of_homogeneousSpace [Nonempty M] :
    ConnectedSpace M := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hcont : Continuous fun g : G ↦ g • x₀ :=
    (ContMDiffSMul.contMDiff_smul_const (I := I_G) (I' := I) (n := ∞) x₀).continuous
  have hsurj : Surjective fun g : G ↦ g • x₀ := fun y ↦ MulAction.exists_smul_eq G x₀ y
  rw [connectedSpace_iff_univ, ← hsurj.range_eq]
  exact isConnected_range hcont

end HomogeneousConnected

section HomogeneousSigmaCompact

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  [ContMDiffSMul I_G I ∞ G M] [ConnectedSpace G] [MulAction.IsPretransitive G M]

include I_G I G in
/-- A homogeneous space of a connected finite-dimensional Lie group is σ-compact. -/
theorem sigmaCompactSpace_of_homogeneousSpace :
    SigmaCompactSpace M := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · infer_instance
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_connected_lieGroup I_G G
  have hcont : Continuous fun g : G ↦ g • x₀ :=
    (ContMDiffSMul.contMDiff_smul_const (I := I_G) (I' := I) (n := ∞) x₀).continuous
  have hsurj : Surjective fun g : G ↦ g • x₀ := fun y ↦ MulAction.exists_smul_eq G x₀ y
  rw [← isSigmaCompact_univ_iff, ← hsurj.range_eq, ← image_univ]
  exact isSigmaCompact_univ.image hcont

include I_G I G in
/-- A homogeneous space of a connected finite-dimensional Lie group is a Lindelöf space. -/
theorem lindelofSpace_of_homogeneousSpace :
    LindelofSpace M := by
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_homogeneousSpace I_G G I M
  infer_instance

include I_G I G in
/-- A finite-dimensional homogeneous space of a connected finite-dimensional Lie group is
second-countable. -/
theorem secondCountableTopology_of_homogeneousSpace [FiniteDimensional ℝ E] :
    SecondCountableTopology M := by
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_homogeneousSpace I_G G I M
  let _ : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

end HomogeneousSigmaCompact

/-! ### Orbit-map submersion and smooth local sections -/

section Submersion

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [I_G.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M]

/-- For a smooth transitive action of a connected finite-dimensional Lie group `G` on a smooth
Hausdorff manifold `M`, the differential of every orbit map `h ↦ h • x₀` is surjective at every
point `g : G`. -/
theorem surjective_mfderiv_smul_const [ConnectedSpace G] [MulAction.IsPretransitive G M]
    (x₀ : M) (g : G) :
    Surjective (mfderiv I_G I (fun h : G ↦ h • x₀) g) := by
  let _ : LindelofSpace G := lindelofSpace_of_connected_lieGroup I_G G
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : BaireSpace M := BaireSpace.of_t2Space_locallyCompactSpace
  let f : G → M := fun h ↦ h • x₀
  have hf : ContMDiff I_G I ∞ f := ContMDiffSMul.contMDiff_smul_const x₀
  have hmeagre : IsMeagre (f '' {h : G | ¬ IsRegularPoint I_G I f h}) :=
    hf.isMeagre_image_criticalPoints le_rfl
  have hnot : ¬ IsMeagre (univ : Set M) :=
    not_isMeagre_of_isOpen isOpen_univ ⟨x₀, mem_univ x₀⟩
  have hne : (f '' {h : G | ¬ IsRegularPoint I_G I f h})ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    exact hnot (hemp ▸ hmeagre)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x₀ y
  have hreg₀ : IsRegularPoint I_G I f g₀ := by
    by_contra hcrit
    exact hy ⟨g₀, hcrit, hg₀⟩
  have hsurj₀ : Surjective (mfderiv I_G I f g₀) := isRegularPoint_iff.mp hreg₀
  -- Transport surjectivity from `g₀` to `g` via left translation by `g * g₀⁻¹` on `M` and `G`.
  let a : G := g * g₀⁻¹
  let _ : ContMDiffConstSMul I ∞ G M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) k⟩
  let φ : M ≃ₘ^∞⟮I, I⟯ M := Diffeomorph.constSmul I ∞ a
  let ψ : G ≃ₘ^∞⟮I_G, I_G⟯ G := Diffeomorph.constSmul I_G ∞ a⁻¹
  have hcomp : f = (φ : M → M) ∘ f ∘ (ψ : G → G) := by
    funext h
    simp only [f, φ, ψ, comp_apply, Diffeomorph.constSmul_apply, smul_eq_mul, ← mul_smul,
      mul_inv_cancel_left]
  have hψg : ψ g = g₀ := by
    simp [ψ, a, smul_eq_mul, mul_assoc]
  have hφ_surj : Surjective (mfderiv I I (φ : M → M) (f (ψ g))) :=
    (φ.isInvertible_mfderiv (by simp) (x := f (ψ g))).surjective
  have hψ_surj : Surjective (mfderiv I_G I_G (ψ : G → G) g) :=
    (ψ.isInvertible_mfderiv (by simp) (x := g)).surjective
  have hd_fψ : MDifferentiableAt I_G I (f ∘ (ψ : G → G)) g :=
    (hf.mdifferentiable (by simp) (ψ g)).comp g (ψ.mdifferentiable (by simp) g)
  have hd_comp :
      mfderiv I_G I ((φ : M → M) ∘ f ∘ (ψ : G → G)) g =
        (mfderiv I I (φ : M → M) (f (ψ g))).comp
          ((mfderiv I_G I f (ψ g)).comp (mfderiv I_G I_G (ψ : G → G) g)) := by
    rw [mfderiv_comp g (φ.mdifferentiable (by simp) (f (ψ g))) hd_fψ,
      mfderiv_comp g (hf.mdifferentiable (by simp) (ψ g)) (ψ.mdifferentiable (by simp) g)]
    rfl
  change Surjective (mfderiv I_G I f g)
  rw [hcomp, hd_comp]
  have hsurj_ψg : Surjective (mfderiv I_G I f (ψ g)) := hψg ▸ hsurj₀
  simpa only [ContinuousLinearMap.coe_comp] using hφ_surj.comp (hsurj_ψg.comp hψ_surj)

/-- Every orbit map `g ↦ g • x₀` of a smooth transitive action of a connected finite-dimensional
Lie group on a smooth Hausdorff manifold is a smooth submersion. -/
theorem isSubmersion_smul_const [ConnectedSpace G] [MulAction.IsPretransitive G M] (x₀ : M) :
    IsSubmersion I_G I ∞ (fun g : G ↦ g • x₀) :=
  ((ContMDiffSMul.contMDiff_smul_const x₀).isSubmersionOfComplement_of_surjective_mfderiv
    (by simp) (surjective_mfderiv_smul_const x₀)).isSubmersion

/-- Every orbit map `g ↦ g • x₀` of a smooth transitive action of a connected finite-dimensional
Lie group on a smooth Hausdorff manifold admits a smooth local section through the identity on an
open neighbourhood of `x₀`. -/
theorem exists_contMDiffOn_localSection_smul_const [ConnectedSpace G]
    [MulAction.IsPretransitive G M] (x₀ : M) :
    ∃ (U : Set M) (s : M → G),
      IsOpen U ∧ x₀ ∈ U ∧ ContMDiffOn I I_G ∞ s U ∧ s x₀ = 1 ∧ ∀ x ∈ U, s x • x₀ = x := by
  have hsub : IsSubmersionAt I_G I ∞ (fun g : G ↦ g • x₀) 1 :=
    (isSubmersion_smul_const (I_G := I_G) (I := I) x₀).isSubmersionAt 1
  obtain ⟨U, hU, hx₀U, s, hs1, hs, hsec⟩ := hsub.exists_contMDiffOn_section
  rw [one_smul] at hx₀U hs1
  exact ⟨U, s, hU, hx₀U, hs, hs1, hsec⟩

end Submersion

/-! ### Equivalence of convergence in `M` and in `G` -/

section DistanceLimit

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [I_G.Boundaryless]
  {G : Type*} [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M]

include I in
/-- Fix a basepoint `x₀ : M`. There exist transporting maps `g_to, g_from : M → G` with
`g_to x • x₀ = x` and `g_from x • x = x₀` for all `x : M`, such that for every filter `l` and
family `u : ι → M`, convergence of `u` to `x₀` is equivalent to convergence of `g_to (u i)` to `1`
and also to convergence of `g_from (u i)` to `1`. -/
theorem exists_group_map_tendsto_iff_one [ConnectedSpace G] [MulAction.IsPretransitive G M]
    (hG : IsLeftInvariantRiemannianMetric I_G G) (x₀ : M) :
    ∃ (g_to g_from : M → G),
      (∀ x : M, g_to x • x₀ = x) ∧
      (∀ x : M, g_from x • x = x₀) ∧
      (∀ {ι : Type*} (l : Filter ι) (u : ι → M),
        (Tendsto (fun i ↦ dist (u i) x₀) l (𝓝 0) ↔
          Tendsto (fun i ↦ dist (g_to (u i)) 1) l (𝓝 0)) ∧
        (Tendsto (fun i ↦ dist (u i) x₀) l (𝓝 0) ↔
          Tendsto (fun i ↦ dist (g_from (u i)) 1) l (𝓝 0))) := by
  classical
  obtain ⟨U, s, hU, hx₀U, hs, hsx₀, hsec⟩ :=
    exists_contMDiffOn_localSection_smul_const (I_G := I_G) (I := I) (G := G) x₀
  let g_to : M → G := fun x ↦
    if x ∈ U then s x else (MulAction.exists_smul_eq G x₀ x).choose
  let g_from : M → G := fun x ↦ (g_to x)⁻¹
  have hg_to : ∀ x : M, g_to x • x₀ = x := fun x ↦ by
    by_cases hx : x ∈ U
    · simp only [g_to, hx, ↓reduceIte]
      exact hsec x hx
    · simp only [g_to, hx, ↓reduceIte]
      exact (MulAction.exists_smul_eq G x₀ x).choose_spec
  have hg_from : ∀ x : M, g_from x • x = x₀ := fun x ↦ by
    calc
      g_from x • x = (g_to x)⁻¹ • (g_to x • x₀) := by rw [hg_to x]
      _ = x₀ := inv_smul_smul (g_to x) x₀
  have hcont_act : Continuous fun g : G ↦ g • x₀ :=
    (ContMDiffSMul.contMDiff_smul_const (I := I_G) (I' := I) (n := ∞) x₀).continuous
  have hcont_gto : ContinuousAt g_to x₀ := by
    have hs_at : ContinuousAt s x₀ := hs.continuousOn.continuousAt (hU.mem_nhds hx₀U)
    refine hs_at.congr ?_
    filter_upwards [hU.mem_nhds hx₀U] with x hx
    simp only [g_to, hx, ↓reduceIte]
  have hg_to_x₀ : g_to x₀ = 1 := by
    simp only [g_to, hx₀U, ↓reduceIte, hsx₀]
  refine ⟨g_to, g_from, hg_to, hg_from, fun {ι} l u ↦ ?_⟩
  have h1 : Tendsto (fun i ↦ dist (u i) x₀) l (𝓝 0) ↔
      Tendsto (fun i ↦ dist (g_to (u i)) 1) l (𝓝 0) := by
    rw [← tendsto_iff_dist_tendsto_zero, ← tendsto_iff_dist_tendsto_zero]
    constructor
    · intro hu
      rw [← hg_to_x₀]
      exact hcont_gto.tendsto.comp hu
    · intro hg
      have hact := (hcont_act.tendsto 1).comp hg
      simpa only [Function.comp_def, hg_to, one_smul] using hact
  refine ⟨h1, h1.trans ?_⟩
  have hdist : (fun i ↦ dist (g_from (u i)) 1) = (fun i ↦ dist (g_to (u i)) 1) := by
    funext i
    exact hG.dist_inv_one (g_to (u i))
  rw [hdist]

include I in
/-- Fix basepoints `x₀, y₀ : M`. There exist `g₀ : G` sending `x₀` to `y₀` and a map
`g_map : M → G` with `g_map x • x = y₀` for all `x : M`, such that for every filter `l` and
family `u : ι → M`, convergence of `u` to `x₀` is equivalent to convergence of `g_map (u i)` to
`g₀`. -/
theorem exists_group_map_tendsto_iff [ConnectedSpace G] [MulAction.IsPretransitive G M]
    (hG : IsLeftInvariantRiemannianMetric I_G G) (x₀ y₀ : M) :
    ∃ (g₀ : G) (g_map : M → G),
      g₀ • x₀ = y₀ ∧
      (∀ x : M, g_map x • x = y₀) ∧
      (∀ {ι : Type*} (l : Filter ι) (u : ι → M),
        Tendsto (fun i ↦ dist (u i) x₀) l (𝓝 0) ↔
          Tendsto (fun i ↦ dist (g_map (u i)) g₀) l (𝓝 0)) := by
  obtain ⟨g_to, g_from, -, hg_from, hiff⟩ :=
    exists_group_map_tendsto_iff_one I hG x₀
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x₀ y₀
  let g_map : M → G := fun x ↦ g₀ * g_from x
  refine ⟨g₀, g_map, hg₀, fun x ↦ by simp only [g_map, mul_smul, hg_from, hg₀], fun l u ↦ ?_⟩
  have hdist : (fun i ↦ dist (g_map (u i)) g₀) = (fun i ↦ dist (g_from (u i)) 1) := by
    funext i
    calc
      dist (g₀ * g_from (u i)) g₀ = dist (g₀ * g_from (u i)) (g₀ * 1) := by rw [mul_one]
      _ = dist (g_from (u i)) 1 := hG.dist_mul_left g₀ (g_from (u i)) 1
  rw [hdist]
  exact (hiff l u).2

include I in
/-- If a sequence `u : ℕ → M` converges to `x₀` and `g₀ • x₀ = y₀`, then there is a sequence
`g : ℕ → G` converging to `g₀` such that `g n • u n = y₀` for every `n`. -/
theorem exists_tendsto_group_smul_eq [ConnectedSpace G] [MulAction.IsPretransitive G M]
    (hG : IsLeftInvariantRiemannianMetric I_G G) {x₀ y₀ : M} {g₀ : G} (hg₀ : g₀ • x₀ = y₀)
    {u : ℕ → M} (hu : Tendsto u atTop (𝓝 x₀)) :
    ∃ g : ℕ → G, (∀ n, g n • u n = y₀) ∧ Tendsto g atTop (𝓝 g₀) := by
  obtain ⟨g_to, g_from, -, hg_from, hiff⟩ :=
    exists_group_map_tendsto_iff_one I hG x₀
  refine ⟨fun n ↦ g₀ * g_from (u n), fun n ↦ by simp only [mul_smul, hg_from, hg₀], ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  have hdist : (fun n ↦ dist (g₀ * g_from (u n)) g₀) = (fun n ↦ dist (g_from (u n)) 1) := by
    funext n
    calc
      dist (g₀ * g_from (u n)) g₀ = dist (g₀ * g_from (u n)) (g₀ * 1) := by rw [mul_one]
      _ = dist (g_from (u n)) 1 := hG.dist_mul_left g₀ (g_from (u n)) 1
  rw [hdist]
  exact ((hiff atTop u).2).mp hu

end DistanceLimit

/-! ### Distance to the boundary of an open set on a Riemannian manifold -/

section FrontierEDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

include I in
/-- On a Riemannian manifold, the extended distance from a point `y ∉ closure S` to the boundary
`closure S \ S` of an open set `S` equals its extended distance to `closure S`. -/
theorem infEDist_frontier_eq_infEDist_closure_of_notMem_closure
    {S : Set M} (hS : IsOpen S) {y : M} (hy : y ∉ closure S) :
    Metric.infEDist y (closure S \ S) = Metric.infEDist y (closure S) := by
  refine le_antisymm ?_ (Metric.infEDist_anti sdiff_subset)
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨x, hx, hlt⟩ := Metric.infEDist_lt_iff.mp hc
  rw [IsRiemannianManifold.out (I := I) y x] at hlt
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hlt
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure S}
  have hA1 : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, hγ1 ▸ hx⟩
  have hAne : A.Nonempty := ⟨1, hA1⟩
  have hAbdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf A
  have ht₀_ge : 0 ≤ t₀ := le_csInf hAne fun _ ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ 1 := csInf_le hAbdd hA1
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀_ge, ht₀_le⟩
  have hAclosed : IsClosed A := by
    have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) := hγ.continuousOn
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have ht₀_mem : t₀ ∈ A := hAclosed.csInf_mem hAne hAbdd
  have hγt₀_cl : γ t₀ ∈ closure S := ht₀_mem.2
  have hγt₀_notS : γ t₀ ∉ S := by
    intro hmemS
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge fun h0 ↦
      hy (hγ0 ▸ h0.symm ▸ hγt₀_cl)
    have hpre : γ ⁻¹' S ∈ 𝓝[Icc (0 : ℝ) 1] t₀ :=
      hγ.continuousOn t₀ ht₀_Icc (hS.mem_nhds hmemS)
    rw [Metric.mem_nhdsWithin_iff] at hpre
    obtain ⟨δ, hδ, hball⟩ := hpre
    set t₁ : ℝ := max 0 (t₀ - δ / 2)
    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
    have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_le⟩
    have ht₁_ball : t₁ ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hge : t₀ - δ / 2 ≤ t₁ := le_max_right _ _
      constructor <;> linarith
    have ht₁_S : γ t₁ ∈ S := hball ⟨ht₁_ball, ht₁_Icc⟩
    have ht₁_A : t₁ ∈ A := ⟨ht₁_Icc, subset_closure ht₁_S⟩
    exact not_lt_of_ge (csInf_le hAbdd ht₁_A) ht₁_lt
  have hγt₀_fr : γ t₀ ∈ closure S \ S := ⟨hγt₀_cl, hγt₀_notS⟩
  have hdist_le : edist y (γ t₀) ≤ pathELength I γ 0 1 := by
    calc
      edist y (γ t₀) = edist (γ 0) (γ t₀) := by rw [hγ0]
      _ ≤ pathELength I γ 0 t₀ :=
        IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht₀_le)) ht₀_ge
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl ht₀_le
  exact ((Metric.infEDist_le_edist_of_mem hγt₀_fr).trans hdist_le).trans_lt hlen

end FrontierEDistance

section FrontierDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

include I in
/-- On a Riemannian manifold, the distance from a point `y ∉ closure S` to the boundary
`closure S \ S` of an open set `S` equals its distance to `closure S`. -/
theorem infDist_frontier_eq_infDist_closure_of_notMem_closure
    {S : Set M} (hS : IsOpen S) {y : M} (hy : y ∉ closure S) :
    Metric.infDist y (closure S \ S) = Metric.infDist y (closure S) := by
  simp only [Metric.infDist,
    infEDist_frontier_eq_infEDist_closure_of_notMem_closure I hS hy]

end FrontierDistance

end Papers.arxiv_2608_14980

end
