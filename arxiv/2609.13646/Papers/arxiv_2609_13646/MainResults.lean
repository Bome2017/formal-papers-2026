module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanyuan Cai, Emre Sahinoglu, Shahin
   Shahrampour, "Curvature-Independent Regret Bounds for Distributed Online Optimization on
   Hadamard Manifolds", arXiv:2609.13646 (v1), https://arxiv.org/abs/2609.13646. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13646.NetworkError

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Curvature-Independent Regret Bounds for D-ROGD and Non-Vacuity Witnesses

This module completes the formalization of `paper.tex`
(`arXiv:2609.13646v1`) under standard Lean axioms, establishing the consensus gap lemma,
existence of D-ROGD runs, the main curvature-independent static regret theorems for
horospherically convex and $\mu$-strongly horospherically convex losses, their single-agent
specialization, and concrete decentralized non-vacuity witnesses:

1. **Consensus gap**: Sturm's Jensen inequality implies the sum of squared distances to any
   basepoint contracts under the weighted Fréchet-mean consensus step (`consensus_sum_dist_sq_le`).
2. **D-ROGD run existence**: constructive existence of D-ROGD trajectories for horospherically
   convex (`exists_isDROGDRun_of_isHorosphericallyConvex`) and $\mu$-strongly horospherically
   convex (`exists_isDROGDRun_of_isStronglyHorosphericallyConvex`) loss sequences.
3. **Regret for h-convex objectives**: $O(\sqrt{T})$ curvature-independent static regret with
   constant step size $\eta = 1/\sqrt{T}$ (`regret_hconvex`,
   `regret_hconvex_of_isBestFixedDecision`, `exists_drogd_regret_hconvex`).
4. **Regret for $\mu$-strongly h-convex objectives**: $O(\mu^{-1} \log T)$ curvature-independent
   static regret with diminishing step size $\eta_t = 1/(\mu t)$ (`regret_strongly_hconvex`,
   `regret_strongly_hconvex_of_isBestFixedDecision`, `exists_drogd_regret_strongly_hconvex`).
5. **Spectral-gap specialization and witnesses**: vanishing network error when $\sigma_2(W) = 0$
   (`regret_hconvex_of_sigmaTwo_eq_zero`, `regret_strongly_hconvex_of_sigmaTwo_eq_zero`) and
   concrete $2$-agent Euclidean witnesses (`joint_nonvacuity_witness_hconvex`,
   `joint_nonvacuity_witness_strongly_hconvex`).

## Main declarations

- `Papers.arxiv_2609_13646.consensus_sum_dist_sq_le`.
- `Papers.arxiv_2609_13646.exists_isDROGDRun_of_isHorosphericallyConvex`,
  `Papers.arxiv_2609_13646.exists_isDROGDRun_of_isStronglyHorosphericallyConvex`.
- `Papers.arxiv_2609_13646.regret_hconvex`,
  `Papers.arxiv_2609_13646.regret_hconvex_of_isBestFixedDecision`,
  `Papers.arxiv_2609_13646.exists_drogd_regret_hconvex`.
- `Papers.arxiv_2609_13646.regret_strongly_hconvex`,
  `Papers.arxiv_2609_13646.regret_strongly_hconvex_of_isBestFixedDecision`,
  `Papers.arxiv_2609_13646.exists_drogd_regret_strongly_hconvex`.
- `Papers.arxiv_2609_13646.regret_hconvex_of_sigmaTwo_eq_zero`,
  `Papers.arxiv_2609_13646.regret_strongly_hconvex_of_sigmaTwo_eq_zero`.
- `Papers.arxiv_2609_13646.witnessMatrix`,
  `Papers.arxiv_2609_13646.networkAssumptions_witnessMatrix`,
  `Papers.arxiv_2609_13646.sigmaTwo_witnessMatrix`,
  `Papers.arxiv_2609_13646.witnessTargets`,
  `Papers.arxiv_2609_13646.witnessTargets_zero_ne_one`,
  `Papers.arxiv_2609_13646.feasibleSetAssumptions_unitBall`,
  `Papers.arxiv_2609_13646.localLossAssumptions_witnessDist`,
  `Papers.arxiv_2609_13646.localLossAssumptions_witnessHalfDistSq`,
  `Papers.arxiv_2609_13646.joint_nonvacuity_witness_hconvex`,
  `Papers.arxiv_2609_13646.joint_nonvacuity_witness_strongly_hconvex`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2609.13646v1`):

- : `consensus_sum_dist_sq_le`.
- : `exists_isDROGDRun_of_isHorosphericallyConvex`,
  `exists_isDROGDRun_of_isStronglyHorosphericallyConvex`.
- , : `regret_hconvex`,
  `regret_hconvex_of_isBestFixedDecision`, `exists_drogd_regret_hconvex`.
- : `regret_strongly_hconvex`,
  `regret_strongly_hconvex_of_isBestFixedDecision`, `exists_drogd_regret_strongly_hconvex`.
- : `regret_hconvex_of_sigmaTwo_eq_zero`,
  `regret_strongly_hconvex_of_sigmaTwo_eq_zero`, `joint_nonvacuity_witness_hconvex`,
  `joint_nonvacuity_witness_strongly_hconvex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13646

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

/-! ### 1. Consensus Gap Lemma -/

section ConsensusGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Consensus gap inequality**: on a Hadamard manifold $M$, for any communication matrix $W$
satisfying `NetworkAssumptions W` (symmetric and doubly stochastic), any points
$y_1, \dots, y_n \in M$, and any basepoint $p \in M$, the $W$-weighted Fréchet means satisfy
$\sum_{i=1}^n d(p, \mathrm{mean}_{W_i}(y))^2 \le \sum_{i=1}^n d(p, y_i)^2$. -/
theorem consensus_sum_dist_sq_le (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ}
    [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W) (y : Fin n → M)
    (p : M) :
    ∑ i : Fin n, dist p (Optimization.weightedFrechetMean (fun j ↦ W i j) y) ^ 2 ≤
      ∑ i : Fin n, dist p (y i) ^ 2 := by
  have hf_conv : ∀ ⦃γ : ℝ → M⦄ ⦃a b : M⦄, TauCeti.IsGeodesicSegment γ a b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) p ^ 2 ≤ (1 - t) * dist a p ^ 2 + t * dist b p ^ 2 :=
    fun _ _ _ hγ _ ht ↦ hM.geodesicallyConvex_dist_sq p hγ ht
  have hrow : ∀ i : Fin n,
      dist p (Optimization.weightedFrechetMean (fun j ↦ W i j) y) ^ 2 ≤
        ∑ j : Fin n, W i j * dist p (y j) ^ 2 := by
    intro i
    have hj := Optimization.le_sum_mul_of_geodesicallyConvex hM (f := fun z ↦ dist z p ^ 2)
      hf_conv (hW.row_nonneg i) (hW.row_sum_eq_one i) y
    simpa only [dist_comm p] using hj
  calc ∑ i : Fin n, dist p (Optimization.weightedFrechetMean (fun j ↦ W i j) y) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, W i j * dist p (y j) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : Fin n, (∑ i : Fin n, W i j) * dist p (y j) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ j : Fin n, dist p (y j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hW.col_sum_eq_one j, one_mul]

end ConsensusGap

/-! ### 2. D-ROGD Run Existence -/

section RunExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private noncomputable def chooseSubgradient {n : ℕ}
    (S : Fin n → ℕ → ∀ p : M, Set (TangentSpace I p))
    (i : Fin n) (t : ℕ) (p : M) : TangentSpace I p := by
  classical
  exact if h : (S i t p).Nonempty then h.choose else 0

private noncomputable def buildDROGDX (hM : RiemannianGeometry.IsHadamardManifold I M)
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    (W : Matrix (Fin n) (Fin n) ℝ) (S : Fin n → ℕ → ∀ p : M, Set (TangentSpace I p))
    (η : ℕ → ℝ) (x₁ : M) : ℕ → Fin n → M
  | 0 => fun _ ↦ x₁
  | 1 => fun _ ↦ x₁
  | t + 2 => fun i ↦
      Optimization.weightedFrechetMean (fun j ↦ W i j) fun j ↦
        metricProj hM hX
          (TauCeti.Manifold.riemannianExp I M (buildDROGDX hM hX W S η x₁ (t + 1) j)
            (-η (t + 1) • chooseSubgradient S j (t + 1) (buildDROGDX hM hX W S η x₁ (t + 1) j)))

private theorem exists_isDROGDRun_of_subdifferential
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D) (W : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℕ → M → ℝ) (T : ℕ) (μ : ℝ) (η : ℕ → ℝ) {x₁ : M} (hx₁ : x₁ ∈ X)
    (S : Fin n → ℕ → ∀ p : M, Set (TangentSpace I p))
    (hS : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T, ∀ p : M, (S i t p).Nonempty)
    (hmem : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T, ∀ p : M, ∀ v ∈ S i t p,
      v ∈ @ite _ (μ = 0) (Classical.propDecidable _)
        (Optimization.horosphericalSubdifferential I (f i t) p)
        (Optimization.strongHorosphericalSubdifferential I μ (f i t) p)) :
    ∃ (x y : Fin n → ℕ → M) (g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)),
      IsDROGDRun hM hX W f T μ η x₁ x y g := by
  classical
  let xSeq := buildDROGDX hM hX W S η x₁
  let x : Fin n → ℕ → M := fun i t ↦ xSeq t i
  let g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t) :=
    fun i t ↦ chooseSubgradient S i t (x i t)
  let y : Fin n → ℕ → M := fun i k ↦ match k with
    | 0 => x₁
    | t + 1 => metricProj hM hX (TauCeti.Manifold.riemannianExp I M (x i t) (-η t • g i t))
  refine ⟨x, y, g, ⟨hx₁, fun _ ↦ rfl, ?_, fun _ _ _ ↦ rfl, ?_⟩⟩
  · intro i t ht
    have hne := hS i t ht (x i t)
    have hchoose : g i t ∈ S i t (x i t) := by
      dsimp only [g, chooseSubgradient]
      rw [dite_eq_left hne]
      exact hne.choose_spec
    exact hmem i t ht (x i t) (g i t) hchoose
  · intro i t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rfl

/-- Existence of a D-ROGD trajectory for horospherically convex local loss functions. -/
theorem exists_isDROGDRun_of_isHorosphericallyConvex
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D) (W : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℕ → M → ℝ) (T : ℕ) (η : ℕ → ℝ) {x₁ : M} (hx₁ : x₁ ∈ X)
    (hh : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T, Optimization.IsHorosphericallyConvex I (f i t)) :
    ∃ (x y : Fin n → ℕ → M) (g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)),
      IsDROGDRun hM hX W f T 0 η x₁ x y g := by
  refine exists_isDROGDRun_of_subdifferential hM hX W f T 0 η hx₁
    (fun i t p ↦ Optimization.horosphericalSubdifferential I (f i t) p)
    (fun i t ht p ↦ (Optimization.isHorosphericallyConvex_iff I).mp (hh i t ht) p) ?_
  intro i t _ p v hv
  rwa [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Existence of a D-ROGD trajectory for $\mu$-strongly horospherically convex local loss
functions with $\mu > 0$. -/
theorem exists_isDROGDRun_of_isStronglyHorosphericallyConvex
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D) (W : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℕ → M → ℝ) (T : ℕ) {μ : ℝ} (hμ : 0 < μ) (η : ℕ → ℝ) {x₁ : M} (hx₁ : x₁ ∈ X)
    (hsh : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T,
      Optimization.IsStronglyHorosphericallyConvex I μ (f i t)) :
    ∃ (x y : Fin n → ℕ → M) (g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)),
      IsDROGDRun hM hX W f T μ η x₁ x y g := by
  refine exists_isDROGDRun_of_subdifferential hM hX W f T μ η hx₁
    (fun i t p ↦ Optimization.strongHorosphericalSubdifferential I μ (f i t) p)
    (fun i t ht p ↦ ((Optimization.isStronglyHorosphericallyConvex_iff I).mp (hsh i t ht)).2 p) ?_
  intro i t _ p v hv
  rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hμ.ne')]

end RunExistence

/-! ### 3. Regret for Horospherically Convex Objectives -/

section RegretHelpers

private theorem optimizationErrorTerm_eq_average_sum_sub {M : Type*} {n : ℕ}
    (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M) (xStar : M) (T : ℕ) :
    optimizationErrorTerm f x xStar T =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, (f i t (x i t) - f i t xStar) := by
  rw [optimizationErrorTerm_def]
  have h1 :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, f i t (x i t) =
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, f i t (x i t) := by
    rw [Finset.sum_comm]
  have h2 :
      ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar =
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, f i t xStar := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ globalLoss_def f t xStar
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib]

private theorem sum_Icc_sub_succ (φ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (φ t - φ (t + 1)) = φ 1 - φ (T + 1) := by
  have hIcc : Finset.Icc 1 T = Finset.Ico 1 (T + 1) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  have heq :
      ∑ k ∈ Finset.range T, (φ (1 + k) - φ (1 + k + 1)) =
        ∑ k ∈ Finset.range T, (φ (k + 1) - φ (k + 1 + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
  rw [heq, Finset.sum_range_sub' (fun k ↦ φ (k + 1)) T, zero_add]

end RegretHelpers

section RegretHConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem hconvex_round_bound
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {η : ℝ} (hη : 0 < η) {xStar x₁ : M} (hxStar : xStar ∈ X)
    {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T 0 (fun _ ↦ η) x₁ x y g) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    f i t (x i t) - f i t xStar ≤
      (η * L ^ 2) / 2 +
        (1 / (2 * η)) * (dist xStar (x i t) ^ 2 - dist xStar (y i (t + 1)) ^ 2) := by
  set z : M := TauCeti.Manifold.riemannianExp I M (x i t) (-η • g i t)
  have hsubg :
      RiemannianGeometry.scaledBusemann I (x i t) (g i t) xStar ≤
        f i t xStar - f i t (x i t) :=
    (Optimization.mem_horosphericalSubdifferential_iff I).mp
      (hrun.subgrad_mem_of_eq_zero rfl ht) xStar
  have hlog : -PaperLib.Manifold.minGeodesicLog I (x i t) z = η • g i t := by
    dsimp only [z]
    rw [hM.minGeodesicLog_riemannianExp, neg_smul, neg_neg]
  have hbus_scale :
      RiemannianGeometry.scaledBusemann I (x i t) (-PaperLib.Manifold.minGeodesicLog I (x i t) z)
        xStar = η * RiemannianGeometry.scaledBusemann I (x i t) (g i t) xStar := by
    rw [hlog]
    exact RiemannianGeometry.scaledBusemann_smul_of_nonneg I (x i t) (g i t) hη.le xStar
  have h3pt := hM.dist_sq_le_add_two_scaledBusemann xStar (x i t) z
  rw [hbus_scale] at h3pt
  have hnorm_g : ‖g i t‖ ≤ L := hrun.norm_subgrad_le hW hf le_rfl ht
  have hz_dist : dist z (x i t) ≤ η * L := by
    rw [dist_comm, ← PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic (x i t) z)]
    dsimp only [z]
    rw [hM.minGeodesicLog_riemannianExp, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hη.le),
      neg_neg]
    exact mul_le_mul_of_nonneg_left hnorm_g hη.le
  have hz_sq : dist z (x i t) ^ 2 ≤ η ^ 2 * L ^ 2 := by
    calc dist z (x i t) ^ 2 ≤ (η * L) ^ 2 := pow_le_pow_left₀ dist_nonneg hz_dist 2
      _ = η ^ 2 * L ^ 2 := by ring
  have hy_dist : dist (y i (t + 1)) xStar ≤ dist z xStar := by
    rw [hrun.proj_step i t ht]
    exact dist_metricProj_le_dist hM hX hxStar z
  have hy_sq : dist xStar (y i (t + 1)) ^ 2 ≤ dist z xStar ^ 2 := by
    rw [dist_comm xStar (y i (t + 1))]
    exact pow_le_pow_left₀ dist_nonneg hy_dist 2
  have h2η_pos : 0 < 2 * η := by positivity
  have hsubg_scaled :
      2 * η * RiemannianGeometry.scaledBusemann I (x i t) (g i t) xStar ≤
        2 * η * (f i t xStar - f i t (x i t)) :=
    mul_le_mul_of_nonneg_left hsubg h2η_pos.le
  have hmul :
      2 * η * (f i t (x i t) - f i t xStar) ≤
        η ^ 2 * L ^ 2 + (dist xStar (x i t) ^ 2 - dist xStar (y i (t + 1)) ^ 2) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul h2η_pos.le
  rw [mul_div_cancel_left₀ _ h2η_pos.ne'] at hdiv
  calc f i t (x i t) - f i t xStar
      ≤ (η ^ 2 * L ^ 2 + (dist xStar (x i t) ^ 2 - dist xStar (y i (t + 1)) ^ 2)) / (2 * η) := hdiv
    _ = (η * L ^ 2) / 2 +
          (1 / (2 * η)) * (dist xStar (x i t) ^ 2 - dist xStar (y i (t + 1)) ^ 2) := by
        field_simp [hη.ne']

/-- **Curvature-independent regret for h-convex objectives**: under standing feasible-set, network,
and local loss assumptions on a Hadamard manifold $M$, for any comparator $x^\ast \in \mathcal{X}$
and horizon $T \ge 1$, a D-ROGD run with constant step size $\eta = 1/\sqrt{T}$ achieves static
regret at most
$\bigl(\frac{2L^2\sigma_2(W)}{1 - \sigma_2(W)} + \frac{L^2 + D^2}{2}\bigr)\sqrt{T}$. -/
theorem regret_hconvex (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    (hT : 1 ≤ T) {xStar : M} (hxStar : xStar ∈ X) {x₁ : M} {x y : Fin n → ℕ → M}
    {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T 0 (fun _ ↦ 1 / √(T : ℝ)) x₁ x y g) :
    staticRegret f x xStar T ≤
      (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W) +
        (L ^ 2 + D ^ 2) / 2) * √(T : ℝ) := by
  set η : ℝ := 1 / √(T : ℝ)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < η := one_div_pos.mpr hsqrtT_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set σ : ℝ := NetworkAssumptions.sigmaTwo W
  have hσ_nonneg : 0 ≤ σ := NetworkAssumptions.sigmaTwo_nonneg W
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hW.sigmaTwo_lt_one
  have hnet_sum : ∑ _t ∈ Finset.Icc 1 (T - 1), η ≤ √(T : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : (T - 1 + 1 - 1 : ℕ) ≤ T := by omega
    have hcardR : ((T - 1 + 1 - 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr hcard
    calc ((T - 1 + 1 - 1 : ℕ) : ℝ) * η ≤ (T : ℝ) * η :=
          mul_le_mul_of_nonneg_right hcardR hη_pos.le
      _ = √(T : ℝ) := by
          dsimp only [η]
          rw [mul_one_div, div_eq_iff hsqrtT_pos.ne', Real.mul_self_sqrt hT_pos.le]
  have hterm1 : networkErrorTerm f x T ≤ (2 * L ^ 2 * σ / (1 - σ)) * √(T : ℝ) := by
    have hle := networkErrorTerm_le hM hX hW hf le_rfl (fun _ _ ↦ hη_pos.le) hrun
    have hcoeff : 0 ≤ 2 * L ^ 2 * σ / (1 - σ) := by positivity
    exact hle.trans (mul_le_mul_of_nonneg_left hnet_sum hcoeff)
  let φ : ℕ → ℝ := fun t ↦ ∑ i : Fin n, dist xStar (x i t) ^ 2
  have hround_sum : ∀ t ∈ Finset.Icc 1 T,
      ∑ i : Fin n, (f i t (x i t) - f i t xStar) ≤
        (n : ℝ) * ((η * L ^ 2) / 2) + (1 / (2 * η)) * (φ t - φ (t + 1)) := by
    intro t ht
    have hcons : φ (t + 1) ≤ ∑ i : Fin n, dist xStar (y i (t + 1)) ^ 2 := by
      have heq : φ (t + 1) = ∑ i : Fin n,
          dist xStar
            (Optimization.weightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1))) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hrun.consensus_step i t ht]
      rw [heq]
      exact consensus_sum_dist_sq_le hM hW (fun j ↦ y j (t + 1)) xStar
    calc ∑ i : Fin n, (f i t (x i t) - f i t xStar)
        ≤ ∑ i : Fin n,
            ((η * L ^ 2) / 2 +
              (1 / (2 * η)) * (dist xStar (x i t) ^ 2 - dist xStar (y i (t + 1)) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦
            hconvex_round_bound hM hX hW hf hη_pos hxStar hrun ht
      _ = (n : ℝ) * ((η * L ^ 2) / 2) +
            (1 / (2 * η)) * (φ t - ∑ i : Fin n, dist xStar (y i (t + 1)) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_sub_distrib, φ]
      _ ≤ (n : ℝ) * ((η * L ^ 2) / 2) + (1 / (2 * η)) * (φ t - φ (t + 1)) := by
          gcongr
  have hphi1 : φ 1 ≤ (n : ℝ) * D ^ 2 := by
    calc φ 1 = ∑ i : Fin n, dist xStar x₁ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hrun.init_eq i]
      _ ≤ ∑ _i : Fin n, D ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦
            pow_le_pow_left₀ dist_nonneg (hX.diam_le xStar hxStar x₁ hrun.init_mem) 2
      _ = (n : ℝ) * D ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hphiT1 : 0 ≤ φ (T + 1) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm2 : optimizationErrorTerm f x xStar T ≤ ((L ^ 2 + D ^ 2) / 2) * √(T : ℝ) := by
    rw [optimizationErrorTerm_eq_average_sum_sub]
    have hsum_le :
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, (f i t (x i t) - f i t xStar) ≤
          (n : ℝ) * ((η * L ^ 2 / 2) * (T : ℝ) + D ^ 2 / (2 * η)) := by
      calc ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, (f i t (x i t) - f i t xStar)
          ≤ ∑ t ∈ Finset.Icc 1 T,
              ((n : ℝ) * ((η * L ^ 2) / 2) + (1 / (2 * η)) * (φ t - φ (t + 1))) :=
            Finset.sum_le_sum hround_sum
        _ = (T : ℝ) * ((n : ℝ) * ((η * L ^ 2) / 2)) +
              (1 / (2 * η)) * ∑ t ∈ Finset.Icc 1 T, (φ t - φ (t + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
              show T + 1 - 1 = T by omega, nsmul_eq_mul, ← Finset.mul_sum]
        _ = (T : ℝ) * ((n : ℝ) * ((η * L ^ 2) / 2)) + (1 / (2 * η)) * (φ 1 - φ (T + 1)) := by
            rw [sum_Icc_sub_succ φ T]
        _ ≤ (T : ℝ) * ((n : ℝ) * ((η * L ^ 2) / 2)) + (1 / (2 * η)) * ((n : ℝ) * D ^ 2) := by
            gcongr
            linarith
        _ = (n : ℝ) * ((η * L ^ 2 / 2) * (T : ℝ) + D ^ 2 / (2 * η)) := by ring
    calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, (f i t (x i t) - f i t xStar)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((η * L ^ 2 / 2) * (T : ℝ) + D ^ 2 / (2 * η))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = (η * L ^ 2 / 2) * (T : ℝ) + D ^ 2 / (2 * η) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ = ((L ^ 2 + D ^ 2) / 2) * √(T : ℝ) := by
          dsimp only [η]
          have hsq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
          field_simp [hsqrtT_pos.ne']
          rw [hsq]
          ring
  rw [staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm]
  calc networkErrorTerm f x T + optimizationErrorTerm f x xStar T
      ≤ (2 * L ^ 2 * σ / (1 - σ)) * √(T : ℝ) + ((L ^ 2 + D ^ 2) / 2) * √(T : ℝ) :=
        add_le_add hterm1 hterm2
    _ = (2 * L ^ 2 * σ / (1 - σ) + (L ^ 2 + D ^ 2) / 2) * √(T : ℝ) := by ring

/-- **Regret for h-convex objectives (best fixed decision)**: curvature-independent static regret
bound for h-convex losses relative to a best fixed hindsight decision
`IsBestFixedDecision X f T xStar`. -/
theorem regret_hconvex_of_isBestFixedDecision (hM : RiemannianGeometry.IsHadamardManifold I M)
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    (hT : 1 ≤ T) {xStar : M} (hxStar : IsBestFixedDecision X f T xStar)
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T 0 (fun _ ↦ 1 / √(T : ℝ)) x₁ x y g) :
    staticRegret f x xStar T ≤
      (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W) +
        (L ^ 2 + D ^ 2) / 2) * √(T : ℝ) :=
  regret_hconvex hM hX hW hf hT (isBestFixedDecision_iff.mp hxStar).1 hrun

/-- **Regret for h-convex objectives (existence)**: under standing assumptions and horospherical
convexity of every local loss, there exist a best fixed decision and a D-ROGD run achieving the
curvature-independent $O(\sqrt{T})$ regret bound. -/
theorem exists_drogd_regret_hconvex (hM : RiemannianGeometry.IsHadamardManifold I M)
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    (hh : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T, Optimization.IsHorosphericallyConvex I (f i t))
    (hT : 1 ≤ T) {x₁ : M} (hx₁ : x₁ ∈ X) :
    ∃ (xStar : M) (x y : Fin n → ℕ → M) (g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)),
      IsBestFixedDecision X f T xStar ∧
      IsDROGDRun hM hX W f T 0 (fun _ ↦ 1 / √(T : ℝ)) x₁ x y g ∧
      staticRegret f x xStar T ≤
        (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W) +
          (L ^ 2 + D ^ 2) / 2) * √(T : ℝ) := by
  obtain ⟨xStar, hxStar⟩ := exists_isBestFixedDecision hX hf
  obtain ⟨x, y, g, hrun⟩ :=
    exists_isDROGDRun_of_isHorosphericallyConvex hM hX W f T (fun _ ↦ 1 / √(T : ℝ)) hx₁ hh
  exact ⟨xStar, x, y, g, hxStar, hrun,
    regret_hconvex_of_isBestFixedDecision hM hX hW hf hT hxStar hrun⟩

end RegretHConvex

/-! ### 4. Regret for Strongly Horospherically Convex Objectives -/

section RegretStronglyHConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem sum_inv_mul_Icc_le {μ : ℝ} (hμ : 0 < μ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ)) ≤ (1 / μ) * (1 + Real.log (T : ℝ)) := by
  have hfac :
      ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ)) =
        (1 / μ) * ∑ t ∈ Finset.Icc 1 T, ((t : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hIcc : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 T := by simp
  have hterm : ∀ t ∈ Finset.Icc 2 T,
      ((t : ℝ))⁻¹ ≤ Real.log (t : ℝ) - Real.log ((t - 1 : ℕ) : ℝ) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht1_pos ht_pos)
    have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    rw [Real.log_div ht1_pos.ne' ht_pos.ne'] at hlog
    rw [hsub] at hlog ⊢
    have hfrac : ((t : ℝ) - 1) / (t : ℝ) - 1 = -((t : ℝ))⁻¹ := by
      field_simp [ht_pos.ne']
      ring
    linarith
  have htele :
      ∑ t ∈ Finset.Icc 2 T, (Real.log (t : ℝ) - Real.log ((t - 1 : ℕ) : ℝ)) =
        Real.log (T : ℝ) := by
    have hIcc2 : Finset.Icc 2 T = Finset.Ico 2 (T + 1) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc2, Finset.sum_Ico_eq_sum_range, show T + 1 - 2 = T - 1 by omega]
    have hshift :
        ∑ k ∈ Finset.range (T - 1),
            (Real.log ((2 + k : ℕ) : ℝ) - Real.log ((2 + k - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (T - 1),
            (Real.log (((k + 1) + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 + k - 1 = k + 1 by omega, show 2 + k = k + 1 + 1 by omega]
    rw [hshift, Finset.sum_range_sub (fun k ↦ Real.log ((k + 1 : ℕ) : ℝ)) (T - 1),
      Nat.sub_add_cancel hT, Nat.zero_add, Nat.cast_one, Real.log_one, sub_zero]
  have hsum_inv : ∑ t ∈ Finset.Icc 1 T, ((t : ℝ))⁻¹ ≤ 1 + Real.log (T : ℝ) := by
    rw [hIcc, Finset.sum_insert h1_not_mem, Nat.cast_one, inv_one]
    linarith [(Finset.sum_le_sum hterm).trans_eq htele]
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hsum_inv (one_div_nonneg.mpr hμ.le)

private theorem stronghconvex_round_bound
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 < μ) {xStar x₁ : M} (hxStar : xStar ∈ X)
    {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ (fun t ↦ 1 / (μ * (t : ℝ))) x₁ x y g)
    {i : Fin n} {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    f i t (x i t) - f i t xStar ≤
      (1 / (μ * (t : ℝ))) * L ^ 2 / 2 +
        (μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x i t) ^ 2 -
        (μ * (t : ℝ) / 2) * dist xStar (y i (t + 1)) ^ 2 := by
  have ht' := Finset.mem_Icc.mp ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht'.1
  set ηt : ℝ := 1 / (μ * (t : ℝ))
  have hηt_pos : 0 < ηt := one_div_pos.mpr (mul_pos hμ ht_pos)
  set v : TangentSpace I (x i t) := g i t
  set w : TangentSpace I (x i t) := -(1 / μ) • v
  set u : M := TauCeti.Manifold.riemannianExp I M (x i t) w
  set z : M := TauCeti.Manifold.riemannianExp I M (x i t) (-ηt • v)
  have hsubg :
      -(1 / (2 * μ)) * ‖v‖ ^ 2 + (μ / 2) * dist u xStar ^ 2 ≤ f i t xStar - f i t (x i t) :=
    (Optimization.mem_strongHorosphericalSubdifferential_iff I).mp
      (hrun.subgrad_mem_of_pos hμ ht) xStar
  have hmin : ‖w‖ ≤ dist (x i t) u := by
    dsimp only [u]
    rw [← PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic (x i t) _),
      hM.minGeodesicLog_riemannianExp]
  have hγ : TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic I M (x i t) w)
      (x i t) u :=
    TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hmin
  set s : ℝ := μ * ηt
  have hs_eq : s = (t : ℝ)⁻¹ := by
    dsimp only [s, ηt]
    field_simp [hμ.ne', ht_pos.ne']
  have ht_ge_one : (1 : ℝ) ≤ t := by exact_mod_cast ht'.1
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hs_eq]
    exact ⟨inv_nonneg.mpr ht_pos.le, inv_le_one_of_one_le₀ ht_ge_one⟩
  have hγs : TauCeti.Manifold.maximalGeodesic I M (x i t) w s = z := by
    have hvec : s • w = -ηt • v := by
      dsimp only [w, s]
      rw [neg_smul, smul_neg, smul_smul, ← neg_smul]
      congr 1
      field_simp [hμ.ne']
    rw [← TauCeti.Manifold.riemannianExp_smul (x i t) w s, hvec]
  have hcat_ineq :
      dist xStar z ^ 2 ≤
        (1 - s) * dist xStar (x i t) ^ 2 + s * dist xStar u ^ 2 -
          s * (1 - s) * dist (x i t) u ^ 2 := by
    let _ := hM.toIsCATZeroSpace
    by_cases hv0 : v = 0
    · have hw0 : w = 0 := by simp [w, hv0]
      have hz0 : z = x i t := by simp [z, hv0]
      have hu0 : u = x i t := by simp [u, hw0]
      rw [hz0, hu0, dist_self, zero_pow two_ne_zero, mul_zero, sub_zero]
      linarith
    · have hstew := TauCeti.IsCATZeroSpace.stewart_ineq hγ hs_mem hγs (a := xStar)
      have hdu_pos : 0 < dist (x i t) u := by
        have hdu_eq : dist (x i t) u = (1 / μ) * ‖v‖ := by
          dsimp only [u, w]
          rw [← PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic (x i t) _),
            hM.minGeodesicLog_riemannianExp, norm_smul,
            Real.norm_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hμ.le)), neg_neg]
        rw [hdu_eq]
        exact mul_pos (one_div_pos.mpr hμ) (norm_pos_iff.mpr hv0)
      have hdzx : dist z (x i t) = s * dist (x i t) u := by
        rw [← hγs, dist_comm]
        exact hγ.dist_source_apply hs_mem
      have hdzu : dist z u = (1 - s) * dist (x i t) u := by
        rw [← hγs]
        exact hγ.dist_apply_target hs_mem
      rw [hdzx, hdzu, dist_comm z xStar, dist_comm xStar u] at hstew
      have hmul :
          dist (x i t) u * dist xStar z ^ 2 ≤
            dist (x i t) u *
              ((1 - s) * dist xStar (x i t) ^ 2 + s * dist u xStar ^ 2 -
                s * (1 - s) * dist (x i t) u ^ 2) := by
        linarith
      rw [dist_comm xStar u]
      exact le_of_mul_le_mul_left hmul hdu_pos
  have hdu_sq : dist (x i t) u ^ 2 = (1 / μ) ^ 2 * ‖v‖ ^ 2 := by
    have hdu : dist (x i t) u = (1 / μ) * ‖v‖ := by
      dsimp only [u, w]
      rw [← PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic (x i t) _),
        hM.minGeodesicLog_riemannianExp, norm_smul,
        Real.norm_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hμ.le)), neg_neg]
    rw [hdu, mul_pow]
  have hy_sq : dist xStar (y i (t + 1)) ^ 2 ≤ dist xStar z ^ 2 := by
    have hyd : dist (y i (t + 1)) xStar ≤ dist z xStar := by
      rw [hrun.proj_step i t ht]
      exact dist_metricProj_le_dist hM hX hxStar z
    rw [dist_comm xStar (y i (t + 1)), dist_comm xStar z]
    exact pow_le_pow_left₀ dist_nonneg hyd 2
  have hnorm_v : ‖v‖ ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hrun.norm_subgrad_le hW hf hμ.le ht) 2
  have hcat_div := div_le_div_of_nonneg_right hcat_ineq (by positivity : (0 : ℝ) ≤ 2 * ηt)
  have ht_sub1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht'.1, Nat.cast_one]
  have hcoeff1 : (1 - s) / (2 * ηt) = μ * ((t - 1 : ℕ) : ℝ) / 2 := by
    rw [ht_sub1]
    dsimp only [s, ηt]
    field_simp [hμ.ne', ht_pos.ne']
  have hcoeff2 : s / (2 * ηt) = μ / 2 := by
    dsimp only [s, ηt]
    field_simp [hμ.ne', ht_pos.ne']
  have hcoeff3 : s * (1 - s) * ((1 / μ) ^ 2) / (2 * ηt) = 1 / (2 * μ) - ηt / 2 := by
    dsimp only [s, ηt]
    field_simp [hμ.ne', ht_pos.ne']
  have hcoeff4 : 1 / (2 * ηt) = μ * (t : ℝ) / 2 := by
    dsimp only [ηt]
    field_simp [hμ.ne', ht_pos.ne']
  have hcombine :
      (μ * (t : ℝ) / 2) * dist xStar z ^ 2 ≤
        (μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x i t) ^ 2 +
          (μ / 2) * dist xStar u ^ 2 - (1 / (2 * μ) - ηt / 2) * ‖v‖ ^ 2 := by
    rw [hdu_sq] at hcat_div
    calc (μ * (t : ℝ) / 2) * dist xStar z ^ 2
        = dist xStar z ^ 2 / (2 * ηt) := by rw [← hcoeff4]; ring
      _ ≤ ((1 - s) * dist xStar (x i t) ^ 2 + s * dist xStar u ^ 2 -
            s * (1 - s) * ((1 / μ) ^ 2 * ‖v‖ ^ 2)) / (2 * ηt) := hcat_div
      _ = ((1 - s) / (2 * ηt)) * dist xStar (x i t) ^ 2 +
            (s / (2 * ηt)) * dist xStar u ^ 2 -
            (s * (1 - s) * ((1 / μ) ^ 2) / (2 * ηt)) * ‖v‖ ^ 2 := by ring
      _ = (μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x i t) ^ 2 +
            (μ / 2) * dist xStar u ^ 2 - (1 / (2 * μ) - ηt / 2) * ‖v‖ ^ 2 := by
          rw [hcoeff1, hcoeff2, hcoeff3]
  have hy_mul :
      (μ * (t : ℝ) / 2) * dist xStar (y i (t + 1)) ^ 2 ≤ (μ * (t : ℝ) / 2) * dist xStar z ^ 2 :=
    mul_le_mul_of_nonneg_left hy_sq (by positivity)
  have hv_mul : (ηt / 2) * ‖v‖ ^ 2 ≤ ηt * L ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hnorm_v (by positivity : 0 ≤ ηt / 2)
    linarith
  rw [dist_comm u xStar] at hsubg
  have hgoal :
      f i t (x i t) - f i t xStar ≤
        ηt * L ^ 2 / 2 +
          (μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x i t) ^ 2 -
          (μ * (t : ℝ) / 2) * dist xStar (y i (t + 1)) ^ 2 := by
    linarith
  simpa only [ηt] using hgoal

/-- **Curvature-independent regret for $\mu$-strongly h-convex objectives**: under standing
feasible-set, network, and local loss assumptions on a Hadamard manifold $M$, for any comparator
$x^\ast \in \mathcal{X}$ and horizon $T \ge 1$, a D-ROGD run with diminishing step size
$\eta_t = 1/(\mu t)$ achieves static regret at most
$\frac{1}{\mu}\bigl(\frac{2L^2\sigma_2(W)}{1 - \sigma_2(W)} + \frac{L^2}{2}\bigr)(1 + \log T)$. -/
theorem regret_strongly_hconvex (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {xStar : M} (hxStar : xStar ∈ X)
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ (fun t ↦ 1 / (μ * (t : ℝ))) x₁ x y g) :
    staticRegret f x xStar T ≤
      (1 / μ) *
        (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W) +
          L ^ 2 / 2) *
        (1 + Real.log (T : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set σ : ℝ := NetworkAssumptions.sigmaTwo W
  have hσ_nonneg : 0 ≤ σ := NetworkAssumptions.sigmaTwo_nonneg W
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hW.sigmaTwo_lt_one
  have hη_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ 1 / (μ * (t : ℝ)) := fun t _ ↦ by positivity
  have hharm := sum_inv_mul_Icc_le hμ hT
  have hterm1 :
      networkErrorTerm f x T ≤
        (2 * L ^ 2 * σ / (1 - σ)) * ((1 / μ) * (1 + Real.log (T : ℝ))) := by
    have hle := networkErrorTerm_le hM hX hW hf hμ.le hη_nonneg hrun
    have hsub_sum :
        ∑ t ∈ Finset.Icc 1 (T - 1), 1 / (μ * (t : ℝ)) ≤
          ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.sub_le T 1))
        (fun t _ _ ↦ by positivity)
    have hcoeff : 0 ≤ 2 * L ^ 2 * σ / (1 - σ) := by positivity
    exact hle.trans (mul_le_mul_of_nonneg_left (hsub_sum.trans hharm) hcoeff)
  let φ : ℕ → ℝ := fun t ↦ ∑ i : Fin n, dist xStar (x i t) ^ 2
  let ψ : ℕ → ℝ := fun t ↦ (μ * ((t - 1 : ℕ) : ℝ) / 2) * φ t
  have hround_sum : ∀ t ∈ Finset.Icc 1 T,
      ∑ i : Fin n, (f i t (x i t) - f i t xStar) ≤
        (n : ℝ) * ((1 / (μ * (t : ℝ))) * L ^ 2 / 2) + (ψ t - ψ (t + 1)) := by
    intro t ht
    have hcons : φ (t + 1) ≤ ∑ i : Fin n, dist xStar (y i (t + 1)) ^ 2 := by
      have heq : φ (t + 1) = ∑ i : Fin n,
          dist xStar
            (Optimization.weightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1))) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hrun.consensus_step i t ht]
      rw [heq]
      exact consensus_sum_dist_sq_le hM hW (fun j ↦ y j (t + 1)) xStar
    have hpsi_succ : ψ (t + 1) = (μ * (t : ℝ) / 2) * φ (t + 1) := by
      dsimp only [ψ]
      rw [Nat.add_sub_cancel]
    have ht_nonneg : 0 ≤ μ * (t : ℝ) / 2 := by positivity
    calc ∑ i : Fin n, (f i t (x i t) - f i t xStar)
        ≤ ∑ i : Fin n,
            ((1 / (μ * (t : ℝ))) * L ^ 2 / 2 +
              (μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x i t) ^ 2 -
              (μ * (t : ℝ) / 2) * dist xStar (y i (t + 1)) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ stronghconvex_round_bound hM hX hW hf hμ hxStar hrun ht
      _ = (n : ℝ) * ((1 / (μ * (t : ℝ))) * L ^ 2 / 2) +
            (ψ t - (μ * (t : ℝ) / 2) * ∑ i : Fin n, dist xStar (y i (t + 1)) ^ 2) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ψ, φ]
          ring
      _ ≤ (n : ℝ) * ((1 / (μ * (t : ℝ))) * L ^ 2 / 2) + (ψ t - ψ (t + 1)) := by
          rw [hpsi_succ]
          gcongr
  have hpsi1 : ψ 1 = 0 := by
    simp [ψ]
  have hpsiT1 : 0 ≤ ψ (T + 1) := by
    dsimp only [ψ, φ]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm2 :
      optimizationErrorTerm f x xStar T ≤ (1 / μ) * (L ^ 2 / 2) * (1 + Real.log (T : ℝ)) := by
    rw [optimizationErrorTerm_eq_average_sum_sub]
    have hsum_le :
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, (f i t (x i t) - f i t xStar) ≤
          (n : ℝ) * ((L ^ 2 / 2) * ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ))) := by
      calc ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, (f i t (x i t) - f i t xStar)
          ≤ ∑ t ∈ Finset.Icc 1 T,
              ((n : ℝ) * ((1 / (μ * (t : ℝ))) * L ^ 2 / 2) + (ψ t - ψ (t + 1))) :=
            Finset.sum_le_sum hround_sum
        _ = (n : ℝ) * ((L ^ 2 / 2) * ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ))) +
              (ψ 1 - ψ (T + 1)) := by
            rw [Finset.sum_add_distrib, sum_Icc_sub_succ ψ T, Finset.mul_sum, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ ≤ (n : ℝ) * ((L ^ 2 / 2) * ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ))) := by
            linarith
    calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n, (f i t (x i t) - f i t xStar)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((L ^ 2 / 2) * ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = (L ^ 2 / 2) * ∑ t ∈ Finset.Icc 1 T, 1 / (μ * (t : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ ≤ (L ^ 2 / 2) * ((1 / μ) * (1 + Real.log (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (1 / μ) * (L ^ 2 / 2) * (1 + Real.log (T : ℝ)) := by ring
  rw [staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm]
  calc networkErrorTerm f x T + optimizationErrorTerm f x xStar T
      ≤ (2 * L ^ 2 * σ / (1 - σ)) * ((1 / μ) * (1 + Real.log (T : ℝ))) +
          (1 / μ) * (L ^ 2 / 2) * (1 + Real.log (T : ℝ)) := add_le_add hterm1 hterm2
    _ = (1 / μ) * (2 * L ^ 2 * σ / (1 - σ) + L ^ 2 / 2) * (1 + Real.log (T : ℝ)) := by ring

/-- **Regret for $\mu$-strongly h-convex objectives (best fixed decision)**: curvature-independent
static regret bound for $\mu$-strongly h-convex losses relative to an optimal fixed hindsight
decision `IsBestFixedDecision X f T xStar`. -/
theorem regret_strongly_hconvex_of_isBestFixedDecision
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {xStar : M} (hxStar : IsBestFixedDecision X f T xStar)
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ (fun t ↦ 1 / (μ * (t : ℝ))) x₁ x y g) :
    staticRegret f x xStar T ≤
      (1 / μ) *
        (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W) +
          L ^ 2 / 2) *
        (1 + Real.log (T : ℝ)) :=
  regret_strongly_hconvex hM hX hW hf hμ hT (isBestFixedDecision_iff.mp hxStar).1 hrun

/-- **Regret for $\mu$-strongly h-convex objectives (existence)**: under standing assumptions and
$\mu$-strong horospherical convexity of every local loss, there exist a best fixed decision and a
D-ROGD run achieving the curvature-independent $O(\mu^{-1} \log T)$ regret bound. -/
theorem exists_drogd_regret_strongly_hconvex (hM : RiemannianGeometry.IsHadamardManifold I M)
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 < μ)
    (hsh : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T,
      Optimization.IsStronglyHorosphericallyConvex I μ (f i t))
    (hT : 1 ≤ T) {x₁ : M} (hx₁ : x₁ ∈ X) :
    ∃ (xStar : M) (x y : Fin n → ℕ → M) (g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)),
      IsBestFixedDecision X f T xStar ∧
      IsDROGDRun hM hX W f T μ (fun t ↦ 1 / (μ * (t : ℝ))) x₁ x y g ∧
      staticRegret f x xStar T ≤
        (1 / μ) *
          (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W) +
            L ^ 2 / 2) *
          (1 + Real.log (T : ℝ)) := by
  obtain ⟨xStar, hxStar⟩ := exists_isBestFixedDecision hX hf
  obtain ⟨x, y, g, hrun⟩ :=
    exists_isDROGDRun_of_isStronglyHorosphericallyConvex hM hX W f T hμ
      (fun t ↦ 1 / (μ * (t : ℝ))) hx₁ hsh
  exact ⟨xStar, x, y, g, hxStar, hrun,
    regret_strongly_hconvex_of_isBestFixedDecision hM hX hW hf hμ hT hxStar hrun⟩

end RegretStronglyHConvex

/-! ### 5. Spectral-Gap Specialization and Decentralized Non-Vacuity Witnesses -/

section RemarkAndWitness

section Specialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Complete-graph specialization (h-convex case)**: when $\sigma_2(W) = 0$, the network error
term vanishes and the regret bound simplifies to $\frac{L^2 + D^2}{2}\sqrt{T}$. -/
theorem regret_hconvex_of_sigmaTwo_eq_zero (hM : RiemannianGeometry.IsHadamardManifold I M)
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    (hT : 1 ≤ T) {xStar : M} (hxStar : xStar ∈ X) {x₁ : M} {x y : Fin n → ℕ → M}
    {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T 0 (fun _ ↦ 1 / √(T : ℝ)) x₁ x y g)
    (hσ : NetworkAssumptions.sigmaTwo W = 0) :
    staticRegret f x xStar T ≤ ((L ^ 2 + D ^ 2) / 2) * √(T : ℝ) := by
  have h := regret_hconvex hM hX hW hf hT hxStar hrun
  rw [hσ] at h
  simpa using h

/-- **Complete-graph specialization (strongly h-convex case)**: when $\sigma_2(W) = 0$, the
network error term vanishes and the regret bound simplifies to
$\frac{L^2}{2\mu}(1 + \log T)$. -/
theorem regret_strongly_hconvex_of_sigmaTwo_eq_zero
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {xStar : M} (hxStar : xStar ∈ X)
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ (fun t ↦ 1 / (μ * (t : ℝ))) x₁ x y g)
    (hσ : NetworkAssumptions.sigmaTwo W = 0) :
    staticRegret f x xStar T ≤ (L ^ 2 / (2 * μ)) * (1 + Real.log (T : ℝ)) := by
  have h := regret_strongly_hconvex hM hX hW hf hμ hT hxStar hrun
  rw [hσ] at h
  calc staticRegret f x xStar T
      ≤ (1 / μ) * (2 * L ^ 2 * 0 / (1 - 0) + L ^ 2 / 2) * (1 + Real.log (T : ℝ)) := h
    _ = (L ^ 2 / (2 * μ)) * (1 + Real.log (T : ℝ)) := by ring

end Specialization

/-- Concrete $2 \times 2$ symmetric doubly stochastic communication matrix with diagonal entries
$3/4$ and off-diagonal entries $1/4$, having spectral gap $1 - \sigma_2(W) = 1/2$. -/
noncomputable def witnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4

/-- Definitional unfolding identity for `witnessMatrix`. -/
theorem witnessMatrix_def :
    witnessMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4 := by
  rw [witnessMatrix]

/-- Entry evaluation lemma for `witnessMatrix`. -/
@[simp]
theorem witnessMatrix_apply (i j : Fin 2) :
    witnessMatrix i j = if i = j then 3 / 4 else 1 / 4 := by
  rw [witnessMatrix_def, Matrix.of_apply]

/-- The $2 \times 2$ witness communication matrix has second-largest singular value
$\sigma_2(W) = 1/2$. -/
theorem sigmaTwo_witnessMatrix : NetworkAssumptions.sigmaTwo witnessMatrix = 1 / 2 := by
  rw [NetworkAssumptions.sigmaTwo_def]
  set T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin witnessMatrix
  have hW_symm : witnessMatrix.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hW_symm)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (√2)⁻¹)
  let e₁ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (√2)⁻¹ else -(√2)⁻¹)
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then e₀ else e₁
  have hv0 : v 0 = e₀ := rfl
  have hv1 : v 1 = e₁ := rfl
  have h00 : inner ℝ e₀ e₀ = 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, e₀]
    norm_num [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h01 : inner ℝ e₀ e₁ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, e₀, e₁]
    norm_num
  have h10 : inner ℝ e₁ e₀ = 0 := by
    rw [real_inner_comm]
    exact h01
  have h11 : inner ℝ e₁ e₁ = 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, e₁]
    norm_num [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [hv0] using h00
    · simpa [hv0, hv1] using h01
    · simpa [hv0, hv1] using h10
    · simpa [hv1] using h11
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (basisOfOrthonormalOfCardEqFinrank hv_orth hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb_apply : ∀ i : Fin 2, b i = v i := fun i ↦ by
    dsimp only [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hTe₀ : T e₀ = e₀ := by
    ext i
    change ∑ j : Fin 2, witnessMatrix i j * e₀.ofLp j = e₀.ofLp i
    fin_cases i <;> simp [Fin.sum_univ_two, e₀] <;> ring
  have hTe₁ : T e₁ = (1 / 2 : ℝ) • e₁ := by
    ext i
    change ∑ j : Fin 2, witnessMatrix i j * e₁.ofLp j = (1 / 2 : ℝ) * e₁.ofLp i
    fin_cases i <;> simp [Fin.sum_univ_two, e₁] <;> ring
  set G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.adjoint T ∘ₗ T
  have hG_symm : G.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hG_apply : ∀ x : EuclideanSpace ℝ (Fin 2), G x = T (T x) := fun x ↦ by
    change (LinearMap.adjoint T) (T x) = T (T x)
    rw [hT_symm.adjoint_eq]
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 4
  have hμ0 : μ 0 = 1 := rfl
  have hμ1 : μ 1 = 1 / 4 := rfl
  have hμ_anti : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ]; norm_num
  have hGb : ∀ i : Fin 2, G (b i) = μ i • b i := fun i ↦ by
    rw [hb_apply]
    fin_cases i
    · change G e₀ = (1 : ℝ) • e₀
      rw [one_smul, hG_apply, hTe₀, hTe₀]
    · change G e₁ = (1 / 4 : ℝ) • e₁
      rw [hG_apply, hTe₁, map_smul, hTe₁, smul_smul]
      norm_num
  have heig := hG_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hμ_anti hGb
  change T.singularValues ((1 : Fin 2) : ℕ) = 1 / 2
  rw [T.singularValues_fin finrank_euclideanSpace_fin 1, heig, hμ1,
    show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The $2 \times 2$ witness communication matrix satisfies `NetworkAssumptions`. -/
theorem networkAssumptions_witnessMatrix : NetworkAssumptions witnessMatrix where
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  doublyStochastic := by
    rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  secondSingularValue_lt_one := by
    rw [← NetworkAssumptions.sigmaTwo_def, sigmaTwo_witnessMatrix]
    norm_num

/-- Distinct agent target points in $\mathbb{R}^2$ inside the unit closed ball. -/
noncomputable def witnessTargets : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0)

/-- Definitional unfolding identity for `witnessTargets`. -/
theorem witnessTargets_def :
    witnessTargets =
      fun i : Fin 2 ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0) := by
  funext i
  rw [witnessTargets]

/-- Evaluation lemma for `witnessTargets`. -/
@[simp]
theorem witnessTargets_apply (i : Fin 2) :
    witnessTargets i = WithLp.toLp 2 (fun j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0) := by
  rw [witnessTargets_def]

/-- The two witness agents have distinct target points. -/
theorem witnessTargets_zero_ne_one : witnessTargets 0 ≠ witnessTargets 1 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp at h0

private theorem witnessTargets_mem_closedBall (i : Fin 2) :
    witnessTargets i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖witnessTargets i‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp
  nlinarith [norm_nonneg (witnessTargets i)]

/-- The unit closed ball in $\mathbb{R}^2$ satisfies `FeasibleSetAssumptions` with diameter
bound $D = 2$. -/
theorem feasibleSetAssumptions_unitBall :
    FeasibleSetAssumptions (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 where
  nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  compact := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  geodesicallyConvex := by
    have hM := RiemannianGeometry.isHadamardManifold_model_space (EuclideanSpace ℝ (Fin 2))
    let _ := hM.toIsCATZeroSpace
    exact Metric.isGeodesicallyConvex_closedBall 0 1
  diam_le x hx y hy := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num

/-- The distance-to-target losses $f_{i,t}(x) = d(x, c_i)$ satisfy `LocalLossAssumptions` with
$r = 1$ and $L = 1$. -/
theorem localLossAssumptions_witnessDist {T : ℕ} :
    LocalLossAssumptions (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun i _ x ↦ dist x (witnessTargets i)) T 1 1 where
  radius_pos := one_pos
  lipschitz_nonneg := zero_le_one
  lipschitzOn i _ _ := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.coe_toNNReal 1 zero_le_one, one_mul, Real.dist_eq]
    exact abs_dist_sub_le x y (witnessTargets i)

/-- The half-squared-distance losses $f_{i,t}(x) = \frac{1}{2} d(x, c_i)^2$ satisfy
`LocalLossAssumptions` on the $1$-thickening of the unit closed ball with $r = 1$ and $L = 3$. -/
theorem localLossAssumptions_witnessHalfDistSq {T : ℕ} :
    LocalLossAssumptions (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun i _ x ↦ (1 / 2 : ℝ) * dist x (witnessTargets i) ^ 2) T 1 3 where
  radius_pos := one_pos
  lipschitz_nonneg := by norm_num
  lipschitzOn i _ _ := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal 3 (by norm_num), Real.dist_eq]
    have hcomp := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hbound : ∀ u ∈ thickeningSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1,
        dist u (witnessTargets i) ≤ 3 := by
      intro u hu
      rw [mem_thickeningSet_iff] at hu
      obtain ⟨z, hz, huz⟩ := hcomp.exists_infDist_eq_dist hne u
      have hz0 : dist z 0 ≤ 1 := by simpa using hz
      have hci : dist 0 (witnessTargets i) ≤ 1 := by
        simpa [dist_comm] using witnessTargets_mem_closedBall i
      have htri1 : dist u (witnessTargets i) ≤ dist u z + dist z (witnessTargets i) :=
        dist_triangle u z (witnessTargets i)
      have htri2 : dist z (witnessTargets i) ≤ dist z 0 + dist 0 (witnessTargets i) :=
        dist_triangle z 0 (witnessTargets i)
      linarith
    have hx_bound := hbound x hx
    have hy_bound := hbound y hy
    have hdiff :
        (1 / 2 : ℝ) * dist x (witnessTargets i) ^ 2 -
            (1 / 2 : ℝ) * dist y (witnessTargets i) ^ 2 =
          (1 / 2 : ℝ) * (dist x (witnessTargets i) + dist y (witnessTargets i)) *
            (dist x (witnessTargets i) - dist y (witnessTargets i)) := by
      ring
    rw [hdiff, abs_mul, abs_mul]
    have hsum_abs :
        |(1 / 2 : ℝ)| * |dist x (witnessTargets i) + dist y (witnessTargets i)| ≤ 3 := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      linarith
    have htri : |dist x (witnessTargets i) - dist y (witnessTargets i)| ≤ dist x y :=
      abs_dist_sub_le x y (witnessTargets i)
    calc |(1 / 2 : ℝ)| * |dist x (witnessTargets i) + dist y (witnessTargets i)| *
            |dist x (witnessTargets i) - dist y (witnessTargets i)|
        ≤ 3 * dist x y := mul_le_mul hsum_abs htri (abs_nonneg _) (by norm_num)

/-- **Joint non-vacuity witness (h-convex case)**: concrete $2$-agent decentralized instance on
$\mathbb{R}^2$ with $\mathcal{X} = \overline{B}(0, 1)$ ($D = 2$), $\sigma_2(W) = 1/2$, distinct
agent objectives $f_{i,t}(x) = d(x, c_i)$ ($L = 1$), and instantiated `exists_drogd_regret_hconvex`
for every horizon $T \ge 1$. -/
theorem joint_nonvacuity_witness_hconvex {T : ℕ} (hT : 1 ≤ T) :
    ∃ (xStar : EuclideanSpace ℝ (Fin 2)) (x y : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2))
      (g : ∀ (i : Fin 2) (t : ℕ), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (x i t)),
      IsBestFixedDecision (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun i _ x ↦ dist x (witnessTargets i)) T xStar ∧
      IsDROGDRun (RiemannianGeometry.isHadamardManifold_model_space (EuclideanSpace ℝ (Fin 2)))
        feasibleSetAssumptions_unitBall witnessMatrix
        (fun i _ x ↦ dist x (witnessTargets i)) T 0 (fun _ ↦ 1 / √(T : ℝ)) 0 x y g ∧
      staticRegret (fun i _ x ↦ dist x (witnessTargets i)) x xStar T ≤
        (9 / 2 : ℝ) * √(T : ℝ) := by
  have hM := RiemannianGeometry.isHadamardManifold_model_space (EuclideanSpace ℝ (Fin 2))
  have hh : ∀ i : Fin 2, ∀ t ∈ Finset.Icc 1 T,
      Optimization.IsHorosphericallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun x ↦ dist x (witnessTargets i)) := fun i _ _ ↦
    Optimization.isHorosphericallyConvex_dist_model_space 2 (witnessTargets i)
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  obtain ⟨xStar, x, y, g, hbest, hrun, hreg⟩ :=
    exists_drogd_regret_hconvex hM feasibleSetAssumptions_unitBall
      networkAssumptions_witnessMatrix (localLossAssumptions_witnessDist (T := T)) hh hT hx0
  rw [sigmaTwo_witnessMatrix] at hreg
  refine ⟨xStar, x, y, g, hbest, hrun, ?_⟩
  linarith

/-- **Joint non-vacuity witness ($\mu$-strongly h-convex case)**: concrete $2$-agent
decentralized instance on $\mathbb{R}^2$ with $\mathcal{X} = \overline{B}(0, 1)$ ($D = 2$),
$\sigma_2(W) = 1/2$, distinct agent objectives $f_{i,t}(x) = \frac{1}{2} d(x, c_i)^2$ ($\mu = 1$,
$r = 1$, $L = 3$), and instantiated `exists_drogd_regret_strongly_hconvex` for every horizon
$T \ge 1$. -/
theorem joint_nonvacuity_witness_strongly_hconvex {T : ℕ} (hT : 1 ≤ T) :
    ∃ (xStar : EuclideanSpace ℝ (Fin 2)) (x y : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2))
      (g : ∀ (i : Fin 2) (t : ℕ), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (x i t)),
      IsBestFixedDecision (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun i _ x ↦ (1 / 2 : ℝ) * dist x (witnessTargets i) ^ 2) T xStar ∧
      IsDROGDRun (RiemannianGeometry.isHadamardManifold_model_space (EuclideanSpace ℝ (Fin 2)))
        feasibleSetAssumptions_unitBall witnessMatrix
        (fun i _ x ↦ (1 / 2 : ℝ) * dist x (witnessTargets i) ^ 2) T 1
        (fun t ↦ 1 / ((1 : ℝ) * (t : ℝ))) 0 x y g ∧
      staticRegret (fun i _ x ↦ (1 / 2 : ℝ) * dist x (witnessTargets i) ^ 2) x xStar T ≤
        (45 / 2 : ℝ) * (1 + Real.log (T : ℝ)) := by
  have hM := RiemannianGeometry.isHadamardManifold_model_space (EuclideanSpace ℝ (Fin 2))
  have hsh : ∀ i : Fin 2, ∀ t ∈ Finset.Icc 1 T,
      Optimization.IsStronglyHorosphericallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
        (fun x ↦ (1 / 2 : ℝ) * dist x (witnessTargets i) ^ 2) := fun i _ _ ↦
    Optimization.isStronglyHorosphericallyConvex_half_dist_sq_model_space 2 (witnessTargets i)
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  obtain ⟨xStar, x, y, g, hbest, hrun, hreg⟩ :=
    exists_drogd_regret_strongly_hconvex hM feasibleSetAssumptions_unitBall
      networkAssumptions_witnessMatrix (localLossAssumptions_witnessHalfDistSq (T := T))
      one_pos hsh hT hx0
  rw [sigmaTwo_witnessMatrix] at hreg
  refine ⟨xStar, x, y, g, hbest, hrun, ?_⟩
  linarith

end RemarkAndWitness

end Papers.arxiv_2609_13646

end
