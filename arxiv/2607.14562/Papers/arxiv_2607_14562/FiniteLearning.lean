module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bourama Toni, "Beyond Archimedean
   Intelligence: Toward an Intrinsic p-Adic Theory of Learning", arXiv:2607.14562,
   https://arxiv.org/abs/2607.14562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2607_14562.BallTreeDynamics
public import Papers.arxiv_2607_14562.PrefixCorrespondence

/-!
# Finite Hierarchical Learning Systems on $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$

This module formalizes Section 8 ("From Intrinsic Theory to Finite Computation") of Bourama Toni,
*Beyond Archimedean Intelligence: Toward an Intrinsic $p$-Adic Theory of Learning*
(`arXiv:2607.14562`, `main.tex`), constructing the finite truncated
learning system $\mathfrak{L}_p^{(N)} = (\mathbb{X}_N, \mathcal{B}_N, \mu_N, \mathcal{L}_N)$ over
$\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$ and establishing its exact compatibility with the
infinite $\mathbb{Z}_p$ intrinsic learning system $\mathfrak{L}_p$ under the canonical truncation
projection $\pi_N : \mathbb{Z}_p \to \mathbb{X}_N$.

## Main declarations

- **Projected tree balls on $\mathbb{X}_N$**:
  `PadicLearning.truncNodeBall`, `PadicLearning.truncNodeBall_def`,
  `PadicLearning.measurableSet_truncNodeBall`, `PadicLearning.truncNodeBall_root`,
  `PadicLearning.truncNodeBall_eq_truncBall`, `PadicLearning.truncNodeBall_eq_singleton`,
  `PadicLearning.truncProj_preimage_truncNodeBall`,
  `PadicLearning.truncNodeBall_mem_truncBallFamily`, `PadicLearning.truncBallOrderIso_toBall`,
  `PadicLearning.truncNodeBall_subset_iff`,
  `PadicLearning.truncNodeBall_injective_on_levelNodes`,
  `PadicLearning.pairwiseDisjoint_truncNodeBall_levelNodes`,
  `PadicLearning.biUnion_truncNodeBall_levelNodes`, `PadicLearning.card_truncNodeBall`,
  `PadicLearning.truncNodeBall_children_subset`,
  `PadicLearning.pairwiseDisjoint_truncNodeBall_children`,
  `PadicLearning.iUnion_truncNodeBall_children`.
- **Finite uniform and conditional ball measures on $\mathbb{X}_N$**:
  `PadicLearning.truncUniformMeasure`, `PadicLearning.isProbabilityMeasure_truncUniformMeasure`,
  `PadicLearning.truncUniformMeasure_singleton`,
  `PadicLearning.truncUniformMeasure_truncNodeBall`, `PadicLearning.truncUniformProb`,
  `PadicLearning.truncUniformProb_singleton`, `PadicLearning.truncUniformProb_truncNodeBall`,
  `PadicLearning.map_truncProj_padicIntHaarProb`, `PadicLearning.truncBallMeasure`,
  `PadicLearning.isProbabilityMeasure_truncBallMeasure`,
  `PadicLearning.truncBallMeasure_truncNodeBall_eq_one`,
  `PadicLearning.truncBallMeasure_apply_disjoint_eq_zero`,
  `PadicLearning.map_truncProj_ballHaarMeasure`.
- **Finite measure redistribution $\mathcal{L}_{T, k}^{(N)}$ and finite system
  $\mathfrak{L}_p^{(N)}$**:
  `PadicLearning.truncTreeRedistribute`, `PadicLearning.toMeasure_truncTreeRedistribute`,
  `PadicLearning.toMeasure_truncTreeRedistribute_of_lt`,
  `PadicLearning.truncTreeRedistribute_of_le`, `PadicLearning.truncTreeRedistribute_apply_child`,
  `PadicLearning.truncTreeRedistribute_apply_levelNode`,
  `PadicLearning.truncTreeRedistribute_apply_node_of_depth_le`,
  `PadicLearning.map_truncProj_treeRedistribute`, `PadicLearning.truncTreeRedistribute_uniform`,
  `PadicLearning.truncLearningSystem`.
- **Finite intrinsic functionals and exact $\mathfrak{L}_p \to \mathfrak{L}_p^{(N)}$
  compatibility**:
  `PadicLearning.truncBallCollisionIndex`, `PadicLearning.truncBallCollisionIndex_nonneg`,
  `PadicLearning.truncBallCollisionIndex_truncUniformProb`,
  `PadicLearning.isIntrinsicFunctional_truncBallCollisionIndex`,
  `PadicLearning.truncBallCollisionIndex_map_truncProj`,
  `PadicLearning.learningTrajectory_map_truncProj`, `PadicLearning.learnsRelativeTo_trunc_iff`,
  `PadicLearning.learnsRelativeTo_truncLearningSystem_focused`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.14562`):
- **Section 8** (`lines 440–478`, *From Intrinsic Theory to Finite Computation*):
  - Truncated ball hierarchy $\mathcal{B}_N$ on $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$
    retaining the intrinsic tree $\mathcal{T}_p$ through depth $N$ via $\pi_N$ (`lines 442–454`,
    invoking `\label{prop:prefix}`): `PadicLearning.truncNodeBall`,
    `PadicLearning.truncNodeBall_eq_truncBall`, `PadicLearning.truncProj_preimage_truncNodeBall`,
    `PadicLearning.truncBallOrderIso_toBall`,
    `PadicLearning.truncNodeBall_injective_on_levelNodes`,
    `PadicLearning.pairwiseDisjoint_truncNodeBall_levelNodes`,
    `PadicLearning.card_truncNodeBall`, `PadicLearning.pairwiseDisjoint_truncNodeBall_children`,
    `PadicLearning.iUnion_truncNodeBall_children`.
  - Finite learning systems $\mathfrak{L}_p^{(N)} = (\mathbb{X}_N, \mathcal{B}_N, \mu_N,
    \mathcal{L}_N)$ and exact commutation with the intrinsic $\mathbb{Z}_p$ system $\mathfrak{L}_p$
    across depths $< N$ (`lines 454–466`): `PadicLearning.truncUniformMeasure`,
    `PadicLearning.truncUniformProb`, `PadicLearning.map_truncProj_padicIntHaarProb`,
    `PadicLearning.truncBallMeasure`, `PadicLearning.map_truncProj_ballHaarMeasure`,
    `PadicLearning.truncTreeRedistribute`, `PadicLearning.map_truncProj_treeRedistribute`,
    `PadicLearning.truncTreeRedistribute_uniform`, `PadicLearning.truncLearningSystem`,
    `PadicLearning.truncBallCollisionIndex`,
    `PadicLearning.isIntrinsicFunctional_truncBallCollisionIndex`,
    `PadicLearning.truncBallCollisionIndex_map_truncProj`,
    `PadicLearning.learningTrajectory_map_truncProj`, `PadicLearning.learnsRelativeTo_trunc_iff`,
    `PadicLearning.learnsRelativeTo_truncLearningSystem_focused`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PadicLearning

section ProjectedTreeBalls

/-- Projection $\pi_N(B) \subseteq \mathbb{X}_N$ of the ball represented by a tree vertex
`B : PadicBallNode p` onto the finite quotient space $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$. -/
noncomputable def truncNodeBall (p N : ℕ) [Fact p.Prime] (B : PadicBallNode p) :
    Set (TruncSpace p N) :=
  truncProj p N '' B.toBall

/-- Unfolding equation for `PadicLearning.truncNodeBall`. -/
theorem truncNodeBall_def (p N : ℕ) [Fact p.Prime] (B : PadicBallNode p) :
    truncNodeBall p N B = truncProj p N '' B.toBall := by
  rw [truncNodeBall]

/-- Every projected tree ball `truncNodeBall p N B` is measurable in `TruncSpace p N`. -/
theorem measurableSet_truncNodeBall (p N : ℕ) [Fact p.Prime] (B : PadicBallNode p) :
    MeasurableSet (truncNodeBall p N B) :=
  (isOpen_discrete _).measurableSet

/-- At the root of $\mathcal{T}_p$, `truncNodeBall` is the entire finite space $\mathbb{X}_N$. -/
@[simp, grind =]
theorem truncNodeBall_root (p N : ℕ) [Fact p.Prime] :
    truncNodeBall p N (PadicBallNode.root p) = Set.univ := by
  rw [truncNodeBall_def, PadicBallNode.toBall_root,
    Set.image_univ_of_surjective (truncProj_surjective p N)]

/-- For `B.depth ≤ N`, `truncNodeBall p N B` coincides with the quotient closed ball
`truncBall p N B.depth (B.residue.val : TruncSpace p N)`. -/
theorem truncNodeBall_eq_truncBall {p N : ℕ} [Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth ≤ N) :
    truncNodeBall p N B = truncBall p N B.depth (B.residue.val : TruncSpace p N) := by
  rw [truncNodeBall_def, PadicBallNode.toBall_eq_padicBall_natCast,
    truncProj_image_padicBall hB, truncProj_natCast]

/-- At the truncation horizon `B.depth = N`, `truncNodeBall p N B` reduces to the singleton
`{(B.residue.val : TruncSpace p N)}`. -/
theorem truncNodeBall_eq_singleton {p N : ℕ} [Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth = N) :
    truncNodeBall p N B = {(B.residue.val : TruncSpace p N)} := by
  rw [truncNodeBall_eq_truncBall hB.le,
    congrArg (fun d ↦ truncBall p N d (B.residue.val : TruncSpace p N)) hB,
    truncBall_eq_singleton_self]

/-- For `B.depth ≤ N`, `B.toBall` is saturated under $\pi_N$: the preimage of `truncNodeBall p N B`
under `truncProj p N` recovers `B.toBall` exactly. -/
theorem truncProj_preimage_truncNodeBall {p N : ℕ} [Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth ≤ N) :
    truncProj p N ⁻¹' truncNodeBall p N B = B.toBall := by
  rw [truncNodeBall_def, PadicBallNode.toBall_eq_padicBall_natCast]
  exact truncProj_preimage_image_padicBall hB (B.residue.val : ℤ_[p])

/-- For `B.depth ≤ N`, `truncNodeBall p N B` belongs to the finite ball family
`truncBallFamily p N`. -/
theorem truncNodeBall_mem_truncBallFamily {p N : ℕ} [Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth ≤ N) :
    truncNodeBall p N B ∈ truncBallFamily p N := by
  rw [truncNodeBall_eq_truncBall hB]
  exact truncBall_mem_truncBallFamily hB _

/-- Compatibility of `truncNodeBall` with the inclusion-order isomorphism `truncBallOrderIso p N`
for tree nodes of depth at most $N$. -/
theorem truncBallOrderIso_toBall {p N : ℕ} [Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth ≤ N) :
    (truncBallOrderIso p N
      ⟨B.toBall, B.isPadicBall_toBall, by simpa using hB⟩ : Set (TruncSpace p N)) =
      truncNodeBall p N B := by
  rw [truncBallOrderIso_apply, truncNodeBall_def]

/-- Inclusion between projected tree balls of depth at most $N$ is equivalent to inclusion of the
underlying $\mathbb{Z}_p$ balls. -/
theorem truncNodeBall_subset_iff {p N : ℕ} [Fact p.Prime] {B₁ B₂ : PadicBallNode p}
    (h₁ : B₁.depth ≤ N) (h₂ : B₂.depth ≤ N) :
    truncNodeBall p N B₁ ⊆ truncNodeBall p N B₂ ↔ B₁.toBall ⊆ B₂.toBall := by
  rw [truncNodeBall_def, truncNodeBall_def, PadicBallNode.toBall_eq_padicBall_natCast B₁,
    PadicBallNode.toBall_eq_padicBall_natCast B₂]
  exact truncProj_preserves_padicBall_subset h₁ h₂ _ _

/-- For `k ≤ N`, `truncNodeBall p N` is injective on the depth-`k` vertices
`PadicBallNode.levelNodes p k`. -/
theorem truncNodeBall_injective_on_levelNodes {p N k : ℕ} [Fact p.Prime] (hk : k ≤ N) :
    Set.InjOn (truncNodeBall p N) (PadicBallNode.levelNodes p k) := by
  intro B₁ hB₁ B₂ hB₂ heq
  have hd₁ : B₁.depth ≤ N := (PadicBallNode.mem_levelNodes_iff.mp hB₁).le.trans hk
  have hd₂ : B₂.depth ≤ N := (PadicBallNode.mem_levelNodes_iff.mp hB₂).le.trans hk
  have hpre := congrArg (truncProj p N ⁻¹' ·) heq
  rw [truncProj_preimage_truncNodeBall hd₁, truncProj_preimage_truncNodeBall hd₂] at hpre
  exact PadicBallNode.toBall_injective hpre

/-- For `k ≤ N`, the projected balls `truncNodeBall p N B` across `B ∈ levelNodes p k` are
pairwise disjoint in `TruncSpace p N`. -/
theorem pairwiseDisjoint_truncNodeBall_levelNodes {p N k : ℕ} [Fact p.Prime] (hk : k ≤ N) :
    (PadicBallNode.levelNodes p k : Set (PadicBallNode p)).PairwiseDisjoint
      (truncNodeBall p N) := by
  intro B₁ hB₁ B₂ hB₂ hne
  dsimp only [Function.onFun]
  have hd₁ : B₁.depth ≤ N := (PadicBallNode.mem_levelNodes_iff.mp hB₁).le.trans hk
  have hd₂ : B₂.depth ≤ N := (PadicBallNode.mem_levelNodes_iff.mp hB₂).le.trans hk
  rw [truncNodeBall_def, truncNodeBall_def,
    PadicBallNode.toBall_eq_padicBall_natCast B₁,
    PadicBallNode.toBall_eq_padicBall_natCast B₂,
    truncProj_preserves_padicBall_disjoint hd₁ hd₂,
    ← PadicBallNode.toBall_eq_padicBall_natCast B₁,
    ← PadicBallNode.toBall_eq_padicBall_natCast B₂]
  exact PadicBallNode.pairwiseDisjoint_toBall_levelNodes p k hB₁ hB₂ hne

/-- At every depth `k`, the projected balls `truncNodeBall p N B` across `B ∈ levelNodes p k`
cover `TruncSpace p N`. -/
theorem biUnion_truncNodeBall_levelNodes (p N k : ℕ) [Fact p.Prime] :
    (⋃ B ∈ PadicBallNode.levelNodes p k, truncNodeBall p N B) = Set.univ := by
  simp_rw [truncNodeBall_def, ← Set.image_iUnion]
  rw [PadicBallNode.biUnion_toBall_levelNodes,
    Set.image_univ_of_surjective (truncProj_surjective p N)]

/-- For `B.depth ≤ N`, `truncNodeBall p N B` has cardinality $p^{N - B.\mathrm{depth}}$. -/
theorem card_truncNodeBall {p N : ℕ} [Fact p.Prime] {B : PadicBallNode p} (hB : B.depth ≤ N) :
    (truncNodeBall p N B).ncard = p ^ (N - B.depth) := by
  rw [truncNodeBall_eq_truncBall hB]
  exact card_truncBall hB _

/-- Every projected child ball `truncNodeBall p N (B.children j)` is contained in
`truncNodeBall p N B`. -/
theorem truncNodeBall_children_subset {p N : ℕ} [Fact p.Prime] (B : PadicBallNode p)
    (j : Fin p) :
    truncNodeBall p N (B.children j) ⊆ truncNodeBall p N B := by
  rw [truncNodeBall_def, truncNodeBall_def]
  exact Set.image_mono (PadicBallNode.toBall_children_subset B j)

/-- For `B.depth < N`, the $p$ projected child balls `truncNodeBall p N (B.children j)` are
pairwise disjoint in `TruncSpace p N`. -/
theorem pairwiseDisjoint_truncNodeBall_children {p N : ℕ} [Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth < N) :
    Pairwise fun i j : Fin p ↦
      Disjoint (truncNodeBall p N (B.children i)) (truncNodeBall p N (B.children j)) := by
  intro i j hij
  have hi : (B.children i).depth ≤ N := by rw [PadicBallNode.children_depth]; omega
  have hj : (B.children j).depth ≤ N := by rw [PadicBallNode.children_depth]; omega
  rw [truncNodeBall_def, truncNodeBall_def,
    PadicBallNode.toBall_eq_padicBall_natCast (B.children i),
    PadicBallNode.toBall_eq_padicBall_natCast (B.children j),
    truncProj_preserves_padicBall_disjoint hi hj,
    ← PadicBallNode.toBall_eq_padicBall_natCast (B.children i),
    ← PadicBallNode.toBall_eq_padicBall_natCast (B.children j)]
  exact PadicBallNode.pairwiseDisjoint_toBall_children B hij

/-- Every projected node ball `truncNodeBall p N B` decomposes as the union of its $p$ projected
child balls `truncNodeBall p N (B.children j)`. -/
theorem iUnion_truncNodeBall_children {p N : ℕ} [Fact p.Prime] (B : PadicBallNode p) :
    (⋃ j : Fin p, truncNodeBall p N (B.children j)) = truncNodeBall p N B := by
  simp_rw [truncNodeBall_def, ← Set.image_iUnion]
  rw [PadicBallNode.iUnion_toBall_children]

end ProjectedTreeBalls

section FiniteMeasures

private lemma count_truncSpace_eq_ncard {p N : ℕ} [hp : Fact p.Prime]
    (S : Set (TruncSpace p N)) :
    (Measure.count : Measure (TruncSpace p N)) S = (S.ncard : ℝ≥0∞) := by
  let _ : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  have hs : S.Finite := Set.toFinite S
  rw [Measure.count_apply_finite' hs (isOpen_discrete S).measurableSet,
    Set.ncard_eq_toFinset_card S hs]

private lemma truncProj_preimage_singleton {p N : ℕ} [Fact p.Prime] (z : TruncSpace p N) :
    truncProj p N ⁻¹' {z} = (⟨N, z.val⟩ : PadicBallNode p).toBall := by
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff, PadicBallNode.mem_toBall_iff, TruncSpace.ext_iff,
    val_truncProj]

/-- Normalized uniform counting measure $p^{-N} \cdot \#$ on the finite space
$\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$. -/
noncomputable def truncUniformMeasure (p N : ℕ) : Measure (TruncSpace p N) :=
  ((p ^ N : ℝ≥0∞)⁻¹) • Measure.count

/-- Unfolding equation for `PadicLearning.truncUniformMeasure`. -/
theorem truncUniformMeasure_def (p N : ℕ) :
    truncUniformMeasure p N = ((p ^ N : ℝ≥0∞)⁻¹) • Measure.count := by
  rw [truncUniformMeasure]

/-- `truncUniformMeasure p N` is a probability measure on `TruncSpace p N` when $p$ is prime. -/
instance isProbabilityMeasure_truncUniformMeasure (p N : ℕ) [hp : Fact p.Prime] :
    IsProbabilityMeasure (truncUniformMeasure p N) := by
  refine ⟨?_⟩
  rw [truncUniformMeasure_def, smul_apply, smul_eq_mul, count_truncSpace_eq_ncard,
    Set.ncard_univ, TruncSpace.natCard_truncSpace, Nat.cast_pow]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))

/-- `truncUniformMeasure p N` assigns mass $p^{-N}$ to every singleton in `TruncSpace p N`. -/
@[simp, grind =]
theorem truncUniformMeasure_singleton (p N : ℕ) [Fact p.Prime] (x : TruncSpace p N) :
    truncUniformMeasure p N {x} = ((p ^ N : ℝ≥0∞)⁻¹) := by
  rw [truncUniformMeasure_def, smul_apply, smul_eq_mul, count_truncSpace_eq_ncard,
    Set.ncard_singleton, Nat.cast_one, mul_one]

/-- For `B.depth ≤ N`, `truncUniformMeasure p N` assigns mass $p^{-B.\mathrm{depth}}$ to
`truncNodeBall p N B`. -/
theorem truncUniformMeasure_truncNodeBall {p N : ℕ} [hp : Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth ≤ N) :
    truncUniformMeasure p N (truncNodeBall p N B) = ((p : ℝ≥0∞) ^ B.depth)⁻¹ := by
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  have hpow : (p : ℝ≥0∞) ^ N = (p : ℝ≥0∞) ^ B.depth * (p : ℝ≥0∞) ^ (N - B.depth) := by
    rw [← pow_add, Nat.add_sub_of_le hB]
  rw [truncUniformMeasure_def, smul_apply, smul_eq_mul, count_truncSpace_eq_ncard,
    card_truncNodeBall hB, Nat.cast_pow, hpow,
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ hp_ne)) (Or.inl (ENNReal.pow_ne_top hp_top)),
    mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ hp_ne) (ENNReal.pow_ne_top hp_top), mul_one]

/-- Normalized uniform probability measure on `TruncSpace p N` bundled as a
`ProbabilityMeasure (TruncSpace p N)`. -/
noncomputable def truncUniformProb (p N : ℕ) [Fact p.Prime] :
    ProbabilityMeasure (TruncSpace p N) :=
  ⟨truncUniformMeasure p N, isProbabilityMeasure_truncUniformMeasure p N⟩

/-- Unfolding equation for `PadicLearning.truncUniformProb`. -/
theorem truncUniformProb_def (p N : ℕ) [Fact p.Prime] :
    truncUniformProb p N =
      ⟨truncUniformMeasure p N, isProbabilityMeasure_truncUniformMeasure p N⟩ := by
  rw [truncUniformProb]

@[simp, grind =]
theorem toMeasure_truncUniformProb (p N : ℕ) [Fact p.Prime] :
    (truncUniformProb p N : Measure (TruncSpace p N)) = truncUniformMeasure p N := by
  rw [truncUniformProb_def, ProbabilityMeasure.coe_mk]

/-- `truncUniformProb p N` assigns probability $p^{-N}$ to every singleton in `TruncSpace p N`. -/
@[simp, grind =]
theorem truncUniformProb_singleton (p N : ℕ) [hp : Fact p.Prime] (x : TruncSpace p N) :
    truncUniformProb p N {x} = (p : ℝ≥0)⁻¹ ^ N := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, toMeasure_truncUniformProb,
    truncUniformMeasure_singleton, ENNReal.coe_pow,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hp.out.ne_zero), ENNReal.coe_natCast, ENNReal.inv_pow]

/-- For `B.depth ≤ N`, `truncUniformProb p N` assigns probability $p^{-B.\mathrm{depth}}$ to
`truncNodeBall p N B`. -/
theorem truncUniformProb_truncNodeBall {p N : ℕ} [hp : Fact p.Prime] {B : PadicBallNode p}
    (hB : B.depth ≤ N) :
    truncUniformProb p N (truncNodeBall p N B) = (p : ℝ≥0)⁻¹ ^ B.depth := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, toMeasure_truncUniformProb,
    truncUniformMeasure_truncNodeBall hB, ENNReal.coe_pow,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hp.out.ne_zero), ENNReal.coe_natCast, ENNReal.inv_pow]

/-- Pushing forward the normalized Haar probability measure `padicIntHaarProb p` on $\mathbb{Z}_p$
along $\pi_N$ yields the finite uniform probability measure `truncUniformProb p N` on
$\mathbb{X}_N$. -/
theorem map_truncProj_padicIntHaarProb (p N : ℕ) [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    (padicIntHaarProb p).map (truncProj p N) = truncUniformProb p N := by
  let _ : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_padicIntHaarProb, toMeasure_truncUniformProb]
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [Measure.map_apply (truncProj_measurable N) (isOpen_discrete {z}).measurableSet,
    truncProj_preimage_singleton, padicIntHaarMeasure_toBall, truncUniformMeasure_singleton]

/-- Normalized uniform counting measure supported on the projected tree ball
`truncNodeBall p N B` in $\mathbb{X}_N$. -/
noncomputable def truncBallMeasure (p N : ℕ) [Fact p.Prime] (B : PadicBallNode p) :
    Measure (TruncSpace p N) :=
  ((p ^ (N - B.depth) : ℝ≥0∞)⁻¹) • Measure.count.restrict (truncNodeBall p N B)

/-- Unfolding equation for `PadicLearning.truncBallMeasure`. -/
theorem truncBallMeasure_def (p N : ℕ) [Fact p.Prime] (B : PadicBallNode p) :
    truncBallMeasure p N B =
      ((p ^ (N - B.depth) : ℝ≥0∞)⁻¹) • Measure.count.restrict (truncNodeBall p N B) := by
  rw [truncBallMeasure]

/-- For `B.depth ≤ N`, `truncBallMeasure p N B` is a probability measure on `TruncSpace p N`. -/
theorem isProbabilityMeasure_truncBallMeasure {p N : ℕ} [hp : Fact p.Prime]
    {B : PadicBallNode p} (hB : B.depth ≤ N) :
    IsProbabilityMeasure (truncBallMeasure p N B) := by
  refine ⟨?_⟩
  rw [truncBallMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    count_truncSpace_eq_ncard, card_truncNodeBall hB, Nat.cast_pow]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))

/-- For `B.depth ≤ N`, `truncBallMeasure p N B` assigns full mass `1` to `truncNodeBall p N B`. -/
theorem truncBallMeasure_truncNodeBall_eq_one {p N : ℕ} [hp : Fact p.Prime]
    {B : PadicBallNode p} (hB : B.depth ≤ N) :
    truncBallMeasure p N B (truncNodeBall p N B) = 1 := by
  rw [truncBallMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_truncNodeBall p N B), Set.inter_self,
    count_truncSpace_eq_ncard, card_truncNodeBall hB, Nat.cast_pow]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))

/-- `truncBallMeasure p N B` vanishes on any subset of `TruncSpace p N` disjoint from
`truncNodeBall p N B`. -/
theorem truncBallMeasure_apply_disjoint_eq_zero {p N : ℕ} [Fact p.Prime]
    {B : PadicBallNode p} {S : Set (TruncSpace p N)}
    (hS : Disjoint S (truncNodeBall p N B)) :
    truncBallMeasure p N B S = 0 := by
  rw [truncBallMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_truncNodeBall p N B), hS.inter_eq,
    measure_empty, mul_zero]

/-- For `B.depth ≤ N`, the pushforward of the conditional Haar probability measure
`ballHaarMeasure B` on $\mathbb{Z}_p$ along $\pi_N$ coincides with `truncBallMeasure p N B`. -/
theorem map_truncProj_ballHaarMeasure {p N : ℕ} [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {B : PadicBallNode p} (hB : B.depth ≤ N) :
    (ballHaarMeasure B).map (truncProj p N) = truncBallMeasure p N B := by
  let _ : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [Measure.map_apply (truncProj_measurable N) (isOpen_discrete {z}).measurableSet]
  by_cases hz : z ∈ truncNodeBall p N B
  · have hsub : truncProj p N ⁻¹' {z} ⊆ B.toBall := by
      rw [← truncProj_preimage_truncNodeBall hB]
      exact Set.preimage_mono (Set.singleton_subset_iff.mpr hz)
    have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
    have hpow : (p : ℝ≥0∞) ^ N = (p : ℝ≥0∞) ^ B.depth * (p : ℝ≥0∞) ^ (N - B.depth) := by
      rw [← pow_add, Nat.add_sub_of_le hB]
    rw [ballHaarMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' B.toBall_measurableSet, Set.inter_eq_left.mpr hsub,
      truncProj_preimage_singleton, padicIntHaarMeasure_toBall,
      truncBallMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_truncNodeBall p N B),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hz),
      count_truncSpace_eq_ncard, Set.ncard_singleton, Nat.cast_one, mul_one]
    change (p : ℝ≥0∞) ^ B.depth * ((p : ℝ≥0∞) ^ N)⁻¹ = ((p : ℝ≥0∞) ^ (N - B.depth))⁻¹
    rw [hpow,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ hp_ne)) (Or.inl (ENNReal.pow_ne_top hp_top)),
      ← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero _ hp_ne) (ENNReal.pow_ne_top hp_top), one_mul]
  · have hdisj_z : Disjoint {z} (truncNodeBall p N B) := Set.disjoint_singleton_left.mpr hz
    have hdisj_pre : Disjoint (truncProj p N ⁻¹' {z}) B.toBall := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact hz (hx₁ ▸ ⟨x, hx₂, rfl⟩)
    rw [ballHaarMeasure_apply_disjoint_eq_zero hdisj_pre,
      truncBallMeasure_apply_disjoint_eq_zero hdisj_z]

end FiniteMeasures

section FiniteRedistribution

private lemma sum_nnreal_weight {p : ℕ} (T : TreeTransitionRule p) (B : PadicBallNode p) :
    ∑ j : Fin p, (NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0∞) = 1 := by
  have hnn : ∑ j : Fin p, NNReal.mk (T.weight B j) (T.weight_nonneg B j) = 1 := by
    apply NNReal.coe_injective
    push_cast
    exact T.sum_weight B
  rw [← ENNReal.ofNNReal_finsetSum, hnn, ENNReal.coe_one]

private lemma truncTreeRedistribute_sum_univ {p N k : ℕ} [Fact p.Prime] (hk : k < N)
    (T : TreeTransitionRule p) (ν : ProbabilityMeasure (TruncSpace p N)) :
    (∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
      ((ν (truncNodeBall p N B) *
          NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) •
        truncBallMeasure p N (B.children j)) Set.univ = 1 := by
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hchild_univ : ∀ B ∈ PadicBallNode.levelNodes p k, ∀ j : Fin p,
      truncBallMeasure p N (B.children j) Set.univ = 1 := fun B hB j ↦ by
    have hcd : (B.children j).depth ≤ N := by
      rw [PadicBallNode.children_depth, PadicBallNode.mem_levelNodes_iff.mp hB]
      omega
    exact (isProbabilityMeasure_truncBallMeasure hcd).measure_univ
  calc
    ∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
        ((ν (truncNodeBall p N B) *
            NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) *
          truncBallMeasure p N (B.children j) Set.univ
      = ∑ B ∈ PadicBallNode.levelNodes p k,
          (ν (truncNodeBall p N B) : ℝ≥0∞) *
            ∑ j : Fin p, (NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          have hj : ∀ j : Fin p,
              ((ν (truncNodeBall p N B) *
                  NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) *
                truncBallMeasure p N (B.children j) Set.univ =
              (ν (truncNodeBall p N B) : ℝ≥0∞) *
                (NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0∞) := fun j ↦ by
            rw [hchild_univ B hB j, mul_one, ENNReal.coe_mul]
          simp_rw [hj, ← Finset.mul_sum]
    _ = ∑ B ∈ PadicBallNode.levelNodes p k,
          (ν : Measure (TruncSpace p N)) (truncNodeBall p N B) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [sum_nnreal_weight T B, mul_one,
            ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    _ = (ν : Measure (TruncSpace p N))
          (⋃ B ∈ PadicBallNode.levelNodes p k, truncNodeBall p N B) :=
          (measure_biUnion_finset (pairwiseDisjoint_truncNodeBall_levelNodes hk.le)
            fun B _ ↦ measurableSet_truncNodeBall p N B).symm
    _ = 1 := by rw [biUnion_truncNodeBall_levelNodes, measure_univ]

/-- Finite hierarchical measure-redistribution operator
$\mathcal{L}_{T, k}^{(N)} : \mathcal{P}(\mathbb{X}_N) \to \mathcal{P}(\mathbb{X}_N)$ on
`TruncSpace p N`: for `k < N`, redistributes the mass of each depth-`k` projected ball across its
$p$ depth-`(k + 1)` child balls according to `T.weight B j`; for `k ≥ N` (beyond the resolution of
$\mathbb{X}_N$), acts as the identity. -/
noncomputable def truncTreeRedistribute (p N : ℕ) [Fact p.Prime] (T : TreeTransitionRule p)
    (k : ℕ) (ν : ProbabilityMeasure (TruncSpace p N)) : ProbabilityMeasure (TruncSpace p N) :=
  if hk : k < N then
    @Measure.toProbabilityMeasure _ _
      (∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
        ((ν (truncNodeBall p N B) *
            NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) •
          truncBallMeasure p N (B.children j))
      ⟨truncTreeRedistribute_sum_univ hk T ν⟩
  else ν

/-- Underlying `Measure (TruncSpace p N)` characterization for
`PadicLearning.truncTreeRedistribute`. -/
theorem toMeasure_truncTreeRedistribute (p N : ℕ) [Fact p.Prime] (T : TreeTransitionRule p)
    (k : ℕ) (ν : ProbabilityMeasure (TruncSpace p N)) :
    (truncTreeRedistribute p N T k ν : Measure (TruncSpace p N)) =
      if k < N then
        ∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
          ((ν (truncNodeBall p N B) *
              NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) •
            truncBallMeasure p N (B.children j)
      else (ν : Measure (TruncSpace p N)) := by
  rw [truncTreeRedistribute]
  split_ifs <;> rfl

/-- Underlying `Measure (TruncSpace p N)` formula for `truncTreeRedistribute` when `k < N`. -/
theorem toMeasure_truncTreeRedistribute_of_lt {p N : ℕ} [Fact p.Prime]
    (T : TreeTransitionRule p) {k : ℕ} (hk : k < N)
    (ν : ProbabilityMeasure (TruncSpace p N)) :
    (truncTreeRedistribute p N T k ν : Measure (TruncSpace p N)) =
      ∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
        ((ν (truncNodeBall p N B) *
            NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) •
          truncBallMeasure p N (B.children j) := by
  rw [toMeasure_truncTreeRedistribute, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- At or beyond the truncation horizon (`N ≤ k`), `truncTreeRedistribute` fixes every probability
measure on `TruncSpace p N`. -/
theorem truncTreeRedistribute_of_le {p N : ℕ} [Fact p.Prime] (T : TreeTransitionRule p)
    {k : ℕ} (hk : N ≤ k) (ν : ProbabilityMeasure (TruncSpace p N)) :
    truncTreeRedistribute p N T k ν = ν := by
  rw [truncTreeRedistribute, dite_eq_right (not_lt.mpr hk)]

/-- For `k < N` and `B.depth = k`, `truncTreeRedistribute` assigns mass
`T.weight B j * ν (truncNodeBall p N B)` to the `j`-th projected child ball
`truncNodeBall p N (B.children j)`. -/
theorem truncTreeRedistribute_apply_child {p N : ℕ} [hp : Fact p.Prime]
    (T : TreeTransitionRule p) {k : ℕ} (hk : k < N)
    (ν : ProbabilityMeasure (TruncSpace p N)) {B : PadicBallNode p} (hB : B.depth = k)
    (j : Fin p) :
    truncTreeRedistribute p N T k ν (truncNodeBall p N (B.children j)) =
      NNReal.mk (T.weight B j) (T.weight_nonneg B j) * ν (truncNodeBall p N B) := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    toMeasure_truncTreeRedistribute_of_lt T hk ν]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hBmem : B ∈ PadicBallNode.levelNodes p k := PadicBallNode.mem_levelNodes_iff.mpr hB
  have hchild_mem : B.children j ∈ PadicBallNode.levelNodes p (k + 1) :=
    PadicBallNode.children_mem_levelNodes hBmem j
  have hzero : ∀ (B' : PadicBallNode p) (hB' : B' ∈ PadicBallNode.levelNodes p k) (j' : Fin p),
      (B' ≠ B ∨ j' ≠ j) →
        truncBallMeasure p N (B'.children j') (truncNodeBall p N (B.children j)) = 0 := by
    intro B' hB' j' hne
    refine truncBallMeasure_apply_disjoint_eq_zero
      ((pairwiseDisjoint_truncNodeBall_levelNodes (Nat.succ_le_of_lt hk))
        (Finset.mem_coe.mpr hchild_mem)
        (Finset.mem_coe.mpr (PadicBallNode.children_mem_levelNodes hB' j')) fun heq ↦ ?_)
    have hpar := congrArg PadicBallNode.parent heq
    rw [PadicBallNode.parent_children, PadicBallNode.parent_children] at hpar
    rcases hne with hBB | hjj
    · exact hBB hpar.symm
    · subst hpar
      exact hjj (PadicBallNode.children_injective hp.out.pos B heq.symm)
  rw [Finset.sum_eq_single B ?_ (fun h ↦ absurd hBmem h)]
  · rw [Finset.sum_eq_single j ?_ (fun h ↦ absurd (Finset.mem_univ j) h)]
    · have hcd : (B.children j).depth ≤ N := by
        rw [PadicBallNode.children_depth, hB]
        exact Nat.succ_le_of_lt hk
      rw [truncBallMeasure_truncNodeBall_eq_one hcd, mul_one, mul_comm, ENNReal.coe_mul]
    · intro j' _ hj'
      rw [hzero B hBmem j' (Or.inr hj'), mul_zero]
  · intro B' hB' hne
    exact Finset.sum_eq_zero fun j' _ ↦ by rw [hzero B' hB' j' (Or.inl hne), mul_zero]

/-- For `k ≤ N` and `B.depth = k`, `truncTreeRedistribute p N T k ν` preserves the measure of
`truncNodeBall p N B`. -/
theorem truncTreeRedistribute_apply_levelNode {p N : ℕ} [Fact p.Prime]
    (T : TreeTransitionRule p) {k : ℕ} (hk : k ≤ N)
    (ν : ProbabilityMeasure (TruncSpace p N)) {B : PadicBallNode p} (hB : B.depth = k) :
    truncTreeRedistribute p N T k ν (truncNodeBall p N B) = ν (truncNodeBall p N B) := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · apply ENNReal.coe_injective
    have hdisj := pairwiseDisjoint_truncNodeBall_children (hB.trans_lt hlt)
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← iUnion_truncNodeBall_children B,
      measure_iUnion hdisj (fun j ↦ measurableSet_truncNodeBall p N (B.children j)),
      tsum_fintype (L := .unconditional (Fin p))]
    have hterm : ∀ j : Fin p,
        (truncTreeRedistribute p N T k ν : Measure (TruncSpace p N))
            (truncNodeBall p N (B.children j)) =
          ((NNReal.mk (T.weight B j) (T.weight_nonneg B j) *
              ν (truncNodeBall p N B) : ℝ≥0) : ℝ≥0∞) := fun j ↦ by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        truncTreeRedistribute_apply_child T hlt ν hB j]
    simp_rw [hterm, ENNReal.coe_mul, ← Finset.sum_mul]
    rw [sum_nnreal_weight T B, one_mul, iUnion_truncNodeBall_children]
  · rw [truncTreeRedistribute_of_le T le_rfl]

/-- For `k ≤ N`, `truncTreeRedistribute p N T k ν` preserves the measure of every projected tree
ball `truncNodeBall p N B` of depth at most `k`. -/
theorem truncTreeRedistribute_apply_node_of_depth_le {p N : ℕ} [Fact p.Prime]
    (T : TreeTransitionRule p) {k : ℕ} (hk : k ≤ N)
    (ν : ProbabilityMeasure (TruncSpace p N)) {B : PadicBallNode p} (hB : B.depth ≤ k) :
    truncTreeRedistribute p N T k ν (truncNodeBall p N B) = ν (truncNodeBall p N B) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hB
  suffices ∀ (d : ℕ) (B : PadicBallNode p), B.depth + d = k →
      truncTreeRedistribute p N T k ν (truncNodeBall p N B) = ν (truncNodeBall p N B) from
    this d B hd.symm
  intro d
  induction d with
  | zero =>
    intro B hBk
    rw [add_zero] at hBk
    exact truncTreeRedistribute_apply_levelNode T hk ν hBk
  | succ d ih =>
    intro B hBk
    apply ENNReal.coe_injective
    have hBN : B.depth < N := by omega
    have hdisj := pairwiseDisjoint_truncNodeBall_children hBN
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← iUnion_truncNodeBall_children B,
      measure_iUnion hdisj (fun j ↦ measurableSet_truncNodeBall p N (B.children j)),
      tsum_fintype (L := .unconditional (Fin p))]
    have hchild : ∀ j : Fin p,
        (truncTreeRedistribute p N T k ν : Measure (TruncSpace p N))
            (truncNodeBall p N (B.children j)) =
          (ν : Measure (TruncSpace p N)) (truncNodeBall p N (B.children j)) := fun j ↦ by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact congrArg ENNReal.ofNNReal
        (ih (B.children j) (by rw [PadicBallNode.children_depth]; omega))
    simp_rw [hchild, ← tsum_fintype (L := .unconditional (Fin p)),
      ← measure_iUnion hdisj (fun j ↦ measurableSet_truncNodeBall p N (B.children j)),
      iUnion_truncNodeBall_children, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- **Exact intertwining of infinite and finite redistribution**: for every transition rule `T`
and depth `k < N`, pushing forward $\mathcal{L}_{T, k} \mu$ along $\pi_N$ coincides with applying
$\mathcal{L}_{T, k}^{(N)}$ to $(\pi_N)_* \mu$. -/
theorem map_truncProj_treeRedistribute {p N : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (T : TreeTransitionRule p) {k : ℕ}
    (hk : k < N) (μ : ProbabilityMeasure ℤ_[p]) :
    (treeRedistribute T k μ).map (truncProj p N) =
      truncTreeRedistribute p N T k (μ.map (truncProj p N)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_treeRedistribute,
    toMeasure_truncTreeRedistribute_of_lt T hk]
  ext S hS
  rw [Measure.map_apply (truncProj_measurable N) hS]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : B.depth = k := PadicBallNode.mem_levelNodes_iff.mp hB
  have hBN : B.depth ≤ N := hd.le.trans hk.le
  have hcd : (B.children j).depth ≤ N := by
    rw [PadicBallNode.children_depth, hd]
    exact Nat.succ_le_of_lt hk
  have hmass : (μ.map (truncProj p N)) (truncNodeBall p N B) = μ B.toBall := by
    rw [ProbabilityMeasure.map_apply μ (truncProj_measurable N).aemeasurable
      (measurableSet_truncNodeBall p N B), truncProj_preimage_truncNodeBall hBN]
  have hmeas : ballHaarMeasure (B.children j) (truncProj p N ⁻¹' S) =
      truncBallMeasure p N (B.children j) S := by
    rw [← Measure.map_apply (truncProj_measurable N) hS, map_truncProj_ballHaarMeasure hcd]
  rw [hmass, hmeas]

/-- The uniform transition rule `uniformRule p` fixes the finite uniform probability measure
`truncUniformProb p N` at every level `k`. -/
theorem truncTreeRedistribute_uniform (p N k : ℕ) [Fact p.Prime] :
    truncTreeRedistribute p N (uniformRule p) k (truncUniformProb p N) = truncUniformProb p N := by
  rcases le_or_gt N k with hk | hk
  · exact truncTreeRedistribute_of_le (uniformRule p) hk (truncUniformProb p N)
  · let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
    let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
    rw [← map_truncProj_padicIntHaarProb p N,
      ← map_truncProj_treeRedistribute (uniformRule p) hk, treeRedistribute_uniform_haar]

/-- The finite truncated intrinsic learning system
$\mathfrak{L}_p^{(N)} = (\mathbb{X}_N, \mathcal{B}_N, \nu_0, \mathcal{L}_N)$ over
`TruncSpace p N`, with admissible ball family `truncBallFamily p N` and hierarchical redistribution
`truncTreeRedistribute`. -/
noncomputable def truncLearningSystem (p N : ℕ) [hp : Fact p.Prime]
    (ν₀ : ProbabilityMeasure (TruncSpace p N)) :
    IntrinsicLearningSystem (TruncSpace p N) (ℕ × TreeTransitionRule p) where
  balls := truncBallFamily p N
  isClosedBall := by
    rintro S hS
    rcases mem_truncBallFamily_iff.mp hS with ⟨k, _, a, rfl⟩
    exact ⟨a, (p : ℝ) ^ (-(k : ℤ)), zpow_pos (by exact_mod_cast hp.out.pos) _,
      truncBall_def p k a⟩
  initialMeasure := ν₀
  evolution := fun ⟨k, T⟩ ν ↦ truncTreeRedistribute p N T k ν

@[simp, grind =]
theorem truncLearningSystem_balls (p N : ℕ) [Fact p.Prime]
    (ν₀ : ProbabilityMeasure (TruncSpace p N)) :
    (truncLearningSystem p N ν₀).balls = truncBallFamily p N := by
  rw [truncLearningSystem]

@[simp, grind =]
theorem truncLearningSystem_initialMeasure (p N : ℕ) [Fact p.Prime]
    (ν₀ : ProbabilityMeasure (TruncSpace p N)) :
    (truncLearningSystem p N ν₀).initialMeasure = ν₀ := by
  rw [truncLearningSystem]

@[simp, grind =]
theorem truncLearningSystem_evolution (p N : ℕ) [Fact p.Prime]
    (ν₀ : ProbabilityMeasure (TruncSpace p N)) (θ : ℕ × TreeTransitionRule p)
    (ν : ProbabilityMeasure (TruncSpace p N)) :
    (truncLearningSystem p N ν₀).evolution θ ν = truncTreeRedistribute p N θ.2 θ.1 ν := by
  rw [truncLearningSystem]

/-- Every projected tree ball of depth at most $N$ belongs to
`(truncLearningSystem p N ν₀).balls`. -/
theorem truncNodeBall_mem_truncLearningSystem_balls {p N : ℕ} [Fact p.Prime]
    (ν₀ : ProbabilityMeasure (TruncSpace p N)) {B : PadicBallNode p} (hB : B.depth ≤ N) :
    truncNodeBall p N B ∈ (truncLearningSystem p N ν₀).balls := by
  rw [truncLearningSystem_balls]
  exact truncNodeBall_mem_truncBallFamily hB

end FiniteRedistribution

section Compatibility

/-- Finite level-`k` ball collision index
$I_k^{(N)}(\nu) = \sum_{B \in \mathcal{T}_p(k)} \nu(\pi_N(B))^2$ on
$\mathcal{P}(\mathbb{X}_N)$. -/
noncomputable def truncBallCollisionIndex (p N k : ℕ) [Fact p.Prime]
    (ν : ProbabilityMeasure (TruncSpace p N)) : ℝ :=
  ∑ B ∈ PadicBallNode.levelNodes p k, ((ν (truncNodeBall p N B) : ℝ) ^ 2)

/-- Unfolding equation for `PadicLearning.truncBallCollisionIndex`. -/
theorem truncBallCollisionIndex_def (p N k : ℕ) [Fact p.Prime]
    (ν : ProbabilityMeasure (TruncSpace p N)) :
    truncBallCollisionIndex p N k ν =
      ∑ B ∈ PadicBallNode.levelNodes p k, ((ν (truncNodeBall p N B) : ℝ) ^ 2) := by
  rw [truncBallCollisionIndex]

/-- The finite ball collision index `truncBallCollisionIndex p N k ν` is nonnegative. -/
theorem truncBallCollisionIndex_nonneg (p N k : ℕ) [Fact p.Prime]
    (ν : ProbabilityMeasure (TruncSpace p N)) :
    0 ≤ truncBallCollisionIndex p N k ν :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For `k ≤ N`, the level-`k` finite ball collision index on `truncUniformProb p N` equals
$p^{-k}$. -/
theorem truncBallCollisionIndex_truncUniformProb {p N k : ℕ} [hp : Fact p.Prime] (hk : k ≤ N) :
    truncBallCollisionIndex p N k (truncUniformProb p N) = (p : ℝ)⁻¹ ^ k := by
  rw [truncBallCollisionIndex_def]
  have hterm : ∀ B ∈ PadicBallNode.levelNodes p k,
      ((truncUniformProb p N (truncNodeBall p N B) : ℝ) ^ 2) = ((p : ℝ)⁻¹ ^ k) ^ 2 :=
    fun B hB ↦ by
      have hd : B.depth = k := PadicBallNode.mem_levelNodes_iff.mp hB
      rw [truncUniformProb_truncNodeBall (hd.le.trans hk), hd]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, PadicBallNode.card_levelNodes, nsmul_eq_mul,
    Nat.cast_pow, sq, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_pow, one_mul]

/-- For `k ≤ N`, `truncBallCollisionIndex p N k` is an intrinsic functional on
$\mathcal{P}(\mathbb{X}_N)$, invariant under every isometric bijection of `TruncSpace p N`. -/
theorem isIntrinsicFunctional_truncBallCollisionIndex {p N k : ℕ} [Fact p.Prime] (hk : k ≤ N) :
    IsIntrinsicFunctional (TruncSpace p N) (truncBallCollisionIndex p N k) := by
  let F : Finset (Set (TruncSpace p N)) :=
    (PadicBallNode.levelNodes p k).image (truncNodeBall p N)
  refine isIntrinsicFunctional_of_ballPartition_preimage (F := F) ?_ (fun r ↦ (r : ℝ) ^ 2) ?_ ?_
  · intro S _
    exact (isOpen_discrete S).measurableSet
  · intro ν
    rw [truncBallCollisionIndex_def, Finset.sum_image (truncNodeBall_injective_on_levelNodes hk)]
  · intro f S hS
    rcases Finset.mem_image.mp hS with ⟨B, hB, rfl⟩
    have hd : B.depth = k := PadicBallNode.mem_levelNodes_iff.mp hB
    have hBN : B.depth ≤ N := hd.le.trans hk
    have hpre : f ⁻¹' truncNodeBall p N B =
        truncBall p N k (f.symm (B.residue.val : TruncSpace p N)) := by
      rw [truncNodeBall_eq_truncBall hBN,
        congrArg (fun d ↦ truncBall p N d (B.residue.val : TruncSpace p N)) hd,
        truncBall_def p k, f.preimage_closedBall, truncBall_def p k]
    obtain ⟨a, ha⟩ := truncProj_surjective p N (f.symm (B.residue.val : TruncSpace p N))
    let B' : PadicBallNode p := ⟨k, PadicInt.toZModPow k a⟩
    refine Finset.mem_image.mpr ⟨B', PadicBallNode.mem_levelNodes_iff.mpr rfl, ?_⟩
    rw [truncNodeBall_def, PadicBallNode.toBall_eq_padicBall (B := B') (a := a) rfl,
      truncProj_image_padicBall hk a, ha, hpre]

/-- **Compatibility of intrinsic collision criteria under $\pi_N$**: for `k ≤ N`, evaluating
`truncBallCollisionIndex p N k` on the pushforward `μ.map (truncProj p N)` recovers
`ballCollisionIndex p k μ` on $\mathbb{Z}_p$. -/
theorem truncBallCollisionIndex_map_truncProj {p N k : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (hk : k ≤ N) (μ : ProbabilityMeasure ℤ_[p]) :
    truncBallCollisionIndex p N k (μ.map (truncProj p N)) = ballCollisionIndex p k μ := by
  rw [truncBallCollisionIndex_def, ballCollisionIndex_def]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBN : B.depth ≤ N := (PadicBallNode.mem_levelNodes_iff.mp hB).le.trans hk
  rw [ProbabilityMeasure.map_apply μ (truncProj_measurable N).aemeasurable
    (measurableSet_truncNodeBall p N B), truncProj_preimage_truncNodeBall hBN]

/-- **Exact trajectory projection theorem ($\mathfrak{L}_p \to \mathfrak{L}_p^{(N)}$)**: for any
schedule `θ` acting at depths `(θ t).1 < N`, pushing forward the $\mathbb{Z}_p$ learning trajectory
of `padicLearningSystem p μ₀` along $\pi_N$ equals the finite learning trajectory of
`truncLearningSystem p N (μ₀.map (truncProj p N))` at every discrete time step `t`. -/
theorem learningTrajectory_map_truncProj {p N : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ₀ : ProbabilityMeasure ℤ_[p])
    {θ : ℕ → ℕ × TreeTransitionRule p} (hθ : ∀ t, (θ t).1 < N) (t : ℕ) :
    (learningTrajectory (padicLearningSystem p μ₀) θ t).map (truncProj p N) =
      learningTrajectory (truncLearningSystem p N (μ₀.map (truncProj p N))) θ t := by
  induction t with
  | zero =>
    rw [learningTrajectory_zero, learningTrajectory_zero, padicLearningSystem_initialMeasure,
      truncLearningSystem_initialMeasure]
  | succ t ih =>
    rw [learningTrajectory_succ, learningTrajectory_succ, padicLearningSystem_evolution,
      truncLearningSystem_evolution, map_truncProj_treeRedistribute (θ t).2 (hθ t), ih]

/-- **Equivalence of intrinsic and finite learning through depth $N$**: for `k ≤ N` and any
schedule `θ` with `(θ t).1 < N` for all `t`, `padicLearningSystem p μ₀` learns relative to
`ballCollisionIndex p k` at step `s` if and only if
`truncLearningSystem p N (μ₀.map (truncProj p N))` learns relative to
`truncBallCollisionIndex p N k` at step `s`. -/
theorem learnsRelativeTo_trunc_iff {p N k : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (hk : k ≤ N) (μ₀ : ProbabilityMeasure ℤ_[p])
    {θ : ℕ → ℕ × TreeTransitionRule p} (hθ : ∀ t, (θ t).1 < N) (s : ℕ) :
    LearnsRelativeTo (padicLearningSystem p μ₀) θ (ballCollisionIndex p k) s ↔
      LearnsRelativeTo (truncLearningSystem p N (μ₀.map (truncProj p N))) θ
        (truncBallCollisionIndex p N k) s := by
  rw [learnsRelativeTo_iff, learnsRelativeTo_iff,
    ← learningTrajectory_map_truncProj μ₀ hθ s,
    ← learningTrajectory_map_truncProj μ₀ hθ (s + 1),
    truncBallCollisionIndex_map_truncProj hk,
    truncBallCollisionIndex_map_truncProj hk]

/-- **Concrete finite intrinsic learning witness on $\mathbb{X}_N$**: for every prime $p$ and
truncation horizon $1 \le N$, starting from the finite uniform distribution `truncUniformProb p N`
and applying `focusedRule p ⟨0, hp.out.pos⟩` at depth `0`, `truncLearningSystem` strictly increases
the intrinsic criterion `truncBallCollisionIndex p N 1` at step `0`. -/
theorem learnsRelativeTo_truncLearningSystem_focused {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N) :
    LearnsRelativeTo (truncLearningSystem p N (truncUniformProb p N))
      (fun _ ↦ (0, focusedRule p ⟨0, hp.out.pos⟩)) (truncBallCollisionIndex p N 1) 0 := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  rw [← map_truncProj_padicIntHaarProb p N]
  refine (learnsRelativeTo_trunc_iff hN (padicIntHaarProb p) ?_ 0).mp
    (learnsRelativeTo_padicLearningSystem_focused p)
  exact fun _ ↦ hN

end Compatibility

section Witnesses

/-- Joint non-vacuity check for arbitrary prime $p$ and truncation horizon $1 \le N$, verifying
that `TruncSpace p N` simultaneously inhabits and satisfies all hypotheses of
`isIntrinsicFunctional_truncBallCollisionIndex`, `learningTrajectory_map_truncProj`, and
`learnsRelativeTo_trunc_iff` on non-degenerate Haar and focused-redistribution states. -/
example (p N : ℕ) [hp : Fact p.Prime] (hN : 1 ≤ N) :
    let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
    let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
    ∃ (μ₀ : ProbabilityMeasure ℤ_[p]) (θ : ℕ → ℕ × TreeTransitionRule p),
      (∀ t, (θ t).1 < N) ∧
        IsIntrinsicFunctional (TruncSpace p N) (truncBallCollisionIndex p N 1) ∧
        (∀ t,
          (learningTrajectory (padicLearningSystem p μ₀) θ t).map (truncProj p N) =
            learningTrajectory (truncLearningSystem p N (μ₀.map (truncProj p N))) θ t) ∧
        LearnsRelativeTo (padicLearningSystem p μ₀) θ (ballCollisionIndex p 1) 0 ∧
        LearnsRelativeTo (truncLearningSystem p N (μ₀.map (truncProj p N))) θ
          (truncBallCollisionIndex p N 1) 0 := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  let θ : ℕ → ℕ × TreeTransitionRule p := fun _ ↦ (0, focusedRule p ⟨0, hp.out.pos⟩)
  have hθ : ∀ t, (θ t).1 < N := fun _ ↦ hN
  refine ⟨padicIntHaarProb p, θ, hθ,
    isIntrinsicFunctional_truncBallCollisionIndex hN,
    learningTrajectory_map_truncProj (padicIntHaarProb p) hθ,
    learnsRelativeTo_padicLearningSystem_focused p, ?_⟩
  exact (learnsRelativeTo_trunc_iff hN (padicIntHaarProb p) hθ 0).mp
    (learnsRelativeTo_padicLearningSystem_focused p)

/-- Concrete joint instantiation on `p = 2, N = 3` ($\mathbb{X}_3 = \mathbb{Z}/8\mathbb{Z}$),
simultaneously verifying isometry invariance of `truncBallCollisionIndex 2 3 1`, initial collision
value `1 / 2`, stationary uniform redistribution, trajectory commutation along
$\pi_3 : \mathbb{Z}_2 \to \mathbb{Z}/8\mathbb{Z}$, and strict learning at step `0`. -/
example :
    let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
    let _ : BorelSpace ℤ_[2] := ⟨rfl⟩
    let θ : ℕ → ℕ × TreeTransitionRule 2 := fun _ ↦ (0, focusedRule 2 ⟨0, by decide⟩)
    IsIntrinsicFunctional (TruncSpace 2 3) (truncBallCollisionIndex 2 3 1) ∧
      truncBallCollisionIndex 2 3 1 (truncUniformProb 2 3) = 1 / 2 ∧
      (truncLearningSystem 2 3 (truncUniformProb 2 3)).evolution (0, uniformRule 2)
          (truncUniformProb 2 3) = truncUniformProb 2 3 ∧
      (∀ t,
        (learningTrajectory (padicLearningSystem 2 (padicIntHaarProb 2)) θ t).map
            (truncProj 2 3) =
          learningTrajectory (truncLearningSystem 2 3 (truncUniformProb 2 3)) θ t) ∧
      (LearnsRelativeTo (padicLearningSystem 2 (padicIntHaarProb 2)) θ
          (ballCollisionIndex 2 1) 0 ↔
        LearnsRelativeTo (truncLearningSystem 2 3 (truncUniformProb 2 3)) θ
          (truncBallCollisionIndex 2 3 1) 0) ∧
      LearnsRelativeTo (truncLearningSystem 2 3 (truncUniformProb 2 3)) θ
        (truncBallCollisionIndex 2 3 1) 0 := by
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  let _ : BorelSpace ℤ_[2] := ⟨rfl⟩
  let θ : ℕ → ℕ × TreeTransitionRule 2 := fun _ ↦ (0, focusedRule 2 ⟨0, by decide⟩)
  have h13 : (1 : ℕ) ≤ 3 := by decide
  have hθ : ∀ t, (θ t).1 < 3 := fun _ ↦ by decide
  refine ⟨isIntrinsicFunctional_truncBallCollisionIndex h13, ?_, ?_, ?_, ?_,
    learnsRelativeTo_truncLearningSystem_focused h13⟩
  · rw [truncBallCollisionIndex_truncUniformProb h13]
    norm_num
  · rw [truncLearningSystem_evolution]
    exact truncTreeRedistribute_uniform 2 3 0
  · intro t
    rw [← map_truncProj_padicIntHaarProb 2 3]
    exact learningTrajectory_map_truncProj (padicIntHaarProb 2) hθ t
  · rw [← map_truncProj_padicIntHaarProb 2 3]
    exact learnsRelativeTo_trunc_iff h13 (padicIntHaarProb 2) hθ 0

end Witnesses

end PadicLearning
