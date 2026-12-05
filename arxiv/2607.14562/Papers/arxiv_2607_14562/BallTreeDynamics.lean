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

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Papers.arxiv_2607_14562.BallGeometry
public import Papers.arxiv_2607_14562.IntrinsicSystem

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The $p$-Ary Tree of Balls, Measure Redistribution, and Intrinsic Learning on $\mathbb{Z}_p$

This module formalizes Section 5 (the rooted $p$-ary tree $\mathcal{T}_p$ of balls of
$\mathbb{Z}_p$, hierarchical transition rules $T_\Theta(B, B')$, and measure redistribution
$\mu_{t+1} = \mathcal{L}_{\Theta_t} \mu_t$) together with the concrete non-degenerate
$\mathbb{Z}_p$ instantiation of `PadicLearning.IntrinsicLearningSystem` and intrinsic learning
witness from Section 6 of Bourama Toni, *Beyond Archimedean Intelligence: Toward an Intrinsic
$p$-Adic Theory of Learning* (`arXiv:2607.14562`, `main.tex`).

## Main declarations

- **Rooted $p$-ary ball tree $\mathcal{T}_p$**: `PadicLearning.PadicBallNode`,
  `PadicLearning.PadicBallNode.instDecidableEq`, `PadicLearning.PadicBallNode.root`,
  `PadicLearning.PadicBallNode.toBall`, `PadicLearning.PadicBallNode.toBall_eq_padicBall`,
  `PadicLearning.PadicBallNode.toBall_nonempty`, `PadicLearning.PadicBallNode.isPadicBall_toBall`,
  `PadicLearning.PadicBallNode.padicBallDepth_toBall`,
  `PadicLearning.PadicBallNode.toBall_injective`, `PadicLearning.PadicBallNode.toBall_isClopen`,
  `PadicLearning.PadicBallNode.toBall_measurableSet`, `PadicLearning.PadicBallNode.children`,
  `PadicLearning.PadicBallNode.toBall_children_eq_padicBall`,
  `PadicLearning.PadicBallNode.children_injective`,
  `PadicLearning.PadicBallNode.toBall_children_subset`,
  `PadicLearning.PadicBallNode.pairwiseDisjoint_toBall_children`,
  `PadicLearning.PadicBallNode.iUnion_toBall_children`, `PadicLearning.PadicBallNode.parent`,
  `PadicLearning.PadicBallNode.parent_children`, `PadicLearning.PadicBallNode.levelNodes`,
  `PadicLearning.PadicBallNode.mem_levelNodes_iff`, `PadicLearning.PadicBallNode.card_levelNodes`,
  `PadicLearning.PadicBallNode.pairwiseDisjoint_toBall_levelNodes`,
  `PadicLearning.PadicBallNode.biUnion_toBall_levelNodes`,
  `PadicLearning.PadicBallNode.children_mem_levelNodes`,
  `PadicLearning.PadicBallNode.sum_levelNodes_succ`.
- **Hierarchical transition rules $T_\Theta$**: `PadicLearning.TreeTransitionRule`,
  `PadicLearning.TreeTransitionRule.weight_le_one`, `PadicLearning.TreeTransitionRule.transition`,
  `PadicLearning.TreeTransitionRule.transition_children`,
  `PadicLearning.TreeTransitionRule.transition_of_not_child`,
  `PadicLearning.TreeTransitionRule.transition_nonneg`,
  `PadicLearning.TreeTransitionRule.sum_transition_children`, `PadicLearning.uniformRule`,
  `PadicLearning.focusedRule`.
- **Haar measure on $\mathbb{Z}_p$ & redistribution $\mathcal{L}_{T, k}$**:
  `PadicLearning.padicIntHaarMeasure`, `PadicLearning.isAddHaarMeasure_padicIntHaarMeasure`,
  `PadicLearning.isProbabilityMeasure_padicIntHaarMeasure`, `PadicLearning.padicIntHaarProb`,
  `PadicLearning.padicIntHaarMeasure_toBall`, `PadicLearning.padicIntHaarProb_toBall`,
  `PadicLearning.ballHaarMeasure`, `PadicLearning.isProbabilityMeasure_ballHaarMeasure`,
  `PadicLearning.ballHaarMeasure_toBall_eq_one`,
  `PadicLearning.ballHaarMeasure_apply_disjoint_eq_zero`, `PadicLearning.treeRedistribute`,
  `PadicLearning.toMeasure_treeRedistribute`, `PadicLearning.treeRedistribute_apply_child`,
  `PadicLearning.treeRedistribute_apply_levelNode`,
  `PadicLearning.treeRedistribute_apply_node_of_depth_le`,
  `PadicLearning.treeRedistribute_uniform_haar`.
- **Concrete $\mathbb{Z}_p$ system & learning witnesses**: `PadicLearning.padicLearningSystem`,
  `PadicLearning.ballCollisionIndex`, `PadicLearning.isIntrinsicFunctional_ballCollisionIndex`,
  `PadicLearning.ballCollisionIndex_padicIntHaarProb`,
  `PadicLearning.learnsRelativeTo_padicLearningSystem_focused`,
  `PadicLearning.not_isIntrinsicFunctional_coordDiff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.14562`):
- **Section 5** (`lines 338–368`, *Learning as Evolution on the Tree of Balls*):
  - Rooted $p$-ary tree $\mathcal{T}_p$ of balls $B_{k, a} = a + p^k \mathbb{Z}_p$
    (`lines 340–347`): `PadicLearning.PadicBallNode`, `PadicLearning.PadicBallNode.root`,
    `PadicLearning.PadicBallNode.toBall`, `PadicLearning.PadicBallNode.children`,
    `PadicLearning.PadicBallNode.parent`, `PadicLearning.PadicBallNode.levelNodes`,
    `PadicLearning.PadicBallNode.iUnion_toBall_children`,
    `PadicLearning.PadicBallNode.pairwiseDisjoint_toBall_children`.
  - Hierarchical transition rule $T_\Theta(B, B')$ (`lines 349–358`):
    `PadicLearning.TreeTransitionRule`, `PadicLearning.TreeTransitionRule.transition`,
    `PadicLearning.TreeTransitionRule.transition_nonneg`,
    `PadicLearning.TreeTransitionRule.sum_transition_children`, `PadicLearning.uniformRule`,
    `PadicLearning.focusedRule`.
  - Weighted system and measure redistribution $\mu_{t+1} = \mathcal{L}_{\Theta_t} \mu_t$
    (`lines 359–368`): `PadicLearning.padicIntHaarMeasure`, `PadicLearning.padicIntHaarProb`,
    `PadicLearning.ballHaarMeasure`, `PadicLearning.treeRedistribute`,
    `PadicLearning.treeRedistribute_apply_child`, `PadicLearning.treeRedistribute_apply_levelNode`,
    `PadicLearning.treeRedistribute_apply_node_of_depth_le`,
    `PadicLearning.treeRedistribute_uniform_haar`.
- **Section 6** (`lines 372–410`, *Intrinsic Learning: A Definition*):
  - Concrete $\mathbb{Z}_p$ instantiation $\mathfrak{L}_p = (\mathbb{X}, \mathcal{B}, \mu,
    \mathcal{L})$: `PadicLearning.padicLearningSystem`.
  - Intrinsic criterion and learning witnesses (`lines 395–408`):
    `PadicLearning.ballCollisionIndex`, `PadicLearning.isIntrinsicFunctional_ballCollisionIndex`,
    `PadicLearning.ballCollisionIndex_padicIntHaarProb`,
    `PadicLearning.learnsRelativeTo_padicLearningSystem_focused`, and negative coordinate-bias
    benchmark `PadicLearning.not_isIntrinsicFunctional_coordDiff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Pointwise

namespace PadicLearning

section BallTree

/-- A vertex of the rooted $p$-ary tree $\mathcal{T}_p$ of balls of $\mathbb{Z}_p$, determined by
its depth `depth : ℕ` and residue class `residue : ZMod (p ^ depth)`. -/
@[ext]
structure PadicBallNode (p : ℕ) where
  /-- Valuation depth `k` of the ball in $\mathcal{T}_p$. -/
  depth : ℕ
  /-- Congruence class modulo $p^{\mathrm{depth}}$ indexing the coset $a + p^k \mathbb{Z}_p$. -/
  residue : ZMod (p ^ depth)

namespace PadicBallNode

/-- Constructive decidable equality on vertices of $\mathcal{T}_p$. -/
instance instDecidableEq (p : ℕ) : DecidableEq (PadicBallNode p)
  | ⟨d₁, r₁⟩, ⟨d₂, r₂⟩ =>
    if h : d₁ = d₂ then by
      subst h
      exact if hr : r₁ = r₂ then isTrue (by simp [hr])
        else isFalse (fun heq ↦ hr (by cases heq; rfl))
    else isFalse (fun heq ↦ h (congrArg PadicBallNode.depth heq))

/-- The root vertex of $\mathcal{T}_p$ at depth `0`, representing $\mathbb{Z}_p$. -/
def root (p : ℕ) : PadicBallNode p := ⟨0, 0⟩

/-- Unfolding equation for `PadicBallNode.root`. -/
theorem root_def (p : ℕ) : root p = ⟨0, 0⟩ := by rw [root]

@[simp, grind =] theorem root_depth (p : ℕ) : (root p).depth = 0 := by rw [root_def]
@[simp, grind =] theorem root_residue (p : ℕ) : (root p).residue = 0 := by rw [root_def]

/-- The `j`-th child vertex ($j \in \mathrm{Fin}\ p$) of a node `B` in $\mathcal{T}_p$,
corresponding to $B_{k+1, a + j p^k}$. -/
def children {p : ℕ} (B : PadicBallNode p) (j : Fin p) : PadicBallNode p :=
  ⟨B.depth + 1, (B.residue.val + j.val * p ^ B.depth : ℕ)⟩

/-- Unfolding equation for `PadicBallNode.children`. -/
theorem children_def {p : ℕ} (B : PadicBallNode p) (j : Fin p) :
    B.children j = ⟨B.depth + 1, (B.residue.val + j.val * p ^ B.depth : ℕ)⟩ := by rw [children]

@[simp, grind =] theorem children_depth {p : ℕ} (B : PadicBallNode p) (j : Fin p) :
    (B.children j).depth = B.depth + 1 := by rw [children_def]
@[simp, grind =] theorem children_residue {p : ℕ} (B : PadicBallNode p) (j : Fin p) :
    (B.children j).residue = (B.residue.val + j.val * p ^ B.depth : ℕ) := by rw [children_def]

/-- Exact natural-number value of `(B.children j).residue` modulo $p^{k+1}$ when $0 < p$. -/
theorem val_children_residue {p : ℕ} (hp : 0 < p) (B : PadicBallNode p) (j : Fin p) :
    (B.children j).residue.val = B.residue.val + j.val * p ^ B.depth := by
  have hnz : NeZero (p ^ B.depth) := ⟨(pow_pos hp B.depth).ne'⟩
  have hlt : B.residue.val + j.val * p ^ B.depth < p ^ (B.depth + 1) := by
    calc B.residue.val + j.val * p ^ B.depth
        < p ^ B.depth + j.val * p ^ B.depth := Nat.add_lt_add_right (ZMod.val_lt B.residue) _
      _ = (j.val + 1) * p ^ B.depth := by ring
      _ ≤ p * p ^ B.depth := Nat.mul_le_mul_right _ j.isLt
      _ = p ^ (B.depth + 1) := by ring
  rw [children_def]; exact ZMod.val_natCast_of_lt hlt

/-- The child map `B.children : Fin p → PadicBallNode p` is injective when $0 < p$. -/
theorem children_injective {p : ℕ} (hp : 0 < p) (B : PadicBallNode p) :
    Function.Injective B.children := fun i j hij ↦ by
  have hval := congrArg (fun C : PadicBallNode p ↦ C.residue.val) hij
  rw [val_children_residue hp, val_children_residue hp] at hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp B.depth) (add_left_cancel hval))

/-- Parent map on $\mathcal{T}_p$, sending the root to itself and a depth-$(k+1)$ node to its
unique depth-$k$ predecessor. -/
def parent {p : ℕ} (B : PadicBallNode p) : PadicBallNode p :=
  match B with
  | ⟨0, _⟩ => root p
  | ⟨k + 1, r⟩ => ⟨k, (r.val : ZMod (p ^ k))⟩

/-- Unfolding equation for `PadicBallNode.parent` at positive depth. -/
theorem parent_def {p : ℕ} (k : ℕ) (r : ZMod (p ^ (k + 1))) :
    (⟨k + 1, r⟩ : PadicBallNode p).parent = ⟨k, (r.val : ZMod (p ^ k))⟩ := by rw [parent]

@[simp, grind =]
theorem parent_root (p : ℕ) : (root p).parent = root p := by nth_rw 1 [root_def]; rw [parent]

@[simp, grind =]
theorem parent_children {p : ℕ} [hp : Fact p.Prime] (B : PadicBallNode p) (j : Fin p) :
    (B.children j).parent = B := by
  rcases B with ⟨k, r⟩
  have hval : ((⟨k, r⟩ : PadicBallNode p).children j).residue.val = r.val + j.val * p ^ k :=
    val_children_residue hp.out.pos ⟨k, r⟩ j
  rw [children_def, parent_def]; ext
  · rfl
  · refine heq_of_eq ?_
    have hnz : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
    change ((((⟨k, r⟩ : PadicBallNode p).children j).residue.val : ℕ) : ZMod (p ^ k)) = r
    rw [hval]; push_cast
    rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self]; simp

section Realization

/-- The closed ultrametric ball $B_{k, a} = a + p^k \mathbb{Z}_p \subseteq \mathbb{Z}_p$
represented by a vertex `B : PadicBallNode p`. -/
noncomputable def toBall {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) : Set ℤ_[p] :=
  PadicInt.toZModPow B.depth ⁻¹' {B.residue}

/-- Unfolding equation for `PadicBallNode.toBall`. -/
theorem toBall_def {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) :
    B.toBall = PadicInt.toZModPow B.depth ⁻¹' {B.residue} := by rw [toBall]

@[simp, grind =] theorem mem_toBall_iff {p : ℕ} [Fact p.Prime] {B : PadicBallNode p} {x : ℤ_[p]} :
    x ∈ B.toBall ↔ PadicInt.toZModPow B.depth x = B.residue := by rw [toBall_def]; rfl

/-- For any representative $a \in \mathbb{Z}_p$ reducing to `B.residue` modulo
$p^{B.\mathrm{depth}}$, `B.toBall` coincides with `padicBall p B.depth a`. -/
theorem toBall_eq_padicBall {p : ℕ} [Fact p.Prime] {B : PadicBallNode p} {a : ℤ_[p]}
    (ha : PadicInt.toZModPow B.depth a = B.residue) : B.toBall = padicBall p B.depth a := by
  ext x; rw [mem_toBall_iff, mem_padicBall_iff_toZModPow, ha, eq_comm]

/-- Canonical representation of `B.toBall` as `padicBall p B.depth (B.residue.val : ℤ_[p])`. -/
theorem toBall_eq_padicBall_natCast {p : ℕ} [hp : Fact p.Prime] (B : PadicBallNode p) :
    B.toBall = padicBall p B.depth (B.residue.val : ℤ_[p]) := by
  refine toBall_eq_padicBall ?_
  have hnz : NeZero (p ^ B.depth) := ⟨(pow_pos hp.out.pos B.depth).ne'⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- The ball represented by `PadicBallNode.root p` is the entire space $\mathbb{Z}_p$. -/
@[simp, grind =]
theorem toBall_root (p : ℕ) [Fact p.Prime] : (root p).toBall = Set.univ := by
  have hzero : PadicInt.toZModPow (root p).depth (0 : ℤ_[p]) = (root p).residue := by
    rw [map_zero, root_residue]
  rw [toBall_eq_padicBall hzero, root_depth, padicBall_zero]

/-- Every vertex of $\mathcal{T}_p$ represents a nonempty ball in $\mathbb{Z}_p$. -/
theorem toBall_nonempty {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) : B.toBall.Nonempty := by
  rw [toBall_eq_padicBall_natCast]; exact padicBall_nonempty p B.depth (B.residue.val : ℤ_[p])

/-- Every `B.toBall` is an admissible closed $p$-adic ball (`IsPadicBall p`). -/
theorem isPadicBall_toBall {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) :
    IsPadicBall p B.toBall := by
  rw [toBall_eq_padicBall_natCast]; exact isPadicBall_padicBall p B.depth (B.residue.val : ℤ_[p])

/-- The intrinsic depth `padicBallDepth p B.toBall` recovers `B.depth`. -/
@[simp, grind =] theorem padicBallDepth_toBall {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) :
    padicBallDepth p B.toBall = B.depth := by
  rw [toBall_eq_padicBall_natCast, padicBallDepth_padicBall]

/-- Distinct vertices of $\mathcal{T}_p$ represent distinct balls in $\mathbb{Z}_p$. -/
theorem toBall_injective {p : ℕ} [hp : Fact p.Prime] :
    Function.Injective (toBall (p := p)) := by
  intro B₁ B₂ h
  have hd : B₁.depth = B₂.depth := by rw [← padicBallDepth_toBall B₁, h, padicBallDepth_toBall]
  rcases B₁ with ⟨d₁, r₁⟩; rcases B₂ with ⟨d₂, r₂⟩; dsimp only at hd; subst hd
  have hnz : NeZero (p ^ d₁) := ⟨(pow_pos hp.out.pos d₁).ne'⟩
  have ha : (r₁.val : ℤ_[p]) ∈ (⟨d₁, r₁⟩ : PadicBallNode p).toBall := by
    rw [mem_toBall_iff]; dsimp only; rw [map_natCast, ZMod.natCast_zmod_val]
  rw [h, mem_toBall_iff] at ha; dsimp only at ha
  rw [map_natCast, ZMod.natCast_zmod_val] at ha; rw [ha]

/-- Every `B.toBall` is clopen in $\mathbb{Z}_p$. -/
theorem toBall_isClopen {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) : IsClopen B.toBall := by
  rw [toBall_eq_padicBall_natCast]; exact isClopen_padicBall p B.depth (B.residue.val : ℤ_[p])

/-- Every `B.toBall` is measurable for any measurable space on $\mathbb{Z}_p$ containing the
open sets. -/
theorem toBall_measurableSet {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [OpensMeasurableSpace ℤ_[p]] (B : PadicBallNode p) : MeasurableSet B.toBall := by
  rw [toBall_eq_padicBall_natCast]; exact measurableSet_padicBall p B.depth (B.residue.val : ℤ_[p])

/-- Realization of a child node `(B.children j).toBall` as a shifted depth-$(k+1)$ `padicBall`
around the canonical center `(B.residue.val : ℤ_[p])`. -/
theorem toBall_children_eq_padicBall {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) (j : Fin p) :
    (B.children j).toBall =
      padicBall p (B.depth + 1)
        ((B.residue.val : ℤ_[p]) + (j.val : ℤ_[p]) * (p : ℤ_[p]) ^ B.depth) := by
  refine toBall_eq_padicBall ?_
  change PadicInt.toZModPow (B.depth + 1)
      ((B.residue.val : ℤ_[p]) + (j.val : ℤ_[p]) * (p : ℤ_[p]) ^ B.depth) =
    ((B.residue.val + j.val * p ^ B.depth : ℕ) : ZMod (p ^ (B.depth + 1)))
  simp only [map_add, map_mul, map_pow, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

/-- Every child ball `(B.children j).toBall` is contained in `B.toBall`. -/
theorem toBall_children_subset {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) (j : Fin p) :
    (B.children j).toBall ⊆ B.toBall := by
  rw [toBall_children_eq_padicBall, toBall_eq_padicBall_natCast]
  exact padicBall_child_subset B.depth (B.residue.val : ℤ_[p]) j

/-- The $p$ child balls `(B.children j).toBall` ($j \in \mathrm{Fin}\ p$) of a node `B` are
pairwise disjoint. -/
theorem pairwiseDisjoint_toBall_children {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) :
    Pairwise fun i j : Fin p ↦ Disjoint (B.children i).toBall (B.children j).toBall := by
  intro i j hij; rw [toBall_children_eq_padicBall, toBall_children_eq_padicBall]
  exact padicBall_subdivision_pairwiseDisjoint B.depth (B.residue.val : ℤ_[p]) hij

/-- Every node ball `B.toBall` splits as the union of its $p$ child balls
`(B.children j).toBall`. -/
theorem iUnion_toBall_children {p : ℕ} [Fact p.Prime] (B : PadicBallNode p) :
    (⋃ j : Fin p, (B.children j).toBall) = B.toBall := by
  simp_rw [toBall_children_eq_padicBall]
  rw [toBall_eq_padicBall_natCast, padicBall_subdivision B.depth (B.residue.val : ℤ_[p])]

private lemma exists_children_eq_succ {p : ℕ} [hp : Fact p.Prime] (k : ℕ)
    (r : ZMod (p ^ (k + 1))) :
    ∃ j : Fin p, (⟨k, (r.val : ZMod (p ^ k))⟩ : PadicBallNode p).children j = ⟨k + 1, r⟩ := by
  have hpk : 0 < p ^ k := pow_pos hp.out.pos k
  have hnz : NeZero (p ^ (k + 1)) := ⟨(pow_pos hp.out.pos (k + 1)).ne'⟩
  have hnz_k : NeZero (p ^ k) := ⟨hpk.ne'⟩
  refine ⟨⟨r.val / p ^ k, Nat.div_lt_of_lt_mul (by simpa [pow_succ] using ZMod.val_lt r)⟩, ?_⟩
  ext
  · rfl
  · refine heq_of_eq ?_
    change (((r.val : ZMod (p ^ k)).val + (r.val / p ^ k) * p ^ k : ℕ) : ZMod (p ^ (k + 1))) = r
    rw [ZMod.val_natCast (p ^ k) r.val, Nat.mod_add_div' r.val (p ^ k), ZMod.natCast_zmod_val]

/-- Every ball `B.toBall` is contained in its parent ball `B.parent.toBall`. -/
theorem toBall_subset_toBall_parent {p : ℕ} [hp : Fact p.Prime] (B : PadicBallNode p) :
    B.toBall ⊆ B.parent.toBall := by
  rcases B with ⟨_ | k, r⟩
  · have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [show (⟨0, r⟩ : PadicBallNode p) = root p from
      PadicBallNode.ext rfl (heq_of_eq (Subsingleton.elim r 0)), parent_root]
  · rw [parent_def]
    obtain ⟨j, hj⟩ := exists_children_eq_succ k r
    rw [← hj]; exact toBall_children_subset _ j

section LevelNodes

/-- Finite set of all nodes at depth `k` in $\mathcal{T}_p$. -/
def levelNodes (p k : ℕ) [hp : Fact p.Prime] : Finset (PadicBallNode p) :=
  let _ : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  Finset.univ.image fun r : ZMod (p ^ k) ↦ ⟨k, r⟩

/-- Unfolding equation for `PadicBallNode.levelNodes`. -/
theorem levelNodes_def (p k : ℕ) [hp : Fact p.Prime] :
    levelNodes p k =
      let _ : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
      Finset.univ.image fun r : ZMod (p ^ k) ↦ ⟨k, r⟩ := by rw [levelNodes]

/-- A node belongs to `levelNodes p k` if and only if its depth equals `k`. -/
@[simp, grind =] theorem mem_levelNodes_iff {p k : ℕ} [hp : Fact p.Prime] {B : PadicBallNode p} :
    B ∈ levelNodes p k ↔ B.depth = k := by
  let _ : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  rw [levelNodes_def, Finset.mem_image]
  refine ⟨fun ⟨_, _, hr⟩ ↦ hr ▸ rfl, fun h ↦ ?_⟩
  rcases B with ⟨d, r⟩; dsimp only at h; subst h; exact ⟨r, Finset.mem_univ r, rfl⟩

/-- At depth `0`, `levelNodes p 0` is the singleton `{root p}`. -/
@[simp, grind =] theorem levelNodes_zero (p : ℕ) [Fact p.Prime] : levelNodes p 0 = {root p} := by
  ext B; rw [mem_levelNodes_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ root_depth p⟩
  rcases B with ⟨d, r⟩; dsimp only at h; subst h
  have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  rw [root_def, Subsingleton.elim r 0]

/-- There are exactly $p^k$ nodes at depth `k` in $\mathcal{T}_p$. -/
@[simp] theorem card_levelNodes (p k : ℕ) [hp : Fact p.Prime] : (levelNodes p k).card = p ^ k := by
  let _ : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  rw [levelNodes_def, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, ZMod.card]

/-- The balls represented by distinct nodes in `levelNodes p k` are pairwise disjoint. -/
theorem pairwiseDisjoint_toBall_levelNodes (p k : ℕ) [Fact p.Prime] :
    (levelNodes p k : Set (PadicBallNode p)).PairwiseDisjoint toBall := by
  intro B₁ hB₁ B₂ hB₂ hne; dsimp only [Function.onFun]
  have hd₁ : B₁.depth = k := mem_levelNodes_iff.mp (Finset.mem_coe.mp hB₁)
  have hd₂ : B₂.depth = k := mem_levelNodes_iff.mp (Finset.mem_coe.mp hB₂)
  have ha₁ : B₁.toBall = padicBall p k (B₁.residue.val : ℤ_[p]) := by
    rw [toBall_eq_padicBall_natCast B₁]
    exact congrArg (fun d ↦ padicBall p d (B₁.residue.val : ℤ_[p])) hd₁
  have ha₂ : B₂.toBall = padicBall p k (B₂.residue.val : ℤ_[p]) := by
    rw [toBall_eq_padicBall_natCast B₂]
    exact congrArg (fun d ↦ padicBall p d (B₂.residue.val : ℤ_[p])) hd₂
  rw [ha₁, ha₂]
  rcases padicBall_eq_or_disjoint k (B₁.residue.val : ℤ_[p]) (B₂.residue.val : ℤ_[p]) with
      heq | hdisj
  · exfalso; rw [← ha₁, ← ha₂] at heq; exact hne (toBall_injective heq)
  · exact hdisj

/-- The balls at depth `k` cover the entire space $\mathbb{Z}_p$. -/
theorem biUnion_toBall_levelNodes (p k : ℕ) [Fact p.Prime] :
    (⋃ B ∈ levelNodes p k, B.toBall) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_toBall_iff, Set.mem_univ, iff_true]
  exact ⟨⟨k, PadicInt.toZModPow k x⟩, mem_levelNodes_iff.mpr rfl, rfl⟩

/-- Every child of a depth-`k` node belongs to `levelNodes p (k + 1)`. -/
theorem children_mem_levelNodes {p k : ℕ} [Fact p.Prime] {B : PadicBallNode p}
    (hB : B ∈ levelNodes p k) (j : Fin p) : B.children j ∈ levelNodes p (k + 1) :=
  mem_levelNodes_iff.mpr (by rw [children_depth, mem_levelNodes_iff.mp hB])

/-- Decomposition of `levelNodes p (k + 1)` as the disjoint union of the child sets of
`levelNodes p k`. -/
theorem levelNodes_succ_eq_biUnion_children (p k : ℕ) [Fact p.Prime] :
    levelNodes p (k + 1) = (levelNodes p k).biUnion fun B ↦ Finset.univ.image B.children := by
  ext C; rw [mem_levelNodes_iff, Finset.mem_biUnion]
  refine ⟨fun hC ↦ ?_, fun ⟨B, hB, hC⟩ ↦ ?_⟩
  · rcases C with ⟨d, r⟩; dsimp only at hC; subst hC
    obtain ⟨j₀, hj₀⟩ := exists_children_eq_succ k r
    exact ⟨⟨k, (r.val : ZMod (p ^ k))⟩, mem_levelNodes_iff.mpr rfl,
      Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, hj₀⟩⟩
  · rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
    rw [children_depth, mem_levelNodes_iff.mp hB]

/-- Splitting a sum over `levelNodes p (k + 1)` into a double sum over `levelNodes p k` and
`Fin p`. -/
theorem sum_levelNodes_succ {M : Type*} [AddCommMonoid M] (p k : ℕ) [hp : Fact p.Prime]
    (f : PadicBallNode p → M) :
    ∑ C ∈ levelNodes p (k + 1), f C =
      ∑ B ∈ levelNodes p k, ∑ j : Fin p, f (B.children j) := by
  rw [levelNodes_succ_eq_biUnion_children, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun B _ ↦
      Finset.sum_image fun _ _ _ _ hij ↦ children_injective hp.out.pos B hij
  · intro B₁ _ B₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    rcases Finset.mem_image.mp hC₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨j₂, _, hC⟩
    have hpar := congrArg parent hC
    rw [parent_children, parent_children] at hpar; exact hne hpar.symm

end LevelNodes

end Realization

end PadicBallNode

end BallTree

section TransitionRules

/-- A hierarchical transition rule $T_\Theta(B, B')$ on the $p$-ary ball tree $\mathcal{T}_p$,
assigning nonnegative branching probabilities summing to `1` across the $p$ children of every
node `B`. -/
@[ext]
structure TreeTransitionRule (p : ℕ) where
  /-- Branching probability weight $T_\Theta(B, \mathrm{child}_j(B))$ toward the `j`-th child. -/
  weight : PadicBallNode p → Fin p → ℝ
  /-- Nonnegativity of every transition weight. -/
  weight_nonneg : ∀ B j, 0 ≤ weight B j
  /-- Normalization: child weights from every node sum to `1`. -/
  sum_weight : ∀ B, ∑ j : Fin p, weight B j = 1

namespace TreeTransitionRule

/-- Every branching weight of a `TreeTransitionRule` is at most `1`. -/
theorem weight_le_one {p : ℕ} (T : TreeTransitionRule p) (B : PadicBallNode p) (j : Fin p) :
    T.weight B j ≤ 1 :=
  (Finset.single_le_sum (fun i _ ↦ T.weight_nonneg B i) (Finset.mem_univ j)).trans_eq
    (T.sum_weight B)

/-- Point-to-point hierarchical transition weight $T_\Theta(B, B')$ on $\mathcal{T}_p$, returning
`T.weight B j` if `B' = B.children j` and `0` otherwise. -/
def transition {p : ℕ} (T : TreeTransitionRule p) (B B' : PadicBallNode p) : ℝ :=
  ∑ j : Fin p, if B' = B.children j then T.weight B j else 0

/-- Unfolding equation for `TreeTransitionRule.transition`. -/
theorem transition_def {p : ℕ} (T : TreeTransitionRule p) (B B' : PadicBallNode p) :
    T.transition B B' = ∑ j : Fin p, if B' = B.children j then T.weight B j else 0 := by
  rw [transition]

/-- Evaluation of `T.transition` on a child `B.children j` when $p$ is prime. -/
@[simp, grind =]
theorem transition_children {p : ℕ} [hp : Fact p.Prime] (T : TreeTransitionRule p)
    (B : PadicBallNode p) (j : Fin p) : T.transition B (B.children j) = T.weight B j := by
  rw [transition_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right
      (fun heq ↦ absurd (PadicBallNode.children_injective hp.out.pos B heq.symm) hij)
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `T.transition B B'` vanishes whenever `B'` is not a child of `B`. -/
theorem transition_of_not_child {p : ℕ} (T : TreeTransitionRule p) {B B' : PadicBallNode p}
    (h : ∀ j : Fin p, B' ≠ B.children j) : T.transition B B' = 0 := by
  rw [transition_def]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (h j)

/-- Every transition value `T.transition B B'` is nonnegative. -/
theorem transition_nonneg {p : ℕ} (T : TreeTransitionRule p) (B B' : PadicBallNode p) :
    0 ≤ T.transition B B' := by
  rw [transition_def]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact T.weight_nonneg B j; exact le_rfl]

/-- Transition weights from `B` summed over all children equal `1`. -/
theorem sum_transition_children {p : ℕ} [Fact p.Prime] (T : TreeTransitionRule p)
    (B : PadicBallNode p) : ∑ j : Fin p, T.transition B (B.children j) = 1 := by
  simp_rw [transition_children]; exact T.sum_weight B

end TreeTransitionRule

/-- The uniform transition rule on $\mathcal{T}_p$, splitting mass equally with weight $1 / p$
across all $p$ children of every vertex. -/
noncomputable def uniformRule (p : ℕ) [hp : Fact p.Prime] : TreeTransitionRule p where
  weight _ _ := 1 / (p : ℝ)
  weight_nonneg _ _ := by positivity
  sum_weight _ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- Weight characterization for `PadicLearning.uniformRule`. -/
theorem uniformRule_def (p : ℕ) [Fact p.Prime] :
    (uniformRule p).weight = fun _ _ ↦ 1 / (p : ℝ) := by rw [uniformRule]
@[simp, grind =] theorem uniformRule_weight (p : ℕ) [Fact p.Prime] (B : PadicBallNode p)
    (j : Fin p) : (uniformRule p).weight B j = 1 / (p : ℝ) := by rw [uniformRule_def]

/-- The deterministic focused transition rule on $\mathcal{T}_p$, concentrating all mass on child
branch `j₀`. -/
def focusedRule (p : ℕ) (j₀ : Fin p) : TreeTransitionRule p where
  weight _ j := if j = j₀ then 1 else 0
  weight_nonneg _ j := by split_ifs <;> norm_num
  sum_weight _ := by simp

/-- Weight characterization for `PadicLearning.focusedRule`. -/
theorem focusedRule_def (p : ℕ) (j₀ : Fin p) :
    (focusedRule p j₀).weight = fun _ j ↦ if j = j₀ then 1 else 0 := by rw [focusedRule]
@[simp, grind =] theorem focusedRule_weight (p : ℕ) (j₀ : Fin p)
    (B : PadicBallNode p) (j : Fin p) :
    (focusedRule p j₀).weight B j = if j = j₀ then 1 else 0 := by rw [focusedRule_def]

end TransitionRules

section HaarAndRedistribution

/-- Normalized additive Haar probability measure on the compact additive group $\mathbb{Z}_p$,
defined as `Measure.addHaarMeasure ⊤`. -/
noncomputable def padicIntHaarMeasure (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : Measure ℤ_[p] := Measure.addHaarMeasure ⊤

/-- Unfolding equation for `PadicLearning.padicIntHaarMeasure`. -/
theorem padicIntHaarMeasure_def (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : padicIntHaarMeasure p = Measure.addHaarMeasure ⊤ := by
  rw [padicIntHaarMeasure]

/-- `PadicLearning.padicIntHaarMeasure p` is an additive Haar measure on $\mathbb{Z}_p$. -/
instance isAddHaarMeasure_padicIntHaarMeasure (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : (padicIntHaarMeasure p).IsAddHaarMeasure := by
  rw [padicIntHaarMeasure_def]; exact Measure.isAddHaarMeasure_addHaarMeasure ⊤

/-- `PadicLearning.padicIntHaarMeasure p` has total mass `1` on $\mathbb{Z}_p$. -/
instance isProbabilityMeasure_padicIntHaarMeasure (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : IsProbabilityMeasure (padicIntHaarMeasure p) := by
  refine ⟨?_⟩; rw [padicIntHaarMeasure_def, ← PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

/-- Normalized additive Haar probability measure on $\mathbb{Z}_p$ bundled as a
`ProbabilityMeasure ℤ_[p]`. -/
noncomputable def padicIntHaarProb (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : ProbabilityMeasure ℤ_[p] :=
  ⟨padicIntHaarMeasure p, isProbabilityMeasure_padicIntHaarMeasure p⟩

/-- Unfolding equation for `PadicLearning.padicIntHaarProb`. -/
theorem padicIntHaarProb_def (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    padicIntHaarProb p = ⟨padicIntHaarMeasure p, isProbabilityMeasure_padicIntHaarMeasure p⟩ := by
  rw [padicIntHaarProb]

@[simp, grind =] theorem toMeasure_padicIntHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    (padicIntHaarProb p : Measure ℤ_[p]) = padicIntHaarMeasure p := by
  rw [padicIntHaarProb_def, ProbabilityMeasure.coe_mk]

private lemma vadd_padicBall_eq {p : ℕ} [Fact p.Prime] (k : ℕ) (a b : ℤ_[p]) :
    (b - a) +ᵥ padicBall p k a = padicBall p k b := by
  ext x; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_padicBall_iff]
  rw [show -(b - a) + x - a = x - b by ring]

private lemma padicIntHaarMeasure_padicBall_eq {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) (a b : ℤ_[p]) :
    padicIntHaarMeasure p (padicBall p k a) = padicIntHaarMeasure p (padicBall p k b) := by
  rw [← vadd_padicBall_eq k a b, measure_vadd]

/-- Every depth-`k` tree ball `B.toBall` has additive Haar measure $p^{-k}$. -/
theorem padicIntHaarMeasure_toBall {p : ℕ} [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (B : PadicBallNode p) :
    padicIntHaarMeasure p B.toBall = ((p : ℝ≥0∞) ^ B.depth)⁻¹ := by
  have htrans : ∀ C ∈ PadicBallNode.levelNodes p B.depth,
      padicIntHaarMeasure p C.toBall = padicIntHaarMeasure p B.toBall := fun C hC ↦ by
    rcases C with ⟨_, r⟩; have hd : _ = B.depth := PadicBallNode.mem_levelNodes_iff.mp hC; subst hd
    rw [PadicBallNode.toBall_eq_padicBall_natCast ⟨B.depth, r⟩,
      PadicBallNode.toBall_eq_padicBall_natCast B]
    exact padicIntHaarMeasure_padicBall_eq B.depth (r.val : ℤ_[p]) (B.residue.val : ℤ_[p])
  have hsum : (padicIntHaarMeasure p) Set.univ =
      ∑ C ∈ PadicBallNode.levelNodes p B.depth, padicIntHaarMeasure p C.toBall := by
    rw [← PadicBallNode.biUnion_toBall_levelNodes p B.depth]
    exact measure_biUnion_finset (PadicBallNode.pairwiseDisjoint_toBall_levelNodes p B.depth)
      (fun C _ ↦ C.toBall_measurableSet)
  rw [measure_univ, Finset.sum_congr rfl htrans, Finset.sum_const,
    PadicBallNode.card_levelNodes, nsmul_eq_mul, Nat.cast_pow] at hsum
  have hp_ne : (p : ℝ≥0∞) ^ B.depth ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hinv := congrArg (((p : ℝ≥0∞) ^ B.depth)⁻¹ * ·) hsum
  rw [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hp_ne
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)), one_mul] at hinv
  exact hinv.symm

/-- Every depth-`k` tree ball `B.toBall` has Haar probability $p^{-k}$. -/
@[simp, grind =] theorem padicIntHaarProb_toBall {p : ℕ} [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (B : PadicBallNode p) :
    padicIntHaarProb p B.toBall = (p : ℝ≥0)⁻¹ ^ B.depth := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, toMeasure_padicIntHaarProb,
    padicIntHaarMeasure_toBall, ENNReal.coe_pow,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hp.out.ne_zero), ENNReal.coe_natCast, ENNReal.inv_pow]

/-- Every admissible ball `padicBall p k a` has additive Haar measure $p^{-k}$. -/
theorem padicIntHaarMeasure_padicBall {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (k : ℕ) (a : ℤ_[p]) :
    padicIntHaarMeasure p (padicBall p k a) = ((p : ℝ≥0∞) ^ k)⁻¹ := by
  let B : PadicBallNode p := ⟨k, PadicInt.toZModPow k a⟩
  rw [← PadicBallNode.toBall_eq_padicBall (B := B) (a := a) rfl]; exact padicIntHaarMeasure_toBall B

/-- Every admissible ball `padicBall p k a` has Haar probability $p^{-k}$. -/
@[simp, grind =] theorem padicIntHaarProb_padicBall {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) (a : ℤ_[p]) :
    padicIntHaarProb p (padicBall p k a) = (p : ℝ≥0)⁻¹ ^ k := by
  let B : PadicBallNode p := ⟨k, PadicInt.toZModPow k a⟩
  rw [← PadicBallNode.toBall_eq_padicBall (B := B) (a := a) rfl]; exact padicIntHaarProb_toBall B

/-- Uniform normalized Haar probability measure supported on the ball `B.toBall`. -/
noncomputable def ballHaarMeasure {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (B : PadicBallNode p) : Measure ℤ_[p] :=
  ((p : ℝ≥0∞) ^ B.depth) • (padicIntHaarMeasure p).restrict B.toBall

/-- Unfolding equation for `PadicLearning.ballHaarMeasure`. -/
theorem ballHaarMeasure_def {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (B : PadicBallNode p) :
    ballHaarMeasure B = ((p : ℝ≥0∞) ^ B.depth) • (padicIntHaarMeasure p).restrict B.toBall := by
  rw [ballHaarMeasure]

/-- `PadicLearning.ballHaarMeasure B` is a probability measure on $\mathbb{Z}_p$. -/
instance isProbabilityMeasure_ballHaarMeasure {p : ℕ} [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (B : PadicBallNode p) :
    IsProbabilityMeasure (ballHaarMeasure B) := by
  refine ⟨?_⟩
  rw [ballHaarMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    padicIntHaarMeasure_toBall]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))

/-- `PadicLearning.ballHaarMeasure B` assigns full mass `1` to `B.toBall`. -/
@[simp, grind =] theorem ballHaarMeasure_toBall_eq_one {p : ℕ} [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (B : PadicBallNode p) :
    ballHaarMeasure B B.toBall = 1 := by
  rw [ballHaarMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' B.toBall_measurableSet, Set.inter_self, padicIntHaarMeasure_toBall]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))

/-- `PadicLearning.ballHaarMeasure B` vanishes on any set disjoint from `B.toBall`. -/
theorem ballHaarMeasure_apply_disjoint_eq_zero {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] {B : PadicBallNode p} {S : Set ℤ_[p]} (hS : Disjoint S B.toBall) :
    ballHaarMeasure B S = 0 := by
  rw [ballHaarMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' B.toBall_measurableSet, hS.inter_eq, measure_empty, mul_zero]

private lemma sum_nnreal_weight_eq_one {p : ℕ} (T : TreeTransitionRule p) (B : PadicBallNode p) :
    ∑ j : Fin p, (NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0∞) = 1 := by
  have hnn : ∑ j : Fin p, NNReal.mk (T.weight B j) (T.weight_nonneg B j) = 1 := by
    apply NNReal.coe_injective; push_cast; exact T.sum_weight B
  rw [← ENNReal.ofNNReal_finsetSum, hnn, ENNReal.coe_one]

private lemma treeRedistribute_sum_univ {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (T : TreeTransitionRule p) (k : ℕ) (μ : ProbabilityMeasure ℤ_[p]) :
    (∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
      ((μ B.toBall * NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) •
        ballHaarMeasure (B.children j)) Set.univ = 1 := by
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  calc ∑ B ∈ PadicBallNode.levelNodes p k,
        ∑ j : Fin p, ((μ B.toBall * NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) :
          ℝ≥0∞)
      = ∑ B ∈ PadicBallNode.levelNodes p k, (μ B.toBall : ℝ≥0∞) *
          ∑ j : Fin p, (NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0∞) :=
          Finset.sum_congr rfl fun B _ ↦ by simp_rw [ENNReal.coe_mul, ← Finset.mul_sum]
    _ = ∑ B ∈ PadicBallNode.levelNodes p k, (μ : Measure ℤ_[p]) B.toBall :=
          Finset.sum_congr rfl fun B _ ↦ by
            rw [sum_nnreal_weight_eq_one T B, mul_one,
              ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    _ = (μ : Measure ℤ_[p]) (⋃ B ∈ PadicBallNode.levelNodes p k, B.toBall) :=
          (measure_biUnion_finset (PadicBallNode.pairwiseDisjoint_toBall_levelNodes p k)
            fun B _ ↦ B.toBall_measurableSet).symm
    _ = 1 := by rw [PadicBallNode.biUnion_toBall_levelNodes, measure_univ]

/-- Hierarchical measure-redistribution operator $\mathcal{L}_{T, k} : \mathcal{P}(\mathbb{Z}_p)
\to \mathcal{P}(\mathbb{Z}_p)$ associated with a transition rule `T` at depth `k`, redistributing
each depth-`k` ball's mass `μ B.toBall` across its children `B.children j` according to
`T.weight B j` with uniform conditional Haar distribution `ballHaarMeasure (B.children j)`. -/
noncomputable def treeRedistribute {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (T : TreeTransitionRule p) (k : ℕ) (μ : ProbabilityMeasure ℤ_[p]) :
    ProbabilityMeasure ℤ_[p] :=
  ⟨∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
      ((μ B.toBall * NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) •
        ballHaarMeasure (B.children j),
    ⟨treeRedistribute_sum_univ T k μ⟩⟩

/-- Underlying `Measure ℤ_[p]` formula for `PadicLearning.treeRedistribute`. -/
theorem toMeasure_treeRedistribute {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (T : TreeTransitionRule p) (k : ℕ) (μ : ProbabilityMeasure ℤ_[p]) :
    (treeRedistribute T k μ : Measure ℤ_[p]) =
      ∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
        ((μ B.toBall * NNReal.mk (T.weight B j) (T.weight_nonneg B j) : ℝ≥0) : ℝ≥0∞) •
          ballHaarMeasure (B.children j) := by
  rw [treeRedistribute, ProbabilityMeasure.coe_mk]

/-- Measure of a depth-`(k + 1)` child ball `(B.children j).toBall` under `treeRedistribute T k μ`:
$(\mathcal{L}_{T, k} \mu)(B_{\mathrm{child}, j}) = T(B, B_{\mathrm{child}, j}) \mu(B)$. -/
theorem treeRedistribute_apply_child {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (T : TreeTransitionRule p) {k : ℕ} (μ : ProbabilityMeasure ℤ_[p])
    {B : PadicBallNode p} (hB : B.depth = k) (j : Fin p) :
    treeRedistribute T k μ (B.children j).toBall =
      NNReal.mk (T.weight B j) (T.weight_nonneg B j) * μ B.toBall := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, toMeasure_treeRedistribute]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hBmem : B ∈ PadicBallNode.levelNodes p k := PadicBallNode.mem_levelNodes_iff.mpr hB
  have hchild_mem : B.children j ∈ PadicBallNode.levelNodes p (k + 1) :=
    PadicBallNode.children_mem_levelNodes hBmem j
  have hzero : ∀ (B' : PadicBallNode p) (hB' : B' ∈ PadicBallNode.levelNodes p k) (j' : Fin p),
      (B' ≠ B ∨ j' ≠ j) → ballHaarMeasure (B'.children j') (B.children j).toBall = 0 := by
    intro B' hB' j' hne
    refine ballHaarMeasure_apply_disjoint_eq_zero
      ((PadicBallNode.pairwiseDisjoint_toBall_levelNodes p (k + 1))
        (Finset.mem_coe.mpr hchild_mem)
        (Finset.mem_coe.mpr (PadicBallNode.children_mem_levelNodes hB' j')) fun heq ↦ ?_)
    have hpar := congrArg PadicBallNode.parent heq
    rw [PadicBallNode.parent_children, PadicBallNode.parent_children] at hpar
    rcases hne with hBB | hjj
    · exact hBB hpar.symm
    · subst hpar; exact hjj (PadicBallNode.children_injective hp.out.pos B heq.symm)
  rw [Finset.sum_eq_single B ?_ (fun h ↦ absurd hBmem h)]
  · rw [Finset.sum_eq_single j ?_ (fun h ↦ absurd (Finset.mem_univ j) h)]
    · rw [ballHaarMeasure_toBall_eq_one, mul_one, mul_comm, ENNReal.coe_mul]
    · intro j' _ hj'; rw [hzero B hBmem j' (Or.inr hj'), mul_zero]
  · intro B' hB' hne
    exact Finset.sum_eq_zero fun j' _ ↦ by rw [hzero B' hB' j' (Or.inl hne), mul_zero]

/-- `treeRedistribute T k μ` preserves the measure of every depth-`k` ball `B.toBall`. -/
theorem treeRedistribute_apply_levelNode {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (T : TreeTransitionRule p) {k : ℕ} (μ : ProbabilityMeasure ℤ_[p])
    {B : PadicBallNode p} (hB : B.depth = k) : treeRedistribute T k μ B.toBall = μ B.toBall := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← PadicBallNode.iUnion_toBall_children,
    measure_iUnion (PadicBallNode.pairwiseDisjoint_toBall_children B)
      (fun j ↦ (B.children j).toBall_measurableSet),
    tsum_fintype (L := .unconditional (Fin p))]
  have hterm : ∀ j : Fin p,
      (treeRedistribute T k μ : Measure ℤ_[p]) (B.children j).toBall =
        ((NNReal.mk (T.weight B j) (T.weight_nonneg B j) * μ B.toBall : ℝ≥0) : ℝ≥0∞) :=
    fun j ↦ by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        treeRedistribute_apply_child T μ hB j]
  simp_rw [hterm, ENNReal.coe_mul, ← Finset.sum_mul]
  rw [sum_nnreal_weight_eq_one T B, one_mul, PadicBallNode.iUnion_toBall_children]

/-- `treeRedistribute T k μ` preserves the measure of every tree ball `B.toBall` of depth at most
`k`. -/
theorem treeRedistribute_apply_node_of_depth_le {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (T : TreeTransitionRule p) {k : ℕ} (μ : ProbabilityMeasure ℤ_[p])
    {B : PadicBallNode p} (hB : B.depth ≤ k) : treeRedistribute T k μ B.toBall = μ B.toBall := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hB
  suffices ∀ (d : ℕ) (B : PadicBallNode p), B.depth + d = k →
      treeRedistribute T k μ B.toBall = μ B.toBall from this d B hd.symm
  intro d; induction d with
  | zero => intro B hBk; rw [add_zero] at hBk; exact treeRedistribute_apply_levelNode T μ hBk
  | succ d ih =>
    intro B hBk; apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← PadicBallNode.iUnion_toBall_children,
      measure_iUnion (PadicBallNode.pairwiseDisjoint_toBall_children B)
        (fun j ↦ (B.children j).toBall_measurableSet),
      tsum_fintype (L := .unconditional (Fin p))]
    have hchild : ∀ j : Fin p,
        (treeRedistribute T k μ : Measure ℤ_[p]) (B.children j).toBall =
          (μ : Measure ℤ_[p]) (B.children j).toBall := fun j ↦ by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact congrArg ENNReal.ofNNReal
        (ih (B.children j) (by rw [PadicBallNode.children_depth]; omega))
    simp_rw [hchild, ← tsum_fintype (L := .unconditional (Fin p)),
      ← measure_iUnion (PadicBallNode.pairwiseDisjoint_toBall_children B)
        (fun j ↦ (B.children j).toBall_measurableSet),
      PadicBallNode.iUnion_toBall_children, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- The uniform transition rule fixes the normalized Haar probability measure on $\mathbb{Z}_p$ at
every level `k`. -/
theorem treeRedistribute_uniform_haar (p k : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] :
    treeRedistribute (uniformRule p) k (padicIntHaarProb p) = padicIntHaarProb p := by
  refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun S hS ↦ ?_
  rw [toMeasure_treeRedistribute, toMeasure_padicIntHaarProb]
  have hterm : ∀ B ∈ PadicBallNode.levelNodes p k, ∀ j : Fin p,
      ((padicIntHaarProb p B.toBall *
          NNReal.mk ((uniformRule p).weight B j) ((uniformRule p).weight_nonneg B j) : ℝ≥0) :
          ℝ≥0∞) • ballHaarMeasure (B.children j) =
      (padicIntHaarMeasure p).restrict (B.children j).toBall := by
    intro B hB j; have hd : B.depth = k := PadicBallNode.mem_levelNodes_iff.mp hB
    rw [padicIntHaarProb_toBall, hd, ballHaarMeasure_def, PadicBallNode.children_depth, hd,
      smul_smul]
    have hcoeff : (((p : ℝ≥0)⁻¹ ^ k *
        NNReal.mk ((uniformRule p).weight B j) ((uniformRule p).weight_nonneg B j) : ℝ≥0) :
        ℝ≥0∞) * (p : ℝ≥0∞) ^ (k + 1) = 1 := by
      have hwt : NNReal.mk ((uniformRule p).weight B j) ((uniformRule p).weight_nonneg B j) =
          (p : ℝ≥0)⁻¹ := by apply NNReal.coe_injective; simp [one_div]
      rw [hwt, ← pow_succ, ENNReal.coe_pow, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hp.out.ne_zero),
        ENNReal.coe_natCast, ← ENNReal.inv_pow]
      exact ENNReal.inv_mul_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))
    rw [hcoeff, one_smul]
  have hsum_eq :
      ∑ B ∈ PadicBallNode.levelNodes p k, ∑ j : Fin p,
        ((padicIntHaarProb p B.toBall *
            NNReal.mk ((uniformRule p).weight B j) ((uniformRule p).weight_nonneg B j) : ℝ≥0) :
            ℝ≥0∞) • ballHaarMeasure (B.children j) =
      ∑ C ∈ PadicBallNode.levelNodes p (k + 1), (padicIntHaarMeasure p).restrict C.toBall := by
    rw [PadicBallNode.sum_levelNodes_succ]
    exact Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun j _ ↦ hterm B hB j
  rw [hsum_eq]; simp only [sum_apply]
  have hpart : ∀ C ∈ PadicBallNode.levelNodes p (k + 1),
      (padicIntHaarMeasure p).restrict C.toBall S = padicIntHaarMeasure p (S ∩ C.toBall) :=
    fun C _ ↦ Measure.restrict_apply' C.toBall_measurableSet
  rw [Finset.sum_congr rfl hpart]
  have hdisj : (PadicBallNode.levelNodes p (k + 1) : Set (PadicBallNode p)).PairwiseDisjoint
      fun C ↦ S ∩ C.toBall :=
    (PadicBallNode.pairwiseDisjoint_toBall_levelNodes p (k + 1)).mono fun _ ↦ Set.inter_subset_right
  rw [← measure_biUnion_finset hdisj (fun C _ ↦ hS.inter C.toBall_measurableSet),
    ← Set.inter_iUnion₂, PadicBallNode.biUnion_toBall_levelNodes, Set.inter_univ]

end HaarAndRedistribution

section ConcreteSystemAndLearning

/-- Concrete non-degenerate `IntrinsicLearningSystem` on $\mathbb{Z}_p$ whose admissible balls are
`{S | IsPadicBall p S}` and whose evolution operator is hierarchical measure redistribution
`fun ⟨k, T⟩ μ ↦ treeRedistribute T k μ`. -/
noncomputable def padicLearningSystem (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (μ₀ : ProbabilityMeasure ℤ_[p]) :
    IntrinsicLearningSystem ℤ_[p] (ℕ × TreeTransitionRule p) where
  balls := {S | IsPadicBall p S}
  isClosedBall := by
    rintro S hS; rcases isPadicBall_iff.mp hS with ⟨k, a, rfl⟩
    exact ⟨a, (p : ℝ) ^ (-(k : ℤ)), zpow_pos (by exact_mod_cast hp.out.pos) _, padicBall_def p k a⟩
  initialMeasure := μ₀
  evolution := fun ⟨k, T⟩ μ ↦ treeRedistribute T k μ

@[simp, grind =] theorem padicLearningSystem_balls (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (μ₀ : ProbabilityMeasure ℤ_[p]) :
    (padicLearningSystem p μ₀).balls = {S | IsPadicBall p S} := by rw [padicLearningSystem]

@[simp, grind =] theorem padicLearningSystem_initialMeasure (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ₀ : ProbabilityMeasure ℤ_[p]) :
    (padicLearningSystem p μ₀).initialMeasure = μ₀ := by rw [padicLearningSystem]

@[simp, grind =] theorem padicLearningSystem_evolution (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ₀ : ProbabilityMeasure ℤ_[p])
    (θ : ℕ × TreeTransitionRule p) (μ : ProbabilityMeasure ℤ_[p]) :
    (padicLearningSystem p μ₀).evolution θ μ = treeRedistribute θ.2 θ.1 μ := by
  rw [padicLearningSystem]

/-- Every tree ball `B.toBall` belongs to `(padicLearningSystem p μ₀).balls`. -/
theorem toBall_mem_padicLearningSystem_balls {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (μ₀ : ProbabilityMeasure ℤ_[p]) (B : PadicBallNode p) :
    B.toBall ∈ (padicLearningSystem p μ₀).balls := by
  rw [padicLearningSystem_balls]; exact B.isPadicBall_toBall

/-- Level-`k` ball collision index (quadratic Rényi concentration)
$I_k(\mu) = \sum_{B \in \mathcal{T}_p(k)} \mu(B)^2$ on $\mathcal{P}(\mathbb{Z}_p)$. -/
noncomputable def ballCollisionIndex (p k : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    (μ : ProbabilityMeasure ℤ_[p]) : ℝ :=
  ∑ B ∈ PadicBallNode.levelNodes p k, ((μ B.toBall : ℝ) ^ 2)

/-- Unfolding equation for `PadicLearning.ballCollisionIndex`. -/
theorem ballCollisionIndex_def (p k : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    (μ : ProbabilityMeasure ℤ_[p]) :
    ballCollisionIndex p k μ =
      ∑ B ∈ PadicBallNode.levelNodes p k, ((μ B.toBall : ℝ) ^ 2) := by rw [ballCollisionIndex]

/-- The ball collision index `ballCollisionIndex p k μ` is nonnegative. -/
theorem ballCollisionIndex_nonneg (p k : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    (μ : ProbabilityMeasure ℤ_[p]) :
    0 ≤ ballCollisionIndex p k μ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The ball collision index `ballCollisionIndex p k` is an intrinsic functional on
$\mathcal{P}(\mathbb{Z}_p)$, invariant under every isometric bijection of $\mathbb{Z}_p$. -/
theorem isIntrinsicFunctional_ballCollisionIndex (p k : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : IsIntrinsicFunctional ℤ_[p] (ballCollisionIndex p k) := by
  let F : Finset (Set ℤ_[p]) := (PadicBallNode.levelNodes p k).image PadicBallNode.toBall
  refine isIntrinsicFunctional_of_ballPartition_preimage (F := F) ?_ (fun r ↦ (r : ℝ) ^ 2) ?_ ?_
  · intro S hS; rcases Finset.mem_image.mp hS with ⟨B, _, rfl⟩; exact B.toBall_measurableSet
  · intro μ; rw [ballCollisionIndex_def, Finset.sum_image]
    intro B₁ _ B₂ _ h; exact PadicBallNode.toBall_injective h
  · intro f S hS; rcases Finset.mem_image.mp hS with ⟨B, hB, rfl⟩
    have hd : B.depth = k := PadicBallNode.mem_levelNodes_iff.mp hB
    have hB_eq : B.toBall = padicBall p k (B.residue.val : ℤ_[p]) := by
      rw [PadicBallNode.toBall_eq_padicBall_natCast B]
      exact congrArg (fun d ↦ padicBall p d (B.residue.val : ℤ_[p])) hd
    have hpre_eq : f ⁻¹' B.toBall = padicBall p k (f.symm (B.residue.val : ℤ_[p])) := by
      rw [hB_eq, padicBall_def, f.preimage_closedBall, padicBall_def]
    let B' : PadicBallNode p := ⟨k, PadicInt.toZModPow k (f.symm (B.residue.val : ℤ_[p]))⟩
    refine Finset.mem_image.mpr ⟨B', PadicBallNode.mem_levelNodes_iff.mpr rfl, ?_⟩
    rw [PadicBallNode.toBall_eq_padicBall (B := B') rfl, hpre_eq]

/-- Value of the level-`k` ball collision index on the normalized Haar probability measure
`padicIntHaarProb p`: $I_k(\mu_{\mathrm{Haar}}) = p^{-k}$. -/
theorem ballCollisionIndex_padicIntHaarProb (p k : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : ballCollisionIndex p k (padicIntHaarProb p) = (p : ℝ)⁻¹ ^ k := by
  rw [ballCollisionIndex_def]
  have hterm : ∀ B ∈ PadicBallNode.levelNodes p k,
      ((padicIntHaarProb p B.toBall : ℝ) ^ 2) = ((p : ℝ)⁻¹ ^ k) ^ 2 := fun B hB ↦ by
    rw [padicIntHaarProb_toBall, PadicBallNode.mem_levelNodes_iff.mp hB]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, PadicBallNode.card_levelNodes, nsmul_eq_mul,
    Nat.cast_pow, sq, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_pow, one_mul]

/-- **Concrete intrinsic learning witness on $\mathbb{Z}_p$**: for every prime $p$, starting from
the uniform Haar probability measure `padicIntHaarProb p` and applying the focused depth-`0`
transition rule `focusedRule p ⟨0, hp.out.pos⟩`, `padicLearningSystem` strictly increases the
intrinsic ball collision index `ballCollisionIndex p 1` at step `0`. -/
theorem learnsRelativeTo_padicLearningSystem_focused (p : ℕ) [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    LearnsRelativeTo (padicLearningSystem p (padicIntHaarProb p))
      (fun _ ↦ (0, focusedRule p ⟨0, hp.out.pos⟩)) (ballCollisionIndex p 1) 0 := by
  rw [learnsRelativeTo_iff, learningTrajectory_zero, learningTrajectory_succ,
    padicLearningSystem_initialMeasure, padicLearningSystem_evolution,
    ballCollisionIndex_padicIntHaarProb, pow_one]
  let j₀ : Fin p := ⟨0, hp.out.pos⟩
  let μ₁ := treeRedistribute (focusedRule p j₀) 0 (padicIntHaarProb p)
  have hrhs : ballCollisionIndex p 1 μ₁ = 1 := by
    rw [ballCollisionIndex_def, PadicBallNode.sum_levelNodes_succ p 0,
      PadicBallNode.levelNodes_zero, Finset.sum_singleton]
    have hchild : ∀ j : Fin p,
        ((μ₁ ((PadicBallNode.root p).children j).toBall : ℝ) ^ 2) =
          if j = j₀ then 1 else 0 := fun j ↦ by
      have hchild_val : μ₁ ((PadicBallNode.root p).children j).toBall =
          NNReal.mk ((focusedRule p j₀).weight (PadicBallNode.root p) j)
            ((focusedRule p j₀).weight_nonneg _ _) *
          padicIntHaarProb p (PadicBallNode.root p).toBall :=
        treeRedistribute_apply_child (focusedRule p j₀) (padicIntHaarProb p)
          (PadicBallNode.root_depth p) j
      rw [hchild_val, PadicBallNode.toBall_root, ProbabilityMeasure.coeFn_univ, mul_one]
      simp only [NNReal.coe_mk, focusedRule_weight]; split_ifs <;> norm_num
    simp_rw [hchild]; simp
  change (p : ℝ)⁻¹ < ballCollisionIndex p 1 μ₁
  rw [hrhs]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- **Negative benchmark against non-intrinsic functionals**: for every prime $p$, the
coordinate-biased functional $\mu \mapsto \mu(p\mathbb{Z}_p) - \mu(1 + p\mathbb{Z}_p)$ fails
`IsIntrinsicFunctional ℤ_[p]`, witnessed by the translation isometry `IsometryEquiv.addLeft 1`
and `Measure.dirac 0`. -/
theorem not_isIntrinsicFunctional_coordDiff (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : ¬IsIntrinsicFunctional ℤ_[p] (fun μ : ProbabilityMeasure ℤ_[p] ↦
      (μ (⟨1, 0⟩ : PadicBallNode p).toBall : ℝ) -
        (μ (⟨1, 1⟩ : PadicBallNode p).toBall : ℝ)) := by
  intro hI
  let B₀ : PadicBallNode p := ⟨1, 0⟩; let B₁ : PadicBallNode p := ⟨1, 1⟩
  let f : ℤ_[p] ≃ᵢ ℤ_[p] := IsometryEquiv.addLeft (1 : ℤ_[p])
  let μ : ProbabilityMeasure ℤ_[p] := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  have h01 : (0 : ZMod (p ^ 1)) ≠ (1 : ZMod (p ^ 1)) := fun heq ↦ by
    have hval := congrArg ZMod.val heq
    have hlt : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
    rw [ZMod.val_zero, ZMod.val_one] at hval; exact Nat.zero_ne_one hval
  have h0B₀ : (0 : ℤ_[p]) ∈ B₀.toBall := by rw [PadicBallNode.mem_toBall_iff]; exact map_zero _
  have h0nB₁ : (0 : ℤ_[p]) ∉ B₁.toBall := by
    rw [PadicBallNode.mem_toBall_iff]; dsimp only [B₁]; rw [map_zero]; exact h01
  have h1nB₀ : (1 : ℤ_[p]) ∉ B₀.toBall := by
    rw [PadicBallNode.mem_toBall_iff]; dsimp only [B₀]; rw [map_one]; exact h01.symm
  have h1B₁ : (1 : ℤ_[p]) ∈ B₁.toBall := by rw [PadicBallNode.mem_toBall_iff]; exact map_one _
  have hμB₀ : μ B₀.toBall = 1 := ENNReal.coe_injective <| by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_one]
    simp [μ, Measure.dirac_apply' _ B₀.toBall_measurableSet, h0B₀]
  have hμB₁ : μ B₁.toBall = 0 := (ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr <| by
    simp [μ, Measure.dirac_apply' _ B₁.toBall_measurableSet, h0nB₁]
  have hmap_dirac : (μ.map f : Measure ℤ_[p]) = Measure.dirac 1 := by
    rw [ProbabilityMeasure.toMeasure_map]
    change (Measure.dirac (0 : ℤ_[p])).map f = Measure.dirac 1
    rw [Measure.map_dirac' f.continuous.measurable 0]; simp [f]
  have hmapB₀ : (μ.map f) B₀.toBall = 0 :=
    (ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr <| by
      rw [hmap_dirac]; simp [Measure.dirac_apply' _ B₀.toBall_measurableSet, h1nB₀]
  have hmapB₁ : (μ.map f) B₁.toBall = 1 := ENNReal.coe_injective <| by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hmap_dirac, ENNReal.coe_one]
    simp [Measure.dirac_apply' _ B₁.toBall_measurableSet, h1B₁]
  have heq := (isIntrinsicFunctional_iff _).mp hI f μ
  rw [hmapB₀, hmapB₁, hμB₀, hμB₁] at heq; norm_num at heq

/-- Concrete Borel instantiation witness verifying joint non-vacuity of the $\mathbb{Z}_p$
intrinsic learning system, invariance of `uniformRule` on Haar measure, and strict learning under
`focusedRule` for every prime `p`. -/
example (p : ℕ) [hp : Fact p.Prime] :
    let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
    let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
    ∃ (sys : IntrinsicLearningSystem ℤ_[p] (ℕ × TreeTransitionRule p))
      (θ : ℕ → ℕ × TreeTransitionRule p) (I : ProbabilityMeasure ℤ_[p] → ℝ),
      IsIntrinsicFunctional ℤ_[p] I ∧
        sys.evolution (0, uniformRule p) sys.initialMeasure = sys.initialMeasure ∧
        LearnsRelativeTo sys θ I 0 := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  refine ⟨padicLearningSystem p (padicIntHaarProb p),
    fun _ ↦ (0, focusedRule p ⟨0, hp.out.pos⟩), ballCollisionIndex p 1,
    isIntrinsicFunctional_ballCollisionIndex p 1, ?_,
    learnsRelativeTo_padicLearningSystem_focused p⟩
  rw [padicLearningSystem_initialMeasure, padicLearningSystem_evolution]
  exact treeRedistribute_uniform_haar p 0

end ConcreteSystemAndLearning

end PadicLearning
