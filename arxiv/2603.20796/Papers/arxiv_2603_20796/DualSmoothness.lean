module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshmi Kanta Dey, Subhadip Pal, "On the
   geometry of $G$-norm", arXiv:2603.20796, https://arxiv.org/abs/2603.20796. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.SmoothPoint
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.RCLike.Extend
public import Papers.arxiv_2603_20796.Preliminaries

import PaperLib.MeasureTheory.Integral.GelfandIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Dual Structure and Smoothness of the $G$-Norm

This module formalizes Subsection 3.1 of Lakshmi Kanta Dey and Subhadip Pal,
*On the geometry of $G$-norm* (`arXiv:2603.20796`), under standard Lean axioms.

## Main declarations

* `rankOneDual`: the rank-one functional `ψ_{x, y^*} = y^* ⊗ x ∈ (X →L[𝕜] Y)^*`.
* `weakStarLimitSet`: the weak-$*$ limit set `C` of rank-one functionals along pairs with
  `‖G x_α‖ → 1`, its net characterization, weak-$*$ compactness, and supremum identity.
* `image_closedBall_dualToStrongDual_eq_closure_convexHull_weakStarLimitSet`,
  `weakDual_closedBall_eq_closure_convexHull_preimage_weakStarLimitSet`: dual unit ball
  representation `B_{(L(X,Y), ‖·‖_G)^*} = \overline{\mathrm{co}}^{w^*}(C)`.
* `finiteDimRankOneSet`, `weakStarLimitSet_eq_finiteDimRankOneSet`,
  `image_closedBall_dualToStrongDual_eq_convexHull_finiteDimRankOneSet`: the finite-dimensional
  simplification `B_{(L(X,Y), ‖·‖_G)^*} = \mathrm{co}(\widetilde{C})`.
* `IsAttainingNet`, `supportNetLimitSet`,
  `exists_mem_supportFunctionals_dualToStrongDual_eq_of_mem_supportNetLimitSet`,
  `IsSmoothPoint`, `isSmoothPoint_gNormSpace_iff`: attaining nets `A_G(T)`, support functionals
  from `A_G(T)`, smoothness, and the infinite-dimensional smoothness characterization.
* `exists_isSmoothPoint_gNormSpace_witness`: a concrete two-dimensional smooth-point witness.

## Source correspondence

* Subsection 3.1 (`arXiv:2603.20796`, Dual structure and smoothness of the $G$-norm):
  - `rankOneDual` (`ψ_{x, y^*}`, lines 546–549).
  - `weakStarLimitSet` (`C`) and Lemma 3.7:
    `sSup_netLimits_eq_sSup_weakStarLimitSet`, `sSup_weakStarLimitSet_eq_gNorm`.
  - Theorem 3.8:
    `image_closedBall_dualToStrongDual_eq_closure_convexHull_weakStarLimitSet`,
    `weakDual_closedBall_eq_closure_convexHull_preimage_weakStarLimitSet`.
  - Theorem 3.9: `finiteDimRankOneSet` (`\widetilde{C}`),
    `image_closedBall_dualToStrongDual_eq_convexHull_finiteDimRankOneSet`.
  - Lemma 3.10: `IsAttainingNet` (`\mathcal{A}_G(T)`), `supportNetLimitSet`,
    `exists_mem_supportFunctionals_dualToStrongDual_eq_of_mem_supportNetLimitSet`.
  - Theorem 3.11: `IsSmoothPoint`,
    `isSmoothPoint_gNormSpace_iff`, `isSmoothPoint_gNormSpace_iff_closure`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder Pointwise

universe u₁ u₂ u₃

namespace Papers.arxiv_2603_20796

/-! ### Rank-one functionals on operator spaces -/

section RankOneDual

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The rank-one functional `ψ_{x, y^*} = y^* ⊗ x ∈ (X →L[𝕜] Y)^*` defined by
`S ↦ y^* (S x)`. -/
def rankOneDual (x : X) (y' : StrongDual 𝕜 Y) : StrongDual 𝕜 (X →L[𝕜] Y) :=
  y'.comp (ContinuousLinearMap.apply 𝕜 Y x)

theorem rankOneDual_def (x : X) (y' : StrongDual 𝕜 Y) :
    rankOneDual x y' = y'.comp (ContinuousLinearMap.apply 𝕜 Y x) := rfl

@[simp, grind =]
theorem rankOneDual_apply (x : X) (y' : StrongDual 𝕜 Y) (S : X →L[𝕜] Y) :
    rankOneDual x y' S = y' (S x) := rfl

@[simp]
theorem rankOneDual_zero_left (y' : StrongDual 𝕜 Y) :
    rankOneDual (0 : X) y' = 0 := by ext S; simp

@[simp]
theorem rankOneDual_zero_right (x : X) :
    rankOneDual x (0 : StrongDual 𝕜 Y) = 0 := by ext S; simp

theorem rankOneDual_add_left (x₁ x₂ : X) (y' : StrongDual 𝕜 Y) :
    rankOneDual (x₁ + x₂) y' = rankOneDual x₁ y' + rankOneDual x₂ y' := by ext S; simp

theorem rankOneDual_add_right (x : X) (y'₁ y'₂ : StrongDual 𝕜 Y) :
    rankOneDual x (y'₁ + y'₂) = rankOneDual x y'₁ + rankOneDual x y'₂ := by ext S; simp

@[simp]
theorem rankOneDual_smul_left (c : 𝕜) (x : X) (y' : StrongDual 𝕜 Y) :
    rankOneDual (c • x) y' = c • rankOneDual x y' := by ext S; simp

@[simp]
theorem rankOneDual_smul_right (x : X) (c : 𝕜) (y' : StrongDual 𝕜 Y) :
    rankOneDual x (c • y') = c • rankOneDual x y' := by ext S; simp

@[simp]
theorem rankOneDual_neg_left (x : X) (y' : StrongDual 𝕜 Y) :
    rankOneDual (-x) y' = -rankOneDual x y' := by ext S; simp

@[simp]
theorem rankOneDual_neg_right (x : X) (y' : StrongDual 𝕜 Y) :
    rankOneDual x (-y') = -rankOneDual x y' := by ext S; simp

theorem norm_rankOneDual_le (x : X) (y' : StrongDual 𝕜 Y) :
    ‖rankOneDual x y'‖ ≤ ‖y'‖ * ‖x‖ :=
  (rankOneDual x y').opNorm_le_bound (mul_nonneg (norm_nonneg y') (norm_nonneg x)) fun S ↦ by
    calc ‖y' (S x)‖ ≤ ‖y'‖ * ‖S x‖ := y'.le_opNorm _
      _ ≤ ‖y'‖ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
      _ = ‖y'‖ * ‖x‖ * ‖S‖ := by ring

theorem norm_rankOneDual_le_one {x : X} {y' : StrongDual 𝕜 Y}
    (hx : ‖x‖ = 1) (hy' : ‖y'‖ = 1) : ‖rankOneDual x y'‖ ≤ 1 := by
  simpa [hx, hy'] using norm_rankOneDual_le x y'

theorem isBoundedBilinearMap_rankOneDual :
    IsBoundedBilinearMap 𝕜 (fun p : X × StrongDual 𝕜 Y ↦ rankOneDual p.1 p.2) where
  add_left := rankOneDual_add_left
  smul_left := rankOneDual_smul_left
  add_right := rankOneDual_add_right
  smul_right c x y' := rankOneDual_smul_right x c y'
  bound := ⟨1, zero_lt_one, fun x y' ↦ by
    simpa [one_mul, mul_comm] using norm_rankOneDual_le x y'⟩

theorem continuous_rankOneDual :
    Continuous (fun p : X × StrongDual 𝕜 Y ↦ rankOneDual p.1 p.2) :=
  isBoundedBilinearMap_rankOneDual.continuous

end RankOneDual

/-! ### Weak-$*$ limit set `C` and net-supremum identity -/

private def netIndexOf (𝕜 : Type u₁) (X : Type u₂) (Y : Type u₃) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ψ : StrongDual 𝕜 (X →L[𝕜] Y)) : Type (max u₁ u₂ u₃) :=
  {p : Set (WeakDual 𝕜 (X →L[𝕜] Y)) × ℝ // StrongDual.toWeakDual ψ ∈ p.1 ∧ IsOpen p.1 ∧ 0 < p.2}

private instance netIndexOf.instPreorder {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ψ : StrongDual 𝕜 (X →L[𝕜] Y)) : Preorder (netIndexOf 𝕜 X Y ψ) where
  le p₁ p₂ := p₂.1.1 ⊆ p₁.1.1 ∧ p₂.1.2 ≤ p₁.1.2
  le_refl _ := ⟨Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₂₃.2.trans h₁₂.2⟩

private instance netIndexOf.instIsDirectedOrder {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ψ : StrongDual 𝕜 (X →L[𝕜] Y)) : IsDirectedOrder (netIndexOf 𝕜 X Y ψ) where
  directed p₁ p₂ :=
    ⟨⟨(p₁.1.1 ∩ p₂.1.1, min p₁.1.2 p₂.1.2),
      ⟨⟨p₁.2.1, p₂.2.1⟩, p₁.2.2.1.inter p₂.2.2.1, lt_min p₁.2.2.2 p₂.2.2.2⟩⟩,
      ⟨inter_subset_left, min_le_left _ _⟩, ⟨inter_subset_right, min_le_right _ _⟩⟩

private instance netIndexOf.instNonempty {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ψ : StrongDual 𝕜 (X →L[𝕜] Y)) : Nonempty (netIndexOf 𝕜 X Y ψ) :=
  ⟨⟨(Set.univ, 1), mem_univ _, isOpen_univ, zero_lt_one⟩⟩

section WeakStarLimitSet

variable {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private abbrev rankOneApprox (G : X →L[𝕜] Y) (δ : ℝ) : Set (StrongDual 𝕜 (X →L[𝕜] Y)) :=
  {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
    ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ rankOneDual x y' = φ}

/-- The set `C ⊆ B_{(X →L[𝕜] Y)^*}` of weak-$*$ limits of rank-one functionals `ψ_{x_α, y_α^*}`
along nets `(x_α, y_α^*)` in `S_X × S_{Y^*}` satisfying `‖G x_α‖ → 1`. -/
def weakStarLimitSet (G : X →L[𝕜] Y) : Set (StrongDual 𝕜 (X →L[𝕜] Y)) :=
  {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∀ δ > 0,
    StrongDual.toWeakDual ψ ∈ closure (StrongDual.toWeakDual ''
      {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ rankOneDual x y' = φ})}

theorem weakStarLimitSet_def (G : X →L[𝕜] Y) :
    weakStarLimitSet G = {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∀ δ > 0,
      StrongDual.toWeakDual ψ ∈ closure (StrongDual.toWeakDual ''
        {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
          ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ rankOneDual x y' = φ})} := rfl

@[simp, grind =]
theorem mem_weakStarLimitSet_iff {G : X →L[𝕜] Y} {ψ : StrongDual 𝕜 (X →L[𝕜] Y)} :
    ψ ∈ weakStarLimitSet G ↔ ∀ δ > 0,
      StrongDual.toWeakDual ψ ∈ closure (StrongDual.toWeakDual ''
        {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
          ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ rankOneDual x y' = φ}) := Iff.rfl

private lemma rankOneApprox_image_subset_closedBall (G : X →L[𝕜] Y) (δ : ℝ) :
    StrongDual.toWeakDual '' rankOneApprox G δ ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (X →L[𝕜] Y)) 1 := by
  rintro _ ⟨_, ⟨x, y', hx, hy', -, rfl⟩, rfl⟩
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact norm_rankOneDual_le_one hx hy'

theorem weakStarLimitSet_subset_closedBall (G : X →L[𝕜] Y) :
    weakStarLimitSet G ⊆ Metric.closedBall (0 : StrongDual 𝕜 (X →L[𝕜] Y)) 1 := fun ψ hψ ↦ by
  have hcl : StrongDual.toWeakDual ψ ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (X →L[𝕜] Y)) 1 :=
    closure_minimal (rankOneApprox_image_subset_closedBall G 1)
      (WeakDual.isClosed_closedBall 0 1) (mem_weakStarLimitSet_iff.mp hψ 1 zero_lt_one)
  simpa using hcl

theorem isClosed_weakDual_weakStarLimitSet (G : X →L[𝕜] Y) :
    IsClosed (WeakDual.toStrongDual ⁻¹' weakStarLimitSet G) := by
  have heq : WeakDual.toStrongDual ⁻¹' weakStarLimitSet G =
      ⋂ δ ∈ Set.Ioi (0 : ℝ), closure (StrongDual.toWeakDual '' rankOneApprox G δ) := by
    ext ψ; simp [weakStarLimitSet, rankOneApprox]
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

theorem isCompact_weakDual_weakStarLimitSet (G : X →L[𝕜] Y) :
    IsCompact (WeakDual.toStrongDual ⁻¹' weakStarLimitSet G) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 (X →L[𝕜] Y)) 1).of_isClosed_subset
    (isClosed_weakDual_weakStarLimitSet G) (fun ψ hψ ↦ weakStarLimitSet_subset_closedBall G hψ)

theorem unitCircle_smul_mem_weakStarLimitSet (G : X →L[𝕜] Y) {ω : 𝕜}
    (hω : ω ∈ unitCircle 𝕜) {ψ : StrongDual 𝕜 (X →L[𝕜] Y)} (hψ : ψ ∈ weakStarLimitSet G) :
    ω • ψ ∈ weakStarLimitSet G := by
  rw [mem_unitCircle_iff] at hω
  have hω0 : ω ≠ 0 := fun h ↦ by simp [h] at hω
  let h : WeakDual 𝕜 (X →L[𝕜] Y) ≃ₜ WeakDual 𝕜 (X →L[𝕜] Y) :=
    { toFun := fun φ ↦ ω • φ
      invFun := fun φ ↦ ω⁻¹ • φ
      left_inv := fun φ ↦ by simp [smul_smul, hω0]
      right_inv := fun φ ↦ by simp [smul_smul, hω0]
      continuous_toFun := continuous_const_smul ω
      continuous_invFun := continuous_const_smul ω⁻¹ }
  rw [mem_weakStarLimitSet_iff]
  intro δ hδ
  have hmem := mem_weakStarLimitSet_iff.mp hψ δ hδ
  have himg : StrongDual.toWeakDual (ω • ψ) ∈
      h '' closure (StrongDual.toWeakDual '' rankOneApprox G δ) :=
    ⟨StrongDual.toWeakDual ψ, hmem, rfl⟩
  rw [h.image_closure] at himg
  refine closure_mono ?_ himg
  rintro _ ⟨_, ⟨_, ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩, rfl⟩
  refine ⟨rankOneDual x (ω • y'), ⟨x, ω • y', hx, ?_, hGx, rfl⟩, ?_⟩
  · simp [norm_smul, hω, hy']
  · simp [h, rankOneDual_smul_right, map_smul]

theorem neg_mem_weakStarLimitSet (G : X →L[𝕜] Y) {ψ : StrongDual 𝕜 (X →L[𝕜] Y)}
    (hψ : ψ ∈ weakStarLimitSet G) : -ψ ∈ weakStarLimitSet G := by
  simpa using unitCircle_smul_mem_weakStarLimitSet G (ω := (-1 : 𝕜)) (by simp) hψ

theorem weakStarLimitSet_nonempty {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    (weakStarLimitSet G).Nonempty := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hY : Nontrivial Y := nontrivial_codomain_of_norm_eq_one hG
  have hne : (⋂ δ ∈ Set.Ioi (0 : ℝ),
      closure (StrongDual.toWeakDual '' rankOneApprox G δ)).Nonempty :=
    nonempty_iInter_closure_of_antitone (S := fun δ ↦ StrongDual.toWeakDual '' rankOneApprox G δ)
      (fun δ₁ δ₂ _ hle _ hmem ↦ by
        rcases hmem with ⟨_, ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩
        exact ⟨rankOneDual x y', ⟨x, y', hx, hy',
          lt_of_le_of_lt (sub_le_sub_left hle _) hGx, rfl⟩, rfl⟩)
      (fun δ hδ ↦ by
        obtain ⟨x, hx, hGx⟩ := exists_norm_eq_one_norm_apply_gt hG hδ
        obtain ⟨y', hy', _⟩ := exists_dual_vector' 𝕜 (G x)
        exact ⟨StrongDual.toWeakDual (rankOneDual x y'),
          ⟨rankOneDual x y', ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩⟩)
      (fun δ _ ↦ (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 (X →L[𝕜] Y)) 1).of_isClosed_subset
        isClosed_closure (closure_minimal (rankOneApprox_image_subset_closedBall G δ)
          (WeakDual.isClosed_closedBall 0 1)))
  obtain ⟨ψ₀, hψ₀⟩ := hne
  exact ⟨WeakDual.toStrongDual ψ₀, fun δ hδ ↦ Set.mem_iInter₂.mp hψ₀ δ hδ⟩

theorem mem_weakStarLimitSet_of_tendsto_net {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {G : X →L[𝕜] Y} {x : ι → X} {y' : ι → StrongDual 𝕜 Y}
    (hx : ∀ α, ‖x α‖ = 1) (hy' : ∀ α, ‖y' α‖ = 1)
    (hG_tend : Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1))
    {ψ : StrongDual 𝕜 (X →L[𝕜] Y)}
    (hψ_tend : Tendsto (fun α ↦ StrongDual.toWeakDual (rankOneDual (x α) (y' α)))
      atTop (𝓝 (StrongDual.toWeakDual ψ))) :
    ψ ∈ weakStarLimitSet G := by
  intro δ hδ
  refine mem_closure_of_tendsto hψ_tend ?_
  filter_upwards [hG_tend.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))] with α hα
  exact ⟨rankOneDual (x α) (y' α), ⟨x α, y' α, hx α, hy' α, hα, rfl⟩, rfl⟩

theorem mem_weakStarLimitSet_iff_exists_net {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    {ψ : StrongDual 𝕜 (X →L[𝕜] Y)} :
    ψ ∈ weakStarLimitSet G ↔
      ‖ψ‖ ≤ 1 ∧ ∃ (ι : Type (max u₁ u₂ u₃)) (_ : Preorder ι) (_ : IsDirectedOrder ι)
        (_ : Nonempty ι) (x : ι → X) (y' : ι → StrongDual 𝕜 Y),
        (∀ α, ‖x α‖ = 1) ∧ (∀ α, ‖y' α‖ = 1) ∧
        Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1) ∧
        Tendsto (fun α ↦ StrongDual.toWeakDual (rankOneDual (x α) (y' α)))
          atTop (𝓝 (StrongDual.toWeakDual ψ)) := by
  constructor
  · intro hψ
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using
        weakStarLimitSet_subset_closedBall G hψ,
      netIndexOf 𝕜 X Y ψ, inferInstance, inferInstance, inferInstance, ?_⟩
    have hstep (α : netIndexOf 𝕜 X Y ψ) :
        ∃ (x : X) (y' : StrongDual 𝕜 Y), ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - α.1.2 < ‖G x‖ ∧
          StrongDual.toWeakDual (rankOneDual x y') ∈ α.1.1 := by
      have hcl := mem_weakStarLimitSet_iff.mp hψ α.1.2 α.2.2.2
      obtain ⟨_, hU, _, ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩ :=
        _root_.mem_closure_iff.mp hcl α.1.1 α.2.2.1 α.2.1
      exact ⟨x, y', hx, hy', hGx, hU⟩
    choose x y' hx hy' hGx hU using hstep
    refine ⟨x, y', hx, hy', ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let α₀ : netIndexOf 𝕜 X Y ψ := ⟨(Set.univ, ε), mem_univ _, isOpen_univ, hε⟩
      refine eventually_atTop.mpr ⟨α₀, fun α hα ↦ ?_⟩
      have hle1 : ‖G (x α)‖ ≤ 1 := (G.le_opNorm _).trans_eq (by rw [hG, hx α, mul_one])
      have hgt : 1 - ε < ‖G (x α)‖ := lt_of_le_of_lt (sub_le_sub_left hα.2 1) (hGx α)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
      linarith
    · rw [_root_.tendsto_nhds]
      intro V hV hψV
      let α₀ : netIndexOf 𝕜 X Y ψ := ⟨(V, 1), hψV, hV, zero_lt_one⟩
      exact eventually_atTop.mpr ⟨α₀, fun α hα ↦ hα.1 (hU α)⟩
  · rintro ⟨-, ι, _, _, _, x, y', hx, hy', hG_tend, hψ_tend⟩
    exact mem_weakStarLimitSet_of_tendsto_net hx hy' hG_tend hψ_tend

theorem exists_mem_weakStarLimitSet_apply_eq_of_net {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {G T : X →L[𝕜] Y} {x : ι → X} {y' : ι → StrongDual 𝕜 Y}
    (hx : ∀ α, ‖x α‖ = 1) (hy' : ∀ α, ‖y' α‖ = 1)
    (hG_tend : Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1))
    {z : 𝕜} (hz_tend : Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 z)) :
    ∃ ψ ∈ weakStarLimitSet G, ψ T = z := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let F : Filter (WeakDual 𝕜 (X →L[𝕜] Y)) :=
    Filter.map (fun α ↦ StrongDual.toWeakDual (rankOneDual (x α) (y' α))) atTop
  have hF_le : F ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Eventually.of_forall fun α ↦ ?_
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact norm_rankOneDual_le_one (hx α) (hy' α)
  obtain ⟨ψ₀, -, hclust⟩ := (WeakDual.isCompact_closedBall 0 1).exists_clusterPt hF_le
  refine ⟨WeakDual.toStrongDual ψ₀, ?_, ?_⟩
  · intro δ hδ
    have hF_sub : F ≤ 𝓟 (StrongDual.toWeakDual '' rankOneApprox G δ) := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [hG_tend.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))] with α hα
      exact ⟨rankOneDual (x α) (y' α), ⟨x α, y' α, hx α, hy' α, hα, rfl⟩, rfl⟩
    exact mem_closure_iff_clusterPt.mpr (hclust.mono hF_sub)
  · have hclust_eval : ClusterPt (ψ₀ T)
        (Filter.map (fun φ : WeakDual 𝕜 (X →L[𝕜] Y) ↦ φ T) F) :=
      hclust.map (WeakDual.eval_continuous T).continuousAt tendsto_map
    have hmap : Filter.map (fun φ : WeakDual 𝕜 (X →L[𝕜] Y) ↦ φ T) F =
        Filter.map (fun α ↦ y' α (T (x α))) atTop := by
      rw [Filter.map_map]; rfl
    rw [hmap] at hclust_eval
    exact eq_of_nhds_neBot (hclust_eval.mono hz_tend).neBot

theorem norm_le_sSup_weakStarLimitSet_of_net {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {G T : X →L[𝕜] Y} {x : ι → X} {y' : ι → StrongDual 𝕜 Y}
    (hx : ∀ α, ‖x α‖ = 1) (hy' : ∀ α, ‖y' α‖ = 1)
    (hG_tend : Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1))
    {z : 𝕜} (hz_tend : Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 z)) :
    ‖z‖ ≤ sSup ((fun ψ : StrongDual 𝕜 (X →L[𝕜] Y) ↦ ‖ψ T‖) '' weakStarLimitSet G) := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_mem_weakStarLimitSet_apply_eq_of_net hx hy' hG_tend hz_tend
  refine le_csSup ⟨‖T‖, ?_⟩ ⟨ψ, hψ, rfl⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hnorm : ‖φ‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using weakStarLimitSet_subset_closedBall G hφ
  exact (φ.le_opNorm T).trans (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg T))

theorem image_eval_weakStarLimitSet_eq_netLimits {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    (T : X →L[𝕜] Y) :
    (fun ψ : StrongDual 𝕜 (X →L[𝕜] Y) ↦ ψ T) '' weakStarLimitSet G =
      {z : 𝕜 | ∃ (ι : Type (max u₁ u₂ u₃)) (_ : Preorder ι) (_ : IsDirectedOrder ι)
        (_ : Nonempty ι) (x : ι → X) (y' : ι → StrongDual 𝕜 Y),
        (∀ α, ‖x α‖ = 1) ∧ (∀ α, ‖y' α‖ = 1) ∧
        Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1) ∧
        Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 z)} := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨-, ι, _, _, _, x, y', hx, hy', hG_tend, hψ_tend⟩ :=
      (mem_weakStarLimitSet_iff_exists_net hG).mp hψ
    refine ⟨ι, inferInstance, inferInstance, inferInstance, x, y', hx, hy', hG_tend, ?_⟩
    exact ((WeakDual.eval_continuous T).tendsto (StrongDual.toWeakDual ψ)).comp hψ_tend
  · rintro ⟨ι, _, _, _, x, y', hx, hy', hG_tend, hz_tend⟩
    exact exists_mem_weakStarLimitSet_apply_eq_of_net hx hy' hG_tend hz_tend

/-- Net-limit characterization of the supremum over `weakStarLimitSet G`. -/
theorem sSup_netLimits_eq_sSup_weakStarLimitSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    (T : X →L[𝕜] Y) :
    sSup ((fun z : 𝕜 ↦ ‖z‖) '' {z : 𝕜 | ∃ (ι : Type (max u₁ u₂ u₃)) (_ : Preorder ι)
        (_ : IsDirectedOrder ι) (_ : Nonempty ι) (x : ι → X) (y' : ι → StrongDual 𝕜 Y),
        (∀ α, ‖x α‖ = 1) ∧ (∀ α, ‖y' α‖ = 1) ∧
        Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1) ∧
        Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 z)}) =
      sSup ((fun ψ : StrongDual 𝕜 (X →L[𝕜] Y) ↦ ‖ψ T‖) '' weakStarLimitSet G) := by
  rw [← image_eval_weakStarLimitSet_eq_netLimits hG T, Set.image_image]

theorem image_eval_weakStarLimitSet_eq_gSpectrumSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    (T : X →L[𝕜] Y) :
    (fun ψ : StrongDual 𝕜 (X →L[𝕜] Y) ↦ ψ T) '' weakStarLimitSet G = gSpectrumSet G T := by
  ext z
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    rw [mem_gSpectrumSet_iff]
    intro δ hδ
    have hcont : Continuous (fun φ : WeakDual 𝕜 (X →L[𝕜] Y) ↦ φ T) := WeakDual.eval_continuous T
    have him := image_closure_subset_closure_image hcont
      (Set.mem_image_of_mem (fun φ : WeakDual 𝕜 (X →L[𝕜] Y) ↦ φ T)
        (mem_weakStarLimitSet_iff.mp hψ δ hδ))
    refine closure_mono ?_ him
    rintro _ ⟨_, ⟨_, ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, y', hx, hy', hGx, rfl⟩
  · intro hz
    rw [gSpectrumSet_eq_seqLimits hG T] at hz
    obtain ⟨x, y', hx, hy', hG_tend, hz_tend⟩ := hz
    exact exists_mem_weakStarLimitSet_apply_eq_of_net hx hy' hG_tend hz_tend

theorem isGreatest_norm_weakStarLimitSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    IsGreatest ((fun ψ : StrongDual 𝕜 (X →L[𝕜] Y) ↦ ‖ψ T‖) '' weakStarLimitSet G)
      (gNorm G T) := by
  have heq : (fun ψ : StrongDual 𝕜 (X →L[𝕜] Y) ↦ ‖ψ T‖) '' weakStarLimitSet G =
      (fun z : 𝕜 ↦ ‖z‖) '' gSpectrumSet G T := by
    rw [← image_eval_weakStarLimitSet_eq_gSpectrumSet hG T, Set.image_image]
  rw [heq]
  exact isGreatest_norm_gSpectrumSet hG T

/-- Supremum identity `sSup_{ψ ∈ C} ‖ψ T‖ = ‖T‖_G` for `‖G‖ = 1`. -/
theorem sSup_weakStarLimitSet_eq_gNorm {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    sSup ((fun ψ : StrongDual 𝕜 (X →L[𝕜] Y) ↦ ‖ψ T‖) '' weakStarLimitSet G) = gNorm G T :=
  (isGreatest_norm_weakStarLimitSet hG T).csSup_eq

end WeakStarLimitSet

/-! ### Dual unit ball representations (infinite- and finite-dimensional) -/

section DualUnitBall

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Every functional in `weakStarLimitSet G` lies in the unit ball of `(L(X, Y), ‖·‖_G)^*`. -/
theorem weakStarLimitSet_subset_image_closedBall_dualToStrongDual (G : X →L[𝕜] Y) :
    weakStarLimitSet G ⊆
      GNormSpace.dualToStrongDual G Y ''
        Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Y)) 1 := by
  intro ψ hψ
  rw [Set.mem_image, GNormSpace.mem_image_closedBall_dualToStrongDual_iff]
  intro T
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  let s : ℝ := sSup {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)}
  have hle : StrongDual.toWeakDual '' rankOneApprox G δ ⊆
      {φ : WeakDual 𝕜 (X →L[𝕜] Y) | ‖φ T‖ ≤ s} := by
    rintro _ ⟨_, ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩
    change ‖y' (T x)‖ ≤ s
    have hbdd : BddAbove {‖T w‖ | (w : X) (_ : ‖w‖ = 1) (_ : 1 - δ < ‖G w‖)} :=
      ⟨‖T‖, by rintro _ ⟨w, hw, -, rfl⟩; exact (T.le_opNorm w).trans_eq (by rw [hw, mul_one])⟩
    calc ‖y' (T x)‖ ≤ ‖y'‖ * ‖T x‖ := y'.le_opNorm _
      _ = ‖T x‖ := by rw [hy', one_mul]
      _ ≤ s := le_csSup hbdd ⟨x, hx, hGx, rfl⟩
  have hclosed : IsClosed {φ : WeakDual 𝕜 (X →L[𝕜] Y) | ‖φ T‖ ≤ s} :=
    isClosed_le (WeakDual.eval_continuous T).norm continuous_const
  exact closure_minimal hle hclosed (mem_weakStarLimitSet_iff.mp hψ δ hδ)

/-- Dual unit ball representation:
`B_{(L(X, Y), ‖·‖_G)^*} = \overline{\mathrm{co}}^{w^*}(C)` embedded in `WeakDual 𝕜 (X →L[𝕜] Y)`. -/
theorem image_closedBall_dualToStrongDual_eq_closure_convexHull_weakStarLimitSet
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    StrongDual.toWeakDual '' (GNormSpace.dualToStrongDual G Y ''
        Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Y)) 1) =
      closure (convexHull ℝ (StrongDual.toWeakDual '' weakStarLimitSet G)) := by
  let B := topDualPairing 𝕜 (X →L[𝕜] Y)
  have hs_ne : (weakStarLimitSet G).Nonempty := weakStarLimitSet_nonempty hG
  have hs_circ : ∀ ω ∈ unitCircle 𝕜, ∀ ψ ∈ weakStarLimitSet G, ω • ψ ∈ weakStarLimitSet G :=
    fun ω hω _ hψ ↦ unitCircle_smul_mem_weakStarLimitSet G hω hψ
  have hb := bipolar_eq_closure_convexHull_weakBilin_of_unitCircle_smul_nonempty B hs_ne hs_circ
  have hpol1 : B.polar (weakStarLimitSet G) = {T : X →L[𝕜] Y | gNorm G T ≤ 1} := by
    ext T
    rw [LinearMap.polar_mem_iff, Set.mem_ofPred_eq]
    constructor
    · intro hT
      rw [← sSup_weakStarLimitSet_eq_gNorm hG T]
      refine csSup_le (hs_ne.image _) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      exact hT ψ hψ
    · intro hT ψ hψ
      have hle : ‖ψ T‖ ≤ gNorm G T :=
        (isGreatest_norm_weakStarLimitSet hG T).2 ⟨ψ, hψ, rfl⟩
      exact hle.trans hT
  have hpol2 : B.flip.polar (B.polar (weakStarLimitSet G)) =
      GNormSpace.dualToStrongDual G Y ''
        Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Y)) 1 := by
    rw [hpol1, GNormSpace.image_closedBall_dualToStrongDual_eq_polar (𝕜 := 𝕜) G Y]
    rfl
  rw [hpol2] at hb
  exact hb

/-- Intrinsic dual unit ball representation directly inside `WeakDual 𝕜 (GNormSpace G Y)`. -/
theorem weakDual_closedBall_eq_closure_convexHull_preimage_weakStarLimitSet
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Y)) 1 =
      closure (convexHull ℝ (WeakDual.toStrongDual ⁻¹'
        {φ : StrongDual 𝕜 (GNormSpace G Y) |
          GNormSpace.dualToStrongDual G Y φ ∈ weakStarLimitSet G})) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let K : Set (WeakDual 𝕜 (GNormSpace G Y)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Y)) 1
  let C_G : Set (WeakDual 𝕜 (GNormSpace G Y)) :=
    WeakDual.toStrongDual ⁻¹'
      {φ : StrongDual 𝕜 (GNormSpace G Y) |
        GNormSpace.dualToStrongDual G Y φ ∈ weakStarLimitSet G}
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall 0 1
  have hK_conv : Convex ℝ K := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ by
    have heq : (a • φ₁ + b • φ₂).toStrongDual = a • φ₁.toStrongDual + b • φ₂.toStrongDual := by
      ext y; simp [RCLike.real_smul_eq_coe_mul]
    rw [Set.mem_preimage, heq]
    exact (convex_closedBall (0 : StrongDual 𝕜 (GNormSpace G Y)) 1) hφ₁ hφ₂ ha hb hab
  have hK_closed : IsClosed K := WeakDual.isClosed_closedBall 0 1
  have hCG_sub : C_G ⊆ K := fun φ hφ ↦ by
    obtain ⟨ψ, hψ, hψ_eq⟩ := weakStarLimitSet_subset_image_closedBall_dualToStrongDual G hφ
    have heq : φ.toStrongDual = ψ := GNormSpace.dualToStrongDual_injective G Y hψ_eq.symm
    simpa [K, heq] using hψ
  refine Subset.antisymm ?_ (closure_minimal (convexHull_min hCG_sub hK_conv) hK_closed)
  let L : WeakDual 𝕜 (GNormSpace G Y) →L[ℝ] WeakDual 𝕜 (X →L[𝕜] Y) :=
    { toFun := fun φ ↦ StrongDual.toWeakDual (GNormSpace.dualToStrongDual G Y φ.toStrongDual)
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
      map_smul' := fun c φ ↦ DFunLike.ext _ _ fun T ↦ by
        change (c • φ) (GNormSpace.ofCLM (G := G) T) =
          (c • StrongDual.toWeakDual (GNormSpace.dualToStrongDual G Y φ.toStrongDual)) T
        rw [WeakDual.real_smul_apply, WeakDual.real_smul_apply]
        rfl
      cont := WeakDual.continuous_of_continuous_eval fun T ↦ by
        simpa using WeakDual.eval_continuous (GNormSpace.ofCLM (G := G) T) }
  have hL_inj : Function.Injective L := fun φ₁ φ₂ h ↦ by
    have h' : GNormSpace.dualToStrongDual G Y φ₁.toStrongDual =
        GNormSpace.dualToStrongDual G Y φ₂.toStrongDual :=
      StrongDual.toWeakDual.injective h
    exact WeakDual.toStrongDual.injective (GNormSpace.dualToStrongDual_injective G Y h')
  let H : Set (WeakDual 𝕜 (GNormSpace G Y)) := closure (convexHull ℝ C_G)
  have hH_sub_K : H ⊆ K := closure_minimal (convexHull_min hCG_sub hK_conv) hK_closed
  have hH_cpt : IsCompact H := hK_cpt.of_isClosed_subset isClosed_closure hH_sub_K
  have hLH_closed : IsClosed (L '' H) := (hH_cpt.image L.continuous).isClosed
  have hLH_conv : Convex ℝ (L '' H) := (convex_convexHull ℝ C_G).closure.linear_image L.toLinearMap
  have hLCG : L '' C_G = StrongDual.toWeakDual '' weakStarLimitSet G := by
    ext ψ
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨GNormSpace.dualToStrongDual G Y φ.toStrongDual, hφ, rfl⟩
    · rintro ⟨ψ', hψ', rfl⟩
      obtain ⟨φ, _, hφ_eq⟩ := weakStarLimitSet_subset_image_closedBall_dualToStrongDual G hψ'
      refine ⟨StrongDual.toWeakDual φ, ?_, ?_⟩
      · simpa [C_G, hφ_eq] using hψ'
      · simp [L, hφ_eq]
  have hsub_LH : closure (convexHull ℝ (StrongDual.toWeakDual '' weakStarLimitSet G)) ⊆ L '' H := by
    rw [← hLCG]
    exact closure_minimal
      (convexHull_min (Set.image_mono ((subset_convexHull ℝ C_G).trans subset_closure)) hLH_conv)
      hLH_closed
  rw [← image_closedBall_dualToStrongDual_eq_closure_convexHull_weakStarLimitSet hG] at hsub_LH
  intro φ hφ
  have hLφ : L φ ∈ L '' H := by
    refine hsub_LH ?_
    refine ⟨GNormSpace.dualToStrongDual G Y φ.toStrongDual, ⟨φ.toStrongDual, hφ, rfl⟩, rfl⟩
  obtain ⟨φ', hφ', hφ_eq⟩ := hLφ
  exact hL_inj hφ_eq ▸ hφ'

/-- The finite-dimensional rank-one set
`\widetilde{C} = {ψ_{x, y^*} | ‖x‖ = 1, ‖y^*‖ = 1, ‖G x‖ = 1}`. -/
def finiteDimRankOneSet (G : X →L[𝕜] Y) : Set (StrongDual 𝕜 (X →L[𝕜] Y)) :=
  {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
    ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ ‖G x‖ = 1 ∧ rankOneDual x y' = ψ}

theorem finiteDimRankOneSet_def (G : X →L[𝕜] Y) :
    finiteDimRankOneSet G = {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ ‖G x‖ = 1 ∧ rankOneDual x y' = ψ} := rfl

@[simp, grind =]
theorem mem_finiteDimRankOneSet_iff {G : X →L[𝕜] Y} {ψ : StrongDual 𝕜 (X →L[𝕜] Y)} :
    ψ ∈ finiteDimRankOneSet G ↔ ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ ‖G x‖ = 1 ∧ rankOneDual x y' = ψ := Iff.rfl

theorem finiteDimRankOneSet_subset_closedBall (G : X →L[𝕜] Y) :
    finiteDimRankOneSet G ⊆ Metric.closedBall (0 : StrongDual 𝕜 (X →L[𝕜] Y)) 1 := by
  rintro _ ⟨x, y', hx, hy', -, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_rankOneDual_le_one hx hy'

theorem finiteDimRankOneSet_subset_weakStarLimitSet (G : X →L[𝕜] Y) :
    finiteDimRankOneSet G ⊆ weakStarLimitSet G := by
  rintro _ ⟨x, y', hx, hy', hGx, rfl⟩ δ hδ
  exact subset_closure ⟨rankOneDual x y', ⟨x, y', hx, hy', by linarith, rfl⟩, rfl⟩

theorem isCompact_finiteDimRankOneSet [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y]
    (G : X →L[𝕜] Y) : IsCompact (finiteDimRankOneSet G) := by
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 Y) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace (StrongDual 𝕜 Y) := FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 Y)
  let K : Set (X × StrongDual 𝕜 Y) :=
    (Metric.sphere (0 : X) 1 ×ˢ Metric.sphere (0 : StrongDual 𝕜 Y) 1) ∩
      {p : X × StrongDual 𝕜 Y | ‖G p.1‖ = 1}
  have hK : IsCompact K :=
    ((isCompact_sphere (0 : X) 1).prod (isCompact_sphere (0 : StrongDual 𝕜 Y) 1)).inter_right
      (isClosed_eq (G.continuous.norm.comp continuous_fst) continuous_const)
  have heq : finiteDimRankOneSet G = (fun p : X × StrongDual 𝕜 Y ↦ rankOneDual p.1 p.2) '' K := by
    ext ψ
    simp only [mem_finiteDimRankOneSet_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
      Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq, K, Prod.exists]
    exact ⟨by rintro ⟨x, y', hx, hy', hGx, rfl⟩; exact ⟨x, y', ⟨⟨hx, hy'⟩, hGx⟩, rfl⟩,
      by rintro ⟨x, y', ⟨⟨hx, hy'⟩, hGx⟩, rfl⟩; exact ⟨x, y', hx, hy', hGx, rfl⟩⟩
  rw [heq]
  exact hK.image continuous_rankOneDual

/-- In finite dimensions, `weakStarLimitSet G` coincides with `finiteDimRankOneSet G` for
`‖G‖ = 1`. -/
theorem weakStarLimitSet_eq_finiteDimRankOneSet [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    weakStarLimitSet G = finiteDimRankOneSet G := by
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 Y) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace (StrongDual 𝕜 Y) := FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 Y)
  refine Subset.antisymm (fun ψ hψ ↦ ?_) (finiteDimRankOneSet_subset_weakStarLimitSet G)
  have hstep (n : ℕ) : ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - 1 / ((n : ℝ) + 1) ≤ ‖G x‖ ∧ rankOneDual x y' = ψ := by
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let K_n : Set (X × StrongDual 𝕜 Y) :=
      (Metric.sphere (0 : X) 1 ×ˢ Metric.sphere (0 : StrongDual 𝕜 Y) 1) ∩
        {p : X × StrongDual 𝕜 Y | 1 - δ ≤ ‖G p.1‖}
    have hK_n : IsCompact K_n :=
      ((isCompact_sphere (0 : X) 1).prod
        (isCompact_sphere (0 : StrongDual 𝕜 Y) 1)).inter_right
        (isClosed_le continuous_const (G.continuous.norm.comp continuous_fst))
    let f : X × StrongDual 𝕜 Y → WeakDual 𝕜 (X →L[𝕜] Y) :=
      fun p ↦ StrongDual.toWeakDual (rankOneDual p.1 p.2)
    have hf : Continuous f := NormedSpace.Dual.toWeakDual_continuous.comp continuous_rankOneDual
    have hsub : StrongDual.toWeakDual '' rankOneApprox G δ ⊆ f '' K_n := by
      rintro _ ⟨_, ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩
      exact ⟨(x, y'), ⟨⟨by simpa using hx, by simpa using hy'⟩, hGx.le⟩, rfl⟩
    have hmem : StrongDual.toWeakDual ψ ∈ f '' K_n :=
      closure_minimal hsub (hK_n.image hf).isClosed (mem_weakStarLimitSet_iff.mp hψ δ hδ)
    obtain ⟨⟨x, y'⟩, ⟨⟨hx, hy'⟩, hGx⟩, hxy⟩ := hmem
    exact ⟨x, y', by simpa using hx, by simpa using hy', hGx,
      StrongDual.toWeakDual.injective hxy⟩
  choose x y' hx hy' hGx hxy using hstep
  have hcpt : IsCompact (Metric.sphere (0 : X) 1 ×ˢ Metric.sphere (0 : StrongDual 𝕜 Y) 1) :=
    (isCompact_sphere (0 : X) 1).prod (isCompact_sphere (0 : StrongDual 𝕜 Y) 1)
  obtain ⟨⟨x₀, y'₀⟩, hx₀y₀, φ, hφ_mono, hφ_tend⟩ := hcpt.tendsto_subseq
    (x := fun n ↦ (x n, y' n)) (fun n ↦ ⟨by simpa using hx n, by simpa using hy' n⟩)
  have hx₀ : ‖x₀‖ = 1 := by simpa using hx₀y₀.1
  have hy'₀ : ‖y'₀‖ = 1 := by simpa using hx₀y₀.2
  have hGx₀ : ‖G x₀‖ = 1 := by
    refine le_antisymm ((G.le_opNorm x₀).trans_eq (by rw [hG, hx₀, mul_one])) ?_
    have ht1 : Tendsto (fun k ↦ (1 : ℝ) - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    have ht2 : Tendsto (fun k ↦ ‖G (x (φ k))‖) atTop (𝓝 ‖G x₀‖) :=
      ((G.continuous.norm.comp continuous_fst).tendsto (x₀, y'₀)).comp hφ_tend
    exact tendsto_le_of_eventuallyLE ht1 ht2 (Eventually.of_forall fun k ↦ hGx (φ k))
  have hψ_eq : rankOneDual x₀ y'₀ = ψ := by
    have ht : Tendsto (fun k ↦ rankOneDual (x (φ k)) (y' (φ k))) atTop (𝓝 (rankOneDual x₀ y'₀)) :=
      (continuous_rankOneDual.tendsto (x₀, y'₀)).comp hφ_tend
    have ht' : Tendsto (fun k ↦ rankOneDual (x (φ k)) (y' (φ k))) atTop (𝓝 ψ) := by
      simp_rw [hxy]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht'
  exact ⟨x₀, y'₀, hx₀, hy'₀, hGx₀, hψ_eq⟩

/-- Finite-dimensional dual unit ball representation:
`B_{(L(X, Y), ‖·‖_G)^*} = \mathrm{co}(\widetilde{C})`. -/
theorem image_closedBall_dualToStrongDual_eq_convexHull_finiteDimRankOneSet
    [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    GNormSpace.dualToStrongDual G Y '' Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Y)) 1 =
      convexHull ℝ (finiteDimRankOneSet G) := by
  have : NormedSpace ℝ (StrongDual 𝕜 (X →L[𝕜] Y)) :=
    .restrictScalars ℝ 𝕜 (StrongDual 𝕜 (X →L[𝕜] Y))
  have : ContinuousSMul ℝ (StrongDual 𝕜 (X →L[𝕜] Y)) := IsScalarTower.continuousSMul 𝕜
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 (X →L[𝕜] Y)) := ContinuousLinearMap.finiteDimensional
  have : FiniteDimensional ℝ (StrongDual 𝕜 (X →L[𝕜] Y)) :=
    FiniteDimensional.trans ℝ 𝕜 (StrongDual 𝕜 (X →L[𝕜] Y))
  have hcpt : IsCompact (convexHull ℝ (finiteDimRankOneSet G)) :=
    (isCompact_finiteDimRankOneSet G).convexHull
  have hclosed : IsClosed (StrongDual.toWeakDual '' convexHull ℝ (finiteDimRankOneSet G)) :=
    (hcpt.image NormedSpace.Dual.toWeakDual_continuous).isClosed
  have him : StrongDual.toWeakDual '' convexHull ℝ (finiteDimRankOneSet G) =
      convexHull ℝ (StrongDual.toWeakDual '' finiteDimRankOneSet G) :=
    (StrongDual.toWeakDual.restrictScalars ℝ).toLinearMap.image_convexHull _
  have hcl_eq : closure (convexHull ℝ (StrongDual.toWeakDual '' finiteDimRankOneSet G)) =
      StrongDual.toWeakDual '' convexHull ℝ (finiteDimRankOneSet G) := by
    rw [← him, hclosed.closure_eq]
  have hmain := image_closedBall_dualToStrongDual_eq_closure_convexHull_weakStarLimitSet hG
  rw [weakStarLimitSet_eq_finiteDimRankOneSet hG, hcl_eq] at hmain
  exact Set.image_injective.mpr StrongDual.toWeakDual.injective hmain

end DualUnitBall

/-! ### Smooth points of unit balls -/

section SmoothPoint

/-- A unit vector `x : E` (`‖x‖ = 1`) is a smooth point if it has a unique support functional
in `StrongDual 𝕜 E`, reusing canonical `BishopPhelpsBollobas.IsSmoothPoint`. -/
abbrev IsSmoothPoint (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : E) : Prop :=
  PaperLib.BishopPhelpsBollobas.IsSmoothPoint 𝕜 E x

theorem isSmoothPoint_def (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : E) :
    IsSmoothPoint 𝕜 x = (‖x‖ = 1 ∧ ∃! φ : StrongDual 𝕜 E, φ ∈ supportFunctionals 𝕜 x) :=
  propext (and_congr_left fun _ ↦ mem_sphere_zero_iff_norm)

@[grind =]
theorem isSmoothPoint_iff {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {x : E} :
    IsSmoothPoint 𝕜 x ↔ ‖x‖ = 1 ∧ ∃! φ : StrongDual 𝕜 E, φ ∈ supportFunctionals 𝕜 x :=
  and_congr_left fun _ ↦ mem_sphere_zero_iff_norm

theorem isSmoothPoint_iff_subsingleton {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {x : E} :
    IsSmoothPoint 𝕜 x ↔ ‖x‖ = 1 ∧ (supportFunctionals 𝕜 x).Subsingleton := by
  rw [isSmoothPoint_iff]
  refine and_congr_right fun hx ↦ ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, huniq⟩ φ₁ hφ₁ φ₂ hφ₂
    exact (huniq φ₁ hφ₁).trans (huniq φ₂ hφ₂).symm
  · intro hsub
    obtain ⟨φ, hφ⟩ :=
      supportFunctionals_nonempty_of_norm_ne_zero 𝕜 (x := x) (by rw [hx]; exact one_ne_zero)
    exact ⟨φ, hφ, fun φ' hφ' ↦ hsub hφ' hφ⟩

private lemma eq_ofReal_of_norm_le_of_re_eq {𝕜' : Type*} [RCLike 𝕜'] {r : ℝ} (hr : 0 ≤ r)
    {z : 𝕜'} (hz : ‖z‖ ≤ r) (hre : RCLike.re z = r) : z = (r : 𝕜') := by
  have him_sq : RCLike.im z ^ 2 ≤ 0 := by
    have h1 : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
    have h2 := RCLike.norm_sq_eq_def (z := z)
    nlinarith
  have him : RCLike.im z = 0 := by nlinarith [sq_nonneg (RCLike.im z)]
  calc z = (RCLike.re z : 𝕜') + (RCLike.im z : 𝕜') * RCLike.I := (RCLike.re_add_im z).symm
    _ = (r : 𝕜') := by simp [hre, him]

theorem mem_supportFunctionals_extendRCLike_iff {𝕜' E : Type*} [RCLike 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜' E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜' E]
    {x : E} (fr : StrongDual ℝ E) :
    StrongDual.extendRCLike (𝕜 := 𝕜') fr ∈ supportFunctionals 𝕜' x ↔
      fr ∈ supportFunctionals ℝ x := by
  simp only [mem_supportFunctionals_iff, StrongDual.norm_extendRCLike, RCLike.ofReal_real_eq_id,
    id_eq]
  refine and_congr_right fun hfr ↦ ⟨fun hfc ↦ ?_, fun hfx ↦ ?_⟩
  · simpa [StrongDual.re_extendRCLike_apply] using congrArg RCLike.re hfc
  · have hnorm : ‖(StrongDual.extendRCLike (𝕜 := 𝕜') fr) x‖ ≤ ‖x‖ := by
      calc ‖(StrongDual.extendRCLike (𝕜 := 𝕜') fr) x‖
          ≤ ‖StrongDual.extendRCLike (𝕜 := 𝕜') fr‖ * ‖x‖ :=
            (StrongDual.extendRCLike (𝕜 := 𝕜') fr).le_opNorm x
        _ = ‖x‖ := by rw [StrongDual.norm_extendRCLike, hfr, one_mul]
    exact eq_ofReal_of_norm_le_of_re_eq (norm_nonneg x) hnorm (by simp [hfx])

/-- A point `x : E` is smooth over `𝕜'` (`ℝ` or `ℂ`) if and only if it is smooth over `ℝ`. -/
theorem isSmoothPoint_iff_real {𝕜' E : Type*} [RCLike 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜' E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜' E]
    {x : E} :
    IsSmoothPoint 𝕜' x ↔ IsSmoothPoint ℝ x := by
  simp only [isSmoothPoint_iff_subsingleton]
  refine and_congr_right fun _ ↦ ⟨fun hsub fr₁ hfr₁ fr₂ hfr₂ ↦ ?_, fun hsub fc₁ hfc₁ fc₂ hfc₂ ↦ ?_⟩
  · have heq := hsub ((mem_supportFunctionals_extendRCLike_iff (𝕜' := 𝕜') fr₁).mpr hfr₁)
      ((mem_supportFunctionals_extendRCLike_iff (𝕜' := 𝕜') fr₂).mpr hfr₂)
    exact StrongDual.extendRCLikeₗᵢ.injective heq
  · obtain ⟨fr₁, rfl⟩ := (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜')).surjective fc₁
    obtain ⟨fr₂, rfl⟩ := (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜')).surjective fc₂
    exact congrArg StrongDual.extendRCLike
      (hsub ((mem_supportFunctionals_extendRCLike_iff (𝕜' := 𝕜') fr₁).mp hfc₁)
        ((mem_supportFunctionals_extendRCLike_iff (𝕜' := 𝕜') fr₂).mp hfc₂))

/-- A point `x : E` in a normed space over `𝕜'` (`ℝ` or `ℂ`) is a smooth point in the sense
of `IsSmoothPoint` if and only if it belongs to `NormedSpace.smoothPoints E`. -/
theorem isSmoothPoint_iff_mem_smoothPoints {𝕜' E : Type*} [RCLike 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜' E] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜' E] {x : E} :
    IsSmoothPoint 𝕜' x ↔ x ∈ NormedSpace.smoothPoints E := by
  rw [isSmoothPoint_iff_real, isSmoothPoint_iff,
    NormedSpace.mem_smoothPoints_iff_existsUnique_dual]
  refine and_congr_right fun hx ↦ existsUnique_congr fun f ↦ ?_
  rw [mem_supportFunctionals_iff, hx, RCLike.ofReal_real_eq_id, id_eq]

/-- Gâteaux differentiability characterization of `IsSmoothPoint` via
`NormedSpace.smoothPoints`. -/
theorem isSmoothPoint_iff_exists_hasDerivAt {𝕜' E : Type*} [RCLike 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜' E] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜' E] {x : E} :
    IsSmoothPoint 𝕜' x ↔
      ‖x‖ = 1 ∧ ∃ g : StrongDual ℝ E, ∀ y : E,
        HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (g y) 0 := by
  rw [isSmoothPoint_iff_mem_smoothPoints, NormedSpace.mem_smoothPoints_iff_exists_hasDerivAt]

end SmoothPoint

/-! ### Attaining nets, support functionals, and smoothness characterization -/

section SmoothnessCharacterization

variable {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Predicate expressing that a net `(x_α, y_α^*)` belongs to `A_G(T)`, i.e., `‖x_α‖ = 1`,
`‖y_α^*‖ = 1`, `‖G x_α‖ → 1`, and `y_α^*(T x_α) → 1`. -/
def IsAttainingNet (G T : X →L[𝕜] Y) {ι : Type*} [Preorder ι]
    (x : ι → X) (y' : ι → StrongDual 𝕜 Y) : Prop :=
  (∀ α, ‖x α‖ = 1) ∧ (∀ α, ‖y' α‖ = 1) ∧
    Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1) ∧
    Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 1)

theorem isAttainingNet_def (G T : X →L[𝕜] Y) {ι : Type*} [Preorder ι]
    (x : ι → X) (y' : ι → StrongDual 𝕜 Y) :
    IsAttainingNet G T x y' =
      ((∀ α, ‖x α‖ = 1) ∧ (∀ α, ‖y' α‖ = 1) ∧
        Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1) ∧
        Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 1)) := rfl

@[grind =]
theorem isAttainingNet_iff {G T : X →L[𝕜] Y} {ι : Type*} [Preorder ι]
    {x : ι → X} {y' : ι → StrongDual 𝕜 Y} :
    IsAttainingNet G T x y' ↔
      (∀ α, ‖x α‖ = 1) ∧ (∀ α, ‖y' α‖ = 1) ∧
        Tendsto (fun α ↦ ‖G (x α)‖) atTop (𝓝 1) ∧
        Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 1) := Iff.rfl

/-- The weak-$*$ closed set of weak-$*$ limits of rank-one functionals `ψ_{x_α, y_α^*}` arising
from attaining nets `(x_α, y_α^*) ∈ A_G(T)`. -/
def supportNetLimitSet (G T : X →L[𝕜] Y) : Set (StrongDual 𝕜 (X →L[𝕜] Y)) :=
  {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∀ δ > 0, ∀ ε > 0,
    StrongDual.toWeakDual ψ ∈ closure (StrongDual.toWeakDual ''
      {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ ‖y' (T x) - 1‖ < ε ∧ rankOneDual x y' = φ})}

theorem supportNetLimitSet_def (G T : X →L[𝕜] Y) :
    supportNetLimitSet G T = {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∀ δ > 0, ∀ ε > 0,
      StrongDual.toWeakDual ψ ∈ closure (StrongDual.toWeakDual ''
        {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
          ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ ‖y' (T x) - 1‖ < ε ∧ rankOneDual x y' = φ})} := rfl

@[simp, grind =]
theorem mem_supportNetLimitSet_iff {G T : X →L[𝕜] Y} {ψ : StrongDual 𝕜 (X →L[𝕜] Y)} :
    ψ ∈ supportNetLimitSet G T ↔ ∀ δ > 0, ∀ ε > 0,
      StrongDual.toWeakDual ψ ∈ closure (StrongDual.toWeakDual ''
        {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
          ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ ‖y' (T x) - 1‖ < ε ∧ rankOneDual x y' = φ}) :=
  Iff.rfl

theorem supportNetLimitSet_eq_weakStarLimitSet_inter (G T : X →L[𝕜] Y) :
    supportNetLimitSet G T = {ψ ∈ weakStarLimitSet G | ψ T = 1} := by
  ext ψ
  constructor
  · intro hψ
    refine ⟨fun δ hδ ↦ ?_, ?_⟩
    · refine closure_mono ?_ (hψ δ hδ 1 zero_lt_one)
      rintro _ ⟨_, ⟨x, y', hx, hy', hGx, -, rfl⟩, rfl⟩
      exact ⟨rankOneDual x y', ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩
    · have hle (ε : ℝ) (hε : 0 < ε) : ‖ψ T - 1‖ ≤ ε := by
        have hsub : StrongDual.toWeakDual ''
            {φ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (x : X) (y' : StrongDual 𝕜 Y),
              ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - 1 < ‖G x‖ ∧ ‖y' (T x) - 1‖ < ε ∧
              rankOneDual x y' = φ} ⊆
            {φ : WeakDual 𝕜 (X →L[𝕜] Y) | ‖φ T - 1‖ ≤ ε} := by
          rintro _ ⟨_, ⟨x, y', -, -, -, hTx, rfl⟩, rfl⟩
          exact hTx.le
        have hclosed : IsClosed {φ : WeakDual 𝕜 (X →L[𝕜] Y) | ‖φ T - 1‖ ≤ ε} :=
          isClosed_le ((WeakDual.eval_continuous T).sub continuous_const).norm continuous_const
        exact closure_minimal hsub hclosed (hψ 1 zero_lt_one ε hε)
      have h0 : ‖ψ T - 1‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle ε hε
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · rintro ⟨hψ, hT⟩ δ hδ ε hε
    rw [_root_.mem_closure_iff]
    intro U hU hψU
    let V : Set (WeakDual 𝕜 (X →L[𝕜] Y)) := U ∩ {φ : WeakDual 𝕜 (X →L[𝕜] Y) | ‖φ T - 1‖ < ε}
    have hV_open : IsOpen V := hU.inter (isOpen_lt
      ((WeakDual.eval_continuous T).sub continuous_const).norm continuous_const)
    have hψV : StrongDual.toWeakDual ψ ∈ V := ⟨hψU, by simpa [hT] using hε⟩
    obtain ⟨φ, hφV, _, ⟨x, y', hx, hy', hGx, rfl⟩, hφ_eq⟩ :=
      _root_.mem_closure_iff.mp (mem_weakStarLimitSet_iff.mp hψ δ hδ) V hV_open hψV
    refine ⟨φ, hφV.1, ⟨rankOneDual x y', ⟨x, y', hx, hy', hGx, ?_, rfl⟩, hφ_eq⟩⟩
    have hTx : ‖φ T - 1‖ < ε := hφV.2
    rwa [← hφ_eq] at hTx

theorem isClosed_weakDual_supportNetLimitSet (G T : X →L[𝕜] Y) :
    IsClosed (WeakDual.toStrongDual ⁻¹' supportNetLimitSet G T) := by
  have heq : WeakDual.toStrongDual ⁻¹' supportNetLimitSet G T =
      (WeakDual.toStrongDual ⁻¹' weakStarLimitSet G) ∩
        {φ : WeakDual 𝕜 (X →L[𝕜] Y) | φ T = 1} := by
    ext φ; simp [supportNetLimitSet_eq_weakStarLimitSet_inter]
  rw [heq]
  exact (isClosed_weakDual_weakStarLimitSet G).inter
    (isClosed_eq (WeakDual.eval_continuous T) continuous_const)

theorem mem_supportNetLimitSet_of_isAttainingNet {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {G T : X →L[𝕜] Y} {x : ι → X} {y' : ι → StrongDual 𝕜 Y}
    (hnet : IsAttainingNet G T x y') {ψ : StrongDual 𝕜 (X →L[𝕜] Y)}
    (hψ_tend : Tendsto (fun α ↦ StrongDual.toWeakDual (rankOneDual (x α) (y' α)))
      atTop (𝓝 (StrongDual.toWeakDual ψ))) :
    ψ ∈ supportNetLimitSet G T := by
  rw [supportNetLimitSet_eq_weakStarLimitSet_inter]
  refine ⟨mem_weakStarLimitSet_of_tendsto_net hnet.1 hnet.2.1 hnet.2.2.1 hψ_tend, ?_⟩
  exact tendsto_nhds_unique
    (((WeakDual.eval_continuous T).tendsto (StrongDual.toWeakDual ψ)).comp hψ_tend) hnet.2.2.2

/-- When `‖G‖ = 1`, `supportNetLimitSet G T` equals the set of weak-$*$ limits of
`rankOneDual (x α) (y' α)` along attaining nets `(x, y')` satisfying `IsAttainingNet G T`. -/
theorem supportNetLimitSet_eq_netLimits {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    supportNetLimitSet G T =
      {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (ι : Type (max u₁ u₂ u₃)) (_ : Preorder ι)
        (_ : IsDirectedOrder ι) (_ : Nonempty ι) (x : ι → X) (y' : ι → StrongDual 𝕜 Y),
        IsAttainingNet G T x y' ∧
        Tendsto (fun α ↦ StrongDual.toWeakDual (rankOneDual (x α) (y' α)))
          atTop (𝓝 (StrongDual.toWeakDual ψ))} := by
  ext ψ
  constructor
  · intro hψ
    rw [supportNetLimitSet_eq_weakStarLimitSet_inter] at hψ
    obtain ⟨-, ι, _, _, _, x, y', hx, hy', hG_tend, hψ_tend⟩ :=
      (mem_weakStarLimitSet_iff_exists_net hG).mp hψ.1
    refine ⟨ι, inferInstance, inferInstance, inferInstance, x, y',
      ⟨hx, hy', hG_tend, ?_⟩, hψ_tend⟩
    have hT_tend := ((WeakDual.eval_continuous T).tendsto (StrongDual.toWeakDual ψ)).comp hψ_tend
    change Tendsto (fun α ↦ y' α (T (x α))) atTop (𝓝 (ψ T)) at hT_tend
    rwa [hψ.2] at hT_tend
  · rintro ⟨ι, _, _, _, x, y', hnet, hψ_tend⟩
    exact mem_supportNetLimitSet_of_isAttainingNet hnet hψ_tend

/-- When `‖G‖ = 1`, the set of weak-$*$ limits of `rankOneDual (x α) (y' α)` along attaining
nets `(x, y')` is already weak-$*$ closed and equals `supportNetLimitSet G T`. -/
theorem closure_netLimits_eq_supportNetLimitSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    (T : X →L[𝕜] Y) :
    closure (StrongDual.toWeakDual ''
      {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (ι : Type (max u₁ u₂ u₃)) (_ : Preorder ι)
        (_ : IsDirectedOrder ι) (_ : Nonempty ι) (x : ι → X) (y' : ι → StrongDual 𝕜 Y),
        IsAttainingNet G T x y' ∧
        Tendsto (fun α ↦ StrongDual.toWeakDual (rankOneDual (x α) (y' α)))
          atTop (𝓝 (StrongDual.toWeakDual ψ))}) =
      StrongDual.toWeakDual '' supportNetLimitSet G T := by
  rw [← supportNetLimitSet_eq_netLimits hG T]
  have heq : StrongDual.toWeakDual '' supportNetLimitSet G T =
      WeakDual.toStrongDual ⁻¹' supportNetLimitSet G T := by
    ext φ; exact ⟨by rintro ⟨ψ, hψ, rfl⟩; exact hψ, fun hφ ↦ ⟨WeakDual.toStrongDual φ, hφ, rfl⟩⟩
  rw [heq]
  exact (isClosed_weakDual_supportNetLimitSet G T).closure_eq

theorem supportNetLimitSet_nonempty {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    {T : X →L[𝕜] Y} (hT : gNorm G T = 1) :
    (supportNetLimitSet G T).Nonempty := by
  obtain ⟨x, y', t, hx, hy', hG_tend, ht_tend, htnorm⟩ := exists_seq_dual_gNorm hG T
  have htnorm1 : ‖t‖ = 1 := htnorm.trans hT
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at htnorm1
  let y'' : ℕ → StrongDual 𝕜 Y := fun n ↦ t⁻¹ • y' n
  have hy'' : ∀ n, ‖y'' n‖ = 1 := fun n ↦ by simp [y'', norm_smul, htnorm1, hy' n]
  have hy''_tend : Tendsto (fun n ↦ y'' n (T (x n))) atTop (𝓝 1) := by
    have hmul : Tendsto (fun n ↦ t⁻¹ * y' n (T (x n))) atTop (𝓝 (t⁻¹ * t)) :=
      tendsto_const_nhds.mul ht_tend
    simpa [y'', inv_mul_cancel₀ ht0] using hmul
  obtain ⟨ψ, hψ, hψT⟩ := exists_mem_weakStarLimitSet_apply_eq_of_net hx hy'' hG_tend hy''_tend
  exact ⟨ψ, by rw [supportNetLimitSet_eq_weakStarLimitSet_inter]; exact ⟨hψ, hψT⟩⟩

/-- Support functional property for elements of `supportNetLimitSet G T`. -/
theorem exists_mem_supportFunctionals_dualToStrongDual_eq_of_mem_supportNetLimitSet
    {G T : X →L[𝕜] Y} (hT : gNorm G T = 1) {φ : StrongDual 𝕜 (X →L[𝕜] Y)}
    (hφ : φ ∈ supportNetLimitSet G T) :
    ∃ Φ ∈ supportFunctionals 𝕜 (GNormSpace.ofCLM (G := G) T),
      GNormSpace.dualToStrongDual G Y Φ = φ := by
  rw [supportNetLimitSet_eq_weakStarLimitSet_inter] at hφ
  obtain ⟨Φ, hΦ_ball, hΦ_eq⟩ := weakStarLimitSet_subset_image_closedBall_dualToStrongDual G hφ.1
  refine ⟨Φ, ?_, hΦ_eq⟩
  have hnorm_ne : ‖GNormSpace.ofCLM (G := G) T‖ ≠ 0 := by simp [hT]
  rw [mem_supportFunctionals_iff_norm_le hnorm_ne]
  refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hΦ_ball, ?_⟩
  have happly : Φ (GNormSpace.ofCLM (G := G) T) = GNormSpace.dualToStrongDual G Y Φ T := rfl
  rw [happly, hΦ_eq, hφ.2]
  simp [hT]

theorem apply_eq_one_of_mem_supportNetLimitSet {G T : X →L[𝕜] Y}
    {φ : StrongDual 𝕜 (X →L[𝕜] Y)} (hφ : φ ∈ supportNetLimitSet G T) : φ T = 1 :=
  ((supportNetLimitSet_eq_weakStarLimitSet_inter G T).subset hφ).2

theorem norm_apply_le_gNorm_of_mem_supportNetLimitSet {G T : X →L[𝕜] Y}
    {φ : StrongDual 𝕜 (X →L[𝕜] Y)} (hφ : φ ∈ supportNetLimitSet G T) (S : X →L[𝕜] Y) :
    ‖φ S‖ ≤ gNorm G S := by
  have hmem := ((supportNetLimitSet_eq_weakStarLimitSet_inter G T).subset hφ).1
  obtain ⟨Φ, hΦ, hΦ_eq⟩ := weakStarLimitSet_subset_image_closedBall_dualToStrongDual G hmem
  exact (GNormSpace.mem_image_closedBall_dualToStrongDual_iff φ).mp ⟨Φ, hΦ, hΦ_eq⟩ S

/-- Smoothness characterization in `(L(X, Y), ‖·‖_G)`: a `G`-unit operator `T` is a smooth point
of `GNormSpace G Y` if and only if `supportNetLimitSet G T` is a singleton `{φ}` with `φ T = 1`. -/
theorem isSmoothPoint_gNormSpace_iff {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    {T : X →L[𝕜] Y} (hT : gNorm G T = 1) :
    IsSmoothPoint 𝕜 (GNormSpace.ofCLM (G := G) T) ↔
      ∃ φ : StrongDual 𝕜 (X →L[𝕜] Y), φ T = 1 ∧ supportNetLimitSet G T = {φ} := by
  constructor
  · rintro ⟨-, Φ₀, hΦ₀, huniq⟩
    let φ₀ : StrongDual 𝕜 (X →L[𝕜] Y) := GNormSpace.dualToStrongDual G Y Φ₀
    refine ⟨φ₀, ?_, ?_⟩
    · have hmem := mem_supportFunctionals_iff.mp hΦ₀
      change Φ₀ (GNormSpace.ofCLM (G := G) T) = 1
      simpa [hT] using hmem.2
    · refine eq_singleton_iff_unique_mem.mpr ⟨?_, fun φ hφ ↦ ?_⟩
      · obtain ⟨ψ, hψ⟩ := supportNetLimitSet_nonempty hG hT
        obtain ⟨Φ, hΦ, rfl⟩ :=
          exists_mem_supportFunctionals_dualToStrongDual_eq_of_mem_supportNetLimitSet hT hψ
        rwa [huniq Φ hΦ] at hψ
      · obtain ⟨Φ, hΦ, rfl⟩ :=
          exists_mem_supportFunctionals_dualToStrongDual_eq_of_mem_supportNetLimitSet hT hφ
        rw [huniq Φ hΦ]
  · rintro ⟨φ, -, hset⟩
    have hφ_mem : φ ∈ supportNetLimitSet G T := by rw [hset]; exact Set.mem_singleton φ
    obtain ⟨Φ₀, hΦ₀, hΦ₀_eq⟩ :=
      exists_mem_supportFunctionals_dualToStrongDual_eq_of_mem_supportNetLimitSet hT hφ_mem
    have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
    let E := GNormSpace G Y
    let x₀ : E := GNormSpace.ofCLM (G := G) T
    have hx₀ : ‖x₀‖ = 1 := hT
    have hx₀_ne : ‖x₀‖ ≠ 0 := by simp [hx₀]
    let J : Set (StrongDual 𝕜 E) := supportFunctionals 𝕜 x₀
    let Jw : Set (WeakDual 𝕜 E) := WeakDual.toStrongDual ⁻¹' J
    let Bw : Set (WeakDual 𝕜 E) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
    let Cw : Set (WeakDual 𝕜 E) :=
      WeakDual.toStrongDual ⁻¹'
        {ψ : StrongDual 𝕜 E | GNormSpace.dualToStrongDual G Y ψ ∈ weakStarLimitSet G}
    have hJw_ne : Jw.Nonempty := by
      obtain ⟨Φ, hΦ⟩ := supportFunctionals_nonempty_of_norm_ne_zero 𝕜 hx₀_ne
      exact ⟨StrongDual.toWeakDual Φ, hΦ⟩
    have hJw_conv : Convex ℝ Jw := fun ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab ↦ by
      have heq : (a • ψ₁ + b • ψ₂).toStrongDual = a • ψ₁.toStrongDual + b • ψ₂.toStrongDual := by
        ext y; simp [RCLike.real_smul_eq_coe_mul]
      rw [Set.mem_preimage, heq]
      exact convex_supportFunctionals_of_norm_ne_zero hx₀_ne hψ₁ hψ₂ ha hb hab
    have hJw_cpt : IsCompact Jw := isCompact_weakDual_supportFunctionals_of_norm_ne_zero hx₀_ne
    have hBw_cpt : IsCompact Bw := WeakDual.isCompact_closedBall 0 1
    have hJw_ext : IsExtreme ℝ Bw Jw := by
      refine ⟨fun ψ hψ ↦ ?_, fun ψ₁ hψ₁ ψ₂ hψ₂ ψ hψ hseg ↦ ?_⟩
      · have hψ' : ψ.toStrongDual ∈ J := hψ
        rw [mem_supportFunctionals_iff] at hψ'
        simpa [Bw, Metric.mem_closedBall, dist_zero_right] using hψ'.1.le
      · have hψ' : ψ.toStrongDual ∈ J := hψ
        rw [mem_supportFunctionals_iff_norm_le hx₀_ne] at hψ'
        have hψ₁_norm : ‖ψ₁.toStrongDual‖ ≤ 1 := by
          simpa [Bw, Metric.mem_closedBall, dist_zero_right] using hψ₁
        have hψ₂_norm : ‖ψ₂.toStrongDual‖ ≤ 1 := by
          simpa [Bw, Metric.mem_closedBall, dist_zero_right] using hψ₂
        rw [Set.mem_preimage, mem_supportFunctionals_iff_norm_le hx₀_ne]
        refine ⟨hψ₁_norm, ?_⟩
        obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
        have hval : (a : 𝕜) * ψ₁ x₀ + (b : 𝕜) * ψ₂ x₀ = 1 := by
          have h := congrArg (fun f : WeakDual 𝕜 E ↦ f x₀) heq
          change (a • ψ₁) x₀ + (b • ψ₂) x₀ = ψ x₀ at h
          rw [WeakDual.real_smul_apply, WeakDual.real_smul_apply] at h
          have hψx₀ : ψ.toStrongDual x₀ = 1 := by simpa [hx₀] using hψ'.2
          exact h.trans hψx₀
        have hre_sum : a * RCLike.re (ψ₁ x₀) + b * RCLike.re (ψ₂ x₀) = 1 := by
          have h := congrArg RCLike.re hval
          simpa [map_add, RCLike.re_ofReal_mul] using h
        have h1_le : ‖ψ₁ x₀‖ ≤ 1 :=
          (ψ₁.toStrongDual.le_opNorm x₀).trans (by rw [hx₀, mul_one]; exact hψ₁_norm)
        have h2_le : ‖ψ₂ x₀‖ ≤ 1 :=
          (ψ₂.toStrongDual.le_opNorm x₀).trans (by rw [hx₀, mul_one]; exact hψ₂_norm)
        have hre1 : RCLike.re (ψ₁ x₀) ≤ 1 := (RCLike.re_le_norm _).trans h1_le
        have hre2 : RCLike.re (ψ₂ x₀) ≤ 1 := (RCLike.re_le_norm _).trans h2_le
        have hre1_eq : RCLike.re (ψ₁ x₀) = 1 := by nlinarith
        simpa [hx₀] using eq_ofReal_of_norm_le_of_re_eq zero_le_one h1_le hre1_eq
    have hBw_eq : Bw = closure (convexHull ℝ Cw) :=
      weakDual_closedBall_eq_closure_convexHull_preimage_weakStarLimitSet hG
    have hCw_cpt : IsCompact Cw := by
      let L : WeakDual 𝕜 E →L[ℝ] WeakDual 𝕜 (X →L[𝕜] Y) :=
        { toFun := fun ψ ↦ StrongDual.toWeakDual (GNormSpace.dualToStrongDual G Y ψ.toStrongDual)
          map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
          map_smul' := fun c ψ ↦ DFunLike.ext _ _ fun S ↦ by
            change (c • ψ) (GNormSpace.ofCLM (G := G) S) =
              (c • StrongDual.toWeakDual (GNormSpace.dualToStrongDual G Y ψ.toStrongDual)) S
            rw [WeakDual.real_smul_apply, WeakDual.real_smul_apply]
            rfl
          cont := WeakDual.continuous_of_continuous_eval fun S ↦ by
            simpa using WeakDual.eval_continuous (GNormSpace.ofCLM (G := G) S) }
      have heq : Cw = Bw ∩ L ⁻¹' (WeakDual.toStrongDual ⁻¹' weakStarLimitSet G) := by
        ext ψ
        refine ⟨fun hψ ↦ ⟨?_, hψ⟩, fun hψ ↦ hψ.2⟩
        obtain ⟨ψ', hψ', hψ'_eq⟩ := weakStarLimitSet_subset_image_closedBall_dualToStrongDual G hψ
        have heq' : ψ.toStrongDual = ψ' := GNormSpace.dualToStrongDual_injective G Y hψ'_eq.symm
        simpa [Bw, heq'] using hψ'
      rw [heq]
      exact hBw_cpt.inter_right
        ((isClosed_weakDual_weakStarLimitSet G).preimage L.continuous)
    have h_ext_sub : Jw.extremePoints ℝ ⊆ {StrongDual.toWeakDual Φ₀} := by
      intro ψ₀ hψ₀
      have hψ₀_Bw : ψ₀ ∈ Bw.extremePoints ℝ := hJw_ext.extremePoints_subset_extremePoints hψ₀
      rw [hBw_eq] at hψ₀_Bw
      have hψ₀_Cw : ψ₀ ∈ Cw :=
        extremePoints_closure_convexHull_subset hCw_cpt (hBw_eq ▸ hBw_cpt) hψ₀_Bw
      have hψ₀_T : GNormSpace.dualToStrongDual G Y ψ₀.toStrongDual T = 1 := by
        have hmem : ψ₀.toStrongDual ∈ J := hψ₀.1
        have hval := (mem_supportFunctionals_iff.mp hmem).2
        change ψ₀.toStrongDual (GNormSpace.ofCLM (G := G) T) = (‖x₀‖ : 𝕜) at hval
        simpa [hx₀] using hval
      have hψ₀_snl : GNormSpace.dualToStrongDual G Y ψ₀.toStrongDual ∈ supportNetLimitSet G T := by
        rw [supportNetLimitSet_eq_weakStarLimitSet_inter]
        exact ⟨hψ₀_Cw, hψ₀_T⟩
      rw [hset, Set.mem_singleton_iff, ← hΦ₀_eq] at hψ₀_snl
      exact Set.mem_singleton_iff.mpr
        (WeakDual.toStrongDual.injective (GNormSpace.dualToStrongDual_injective G Y hψ₀_snl))
    have hJw_eq : Jw = {StrongDual.toWeakDual Φ₀} := by
      refine Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hΦ₀)
      rw [← closure_convexHull_extremePoints hJw_cpt hJw_conv]
      exact closure_minimal (convexHull_min h_ext_sub (convex_singleton _)) isClosed_singleton
    refine ⟨mem_sphere_zero_iff_norm.mpr hx₀, Φ₀, hΦ₀, fun Φ hΦ ↦ ?_⟩
    have hmem : StrongDual.toWeakDual Φ ∈ Jw := hΦ
    rw [hJw_eq, Set.mem_singleton_iff] at hmem
    exact StrongDual.toWeakDual.injective hmem

/-- Smoothness characterization in terms of the weak-$*$ closure of limits along attaining
nets `(x, y')` for `‖G‖ = 1` and `‖T‖_G = 1`. -/
theorem isSmoothPoint_gNormSpace_iff_closure {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    {T : X →L[𝕜] Y} (hT : gNorm G T = 1) :
    IsSmoothPoint 𝕜 (GNormSpace.ofCLM (G := G) T) ↔
      ∃ φ : StrongDual 𝕜 (X →L[𝕜] Y), φ T = 1 ∧
        closure (StrongDual.toWeakDual ''
          {ψ : StrongDual 𝕜 (X →L[𝕜] Y) | ∃ (ι : Type (max u₁ u₂ u₃))
            (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
            (x : ι → X) (y' : ι → StrongDual 𝕜 Y),
            IsAttainingNet G T x y' ∧
            Tendsto (fun α ↦ StrongDual.toWeakDual (rankOneDual (x α) (y' α)))
              atTop (𝓝 (StrongDual.toWeakDual ψ))}) =
          {StrongDual.toWeakDual φ} := by
  rw [isSmoothPoint_gNormSpace_iff hG hT, closure_netLimits_eq_supportNetLimitSet hG T]
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_
  rw [← Set.image_singleton]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Set.image_injective.mpr StrongDual.toWeakDual.injective h⟩

/-- Gâteaux differentiability characterization of smoothness in `(L(X, Y), ‖·‖_G)` for
`‖G‖ = 1` and `‖T‖_G = 1`: `supportNetLimitSet G T` is a singleton `{φ}` with `φ T = 1` if and
only if `t ↦ ‖T + t S‖_G` is differentiable at `0` with derivative `Re(φ(S))` for every
`S : X →L[𝕜] Y`. -/
theorem isSmoothPoint_gNormSpace_iff_exists_hasDerivAt {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    {T : X →L[𝕜] Y} (hT : gNorm G T = 1) :
    (∃ φ : StrongDual 𝕜 (X →L[𝕜] Y), φ T = 1 ∧ supportNetLimitSet G T = {φ}) ↔
      ∃ φ : StrongDual 𝕜 (X →L[𝕜] Y), ∀ S : X →L[𝕜] Y,
        HasDerivAt (fun t : ℝ ↦ gNorm G (T + (t : 𝕜) • S)) (RCLike.re (φ S)) 0 := by
  let _ : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  let _ : IsScalarTower ℝ 𝕜 Y := IsScalarTower.restrictScalars ℝ 𝕜 Y
  have : SMulCommClass 𝕜 ℝ Y :=
    ⟨fun a r y ↦ by
      change a • ((r : 𝕜) • y) = (r : 𝕜) • (a • y)
      rw [← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, mul_comm]⟩
  rw [← isSmoothPoint_gNormSpace_iff hG hT, isSmoothPoint_iff_exists_hasDerivAt]
  simp only [GNormSpace.norm_ofCLM, hT, true_and]
  have hfun_eq (S : X →L[𝕜] Y) :
      (fun t : ℝ ↦ ‖GNormSpace.ofCLM (G := G) T + t • GNormSpace.ofCLM (G := G) S‖) =
        fun t : ℝ ↦ gNorm G (T + (t : 𝕜) • S) := by
    ext t
    have hsmul :
        t • (GNormSpace.ofCLM (G := G) S) = GNormSpace.ofCLM (G := G) ((t : 𝕜) • S) := by
      ext x
      change t • S x = ((t : 𝕜) • S) x
      rw [smul_apply, algebraMap_smul]
    rw [hsmul, ← GNormSpace.ofCLM_add, GNormSpace.norm_ofCLM]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨GNormSpace.dualToStrongDual G Y (StrongDual.extendRCLike (𝕜 := 𝕜) g), fun S ↦ ?_⟩
    have hval :
        RCLike.re ((GNormSpace.dualToStrongDual G Y (StrongDual.extendRCLike (𝕜 := 𝕜) g)) S) =
          g (GNormSpace.ofCLM (G := G) S) :=
      StrongDual.re_extendRCLike_apply g (GNormSpace.ofCLM (G := G) S)
    rw [hval, ← hfun_eq S]
    exact hg (GNormSpace.ofCLM (G := G) S)
  · rintro ⟨φ, hφ⟩
    have hbound : ∀ S : X →L[𝕜] Y, ‖RCLike.re (φ S)‖ ≤ gNorm G S := by
      have hle : ∀ S : X →L[𝕜] Y, RCLike.re (φ S) ≤ gNorm G S := by
        intro S
        have hsl := hasDerivAt_iff_tendsto_slope_zero.mp (hφ S)
        simp only [zero_add, RCLike.ofReal_zero, zero_smul, add_zero] at hsl
        have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
            t⁻¹ • (gNorm G (T + (t : 𝕜) • S) - gNorm G T) ≤ gNorm G S := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rcases lt_or_gt_of_ne ht with hneg | hpos
          · have hsub : gNorm G (T + (t : 𝕜) • S) - gNorm G T ≥ -gNorm G ((t : 𝕜) • S) := by
              have htri := gNorm_add_le G (T + (t : 𝕜) • S) (-((t : 𝕜) • S))
              simpa [gNorm_neg] using htri
            have hgn : gNorm G ((t : 𝕜) • S) = (-t) * gNorm G S := by
              rw [gNorm_smul, RCLike.norm_ofReal, abs_of_neg hneg]
            rw [hgn] at hsub
            rw [smul_eq_mul]
            calc t⁻¹ * (gNorm G (T + (t : 𝕜) • S) - gNorm G T)
                ≤ t⁻¹ * (-((-t) * gNorm G S)) :=
                  mul_le_mul_of_nonpos_left hsub (inv_nonpos.mpr hneg.le)
              _ = gNorm G S := by simp [neg_neg, inv_mul_cancel_left₀ ht]
          · have hsub : gNorm G (T + (t : 𝕜) • S) - gNorm G T ≤ gNorm G ((t : 𝕜) • S) := by
              linarith [gNorm_add_le G T ((t : 𝕜) • S)]
            have hgn : gNorm G ((t : 𝕜) • S) = t * gNorm G S := by
              rw [gNorm_smul, RCLike.norm_ofReal, abs_of_pos hpos]
            rw [hgn] at hsub
            rw [smul_eq_mul]
            calc t⁻¹ * (gNorm G (T + (t : 𝕜) • S) - gNorm G T)
                ≤ t⁻¹ * (t * gNorm G S) :=
                  mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hpos.le)
              _ = gNorm G S := inv_mul_cancel_left₀ ht (gNorm G S)
        exact le_of_tendsto hsl hev
      intro S
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, hle S⟩
      have hneg := hle (-S)
      simp only [map_neg, gNorm_neg] at hneg
      linarith
    let gLin : GNormSpace G Y →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ RCLike.re (φ y.toCLM)
        map_add' := fun y₁ y₂ ↦ by simp
        map_smul' := fun r y ↦ by
          change RCLike.re (φ (r • y.toCLM)) = r * RCLike.re (φ y.toCLM)
          have hsmul : r • y.toCLM = (r : 𝕜) • y.toCLM := by
            ext x
            change r • y.toCLM x = ((r : 𝕜) • y.toCLM) x
            rw [smul_apply, algebraMap_smul]
          rw [hsmul, map_smul, smul_eq_mul, RCLike.re_ofReal_mul] }
    refine ⟨gLin.mkContinuous 1 fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [one_mul]
      exact hbound y.toCLM
    · have hy : y = GNormSpace.ofCLM (G := G) y.toCLM := rfl
      rw [hy, hfun_eq y.toCLM]
      exact hφ y.toCLM

end SmoothnessCharacterization

/-! ### Concrete smooth-point non-vacuity witness -/

section SmoothPointWitness

/-- Non-vacuity witness in dimension `2` (`dim (X →L[ℝ] X) = 4`): `G = id` satisfies `‖G‖ = 1`
and `IsGNorm X G`, and the rank-one projection `T x = (x 0) • e₀` satisfies `‖T‖_G = 1` and
both sides of the smoothness characterization. -/
theorem exists_isSmoothPoint_gNormSpace_witness :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (G T : X →L[ℝ] X), Module.finrank ℝ X = 2 ∧ ‖G‖ = 1 ∧ IsGNorm X G ∧ gNorm G T = 1 ∧
      IsSmoothPoint ℝ (GNormSpace.ofCLM (G := G) T) ∧
      ∃ φ : StrongDual ℝ (X →L[ℝ] X), φ T = 1 ∧ supportNetLimitSet G T = {φ} := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  let e₁ : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then 1 else 0)
  let p₀ : StrongDual ℝ E := EuclideanSpace.proj 0
  let p₁ : StrongDual ℝ E := EuclideanSpace.proj 1
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [e₀]
    nlinarith [norm_nonneg e₀]
  have hp₀_e₀ : p₀ e₀ = 1 := by change (e₀.ofLp 0) = 1; simp [e₀]
  have hp₀_norm : ‖p₀‖ = 1 := by
    refine le_antisymm (p₀.opNorm_le_bound zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change (x.ofLp 0) ^ 2 ≤ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hle := p₀.le_opNorm e₀
      simpa [hp₀_e₀, he₀_norm] using hle
  let G : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let T : E →L[ℝ] E := p₀.smulRight e₀
  have hG : ‖G‖ = 1 := ContinuousLinearMap.norm_id
  have hGN : IsGNorm E G := isGNorm_id
  have hT_op : ‖T‖ = 1 := by
    refine le_antisymm (T.opNorm_le_bound zero_le_one fun x ↦ ?_) ?_
    · calc ‖T x‖ = ‖p₀ x • e₀‖ := rfl
        _ = |p₀ x| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |p₀ x| := by rw [he₀_norm, mul_one]
        _ ≤ ‖p₀‖ * ‖x‖ := p₀.le_opNorm x
        _ = 1 * ‖x‖ := by rw [hp₀_norm]
    · have hle := T.le_opNorm e₀
      have hTe₀ : T e₀ = e₀ := by simp [T, hp₀_e₀]
      simpa [hTe₀, he₀_norm] using hle
  have hT : gNorm G T = 1 := by rw [gNorm_id, hT_op]
  let φ₀ : StrongDual ℝ (E →L[ℝ] E) := rankOneDual e₀ p₀
  have hφ₀_T : φ₀ T = 1 := by
    change p₀ (T e₀) = 1
    simp [T, hp₀_e₀]
  have hdecomp (v : E) : v = p₀ v • e₀ + p₁ v • e₁ := by
    ext i
    fin_cases i
    · change v.ofLp 0 = p₀ v * 1 + p₁ v * 0; change v.ofLp 0 = v.ofLp 0 * 1 + v.ofLp 1 * 0; ring
    · change v.ofLp 1 = p₀ v * 0 + p₁ v * 1; change v.ofLp 1 = v.ofLp 0 * 0 + v.ofLp 1 * 1; ring
  have hsnl : supportNetLimitSet G T = {φ₀} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨?_, fun φ hφ ↦ ?_⟩
    · rw [supportNetLimitSet_eq_weakStarLimitSet_inter]
      refine ⟨finiteDimRankOneSet_subset_weakStarLimitSet G
        ⟨e₀, p₀, he₀_norm, hp₀_norm, by simp [G, he₀_norm], rfl⟩, hφ₀_T⟩
    · have hmem : φ ∈ finiteDimRankOneSet G := by
        rw [← weakStarLimitSet_eq_finiteDimRankOneSet hG]
        exact ((supportNetLimitSet_eq_weakStarLimitSet_inter G T).subset hφ).1
      have hφT : φ T = 1 := apply_eq_one_of_mem_supportNetLimitSet hφ
      rcases hmem with ⟨x, y', hx, hy', -, rfl⟩
      have hx_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := by
        have h := EuclideanSpace.real_norm_sq_eq x
        rw [hx, one_pow, Fin.sum_univ_two] at h
        exact h.symm
      have hx0_abs : |x.ofLp 0| = 1 := by
        refine le_antisymm ?_ ?_
        · have hle : x.ofLp 0 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (x.ofLp 1)]
          exact abs_le.mpr (abs_le_of_sq_le_sq' hle zero_le_one)
        · calc (1 : ℝ) = ‖y' (T x)‖ := by simp [show y' (T x) = 1 from hφT]
            _ ≤ ‖y'‖ * ‖T x‖ := y'.le_opNorm _
            _ = |x.ofLp 0| := by
                simp only [T, ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs,
                  he₀_norm, mul_one, hy', one_mul]
                rfl
      have hsq : x.ofLp 0 ^ 2 = 1 := by rw [← sq_abs (x.ofLp 0), hx0_abs, one_pow]
      have hx1 : x.ofLp 1 = 0 := by nlinarith
      have hx_eq : x = x.ofLp 0 • e₀ := by
        calc x = p₀ x • e₀ + p₁ x • e₁ := hdecomp x
          _ = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ := rfl
          _ = x.ofLp 0 • e₀ := by rw [hx1, zero_smul, add_zero]
      have hy'_e₀ : x.ofLp 0 * y' e₀ = 1 := by
        have h1 : y' (T x) = 1 := hφT
        have hTx : T x = x.ofLp 0 • e₀ := rfl
        rwa [hTx, map_smul, smul_eq_mul] at h1
      have hy'_e₀' : y' e₀ = x.ofLp 0 := by
        calc y' e₀ = x.ofLp 0 ^ 2 * y' e₀ := by rw [hsq, one_mul]
          _ = x.ofLp 0 * (x.ofLp 0 * y' e₀) := by ring
          _ = x.ofLp 0 := by rw [hy'_e₀, mul_one]
      have hy'_e₁ : y' e₁ = 0 := by
        set a : ℝ := y' e₁
        let w : E := x.ofLp 0 • e₀ + a • e₁
        have hw_sq : ‖w‖ ^ 2 = 1 + a ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change (x.ofLp 0 * 1 + a * 0) ^ 2 + (x.ofLp 0 * 0 + a * 1) ^ 2 = 1 + a ^ 2
          nlinarith [hsq]
        have hbound : 1 + a ^ 2 ≤ ‖w‖ := by
          calc 1 + a ^ 2 = x.ofLp 0 * y' e₀ + a * a := by rw [hy'_e₀]; ring
            _ = y' w := by simp [w, map_add, map_smul, smul_eq_mul, a]
            _ ≤ |y' w| := le_abs_self _
            _ ≤ ‖y'‖ * ‖w‖ := y'.le_opNorm w
            _ = ‖w‖ := by rw [hy', one_mul]
        have hsq_le : (1 + a ^ 2) ^ 2 ≤ 1 + a ^ 2 := by
          have := sq_le_sq' (by nlinarith [norm_nonneg w, sq_nonneg a]) hbound
          simpa [hw_sq] using this
        nlinarith [sq_nonneg a]
      ext S
      have hSx : S x = x.ofLp 0 • S e₀ := by conv_lhs => rw [hx_eq, map_smul]
      have hS_e₀ : S e₀ = p₀ (S e₀) • e₀ + p₁ (S e₀) • e₁ := hdecomp (S e₀)
      calc rankOneDual x y' S = y' (S x) := rfl
        _ = x.ofLp 0 * y' (S e₀) := by rw [hSx, map_smul, smul_eq_mul]
        _ = x.ofLp 0 * (p₀ (S e₀) * y' e₀ + p₁ (S e₀) * y' e₁) := by
            conv_lhs => rw [hS_e₀, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = x.ofLp 0 ^ 2 * p₀ (S e₀) := by rw [hy'_e₀', hy'_e₁, mul_zero, add_zero]; ring
        _ = φ₀ S := by rw [hsq, one_mul]; rfl
  have hsmooth : IsSmoothPoint ℝ (GNormSpace.ofCLM (G := G) T) :=
    (isSmoothPoint_gNormSpace_iff hG hT).mpr ⟨φ₀, hφ₀_T, hsnl⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, G, T,
    finrank_euclideanSpace_fin, hG, hGN, hT, hsmooth, φ₀, hφ₀_T, hsnl⟩

end SmoothPointWitness

end Papers.arxiv_2603_20796
