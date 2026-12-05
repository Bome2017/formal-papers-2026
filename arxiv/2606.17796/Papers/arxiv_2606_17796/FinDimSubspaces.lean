module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Anju, P. G. Romeo, "Cross-connections of
   the normed algebra of finite rank bounded operators on a Hilbert space", arXiv:2606.17796,
   https://arxiv.org/abs/2606.17796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import PaperLib.GroupTheory.Semigroup.NormalCrossConnection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Normal Category $\mathscr{F}(H)$ of Finite-Dimensional Subspaces and Finite-Rank Operators

Formalization of the foundational setup in Section 2.1 of Anju–Romeo (`arXiv:2606.17796`):

1. **The normal category `FinDimSubspaceCat 𝕜 H` ($\mathscr{F}(H)$)**: finite-dimensional
   subspaces of a Hilbert space $H$ over $\mathbf{K} = \mathbb{R}$ or $\mathbb{C}$ with linear
   maps as morphisms and subspace inclusions as inclusions. Every inclusion splits via orthogonal
   projection and every morphism has a normal factorization, yielding `NormalCategory`.
2. **Finite-rank operators (`FiniteRankLinearOp 𝕜 H`, `finiteRankSubalgebra 𝕜 H`)**: the semigroup
   $\mathcal{S}'$ of all finite-rank linear operators on $H$ and the non-unital subalgebra
   $\mathcal{S} = \mathrm{finiteRankTwoSidedIdeal}\;\mathbf{K}\;H$ of bounded finite-rank
   operators.
3. **Normal cones and $\mathcal{S}'$ isomorphism**: `coneOfFiniteRankOp` ($\gamma^T$) and
   `coneEquivFiniteRankLinearOp : Cone (FinDimSubspaceCat 𝕜 H) ≃* (FiniteRankLinearOp 𝕜 H)ᵐᵒᵖ`,
   together with the $H$-functor calculus for $H(\gamma^P, -)$ and $\mu_{T^*}$.

## Main declarations

- `Papers.arxiv_2606_17796.FinDimSubspaceCat`, `FinDimSubspaceCat.instCategory`,
  `FinDimSubspaceCat.instSubobjectCategory`, `FinDimSubspaceCat.instNormalCategory`.
- `Papers.arxiv_2606_17796.FiniteRankLinearOp`,
  `Papers.arxiv_2606_17796.finiteRankSubalgebra`,
  `Papers.arxiv_2606_17796.starProjLinearOp`,
  `Papers.arxiv_2606_17796.starProjSubalgebra`.
- `Papers.arxiv_2606_17796.coneOfFiniteRankOp`,
  `Papers.arxiv_2606_17796.coneEquivFiniteRankLinearOp`,
  `Papers.arxiv_2606_17796.isIdempotentElem_coneOfFiniteRankOp_iff`.
- `Papers.arxiv_2606_17796.projSubspace`, `Papers.arxiv_2606_17796.liftFinDimHom`,
  `Papers.arxiv_2606_17796.mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp`,
  `Papers.arxiv_2606_17796.muTransform`, `Papers.arxiv_2606_17796.existsUnique_muTransform`.

## Source correspondence

- `sn-article.tex`, Section 2.1, lines 147–167 (`arXiv:2606.17796`).

## Formalization Notes

None in this module (source composition `A B` is left-to-right `B ∘ A`, realized via
`(FiniteRankLinearOp 𝕜 H)ᵐᵒᵖ`).
-/

public section

namespace Papers.arxiv_2606_17796

open CategoryTheory Semigroup

/-! ### 1. Category $\mathscr{F}(H)$ of Finite-Dimensional Subspaces -/

section FinDimSubspaceCatSection

/-- Objects of $\mathscr{F}(H)$: finite-dimensional $\mathbf{K}$-subspaces of $H$. -/
@[ext]
structure FinDimSubspaceCat (𝕜 : Type*) (H : Type*)
    [DivisionRing 𝕜] [AddCommGroup H] [Module 𝕜 H] where
  /-- Underlying `Submodule 𝕜 H`. -/
  toSubmodule : Submodule 𝕜 H
  /-- Finite dimensionality witness. -/
  finiteDimensional : FiniteDimensional 𝕜 toSubmodule

attribute [local instance] FinDimSubspaceCat.finiteDimensional

namespace FinDimSubspaceCat

section CategoryAndSubobjects

variable {𝕜 : Type*} {H : Type*} [DivisionRing 𝕜] [AddCommGroup H] [Module 𝕜 H]

/-- Morphisms in $\mathscr{F}(H)$ are linear maps between finite-dimensional subspaces, composed
left-to-right via `g.comp f`. -/
instance instCategory : Category (FinDimSubspaceCat 𝕜 H) where
  Hom M N := M.toSubmodule →ₗ[𝕜] N.toSubmodule
  id M := LinearMap.id
  comp f g := g.comp f

/-- View a categorical morphism `f : M ⟶ N` in `FinDimSubspaceCat 𝕜 H` as a linear map. -/
abbrev hom {M N : FinDimSubspaceCat 𝕜 H} (f : M ⟶ N) :
    M.toSubmodule →ₗ[𝕜] N.toSubmodule :=
  f

@[simp, grind =]
theorem id_apply (M : FinDimSubspaceCat 𝕜 H) (x : M.toSubmodule) :
    hom (𝟙 M : M ⟶ M) x = x := rfl

@[simp, grind =]
theorem comp_apply {L M N : FinDimSubspaceCat 𝕜 H} (f : L ⟶ M) (g : M ⟶ N)
    (x : L.toSubmodule) : hom (f ≫ g) x = hom g (hom f x) := rfl

/-- Extensionality for morphisms in `FinDimSubspaceCat 𝕜 H`. -/
theorem hom_ext {M N : FinDimSubspaceCat 𝕜 H} {f g : M ⟶ N}
    (h : ∀ x : M.toSubmodule, hom f x = hom g x) : f = g :=
  LinearMap.ext h

/-- Evaluation of `eqToHom h` on elements of `M.toSubmodule`. -/
theorem eqToHom_apply_coe {M N : FinDimSubspaceCat 𝕜 H} (h : M = N) (x : M.toSubmodule) :
    (hom (eqToHom h : M ⟶ N) x : H) = (x : H) := by
  subst h; rfl

/-- Subobject structure on $\mathscr{F}(H)$ ordered by subspace inclusion. -/
instance instSubobjectCategory : SubobjectCategory (FinDimSubspaceCat 𝕜 H) where
  subLE M N := M.toSubmodule ≤ N.toSubmodule
  subLE_refl _ := le_rfl
  subLE_trans h₁ h₂ := h₁.trans h₂
  subLE_antisymm h₁ h₂ := FinDimSubspaceCat.ext (le_antisymm h₁ h₂)
  incl h := Submodule.inclusion h
  incl_refl _ := LinearMap.ext fun _ ↦ rfl
  incl_comp _ _ := LinearMap.ext fun _ ↦ rfl
  mono_incl h := ⟨fun {_} _ _ hEq ↦ LinearMap.ext fun x ↦ by
    have hx := congrArg (fun φ : _ ⟶ _ ↦ (hom φ x : H)) hEq
    exact Subtype.ext hx⟩
  incl_of_comp {L M N} hab hcb k hEq := by
    refine ⟨fun x hx ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
    · have hk := congrArg (fun φ : L ⟶ M ↦ (hom φ ⟨x, hx⟩ : H)) hEq
      change (hom k ⟨x, hx⟩ : H) = x at hk
      rw [← hk]
      exact (hom k ⟨x, hx⟩).2
    · exact Subtype.ext (congrArg (fun φ : L ⟶ M ↦ (hom φ x : H)) hEq)

@[simp, grind =]
theorem subLE_iff {M N : FinDimSubspaceCat 𝕜 H} :
    subLE M N ↔ M.toSubmodule ≤ N.toSubmodule := Iff.rfl

@[simp, grind =]
theorem incl_apply_coe {M N : FinDimSubspaceCat 𝕜 H} (h : subLE M N) (x : M.toSubmodule) :
    (hom (incl h : M ⟶ N) x : H) = (x : H) := rfl

/-- A surjective morphism in `FinDimSubspaceCat 𝕜 H` is an epimorphism. -/
theorem epi_of_surjective {M N : FinDimSubspaceCat 𝕜 H} {f : M ⟶ N}
    (hf : Function.Surjective (hom f)) : Epi f :=
  ⟨fun {P} g₁ g₂ hEq ↦ hom_ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun φ : M ⟶ P ↦ hom φ x) hEq⟩

end CategoryAndSubobjects

section SpanSingleton

/-- Span of a single vector `x : H` viewed as an object of `FinDimSubspaceCat 𝕜 H`. -/
@[expose] def spanSingleton (𝕜 : Type*) {H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
    (x : H) : FinDimSubspaceCat 𝕜 H :=
  ⟨Submodule.span 𝕜 {x}, FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x)⟩

@[simp]
theorem mem_spanSingleton_self {𝕜' : Type*} {H' : Type*} [Field 𝕜'] [AddCommGroup H']
    [Module 𝕜' H'] (x : H') : x ∈ (spanSingleton 𝕜' x).toSubmodule :=
  Submodule.mem_span_singleton_self x

end SpanSingleton

end FinDimSubspaceCat

end FinDimSubspaceCatSection
attribute [local instance] FinDimSubspaceCat.finiteDimensional

/-! ### 2. Semigroup $\mathcal{S}'$ and Non-Unital Subalgebra $\mathcal{S}$ -/

section OperatorCarriers

/-- Semigroup $\mathcal{S}'$ of all finite-rank $\mathbf{K}$-linear endomorphisms on $H$,
equipped with standard function composition `g ∘ₗ f` as `*`. -/
@[ext]
structure FiniteRankLinearOp (𝕜 : Type*) (H : Type*)
    [Field 𝕜] [AddCommGroup H] [Module 𝕜 H] where
  /-- Underlying linear endomorphism on `H`. -/
  toLinearMap : H →ₗ[𝕜] H
  /-- Finite-range witness. -/
  hasFiniteRange : toLinearMap.HasFiniteRange

namespace FiniteRankLinearOp

section AlgebraicStructure

variable {𝕜 : Type*} {H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]

instance instCoeFun : CoeFun (FiniteRankLinearOp 𝕜 H) (fun _ ↦ H → H) where
  coe T := T.toLinearMap

instance instNonUnitalRing : NonUnitalRing (FiniteRankLinearOp 𝕜 H) where
  zero := ⟨0, LinearMap.hasFiniteRange_iff_range.mpr
    (by rw [LinearMap.range_zero]; exact Submodule.fg_bot)⟩
  add T₁ T₂ := ⟨T₁.toLinearMap + T₂.toLinearMap, T₁.hasFiniteRange.add T₂.hasFiniteRange⟩
  neg T := ⟨-T.toLinearMap, T.hasFiniteRange.neg⟩
  sub T₁ T₂ := ⟨T₁.toLinearMap - T₂.toLinearMap, by
    rw [sub_eq_add_neg]; exact T₁.hasFiniteRange.add T₂.hasFiniteRange.neg⟩
  nsmul n T := ⟨n • T.toLinearMap, by
    rw [LinearMap.hasFiniteRange_iff_range]
    have _ : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
      Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp T.hasFiniteRange)
    have hle : LinearMap.range (n • T.toLinearMap) ≤ LinearMap.range T.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨n • x, by simp⟩
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)⟩
  zsmul z T := ⟨z • T.toLinearMap, by
    rw [LinearMap.hasFiniteRange_iff_range]
    have _ : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
      Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp T.hasFiniteRange)
    have hle : LinearMap.range (z • T.toLinearMap) ≤ LinearMap.range T.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨z • x, by simp⟩
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)⟩
  mul T₁ T₂ := ⟨T₁.toLinearMap.comp T₂.toLinearMap, T₂.hasFiniteRange.comp_left _⟩
  nsmul_zero T := FiniteRankLinearOp.ext (zero_nsmul T.toLinearMap)
  nsmul_succ n T := FiniteRankLinearOp.ext (succ_nsmul T.toLinearMap n)
  zsmul_zero' T := FiniteRankLinearOp.ext (zero_zsmul T.toLinearMap)
  zsmul_succ' n T := FiniteRankLinearOp.ext (LinearMap.ext fun x ↦ by
    change (Int.ofNat n.succ • T.toLinearMap) x =
      (Int.ofNat n • T.toLinearMap + T.toLinearMap) x
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul])
  zsmul_neg' n T := FiniteRankLinearOp.ext (LinearMap.ext fun x ↦ by
    change (Int.negSucc n • T.toLinearMap) x = (-(Int.ofNat n.succ • T.toLinearMap)) x
    simp only [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  zero_add T := FiniteRankLinearOp.ext (zero_add T.toLinearMap)
  add_zero T := FiniteRankLinearOp.ext (add_zero T.toLinearMap)
  add_assoc T₁ T₂ T₃ := FiniteRankLinearOp.ext (add_assoc _ _ _)
  add_comm T₁ T₂ := FiniteRankLinearOp.ext (add_comm _ _)
  neg_add_cancel T := FiniteRankLinearOp.ext (neg_add_cancel T.toLinearMap)
  sub_eq_add_neg T₁ T₂ := FiniteRankLinearOp.ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := FiniteRankLinearOp.ext (LinearMap.comp_assoc _ _ _)
  zero_mul _ := FiniteRankLinearOp.ext (LinearMap.ext fun _ ↦ rfl)
  mul_zero T := FiniteRankLinearOp.ext (LinearMap.ext fun _ ↦ T.toLinearMap.map_zero)
  left_distrib _ _ _ := FiniteRankLinearOp.ext (LinearMap.comp_add _ _ _)
  right_distrib _ _ _ := FiniteRankLinearOp.ext (LinearMap.add_comp _ _ _)

instance instSMul : SMul 𝕜 (FiniteRankLinearOp 𝕜 H) where
  smul c T := ⟨c • T.toLinearMap, by
    rw [LinearMap.hasFiniteRange_iff_range]
    have _ : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
      Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp T.hasFiniteRange)
    have hle : LinearMap.range (c • T.toLinearMap) ≤ LinearMap.range T.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨c • x, by simp⟩
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)⟩

@[simp, grind =]
theorem zero_toLinearMap : (0 : FiniteRankLinearOp 𝕜 H).toLinearMap = 0 := rfl

@[simp, grind =]
theorem add_toLinearMap (T₁ T₂ : FiniteRankLinearOp 𝕜 H) :
    (T₁ + T₂).toLinearMap = T₁.toLinearMap + T₂.toLinearMap := rfl

@[simp, grind =]
theorem neg_toLinearMap (T : FiniteRankLinearOp 𝕜 H) :
    (-T).toLinearMap = -T.toLinearMap := rfl

@[simp, grind =]
theorem smul_toLinearMap (c : 𝕜) (T : FiniteRankLinearOp 𝕜 H) :
    (c • T).toLinearMap = c • T.toLinearMap := rfl

@[simp, grind =]
theorem mul_toLinearMap (T₁ T₂ : FiniteRankLinearOp 𝕜 H) :
    (T₁ * T₂).toLinearMap = T₁.toLinearMap.comp T₂.toLinearMap := rfl

@[simp, grind =]
theorem mul_apply (T₁ T₂ : FiniteRankLinearOp 𝕜 H) (x : H) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

instance instModule : Module 𝕜 (FiniteRankLinearOp 𝕜 H) :=
  Function.Injective.module 𝕜
    ⟨⟨FiniteRankLinearOp.toLinearMap, zero_toLinearMap⟩, add_toLinearMap⟩
    (fun _ _ h ↦ FiniteRankLinearOp.ext h) smul_toLinearMap

end AlgebraicStructure

end FiniteRankLinearOp

/-- Non-unital normed algebra $\mathcal{S}$ of bounded finite-rank operators on $H$, defined from
`ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H`. -/
@[expose] def finiteRankSubalgebra (𝕜 : Type*) (H : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] :
    NonUnitalSubalgebra 𝕜 (H →L[𝕜] H) where
  carrier := (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H))
  zero_mem' := (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H).zero_mem
  add_mem' h₁ h₂ := (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H).add_mem h₁ h₂
  mul_mem' h₁ _ := (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H).mul_mem_right _ _ h₁
  smul_mem' c {T} hT := by
    change (c • T) ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H
    change T ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H at hT
    rw [ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff] at hT ⊢
    change (c • T.toLinearMap).HasFiniteRange
    have hc : c • T.toLinearMap = (c • (LinearMap.id : H →ₗ[𝕜] H)).comp T.toLinearMap := by
      ext x; simp
    rw [hc]
    exact hT.comp_left _

@[simp, grind =]
theorem mem_finiteRankSubalgebra_iff {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {T : H →L[𝕜] H} :
    T ∈ finiteRankSubalgebra 𝕜 H ↔ (T : H →ₗ[𝕜] H).HasFiniteRange :=
  ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff

/-- Embed a bounded finite-rank operator `T : finiteRankSubalgebra 𝕜 H` into
`FiniteRankLinearOp 𝕜 H`. -/
@[expose] def toFiniteRankLinearOp {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (T : finiteRankSubalgebra 𝕜 H) :
    FiniteRankLinearOp 𝕜 H :=
  ⟨(T : H →L[𝕜] H).toLinearMap, mem_finiteRankSubalgebra_iff.mp T.2⟩

@[simp, grind =]
theorem toFiniteRankLinearOp_toLinearMap {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (T : finiteRankSubalgebra 𝕜 H) :
    (toFiniteRankLinearOp T).toLinearMap = ((T : H →L[𝕜] H) : H →ₗ[𝕜] H) := rfl

theorem toFiniteRankLinearOp_injective {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] :
    Function.Injective (toFiniteRankLinearOp (𝕜 := 𝕜) (H := H)) := by
  intro T₁ T₂ h
  apply Subtype.ext
  ext x
  exact congrArg (fun φ : FiniteRankLinearOp 𝕜 H ↦ φ x) h

@[simp]
theorem toFiniteRankLinearOp_zero {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] :
    toFiniteRankLinearOp (0 : finiteRankSubalgebra 𝕜 H) = 0 :=
  FiniteRankLinearOp.ext (LinearMap.ext fun _ ↦ rfl)

@[simp]
theorem toFiniteRankLinearOp_add {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    toFiniteRankLinearOp (T₁ + T₂) = toFiniteRankLinearOp T₁ + toFiniteRankLinearOp T₂ :=
  FiniteRankLinearOp.ext (LinearMap.ext fun _ ↦ rfl)

@[simp]
theorem toFiniteRankLinearOp_smul {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (c : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    toFiniteRankLinearOp (c • T) = c • toFiniteRankLinearOp T :=
  FiniteRankLinearOp.ext (LinearMap.ext fun _ ↦ rfl)

@[simp]
theorem toFiniteRankLinearOp_mul {𝕜 : Type*} {H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    toFiniteRankLinearOp (T₁ * T₂) = toFiniteRankLinearOp T₁ * toFiniteRankLinearOp T₂ :=
  FiniteRankLinearOp.ext (LinearMap.ext fun _ ↦ rfl)

end OperatorCarriers

/-! ### 3. Normal Cones $\gamma^T$, Normal Category Structure, and $\mathcal{S}'$ Isomorphism -/

section NormalStructureAndCones

section HilbertProjections

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Orthogonal projection `P_M` onto `M : FinDimSubspaceCat 𝕜 H` inside `finiteRankSubalgebra 𝕜 H`.
-/
@[expose] noncomputable def starProjSubalgebra (M : FinDimSubspaceCat 𝕜 H) :
    finiteRankSubalgebra 𝕜 H :=
  ⟨M.toSubmodule.starProjection, by
    rw [mem_finiteRankSubalgebra_iff, LinearMap.hasFiniteRange_iff_range]
    change (LinearMap.range (M.toSubmodule.starProjection : H →ₗ[𝕜] H)).FG
    rw [Submodule.range_starProjection]
    exact Module.Finite.iff_fg.mp inferInstance⟩

@[simp, grind =]
theorem coe_starProjSubalgebra (M : FinDimSubspaceCat 𝕜 H) :
    (starProjSubalgebra M : H →L[𝕜] H) = M.toSubmodule.starProjection := rfl

/-- Orthogonal projection `P_M` onto `M : FinDimSubspaceCat 𝕜 H` as a `FiniteRankLinearOp`. -/
@[expose] noncomputable def starProjLinearOp (M : FinDimSubspaceCat 𝕜 H) :
    FiniteRankLinearOp 𝕜 H :=
  toFiniteRankLinearOp (starProjSubalgebra M)

@[simp, grind =]
theorem starProjLinearOp_apply (M : FinDimSubspaceCat 𝕜 H) (x : H) :
    starProjLinearOp M x = M.toSubmodule.starProjection x := rfl

theorem isIdempotentElem_starProjSubalgebra (M : FinDimSubspaceCat 𝕜 H) :
    IsIdempotentElem (starProjSubalgebra M) := by
  apply Subtype.ext
  change M.toSubmodule.starProjection.comp M.toSubmodule.starProjection =
    M.toSubmodule.starProjection
  exact (Submodule.isIdempotentElem_starProjection M.toSubmodule).eq

theorem isIdempotentElem_starProjLinearOp (M : FinDimSubspaceCat 𝕜 H) :
    IsIdempotentElem (starProjLinearOp M) :=
  FiniteRankLinearOp.ext (LinearMap.ext fun x ↦ by
    change M.toSubmodule.starProjection (M.toSubmodule.starProjection x) =
      M.toSubmodule.starProjection x
    exact congrArg (fun φ : H →L[𝕜] H ↦ φ x)
      (Submodule.isIdempotentElem_starProjection M.toSubmodule).eq)

end HilbertProjections

section ConesAndEquivalence

variable {𝕜 : Type*} {H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]

/-- The finite-dimensional range subspace `R(T) : FinDimSubspaceCat 𝕜 H` of a finite-rank
operator `T : FiniteRankLinearOp 𝕜 H`. -/
@[expose] def projSubspace (T : FiniteRankLinearOp 𝕜 H) : FinDimSubspaceCat 𝕜 H :=
  ⟨LinearMap.range T.toLinearMap, Module.Finite.iff_fg.mpr
    (LinearMap.hasFiniteRange_iff_range.mp T.hasFiniteRange)⟩

@[simp, grind =]
theorem projSubspace_toSubmodule (T : FiniteRankLinearOp 𝕜 H) :
    (projSubspace T).toSubmodule = LinearMap.range T.toLinearMap := rfl

theorem exists_iso_subspace_of_finiteRank (T : FiniteRankLinearOp 𝕜 H) :
    ∃ M : FinDimSubspaceCat 𝕜 H,
      IsIso (show M ⟶ projSubspace T from
        T.toLinearMap.rangeRestrict.comp M.toSubmodule.subtype) := by
  classical
  let N := LinearMap.range T.toLinearMap
  have _ : FiniteDimensional 𝕜 N := Module.Finite.iff_fg.mpr
    (LinearMap.hasFiniteRange_iff_range.mp T.hasFiniteRange)
  let b := Module.finBasis 𝕜 N
  let n := Module.finrank 𝕜 N
  let pre : Fin n → H := fun i ↦ Classical.choose (b i).2
  have hpre : ∀ i : Fin n, T.toLinearMap (pre i) = (b i : H) := fun i ↦
    Classical.choose_spec (b i).2
  let Msub : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range pre)
  have _ : FiniteDimensional 𝕜 Msub :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range pre)
  let M : FinDimSubspaceCat 𝕜 H := ⟨Msub, inferInstance⟩
  let f : M ⟶ projSubspace T := T.toLinearMap.rangeRestrict.comp Msub.subtype
  have hsurj : Function.Surjective (FinDimSubspaceCat.hom f) := by
    intro y
    have hy : y = ∑ i : Fin n, b.repr y i • b i := (b.sum_repr y).symm
    refine ⟨⟨∑ i : Fin n, b.repr y i • pre i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩, ?_⟩
    apply Subtype.ext
    change T.toLinearMap (∑ i : Fin n, b.repr y i • pre i) = (y : H)
    rw [map_sum]
    simp_rw [map_smul, hpre]
    simpa using congrArg Subtype.val hy.symm
  have hinj : Function.Injective (FinDimSubspaceCat.hom f) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := 𝕜) (v := pre)).mp x.2
    have hsum : ∑ i : Fin n, c i • b i = 0 := by
      apply Subtype.ext
      have hx0 : T.toLinearMap x.1 = 0 := congrArg Subtype.val hx
      have hx1 : T.toLinearMap (∑ i : Fin n, c i • pre i) = 0 := by rw [hc]; exact hx0
      rw [map_sum] at hx1
      simp_rw [map_smul, hpre] at hx1
      simpa using hx1
    have hcoeff : ∀ i : Fin n, c i = 0 := fun i ↦
      (linearIndependent_iff'.mp b.linearIndependent Finset.univ c hsum) i (Finset.mem_univ i)
    apply Subtype.ext
    rw [← hc]
    simp [hcoeff]
  let e : M.toSubmodule ≃ₗ[𝕜] (projSubspace T).toSubmodule :=
    LinearEquiv.ofBijective (FinDimSubspaceCat.hom f) ⟨hinj, hsurj⟩
  exact ⟨M, ⟨⟨e.symm.toLinearMap, LinearMap.ext fun x ↦ e.left_inv x,
    LinearMap.ext fun y ↦ e.right_inv y⟩⟩⟩

/-- Normal cone $\gamma^T$ in $\mathscr{F}(H)$ induced by `T : FiniteRankLinearOp 𝕜 H`, with
vertex $R(T)$ and components $\gamma^T(M) = T|_M$. -/
@[expose] def coneOfFiniteRankOp (T : FiniteRankLinearOp 𝕜 H) : Cone (FinDimSubspaceCat 𝕜 H) where
  vertex := projSubspace T
  app M := T.toLinearMap.rangeRestrict.comp M.toSubmodule.subtype
  naturality' _ := LinearMap.ext fun _ ↦ rfl
  exists_isIso' := exists_iso_subspace_of_finiteRank T

@[simp, grind =]
theorem coneOfFiniteRankOp_vertex (T : FiniteRankLinearOp 𝕜 H) :
    (coneOfFiniteRankOp T).vertex = projSubspace T := rfl

theorem coneOfFiniteRankOp_app_apply_coe (T : FiniteRankLinearOp 𝕜 H)
    (M : FinDimSubspaceCat 𝕜 H) (x : M.toSubmodule) :
    (FinDimSubspaceCat.hom ((coneOfFiniteRankOp T).app M) x : H) = T x := rfl

theorem coneOfFiniteRankOp_injective :
    Function.Injective (coneOfFiniteRankOp (𝕜 := 𝕜) (H := H)) := by
  intro T₁ T₂ hEq
  ext x
  exact congrArg (fun γ : Cone (FinDimSubspaceCat 𝕜 H) ↦
    (FinDimSubspaceCat.hom (γ.app (FinDimSubspaceCat.spanSingleton 𝕜 x))
      ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩ : H)) hEq

/-- Recover the unique finite-rank linear endomorphism `T` inducing a cone
`γ : Cone (FinDimSubspaceCat 𝕜 H)` via `T x = γ(span {x})(x)`. -/
def finiteRankLinearOpOfCone (γ : Cone (FinDimSubspaceCat 𝕜 H)) : FiniteRankLinearOp 𝕜 H :=
  let eval : H → H := fun x ↦
    (FinDimSubspaceCat.hom (γ.app (FinDimSubspaceCat.spanSingleton 𝕜 x))
      ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩ : H)
  have heval_mem : ∀ {M : FinDimSubspaceCat 𝕜 H} {x : H} (hx : x ∈ M.toSubmodule),
      eval x = (FinDimSubspaceCat.hom (γ.app M) ⟨x, hx⟩ : H) := by
    intro M x hx
    have hle : subLE (FinDimSubspaceCat.spanSingleton 𝕜 x) M :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hnat := congrArg (fun φ : FinDimSubspaceCat.spanSingleton 𝕜 x ⟶ γ.vertex ↦
      (FinDimSubspaceCat.hom φ ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩ : H))
        (γ.naturality hle)
    exact hnat.symm
  let lin : H →ₗ[𝕜] H :=
    { toFun := eval
      map_add' := fun x y ↦ by
        let M : FinDimSubspaceCat 𝕜 H :=
          ⟨Submodule.span 𝕜 {x, y}, FiniteDimensional.span_of_finite 𝕜 (Set.toFinite {x, y})⟩
        have hx : x ∈ M.toSubmodule := Submodule.subset_span (by simp)
        have hy : y ∈ M.toSubmodule := Submodule.subset_span (by simp)
        have hxy : x + y ∈ M.toSubmodule := M.toSubmodule.add_mem hx hy
        rw [heval_mem hx, heval_mem hy, heval_mem hxy]
        have hm : (⟨x + y, hxy⟩ : M.toSubmodule) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hm, map_add]
        rfl
      map_smul' := fun c x ↦ by
        let M := FinDimSubspaceCat.spanSingleton 𝕜 x
        have hx : x ∈ M.toSubmodule := FinDimSubspaceCat.mem_spanSingleton_self x
        have hcx : c • x ∈ M.toSubmodule := M.toSubmodule.smul_mem c hx
        rw [heval_mem hx, heval_mem hcx]
        have hm : (⟨c • x, hcx⟩ : M.toSubmodule) = c • ⟨x, hx⟩ := rfl
        rw [hm, map_smul]
        rfl }
  ⟨lin, by
    rw [LinearMap.hasFiniteRange_iff_range]
    have hle : LinearMap.range lin ≤ γ.vertex.toSubmodule := by
      rintro _ ⟨x, rfl⟩
      exact (FinDimSubspaceCat.hom (γ.app (FinDimSubspaceCat.spanSingleton 𝕜 x))
        ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩).2
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)⟩

@[simp, grind =]
theorem finiteRankLinearOpOfCone_apply (γ : Cone (FinDimSubspaceCat 𝕜 H)) (x : H) :
    finiteRankLinearOpOfCone γ x =
      (FinDimSubspaceCat.hom (γ.app (FinDimSubspaceCat.spanSingleton 𝕜 x))
        ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩ : H) := by
  rfl

private theorem projSubspace_finiteRankLinearOpOfCone (γ : Cone (FinDimSubspaceCat 𝕜 H)) :
    projSubspace (finiteRankLinearOpOfCone γ) = γ.vertex := by
  apply FinDimSubspaceCat.ext
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (FinDimSubspaceCat.hom (γ.app (FinDimSubspaceCat.spanSingleton 𝕜 x))
      ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩ : H) ∈ γ.vertex.toSubmodule
    exact (FinDimSubspaceCat.hom (γ.app (FinDimSubspaceCat.spanSingleton 𝕜 x))
      ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩).2
  · intro y hy
    obtain ⟨M, hIso⟩ := γ.exists_isIso
    let _ := hIso
    let u := asIso (γ.app M)
    let m : M.toSubmodule := FinDimSubspaceCat.hom u.inv ⟨y, hy⟩
    refine ⟨(m : H), ?_⟩
    have hm_val : (FinDimSubspaceCat.hom u.hom m : H) = y :=
      congrArg Subtype.val (congrArg (fun φ : γ.vertex ⟶ γ.vertex ↦
        FinDimSubspaceCat.hom φ ⟨y, hy⟩) u.inv_hom_id)
    have hle : subLE (FinDimSubspaceCat.spanSingleton 𝕜 (m : H)) M :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m.2)
    have hnat := congrArg (fun φ : FinDimSubspaceCat.spanSingleton 𝕜 (m : H) ⟶ γ.vertex ↦
      (FinDimSubspaceCat.hom φ ⟨(m : H), FinDimSubspaceCat.mem_spanSingleton_self _⟩ : H))
        (γ.naturality hle)
    exact (finiteRankLinearOpOfCone_apply γ m).trans ((hnat.symm).trans hm_val)

@[simp]
theorem coneOfFiniteRankOp_finiteRankLinearOpOfCone (γ : Cone (FinDimSubspaceCat 𝕜 H)) :
    coneOfFiniteRankOp (finiteRankLinearOpOfCone γ) = γ := by
  have hv : (coneOfFiniteRankOp (finiteRankLinearOpOfCone γ)).vertex = γ.vertex :=
    projSubspace_finiteRankLinearOpOfCone γ
  refine Cone.ext_of_vertex_eq hv fun M ↦ ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [FinDimSubspaceCat.comp_apply, FinDimSubspaceCat.eqToHom_apply_coe,
    coneOfFiniteRankOp_app_apply_coe, finiteRankLinearOpOfCone_apply]
  have hle : subLE (FinDimSubspaceCat.spanSingleton 𝕜 (x : H)) M :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2)
  exact (congrArg (fun φ : FinDimSubspaceCat.spanSingleton 𝕜 (x : H) ⟶ γ.vertex ↦
    (FinDimSubspaceCat.hom φ ⟨(x : H), FinDimSubspaceCat.mem_spanSingleton_self _⟩ : H))
      (γ.naturality hle)).symm

@[simp]
theorem finiteRankLinearOpOfCone_coneOfFiniteRankOp (T : FiniteRankLinearOp 𝕜 H) :
    finiteRankLinearOpOfCone (coneOfFiniteRankOp T) = T :=
  coneOfFiniteRankOp_injective (coneOfFiniteRankOp_finiteRankLinearOpOfCone _)

end ConesAndEquivalence

end NormalStructureAndCones

/-! ### 4. `NormalCategory` Instance on $\mathscr{F}(H)$ and Semigroup Isomorphism -/

section NormalCategoryInstance

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

noncomputable instance FinDimSubspaceCat.instNormalCategory :
    NormalCategory (FinDimSubspaceCat 𝕜 H) where
  toSubobjectCategory := FinDimSubspaceCat.instSubobjectCategory
  split_incl {M N} h := by
    let _ : M.toSubmodule.HasOrthogonalProjection := inferInstance
    let q : N ⟶ M := M.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp N.toSubmodule.subtype
    refine ⟨q, LinearMap.ext fun x ↦ ?_⟩
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  has_normal_fac {M N} f := by
    let f' : M.toSubmodule →ₗ[𝕜] N.toSubmodule := f
    let eSub : Submodule 𝕜 M.toSubmodule := (LinearMap.ker f')ᗮ
    let _ : eSub.HasOrthogonalProjection := inferInstance
    let eMod : Submodule 𝕜 H := Submodule.map M.toSubmodule.subtype eSub
    let e : FinDimSubspaceCat 𝕜 H := ⟨eMod, inferInstance⟩
    let dMod : Submodule 𝕜 H := Submodule.map N.toSubmodule.subtype (LinearMap.range f')
    let d : FinDimSubspaceCat 𝕜 H := ⟨dMod, inferInstance⟩
    have hex : subLE e M := by
      rintro _ ⟨m, _, rfl⟩; exact m.2
    have hdy : subLE d N := by
      rintro _ ⟨n, _, rfl⟩; exact n.2
    let eMap : eSub →ₗ[𝕜] e.toSubmodule :=
      (M.toSubmodule.subtype.domRestrict eSub).codRestrict eMod fun m ↦ ⟨m.1, m.2, rfl⟩
    let eEquiv : eSub ≃ₗ[𝕜] e.toSubmodule :=
      LinearEquiv.ofBijective eMap
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : e.toSubmodule ↦ (z : H)) h)),
          fun ⟨y, ⟨m, hm, hm_eq⟩⟩ ↦ ⟨⟨m, hm⟩, Subtype.ext hm_eq⟩⟩
    have heEquiv_apply : ∀ z : eSub, (eEquiv z : H) = (z.1 : H) := fun _ ↦ rfl
    let q : M ⟶ e := eEquiv.toLinearMap.comp eSub.orthogonalProjectionOnto.toLinearMap
    have hq_ret : IsRetraction q := ⟨hex, LinearMap.ext fun y ↦ by
      have hy_e : (⟨y.1, hex y.2⟩ : M.toSubmodule) ∈ eSub := by
        obtain ⟨m, hm, hm_eq⟩ := y.2
        have hmeq : m = ⟨y.1, hex y.2⟩ := Subtype.ext hm_eq
        rwa [← hmeq]
      apply Subtype.ext
      change ((eEquiv (eSub.orthogonalProjectionOnto ⟨y.1, hex y.2⟩)) : H) = (y : H)
      rw [heEquiv_apply]
      exact congrArg (fun w : eSub ↦ (w.1 : H))
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          (⟨⟨y.1, hex y.2⟩, hy_e⟩ : eSub))⟩
    let dMap : LinearMap.range f' →ₗ[𝕜] d.toSubmodule :=
      (N.toSubmodule.subtype.domRestrict (LinearMap.range f')).codRestrict dMod
        fun n ↦ ⟨n.1, n.2, rfl⟩
    let dEquiv : LinearMap.range f' ≃ₗ[𝕜] d.toSubmodule :=
      LinearEquiv.ofBijective dMap
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : d.toSubmodule ↦ (z : H)) h)),
          fun ⟨y, ⟨n, hn, hn_eq⟩⟩ ↦ ⟨⟨n, hn⟩, Subtype.ext hn_eq⟩⟩
    let uFun : e.toSubmodule →ₗ[𝕜] d.toSubmodule :=
      dEquiv.toLinearMap.comp ((f'.rangeRestrict).comp
        (eSub.subtype.comp eEquiv.symm.toLinearMap))
    have hu_inj : Function.Injective uFun := by
      intro x₁ x₂ h
      have h' : f' (eEquiv.symm x₁).1 = f' (eEquiv.symm x₂).1 := by
        have hv := congrArg (fun w : d.toSubmodule ↦ (w : H)) h
        exact Subtype.ext hv
      have hker : (eEquiv.symm x₁).1 - (eEquiv.symm x₂).1 ∈ LinearMap.ker f' := by
        rw [LinearMap.mem_ker, map_sub, h', sub_self]
      have hesub : (eEquiv.symm x₁).1 - (eEquiv.symm x₂).1 ∈ eSub :=
        eSub.sub_mem (eEquiv.symm x₁).2 (eEquiv.symm x₂).2
      have hzero : (eEquiv.symm x₁).1 - (eEquiv.symm x₂).1 = 0 := by
        have hbot : LinearMap.ker f' ⊓ eSub = ⊥ := Submodule.inf_orthogonal_eq_bot _
        have hmem : (eEquiv.symm x₁).1 - (eEquiv.symm x₂).1 ∈ LinearMap.ker f' ⊓ eSub :=
          Submodule.mem_inf.mpr ⟨hker, hesub⟩
        rwa [hbot, Submodule.mem_bot] at hmem
      have hsymm : eEquiv.symm x₁ = eEquiv.symm x₂ :=
        Subtype.ext (sub_eq_zero.mp hzero)
      exact eEquiv.symm.injective hsymm
    have hu_surj : Function.Surjective uFun := by
      rintro y
      have hy_mem : (dEquiv.symm y).1 ∈ LinearMap.range f' := (dEquiv.symm y).2
      obtain ⟨m, hm⟩ := hy_mem
      have horth : m - (eSub.orthogonalProjectionOnto m : M.toSubmodule) ∈ LinearMap.ker f' := by
        have hsub : m - eSub.starProjection m ∈ eSubᗮ :=
          Submodule.sub_starProjection_mem_orthogonal m
        have hcoe : (eSub.orthogonalProjectionOnto m : M.toSubmodule) = eSub.starProjection m :=
          Submodule.coe_orthogonalProjectionOnto_apply eSub m
        simp [eSub, hcoe]
      have hfx : f' (eSub.orthogonalProjectionOnto m : M.toSubmodule) = f' m := by
        rw [← sub_eq_zero, ← map_sub]
        exact neg_sub m (eSub.orthogonalProjectionOnto m : M.toSubmodule) ▸
          (LinearMap.ker f').neg_mem horth
      refine ⟨eEquiv (eSub.orthogonalProjectionOnto m), ?_⟩
      apply Subtype.ext
      have h1 : (uFun (eEquiv (eSub.orthogonalProjectionOnto m)) : H) =
          (f' (eSub.orthogonalProjectionOnto m : M.toSubmodule) : H) := by
        change (dEquiv (f'.rangeRestrict
            (eEquiv.symm (eEquiv (eSub.orthogonalProjectionOnto m))).1) : H) = _
        rw [eEquiv.symm_apply_apply]
        rfl
      have h2 : (y : H) = (f' m : H) := by
        have hdd := congrArg (fun w : d.toSubmodule ↦ (w : H)) (dEquiv.apply_symm_apply y)
        change ((dEquiv (dEquiv.symm y) : d.toSubmodule) : H) = (y : H) at hdd
        rw [← hdd]
        exact congrArg (fun z : N.toSubmodule ↦ (z : H)) hm.symm
      rw [h1, hfx, ← h2]
    let uEquiv : e.toSubmodule ≃ₗ[𝕜] d.toSubmodule :=
      LinearEquiv.ofBijective uFun ⟨hu_inj, hu_surj⟩
    refine ⟨e, d, q, uEquiv.toLinearMap, hdy, hq_ret,
      ⟨⟨uEquiv.symm.toLinearMap, LinearMap.ext fun x ↦ uEquiv.left_inv x,
        LinearMap.ext fun y ↦ uEquiv.right_inv y⟩⟩, LinearMap.ext fun m ↦ ?_⟩
    apply Subtype.ext
    have horth : m - (eSub.orthogonalProjectionOnto m : M.toSubmodule) ∈ LinearMap.ker f' := by
      have hsub : m - eSub.starProjection m ∈ eSubᗮ := Submodule.sub_starProjection_mem_orthogonal m
      have hcoe : (eSub.orthogonalProjectionOnto m : M.toSubmodule) = eSub.starProjection m :=
        Submodule.coe_orthogonalProjectionOnto_apply eSub m
      simp [eSub, hcoe]
    have hfx : f' (eEquiv.symm (FinDimSubspaceCat.hom q m) : M.toSubmodule) = f' m := by
      have hq_val : eEquiv.symm (FinDimSubspaceCat.hom q m) = eSub.orthogonalProjectionOnto m :=
        eEquiv.symm_apply_apply _
      rw [hq_val, ← sub_eq_zero, ← map_sub]
      exact neg_sub m (eSub.orthogonalProjectionOnto m : M.toSubmodule) ▸
        (LinearMap.ker f').neg_mem horth
    change (f' m : H) = (f' (eEquiv.symm (FinDimSubspaceCat.hom q m)).1 : H)
    exact congrArg Subtype.val hfx.symm
  exists_idempotent_cone M := by
    let ε := coneOfFiniteRankOp (starProjLinearOp M)
    have hεv : ε.vertex = M := FinDimSubspaceCat.ext (by
      simp [ε, projSubspace, starProjLinearOp, Submodule.range_starProjection])
    refine ⟨ε, hεv, LinearMap.ext fun x ↦ ?_⟩
    apply Subtype.ext
    change (FinDimSubspaceCat.hom (ε.app ε.vertex) x : H) = (x : H)
    rw [coneOfFiniteRankOp_app_apply_coe, starProjLinearOp_apply]
    have hxM : (x : H) ∈ M.toSubmodule := by
      have hxm := x.2
      rw [← hεv]
      exact hxm
    exact M.toSubmodule.starProjection_eq_self_iff.mpr hxM

@[simp]
theorem coneOfFiniteRankOp_mul (T₁ T₂ : FiniteRankLinearOp 𝕜 H) :
    coneOfFiniteRankOp T₁ * coneOfFiniteRankOp T₂ = coneOfFiniteRankOp (T₂ * T₁) := by
  have hle : subLE (projSubspace (T₂ * T₁)) (projSubspace T₂) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T₁ x, rfl⟩
  let q : projSubspace T₁ ⟶ projSubspace (T₂ * T₁) :=
    { toFun := fun y ↦ ⟨T₂ y.1, by
        obtain ⟨x, hx⟩ := y.2
        exact ⟨x, by change T₂ (T₁ x) = T₂ y.1; rw [← hx]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (T₂.toLinearMap.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (T₂.toLinearMap.map_smul _ _) }
  have hq_surj : Function.Surjective (FinDimSubspaceCat.hom q) := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    exact ⟨⟨T₁ x, ⟨x, rfl⟩⟩, Subtype.ext rfl⟩
  have hq_epi : Epi q := FinDimSubspaceCat.epi_of_surjective hq_surj
  have hfac : q ≫ incl hle = (coneOfFiniteRankOp T₂).app (coneOfFiniteRankOp T₁).vertex :=
    LinearMap.ext fun _ ↦ Subtype.ext rfl
  have him : im ((coneOfFiniteRankOp T₂).app (coneOfFiniteRankOp T₁).vertex) =
      projSubspace (T₂ * T₁) :=
    @im_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq_epi hle hfac
  have hepi : epiPart ((coneOfFiniteRankOp T₂).app (coneOfFiniteRankOp T₁).vertex) ≫
      eqToHom him = q :=
    @epiPart_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq_epi hle hfac
  refine Cone.ext_of_vertex_eq him fun M ↦ ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (FinDimSubspaceCat.hom (((coneOfFiniteRankOp T₁).app M ≫
      epiPart ((coneOfFiniteRankOp T₂).app (coneOfFiniteRankOp T₁).vertex)) ≫
      eqToHom him) x : H) = (T₂ * T₁) x
  rw [Category.assoc, hepi]
  rfl

/-- Isomorphism $T\mathscr{F}(H) \cong (\mathcal{S}')^{\mathrm{op}}$ of cone and finite-rank
operator semigroups (`sn-article.tex:147–149`). -/
noncomputable def coneEquivFiniteRankLinearOp :
    Cone (FinDimSubspaceCat 𝕜 H) ≃* (FiniteRankLinearOp 𝕜 H)ᵐᵒᵖ where
  toFun γ := MulOpposite.op (finiteRankLinearOpOfCone γ)
  invFun T := coneOfFiniteRankOp T.unop
  left_inv γ := coneOfFiniteRankOp_finiteRankLinearOpOfCone γ
  right_inv T := MulOpposite.unop_injective (finiteRankLinearOpOfCone_coneOfFiniteRankOp T.unop)
  map_mul' γ₁ γ₂ := by
    have h₁ : γ₁ = coneOfFiniteRankOp (finiteRankLinearOpOfCone γ₁) :=
      (coneOfFiniteRankOp_finiteRankLinearOpOfCone γ₁).symm
    have h₂ : γ₂ = coneOfFiniteRankOp (finiteRankLinearOpOfCone γ₂) :=
      (coneOfFiniteRankOp_finiteRankLinearOpOfCone γ₂).symm
    rw [h₁, h₂, coneOfFiniteRankOp_mul, finiteRankLinearOpOfCone_coneOfFiniteRankOp]
    simp

@[simp, grind =]
theorem coneEquivFiniteRankLinearOp_apply (γ : Cone (FinDimSubspaceCat 𝕜 H)) :
    coneEquivFiniteRankLinearOp γ = MulOpposite.op (finiteRankLinearOpOfCone γ) := by
  rfl

@[simp, grind =]
theorem coneEquivFiniteRankLinearOp_symm_apply (T : (FiniteRankLinearOp 𝕜 H)ᵐᵒᵖ) :
    coneEquivFiniteRankLinearOp.symm T = coneOfFiniteRankOp T.unop := by
  rfl

theorem isIdempotentElem_coneOfFiniteRankOp_iff (T : FiniteRankLinearOp 𝕜 H) :
    IsIdempotentElem (coneOfFiniteRankOp T) ↔ IsIdempotentElem T := by
  constructor
  · intro h
    change coneOfFiniteRankOp T * coneOfFiniteRankOp T = coneOfFiniteRankOp T at h
    rw [coneOfFiniteRankOp_mul] at h
    exact coneOfFiniteRankOp_injective h
  · intro h
    change coneOfFiniteRankOp T * coneOfFiniteRankOp T = coneOfFiniteRankOp T
    rw [coneOfFiniteRankOp_mul, h.eq]

/-- `FiniteRankLinearOp 𝕜 H` is von Neumann regular (transferred from `Cone (FinDimSubspaceCat)`).
-/
noncomputable instance FiniteRankLinearOp.instIsRegularSemigroup :
    IsRegularSemigroup (FiniteRankLinearOp 𝕜 H) where
  isRegular T := by
    obtain ⟨δ, hδ⟩ := isRegular_cone (C := FinDimSubspaceCat 𝕜 H) (coneOfFiniteRankOp T)
    refine ⟨finiteRankLinearOpOfCone δ, ?_⟩
    apply coneOfFiniteRankOp_injective
    have hδ' : coneOfFiniteRankOp (finiteRankLinearOpOfCone δ) = δ :=
      coneOfFiniteRankOp_finiteRankLinearOpOfCone δ
    calc coneOfFiniteRankOp (T * finiteRankLinearOpOfCone δ * T)
        = coneOfFiniteRankOp T * coneOfFiniteRankOp (finiteRankLinearOpOfCone δ) *
            coneOfFiniteRankOp T := by
          rw [coneOfFiniteRankOp_mul, coneOfFiniteRankOp_mul, mul_assoc]
      _ = coneOfFiniteRankOp T * δ * coneOfFiniteRankOp T := by rw [hδ']
      _ = coneOfFiniteRankOp T := hδ

/-! ### 5. $H$-Functor $H(\gamma^P, -)$ and $\mu_{T^*}$ Natural Transformations -/

/-- Lift a morphism `A : projSubspace P ⟶ M` along `P` to a finite-rank operator
`x ↦ (A ⟨P x, ...⟩ : H)` (`P A P_M` in left-to-right paper notation). -/
@[expose] def liftFinDimHom (P : FiniteRankLinearOp 𝕜 H) (M : FinDimSubspaceCat 𝕜 H)
    (A : projSubspace P ⟶ M) : FiniteRankLinearOp 𝕜 H :=
  ⟨M.toSubmodule.subtype.comp ((FinDimSubspaceCat.hom A).comp P.toLinearMap.rangeRestrict),
    by
      rw [LinearMap.hasFiniteRange_iff_range]
      have hle : LinearMap.range (M.toSubmodule.subtype.comp
          ((FinDimSubspaceCat.hom A).comp P.toLinearMap.rangeRestrict)) ≤ M.toSubmodule := by
        rintro _ ⟨x, rfl⟩
        exact (FinDimSubspaceCat.hom A ⟨P x, ⟨x, rfl⟩⟩).2
      exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)⟩

@[simp, grind =]
theorem liftFinDimHom_apply (P : FiniteRankLinearOp 𝕜 H) (M : FinDimSubspaceCat 𝕜 H)
    (A : projSubspace P ⟶ M) (x : H) :
    liftFinDimHom P M A x =
      (FinDimSubspaceCat.hom A (⟨P x, ⟨x, rfl⟩⟩ : (projSubspace P).toSubmodule) : H) := rfl

theorem liftFinDimHom_mul_of_isIdempotentElem {P : FiniteRankLinearOp 𝕜 H}
    (hP : IsIdempotentElem P) (M : FinDimSubspaceCat 𝕜 H) (A : projSubspace P ⟶ M) :
    liftFinDimHom P M A * P = liftFinDimHom P M A := by
  ext x
  have hx : P (P x) = P x := congrArg (fun φ : FiniteRankLinearOp 𝕜 H ↦ φ x) hP.eq
  simp [hx]

theorem coneOfFiniteRankOp_liftFinDimHom_mem {P : FiniteRankLinearOp 𝕜 H}
    (hP : IsIdempotentElem P) (M : FinDimSubspaceCat 𝕜 H) (A : projSubspace P ⟶ M) :
    coneOfFiniteRankOp (liftFinDimHom P M A) ∈
      (NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P).mpr hP)).carrier M := by
  rw [NormalDual.mkObj_carrier, Set.mem_ofPred_eq]
  refine ⟨?_, fun _ ⟨x, hx⟩ ↦ hx ▸ (FinDimSubspaceCat.hom A _).2⟩
  have hmul : coneOfFiniteRankOp P * coneOfFiniteRankOp (liftFinDimHom P M A) =
      coneOfFiniteRankOp (liftFinDimHom P M A) := by
    rw [coneOfFiniteRankOp_mul, liftFinDimHom_mul_of_isIdempotentElem hP]
  exact hmul ▸ greenRLE_mul_right _ _

theorem mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp {P : FiniteRankLinearOp 𝕜 H}
    (hP : IsIdempotentElem P) {M : FinDimSubspaceCat 𝕜 H} {γ : Cone (FinDimSubspaceCat 𝕜 H)} :
    γ ∈ (NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P).mpr hP)).carrier M ↔
      ∃ A : projSubspace P ⟶ M, γ = coneOfFiniteRankOp (liftFinDimHom P M A) := by
  constructor
  · intro hmem
    rw [NormalDual.mkObj_carrier, Set.mem_ofPred_eq] at hmem
    let A : projSubspace P ⟶ M := γ.app (projSubspace P) ≫ incl hmem.2
    refine ⟨A, ?_⟩
    obtain ⟨hEpi, hγ_eq⟩ := (cone_greenRLE_of_isIdempotentElem
      ((isIdempotentElem_coneOfFiniteRankOp_iff P).mpr hP)).mp hmem.1
    rw [← coneOfFiniteRankOp_finiteRankLinearOpOfCone γ]
    congr 1
    ext x
    rw [liftFinDimHom_apply, finiteRankLinearOpOfCone_apply]
    have happ_x := congrArg (fun c : Cone (FinDimSubspaceCat 𝕜 H) ↦
      (FinDimSubspaceCat.hom (c.app (FinDimSubspaceCat.spanSingleton 𝕜 x))
        ⟨x, FinDimSubspaceCat.mem_spanSingleton_self x⟩ : H)) hγ_eq
    exact happ_x
  · rintro ⟨A, rfl⟩
    exact coneOfFiniteRankOp_liftFinDimHom_mem hP M A

@[simp]
theorem normalDual_mkObj_map_coneOfFiniteRankOp {P : FiniteRankLinearOp 𝕜 H}
    (hP : IsIdempotentElem P) {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (T : M₁ ⟶ M₂)
    (A : projSubspace P ⟶ M₁) :
    ((NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P).mpr hP)).toFunctor.map T
      ⟨coneOfFiniteRankOp (liftFinDimHom P M₁ A),
        coneOfFiniteRankOp_liftFinDimHom_mem hP M₁ A⟩).1 =
      coneOfFiniteRankOp (liftFinDimHom P M₂ (A ≫ T)) := by
  rw [NormalDual.toFunctor_map_coe]
  let γ₁ := coneOfFiniteRankOp (liftFinDimHom P M₁ A)
  let hsub : subLE γ₁.vertex M₁ := fun _ ⟨x, hx⟩ ↦ hx ▸ (FinDimSubspaceCat.hom A _).2
  let f : γ₁.vertex ⟶ M₂ := incl hsub ≫ T
  let q : γ₁.vertex ⟶ projSubspace (liftFinDimHom P M₂ (A ≫ T)) :=
    { toFun := fun y ↦ ⟨FinDimSubspaceCat.hom T ⟨y.1, hsub y.2⟩, by
        obtain ⟨x, hx⟩ := y.2
        refine ⟨x, ?_⟩
        have hx' : (FinDimSubspaceCat.hom A ⟨P x, ⟨x, rfl⟩⟩ : H) = y.1 := hx
        exact congrArg (fun m : M₁.toSubmodule ↦ (FinDimSubspaceCat.hom T m : H))
          (Subtype.ext hx')⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        change (FinDimSubspaceCat.hom T (⟨x₁.1, hsub x₁.2⟩ + ⟨x₂.1, hsub x₂.2⟩) : H) = _
        rw [map_add]; rfl)
      map_smul' := fun c x ↦ Subtype.ext (by
        change (FinDimSubspaceCat.hom T (c • ⟨x.1, hsub x.2⟩) : H) = _
        rw [map_smul]; rfl) }
  have hq_epi : Epi q := FinDimSubspaceCat.epi_of_surjective (by
    rintro ⟨z, ⟨x, rfl⟩⟩
    exact ⟨⟨liftFinDimHom P M₁ A x, ⟨x, rfl⟩⟩, Subtype.ext rfl⟩)
  have hle : subLE (projSubspace (liftFinDimHom P M₂ (A ≫ T))) M₂ :=
    fun _ ⟨x, hx⟩ ↦ hx ▸ (FinDimSubspaceCat.hom (A ≫ T) _).2
  have hfac : q ≫ incl hle = f := LinearMap.ext fun _ ↦ Subtype.ext rfl
  have him : im f = (coneOfFiniteRankOp (liftFinDimHom P M₂ (A ≫ T))).vertex :=
    @im_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq_epi hle hfac
  have hepi : epiPart f ≫ eqToHom him = q :=
    @epiPart_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq_epi hle hfac
  refine Cone.ext_of_vertex_eq him fun M ↦ ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (FinDimSubspaceCat.hom ((γ₁.app M ≫ epiPart f) ≫ eqToHom him) x : H) =
    liftFinDimHom P M₂ (A ≫ T) x
  rw [Category.assoc, hepi]
  rfl

/-- Natural transformation $\mu_{T^*} : H(\gamma^{P_1}, -) \to H(\gamma^{P_2}, -)$ determined
by a linear map $T : R(P_2) \to R(P_1)$ (`sn-article.tex:162–166`). -/
noncomputable def muTransform {P₁ P₂ : FiniteRankLinearOp 𝕜 H}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂)
    (T : projSubspace P₂ ⟶ projSubspace P₁) :
    NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P₁).mpr hP₁) ⟶
      NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P₂).mpr hP₂) :=
  NormalDual.leftMulHom (coneOfFiniteRankOp (liftFinDimHom P₂ (projSubspace P₁) T)) (by
    have hmem := coneOfFiniteRankOp_liftFinDimHom_mem hP₂ (projSubspace P₁) T
    exact ((NormalDual.mkObj _).greenRLE_gen_of_mem hmem))

@[simp]
theorem muTransform_apply_coe {P₁ P₂ : FiniteRankLinearOp 𝕜 H}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂)
    (T : projSubspace P₂ ⟶ projSubspace P₁) (M : FinDimSubspaceCat 𝕜 H)
    (A : projSubspace P₁ ⟶ M) :
    ((muTransform hP₁ hP₂ T).app M
      ⟨coneOfFiniteRankOp (liftFinDimHom P₁ M A),
        coneOfFiniteRankOp_liftFinDimHom_mem hP₁ M A⟩).1 =
      coneOfFiniteRankOp (liftFinDimHom P₂ M (T ≫ A)) := by
  rw [muTransform, NormalDual.leftMulHom_app_apply_coe, coneOfFiniteRankOp_mul]
  congr 1
  ext x
  have hP₁x : ∀ y ∈ (projSubspace P₁).toSubmodule, P₁ y = y := by
    rintro y ⟨z, rfl⟩
    exact congrArg (fun φ : FiniteRankLinearOp 𝕜 H ↦ φ z) hP₁.eq
  have hx := hP₁x (liftFinDimHom P₂ (projSubspace P₁) T x)
    (FinDimSubspaceCat.hom T ⟨P₂ x, ⟨x, rfl⟩⟩).2
  change (FinDimSubspaceCat.hom A ⟨P₁ (liftFinDimHom P₂ (projSubspace P₁) T x), _⟩ : H) =
    (FinDimSubspaceCat.hom A (FinDimSubspaceCat.hom T ⟨P₂ x, ⟨x, rfl⟩⟩) : H)
  exact congrArg (fun w : (projSubspace P₁).toSubmodule ↦ (FinDimSubspaceCat.hom A w : H))
    (Subtype.ext hx)

@[simp]
theorem muTransform_id {P : FiniteRankLinearOp 𝕜 H} (hP : IsIdempotentElem P) :
    muTransform hP hP (𝟙 (projSubspace P)) = 𝟙 _ := by
  apply NormalDual.hom_ext_val
  intro M ⟨γ, hγ⟩
  obtain ⟨A, rfl⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp hP).mp hγ
  rw [muTransform_apply_coe, NormalDual.id_app_apply, Category.id_comp]

@[simp]
theorem muTransform_comp {P₁ P₂ P₃ : FiniteRankLinearOp 𝕜 H}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂) (hP₃ : IsIdempotentElem P₃)
    (T₁ : projSubspace P₂ ⟶ projSubspace P₁) (T₂ : projSubspace P₃ ⟶ projSubspace P₂) :
    muTransform hP₁ hP₂ T₁ ≫ muTransform hP₂ hP₃ T₂ = muTransform hP₁ hP₃ (T₂ ≫ T₁) := by
  apply NormalDual.hom_ext_val
  intro M ⟨γ, hγ⟩
  obtain ⟨A, rfl⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp hP₁).mp hγ
  have hx1 : ((muTransform hP₁ hP₂ T₁).app M ⟨coneOfFiniteRankOp (liftFinDimHom P₁ M A),
      coneOfFiniteRankOp_liftFinDimHom_mem hP₁ M A⟩) =
      ⟨coneOfFiniteRankOp (liftFinDimHom P₂ M (T₁ ≫ A)),
        coneOfFiniteRankOp_liftFinDimHom_mem hP₂ M (T₁ ≫ A)⟩ :=
    Subtype.ext (muTransform_apply_coe hP₁ hP₂ T₁ M A)
  rw [NormalDual.comp_app_apply, hx1, muTransform_apply_coe, muTransform_apply_coe, Category.assoc]

theorem muTransform_injective {P₁ P₂ : FiniteRankLinearOp 𝕜 H}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂) :
    Function.Injective (muTransform hP₁ hP₂) := by
  intro T₁ T₂ hEq
  apply FinDimSubspaceCat.hom_ext
  intro y
  have hy := congrArg (fun μ : _ ⟶ _ ↦
    ((μ.app (projSubspace P₁) ⟨coneOfFiniteRankOp (liftFinDimHom P₁ (projSubspace P₁) (𝟙 _)),
      coneOfFiniteRankOp_liftFinDimHom_mem hP₁ (projSubspace P₁) (𝟙 _)⟩).1)) hEq
  rw [muTransform_apply_coe, muTransform_apply_coe] at hy
  have hOp := coneOfFiniteRankOp_injective hy
  have hy' := congrArg (fun φ : FiniteRankLinearOp 𝕜 H ↦ φ y.1) hOp
  have hP₂y : P₂ y.1 = y.1 := by
    obtain ⟨z, hz⟩ := y.2
    have hP₂z := congrArg (fun φ : FiniteRankLinearOp 𝕜 H ↦ φ z) hP₂.eq
    rw [← hz]
    exact hP₂z
  have hy'' : (FinDimSubspaceCat.hom T₁ ⟨P₂ y.1, ⟨y.1, rfl⟩⟩ : H) =
      (FinDimSubspaceCat.hom T₂ ⟨P₂ y.1, ⟨y.1, rfl⟩⟩ : H) := by
    simpa [liftFinDimHom_apply] using hy'
  have hsub_eq : (⟨P₂ y.1, ⟨y.1, rfl⟩⟩ : (projSubspace P₂).toSubmodule) = y :=
    Subtype.ext hP₂y
  rw [hsub_eq] at hy''
  exact Subtype.ext hy''

theorem existsUnique_muTransform {P₁ P₂ : FiniteRankLinearOp 𝕜 H}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂)
    (μ : NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P₁).mpr hP₁) ⟶
      NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P₂).mpr hP₂)) :
    ∃! T : projSubspace P₂ ⟶ projSubspace P₁, μ = muTransform hP₁ hP₂ T := by
  let F₁ := NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P₁).mpr hP₁)
  let F₂ := NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff P₂).mpr hP₂)
  let γP₁ := coneOfFiniteRankOp P₁
  have hγP₁_mem : γP₁ ∈ F₁.carrier (projSubspace P₁) := by
    rw [NormalDual.mkObj_carrier]
    exact ⟨GreenRLE.refl _, le_rfl⟩
  let δ := (μ.app (projSubspace P₁) ⟨γP₁, hγP₁_mem⟩).1
  have hδ_mem : δ ∈ F₂.carrier (projSubspace P₁) :=
    (μ.app (projSubspace P₁) ⟨γP₁, hγP₁_mem⟩).2
  obtain ⟨T, hT⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp hP₂).mp hδ_mem
  have hμ_eq : μ = muTransform hP₁ hP₂ T := by
    apply NormalDual.hom_ext_val
    intro M ⟨γ, hγ⟩
    obtain ⟨A, rfl⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp hP₁).mp hγ
    have hnat := congrArg (fun φ : F₁.toFunctor.obj (projSubspace P₁) ⟶ F₂.toFunctor.obj M ↦
      (φ ⟨γP₁, hγP₁_mem⟩).1) (μ.naturality A)
    have hγP₁_eq : γP₁ = coneOfFiniteRankOp (liftFinDimHom P₁ (projSubspace P₁) (𝟙 _)) := by
      congr 1
    have hmapL : (F₁.toFunctor.map A ⟨γP₁, hγP₁_mem⟩).1 =
        coneOfFiniteRankOp (liftFinDimHom P₁ M A) := by
      have h0 : (⟨γP₁, hγP₁_mem⟩ : F₁.carrier (projSubspace P₁)) =
          ⟨coneOfFiniteRankOp (liftFinDimHom P₁ (projSubspace P₁) (𝟙 _)),
            coneOfFiniteRankOp_liftFinDimHom_mem hP₁ (projSubspace P₁) (𝟙 _)⟩ :=
        Subtype.ext hγP₁_eq
      rw [h0, normalDual_mkObj_map_coneOfFiniteRankOp hP₁, Category.id_comp]
    have hmapR : (F₂.toFunctor.map A ⟨δ, hδ_mem⟩).1 =
        coneOfFiniteRankOp (liftFinDimHom P₂ M (T ≫ A)) := by
      have h0 : (⟨δ, hδ_mem⟩ : F₂.carrier (projSubspace P₁)) =
          ⟨coneOfFiniteRankOp (liftFinDimHom P₂ (projSubspace P₁) T),
            coneOfFiniteRankOp_liftFinDimHom_mem hP₂ (projSubspace P₁) T⟩ :=
        Subtype.ext hT
      rw [h0, normalDual_mkObj_map_coneOfFiniteRankOp hP₂]
    have hxL : (⟨coneOfFiniteRankOp (liftFinDimHom P₁ M A),
        coneOfFiniteRankOp_liftFinDimHom_mem hP₁ M A⟩ : F₁.carrier M) =
        F₁.toFunctor.map A ⟨γP₁, hγP₁_mem⟩ :=
      Subtype.ext hmapL.symm
    have hnat' : (μ.app M (F₁.toFunctor.map A ⟨γP₁, hγP₁_mem⟩)).1 =
        (F₂.toFunctor.map A (μ.app (projSubspace P₁) ⟨γP₁, hγP₁_mem⟩)).1 :=
      hnat
    have hxR : (μ.app (projSubspace P₁) ⟨γP₁, hγP₁_mem⟩ : F₂.carrier (projSubspace P₁)) =
        ⟨δ, hδ_mem⟩ := rfl
    change (μ.app M ⟨coneOfFiniteRankOp (liftFinDimHom P₁ M A),
      coneOfFiniteRankOp_liftFinDimHom_mem hP₁ M A⟩).1 = _
    rw [muTransform_apply_coe hP₁ hP₂ T M A]
    rw [hxL, hnat', hxR, hmapR]
  exact ⟨T, hμ_eq, fun T' hT' ↦ muTransform_injective hP₁ hP₂ (hT'.symm.trans hμ_eq)⟩

end NormalCategoryInstance

end Papers.arxiv_2606_17796
