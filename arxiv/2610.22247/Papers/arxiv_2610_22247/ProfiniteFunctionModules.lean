module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Lundström, "An infinite completely
   normal basis theorem", arXiv:2610.22247v2, https://arxiv.org/abs/2610.22247v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import Mathlib.Topology.LocallyConstant.Algebra
public import Papers.arxiv_2610_22247.ProfiniteGaloisExtension

/-!
# Profinite Function Modules, Clopen Tensor Decomposition, and Induced Maps

This module formalizes the function-module constructions from Section 4
(`\label{sec:profinitegaloisring}`, lines 1022--1054) of Patrik Lundstr\"om's paper *"An infinite
completely normal basis theorem"* (`arXiv:2610.22247v2`, 2026-11-20). We define left translation on
`LocallyConstant G M` and `@ContinuousMap G M _ ⊥`, the discrete-`ContinuousMap` bridge, extension
by zero from an open subgroup `H ≤ G`, the clopen-partition scalar-extension equivalence
`S^H ⊗[R] LocallyConstant H R ≃ₗ[S^H] LocallyConstant H S^H`, and the induced `H`-equivariant
`S^H`-linear map `φ^H`.

## Main declarations

* `Papers.arxiv_2610_22247.leftTranslate`,
  `Papers.arxiv_2610_22247.leftTranslateLinearEquiv`,
  `Papers.arxiv_2610_22247.exists_openNormalSubgroup_leftTranslate_eq`:
  left-translation action `(σf)(τ) = f(σ⁻¹ τ)` on `LocallyConstant G M` and open-normal
  stabilization.
* `Papers.arxiv_2610_22247.leftTranslateContinuousMapDiscrete`,
  `Papers.arxiv_2610_22247.locallyConstantEquivContinuousMapDiscrete`:
  canonical `R`-linear isomorphism `LocallyConstant G R ≃ₗ[R] @ContinuousMap G R _ ⊥`.
* `Papers.arxiv_2610_22247.extendByZero`,
  `Papers.arxiv_2610_22247.extendByZero_leftTranslate`:
  `H`-equivariant extension by zero `LocallyConstant H R →ₗ[R] LocallyConstant G R`.
* `Papers.arxiv_2610_22247.tensorLocallyConstantCompactEquiv`,
  `Papers.arxiv_2610_22247.tensorLocallyConstantEquiv`:
  canonical `S^H`-linear isomorphism `S^H ⊗[R] LocallyConstant H R ≃ₗ[S^H] LocallyConstant H S^H`.
* `Papers.arxiv_2610_22247.inducedOpenSubgroupMap`,
  `Papers.arxiv_2610_22247.inducedOpenSubgroupContinuousMap`,
  `Papers.arxiv_2610_22247.inducedOpenSubgroupContinuousMap_leftTranslate`,
  `Papers.arxiv_2610_22247.bijective_inducedOpenSubgroupContinuousMap_iff`:
  the induced `S^H`-linear map `φ^H` in both `LocallyConstant` and discrete `ContinuousMap` forms.

## Source correspondence

Specification file:
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`
(`arXiv:2610.22247v2`):

* `\label{sec:profinitegaloisring}` (lines 1022--1054): `leftTranslate`, `extendByZero`,
  `tensorLocallyConstantEquiv`, `inducedOpenSubgroupMap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set
open scoped Papers.arxiv_2610_22247 TensorProduct

/-! ### 1. Function Modules, Discrete `ContinuousMap` Bridge, and Induced Open-Subgroup Maps -/

section FunctionModules

/-- Left-translation action `(σf)(τ) = f(σ⁻¹ τ)` on `LocallyConstant G M`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1024--1028). -/
def leftTranslate {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (σ : G) (f : LocallyConstant G M) : LocallyConstant G M :=
  f.comap ⟨fun τ ↦ σ⁻¹ * τ, continuous_const.mul continuous_id⟩

theorem leftTranslate_def {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (σ : G) (f : LocallyConstant G M) :
    leftTranslate σ f = f.comap ⟨fun τ ↦ σ⁻¹ * τ, continuous_const.mul continuous_id⟩ := by
  rfl

@[simp]
theorem leftTranslate_apply {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (σ : G) (f : LocallyConstant G M) (τ : G) :
    leftTranslate σ f τ = f (σ⁻¹ * τ) := by
  rfl

@[simp]
theorem leftTranslate_one {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (f : LocallyConstant G M) :
    leftTranslate (1 : G) f = f := by
  ext τ; simp

theorem leftTranslate_mul {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (σ₁ σ₂ : G) (f : LocallyConstant G M) :
    leftTranslate (σ₁ * σ₂) f = leftTranslate σ₁ (leftTranslate σ₂ f) := by
  ext τ; simp [mul_assoc]

@[simp]
theorem leftTranslate_zero {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Zero M] (σ : G) :
    leftTranslate σ (0 : LocallyConstant G M) = 0 := by
  ext τ; rfl

@[simp]
theorem leftTranslate_add {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Add M] (σ : G) (f g : LocallyConstant G M) :
    leftTranslate σ (f + g) = leftTranslate σ f + leftTranslate σ g := by
  ext τ; rfl

@[simp]
theorem leftTranslate_smul {R G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [SMul R M] (σ : G) (r : R) (f : LocallyConstant G M) :
    leftTranslate σ (r • f) = r • leftTranslate σ f := by
  ext τ; rfl

/-- Left translation by `σ : G` on `LocallyConstant G M` as an `R`-linear equivalence. -/
def leftTranslateLinearEquiv (R : Type*) {G M : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [Semiring R] [AddCommMonoid M] [Module R M] (σ : G) :
    LocallyConstant G M ≃ₗ[R] LocallyConstant G M where
  toFun := leftTranslate σ
  invFun := leftTranslate σ⁻¹
  map_add' := leftTranslate_add σ
  map_smul' := leftTranslate_smul σ
  left_inv f := by rw [← leftTranslate_mul, inv_mul_cancel, leftTranslate_one]
  right_inv f := by rw [← leftTranslate_mul, mul_inv_cancel, leftTranslate_one]

@[simp]
theorem leftTranslateLinearEquiv_apply (R : Type*) {G M : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [Semiring R] [AddCommMonoid M] [Module R M] (σ : G)
    (f : LocallyConstant G M) :
    leftTranslateLinearEquiv R σ f = leftTranslate σ f := by
  rfl

@[simp]
theorem leftTranslateLinearEquiv_symm_apply (R : Type*) {G M : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [Semiring R] [AddCommMonoid M] [Module R M] (σ : G)
    (f : LocallyConstant G M) :
    (leftTranslateLinearEquiv R σ).symm f = leftTranslate σ⁻¹ f := by
  rfl

/-- Every `f : LocallyConstant G M` on a compact topological group is fixed by `leftTranslate`
along some `N : OpenNormalSubgroup G`. -/
theorem exists_openNormalSubgroup_leftTranslate_eq {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (f : LocallyConstant G M) :
    ∃ N : OpenNormalSubgroup G, ∀ n ∈ N, leftTranslate n f = f := by
  obtain ⟨N, _, hleft⟩ := exists_openNormalSubgroup_invariant_locallyConstant f
  exact ⟨N, fun n hn ↦ LocallyConstant.ext fun τ ↦ hleft τ ⟨n⁻¹, N.inv_mem hn⟩⟩

/-- Left-translation action `(σf)(τ) = f(σ⁻¹ τ)` on `@ContinuousMap G M _ ⊥`. -/
def leftTranslateContinuousMapDiscrete {G M : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (σ : G) (f : @ContinuousMap G M _ ⊥) : @ContinuousMap G M _ ⊥ :=
  @ContinuousMap.comp G G M _ _ ⊥ f ⟨fun τ ↦ σ⁻¹ * τ, continuous_const.mul continuous_id⟩

@[simp]
theorem leftTranslateContinuousMapDiscrete_apply {G M : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (σ : G) (f : @ContinuousMap G M _ ⊥) (τ : G) :
    leftTranslateContinuousMapDiscrete σ f τ = f (σ⁻¹ * τ) := by
  rfl

/-- Canonical `R`-linear isomorphism between `LocallyConstant G R` and continuous maps
`@ContinuousMap G R _ ⊥` into `R` equipped with the discrete topology `⊥`. -/
def locallyConstantEquivContinuousMapDiscrete {G R : Type*} [TopologicalSpace G] [Semiring R] :
    LocallyConstant G R ≃ₗ[R] @ContinuousMap G R _ ⊥ where
  toFun f := @LocallyConstant.toContinuousMap G R _ ⊥ f
  invFun f := ⟨f, (@IsLocallyConstant.iff_continuous G R _ ⊥ (discreteTopology_bot R) f).mpr
    (@ContinuousMap.continuous G R _ ⊥ f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem locallyConstantEquivContinuousMapDiscrete_apply {G R : Type*} [TopologicalSpace G]
    [Semiring R] (f : LocallyConstant G R) (g : G) :
    locallyConstantEquivContinuousMapDiscrete f g = f g := by
  rfl

@[simp]
theorem locallyConstantEquivContinuousMapDiscrete_symm_apply {G R : Type*} [TopologicalSpace G]
    [Semiring R] (f : @ContinuousMap G R _ ⊥) (g : G) :
    locallyConstantEquivContinuousMapDiscrete.symm f g = f g := by
  rfl

/-- `locallyConstantEquivContinuousMapDiscrete` intertwines `leftTranslate` with
`leftTranslateContinuousMapDiscrete`. -/
@[simp]
theorem locallyConstantEquivContinuousMapDiscrete_leftTranslate {G R : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [Semiring R] (σ : G) (f : LocallyConstant G R) :
    locallyConstantEquivContinuousMapDiscrete (leftTranslate σ f) =
      leftTranslateContinuousMapDiscrete σ (locallyConstantEquivContinuousMapDiscrete f) :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Extension by zero `i_H : LocallyConstant H R →ₗ[R] LocallyConstant G R` from an open (hence
clopen) subgroup `H ≤ G`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1030--1033). -/
noncomputable def extendByZero {G R : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Semiring R] (H : OpenSubgroup G) :
    LocallyConstant H R →ₗ[R] LocallyConstant G R where
  toFun f :=
    { toFun := fun g ↦
        @dite R (g ∈ H) (Classical.propDecidable _) (fun hg ↦ f ⟨g, hg⟩) (fun _ ↦ 0)
      isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr fun g ↦ by
        by_cases hg : g ∈ H
        · obtain ⟨U, hUopen, hgU, hUconst⟩ := f.isLocallyConstant.exists_open ⟨g, hg⟩
          refine ⟨((↑) : H → G) '' U, H.isOpen.isOpenMap_subtype_val U hUopen,
            ⟨⟨g, hg⟩, hgU, rfl⟩, ?_⟩
          rintro _ ⟨⟨x, hx⟩, hxU, rfl⟩
          simp only [hx, hg, ↓reduceDIte]
          exact hUconst ⟨x, hx⟩ hxU
        · refine ⟨(H : Set G)ᶜ, H.isClosed.isOpen_compl, hg, fun x hx ↦ ?_⟩
          have hx' : x ∉ H := hx
          simp [hx', hg] }
  map_add' f₁ f₂ := LocallyConstant.ext fun g ↦ by
    change @dite R (g ∈ H) (Classical.propDecidable _) _ _ =
      @dite R (g ∈ H) (Classical.propDecidable _) _ _ +
        @dite R (g ∈ H) (Classical.propDecidable _) _ _
    by_cases hg : g ∈ H <;> simp [hg]
  map_smul' r f := LocallyConstant.ext fun g ↦ by
    change @dite R (g ∈ H) (Classical.propDecidable _) _ _ =
      r • @dite R (g ∈ H) (Classical.propDecidable _) _ _
    by_cases hg : g ∈ H <;> simp [hg]

@[simp]
theorem extendByZero_apply_of_mem {G R : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Semiring R] (H : OpenSubgroup G) (f : LocallyConstant H R)
    {g : G} (hg : g ∈ H) :
    extendByZero H f g = f ⟨g, hg⟩ := by
  change @dite R (g ∈ H) (Classical.propDecidable _) (fun hg' ↦ f ⟨g, hg'⟩) (fun _ ↦ 0) =
    f ⟨g, hg⟩
  simp [hg]

@[simp]
theorem extendByZero_apply_of_notMem {G R : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Semiring R] (H : OpenSubgroup G) (f : LocallyConstant H R)
    {g : G} (hg : g ∉ H) :
    extendByZero H f g = 0 := by
  change @dite R (g ∈ H) (Classical.propDecidable _) (fun hg' ↦ f ⟨g, hg'⟩) (fun _ ↦ 0) = 0
  simp [hg]

theorem extendByZero_coe {G R : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [Semiring R] (H : OpenSubgroup G) (f : LocallyConstant H R) (h : H) :
    extendByZero H f (h : G) = f h :=
  extendByZero_apply_of_mem H f h.2

/-- `H`-equivariance of `extendByZero H`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1030--1033). -/
theorem extendByZero_leftTranslate {G R : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Semiring R] (H : OpenSubgroup G) (h : H) (f : LocallyConstant H R) :
    extendByZero H (leftTranslate h f) = leftTranslate (h : G) (extendByZero H f) := by
  ext g
  by_cases hg : g ∈ H
  · have hmul : (h : G)⁻¹ * g ∈ H := H.mul_mem (H.inv_mem h.2) hg
    rw [extendByZero_apply_of_mem H _ hg]
    nth_rw 2 [leftTranslate_apply]
    rw [extendByZero_apply_of_mem H _ hmul, leftTranslate_apply]
    rfl
  · have hmul : (h : G)⁻¹ * g ∉ H := fun hm ↦ hg (by simpa [mul_assoc] using H.mul_mem h.2 hm)
    rw [extendByZero_apply_of_notMem H _ hg, leftTranslate_apply,
      extendByZero_apply_of_notMem H _ hmul]

private noncomputable def tensorLocallyConstantForwardLinear (R A X : Type*) [TopologicalSpace X]
    [CommSemiring R] [Semiring A] [Algebra R A] :
    A ⊗[R] LocallyConstant X R →ₗ[R] LocallyConstant X A :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun f ↦ f.map (fun r ↦ r • a)
          map_add' := fun f₁ f₂ ↦ LocallyConstant.ext fun x ↦ add_smul (f₁ x) (f₂ x) a
          map_smul' := fun r f ↦ LocallyConstant.ext fun x ↦ mul_smul r (f x) a }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦
        smul_add (f x) a₁ a₂
      map_smul' := fun r a ↦ LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ by
        change f x • (r • a) = r • (f x • a)
        rw [smul_comm] }

private noncomputable def tensorLocallyConstantForward (R A X : Type*) [TopologicalSpace X]
    [CommSemiring R] [Semiring A] [Algebra R A] :
    A ⊗[R] LocallyConstant X R →ₗ[A] LocallyConstant X A where
  toFun := tensorLocallyConstantForwardLinear R A X
  map_add' := (tensorLocallyConstantForwardLinear R A X).map_add
  map_smul' b z := by
    induction z using TensorProduct.inductionOn with
    | tmul a f =>
      ext x
      change f x • (b * a) = b * (f x • a)
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, Algebra.commutes, mul_assoc]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, smul_add, RingHom.id_apply]
      exact congrArg₂ (· + ·) hx hy

private theorem tensorLocallyConstantForward_tmul_apply {R A X : Type*} [TopologicalSpace X]
    [CommSemiring R] [Semiring A] [Algebra R A] (a : A) (f : LocallyConstant X R) (x : X) :
    tensorLocallyConstantForward R A X (a ⊗ₜ[R] f) x = f x • a := by
  rfl

private noncomputable def clopenFiberSum (R : Type*) {A X : Type*} [TopologicalSpace X]
    [CompactSpace X] [CommSemiring R] [Semiring A] [Algebra R A] (g : LocallyConstant X A) :
    A ⊗[R] LocallyConstant X R :=
  ∑ a ∈ g.range_finite.toFinset,
    a ⊗ₜ[R] LocallyConstant.charFn R (g.isLocallyConstant.isClopen_fiber a)

private theorem charFn_fiber_eq_sum_factor (R : Type*) {α A X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Semiring R] (p : LocallyConstant X α) (q : α → A)
    (g : LocallyConstant X A) (hpq : ∀ x, g x = q (p x)) (c : A)
    [DecidableEq A] :
    LocallyConstant.charFn R (g.isLocallyConstant.isClopen_fiber c) =
      ∑ e ∈ p.range_finite.toFinset with q e = c,
        LocallyConstant.charFn R (p.isLocallyConstant.isClopen_fiber e) := by
  ext x
  change LocallyConstant.charFn R _ x =
    LocallyConstant.evalₗ R x (∑ e ∈ p.range_finite.toFinset with q e = c,
      LocallyConstant.charFn R (p.isLocallyConstant.isClopen_fiber e))
  rw [LocallyConstant.coe_charFn, map_sum]
  have hpx : p x ∈ p.range_finite.toFinset := p.range_finite.mem_toFinset.mpr ⟨x, rfl⟩
  by_cases hgx : g x = c
  · have hmem : p x ∈ {e ∈ p.range_finite.toFinset | q e = c} :=
      Finset.mem_filter.mpr ⟨hpx, (hpq x).symm.trans hgx⟩
    rw [Set.indicator_of_mem hgx, Pi.one_apply, Finset.sum_eq_single (p x)]
    · simp [LocallyConstant.coe_charFn]
    · intro e _ hne
      have hnot : x ∉ {x' : X | p x' = e} := fun hx : p x = e ↦ hne hx.symm
      simp [LocallyConstant.coe_charFn, Set.indicator_of_notMem hnot]
    · intro hnot; exact (hnot hmem).elim
  · rw [Set.indicator_of_notMem hgx, Finset.sum_eq_zero]
    intro e he
    have hqe : q e = c := (Finset.mem_filter.mp he).2
    have hnot : x ∉ {x' : X | p x' = e} := fun hpe : p x = e ↦ hgx ((hpq x).trans (hpe ▸ hqe))
    simp [LocallyConstant.coe_charFn, Set.indicator_of_notMem hnot]

private theorem clopenFiberSum_eq_of_factor (R : Type*) {α A X : Type*} [TopologicalSpace X]
    [CompactSpace X] [CommSemiring R] [Semiring A] [Algebra R A]
    (p : LocallyConstant X α) (q : α → A) (g : LocallyConstant X A) (hpq : ∀ x, g x = q (p x)) :
    clopenFiberSum R g =
      ∑ e ∈ p.range_finite.toFinset,
        q e ⊗ₜ[R] LocallyConstant.charFn R (p.isLocallyConstant.isClopen_fiber e) := by
  classical
  dsimp only [clopenFiberSum]
  have hmaps : ∀ e ∈ p.range_finite.toFinset, q e ∈ g.range_finite.toFinset := by
    intro e he
    obtain ⟨x, rfl⟩ := p.range_finite.mem_toFinset.mp he
    exact g.range_finite.mem_toFinset.mpr ⟨x, hpq x⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [charFn_fiber_eq_sum_factor R p q g hpq c, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]

private theorem locallyConstant_eq_sum_charFn (R : Type*) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Semiring R] (f : LocallyConstant X R) :
    f = ∑ r ∈ f.range_finite.toFinset,
      r • LocallyConstant.charFn R (f.isLocallyConstant.isClopen_fiber r) := by
  ext x
  change f x = LocallyConstant.evalₗ R x
    (∑ r ∈ f.range_finite.toFinset,
      r • LocallyConstant.charFn R (f.isLocallyConstant.isClopen_fiber r))
  rw [map_sum]
  have hfx : f x ∈ f.range_finite.toFinset := f.range_finite.mem_toFinset.mpr ⟨x, rfl⟩
  rw [Finset.sum_eq_single (f x)]
  · simp [LocallyConstant.coe_charFn]
  · intro r _ hne
    have hnot : x ∉ {x' : X | f x' = r} := fun hx : f x = r ↦ hne hx.symm
    simp [LocallyConstant.coe_charFn, Set.indicator_of_notMem hnot]
  · intro hnot; exact (hnot hfx).elim

/-- Canonical `A`-linear isomorphism `A ⊗[R] LocallyConstant X R ≃ₗ[A] LocallyConstant X A` on any
compact space `X`, constructed via finite clopen fiber partitions
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1034--1042). -/
noncomputable def tensorLocallyConstantCompactEquiv (R A X : Type*) [TopologicalSpace X]
    [CompactSpace X] [CommSemiring R] [Semiring A] [Algebra R A] :
    A ⊗[R] LocallyConstant X R ≃ₗ[A] LocallyConstant X A where
  toLinearMap := tensorLocallyConstantForward R A X
  invFun := clopenFiberSum R
  left_inv z := by
    have hadd (g₁ g₂ : LocallyConstant X A) :
        clopenFiberSum R (g₁ + g₂) = clopenFiberSum R g₁ + clopenFiberSum R g₂ := by
      let p : LocallyConstant X (A × A) :=
        ⟨fun x ↦ (g₁ x, g₂ x), g₁.isLocallyConstant.prodMk g₂.isLocallyConstant⟩
      rw [clopenFiberSum_eq_of_factor R p (fun e ↦ e.1 + e.2) (g₁ + g₂) (fun _ ↦ rfl),
        clopenFiberSum_eq_of_factor R p Prod.fst g₁ (fun _ ↦ rfl),
        clopenFiberSum_eq_of_factor R p Prod.snd g₂ (fun _ ↦ rfl), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ TensorProduct.add_tmul e.1 e.2 _
    induction z using TensorProduct.inductionOn with
    | tmul a f =>
      change clopenFiberSum R (tensorLocallyConstantForward R A X (a ⊗ₜ[R] f)) = a ⊗ₜ[R] f
      rw [clopenFiberSum_eq_of_factor R f (fun r ↦ r • a)
        (tensorLocallyConstantForward R A X (a ⊗ₜ[R] f))
        (fun x ↦ tensorLocallyConstantForward_tmul_apply a f x)]
      conv_rhs => rw [locallyConstant_eq_sum_charFn R f]
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ TensorProduct.smul_tmul r a _
    | add x y hx hy =>
      change clopenFiberSum R (tensorLocallyConstantForward R A X (x + y)) = x + y
      rw [map_add, hadd]
      exact congrArg₂ (· + ·) hx hy
  right_inv g := by
    ext x
    change LocallyConstant.evalₗ A x
      (tensorLocallyConstantForward R A X (clopenFiberSum R g)) = g x
    dsimp only [clopenFiberSum]
    rw [map_sum, map_sum]
    have hgx : g x ∈ g.range_finite.toFinset := g.range_finite.mem_toFinset.mpr ⟨x, rfl⟩
    rw [Finset.sum_eq_single (g x)]
    · rw [LocallyConstant.evalₗ_apply, tensorLocallyConstantForward_tmul_apply,
        LocallyConstant.coe_charFn, Set.indicator_of_mem rfl, Pi.one_apply, one_smul]
    · intro a _ hne
      have hnot : x ∉ {x' : X | g.toFun x' = a} := fun hx : g x = a ↦ hne hx.symm
      rw [LocallyConstant.evalₗ_apply, tensorLocallyConstantForward_tmul_apply,
        LocallyConstant.coe_charFn, Set.indicator_of_notMem hnot, zero_smul]
    · intro hnot; exact (hnot hgx).elim

/-- Canonical `S^H`-linear isomorphism
`S^H ⊗[R] LocallyConstant H R ≃ₗ[S^H] LocallyConstant H S^H`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1034--1042) for any open
subgroup `H` of a compact topological group `G`, sending `a ⊗ₜ f` to `h ↦ f h • a`. -/
noncomputable def tensorLocallyConstantEquiv (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : OpenSubgroup G) :
    FixedPoints.subalgebra R S H.toSubgroup ⊗[R] LocallyConstant H R ≃ₗ[
        FixedPoints.subalgebra R S H.toSubgroup]
      LocallyConstant H (FixedPoints.subalgebra R S H.toSubgroup) :=
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  tensorLocallyConstantCompactEquiv R (FixedPoints.subalgebra R S H.toSubgroup) H

@[simp]
theorem tensorLocallyConstantEquiv_tmul_apply (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : OpenSubgroup G)
    (a : FixedPoints.subalgebra R S H.toSubgroup) (f : LocallyConstant H R) (h : H) :
    tensorLocallyConstantEquiv R S H (a ⊗ₜ[R] f) h = f h • a := by
  rfl

/-- `H`-equivariance of `tensorLocallyConstantEquiv R S H` on pure tensors. -/
theorem leftTranslate_tensorLocallyConstantEquiv_tmul (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : OpenSubgroup G) (h : H)
    (a : FixedPoints.subalgebra R S H.toSubgroup) (f : LocallyConstant H R) :
    leftTranslate h (tensorLocallyConstantEquiv R S H (a ⊗ₜ[R] f)) =
      tensorLocallyConstantEquiv R S H (a ⊗ₜ[R] leftTranslate h f) := by
  ext x; rfl

/-- The induced `S^H`-linear map `φ^H : LocallyConstant H S^H →ₗ[S^H] S`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1043--1049) associated to
`φ : LocallyConstant G R →ₗ[R] S` and an open subgroup `H ≤ G`, sending `a ⊗ f` (under
`tensorLocallyConstantEquiv R S H`) to `a * φ (extendByZero H f)`. -/
noncomputable def inducedOpenSubgroupMap (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (φ : LocallyConstant G R →ₗ[R] S)
    (H : OpenSubgroup G) :
    LocallyConstant H (FixedPoints.subalgebra R S H.toSubgroup) →ₗ[
        FixedPoints.subalgebra R S H.toSubgroup] S :=
  (TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a : FixedPoints.subalgebra R S H.toSubgroup ↦
        (LinearMap.mulLeft R (a : S)).comp (φ.comp (extendByZero H))
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun f ↦ add_mul (a₁ : S) (a₂ : S) _
      map_smul' := fun b a ↦ LinearMap.ext fun f ↦ by
        change ((b * a : FixedPoints.subalgebra R S H.toSubgroup) : S) * φ (extendByZero H f) =
          (b : S) * ((a : S) * φ (extendByZero H f))
        exact mul_assoc (b : S) (a : S) _ }).comp
    (tensorLocallyConstantEquiv R S H).symm.toLinearMap

@[simp]
theorem inducedOpenSubgroupMap_tensorLocallyConstantEquiv_tmul (R S : Type*) {G : Type*}
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (φ : LocallyConstant G R →ₗ[R] S) (H : OpenSubgroup G)
    (a : FixedPoints.subalgebra R S H.toSubgroup) (f : LocallyConstant H R) :
    inducedOpenSubgroupMap R S φ H (tensorLocallyConstantEquiv R S H (a ⊗ₜ[R] f)) =
      (a : S) * φ (extendByZero H f) := by
  simp [inducedOpenSubgroupMap]

/-- `H`-equivariance of `inducedOpenSubgroupMap R S φ H` whenever `φ` is `G`-equivariant
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1043--1049). -/
theorem inducedOpenSubgroupMap_leftTranslate (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (φ : LocallyConstant G R →ₗ[R] S)
    (hφ : ∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f)
    (H : OpenSubgroup G) (h : H)
    (g : LocallyConstant H (FixedPoints.subalgebra R S H.toSubgroup)) :
    inducedOpenSubgroupMap R S φ H (leftTranslate h g) =
      (h : G) • inducedOpenSubgroupMap R S φ H g := by
  obtain ⟨z, rfl⟩ := (tensorLocallyConstantEquiv R S H).surjective g
  induction z using TensorProduct.inductionOn with
  | tmul a f =>
    have ha : (h : G) • (a : S) = (a : S) := a.2 ⟨h.1, h.2⟩
    rw [leftTranslate_tensorLocallyConstantEquiv_tmul,
      inducedOpenSubgroupMap_tensorLocallyConstantEquiv_tmul,
      inducedOpenSubgroupMap_tensorLocallyConstantEquiv_tmul,
      extendByZero_leftTranslate, hφ, smul_mul', ha]
  | add x y hx hy =>
    rw [map_add, leftTranslate_add, map_add, hx, hy, map_add, smul_add]

/-- Discrete-`ContinuousMap` counterpart of `inducedOpenSubgroupMap`: for
`φ : @ContinuousMap G R _ ⊥ →ₗ[R] S` and an open subgroup `H ≤ G`, the induced `S^H`-linear map
`@ContinuousMap H S^H _ ⊥ →ₗ[S^H] S`. -/
noncomputable def inducedOpenSubgroupContinuousMap (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (φ : @ContinuousMap G R _ ⊥ →ₗ[R] S) (H : OpenSubgroup G) :
    @ContinuousMap H (FixedPoints.subalgebra R S H.toSubgroup) _ ⊥ →ₗ[
        FixedPoints.subalgebra R S H.toSubgroup] S :=
  (inducedOpenSubgroupMap R S
    (φ.comp (locallyConstantEquivContinuousMapDiscrete (G := G) (R := R)).toLinearMap) H).comp
    (locallyConstantEquivContinuousMapDiscrete
      (G := H) (R := FixedPoints.subalgebra R S H.toSubgroup)).symm.toLinearMap

@[simp]
theorem inducedOpenSubgroupContinuousMap_comp_equiv (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (φ : @ContinuousMap G R _ ⊥ →ₗ[R] S) (H : OpenSubgroup G)
    (g : LocallyConstant H (FixedPoints.subalgebra R S H.toSubgroup)) :
    inducedOpenSubgroupContinuousMap R S φ H
      (locallyConstantEquivContinuousMapDiscrete
        (G := H) (R := FixedPoints.subalgebra R S H.toSubgroup) g) =
      inducedOpenSubgroupMap R S
        (φ.comp (locallyConstantEquivContinuousMapDiscrete (G := G) (R := R)).toLinearMap) H g := by
  simp [inducedOpenSubgroupContinuousMap]

/-- `H`-equivariance of `inducedOpenSubgroupContinuousMap R S φ H` whenever `φ` is
`G`-equivariant
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1043--1049). -/
theorem inducedOpenSubgroupContinuousMap_leftTranslate (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (φ : @ContinuousMap G R _ ⊥ →ₗ[R] S)
    (hφ : ∀ (σ : G) (f : @ContinuousMap G R _ ⊥),
      φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f)
    (H : OpenSubgroup G) (h : H)
    (g : @ContinuousMap H (FixedPoints.subalgebra R S H.toSubgroup) _ ⊥) :
    inducedOpenSubgroupContinuousMap R S φ H (leftTranslateContinuousMapDiscrete h g) =
      (h : G) • inducedOpenSubgroupContinuousMap R S φ H g := by
  obtain ⟨g₀, rfl⟩ := (locallyConstantEquivContinuousMapDiscrete
    (G := H) (R := FixedPoints.subalgebra R S H.toSubgroup)).surjective g
  rw [← locallyConstantEquivContinuousMapDiscrete_leftTranslate,
    inducedOpenSubgroupContinuousMap_comp_equiv,
    inducedOpenSubgroupContinuousMap_comp_equiv]
  refine inducedOpenSubgroupMap_leftTranslate R S
    (φ.comp (locallyConstantEquivContinuousMapDiscrete (G := G) (R := R)).toLinearMap)
    (fun σ f ↦ ?_) H h g₀
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    locallyConstantEquivContinuousMapDiscrete_leftTranslate, hφ]

/-- Bijectivity equivalence between `inducedOpenSubgroupContinuousMap` and
`inducedOpenSubgroupMap`. -/
theorem bijective_inducedOpenSubgroupContinuousMap_iff (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (φ : @ContinuousMap G R _ ⊥ →ₗ[R] S) (H : OpenSubgroup G) :
    Function.Bijective (inducedOpenSubgroupContinuousMap R S φ H) ↔
      Function.Bijective (inducedOpenSubgroupMap R S
        (φ.comp (locallyConstantEquivContinuousMapDiscrete (G := G) (R := R)).toLinearMap) H) := by
  change Function.Bijective (⇑(inducedOpenSubgroupMap R S _ H) ∘
    ⇑(locallyConstantEquivContinuousMapDiscrete
      (G := H) (R := FixedPoints.subalgebra R S H.toSubgroup)).symm) ↔ _
  exact Function.Bijective.of_comp_iff _
    (locallyConstantEquivContinuousMapDiscrete
      (G := H) (R := FixedPoints.subalgebra R S H.toSubgroup)).symm.bijective

end FunctionModules

end Papers.arxiv_2610_22247
