module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Evgenii Reznichenko, and
   Ol'ga Sipacheva, "$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological
   groups", arXiv:2610.07401, https://arxiv.org/abs/2610.07401 (2026). Original paper copyright
   (c) 2026 Arkady Leiderman, Evgenii Reznichenko, and Ol'ga Sipacheva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Topology.Algebra.Group.FreeTopological
public import Papers.arxiv_2610_07401.VarietyFreeGroupSupport

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Free Topological Groups in Full Varieties and Morris's Embedding Theorems

This module constructs the free topological group $F^{\mathscr{V}}(X)$ on a topological space `X`
in any full variety $\mathscr{V}$ of topological groups determined by a group variety `V`,
establishes its defining properties $(\mathscr{F\!T}_1)$–$(\mathscr{F\!T}_3)$ and uniqueness up to
topological isomorphism, identifies $F(X)$, $A(X)$, and $B(X)$, and proves Morris's Hausdorffness
and topological embedding theorems (`[MorrisII, Theorems 2.1 and 2.2]`) for Tychonoff spaces
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_07401.FreeTopologicalGroup`: the abstract free group `VarietyFreeGroup V X`
  equipped with the finest topological-group topology making `FreeTopologicalGroup.of V` continuous.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.mem_variety`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.closure_range_of`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.lift`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.liftEquiv`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.unique_of_universal`: defining properties
  $(\mathscr{F\!T}_1)$–$(\mathscr{F\!T}_3)$ and uniqueness up to `ContinuousMulEquiv`.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.map`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.discreteTopology_of_discreteTopology`:
  functoriality and preservation of discreteness.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.topEquivMarkov`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.abelianEquivFreeAbelian`,
  `Papers.arxiv_2610_07401.BooleanFreeTopologicalGroup`: canonical identifications with
  $F(X)$, $A(X)$, and $B(X)$.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.instT2Space`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.isEmbedding_of`: Morris's theorems
  (`[MorrisII, Theorems 2.1 and 2.2]`) proving that $F^{\mathscr{V}}(X)$ is Hausdorff and contains
  `X` as a topological subspace for every nontrivial variety `V` and Tychonoff space `X`.

## Source correspondence

* `GR-ArX.tex` (`arXiv:2610.07401`), Section 5:
  - Lines 644–667 (full varieties, free topological group $F^{\mathscr{V}}(X)$, defining
    properties $(\mathscr{F\!T}_1)$–$(\mathscr{F\!T}_3)$, uniqueness up to topological
    isomorphism, and algebraic isomorphism with $F^{\underline{\mathscr{V}}}(X)$):
    `FreeTopologicalGroup`, `FreeTopologicalGroup.toVarietyFreeGroup`,
    `FreeTopologicalGroup.of`, `FreeTopologicalGroup.mem_variety`,
    `FreeTopologicalGroup.closure_range_of`, `FreeTopologicalGroup.lift`,
    `FreeTopologicalGroup.liftEquiv`, `FreeTopologicalGroup.unique_of_universal`.
  - Lines 663–665 (Morris's theorems `[MorrisII, Theorems 2.1 and 2.2]`):
    `FreeTopologicalGroup.instT2Space`, `FreeTopologicalGroup.isEmbedding_of`.
  - Lines 735–738 & 757–760 (standard free topological groups $F(X)$, $A(X)$, $B(X)$ and
    discreteness for discrete `X`):
    `FreeTopologicalGroup.topEquivMarkov`, `FreeTopologicalGroup.abelianEquivFreeAbelian`,
    `BooleanFreeTopologicalGroup`, `FreeTopologicalGroup.discreteTopology_of_discreteTopology`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open Filter Set Topology ContinuousMonoidHom PaperLib
open scoped unitInterval ENNReal

namespace Papers.arxiv_2610_07401

/-! ### Free Topological Group in a Full Variety -/

/-- The **free topological group** $F^{\mathscr{V}}(X)$ on a topological space `X` in the full
variety of topological groups determined by a group variety `V`: the abstract free group
`VarietyFreeGroup V X` equipped with the finest topological-group topology making the canonical
generator insertion `FreeTopologicalGroup.of V` continuous. -/
@[nolint unusedArguments]
def FreeTopologicalGroup (V : Group.Variety) (X : Type u) [TopologicalSpace X] : Type u :=
  VarietyFreeGroup V X

namespace FreeTopologicalGroup

section Basic

variable {V : Group.Variety} {X : Type u}

/-- Group structure on `FreeTopologicalGroup V X`, inherited from `VarietyFreeGroup V X`. -/
instance instGroup (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    Group (FreeTopologicalGroup V X) :=
  inferInstanceAs (Group (VarietyFreeGroup V X))

/-- Default identity element of `FreeTopologicalGroup V X`. -/
instance instInhabited (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    Inhabited (FreeTopologicalGroup V X) :=
  ⟨1⟩

/-- Canonical algebraic isomorphism between `FreeTopologicalGroup V X` and
`VarietyFreeGroup V X`. -/
def toVarietyFreeGroup (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    FreeTopologicalGroup V X ≃* VarietyFreeGroup V X :=
  MulEquiv.refl (VarietyFreeGroup V X)

/-- Canonical generator insertion `X → FreeTopologicalGroup V X`. -/
def of (V : Group.Variety) {X : Type u} [TopologicalSpace X] (x : X) :
    FreeTopologicalGroup V X :=
  VarietyFreeGroup.of V x

@[simp]
theorem toVarietyFreeGroup_of (V : Group.Variety) [TopologicalSpace X] (x : X) :
    toVarietyFreeGroup V X (of V x) = VarietyFreeGroup.of V x :=
  rfl

@[simp]
theorem toVarietyFreeGroup_symm_of (V : Group.Variety) [TopologicalSpace X] (x : X) :
    (toVarietyFreeGroup V X).symm (VarietyFreeGroup.of V x) = of V x :=
  rfl

/-- Over an empty topological space `X`, `FreeTopologicalGroup V X` is a `Subsingleton`. -/
instance instSubsingletonOfIsEmpty (V : Group.Variety) (X : Type u) [TopologicalSpace X]
    [IsEmpty X] : Subsingleton (FreeTopologicalGroup V X) :=
  inferInstanceAs (Subsingleton (VarietyFreeGroup V X))

/-- In any nontrivial variety `V`, `of V : X → FreeTopologicalGroup V X` is injective. -/
theorem of_injective (V : Group.Variety) [IsNontrivialVariety V] (X : Type u) [TopologicalSpace X] :
    Function.Injective (of V : X → FreeTopologicalGroup V X) :=
  VarietyFreeGroup.of_injective V X

/-- In any nontrivial variety `V`, every generator `of V x` is distinct from `1`. -/
theorem of_ne_one (V : Group.Variety) [IsNontrivialVariety V] [TopologicalSpace X] (x : X) :
    of V x ≠ 1 :=
  VarietyFreeGroup.of_ne_one V x

/-- Over a nonempty space `X` in a nontrivial variety `V`, `FreeTopologicalGroup V X` is
nontrivial. -/
instance instNontrivial (V : Group.Variety) (X : Type u) [TopologicalSpace X]
    [IsNontrivialVariety V] [Nonempty X] :
    Nontrivial (FreeTopologicalGroup V X) :=
  inferInstanceAs (Nontrivial (VarietyFreeGroup V X))

/-- Defining property $(\mathscr{F\!T}_1)$: the underlying group of `FreeTopologicalGroup V X`
belongs to `V`. -/
theorem mem_variety (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    V.Mem (FreeTopologicalGroup V X) :=
  VarietyFreeGroup.mem_variety V X

/-- Defining property $(\mathscr{F\!T}_2)$: the image of `of V` algebraically generates
`FreeTopologicalGroup V X`. -/
@[simp]
theorem closure_range_of (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    Subgroup.closure (Set.range (of V : X → FreeTopologicalGroup V X)) = ⊤ :=
  VarietyFreeGroup.closure_range_of V X

/-- The finest topological-group topology on `FreeTopologicalGroup V X` making `of V`
continuous. -/
instance instTopologicalSpace (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (FreeTopologicalGroup V X) :=
  ⨅ (t : TopologicalSpace (FreeTopologicalGroup V X))
    (_ : @IsTopologicalGroup (FreeTopologicalGroup V X) t _)
    (_ : @Continuous X (FreeTopologicalGroup V X) _ t (of V)), t

/-- `FreeTopologicalGroup V X` is a topological group. -/
instance instIsTopologicalGroup (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    IsTopologicalGroup (FreeTopologicalGroup V X) :=
  isTopologicalGroup_iInf fun _ ↦
    isTopologicalGroup_iInf fun ht ↦ isTopologicalGroup_iInf fun _ ↦ ht

/-- The canonical insertion `of V : X → FreeTopologicalGroup V X` is continuous. -/
@[continuity, fun_prop]
theorem continuous_of (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    Continuous (of V : X → FreeTopologicalGroup V X) :=
  continuous_iInf_rng.mpr fun _ ↦ continuous_iInf_rng.mpr fun _ ↦ continuous_iInf_rng.mpr id

/-- The free topological group topology is finer than every topological-group topology making
`of V` continuous. -/
theorem topologicalSpace_le [TopologicalSpace X] (t : TopologicalSpace (FreeTopologicalGroup V X))
    (ht : @IsTopologicalGroup (FreeTopologicalGroup V X) t _)
    (hof : @Continuous X (FreeTopologicalGroup V X) _ t (of V)) :
    instTopologicalSpace V X ≤ t :=
  iInf_le_of_le t (iInf_le_of_le ht (iInf_le _ hof))

end Basic

section HomExt

variable {V : Group.Variety} {X : Type u} [TopologicalSpace X]
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Extensionality for continuous group homomorphisms out of `FreeTopologicalGroup V X`: two
continuous homomorphisms agreeing on `of V x` for all `x : X` are equal. -/
@[ext]
theorem hom_ext {φ ψ : FreeTopologicalGroup V X →ₜ* G}
    (h : ∀ x : X, φ (of V x) = ψ (of V x)) : φ = ψ :=
  ContinuousMonoidHom.toMonoidHom_injective <|
    VarietyFreeGroup.hom_ext (V := V) (X := X) (M := G)
      (φ := φ.toMonoidHom) (ψ := ψ.toMonoidHom) h

end HomExt

section UniversalProperty

variable {V : Group.Variety} {X : Type u} [TopologicalSpace X]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A group homomorphism out of `FreeTopologicalGroup V X` into a topological group `G` is
continuous if and only if its precomposition with `of V` is continuous. -/
theorem continuous_iff_continuous_comp_of (φ : FreeTopologicalGroup V X →* G) :
    Continuous φ ↔ Continuous (φ ∘ of V) := by
  refine ⟨fun hφ ↦ hφ.comp (continuous_of V X), fun hcomp ↦ ?_⟩
  rw [continuous_iff_le_induced]
  exact topologicalSpace_le (TopologicalSpace.induced φ ‹_›)
    (isTopologicalGroup_induced φ) (continuous_induced_rng.mpr hcomp)

/-- Defining property $(\mathscr{F\!T}_3)$: every continuous map `f : C(X, G)` into a
topological group `G` belonging to `V` extends to a continuous homomorphism
`FreeTopologicalGroup V X →ₜ* G`. -/
def lift (hG : V.Mem G) (f : C(X, G)) : FreeTopologicalGroup V X →ₜ* G where
  toMonoidHom := (VarietyFreeGroup.lift hG f).comp (toVarietyFreeGroup V X).toMonoidHom
  continuous_toFun := by
    refine (continuous_iff_continuous_comp_of _).mpr ?_
    have hcomp : (⇑((VarietyFreeGroup.lift hG f).comp (toVarietyFreeGroup V X).toMonoidHom)) ∘
        of V = ⇑f :=
      funext fun x ↦ VarietyFreeGroup.lift_of hG f x
    exact hcomp.symm ▸ f.continuous

@[simp]
theorem lift_of (hG : V.Mem G) (f : C(X, G)) (x : X) :
    lift hG f (of V x) = f x :=
  VarietyFreeGroup.lift_of hG f x

@[simp]
theorem lift_comp_of (hG : V.Mem G) (f : C(X, G)) :
    (lift hG f : FreeTopologicalGroup V X → G) ∘ of V = f :=
  funext (lift_of hG f)

/-- Uniqueness in the universal property $(\mathscr{F\!T}_3)$ of `FreeTopologicalGroup V X`. -/
theorem lift_unique (hG : V.Mem G) (f : C(X, G)) (φ : FreeTopologicalGroup V X →ₜ* G)
    (hφ : ∀ x : X, φ (of V x) = f x) : φ = lift hG f :=
  hom_ext fun x ↦ (hφ x).trans (lift_of hG f x).symm

/-- Natural bijection `C(X, G) ≃ (FreeTopologicalGroup V X →ₜ* G)` for every topological group
`G` belonging to `V`. -/
def liftEquiv (hG : V.Mem G) : C(X, G) ≃ (FreeTopologicalGroup V X →ₜ* G) where
  toFun := lift hG
  invFun φ := ⟨φ ∘ of V, φ.continuous.comp (continuous_of V X)⟩
  left_inv f := ContinuousMap.ext (lift_of hG f)
  right_inv φ := (lift_unique hG _ φ fun _ ↦ rfl).symm

@[simp]
theorem liftEquiv_apply (hG : V.Mem G) (f : C(X, G)) :
    liftEquiv hG f = lift hG f :=
  rfl

@[simp]
theorem liftEquiv_symm_apply (hG : V.Mem G) (φ : FreeTopologicalGroup V X →ₜ* G) (x : X) :
    (liftEquiv hG).symm φ x = φ (of V x) :=
  rfl

/-- Naturality of `lift` under postcomposition with a continuous homomorphism. -/
theorem comp_lift {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hG : V.Mem G) (hH : V.Mem H) (ψ : G →ₜ* H) (f : C(X, G)) :
    ψ.comp (lift hG f) = lift hH (ψ.toContinuousMap.comp f) :=
  hom_ext fun x ↦ by simp

/-- Lifting the canonical insertion `of V` recovers the identity homomorphism. -/
@[simp]
theorem lift_of_eq_id :
    lift (mem_variety V X) ⟨of V, continuous_of V X⟩ =
      ContinuousMonoidHom.id (FreeTopologicalGroup V X) :=
  (lift_unique _ _ _ fun _ ↦ rfl).symm

end UniversalProperty

section Uniqueness

variable {V : Group.Variety} {X : Type u} [TopologicalSpace X]

/-- Uniqueness up to topological group isomorphism (`ContinuousMulEquiv`): any topological group
`G` equipped with a continuous map `sigma : X → G` satisfying
$(\mathscr{F\!T}_1)$–$(\mathscr{F\!T}_3)$ is canonically topologically isomorphic to
`FreeTopologicalGroup V X`. -/
theorem unique_of_universal {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : V.Mem G) (sigma : X → G) (hsigma_cont : Continuous sigma)
    (hsigma_gen : Subgroup.closure (Set.range sigma) = ⊤)
    (hsigma_univ : ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H],
      V.Mem H → ∀ f : C(X, H), ∃ ψ : G →ₜ* H, ∀ x : X, ψ (sigma x) = f x) :
    ∃ e : FreeTopologicalGroup V X ≃ₜ* G, ∀ x : X, e (of V x) = sigma x := by
  let φ : FreeTopologicalGroup V X →ₜ* G := lift hG ⟨sigma, hsigma_cont⟩
  obtain ⟨ψ, hψ⟩ := hsigma_univ (FreeTopologicalGroup V X) (mem_variety V X)
    ⟨of V, continuous_of V X⟩
  have hψφ : ψ.comp φ = ContinuousMonoidHom.id (FreeTopologicalGroup V X) :=
    hom_ext fun x ↦ by simp [φ, hψ x]
  have hφψ : φ.comp ψ = ContinuousMonoidHom.id G := by
    apply ContinuousMonoidHom.toMonoidHom_injective
    ext g
    have hg : g ∈ (⊤ : Subgroup G) := trivial
    rw [← hsigma_gen] at hg
    refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) hg
    · rcases hx with ⟨x, rfl⟩
      simp [φ, hψ x]
    · change φ (ψ x) = x at hx
      change φ (ψ y) = y at hy
      simp [hx, hy]
    · change φ (ψ x) = x at hx
      simp [hx]
  refine ⟨{
      toFun := φ
      invFun := ψ
      left_inv := fun u ↦ DFunLike.congr_fun hψφ u
      right_inv := fun g ↦ DFunLike.congr_fun hφψ g
      map_mul' := φ.map_mul
      continuous_toFun := φ.continuous
      continuous_invFun := ψ.continuous },
    fun x ↦ lift_of hG _ x⟩

end Uniqueness

section Functoriality

/-- Functorial action of `FreeTopologicalGroup V` on a continuous map `f : C(X, Y)`. -/
def map (V : Group.Variety) {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : FreeTopologicalGroup V X →ₜ* FreeTopologicalGroup V Y :=
  lift (mem_variety V Y) ⟨of V ∘ f, (continuous_of V Y).comp f.continuous⟩

@[simp]
theorem map_of (V : Group.Variety) {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    map V f (of V x) = of V (f x) :=
  lift_of (mem_variety V Y) _ x

@[simp]
theorem map_id (V : Group.Variety) (X : Type u) [TopologicalSpace X] :
    map V (ContinuousMap.id X) = ContinuousMonoidHom.id (FreeTopologicalGroup V X) :=
  hom_ext fun x ↦ by simp

/-- Functoriality of `FreeTopologicalGroup.map` with respect to composition. -/
theorem map_comp (V : Group.Variety) {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) :
    map V (g.comp f) = (map V g).comp (map V f) :=
  hom_ext fun x ↦ by simp

/-- An injective continuous map `f : C(X, Y)` induces an injective continuous homomorphism
`map V f`. -/
theorem map_injective_of_injective (V : Group.Variety) {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (map V f) :=
  VarietyFreeGroup.map_injective_of_injective V hf

/-- If `X` carries the discrete topology, then `FreeTopologicalGroup V X` is discrete. -/
theorem discreteTopology_of_discreteTopology (V : Group.Variety) (X : Type u)
    [TopologicalSpace X] [DiscreteTopology X] :
    DiscreteTopology (FreeTopologicalGroup V X) :=
  ⟨le_bot_iff.mp <| topologicalSpace_le (V := V) (X := X) ⊥
    (⊥ : GroupTopology (FreeTopologicalGroup V X)).toIsTopologicalGroup
    (continuous_def.mpr fun _ _ ↦ isOpen_discrete _)⟩

end Functoriality

/-! ### Canonical Identifications for $F(X)$, $A(X)$, and $B(X)$ -/

section CanonicalFreeGroups

/-- Canonical topological group isomorphism $F^{\mathscr{V}_{\mathrm{all}}}(X) \simeqₜ^* F(X)$
identifying the free topological group in the variety of all groups with
`MarkovFreeTopologicalGroup X`. -/
def topEquivMarkov (X : Type u) [TopologicalSpace X] :
    FreeTopologicalGroup Group.Variety.top X ≃ₜ* MarkovFreeTopologicalGroup X :=
  let φ : FreeTopologicalGroup Group.Variety.top X →ₜ* MarkovFreeTopologicalGroup X :=
    lift (Group.Variety.mem_top _)
      ⟨MarkovFreeTopologicalGroup.of, MarkovFreeTopologicalGroup.continuous_of⟩
  let ψ : MarkovFreeTopologicalGroup X →ₜ* FreeTopologicalGroup Group.Variety.top X :=
    MarkovFreeTopologicalGroup.lift
      ⟨of Group.Variety.top, continuous_of Group.Variety.top X⟩
  have hψφ : ψ.comp φ = ContinuousMonoidHom.id (FreeTopologicalGroup Group.Variety.top X) :=
    hom_ext fun x ↦ by simp [φ, ψ]
  have hφψ : φ.comp ψ = ContinuousMonoidHom.id (MarkovFreeTopologicalGroup X) :=
    MarkovFreeTopologicalGroup.hom_ext fun x ↦ by simp [φ, ψ]
  { toFun := φ
    invFun := ψ
    left_inv := fun u ↦ DFunLike.congr_fun hψφ u
    right_inv := fun u ↦ DFunLike.congr_fun hφψ u
    map_mul' := φ.map_mul
    continuous_toFun := φ.continuous
    continuous_invFun := ψ.continuous }

/-- Canonical topological group isomorphism
$F^{\mathscr{V}_{\mathrm{ab}}}(X) \simeqₜ^* \mathrm{Multiplicative}(A(X))$ identifying the free
topological group in the variety of abelian groups with `FreeAbelianTopologicalGroup X`. -/
def abelianEquivFreeAbelian (X : Type u) [TopologicalSpace X] :
    FreeTopologicalGroup Group.Variety.abelian X ≃ₜ*
      Multiplicative (FreeAbelianTopologicalGroup X) :=
  let hAb : Group.Variety.abelian.Mem (Multiplicative (FreeAbelianTopologicalGroup X)) :=
    (Group.Variety.mem_abelian_iff _).mpr ⟨⟨fun a b ↦ mul_comm a b⟩⟩
  let hComm : IsMulCommutative (FreeTopologicalGroup Group.Variety.abelian X) :=
    (Group.Variety.mem_abelian_iff _).mp (mem_variety Group.Variety.abelian X)
  let instAddComm : AddCommGroup (Additive (FreeTopologicalGroup Group.Variety.abelian X)) :=
    { add_comm := fun a b ↦ hComm.is_comm.comm (Additive.toMul a) (Additive.toMul b) }
  let φ : FreeTopologicalGroup Group.Variety.abelian X →ₜ*
      Multiplicative (FreeAbelianTopologicalGroup X) :=
    lift hAb ⟨fun x ↦ Multiplicative.ofAdd (FreeAbelianTopologicalGroup.of x),
      continuous_ofAdd.comp FreeAbelianTopologicalGroup.continuous_of⟩
  let ψAdd : FreeAbelianTopologicalGroup X →ₜ+
      Additive (FreeTopologicalGroup Group.Variety.abelian X) :=
    @FreeAbelianTopologicalGroup.lift X _
      (Additive (FreeTopologicalGroup Group.Variety.abelian X)) instAddComm _ _
      ⟨fun x ↦ Additive.ofMul (of Group.Variety.abelian x),
        continuous_ofMul.comp (continuous_of Group.Variety.abelian X)⟩
  let ψ : Multiplicative (FreeAbelianTopologicalGroup X) →ₜ*
      FreeTopologicalGroup Group.Variety.abelian X :=
    { toMonoidHom := ψAdd.toAddMonoidHom.toMultiplicative
      continuous_toFun := continuous_toMul.comp (ψAdd.continuous.comp continuous_toAdd) }
  have hψφ : ψ.comp φ = ContinuousMonoidHom.id (FreeTopologicalGroup Group.Variety.abelian X) :=
    hom_ext fun x ↦ by
      change Additive.toMul (ψAdd (Multiplicative.toAdd (φ (of Group.Variety.abelian x)))) =
        of Group.Variety.abelian x
      simp [φ, ψAdd]
  have hφψ : φ.comp ψ =
      ContinuousMonoidHom.id (Multiplicative (FreeAbelianTopologicalGroup X)) := by
    let φAdd : Additive (FreeTopologicalGroup Group.Variety.abelian X) →ₜ+
        FreeAbelianTopologicalGroup X :=
      { toAddMonoidHom := φ.toMonoidHom.toAdditive
        continuous_toFun := continuous_toAdd.comp (φ.continuous.comp continuous_ofAdd) }
    have hcompAdd : φAdd.comp ψAdd = ContinuousAddMonoidHom.id (FreeAbelianTopologicalGroup X) :=
      FreeAbelianTopologicalGroup.hom_ext fun x ↦ by
        change Multiplicative.toAdd (φ (Additive.toMul (ψAdd (FreeAbelianTopologicalGroup.of x)))) =
          FreeAbelianTopologicalGroup.of x
        simp [φ, ψAdd]
    ext u
    induction u using Multiplicative.rec with
    | ofAdd u =>
      exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hcompAdd u)
  { toFun := φ
    invFun := ψ
    left_inv := fun u ↦ DFunLike.congr_fun hψφ u
    right_inv := fun u ↦ DFunLike.congr_fun hφψ u
    map_mul' := φ.map_mul
    continuous_toFun := φ.continuous
    continuous_invFun := ψ.continuous }

end CanonicalFreeGroups

end FreeTopologicalGroup

/-- The **Boolean free topological group** $B(X) := F^{\mathscr{V}_2}(X)$ on a topological space
`X`, i.e., the free topological group in the variety of groups of exponent `2`. -/
abbrev BooleanFreeTopologicalGroup (X : Type u) [TopologicalSpace X] : Type u :=
  FreeTopologicalGroup (Group.Variety.exponent 2) X

/-! ### Morris's Hausdorffness and Topological Embedding Theorems -/

namespace FreeTopologicalGroup

section StepGroup

open MeasureTheory

private structure StepFun (G₀ : Type u) [Group G₀] where
  toFun : ℝ → G₀
  finite_range : (Set.range toFun).Finite
  measurable_fiber : ∀ g : G₀, MeasurableSet (toFun ⁻¹' {g})
  support_Ico : ∀ s : ℝ, s ∉ Set.Ico (0 : ℝ) 1 → toFun s = 1

@[ext]
private lemma StepFun.ext {G₀ : Type u} [Group G₀] {f h : StepFun G₀}
    (hfun : f.toFun = h.toFun) : f = h := by
  cases f; cases h; cases hfun; rfl

private instance instGroupStepFun (G₀ : Type u) [Group G₀] : Group (StepFun G₀) where
  one :=
    { toFun := fun _ ↦ 1
      finite_range := (Set.finite_singleton (1 : G₀)).subset Set.range_const_subset
      measurable_fiber := fun g ↦ by
        by_cases hg : g = 1
        · subst hg
          simp
        · have hemp : (fun _ : ℝ ↦ (1 : G₀)) ⁻¹' {g} = ∅ := by
            ext s
            simp [Ne.symm hg]
          rw [hemp]
          exact MeasurableSet.empty
      support_Ico := fun _ _ ↦ rfl }
  mul f h :=
    { toFun := fun s ↦ f.toFun s * h.toFun s
      finite_range := by
        refine (Set.Finite.image2 (· * ·) f.finite_range h.finite_range).subset ?_
        rintro _ ⟨s, rfl⟩
        exact ⟨f.toFun s, ⟨s, rfl⟩, h.toFun s, ⟨s, rfl⟩, rfl⟩
      measurable_fiber := fun c ↦ by
        classical
        have heq : (fun s ↦ f.toFun s * h.toFun s) ⁻¹' {c} =
            ⋃ a ∈ Set.range f.toFun, ⋃ b ∈ Set.range h.toFun,
              if a * b = c then (f.toFun ⁻¹' {a} ∩ h.toFun ⁻¹' {b}) else ∅ := by
          ext s
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
          constructor
          · intro hmul
            exact ⟨f.toFun s, ⟨s, rfl⟩, h.toFun s, ⟨s, rfl⟩, by simp [hmul]⟩
          · rintro ⟨a, _, b, _, hif⟩
            by_cases hab : a * b = c
            · simp only [hab, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage,
                Set.mem_singleton_iff] at hif
              rw [hif.1, hif.2, hab]
            · simp [hab] at hif
        rw [heq]
        refine MeasurableSet.biUnion f.finite_range.countable fun a _ ↦
          MeasurableSet.biUnion h.finite_range.countable fun b _ ↦ ?_
        split_ifs
        · exact (f.measurable_fiber a).inter (h.measurable_fiber b)
        · exact MeasurableSet.empty
      support_Ico := fun s hs ↦ by simp [f.support_Ico s hs, h.support_Ico s hs] }
  inv f :=
    { toFun := fun s ↦ (f.toFun s)⁻¹
      finite_range := by
        have hcomp : Set.range (fun s ↦ (f.toFun s)⁻¹) = Inv.inv '' Set.range f.toFun :=
          Set.range_comp Inv.inv f.toFun
        rw [hcomp]
        exact f.finite_range.image Inv.inv
      measurable_fiber := fun c ↦ by
        have heq : (fun s ↦ (f.toFun s)⁻¹) ⁻¹' {c} = f.toFun ⁻¹' {c⁻¹} := by
          ext s
          simp [inv_eq_iff_eq_inv]
        rw [heq]
        exact f.measurable_fiber c⁻¹
      support_Ico := fun s hs ↦ by simp [f.support_Ico s hs] }
  mul_assoc a b c := by
    ext s
    exact mul_assoc (a.toFun s) (b.toFun s) (c.toFun s)
  one_mul a := by
    ext s
    exact one_mul (a.toFun s)
  mul_one a := by
    ext s
    exact mul_one (a.toFun s)
  inv_mul_cancel a := by
    ext s
    exact inv_mul_cancel (a.toFun s)

private lemma stepFun_mem_variety {V : Group.Variety} {G₀ : Type u} [Group G₀] (hG₀ : V.Mem G₀) :
    V.Mem (StepFun G₀) := by
  let emb : StepFun G₀ →* (ℝ → G₀) :=
    { toFun := StepFun.toFun
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext s; rfl }
  have hemb : Function.Injective emb := fun _ _ hab ↦ StepFun.ext hab
  exact (Group.Variety.Mem.pi fun _ : ℝ ↦ hG₀).of_injective emb hemb

private noncomputable def edistRaw {G₀ : Type u} [Group G₀] (f h : StepFun G₀) : ℝ≥0∞ :=
  MeasureTheory.volume {s : ℝ | f.toFun s ≠ h.toFun s}

private lemma diff_subset_Ico {G₀ : Type u} [Group G₀] (f h : StepFun G₀) :
    {s : ℝ | f.toFun s ≠ h.toFun s} ⊆ Set.Ico (0 : ℝ) 1 := by
  intro s hs
  by_contra hs_not
  exact hs ((f.support_Ico s hs_not).trans (h.support_Ico s hs_not).symm)

private lemma edistRaw_le_one {G₀ : Type u} [Group G₀] (f h : StepFun G₀) :
    edistRaw f h ≤ 1 := by
  calc edistRaw f h
      ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) := measure_mono (diff_subset_Ico f h)
    _ = ENNReal.ofReal (1 - 0) := Real.volume_Ico
    _ = 1 := by simp

private lemma edistRaw_ne_top {G₀ : Type u} [Group G₀] (f h : StepFun G₀) :
    edistRaw f h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (edistRaw_le_one f h)

private lemma edistRaw_self {G₀ : Type u} [Group G₀] (f : StepFun G₀) :
    edistRaw f f = 0 := by
  simp [edistRaw]

private lemma edistRaw_comm {G₀ : Type u} [Group G₀] (f h : StepFun G₀) :
    edistRaw f h = edistRaw h f := by
  simp only [edistRaw, ne_comm]

private lemma edistRaw_triangle {G₀ : Type u} [Group G₀] (f h k : StepFun G₀) :
    edistRaw f k ≤ edistRaw f h + edistRaw h k := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro s hfk
  by_cases hfh : f.toFun s = h.toFun s
  · exact Or.inr (fun hhk ↦ hfk (hfh.trans hhk))
  · exact Or.inl hfh

private lemma edistRaw_mul_left {G₀ : Type u} [Group G₀] (a f h : StepFun G₀) :
    edistRaw (a * f) (a * h) = edistRaw f h := by
  simp only [edistRaw]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  change a.toFun s * f.toFun s ≠ a.toFun s * h.toFun s ↔ f.toFun s ≠ h.toFun s
  simp

private lemma edistRaw_mul_right {G₀ : Type u} [Group G₀] (f h a : StepFun G₀) :
    edistRaw (f * a) (h * a) = edistRaw f h := by
  simp only [edistRaw]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  change f.toFun s * a.toFun s ≠ h.toFun s * a.toFun s ↔ f.toFun s ≠ h.toFun s
  simp

private lemma edistRaw_inv {G₀ : Type u} [Group G₀] (f h : StepFun G₀) :
    edistRaw f⁻¹ h⁻¹ = edistRaw f h := by
  simp only [edistRaw]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  change (f.toFun s)⁻¹ ≠ (h.toFun s)⁻¹ ↔ f.toFun s ≠ h.toFun s
  simp

private noncomputable def aeqSubgroup (G₀ : Type u) [Group G₀] : Subgroup (StepFun G₀) where
  carrier := {f : StepFun G₀ | edistRaw f 1 = 0}
  one_mem' := edistRaw_self 1
  mul_mem' {f h} hf hh := by
    change edistRaw (f * h) 1 = 0
    have h1 : edistRaw (f * h) (1 * h) = 0 := by rwa [edistRaw_mul_right]
    have h2 : edistRaw (1 * h) 1 = 0 := by simpa using hh
    have hle : edistRaw (f * h) 1 ≤ 0 :=
      (edistRaw_triangle (f * h) (1 * h) 1).trans (by rw [h1, h2]; simp)
    exact le_antisymm hle bot_le
  inv_mem' {f} hf := by
    change edistRaw f⁻¹ 1 = 0
    have h1 : edistRaw f⁻¹ (1 : StepFun G₀)⁻¹ = 0 := by rwa [edistRaw_inv]
    simpa using h1

private instance instNormalAeqSubgroup (G₀ : Type u) [Group G₀] :
    (aeqSubgroup G₀).Normal where
  conj_mem f hf a := by
    change edistRaw (a * f * a⁻¹) 1 = 0
    have h1 : edistRaw (a * f * a⁻¹) (a * 1 * a⁻¹) = 0 := by
      rw [edistRaw_mul_right, edistRaw_mul_left]
      exact hf
    simpa using h1

private abbrev StepQuot (G₀ : Type u) [Group G₀] : Type u :=
  StepFun G₀ ⧸ aeqSubgroup G₀

private lemma stepQuot_mem_variety {V : Group.Variety} {G₀ : Type u} [Group G₀] (hG₀ : V.Mem G₀) :
    V.Mem (StepQuot G₀) :=
  (stepFun_mem_variety hG₀).of_surjective (QuotientGroup.mk' (aeqSubgroup G₀))
    (QuotientGroup.mk'_surjective (aeqSubgroup G₀))

private noncomputable def distRaw {G₀ : Type u} [Group G₀] (f h : StepFun G₀) : ℝ :=
  (edistRaw f h).toReal

private lemma distRaw_congr {G₀ : Type u} [Group G₀] {f₁ f₂ h₁ h₂ : StepFun G₀}
    (hf : (QuotientGroup.mk f₁ : StepQuot G₀) = QuotientGroup.mk f₂)
    (hh : (QuotientGroup.mk h₁ : StepQuot G₀) = QuotientGroup.mk h₂) :
    distRaw f₁ h₁ = distRaw f₂ h₂ := by
  have hf_mem : f₁⁻¹ * f₂ ∈ aeqSubgroup G₀ := QuotientGroup.eq.mp hf
  have hh_mem : h₁⁻¹ * h₂ ∈ aeqSubgroup G₀ := QuotientGroup.eq.mp hh
  have hf_ed : edistRaw f₁ f₂ = 0 := by
    have h0 : edistRaw (f₁ * (f₁⁻¹ * f₂)) (f₁ * 1) = 0 := by
      rw [edistRaw_mul_left]
      exact hf_mem
    rw [edistRaw_comm]
    rwa [mul_inv_cancel_left, mul_one] at h0
  have hh_ed : edistRaw h₁ h₂ = 0 := by
    have h0 : edistRaw (h₁ * (h₁⁻¹ * h₂)) (h₁ * 1) = 0 := by
      rw [edistRaw_mul_left]
      exact hh_mem
    rw [edistRaw_comm]
    rwa [mul_inv_cancel_left, mul_one] at h0
  have hle1 : edistRaw f₁ h₁ ≤ edistRaw f₂ h₂ := by
    calc edistRaw f₁ h₁
        ≤ edistRaw f₁ f₂ + edistRaw f₂ h₁ := edistRaw_triangle f₁ f₂ h₁
      _ ≤ edistRaw f₁ f₂ + (edistRaw f₂ h₂ + edistRaw h₂ h₁) :=
          add_le_add_right (edistRaw_triangle f₂ h₂ h₁) _
      _ = edistRaw f₂ h₂ := by rw [hf_ed, edistRaw_comm h₂ h₁, hh_ed]; simp
  have hle2 : edistRaw f₂ h₂ ≤ edistRaw f₁ h₁ := by
    calc edistRaw f₂ h₂
        ≤ edistRaw f₂ f₁ + edistRaw f₁ h₂ := edistRaw_triangle f₂ f₁ h₂
      _ ≤ edistRaw f₂ f₁ + (edistRaw f₁ h₁ + edistRaw h₁ h₂) :=
          add_le_add_right (edistRaw_triangle f₁ h₁ h₂) _
      _ = edistRaw f₁ h₁ := by rw [edistRaw_comm f₂ f₁, hf_ed, hh_ed]; simp
  simp [distRaw, le_antisymm hle1 hle2]

private noncomputable instance instMetricSpaceStepQuot (G₀ : Type u) [Group G₀] :
    MetricSpace (StepQuot G₀) where
  dist := Quotient.lift₂ distRaw fun _ _ _ _ hf hh ↦
    distRaw_congr (Quotient.sound hf) (Quotient.sound hh)
  dist_self q := by
    induction q using Quotient.inductionOn with
    | h f => simp [distRaw, edistRaw_self]
  dist_comm q₁ q₂ := by
    induction q₁, q₂ using Quotient.inductionOn₂ with
    | h f h => simp [distRaw, edistRaw_comm]
  dist_triangle q₁ q₂ q₃ := by
    induction q₁, q₂, q₃ using Quotient.inductionOn₃ with
    | h f h k =>
      change (edistRaw f k).toReal ≤ (edistRaw f h).toReal + (edistRaw h k).toReal
      rw [← ENNReal.toReal_add (edistRaw_ne_top f h) (edistRaw_ne_top h k)]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨edistRaw_ne_top f h, edistRaw_ne_top h k⟩)
        (edistRaw_triangle f h k)
  eq_of_dist_eq_zero {q₁ q₂} hdist := by
    induction q₁, q₂ using Quotient.inductionOn₂ with
    | h f h =>
      change (edistRaw f h).toReal = 0 at hdist
      have hed0 : edistRaw f h = 0 := by
        by_contra hne
        exact (ENNReal.toReal_pos hne (edistRaw_ne_top f h)).ne' hdist
      apply QuotientGroup.eq.mpr
      change edistRaw (f⁻¹ * h) 1 = 0
      have h0 : edistRaw (f * (f⁻¹ * h)) (f * 1) = edistRaw f h := by
        simp [edistRaw_comm]
      rw [edistRaw_mul_left] at h0
      exact h0.trans hed0

private noncomputable instance instIsTopologicalGroupStepQuot (G₀ : Type u) [Group G₀] :
    IsTopologicalGroup (StepQuot G₀) where
  continuous_mul := by
    rw [Metric.continuous_iff]
    intro ⟨a, b⟩ ε hε
    refine ⟨ε / 2, half_pos hε, fun ⟨c, d⟩ hcd ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hcd
    induction a, b using Quotient.inductionOn₂ with
    | h fa fb =>
      induction c, d using Quotient.inductionOn₂ with
      | h fc fd =>
        have h1 : dist (QuotientGroup.mk (fc * fd) : StepQuot G₀) (QuotientGroup.mk (fc * fb)) =
            dist (QuotientGroup.mk fd : StepQuot G₀) (QuotientGroup.mk fb) := by
          change (edistRaw (fc * fd) (fc * fb)).toReal = (edistRaw fd fb).toReal
          rw [edistRaw_mul_left]
        have h2 : dist (QuotientGroup.mk (fc * fb) : StepQuot G₀) (QuotientGroup.mk (fa * fb)) =
            dist (QuotientGroup.mk fc : StepQuot G₀) (QuotientGroup.mk fa) := by
          change (edistRaw (fc * fb) (fa * fb)).toReal = (edistRaw fc fa).toReal
          rw [edistRaw_mul_right]
        calc dist (QuotientGroup.mk (fc * fd) : StepQuot G₀) (QuotientGroup.mk (fa * fb))
            ≤ dist (QuotientGroup.mk (fc * fd) : StepQuot G₀) (QuotientGroup.mk (fc * fb)) +
              dist (QuotientGroup.mk (fc * fb) : StepQuot G₀) (QuotientGroup.mk (fa * fb)) :=
              dist_triangle _ _ _
          _ = dist (QuotientGroup.mk fd : StepQuot G₀) (QuotientGroup.mk fb) +
              dist (QuotientGroup.mk fc : StepQuot G₀) (QuotientGroup.mk fa) := by rw [h1, h2]
          _ < ε / 2 + ε / 2 := add_lt_add hcd.2 hcd.1
          _ = ε := add_halves ε
  continuous_inv := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε, hε, fun b hba ↦ ?_⟩
    induction a, b using Quotient.inductionOn₂ with
    | h fa fb =>
      have hinv : dist (QuotientGroup.mk fb⁻¹ : StepQuot G₀) (QuotientGroup.mk fa⁻¹) =
          dist (QuotientGroup.mk fb : StepQuot G₀) (QuotientGroup.mk fa) := by
        change (edistRaw fb⁻¹ fa⁻¹).toReal = (edistRaw fb fa).toReal
        rw [edistRaw_inv]
      exact lt_of_eq_of_lt hinv hba

private noncomputable def stepIndicator {G₀ : Type u} [Group G₀] (g : G₀) (r : I) : StepFun G₀ where
  toFun s := if 0 ≤ s ∧ s < (r : ℝ) then g else 1
  finite_range := by
    refine ({g, 1} : Set G₀).toFinite.subset ?_
    rintro _ ⟨s, rfl⟩
    by_cases hs : 0 ≤ s ∧ s < (r : ℝ) <;> simp [hs]
  measurable_fiber c := by
    classical
    by_cases hc1 : c = 1
    · subst hc1
      by_cases hg1 : g = 1
      · subst hg1
        have heq : (fun s : ℝ ↦ if 0 ≤ s ∧ s < (r : ℝ) then (1 : G₀) else 1) ⁻¹' {1} =
            Set.univ := by
          ext s
          simp
        rw [heq]
        exact MeasurableSet.univ
      · have heq : (fun s : ℝ ↦ if 0 ≤ s ∧ s < (r : ℝ) then g else 1) ⁻¹' {1} =
            (Set.Ico (0 : ℝ) (r : ℝ))ᶜ := by
          ext s
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_Ico]
          split_ifs with hs <;> simp [hs, hg1]
        rw [heq]
        exact measurableSet_Ico.compl
    · by_cases hcg : c = g
      · subst hcg
        have heq : (fun s : ℝ ↦ if 0 ≤ s ∧ s < (r : ℝ) then c else 1) ⁻¹' {c} =
            Set.Ico (0 : ℝ) (r : ℝ) := by
          ext s
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
          split_ifs with hs
          · exact ⟨fun _ ↦ hs, fun _ ↦ rfl⟩
          · exact ⟨fun h1c ↦ absurd h1c.symm hc1, fun hIco ↦ absurd hIco hs⟩
        rw [heq]
        exact measurableSet_Ico
      · have heq : (fun s : ℝ ↦ if 0 ≤ s ∧ s < (r : ℝ) then g else 1) ⁻¹' {c} = ∅ := by
          ext s
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          split_ifs
          · exact Ne.symm hcg
          · exact Ne.symm hc1
        rw [heq]
        exact MeasurableSet.empty
  support_Ico s hs := by
    have hnot : ¬ (0 ≤ s ∧ s < (r : ℝ)) := fun ⟨hs0, hsr⟩ ↦
      hs ⟨hs0, lt_of_lt_of_le hsr r.2.2⟩
    simp [hnot]

private noncomputable def stepPath {G₀ : Type u} [Group G₀] (g : G₀) (r : I) : StepQuot G₀ :=
  QuotientGroup.mk (stepIndicator g r)

private lemma stepPath_zero {G₀ : Type u} [Group G₀] (g : G₀) :
    stepPath g 0 = 1 := by
  apply QuotientGroup.eq.mpr
  have h1 : stepIndicator g 0 = 1 := by
    ext s
    have hnot : ¬ (0 ≤ s ∧ s < (0 : ℝ)) := fun ⟨h0, hlt⟩ ↦ not_lt.mpr h0 hlt
    change (if 0 ≤ s ∧ s < ((0 : I) : ℝ) then g else 1) = (1 : G₀)
    simp [hnot]
  rw [h1]
  simp

private lemma dist_stepPath_le {G₀ : Type u} [Group G₀] (g : G₀) (r₁ r₂ : I) :
    dist (stepPath g r₁) (stepPath g r₂) ≤ dist r₁ r₂ := by
  change (edistRaw (stepIndicator g r₁) (stepIndicator g r₂)).toReal ≤ |(r₁ : ℝ) - (r₂ : ℝ)|
  by_cases hg : g = 1
  · subst hg
    have heq : stepIndicator (1 : G₀) r₁ = stepIndicator (1 : G₀) r₂ := by
      ext s
      change (if 0 ≤ s ∧ s < (r₁ : ℝ) then (1 : G₀) else 1) =
        if 0 ≤ s ∧ s < (r₂ : ℝ) then 1 else 1
      simp
    rw [heq, edistRaw_self]
    simp [abs_nonneg]
  · rcases le_total (r₁ : ℝ) (r₂ : ℝ) with hle | hle
    · have hsub : {s : ℝ | (stepIndicator g r₁).toFun s ≠ (stepIndicator g r₂).toFun s} ⊆
          Set.Ico (r₁ : ℝ) (r₂ : ℝ) := by
        intro s hs
        change (if 0 ≤ s ∧ s < (r₁ : ℝ) then g else 1) ≠
          (if 0 ≤ s ∧ s < (r₂ : ℝ) then g else 1) at hs
        by_cases h1 : 0 ≤ s ∧ s < (r₁ : ℝ)
        · have h2 : 0 ≤ s ∧ s < (r₂ : ℝ) := ⟨h1.1, lt_of_lt_of_le h1.2 hle⟩
          simp [h1, h2] at hs
        · simp only [h1, ↓reduceIte] at hs
          by_cases h2 : 0 ≤ s ∧ s < (r₂ : ℝ)
          · exact ⟨not_lt.mp fun hlt ↦ h1 ⟨h2.1, hlt⟩, h2.2⟩
          · simp [h2] at hs
      have hed_le : edistRaw (stepIndicator g r₁) (stepIndicator g r₂) ≤
          ENNReal.ofReal ((r₂ : ℝ) - (r₁ : ℝ)) := by
        calc edistRaw (stepIndicator g r₁) (stepIndicator g r₂)
            ≤ MeasureTheory.volume (Set.Ico (r₁ : ℝ) (r₂ : ℝ)) := measure_mono hsub
          _ = ENNReal.ofReal ((r₂ : ℝ) - (r₁ : ℝ)) := Real.volume_Ico
      calc (edistRaw (stepIndicator g r₁) (stepIndicator g r₂)).toReal
          ≤ (ENNReal.ofReal ((r₂ : ℝ) - (r₁ : ℝ))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le
        _ = (r₂ : ℝ) - (r₁ : ℝ) := ENNReal.toReal_ofReal (sub_nonneg.mpr hle)
        _ ≤ |(r₁ : ℝ) - (r₂ : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
    · have hsub : {s : ℝ | (stepIndicator g r₁).toFun s ≠ (stepIndicator g r₂).toFun s} ⊆
          Set.Ico (r₂ : ℝ) (r₁ : ℝ) := by
        intro s hs
        change (if 0 ≤ s ∧ s < (r₁ : ℝ) then g else 1) ≠
          (if 0 ≤ s ∧ s < (r₂ : ℝ) then g else 1) at hs
        by_cases h2 : 0 ≤ s ∧ s < (r₂ : ℝ)
        · have h1 : 0 ≤ s ∧ s < (r₁ : ℝ) := ⟨h2.1, lt_of_lt_of_le h2.2 hle⟩
          simp [h1, h2] at hs
        · simp only [h2, ↓reduceIte] at hs
          by_cases h1 : 0 ≤ s ∧ s < (r₁ : ℝ)
          · exact ⟨not_lt.mp fun hlt ↦ h2 ⟨h1.1, hlt⟩, h1.2⟩
          · simp [h1] at hs
      have hed_le : edistRaw (stepIndicator g r₁) (stepIndicator g r₂) ≤
          ENNReal.ofReal ((r₁ : ℝ) - (r₂ : ℝ)) := by
        calc edistRaw (stepIndicator g r₁) (stepIndicator g r₂)
            ≤ MeasureTheory.volume (Set.Ico (r₂ : ℝ) (r₁ : ℝ)) := measure_mono hsub
          _ = ENNReal.ofReal ((r₁ : ℝ) - (r₂ : ℝ)) := Real.volume_Ico
      calc (edistRaw (stepIndicator g r₁) (stepIndicator g r₂)).toReal
          ≤ (ENNReal.ofReal ((r₁ : ℝ) - (r₂ : ℝ))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le
        _ = (r₁ : ℝ) - (r₂ : ℝ) := ENNReal.toReal_ofReal (sub_nonneg.mpr hle)
        _ ≤ |(r₁ : ℝ) - (r₂ : ℝ)| := le_abs_self _

private lemma continuous_stepPath {G₀ : Type u} [Group G₀] (g : G₀) :
    Continuous (stepPath g) := by
  rw [Metric.continuous_iff]
  intro r ε hε
  exact ⟨ε, hε, fun r' hr' ↦ lt_of_le_of_lt (dist_stepPath_le g r' r) hr'⟩

private noncomputable def stepPathHom {G₀ : Type u} [Group G₀] : G₀ →* StepQuot G₀ where
  toFun g := stepPath g 1
  map_one' := by
    apply QuotientGroup.eq.mpr
    have h1 : stepIndicator (1 : G₀) 1 = 1 := by
      ext s
      change (if 0 ≤ s ∧ s < ((1 : I) : ℝ) then (1 : G₀) else 1) = (1 : G₀)
      simp
    rw [h1]
    simp
  map_mul' g₁ g₂ := by
    apply QuotientGroup.eq.mpr
    have hmul : stepIndicator (g₁ * g₂) 1 = stepIndicator g₁ 1 * stepIndicator g₂ 1 := by
      ext s
      change (if 0 ≤ s ∧ s < ((1 : I) : ℝ) then g₁ * g₂ else 1) =
        (if 0 ≤ s ∧ s < ((1 : I) : ℝ) then g₁ else 1) *
          (if 0 ≤ s ∧ s < ((1 : I) : ℝ) then g₂ else 1)
      split_ifs <;> simp
    rw [hmul]
    simp

private lemma stepPathHom_injective {G₀ : Type u} [Group G₀] :
    Function.Injective (stepPathHom (G₀ := G₀)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  have hmem : stepIndicator g 1 ∈ aeqSubgroup G₀ := by
    have heq1 : (QuotientGroup.mk (stepIndicator g 1) : StepQuot G₀) = QuotientGroup.mk 1 := hg
    have hrel := QuotientGroup.eq.mp heq1
    simpa using hrel
  have hdiff : {s : ℝ | (stepIndicator g 1).toFun s ≠ (1 : StepFun G₀).toFun s} =
      Set.Ico (0 : ℝ) 1 := by
    ext s
    change (if 0 ≤ s ∧ s < ((1 : I) : ℝ) then g else 1) ≠ (1 : G₀) ↔ s ∈ Set.Ico (0 : ℝ) 1
    simp [Set.mem_Ico, hne]
  have hed1 : edistRaw (stepIndicator g 1) 1 = 1 := by
    simp [edistRaw, hdiff, Real.volume_Ico]
  change edistRaw (stepIndicator g 1) 1 = 0 at hmem
  rw [hed1] at hmem
  exact one_ne_zero hmem

end StepGroup

section MorrisTheorems

/-- **Morris's Theorem (`[MorrisII, Theorem 2.1]`)**: for every nontrivial group variety `V` and
every Tychonoff (`T35Space`) space `X`, the free topological group `FreeTopologicalGroup V X` is
Hausdorff (`T2Space`). -/
instance instT2Space (V : Group.Variety) (X : Type u) [TopologicalSpace X] [T35Space X] :
    T2Space (FreeTopologicalGroup V X) := by
  classical
  rw [t2Space_iff_nhds]
  intro u v huv
  have hne1 : u * v⁻¹ ≠ 1 := fun h ↦ huv (mul_inv_eq_one.mp h)
  let w : VarietyFreeGroup V X := toVarietyFreeGroup V X (u * v⁻¹)
  have hw_ne1 : w ≠ 1 := hne1
  let S : Set X := VarietyFreeGroup.supp V w
  have hS_fin : S.Finite := VarietyFreeGroup.supp_finite V w
  let G₀ := VarietyFreeGroup V ↥S
  have hG₀ : V.Mem G₀ := VarietyFreeGroup.mem_variety V ↥S
  let Q := StepQuot G₀
  have hQ : V.Mem Q := stepQuot_mem_variety hG₀
  have hsep : ∀ s : ↥S, ∃ φ : C(X, I), φ s.1 = 1 ∧ ∀ y : X, y ∈ S → y ≠ s.1 → φ y = 0 := by
    intro s
    have hfin_diff : (S \ {s.1}).Finite := hS_fin.sdiff
    have hclosed_diff : IsClosed (S \ {s.1}) := hfin_diff.isClosed
    have hs_mem : s.1 ∈ (S \ {s.1})ᶜ := fun h ↦ h.2 rfl
    obtain ⟨ψ, hψ_cont, hψ_s, hψ_compl⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen s.1 (S \ {s.1})ᶜ
        hclosed_diff.isOpen_compl hs_mem
    refine ⟨⟨fun x ↦ unitInterval.symm (ψ x), unitInterval.continuous_symm.comp hψ_cont⟩, ?_, ?_⟩
    · change unitInterval.symm (ψ s.1) = 1
      simp [hψ_s]
    · intro y hyS hys
      have hy_diff : y ∈ (S \ {s.1})ᶜᶜ := not_not.mpr ⟨hyS, hys⟩
      have hψy : ψ y = 1 := hψ_compl hy_diff
      change unitInterval.symm (ψ y) = 0
      simp [hψy]
  choose φ hφ_self hφ_other using hsep
  let embS : ↥hS_fin.toFinset ↪ ↥S :=
    ⟨fun p ↦ ⟨p.1, hS_fin.mem_toFinset.mp p.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥S → X) h)⟩
  let L : List ↥S := (hS_fin.toFinset.attach.map embS).toList
  have hL_nodup : L.Nodup := Finset.nodup_toList _
  have hL_mem : ∀ s : ↥S, s ∈ L := by
    intro s
    rw [Finset.mem_toList, Finset.mem_map]
    exact ⟨⟨s.1, hS_fin.mem_toFinset.mpr s.2⟩, Finset.mem_attach _ _, rfl⟩
  let f : C(X, Q) :=
    { toFun := fun x ↦ (L.map fun s : ↥S ↦ stepPath (VarietyFreeGroup.of V s) (φ s x)).prod
      continuous_toFun := by
        refine continuous_list_prod L fun s _ ↦ ?_
        exact (continuous_stepPath _).comp (φ s).continuous }
  let fHat : FreeTopologicalGroup V X →ₜ* Q := lift hQ f
  have hf_on_S : ∀ s : ↥S, f s.1 = stepPathHom (VarietyFreeGroup.of V s) := by
    intro s
    have hprod_one : ∀ M : List ↥S, M.Nodup →
        (∀ t ∈ M, t ≠ s → stepPath (VarietyFreeGroup.of V t) (φ t s.1) = 1) →
        (M.map fun t : ↥S ↦ stepPath (VarietyFreeGroup.of V t) (φ t s.1)).prod =
          if s ∈ M then stepPath (VarietyFreeGroup.of V s) (φ s s.1) else 1 := by
      intro M hnodup hall
      induction M with
      | nil => simp
      | cons a M ih =>
        rw [List.nodup_cons] at hnodup
        rw [List.map_cons, List.prod_cons, ih hnodup.2 (fun t ht hts ↦ hall t (.tail a ht) hts)]
        by_cases has : a = s
        · subst has
          have hmem_cons : a ∈ a :: M := List.mem_cons_self
          simp [hmem_cons, hnodup.1]
        · have ha1 : stepPath (VarietyFreeGroup.of V a) (φ a s.1) = 1 :=
            hall a List.mem_cons_self has
          rw [ha1, one_mul]
          simp [Ne.symm has]
    have hres := hprod_one L hL_nodup fun t _ hts ↦ by
      have hts_val : s.1 ≠ t.1 := fun h ↦ hts (Subtype.ext h.symm)
      rw [hφ_other t s.1 s.2 hts_val, stepPath_zero]
    change (L.map fun t : ↥S ↦ stepPath (VarietyFreeGroup.of V t) (φ t s.1)).prod =
      stepPath (VarietyFreeGroup.of V s) 1
    rw [hres]
    simp [hL_mem s, hφ_self s]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : G₀,
      VarietyFreeGroup.map V (Subtype.val : ↥S → X) w₀ = w := by
    have hw_mem : w ∈ VarietyFreeGroup.genSubgroup V S :=
      VarietyFreeGroup.mem_genSubgroup_supp V w
    refine ⟨(VarietyFreeGroup.genSubgroupEquiv V S).symm ⟨w, hw_mem⟩, ?_⟩
    exact Subtype.ext_iff.mp
      ((VarietyFreeGroup.genSubgroupEquiv V S).apply_symm_apply ⟨w, hw_mem⟩)
  have hw₀_ne1 : w₀ ≠ 1 := by
    intro h1
    apply hw_ne1
    rw [← hw₀, h1, map_one]
  have hfHat_eq : fHat.toMonoidHom.comp (VarietyFreeGroup.map V (Subtype.val : ↥S → X)) =
      stepPathHom.comp (VarietyFreeGroup.lift hG₀ (VarietyFreeGroup.of V)) := by
    apply VarietyFreeGroup.hom_ext
    intro s
    simp only [MonoidHom.coe_comp, Function.comp_apply, VarietyFreeGroup.lift_of]
    change fHat (of V s.1) = stepPathHom (VarietyFreeGroup.of V s)
    rw [lift_of]
    exact hf_on_S s
  have hfHat_w : fHat (u * v⁻¹) ≠ 1 := by
    have hval : fHat (u * v⁻¹) = stepPathHom w₀ := by
      have h1 : fHat (u * v⁻¹) =
          (fHat.toMonoidHom.comp (VarietyFreeGroup.map V (Subtype.val : ↥S → X))) w₀ := by
        change fHat w = fHat (VarietyFreeGroup.map V (Subtype.val : ↥S → X) w₀)
        rw [hw₀]
      rw [h1, hfHat_eq]
      have hid : VarietyFreeGroup.lift hG₀ (VarietyFreeGroup.of V) = MonoidHom.id G₀ :=
        (VarietyFreeGroup.lift_unique hG₀ (MonoidHom.id G₀) fun _ ↦ rfl).symm
      simp [hid]
    rw [hval]
    intro h1
    exact hw₀_ne1 (stepPathHom_injective (h1.trans stepPathHom.map_one.symm))
  obtain ⟨U₁, U₂, hU₁, hU₂, hwU₁, h1U₂, hdisj⟩ := t2_separation hfHat_w
  let mulRightVInv : FreeTopologicalGroup V X ≃ₜ FreeTopologicalGroup V X :=
    Homeomorph.mulRight v⁻¹
  let g₁ : FreeTopologicalGroup V X → Q := fun z ↦ fHat (mulRightVInv z)
  have hg₁_cont : Continuous g₁ := fHat.continuous.comp mulRightVInv.continuous
  have hg₁u : g₁ u ∈ U₁ := by simpa [g₁, mulRightVInv] using hwU₁
  have hg₁v : g₁ v ∈ U₂ := by simpa [g₁, mulRightVInv] using h1U₂
  refine ⟨g₁ ⁻¹' U₁, hg₁_cont.continuousAt.preimage_mem_nhds (hU₁.mem_nhds hg₁u),
    g₁ ⁻¹' U₂, hg₁_cont.continuousAt.preimage_mem_nhds (hU₂.mem_nhds hg₁v), ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  exact Set.disjoint_left.mp hdisj hz1 hz2

/-- **Morris's Theorem (`[MorrisII, Theorem 2.2]`)**: for every nontrivial group variety `V` and
every completely regular space `X`, the canonical generator map
`of V : X → FreeTopologicalGroup V X` is a topological embedding (`Topology.IsEmbedding`). -/
theorem isEmbedding_of (V : Group.Variety) [IsNontrivialVariety V]
    (X : Type u) [TopologicalSpace X] [CompletelyRegularSpace X] :
    Topology.IsEmbedding (of V : X → FreeTopologicalGroup V X) := by
  refine Topology.IsEmbedding.mk ⟨?_⟩ (of_injective V X)
  rw [TopologicalSpace.ext_iff]
  intro U
  refine ⟨fun hU ↦ ?_, ?_⟩
  · rw [isOpen_induced_iff]
    by_cases hU_empty : U = ∅
    · subst hU_empty
      exact ⟨∅, isOpen_empty, rfl⟩
    · have hU_nhds : ∀ x ∈ U, ∃ W : Set (FreeTopologicalGroup V X),
          IsOpen W ∧ of V x ∈ W ∧ (of V) ⁻¹' W ⊆ U := by
        intro x hxU
        obtain ⟨G₀, hGrp, hNontriv, hMem⟩ := IsNontrivialVariety.exists_nontrivial_mem (V := V)
        let _ : Group G₀ := hGrp
        obtain ⟨g, hg⟩ := @exists_ne G₀ hNontriv 1
        let Q := StepQuot G₀
        have hQ : V.Mem Q := stepQuot_mem_variety hMem
        obtain ⟨ψ, hψ_cont, hψ_x, hψ_compl⟩ :=
          CompletelyRegularSpace.completely_regular_isOpen x U hU hxU
        let φ : C(X, I) :=
          ⟨fun y ↦ unitInterval.symm (ψ y), unitInterval.continuous_symm.comp hψ_cont⟩
        let f : C(X, Q) := ⟨fun y ↦ stepPath g (φ y), (continuous_stepPath g).comp φ.continuous⟩
        let fHat : FreeTopologicalGroup V X →ₜ* Q := lift hQ f
        have hfx_ne1 : fHat (of V x) ≠ 1 := by
          rw [lift_of]
          change stepPath g (φ x) ≠ 1
          have hφx : φ x = 1 := by
            change unitInterval.symm (ψ x) = 1
            simp [hψ_x]
          rw [hφx]
          intro h1
          exact hg (stepPathHom_injective (h1.trans stepPathHom.map_one.symm))
        refine ⟨fHat ⁻¹' ({(1 : Q)}ᶜ), isClosed_singleton.isOpen_compl.preimage fHat.continuous,
          hfx_ne1, fun y hy ↦ ?_⟩
        by_contra hyU
        have hφy : φ y = 0 := by
          have hψy : ψ y = 1 := hψ_compl hyU
          change unitInterval.symm (ψ y) = 0
          simp [hψy]
        have hfy1 : fHat (of V y) = 1 := by
          rw [lift_of]
          change stepPath g (φ y) = 1
          rw [hφy, stepPath_zero]
        exact hy hfy1
      choose! W hW_open hxW hW_sub using hU_nhds
      refine ⟨⋃ x ∈ U, W x, isOpen_biUnion fun x hx ↦ hW_open x hx, ?_⟩
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨x, hxU, hyW⟩
        exact hW_sub x hxU hyW
      · intro hyU
        exact ⟨y, hyU, hxW y hyU⟩
  · rintro ⟨W, hW, rfl⟩
    exact hW.preimage (continuous_of V X)

end MorrisTheorems

end FreeTopologicalGroup

end Papers.arxiv_2610_07401
