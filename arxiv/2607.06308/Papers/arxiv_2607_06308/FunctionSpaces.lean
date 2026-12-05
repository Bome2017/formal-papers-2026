module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Xinpeng Wen, "On three
   problems about well-filteredness of $T_0$-spaces", arXiv:2607.06308,
   https://arxiv.org/abs/2607.06308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.CompactOpen.SplittingConjoining
public import Papers.arxiv_2607_06308.CompleteLatticeDTopology
public import Papers.arxiv_2607_06308.JohnstoneTop
public import Papers.arxiv_2607_06308.Preliminaries

/-!
# Function Spaces $\mathbb{C}(X, Y)$, Property $S$, and $H$-Sobriety

This module formalizes the first half of Section 3 (together with order-compatibility bridges for
Sections 2 and 3) of Xiaoquan Xu and Xinpeng Wen, *"On three problems about well-filteredness of
$T_0$-spaces"* (`arXiv:2607.06308`), in Lean under standard Lean axioms.

For a topological space $X$ and a $T_0$-space $Y$, we model $\mathbb{C}(X, Y)$ under the pointwise
specialization order as `SpecContinuousMap X Y`, define `SpecContinuousMap.pointwiseTopology` and
$[X \to Y]_\Sigma$ (`ScottFunctionSpace X Y`), prove the pointwise supremum and open-preimage
equivalence, define property $S$ with respect to subset systems $H$, and prove the $H$-sobriety
equivalence for order-compatible topologies finer than the pointwise convergence topology together
with counterexamples showing why order-compatibility of $\mathcal{T}$ cannot be omitted.

## Main declarations

- Bridges: `isNoetherianPoset_questionALattice`, `isOrderCompatible_questionATopology`,
  `isOrderCompatibleDTopology_questionATopology`,
  `exists_countable_noetherian_completeLattice_isOrderCompatibleDTopology_not_wellFiltered`,
  `isOrderCompatible_johnstoneTopTopology`, `isOrderCompatibleDTopology_johnstoneTopTopology`.
- Function spaces: `SpecContinuousMap`, `SpecContinuousMap.const`,
  `SpecContinuousMap.pointwiseSubbasic`, `SpecContinuousMap.pointwiseTopology`,
  `SpecContinuousMap.pointwiseTopology_eq_generateFrom`, `ScottFunctionSpace`,
  `scottFunctionSpacePUnitHomeomorph`, `scottFunctionSpacePUnitHomeomorphOfIsOrderCompatible`.
- Basic supremum & property $S$: `closure_eval_image_eq_iff_preimage_eq_biUnion`,
  `continuous_of_preimage_eq_biUnion`, `isLUB_specContinuousMap_of_preimage_eq_biUnion`,
  `HasConditionS`, `HasPropertyS`, `hasPropertyS_iff_closure_eq_closure_singleton`.
- $H$-sobriety & counterexamples: `hasConditionS_of_isHSober`, `hasPropertyS_of_isHSober`,
  `isHSober_iff_hasPropertyS`, `not_hasPropertyS_bot_specContinuousMap_punit_withUpperSet_bool`,
  `exists_finer_pointwise_isHSober_not_hasPropertyS`, `scottFiniteComplementTopology`,
  `hasConditionS_scottFiniteComplementTopology`, `not_isHSober_scottFiniteComplementTopology`,
  `exists_quasiSober_finer_pointwise_hasConditionS_not_isHSober`.

## Source correspondence

Cites `On_three_problems_about_well-filteredness_of_T0-spaces.tex`
(`arXiv:2607.06308v1`, Section 2 lines 360–395 and Section 3 lines 398–430):
`\label{exam-order-compatible-d-topology-on-complete-lattice-not-WF}`, and
`\label{theor-H-sober-property-S-1}`.

## Formalization Notes

In `arXiv:2607.06308v1` (Section 3, lines 406–430):
- Lemma 3.1(2) (`\label{lem-function-space-basic-1}`, line 409) writes $V \in \mathcal{O}(X)$ in
  $g^{-1}(V) = \bigcup_{f \in \mathcal{F}} f^{-1}(V)$ where $g : X \to Y$; this is a typographic
  slip for $V \in \mathcal{O}(Y)$ (cf. `[Xu-Bao-Zhang-2022, Lemma 23]` and line 416).
- Theorem 3.4 (`\label{theor-H-sober-property-S-1}`, lines 423–430) omits the hypothesis from
  `[Xu-Bao-Zhang-2022, Theorem 36]` and Definition 3.2 that $\mathcal{T}$ is order-compatible on
  $\mathbb{C}(X, Y)$: (1) without order-compatibility, `(1) → (2)` fails for `HasPropertyS` on
  $X = 1$, $Y = \Sigma 2$, and $\mathcal{T} = \bot$
  (`not_hasPropertyS_bot_specContinuousMap_punit_withUpperSet_bool`), whereas `HasConditionS` holds
  (`hasConditionS_of_isHSober`); (2) even for `HasConditionS`, `(2) → (1)` fails on $X = 1$ and the
  sober space $Y = \Sigma(\mathbb{N} \cup \{\top\})$ under `scottFiniteComplementTopology`
  (`hasConditionS_scottFiniteComplementTopology`, `not_isHSober_scottFiniteComplementTopology`).
-/

@[expose] public section

open Filter Function Order Set TopologicalSpace Topology

universe u

namespace Papers.arxiv_2607_06308

/-! ### 1. Bridges Connecting Sections 2 and 3 to `Preliminaries` -/

section Section2And3Bridges

/-- `QuestionALattice` is a Noetherian poset (`IsNoetherianPoset`). -/
theorem isNoetherianPoset_questionALattice : IsNoetherianPoset QuestionALattice :=
  isNoetherianPoset_iff_wellFoundedGT.mpr inferInstance

/-- `questionATopology` is an order-compatible topology on `QuestionALattice`. -/
theorem isOrderCompatible_questionATopology :
    IsOrderCompatible QuestionALattice questionATopology :=
  isOrderCompatible_iff.mpr ⟨t0Space_questionATopology, mem_closure_singleton_questionATopology_iff⟩

/-- `questionATopology` is an order-compatible $d$-topology on `QuestionALattice`. -/
theorem isOrderCompatibleDTopology_questionATopology :
    IsOrderCompatibleDTopology QuestionALattice questionATopology :=
  isOrderCompatibleDTopology_iff.mpr
    ⟨isOrderCompatible_questionATopology, isDSpace_questionATopology⟩

/-- **Negative Answer to Question A** (via `IsNoetherianPoset` and `IsOrderCompatibleDTopology`):
there exist a countable Noetherian complete lattice $L$ and an order-compatible $d$-topology $\tau$
on $L$ strictly between $\upsilon(L)$ and $\sigma(L)$ such that $(L, \tau)$ is not well-filtered. -/
theorem exists_countable_noetherian_completeLattice_isOrderCompatibleDTopology_not_wellFiltered :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : Countable L) (τ : TopologicalSpace L),
      IsNoetherianPoset L ∧ IsOrderCompatibleDTopology L τ ∧
      Topology.scott L Set.univ < τ ∧ τ < Topology.upper L ∧
      ¬ @TopologicalSpace.IsWellFilteredSpace L τ :=
  ⟨QuestionALattice, inferInstance, inferInstance, questionATopology,
    isNoetherianPoset_questionALattice, isOrderCompatibleDTopology_questionATopology,
    scott_lt_questionATopology, questionATopology_lt_upper,
    not_isWellFilteredSpace_questionATopology⟩

/-- `johnstoneTopTopology` is an order-compatible topology on `WithTop JohnstoneDcpo`. -/
theorem isOrderCompatible_johnstoneTopTopology :
    IsOrderCompatible (WithTop JohnstoneDcpo) johnstoneTopTopology :=
  isOrderCompatible_iff.mpr
    ⟨t0Space_johnstoneTopTopology, fun _ _ ↦ mem_closure_singleton_johnstoneTopTopology_iff⟩

/-- `johnstoneTopTopology` is an order-compatible $d$-topology on `WithTop JohnstoneDcpo`. -/
theorem isOrderCompatibleDTopology_johnstoneTopTopology :
    IsOrderCompatibleDTopology (WithTop JohnstoneDcpo) johnstoneTopTopology :=
  isOrderCompatibleDTopology_iff.mpr
    ⟨isOrderCompatible_johnstoneTopTopology, isDSpace_johnstoneTopTopology⟩

end Section2And3Bridges

/-! ### 2. Function Space $\mathbb{C}(X, Y)$, Pointwise Order/Topology, and $[X \to Y]_\Sigma$ -/

/-- The space $\mathbb{C}(X, Y)$ of continuous maps from $X$ to $Y$, carrying the pointwise
specialization preorder $f \le g \iff \forall x,\, f(x) \le_Y g(x)$. -/
structure SpecContinuousMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The underlying bundled continuous map in `C(X, Y)`. -/
  toContinuousMap : C(X, Y)

namespace SpecContinuousMap

section CoercionAndOrder
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `FunLike` instance coercing `SpecContinuousMap X Y` to functions `X → Y`. -/
instance instFunLike : FunLike (SpecContinuousMap X Y) X Y where
  coe f := f.toContinuousMap
  coe_injective := by rintro ⟨f⟩ ⟨g⟩ h; congr; exact DFunLike.coe_injective h

/-- `ContinuousMapClass` instance witnessing continuity of every `f : SpecContinuousMap X Y`. -/
instance instContinuousMapClass : ContinuousMapClass (SpecContinuousMap X Y) X Y where
  map_continuous f := by exact f.toContinuousMap.continuous

/-- Pointwise extensionality for `SpecContinuousMap X Y`. -/
@[ext] theorem ext {f g : SpecContinuousMap X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem coe_toContinuousMap (f : SpecContinuousMap X Y) :
    (f.toContinuousMap : X → Y) = f := rfl
@[simp, grind =] theorem toContinuousMap_apply (f : SpecContinuousMap X Y) (x : X) :
    f.toContinuousMap x = f x := rfl
@[simp, grind =] theorem mk_apply (f : C(X, Y)) (x : X) : (SpecContinuousMap.mk f) x = f x := rfl

/-- Point evaluation `f ↦ f x` on `SpecContinuousMap X Y`. -/
def eval (x : X) (f : SpecContinuousMap X Y) : Y := f x
theorem eval_def (x : X) (f : SpecContinuousMap X Y) : eval x f = f x := rfl
@[simp, grind =] theorem eval_apply (x : X) (f : SpecContinuousMap X Y) : eval x f = f x := rfl

/-- Pointwise specialization preorder on `SpecContinuousMap X Y`. -/
instance instPreorder : Preorder (SpecContinuousMap X Y) where
  le f g := ∀ x : X, Specialization.toEquiv (f x) ≤ Specialization.toEquiv (g x)
  le_refl _ _ := by exact le_rfl
  le_trans _ _ _ hfg hgh x := by exact (hfg x).trans (hgh x)
theorem le_def {f g : SpecContinuousMap X Y} :
    (f ≤ g) = (∀ x : X, Specialization.toEquiv (f x) ≤ Specialization.toEquiv (g x)) := rfl
@[grind =] theorem le_iff {f g : SpecContinuousMap X Y} :
    f ≤ g ↔ ∀ x : X, Specialization.toEquiv (f x) ≤ Specialization.toEquiv (g x) := Iff.rfl

/-- Pointwise specialization characterization of `f ≤ g` via `Specializes` ($g(x) \⤳ f(x)$). -/
theorem le_iff_specializes {f g : SpecContinuousMap X Y} : f ≤ g ↔ ∀ x : X, g x ⤳ f x := Iff.rfl

/-- Pointwise closure characterization of `f ≤ g` ($f(x) \in \overline{\{g(x)\}}$). -/
theorem le_iff_mem_closure {f g : SpecContinuousMap X Y} :
    f ≤ g ↔ ∀ x : X, f x ∈ closure {g x} := by
  simp_rw [le_iff_specializes, specializes_iff_mem_closure]

/-- Pointwise specialization partial order on `SpecContinuousMap X Y` when $Y$ is a $T_0$-space. -/
instance instPartialOrder [T0Space Y] : PartialOrder (SpecContinuousMap X Y) where
  le_antisymm _ _ hfg hgf := by
    ext x; exact Specialization.toEquiv.injective (le_antisymm (hfg x) (hgf x))

/-- The evaluation subbasic set $S(x, V) = \{f \in \mathbb{C}(X, Y) \mid f(x) \in V\}$. -/
def pointwiseSubbasic (x : X) (V : Set Y) : Set (SpecContinuousMap X Y) :=
  {f : SpecContinuousMap X Y | f x ∈ V}
theorem pointwiseSubbasic_def (x : X) (V : Set Y) :
    pointwiseSubbasic x V = {f : SpecContinuousMap X Y | f x ∈ V} := rfl
@[simp, grind =] theorem mem_pointwiseSubbasic_iff {x : X} {V : Set Y}
    {f : SpecContinuousMap X Y} : f ∈ pointwiseSubbasic x V ↔ f x ∈ V := Iff.rfl

end CoercionAndOrder

/-- Under an order-compatible topology $\tau$ on $P$, `f ≤ g` agrees with `∀ x, f x ≤ g x`. -/
theorem le_iff_of_isOrderCompatible {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    [τ : TopologicalSpace P] (hcompat : IsOrderCompatible P τ) {f g : SpecContinuousMap X P} :
    f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  le_iff_mem_closure.trans (forall_congr' fun x ↦ hcompat.2 (f x) (g x))

/-- Canonical equivalence between `C(X, Y)` and `SpecContinuousMap X Y`. -/
def ofContinuousMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    C(X, Y) ≃ SpecContinuousMap X Y :=
  ⟨SpecContinuousMap.mk, SpecContinuousMap.toContinuousMap, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem ofContinuousMap_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : ofContinuousMap X Y f = ⟨f⟩ := rfl
@[simp, grind =] theorem ofContinuousMap_symm_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : SpecContinuousMap X Y) :
    (ofContinuousMap X Y).symm f = f.toContinuousMap := rfl

/-- The constant continuous function $c_y : X \to Y$ with value $y \in Y$. -/
def const (X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) :
    SpecContinuousMap X Y := ⟨ContinuousMap.const X y⟩
theorem const_def (X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) :
    const X y = ⟨ContinuousMap.const X y⟩ := rfl
@[simp, grind =] theorem const_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) (x : X) : const X y x = y := rfl

section
open PaperLib

/-- The pointwise convergence topology on `SpecContinuousMap X Y`, induced from
`ContinuousMap.pointwiseTopology`. -/
@[instance_reducible]
def pointwiseTopology (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (SpecContinuousMap X Y) :=
  TopologicalSpace.induced SpecContinuousMap.toContinuousMap ContinuousMap.pointwiseTopology
theorem pointwiseTopology_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    pointwiseTopology X Y =
      TopologicalSpace.induced SpecContinuousMap.toContinuousMap ContinuousMap.pointwiseTopology :=
  rfl

/-- `pointwiseTopology X Y` coincides with the subspace topology induced from `X → Y`. -/
theorem pointwiseTopology_eq_induced_pi (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    pointwiseTopology X Y =
      TopologicalSpace.induced (fun f : SpecContinuousMap X Y ↦ (f : X → Y))
        Pi.topologicalSpace := by
  rw [pointwiseTopology_def, ContinuousMap.pointwiseTopology_def, induced_compose]; rfl

end

section PointwiseTopologyProps
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Subbasic sets `pointwiseSubbasic x V` for open $V \subseteq Y$ are open in
`pointwiseTopology`. -/
theorem isOpen_pointwiseTopology_pointwiseSubbasic {x : X} {V : Set Y} (hV : IsOpen V) :
    @IsOpen (SpecContinuousMap X Y) (pointwiseTopology X Y) (pointwiseSubbasic x V) := by
  rw [pointwiseTopology_eq_induced_pi]; exact isOpen_induced (hV.preimage (continuous_apply x))

/-- Point evaluation `eval x` is continuous on `(SpecContinuousMap X Y, pointwiseTopology X Y)`. -/
theorem continuous_eval_pointwiseTopology (x : X) :
    @Continuous (SpecContinuousMap X Y) Y (pointwiseTopology X Y) _ (eval x) :=
  continuous_def.mpr fun _ hV ↦ isOpen_pointwiseTopology_pointwiseSubbasic hV

/-- If `𝒯 ≤ pointwiseTopology X Y`, every `eval x` is continuous on `(SpecContinuousMap X Y, 𝒯)`. -/
theorem continuous_eval_of_le_pointwiseTopology {𝒯 : TopologicalSpace (SpecContinuousMap X Y)}
    (hfiner : 𝒯 ≤ pointwiseTopology X Y) (x : X) :
    @Continuous (SpecContinuousMap X Y) Y 𝒯 _ (eval x) :=
  @Continuous.comp _ _ _ 𝒯 (pointwiseTopology X Y) _ _ _
    (continuous_eval_pointwiseTopology x) (continuous_id_of_le hfiner)

/-- When $Y$ is $T_0$, `(SpecContinuousMap X Y, pointwiseTopology X Y)` is $T_0$. -/
theorem t0Space_pointwiseTopology [T0Space Y] :
    @T0Space (SpecContinuousMap X Y) (pointwiseTopology X Y) := by
  let _ : TopologicalSpace (SpecContinuousMap X Y) := pointwiseTopology X Y
  exact
    (Topology.IsEmbedding.mk ⟨pointwiseTopology_eq_induced_pi X Y⟩ DFunLike.coe_injective).t0Space

end PointwiseTopologyProps

/-- `pointwiseTopology X Y` is generated by $\{S(x, V) \mid x \in X,\, V \in \mathcal{O}(Y)\}$. -/
theorem pointwiseTopology_eq_generateFrom (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    pointwiseTopology X Y =
      TopologicalSpace.generateFrom
        {S : Set (SpecContinuousMap X Y) |
          ∃ (x : X) (V : Set Y), IsOpen V ∧ S = pointwiseSubbasic x V} := by
  refine le_antisymm (le_generateFrom fun _ ⟨x, V, hV, hS⟩ ↦
    hS ▸ isOpen_pointwiseTopology_pointwiseSubbasic hV) ?_
  rw [pointwiseTopology_eq_induced_pi]
  change _ ≤ TopologicalSpace.induced (fun f : SpecContinuousMap X Y ↦ (f : X → Y))
    (⨅ x : X, TopologicalSpace.induced (Function.eval x) ‹TopologicalSpace Y›)
  rw [induced_iInf]; refine le_iInf fun x ↦ ?_; rw [induced_compose]
  rintro _ ⟨V, hV, rfl⟩; exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, V, hV, rfl⟩

end SpecContinuousMap

/-- The Scott function space $[X \to Y]_\Sigma = \Sigma \mathbb{C}(X, Y)$. -/
abbrev ScottFunctionSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  Topology.WithScott (SpecContinuousMap X Y)

section ScottFunctionSpaceEquivs

/-- Homeomorphism `WithScott P ≃ₜ WithScott Q` induced by an order isomorphism `P ≃o Q`. -/
def withScottHomeomorphOfOrderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    Topology.WithScott P ≃ₜ Topology.WithScott Q :=
  let e' : Topology.WithScott P ≃o Topology.WithScott Q :=
    { toFun := fun x ↦ Topology.WithScott.toScott (e (Topology.WithScott.ofScott x))
      invFun := fun y ↦ Topology.WithScott.toScott (e.symm (Topology.WithScott.ofScott y))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_rel_iff' := e.map_rel_iff' }
  { toFun := e'.toFun, invFun := e'.invFun, left_inv := e'.left_inv, right_inv := e'.right_inv
    continuous_toFun := (Topology.IsScott.scottContinuousOn_iff_continuous (D := Set.univ)
      (fun _ _ _ ↦ trivial)).mp fun _ _ _ _ _ ha ↦ e'.isLUB_image.mpr (by simpa using ha)
    continuous_invFun := (Topology.IsScott.scottContinuousOn_iff_continuous (D := Set.univ)
      (fun _ _ _ ↦ trivial)).mp fun _ _ _ _ _ ha ↦ e'.symm.isLUB_image.mpr (by simpa using ha) }

private lemma t0Space_withScott {P : Type*} [PartialOrder P] : T0Space (Topology.WithScott P) := by
  refine (t0Space_iff_inseparable (Topology.WithScott P)).mpr fun x y hxy ↦ Iic_injective ?_
  rw [← Topology.IsScott.closure_singleton, ← Topology.IsScott.closure_singleton]
  exact inseparable_iff_closure_eq.mp hxy

/-- When $Y$ is a $T_0$-space, `ScottFunctionSpace X Y` is a $T_0$-space. -/
theorem t0Space_scottFunctionSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space Y] : T0Space (ScottFunctionSpace X Y) := t0Space_withScott

/-- Order isomorphism $\mathbb{C}(1, Y) \cong \Omega Y$ identifying continuous maps out of `PUnit`
with `Specialization Y`. -/
def specContinuousMapPUnitOrderIso (Y : Type u) [TopologicalSpace Y] :
    SpecContinuousMap PUnit.{u + 1} Y ≃o Specialization Y where
  toFun f := Specialization.toEquiv (f PUnit.unit)
  invFun y := SpecContinuousMap.const PUnit.{u + 1} (Specialization.ofEquiv y)
  left_inv f := by ext ⟨⟩; rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ⟨⟩ ↦ h, fun h ↦ h PUnit.unit⟩
@[simp, grind =] theorem specContinuousMapPUnitOrderIso_apply {Y : Type u} [TopologicalSpace Y]
    (f : SpecContinuousMap PUnit.{u + 1} Y) :
    specContinuousMapPUnitOrderIso Y f = Specialization.toEquiv (f PUnit.unit) := rfl
@[simp, grind =] theorem specContinuousMapPUnitOrderIso_symm_apply {Y : Type u} [TopologicalSpace Y]
    (y : Specialization Y) :
    (specContinuousMapPUnitOrderIso Y).symm y =
      SpecContinuousMap.const PUnit.{u + 1} (Specialization.ofEquiv y) := rfl

/-- Homeomorphism $[1 \to Y]_\Sigma \cong \Sigma \Omega Y$ between `ScottFunctionSpace PUnit Y` and
`Topology.WithScott (Specialization Y)`. -/
def scottFunctionSpacePUnitHomeomorph (Y : Type u) [TopologicalSpace Y] :
    ScottFunctionSpace PUnit.{u + 1} Y ≃ₜ Topology.WithScott (Specialization Y) :=
  withScottHomeomorphOfOrderIso (specContinuousMapPUnitOrderIso Y)
@[simp, grind =] theorem scottFunctionSpacePUnitHomeomorph_apply {Y : Type u} [TopologicalSpace Y]
    (f : ScottFunctionSpace PUnit.{u + 1} Y) :
    scottFunctionSpacePUnitHomeomorph Y f =
      Topology.WithScott.toScott
        (Specialization.toEquiv (Topology.WithScott.ofScott f PUnit.unit)) := rfl
@[simp, grind =] theorem scottFunctionSpacePUnitHomeomorph_symm_apply {Y : Type u}
    [TopologicalSpace Y] (y : Topology.WithScott (Specialization Y)) :
    (scottFunctionSpacePUnitHomeomorph Y).symm y =
      Topology.WithScott.toScott
        (SpecContinuousMap.const PUnit.{u + 1}
          (Specialization.ofEquiv (Topology.WithScott.ofScott y))) := rfl

/-- When $(P, \tau)$ is order-compatible, $\mathbb{C}(1, (P, \tau))$ is order-isomorphic to $P$. -/
def specContinuousMapPUnitOrderIsoOfIsOrderCompatible {P : Type u} [PartialOrder P]
    [τ : TopologicalSpace P] (hcompat : IsOrderCompatible P τ) :
    SpecContinuousMap PUnit.{u + 1} P ≃o P :=
  (specContinuousMapPUnitOrderIso P).trans (orderIsoSpecializationOfIsOrderCompatible hcompat).symm
@[simp, grind =] theorem specContinuousMapPUnitOrderIsoOfIsOrderCompatible_apply {P : Type u}
    [PartialOrder P] [τ : TopologicalSpace P] (hcompat : IsOrderCompatible P τ)
    (f : SpecContinuousMap PUnit.{u + 1} P) :
    specContinuousMapPUnitOrderIsoOfIsOrderCompatible hcompat f = f PUnit.unit := rfl
@[simp, grind =] theorem specContinuousMapPUnitOrderIsoOfIsOrderCompatible_symm_apply {P : Type u}
    [PartialOrder P] [τ : TopologicalSpace P] (hcompat : IsOrderCompatible P τ) (y : P) :
    (specContinuousMapPUnitOrderIsoOfIsOrderCompatible hcompat).symm y =
      SpecContinuousMap.const PUnit.{u + 1} y := rfl

/-- When $(P, \tau)$ is order-compatible, $[1 \to (P, \tau)]_\Sigma \cong \Sigma P$. -/
def scottFunctionSpacePUnitHomeomorphOfIsOrderCompatible {P : Type u} [PartialOrder P]
    [τ : TopologicalSpace P] (hcompat : IsOrderCompatible P τ) :
    ScottFunctionSpace PUnit.{u + 1} P ≃ₜ Topology.WithScott P :=
  withScottHomeomorphOfOrderIso (specContinuousMapPUnitOrderIsoOfIsOrderCompatible hcompat)
@[simp, grind =] theorem scottFunctionSpacePUnitHomeomorphOfIsOrderCompatible_apply {P : Type u}
    [PartialOrder P] [τ : TopologicalSpace P] (hcompat : IsOrderCompatible P τ)
    (f : ScottFunctionSpace PUnit.{u + 1} P) :
    scottFunctionSpacePUnitHomeomorphOfIsOrderCompatible hcompat f =
      Topology.WithScott.toScott (Topology.WithScott.ofScott f PUnit.unit) := rfl
@[simp, grind =] theorem scottFunctionSpacePUnitHomeomorphOfIsOrderCompatible_symm_apply
    {P : Type u} [PartialOrder P] [τ : TopologicalSpace P] (hcompat : IsOrderCompatible P τ)
    (y : Topology.WithScott P) :
    (scottFunctionSpacePUnitHomeomorphOfIsOrderCompatible hcompat).symm y =
      Topology.WithScott.toScott
        (SpecContinuousMap.const PUnit.{u + 1} (Topology.WithScott.ofScott y)) := rfl

end ScottFunctionSpaceEquivs

/-! ### 3. Pointwise Closure, Open Preimage Unions, and Supremum in $\mathbb{C}(X, Y)$ -/

section BasicFunctionSpaceLemma
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For $\mathcal{F} \subseteq \mathbb{C}(X, Y)$ and $g : X \to Y$,
$\forall x,\, \overline{\{f(x) : f \in \mathcal{F}\}} = \overline{\{g(x)\}}$ holds if and only if
$\forall V \in \mathcal{O}(Y),\, g^{-1}(V) = \bigcup_{f \in \mathcal{F}} f^{-1}(V)$. -/
theorem closure_eval_image_eq_iff_preimage_eq_biUnion {ℱ : Set (SpecContinuousMap X Y)}
    {g : X → Y} :
    (∀ x : X, closure ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ) = closure {g x}) ↔
      ∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V := by
  constructor
  · intro hcl V hV; ext x; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    refine ⟨fun hgxV ↦ ?_, fun ⟨f, hfℱ, hfxV⟩ ↦ ?_⟩
    · have hmem : g x ∈ closure ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ) := by
        rw [hcl x]; exact subset_closure (Set.mem_singleton (g x))
      obtain ⟨_, hfxV, f, hfℱ, rfl⟩ := mem_closure_iff.mp hmem V hV hgxV; exact ⟨f, hfℱ, hfxV⟩
    · have hmem : f x ∈ closure ({g x} : Set Y) := by
        rw [← hcl x]; exact subset_closure ⟨f, hfℱ, rfl⟩
      obtain ⟨_, hyV, hy_eq⟩ := mem_closure_iff.mp hmem V hV hfxV
      rwa [Set.mem_singleton_iff.mp hy_eq] at hyV
  · intro hpre x
    refine Set.Subset.antisymm (isClosed_closure.closure_subset_iff.mpr ?_)
      (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ?_))
    · rintro _ ⟨f, hfℱ, rfl⟩
      refine mem_closure_iff.mpr fun V hV hfxV ↦ ⟨g x, ?_, Set.mem_singleton (g x)⟩
      change x ∈ g ⁻¹' V; rw [hpre V hV]; exact Set.mem_biUnion hfℱ hfxV
    · refine mem_closure_iff.mpr fun V hV hgxV ↦ ?_
      have hx : x ∈ ⋃ f ∈ ℱ, f ⁻¹' V := by rwa [← hpre V hV]
      obtain ⟨f, hfℱ, hfxV⟩ := Set.mem_iUnion₂.mp hx; exact ⟨f x, hfxV, f, hfℱ, rfl⟩

/-- If $g^{-1}(V) = \bigcup_{f \in \mathcal{F}} f^{-1}(V)$ for every open $V \subseteq Y$, then
$g : X \to Y$ is continuous. -/
theorem continuous_of_preimage_eq_biUnion {ℱ : Set (SpecContinuousMap X Y)} {g : X → Y}
    (hpre : ∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) : Continuous g :=
  continuous_def.mpr fun V hV ↦ by
    rw [hpre V hV]; exact isOpen_biUnion fun f _ ↦ hV.preimage (map_continuous f)

/-- If $\overline{\{f(x) : f \in \mathcal{F}\}} = \overline{\{g(x)\}}$ for all $x \in X$, then
$g : X \to Y$ is continuous. -/
theorem continuous_of_closure_eval_image_eq {ℱ : Set (SpecContinuousMap X Y)} {g : X → Y}
    (hcl : ∀ x : X, closure ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ) = closure {g x}) :
    Continuous g :=
  continuous_of_preimage_eq_biUnion (closure_eval_image_eq_iff_preimage_eq_biUnion.mp hcl)

/-- If $\overline{\{f(x) : f \in \mathcal{F}\}} = \overline{\{g(x)\}}$, then $g(x)$ is a least upper
bound of $\{f(x) : f \in \mathcal{F}\}$ in `Specialization Y`. -/
theorem isLUB_specialization_eval_of_closure_eval_image_eq {ℱ : Set (SpecContinuousMap X Y)}
    {g : X → Y} {x : X}
    (hcl : closure ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ) = closure {g x}) :
    IsLUB (Specialization.toEquiv '' ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ))
      (Specialization.toEquiv (g x)) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨_, ⟨f, hfℱ, rfl⟩, rfl⟩
    rw [Specialization.toEquiv_le_toEquiv, specializes_iff_mem_closure, ← hcl]
    exact subset_closure ⟨f, hfℱ, rfl⟩
  · obtain ⟨y, rfl⟩ := Specialization.toEquiv.surjective b
    rw [Specialization.toEquiv_le_toEquiv, specializes_iff_mem_closure]
    have hsub : (fun f : SpecContinuousMap X Y ↦ f x) '' ℱ ⊆ closure {y} := by
      rintro _ ⟨f, hfℱ, rfl⟩
      have hle : Specialization.toEquiv (f x) ≤ Specialization.toEquiv y :=
        hb ⟨f x, ⟨f, hfℱ, rfl⟩, rfl⟩
      rwa [Specialization.toEquiv_le_toEquiv, specializes_iff_mem_closure] at hle
    exact (hcl ▸ closure_minimal hsub isClosed_closure) (subset_closure (Set.mem_singleton (g x)))

/-- If $g^{-1}(V) = \bigcup_{f \in \mathcal{F}} f^{-1}(V)$ for every open $V \subseteq Y$, then
$g(x)$ is a least upper bound of $\{f(x) : f \in \mathcal{F}\}$ in `Specialization Y`. -/
theorem isLUB_specialization_eval_of_preimage_eq_biUnion {ℱ : Set (SpecContinuousMap X Y)}
    {g : X → Y} (hpre : ∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) (x : X) :
    IsLUB (Specialization.toEquiv '' ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ))
      (Specialization.toEquiv (g x)) :=
  isLUB_specialization_eval_of_closure_eval_image_eq
    (closure_eval_image_eq_iff_preimage_eq_biUnion.mpr hpre x)

/-- If $\overline{\{f(x) : f \in \mathcal{F}\}} = \overline{\{g(x)\}}$ for every $x \in X$, then $g$
is a least upper bound of $\mathcal{F}$ in `SpecContinuousMap X Y`. -/
theorem isLUB_specContinuousMap_of_closure_eval_image_eq {ℱ : Set (SpecContinuousMap X Y)}
    {g : SpecContinuousMap X Y}
    (hcl : ∀ x : X, closure ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ) = closure {g x}) :
    IsLUB ℱ g :=
  ⟨fun f hfℱ x ↦
      (isLUB_specialization_eval_of_closure_eval_image_eq (hcl x)).1 ⟨f x, ⟨f, hfℱ, rfl⟩, rfl⟩,
    fun _ hh x ↦ (isLUB_specialization_eval_of_closure_eval_image_eq (hcl x)).2
      (by rintro _ ⟨_, ⟨f, hfℱ, rfl⟩, rfl⟩; exact hh hfℱ x)⟩

/-- If $g^{-1}(V) = \bigcup_{f \in \mathcal{F}} f^{-1}(V)$ for every open $V \subseteq Y$, then $g$
is a least upper bound of $\mathcal{F}$ in `SpecContinuousMap X Y`. -/
theorem isLUB_specContinuousMap_of_preimage_eq_biUnion {ℱ : Set (SpecContinuousMap X Y)}
    {g : SpecContinuousMap X Y}
    (hpre : ∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) : IsLUB ℱ g :=
  isLUB_specContinuousMap_of_closure_eval_image_eq
    (closure_eval_image_eq_iff_preimage_eq_biUnion.mpr hpre)

/-- When $Y$ is $T_0$ and $g : X \to Y$ satisfies
$g^{-1}(V) = \bigcup_{f \in \mathcal{F}} f^{-1}(V)$ for every open $V \subseteq Y$, $g$ lifts to the
unique supremum of $\mathcal{F}$ in `SpecContinuousMap X Y`. -/
theorem existsUnique_isLUB_specContinuousMap_of_preimage_eq_biUnion [T0Space Y]
    {ℱ : Set (SpecContinuousMap X Y)} {g : X → Y}
    (hpre : ∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) :
    ∃! u : SpecContinuousMap X Y, IsLUB ℱ u ∧ (u : X → Y) = g := by
  let g' : SpecContinuousMap X Y := ⟨⟨g, continuous_of_preimage_eq_biUnion hpre⟩⟩
  have hlub : IsLUB ℱ g' := isLUB_specContinuousMap_of_preimage_eq_biUnion hpre
  exact ⟨g', ⟨hlub, rfl⟩, fun _ ⟨hulub, _⟩ ↦ hulub.unique hlub⟩

end BasicFunctionSpaceLemma

/-! ### 4. Condition `(S)` and Property $S$ on Function Spaces -/

section PropertyS

/-- Condition `(S)` for a $T_0$ topology $\mathcal{T}$ on $\mathbb{C}(X, Y)$ with respect to a
subset system $H$. -/
def HasConditionS (H : TopologicalSpace.SubsetSelection.{u}) (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (𝒯 : TopologicalSpace (SpecContinuousMap X Y))
    [hT0 : @T0Space (SpecContinuousMap X Y) 𝒯] : Prop :=
  ∀ ⦃ℱ : Set (SpecContinuousMap X Y)⦄,
    ℱ ∈ @TopologicalSpace.SubsetSelection.sets H (SpecContinuousMap X Y) 𝒯 hT0 →
    ∀ ⦃g : SpecContinuousMap X Y⦄,
      (∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) →
      g ∈ @closure (SpecContinuousMap X Y) 𝒯 ℱ
theorem hasConditionS_def (H : TopologicalSpace.SubsetSelection.{u}) (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (𝒯 : TopologicalSpace (SpecContinuousMap X Y))
    [hT0 : @T0Space (SpecContinuousMap X Y) 𝒯] :
    HasConditionS H X Y 𝒯 =
      (∀ ⦃ℱ : Set (SpecContinuousMap X Y)⦄,
        ℱ ∈ @TopologicalSpace.SubsetSelection.sets H (SpecContinuousMap X Y) 𝒯 hT0 →
        ∀ ⦃g : SpecContinuousMap X Y⦄,
          (∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) →
          g ∈ @closure (SpecContinuousMap X Y) 𝒯 ℱ) := rfl
@[simp, grind =] theorem hasConditionS_iff {H : TopologicalSpace.SubsetSelection.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)} [hT0 : @T0Space (SpecContinuousMap X Y) 𝒯] :
    HasConditionS H X Y 𝒯 ↔
      ∀ ⦃ℱ : Set (SpecContinuousMap X Y)⦄,
        ℱ ∈ @TopologicalSpace.SubsetSelection.sets H (SpecContinuousMap X Y) 𝒯 hT0 →
        ∀ ⦃g : SpecContinuousMap X Y⦄,
          (∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) →
          g ∈ @closure (SpecContinuousMap X Y) 𝒯 ℱ := Iff.rfl

/-- A topology $\mathcal{T}$ on $\mathbb{C}(X, Y)$ has *property $S$* with respect to $H$ if
$\mathcal{T}$ is order-compatible on $\mathbb{C}(X, Y)$ and satisfies condition `(S)`. -/
def HasPropertyS (H : TopologicalSpace.SubsetSelection.{u}) (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    (𝒯 : TopologicalSpace (SpecContinuousMap X Y)) : Prop :=
  ∃ hcompat : IsOrderCompatible (SpecContinuousMap X Y) 𝒯,
    @HasConditionS H X Y _ _ 𝒯 hcompat.t0Space
theorem hasPropertyS_def (H : TopologicalSpace.SubsetSelection.{u}) (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    (𝒯 : TopologicalSpace (SpecContinuousMap X Y)) :
    HasPropertyS H X Y 𝒯 =
      (∃ hcompat : IsOrderCompatible (SpecContinuousMap X Y) 𝒯,
        @HasConditionS H X Y _ _ 𝒯 hcompat.t0Space) := rfl
@[simp, grind =] theorem hasPropertyS_iff {H : TopologicalSpace.SubsetSelection.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)} :
    HasPropertyS H X Y 𝒯 ↔
      ∃ hcompat : IsOrderCompatible (SpecContinuousMap X Y) 𝒯,
        @HasConditionS H X Y _ _ 𝒯 hcompat.t0Space := Iff.rfl

/-- Property $S$ entails order-compatibility of $\mathcal{T}$ on `SpecContinuousMap X Y`. -/
theorem HasPropertyS.isOrderCompatible {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)} (h : HasPropertyS H X Y 𝒯) :
    IsOrderCompatible (SpecContinuousMap X Y) 𝒯 := h.1

/-- Property $S$ entails that `(SpecContinuousMap X Y, 𝒯)` is a $T_0$-space. -/
theorem HasPropertyS.t0Space {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)} (h : HasPropertyS H X Y 𝒯) :
    @T0Space (SpecContinuousMap X Y) 𝒯 := h.1.t0Space

/-- Property $S$ entails condition `(S)` (`HasConditionS`). -/
theorem HasPropertyS.hasConditionS {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)} (h : HasPropertyS H X Y 𝒯) :
    @HasConditionS H X Y _ _ 𝒯 h.t0Space := h.2

/-- Under `T0Space`, `HasPropertyS` is `IsOrderCompatible _ 𝒯 ∧ HasConditionS H X Y 𝒯`. -/
theorem hasPropertyS_iff_of_t0Space {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)} [hT0 : @T0Space (SpecContinuousMap X Y) 𝒯] :
    HasPropertyS H X Y 𝒯 ↔
      IsOrderCompatible (SpecContinuousMap X Y) 𝒯 ∧ HasConditionS H X Y 𝒯 :=
  ⟨fun ⟨hc, hs⟩ ↦ ⟨hc, hs⟩, fun ⟨hc, hs⟩ ↦ ⟨hc, hs⟩⟩

/-- Closure-equality characterization of property $S$ for order-compatible topologies. -/
theorem hasPropertyS_iff_closure_eq_closure_singleton {H : TopologicalSpace.SubsetSelection.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)}
    (hcompat : IsOrderCompatible (SpecContinuousMap X Y) 𝒯) :
    HasPropertyS H X Y 𝒯 ↔
      ∀ ⦃ℱ : Set (SpecContinuousMap X Y)⦄,
        ℱ ∈ @TopologicalSpace.SubsetSelection.sets H (SpecContinuousMap X Y) 𝒯 hcompat.t0Space →
        ∀ ⦃g : SpecContinuousMap X Y⦄,
          (∀ V : Set Y, IsOpen V → g ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V) →
          @closure (SpecContinuousMap X Y) 𝒯 ℱ = @closure (SpecContinuousMap X Y) 𝒯 {g} := by
  let _ : TopologicalSpace (SpecContinuousMap X Y) := 𝒯
  let _ : T0Space (SpecContinuousMap X Y) := hcompat.t0Space
  rw [hasPropertyS_iff_of_t0Space]
  refine ⟨fun ⟨_, hS⟩ ℱ hℱ g hpre ↦ ?_, fun hcl ↦ ⟨hcompat, fun ℱ hℱ g hpre ↦ ?_⟩⟩
  · have hlub : IsLUB ℱ g := isLUB_specContinuousMap_of_preimage_eq_biUnion hpre
    exact Set.Subset.antisymm
      (closure_minimal (fun f hfℱ ↦ (hcompat.2 f g).mpr (hlub.1 hfℱ)) isClosed_closure)
      (closure_minimal (Set.singleton_subset_iff.mpr (hS hℱ hpre)) isClosed_closure)
  · rw [hcl hℱ hpre]; exact subset_closure (Set.mem_singleton g)

end PropertyS

/-! ### 5. $H$-Sobriety vs. Property $S$, Plus Order-Compatibility Counterexamples -/

section HSobrietyAndPropertyS

/-- Without order-compatibility, if $\mathcal{T}$ is $T_0$, finer than `pointwiseTopology`, and
$H$-sober, then $\mathcal{T}$ satisfies condition `(S)` (`HasConditionS`). -/
theorem hasConditionS_of_isHSober {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)} [hT0 : @T0Space (SpecContinuousMap X Y) 𝒯]
    (hfiner : 𝒯 ≤ SpecContinuousMap.pointwiseTopology X Y)
    (hSober : @TopologicalSpace.SubsetSelection.IsHSober H (SpecContinuousMap X Y) 𝒯 hT0) :
    HasConditionS H X Y 𝒯 := by
  let _ : TopologicalSpace (SpecContinuousMap X Y) := 𝒯
  intro ℱ hℱ g hpre; obtain ⟨h, hh⟩ := hSober hℱ
  have hhg : h = g := by
    ext x
    have hev : Continuous (SpecContinuousMap.eval x) :=
      SpecContinuousMap.continuous_eval_of_le_pointwiseTopology hfiner x
    have hcl_eq : closure ({h x} : Set Y) = closure ({g x} : Set Y) := by
      calc
        closure ({h x} : Set Y)
          = closure (SpecContinuousMap.eval x '' ({h} : Set (SpecContinuousMap X Y))) := by
              rw [Set.image_singleton]; rfl
        _ = closure (SpecContinuousMap.eval x '' closure ({h} : Set (SpecContinuousMap X Y))) :=
              (closure_image_closure hev).symm
        _ = closure (SpecContinuousMap.eval x '' closure ℱ) := by rw [hh.def]
        _ = closure (SpecContinuousMap.eval x '' ℱ) := closure_image_closure hev
        _ = closure ({g x} : Set Y) :=
              closure_eval_image_eq_iff_preimage_eq_biUnion.mpr hpre x
    exact (inseparable_iff_closure_eq.mpr hcl_eq).eq
  exact hhg ▸ hh.mem

/-- Repaired implication $(1) \Rightarrow (2)$: for any order-compatible topology $\mathcal{T}$ on
$\mathbb{C}(X, Y)$ finer than `pointwiseTopology`, $H$-sobriety implies `HasPropertyS`. -/
theorem hasPropertyS_of_isHSober {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)}
    (hcompat : IsOrderCompatible (SpecContinuousMap X Y) 𝒯)
    (hfiner : 𝒯 ≤ SpecContinuousMap.pointwiseTopology X Y)
    (hSober :
      @TopologicalSpace.SubsetSelection.IsHSober H (SpecContinuousMap X Y) 𝒯 hcompat.t0Space) :
    HasPropertyS H X Y 𝒯 := by
  let _ : TopologicalSpace (SpecContinuousMap X Y) := 𝒯
  let _ : T0Space (SpecContinuousMap X Y) := hcompat.t0Space
  exact ⟨hcompat, hasConditionS_of_isHSober hfiner hSober⟩

/-- Implication $(2) \Rightarrow (1)$: if $Y$ is $H$-sober and $\mathcal{T}$ is an order-compatible
topology finer than `pointwiseTopology` with property $S$, then $(\mathbb{C}(X, Y), \mathcal{T})$
is $H$-sober. -/
theorem isHSober_of_hasPropertyS {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y] (hY : H.IsHSober Y)
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)}
    (hcompat : IsOrderCompatible (SpecContinuousMap X Y) 𝒯)
    (hfiner : 𝒯 ≤ SpecContinuousMap.pointwiseTopology X Y) (hS : HasPropertyS H X Y 𝒯) :
    @TopologicalSpace.SubsetSelection.IsHSober H (SpecContinuousMap X Y) 𝒯 hcompat.t0Space := by
  have hcl_char := (hasPropertyS_iff_closure_eq_closure_singleton hcompat).mp hS
  let _ : TopologicalSpace (SpecContinuousMap X Y) := 𝒯
  let _ : T0Space (SpecContinuousMap X Y) := hcompat.t0Space
  intro ℱ hℱ
  have hex : ∀ x : X, ∃ y : Y,
      closure ((fun f : SpecContinuousMap X Y ↦ f x) '' ℱ) = closure {y} := fun x ↦ by
    obtain ⟨y, hy⟩ := hY (H.image_mem
      (SpecContinuousMap.continuous_eval_of_le_pointwiseTopology hfiner x) hℱ)
    exact ⟨y, hy.def.symm⟩
  choose g₀ hg₀ using hex
  have hpre : ∀ V : Set Y, IsOpen V → g₀ ⁻¹' V = ⋃ f ∈ ℱ, f ⁻¹' V :=
    closure_eval_image_eq_iff_preimage_eq_biUnion.mp hg₀
  exact ⟨⟨⟨g₀, continuous_of_preimage_eq_biUnion hpre⟩⟩, (hcl_char hℱ hpre).symm⟩

/-- **Repaired $H$-Sobriety vs. Property $S$ Theorem**: when $Y$ is $H$-sober and $\mathcal{T}$ is
order-compatible and finer than `pointwiseTopology`, $(\mathbb{C}(X, Y), \mathcal{T})$ is $H$-sober
if and only if $\mathcal{T}$ has property $S$ with respect to $H$. -/
theorem isHSober_iff_hasPropertyS {H : TopologicalSpace.SubsetSelection.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y] (hY : H.IsHSober Y)
    {𝒯 : TopologicalSpace (SpecContinuousMap X Y)}
    (hcompat : IsOrderCompatible (SpecContinuousMap X Y) 𝒯)
    (hfiner : 𝒯 ≤ SpecContinuousMap.pointwiseTopology X Y) :
    @TopologicalSpace.SubsetSelection.IsHSober H (SpecContinuousMap X Y) 𝒯 hcompat.t0Space ↔
      HasPropertyS H X Y 𝒯 :=
  ⟨hasPropertyS_of_isHSober hcompat hfiner, isHSober_of_hasPropertyS hY hcompat hfiner⟩

/-! #### Counterexample 1: Discrete Topology on $\mathbb{C}(1, \Sigma 2)$ Refutes `(1) → (2)` -/

private lemma quasiSober_withUpperSet_bool : QuasiSober (Topology.WithUpperSet Bool) := by
  have : Finite (Topology.WithUpperSet Bool) :=
    Finite.of_equiv Bool Topology.WithUpperSet.toUpperSet
  exact TopologicalSpace.quasiSober_of_finite

local instance : T0Space (Topology.WithUpperSet Bool) := t0Space_withUpperSet Bool

/-- Equipped with the discrete topology `⊥`, `SpecContinuousMap PUnit.{1} (WithUpperSet Bool)` is
$T_0$. -/
theorem t0Space_bot_specContinuousMap_punit_withUpperSet_bool :
    @T0Space (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) ⊥ := by
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) := ⊥
  have : DiscreteTopology (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) := ⟨rfl⟩
  infer_instance

/-- For every $R$-subset system $H$, `(SpecContinuousMap PUnit.{1} (WithUpperSet Bool), ⊥)` is
$H$-sober. -/
theorem isHSober_bot_specContinuousMap_punit_withUpperSet_bool
    {H : TopologicalSpace.SubsetSelection.{0}} (hH : H.IsIrreducible) :
    @TopologicalSpace.SubsetSelection.IsHSober H
      (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) ⊥
      t0Space_bot_specContinuousMap_punit_withUpperSet_bool := by
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) := ⊥
  have : T0Space (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) :=
    t0Space_bot_specContinuousMap_punit_withUpperSet_bool
  have : Finite (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) :=
    Finite.of_injective (fun f ↦ Topology.WithUpperSet.ofUpperSet (f PUnit.unit))
      fun _ _ h ↦ by ext ⟨⟩; exact Topology.WithUpperSet.ofUpperSet_inj.mp h
  have : QuasiSober (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) :=
    TopologicalSpace.quasiSober_of_finite
  exact TopologicalSpace.SubsetSelection.IsHSober.of_quasiSober hH _

/-- The discrete topology `⊥` on `SpecContinuousMap PUnit.{1} (WithUpperSet Bool)` is not
order-compatible. -/
theorem not_isOrderCompatible_bot_specContinuousMap_punit_withUpperSet_bool :
    ¬ IsOrderCompatible (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) ⊥ := by
  intro hcompat
  let f₀ := SpecContinuousMap.const PUnit.{1} (Topology.WithUpperSet.toUpperSet false)
  let f₁ := SpecContinuousMap.const PUnit.{1} (Topology.WithUpperSet.toUpperSet true)
  have hle : f₀ ≤ f₁ := by
    rw [SpecContinuousMap.le_iff_mem_closure]; intro _
    rw [SpecContinuousMap.const_apply, SpecContinuousMap.const_apply,
      Topology.IsUpperSet.closure_singleton, Set.mem_Iic]; exact Bool.false_le true
  have hmem : f₀ ∈ @closure (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) ⊥ {f₁} :=
    (hcompat.2 f₀ f₁).mpr hle
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) := ⊥
  have : DiscreteTopology (SpecContinuousMap PUnit.{1} (Topology.WithUpperSet Bool)) := ⟨rfl⟩
  rw [(isClosed_discrete ({f₁} : Set _)).closure_eq, Set.mem_singleton_iff] at hmem
  exact Bool.false_ne_true
    (Topology.WithUpperSet.toUpperSet.injective (DFunLike.congr_fun hmem PUnit.unit))

/-- Counterexample refuting `(1) → (2)` without order-compatibility of $\mathcal{T}$. -/
theorem not_hasPropertyS_bot_specContinuousMap_punit_withUpperSet_bool
    (H : TopologicalSpace.SubsetSelection.{0}) :
    ¬ HasPropertyS H PUnit.{1} (Topology.WithUpperSet Bool) ⊥ :=
  fun hS ↦ not_isOrderCompatible_bot_specContinuousMap_punit_withUpperSet_bool hS.isOrderCompatible

/-- Bundled witness refuting `(1) → (2)` without order-compatibility of $\mathcal{T}$ for every
$R$-subset system $H$. -/
theorem exists_finer_pointwise_isHSober_not_hasPropertyS
    {H : TopologicalSpace.SubsetSelection.{0}} (hH : H.IsIrreducible) :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : T0Space X) (_ : T0Space Y) (𝒯 : TopologicalSpace (SpecContinuousMap X Y))
      (hT0 : @T0Space (SpecContinuousMap X Y) 𝒯),
      QuasiSober X ∧ QuasiSober Y ∧ H.IsHSober Y ∧
      𝒯 ≤ SpecContinuousMap.pointwiseTopology X Y ∧
      @TopologicalSpace.SubsetSelection.IsHSober H (SpecContinuousMap X Y) 𝒯 hT0 ∧
      ¬ HasPropertyS H X Y 𝒯 := by
  have : QuasiSober (Topology.WithUpperSet Bool) := quasiSober_withUpperSet_bool
  exact ⟨PUnit.{1}, Topology.WithUpperSet Bool, inferInstance, inferInstance, inferInstance,
    t0Space_withUpperSet Bool, ⊥, t0Space_bot_specContinuousMap_punit_withUpperSet_bool,
    TopologicalSpace.quasiSober_of_finite, ‹_›,
    TopologicalSpace.SubsetSelection.IsHSober.of_quasiSober hH _, bot_le,
    isHSober_bot_specContinuousMap_punit_withUpperSet_bool hH,
    not_hasPropertyS_bot_specContinuousMap_punit_withUpperSet_bool H⟩

/-! #### Counterexample 2: Finer Topology on $\mathbb{C}(1, \Sigma(\mathbb{N} \cup \{\top\}))$
Refutes `(2) → (1)` -/

private lemma withTop_nat_cases (z : WithTop ℕ) : z = ⊤ ∨ ∃ n : ℕ, z = (n : WithTop ℕ) :=
  (eq_or_ne z ⊤).imp id fun hne ↦ let ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne; ⟨n, hn.symm⟩

private lemma nat_coe_le_iff {a b : ℕ} : ((a : WithTop ℕ) ≤ (b : WithTop ℕ)) ↔ a ≤ b :=
  WithTop.coe_le_coe

private lemma zero_coe_le_withTop (z : WithTop ℕ) : ((0 : ℕ) : WithTop ℕ) ≤ z :=
  (withTop_nat_cases z).elim (fun h ↦ h ▸ le_top) fun ⟨k, hk⟩ ↦
    hk ▸ nat_coe_le_iff.mpr (Nat.zero_le k)

private lemma isLUB_range_coe_withTop_nat :
    IsLUB (Set.range (fun n : ℕ ↦ (n : WithTop ℕ))) (⊤ : WithTop ℕ) :=
  ⟨fun _ _ ↦ le_top, fun b hb ↦ (withTop_nat_cases b).elim (fun h ↦ h ▸ le_rfl) fun ⟨m, hm⟩ ↦
    False.elim (Nat.not_succ_le_self m (nat_coe_le_iff.mp (hm ▸ hb ⟨m + 1, rfl⟩)))⟩

/-- Open subsets of `Topology.WithScott (WithTop ℕ)` are `∅` and `Set.Ici (toScott ↑n)`. -/
theorem isOpen_withScott_withTop_nat_iff {U : Set (Topology.WithScott (WithTop ℕ))} :
    IsOpen U ↔ U = ∅ ∨ ∃ n : ℕ, U = Set.Ici (Topology.WithScott.toScott (n : WithTop ℕ)) := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
  refine ⟨fun ⟨hUup, hUinacc⟩ ↦ ?_, ?_⟩
  · rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl rfl
    · right
      have htop : Topology.WithScott.toScott (⊤ : WithTop ℕ) ∈ U :=
        hUup (le_top : Topology.WithScott.ofScott x₀ ≤ ⊤) hx₀
      let C : Set (Topology.WithScott (WithTop ℕ)) :=
        Set.range (fun n : ℕ ↦ Topology.WithScott.toScott (n : WithTop ℕ))
      have hCne : C.Nonempty := ⟨Topology.WithScott.toScott ((0 : ℕ) : WithTop ℕ), 0, rfl⟩
      have hCdir : DirectedOn (· ≤ ·) C := by
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        exact ⟨Topology.WithScott.toScott ((max m n : ℕ) : WithTop ℕ), ⟨max m n, rfl⟩,
          nat_coe_le_iff.mpr (le_max_left m n), nat_coe_le_iff.mpr (le_max_right m n)⟩
      obtain ⟨_, ⟨n, rfl⟩, hnU⟩ := hUinacc hCne hCdir isLUB_range_coe_withTop_nat htop
      classical
      have hex : ∃ k : ℕ, Topology.WithScott.toScott (k : WithTop ℕ) ∈ U := ⟨n, hnU⟩
      let n₀ : ℕ := Nat.find hex
      refine ⟨n₀, Set.Subset.antisymm (fun z hzU ↦ ?_) (fun z hz ↦ hUup hz (Nat.find_spec hex))⟩
      change (n₀ : WithTop ℕ) ≤ Topology.WithScott.ofScott z
      rcases withTop_nat_cases (Topology.WithScott.ofScott z) with htopz | ⟨k, hk⟩
      · rw [htopz]; exact le_top
      · have hkU : Topology.WithScott.toScott (k : WithTop ℕ) ∈ U :=
          (Topology.WithScott.ofScott_inj.mp hk.symm :
            Topology.WithScott.toScott (k : WithTop ℕ) = z).symm ▸ hzU
        rw [hk]; exact nat_coe_le_iff.mpr (Nat.find_min' hex hkU)
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨isUpperSet_empty, fun _ _ _ _ _ h ↦ False.elim h⟩
    · refine ⟨IsUpperSet.Ici _, fun D hDne _ u hu hnu ↦ ?_⟩
      by_contra hnot
      have hmiss : ∀ d ∈ D, ¬ ((n : WithTop ℕ) ≤ Topology.WithScott.ofScott d) :=
        fun d hdD hnd ↦ hnot ⟨d, hdD, hnd⟩
      cases n with
      | zero =>
        obtain ⟨d, hdD⟩ := hDne
        exact hmiss d hdD (zero_coe_le_withTop (Topology.WithScott.ofScott d))
      | succ m =>
        have hub : Topology.WithScott.toScott (m : WithTop ℕ) ∈ upperBounds D := fun d hdD ↦ by
          have hnd := hmiss d hdD
          rcases withTop_nat_cases (Topology.WithScott.ofScott d) with htopd | ⟨k, hk⟩
          · exact False.elim (hnd (htopd ▸ le_top))
          · have _ : ¬ (m + 1 ≤ k) := fun hmk ↦ hnd (hk ▸ nat_coe_le_iff.mpr hmk)
            change Topology.WithScott.ofScott d ≤ (m : WithTop ℕ)
            rw [hk]; exact nat_coe_le_iff.mpr (by omega)
        exact Nat.not_succ_le_self m (nat_coe_le_iff.mp
          ((hnu : ((m + 1 : ℕ) : WithTop ℕ) ≤ Topology.WithScott.ofScott u).trans (hu.2 hub)))

/-- The Scott space `Topology.WithScott (WithTop ℕ)` is sober (`T0Space` and `QuasiSober`). -/
theorem quasiSober_withScott_withTop_nat : QuasiSober (Topology.WithScott (WithTop ℕ)) := by
  refine ⟨fun {F} hFirr hFcl ↦ ?_⟩
  rcases isOpen_withScott_withTop_nat_iff.mp hFcl.isOpen_compl with hFc_empty | ⟨n, hFc⟩
  · refine ⟨Topology.WithScott.toScott (⊤ : WithTop ℕ), ?_⟩
    rw [isGenericPoint_def, Topology.IsScott.closure_singleton, compl_empty_iff.mp hFc_empty]
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ (le_top : Topology.WithScott.ofScott z ≤ ⊤)⟩
  · cases n with
    | zero =>
      have hFc_univ : Fᶜ = Set.univ := by
        rw [hFc]; ext z
        exact ⟨fun _ ↦ trivial, fun _ ↦ zero_coe_le_withTop (Topology.WithScott.ofScott z)⟩
      exact False.elim (hFirr.nonempty.ne_empty (compl_univ_iff.mp hFc_univ))
    | succ m =>
      refine ⟨Topology.WithScott.toScott (m : WithTop ℕ), ?_⟩
      rw [isGenericPoint_def, Topology.IsScott.closure_singleton, ← compl_compl F, hFc]
      ext z; simp only [Set.mem_Iic, Set.mem_compl_iff, Set.mem_Ici]
      change Topology.WithScott.ofScott z ≤ (m : WithTop ℕ) ↔
        ¬ (((m + 1 : ℕ) : WithTop ℕ) ≤ Topology.WithScott.ofScott z)
      rcases withTop_nat_cases (Topology.WithScott.ofScott z) with htopz | ⟨k, hk⟩
      · rw [htopz]; simp
      · rw [hk, nat_coe_le_iff, nat_coe_le_iff]; omega

private abbrev evWithTopNat
    (f : SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) : WithTop ℕ :=
  Topology.WithScott.ofScott (f PUnit.unit)
private abbrev constWithTopNat (z : WithTop ℕ) :
    SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ)) :=
  SpecContinuousMap.const PUnit.{1} (Topology.WithScott.toScott z)
private lemma constWithTopNat_ev
    (f : SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :
    constWithTopNat (evWithTopNat f) = f := by ext ⟨⟩; rfl
private lemma evWithTopNat_le_iff
    {f g : SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))} :
    f ≤ g ↔ evWithTopNat f ≤ evWithTopNat g := by
  rw [SpecContinuousMap.le_iff_mem_closure]
  refine ⟨fun h ↦ ?_, fun h ⟨⟩ ↦ ?_⟩
  · have hm := h PUnit.unit; rwa [Topology.IsScott.closure_singleton, Set.mem_Iic] at hm
  · rw [Topology.IsScott.closure_singleton, Set.mem_Iic]; exact h

/-- The finite-value locus `{f | f () ≠ ⊤}` in
`SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))`. -/
def finiteLocusWithTopNat :
    Set (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
  {f | Topology.WithScott.ofScott (f PUnit.unit) ≠ ⊤}

/-- Topology $\mathcal{T}$ on `SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))`
generated by `pointwiseTopology` (equivalently the Scott topology) together with
`{f | f () ≠ ⊤}`. -/
@[instance_reducible]
def scottFiniteComplementTopology :
    TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
  SpecContinuousMap.pointwiseTopology PUnit.{1} (Topology.WithScott (WithTop ℕ)) ⊓
    TopologicalSpace.generateFrom {finiteLocusWithTopNat}

private lemma scott_eq_pointwiseTopology_withTop_nat :
    Topology.scott (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) Set.univ =
      SpecContinuousMap.pointwiseTopology PUnit.{1} (Topology.WithScott (WithTop ℕ)) := by
  let Y := Topology.WithScott (WithTop ℕ)
  let e : SpecContinuousMap PUnit.{1} Y ≃o WithTop ℕ :=
    { toFun := evWithTopNat, invFun := constWithTopNat,
      left_inv := constWithTopNat_ev, right_inv := fun _ ↦ rfl,
      map_rel_iff' := evWithTopNat_le_iff.symm }
  let hHomeo : ScottFunctionSpace PUnit.{1} Y ≃ₜ Y := withScottHomeomorphOfOrderIso e
  refine le_antisymm ?_ fun W hW ↦ ?_
  · rw [SpecContinuousMap.pointwiseTopology_eq_generateFrom]
    exact le_generateFrom fun _ ⟨⟨⟩, V, hV, hS⟩ ↦ hS ▸ hV.preimage hHomeo.continuous
  · have heq : W = SpecContinuousMap.pointwiseSubbasic PUnit.unit
        (hHomeo.symm ⁻¹' (Topology.WithScott.ofScott ⁻¹' W)) := by
      ext f; change f ∈ W ↔ constWithTopNat (evWithTopNat f) ∈ W; rw [constWithTopNat_ev]
    exact heq ▸ SpecContinuousMap.isOpen_pointwiseTopology_pointwiseSubbasic
      (hW.preimage hHomeo.symm.continuous)

/-- `scottFiniteComplementTopology` equals the topology generated by the Scott-open sets of
`SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))` together with `{f | f () ≠ ⊤}`. -/
theorem scottFiniteComplementTopology_eq_generateFrom :
    scottFiniteComplementTopology =
      TopologicalSpace.generateFrom
        ({W | @IsOpen _ (Topology.scott _ Set.univ) W} ∪ {finiteLocusWithTopNat}) := by
  change SpecContinuousMap.pointwiseTopology PUnit.{1} _ ⊓
      TopologicalSpace.generateFrom {finiteLocusWithTopNat} = _
  rw [← scott_eq_pointwiseTopology_withTop_nat]
  refine le_antisymm ?_ (le_inf
    (fun W hW ↦ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl hW))
    (le_generateFrom fun W hW ↦ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr hW)))
  refine le_generateFrom ?_
  rintro W (hW | hW)
  · exact @inf_le_left (TopologicalSpace _) _ _ _ W hW
  · exact @inf_le_right (TopologicalSpace _) _ _ _ W
      (TopologicalSpace.isOpen_generateFrom_of_mem hW)

private lemma nhds_scottFiniteComplementTopology_top :
    @nhds _ scottFiniteComplementTopology (constWithTopNat ⊤) =
      @nhds _ (SpecContinuousMap.pointwiseTopology PUnit.{1} (Topology.WithScott (WithTop ℕ)))
        (constWithTopNat ⊤) := by
  unfold scottFiniteComplementTopology; rw [nhds_inf, nhds_generateFrom]
  have htop : (⨅ s ∈ {s : Set _ | constWithTopNat ⊤ ∈ s ∧ s ∈ ({finiteLocusWithTopNat} : Set _)},
      Filter.principal s) = ⊤ :=
    iInf_eq_top.mpr fun s ↦ iInf_eq_top.mpr fun ⟨htop_s, hs⟩ ↦
      False.elim (((Set.mem_singleton_iff.mp hs) ▸ htop_s :
        constWithTopNat ⊤ ∈ finiteLocusWithTopNat) rfl)
  rw [htop, inf_top_eq]

private lemma isClosed_singleton_top_scottFiniteComplementTopology :
    @IsClosed _ scottFiniteComplementTopology {constWithTopNat ⊤} := by
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    scottFiniteComplementTopology
  have hopen : IsOpen finiteLocusWithTopNat :=
    @inf_le_right (TopologicalSpace _) _ _ _ _
      (TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _))
  have hcompl : finiteLocusWithTopNatᶜ = {constWithTopNat ⊤} := by
    ext f; change ¬ (evWithTopNat f ≠ ⊤) ↔ f = constWithTopNat ⊤; rw [not_not]
    exact ⟨fun h ↦ by rw [← constWithTopNat_ev f, h], fun h ↦ congrArg evWithTopNat h⟩
  exact hcompl ▸ hopen.isClosed_compl

private lemma specializes_scottFiniteComplementTopology_coe {k m : ℕ} (hkm : k ≤ m) :
    @Specializes _ scottFiniteComplementTopology (constWithTopNat m) (constWithTopNat k) := by
  unfold scottFiniteComplementTopology
  change @nhds _ (_ ⊓ _) (constWithTopNat m) ≤ @nhds _ (_ ⊓ _) (constWithTopNat k)
  rw [nhds_inf, nhds_inf]
  refine inf_le_inf ?_ ?_
  · rw [← scott_eq_pointwiseTopology_withTop_nat]
    let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
      Topology.scott _ Set.univ
    change constWithTopNat m ⤳ constWithTopNat k
    rw [specializes_iff_mem_closure, (isOrderCompatible_scott _).2]
    exact evWithTopNat_le_iff.mpr (nat_coe_le_iff.mpr hkm)
  · rw [nhds_generateFrom, nhds_generateFrom]
    refine le_iInf₂ fun s ⟨_, hs⟩ ↦ iInf₂_le s ⟨?_, hs⟩
    rw [Set.mem_singleton_iff] at hs; subst hs; exact WithTop.coe_ne_top

/-- `scottFiniteComplementTopology` is a $T_0$ topology. -/
theorem t0Space_scottFiniteComplementTopology :
    @T0Space (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ)))
      scottFiniteComplementTopology := by
  have : T0Space (Topology.WithScott (WithTop ℕ)) := t0Space_withScott
  refine (@t0Space_iff_inseparable _ scottFiniteComplementTopology).mpr fun f g hfg ↦ ?_
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    SpecContinuousMap.pointwiseTopology PUnit.{1} (Topology.WithScott (WithTop ℕ))
  have : T0Space (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    SpecContinuousMap.t0Space_pointwiseTopology
  exact (inseparable_iff_forall_isOpen.mpr fun W hW ↦
    (@inseparable_iff_forall_isOpen _ scottFiniteComplementTopology).mp hfg W
      (@inf_le_left (TopologicalSpace _) _ _ _ W hW)).eq

/-- `scottFiniteComplementTopology` is strictly finer than `pointwiseTopology`. -/
theorem scottFiniteComplementTopology_lt_pointwiseTopology :
    scottFiniteComplementTopology <
      SpecContinuousMap.pointwiseTopology PUnit.{1} (Topology.WithScott (WithTop ℕ)) := by
  refine lt_of_le_not_ge inf_le_left fun hle ↦ ?_
  let τ_pt := SpecContinuousMap.pointwiseTopology PUnit.{1} (Topology.WithScott (WithTop ℕ))
  have hcl_pt : @IsClosed _ τ_pt {constWithTopNat ⊤} :=
    (@isOpen_compl_iff _ _ τ_pt).mp
      (hle _ ((@isOpen_compl_iff _ _ scottFiniteComplementTopology).mpr
        isClosed_singleton_top_scottFiniteComplementTopology))
  have hmem : constWithTopNat ((0 : ℕ) : WithTop ℕ) ∈ @closure _ τ_pt {constWithTopNat ⊤} := by
    change _ ∈ @closure _ (SpecContinuousMap.pointwiseTopology PUnit.{1} _) _
    rw [← scott_eq_pointwiseTopology_withTop_nat, (isOrderCompatible_scott _).2,
      evWithTopNat_le_iff]; exact le_top
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) := τ_pt
  rw [hcl_pt.closure_eq, Set.mem_singleton_iff] at hmem
  exact WithTop.coe_ne_top (congrArg evWithTopNat hmem)

private lemma mem_closure_scottFiniteComplementTopology_top_of_forall_nat
    {S : Set (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ)))}
    (hS : ∀ n : ℕ, ∃ f ∈ S, (n : WithTop ℕ) ≤ evWithTopNat f) :
    constWithTopNat ⊤ ∈ @closure _ scottFiniteComplementTopology S := by
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    scottFiniteComplementTopology
  rw [mem_closure_iff_nhds, nhds_scottFiniteComplementTopology_top,
    SpecContinuousMap.pointwiseTopology_eq_induced_pi, nhds_induced, nhds_pi]
  intro W hW
  obtain ⟨P, hP, hPW⟩ := Filter.mem_comap.mp hW
  obtain ⟨I, _, t, ht, hIt⟩ := Filter.mem_pi.mp hP
  obtain ⟨V, hVt, hVopen, htopV⟩ := mem_nhds_iff.mp (ht PUnit.unit)
  rcases isOpen_withScott_withTop_nat_iff.mp hVopen with rfl | ⟨n, rfl⟩
  · exact False.elim htopV
  · obtain ⟨f, hfS, hnf⟩ := hS n
    exact ⟨f, hPW (hIt fun ⟨⟩ _ ↦ hVt hnf), hfS⟩

/-- `scottFiniteComplementTopology` satisfies condition `(S)` for every subset system $H$. -/
theorem hasConditionS_scottFiniteComplementTopology (H : TopologicalSpace.SubsetSelection.{0}) :
    @HasConditionS H PUnit.{1} (Topology.WithScott (WithTop ℕ)) _ _
      scottFiniteComplementTopology t0Space_scottFiniteComplementTopology := by
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    scottFiniteComplementTopology
  intro ℱ _ g hpre
  have hlub : IsLUB ℱ g := isLUB_specContinuousMap_of_preimage_eq_biUnion hpre
  rcases withTop_nat_cases (evWithTopNat g) with htopg | ⟨m, hm⟩
  · have hgeq : g = constWithTopNat ⊤ := by rw [← constWithTopNat_ev g, htopg]
    rw [hgeq]
    refine mem_closure_scottFiniteComplementTopology_top_of_forall_nat fun n ↦ ?_
    let V : Set (Topology.WithScott (WithTop ℕ)) :=
      Set.Ici (Topology.WithScott.toScott (n : WithTop ℕ))
    have hu : PUnit.unit ∈ ⋃ f ∈ ℱ, f ⁻¹' V := by
      rw [← hpre V (isOpen_withScott_withTop_nat_iff.mpr (Or.inr ⟨n, rfl⟩)), hgeq]
      exact (le_top : (n : WithTop ℕ) ≤ ⊤)
    obtain ⟨f, hfℱ, hfV⟩ := Set.mem_iUnion₂.mp hu
    exact ⟨f, hfℱ, hfV⟩
  · let V : Set (Topology.WithScott (WithTop ℕ)) :=
      Set.Ici (Topology.WithScott.toScott (m : WithTop ℕ))
    have hu : PUnit.unit ∈ ⋃ f ∈ ℱ, f ⁻¹' V := by
      rw [← hpre V (isOpen_withScott_withTop_nat_iff.mpr (Or.inr ⟨m, rfl⟩))]
      change (m : WithTop ℕ) ≤ evWithTopNat g; rw [hm]
    obtain ⟨f, hfℱ, hfV⟩ := Set.mem_iUnion₂.mp hu
    have hfeq : g = f := by
      rw [← constWithTopNat_ev g, ← constWithTopNat_ev f,
        le_antisymm (hm ▸ hfV) (evWithTopNat_le_iff.mp (hlub.1 hfℱ))]
    exact hfeq ▸ subset_closure hfℱ

/-- `(SpecContinuousMap PUnit.{1} (WithScott (WithTop ℕ)), scottFiniteComplementTopology)` is not a
$d$-space. -/
theorem not_isDSpace_scottFiniteComplementTopology :
    ¬ @TopologicalSpace.IsDSpace
      (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ)))
      scottFiniteComplementTopology := by
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    scottFiniteComplementTopology
  intro hD
  let D : Set (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    Set.range (fun n : ℕ ↦ constWithTopNat n)
  have hDdir : TopologicalSpace.IsDirectedSet D := by
    refine ⟨⟨constWithTopNat ((0 : ℕ) : WithTop ℕ), 0, rfl⟩, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨constWithTopNat ((max m n : ℕ) : WithTop ℕ), ⟨max m n, rfl⟩,
      specializes_scottFiniteComplementTopology_coe (le_max_left m n),
      specializes_scottFiniteComplementTopology_coe (le_max_right m n)⟩
  have htop_cl : constWithTopNat ⊤ ∈ closure D :=
    mem_closure_scottFiniteComplementTopology_top_of_forall_nat fun n ↦
      ⟨constWithTopNat n, ⟨n, rfl⟩, le_rfl⟩
  have hclD : closure D = Set.univ := Set.Subset.antisymm (subset_univ _) fun f _ ↦ by
    rcases withTop_nat_cases (evWithTopNat f) with htop | ⟨m, hm⟩
    · exact (by rw [← constWithTopNat_ev f, htop] : f = constWithTopNat ⊤) ▸ htop_cl
    · exact (by rw [← constWithTopNat_ev f, hm] : f = constWithTopNat m) ▸ subset_closure ⟨m, rfl⟩
  obtain ⟨h, hh⟩ := hD.exists_isGenericPoint_of_isDirectedSet hDdir
  have hclh : closure ({h} : Set _) = Set.univ := hh.def.trans hclD
  rw [← constWithTopNat_ev h] at hclh
  rcases withTop_nat_cases (evWithTopNat h) with htoph | ⟨m, hm⟩
  · rw [htoph, isClosed_singleton_top_scottFiniteComplementTopology.closure_eq] at hclh
    have hmem : constWithTopNat ((0 : ℕ) : WithTop ℕ) ∈ ({constWithTopNat ⊤} : Set _) :=
      hclh.symm ▸ trivial
    exact WithTop.coe_ne_top (congrArg evWithTopNat (Set.mem_singleton_iff.mp hmem))
  · rw [hm] at hclh
    let U := SpecContinuousMap.pointwiseSubbasic PUnit.unit
      (Set.Ici (Topology.WithScott.toScott ((m + 1 : ℕ) : WithTop ℕ)))
    have hUopen : IsOpen U := @inf_le_left (TopologicalSpace _) _ _ _ U
      (SpecContinuousMap.isOpen_pointwiseTopology_pointwiseSubbasic
        (isOpen_withScott_withTop_nat_iff.mpr (Or.inr ⟨m + 1, rfl⟩)))
    have hmem : constWithTopNat ((m + 1 : ℕ) : WithTop ℕ) ∈ closure ({constWithTopNat m} : Set _) :=
      hclh.symm ▸ trivial
    obtain ⟨_, hyU, hy_eq⟩ := mem_closure_iff.mp hmem U hUopen
      (le_rfl : ((m + 1 : ℕ) : WithTop ℕ) ≤ (m + 1 : ℕ))
    rw [Set.mem_singleton_iff.mp hy_eq] at hyU
    exact Nat.not_succ_le_self m (nat_coe_le_iff.mp hyU)

/-- For every subset system $H$ with $\mathcal{D} \le H$,
`(SpecContinuousMap PUnit.{1} (WithScott (WithTop ℕ)), scottFiniteComplementTopology)` is not
$H$-sober. -/
theorem not_isHSober_scottFiniteComplementTopology {H : TopologicalSpace.SubsetSelection.{0}}
    (hDH : TopologicalSpace.SubsetSelection.directed ≤ H) :
    ¬ @TopologicalSpace.SubsetSelection.IsHSober H
      (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ)))
      scottFiniteComplementTopology t0Space_scottFiniteComplementTopology := by
  let _ : TopologicalSpace (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    scottFiniteComplementTopology
  have : T0Space (SpecContinuousMap PUnit.{1} (Topology.WithScott (WithTop ℕ))) :=
    t0Space_scottFiniteComplementTopology
  exact fun hSober ↦ not_isDSpace_scottFiniteComplementTopology
    ((isHSober_directed_iff_isDSpace _).mp (hSober.mono hDH))

/-- Bundled witness refuting `(2) → (1)` without order-compatibility of $\mathcal{T}$ even if
order-compatibility is omitted from Definition 3.2 (`HasConditionS`). -/
theorem exists_quasiSober_finer_pointwise_hasConditionS_not_isHSober
    {H : TopologicalSpace.SubsetSelection.{0}} (hH : H.IsIrreducible)
    (hDH : TopologicalSpace.SubsetSelection.directed ≤ H) :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : T0Space X) (_ : T0Space Y) (𝒯 : TopologicalSpace (SpecContinuousMap X Y))
      (hT0 : @T0Space (SpecContinuousMap X Y) 𝒯),
      QuasiSober X ∧ QuasiSober Y ∧ H.IsHSober Y ∧
      𝒯 < SpecContinuousMap.pointwiseTopology X Y ∧
      @HasConditionS H X Y _ _ 𝒯 hT0 ∧
      ¬ @TopologicalSpace.SubsetSelection.IsHSober H (SpecContinuousMap X Y) 𝒯 hT0 := by
  have : T0Space (Topology.WithScott (WithTop ℕ)) := t0Space_withScott
  have : QuasiSober (Topology.WithScott (WithTop ℕ)) := quasiSober_withScott_withTop_nat
  exact ⟨PUnit.{1}, Topology.WithScott (WithTop ℕ), inferInstance, inferInstance, inferInstance,
    inferInstance, scottFiniteComplementTopology, t0Space_scottFiniteComplementTopology,
    TopologicalSpace.quasiSober_of_finite, quasiSober_withScott_withTop_nat,
    TopologicalSpace.SubsetSelection.IsHSober.of_quasiSober hH _,
    scottFiniteComplementTopology_lt_pointwiseTopology,
    hasConditionS_scottFiniteComplementTopology H,
    not_isHSober_scottFiniteComplementTopology hDH⟩

end HSobrietyAndPropertyS

end Papers.arxiv_2607_06308
