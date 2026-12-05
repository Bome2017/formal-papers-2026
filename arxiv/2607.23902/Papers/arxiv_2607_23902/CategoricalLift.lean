module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Dehghani, "Autonomous Physical
   Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs",
   arXiv:2607.23902 (v1), https://arxiv.org/abs/2607.23902v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Papers.arxiv_2607_23902.CoarseGrainingSymbolization

/-!
# Categorical Formulation of Coarse-Grained Physical Computation

Constructs the category-theoretic lift of coarse-grained physical computation, robust basin
implementation, internal operation-selection closure, and multi-scale abstraction refinement:
process categories $\mathbf{PhysProc}$, $\mathbf{PhysProc}_\Pi$, and $\mathbf{AbsProc}$; the
quotient functor $Q_\Pi$ and infinite-fiber many-to-one walker realization; the
abstraction--concretization Galois connection and categorical adjunction $\alpha \dashv \gamma$
with regional transition-preservation equivalences; lax $(\varepsilon, \delta)$-implementation
composition and closed-loop internalization $\Phi = \mathrm{Act} \circ \langle C \circ p_Y,
\mathrm{id}_X \rangle$; and abstraction refinement as a natural transformation.

## Main declarations

- `Papers.arxiv_2607_23902.instCategoryPhysRegion`,
  `Papers.arxiv_2607_23902.instCategoryPhysPiRegion`,
  `Papers.arxiv_2607_23902.instCategoryAbsRegion`,
  `Papers.arxiv_2607_23902.physPiForgetFunctor`,
  `Papers.arxiv_2607_23902.instFaithfulPhysPiForgetFunctor`.
- `Papers.arxiv_2607_23902.quotientFunctor`,
  `Papers.arxiv_2607_23902.preservesTransitionsOn_iff_quotientFunctor_map_eq`,
  `Papers.arxiv_2607_23902.exists_manyToOne_quotientFunctor_commutes`.
- `Papers.arxiv_2607_23902.galoisConnection_abstraction_concretization`,
  `Papers.arxiv_2607_23902.abstractionConcretizationAdjunction`,
  `Papers.arxiv_2607_23902.concretizationMap_singleton`,
  `Papers.arxiv_2607_23902.fiberBasinRealization`,
  `Papers.arxiv_2607_23902.preservesTransitionsOn_univ_iff_image_concretizationMap_subset`,
  `Papers.arxiv_2607_23902.preservesTransitionsOn_univ_iff_abstractionMap_image_subset`,
  `Papers.arxiv_2607_23902.preservesTransitionsOn_univ_iff_singleton_concretizationMap_subset`,
  `Papers.arxiv_2607_23902.preservesTransitionsOn_univ_iff_isDeterministicBasinStable_fiber`.
- `Papers.arxiv_2607_23902.IsNeighborhoodBasinStable.comp`,
  `Papers.arxiv_2607_23902.isDeterministicBasinStable_iff_isNeighborhoodBasinStable_zero`,
  `Papers.arxiv_2607_23902.ofReal_mul_le_comp_of_isRobustImplementation`,
  `Papers.arxiv_2607_23902.lax_comp_prob_bounds_of_isRobustImplementation`,
  `Papers.arxiv_2607_23902.IsRobustImplementation.comp`,
  `Papers.arxiv_2607_23902.quotientFunctor_controlled_family`,
  `Papers.arxiv_2607_23902.quotientFunctor_closedLoop_apply`.
- `Papers.arxiv_2607_23902.refinement_commutes_on_image`,
  `Papers.arxiv_2607_23902.refinement_commutes_of_surjective`,
  `Papers.arxiv_2607_23902.PhysBothPiRegion`, `Papers.arxiv_2607_23902.PhysBothPiHom`,
  `Papers.arxiv_2607_23902.PhysBothPiHom.ofMapsTo`,
  `Papers.arxiv_2607_23902.quotientCarrierFunctorLeft`,
  `Papers.arxiv_2607_23902.quotientCarrierFunctorRight`,
  `Papers.arxiv_2607_23902.refinementNatTrans`,
  `Papers.arxiv_2607_23902.walkerRefinementNatTrans_phaseShift`.

## Source correspondence

Formalizes `arXiv:2607.23902v1`, `waveComp.tex` §VIII (`\label{sec:CAT}`, Eqs. (34)--(40)) and
`s6_CatLift.tex` (`\label{sec:S6}`, Subsections A6.1--A6.13).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_23902

open CategoryTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal

universe u v w

variable {X : Type u} {A : Type v}

/-! ### Process Categories $\mathbf{PhysProc}$, $\mathbf{PhysProc}_\Pi$, and $\mathbf{AbsProc}$ -/

/-- Category structure on physical regions $U \subseteq X$ with region-preserving maps
($\mathbf{PhysProc}$). -/
instance instCategoryPhysRegion (X : Type u) : CategoryTheory.Category (PhysRegion X) where
  Hom := PhysHom
  id _ := ⟨id⟩
  comp f g := ⟨g.toFun ∘ f.toFun⟩

@[simp] lemma PhysHom.id_toFun (U : PhysRegion X) : (𝟙 U : U ⟶ U).toFun = id := rfl
@[simp] lemma PhysHom.comp_toFun {U V W : PhysRegion X} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Restricts $F : X \to X$ satisfying $F(U) \subseteq V$ to a morphism $U \to V$ in
$\mathbf{PhysProc}$. -/
def PhysHom.ofMapsTo {U V : PhysRegion X} (F : X → X)
    (hF : Set.MapsTo F U.carrier V.carrier) : U ⟶ V := ⟨fun x ↦ ⟨F x.1, hF x.2⟩⟩

@[simp] lemma PhysHom.ofMapsTo_toFun_coe {U V : PhysRegion X} (F : X → X)
    (hF : Set.MapsTo F U.carrier V.carrier) (x : ↥U.carrier) :
    ((PhysHom.ofMapsTo F hF).toFun x).1 = F x.1 := rfl

/-- Sequential composition of `PhysHom.ofMapsTo` agrees with function composition. -/
theorem PhysHom.ofMapsTo_comp {U V W : PhysRegion X} {F₁ F₂ : X → X}
    (hF₁ : Set.MapsTo F₁ U.carrier V.carrier) (hF₂ : Set.MapsTo F₂ V.carrier W.carrier) :
    PhysHom.ofMapsTo F₁ hF₁ ≫ PhysHom.ofMapsTo F₂ hF₂ =
      PhysHom.ofMapsTo (F₂ ∘ F₁) (hF₂.comp hF₁) := rfl

/-- Category structure on physical regions $U \subseteq X$ with $\Pi$-equivalence-preserving
processes as morphisms ($\mathbf{PhysProc}_\Pi$). -/
instance instCategoryPhysPiRegion (proj : X → A) :
    CategoryTheory.Category (PhysPiRegion proj) where
  Hom := PhysPiHom
  id _ := ⟨id, fun _ _ h ↦ h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun x x' h ↦ g.preserves_equiv _ _ (f.preserves_equiv x x' h)⟩

@[simp] lemma PhysPiHom.id_toFun {proj : X → A} (U : PhysPiRegion proj) :
    (𝟙 U : U ⟶ U).toFun = id := rfl
@[simp] lemma PhysPiHom.comp_toFun {proj : X → A} {U V W : PhysPiRegion proj}
    (f : U ⟶ V) (g : V ⟶ W) : (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Restricts $F : X \to X$ mapping $U$ into $V$ and preserving $\Pi$-equivalence on $U$ to a
morphism $U \to V$ in $\mathbf{PhysProc}_\Pi$. -/
def PhysPiHom.ofMapsTo {proj : X → A} {U V : PhysPiRegion proj} (F : X → X)
    (hF : Set.MapsTo F U.carrier V.carrier) (hEq : PreservesEquivOn F proj U.carrier) : U ⟶ V where
  toFun x := ⟨F x.1, hF x.2⟩
  preserves_equiv x x' h := (preservesEquivOn_iff F proj U.carrier).mp hEq x.1 x.2 x'.1 x'.2 h

@[simp] lemma PhysPiHom.ofMapsTo_toFun_coe {proj : X → A} {U V : PhysPiRegion proj} (F : X → X)
    (hF : Set.MapsTo F U.carrier V.carrier) (hEq : PreservesEquivOn F proj U.carrier)
    (x : ↥U.carrier) : ((PhysPiHom.ofMapsTo F hF hEq).toFun x).1 = F x.1 := rfl

/-- Category structure on abstract regions $S \subseteq A$ with abstract state transitions
($\mathbf{AbsProc}$). -/
instance instCategoryAbsRegion (A : Type u) : CategoryTheory.Category (AbsRegion A) where
  Hom := AbsHom
  id _ := ⟨id⟩
  comp g h := ⟨h.toFun ∘ g.toFun⟩

@[simp] lemma AbsHom.id_toFun (S : AbsRegion A) : (𝟙 S : S ⟶ S).toFun = id := rfl
@[simp] lemma AbsHom.comp_toFun {S T R : AbsRegion A} (g : S ⟶ T) (h : T ⟶ R) :
    (g ≫ h).toFun = h.toFun ∘ g.toFun := rfl

/-- Restricts $G : A \to A$ satisfying $G(S) \subseteq T$ to a morphism $S \to T$ in
$\mathbf{AbsProc}$. -/
def AbsHom.ofMapsTo {S T : AbsRegion A} (G : A → A)
    (hG : Set.MapsTo G S.carrier T.carrier) : S ⟶ T := ⟨fun a ↦ ⟨G a.1, hG a.2⟩⟩

@[simp] lemma AbsHom.ofMapsTo_toFun_coe {S T : AbsRegion A} (G : A → A)
    (hG : Set.MapsTo G S.carrier T.carrier) (a : ↥S.carrier) :
    ((AbsHom.ofMapsTo G hG).toFun a).1 = G a.1 := rfl

/-- Forgetful inclusion functor $\mathbf{PhysProc}_\Pi \hookrightarrow \mathbf{PhysProc}$
forgetting $\Pi$-equivalence preservation. -/
def physPiForgetFunctor (proj : X → A) : PhysPiRegion proj ⥤ PhysRegion X where
  obj U := ⟨U.carrier⟩
  map f := ⟨f.toFun⟩

@[simp] lemma physPiForgetFunctor_obj_carrier (proj : X → A) (U : PhysPiRegion proj) :
    ((physPiForgetFunctor proj).obj U).carrier = U.carrier := rfl
@[simp] lemma physPiForgetFunctor_map_toFun (proj : X → A) {U V : PhysPiRegion proj}
    (f : U ⟶ V) : ((physPiForgetFunctor proj).map f).toFun = f.toFun := rfl

/-- The inclusion functor $\mathbf{PhysProc}_\Pi \hookrightarrow \mathbf{PhysProc}$ is faithful. -/
instance instFaithfulPhysPiForgetFunctor (proj : X → A) : (physPiForgetFunctor proj).Faithful where
  map_injective h := PhysPiHom.ext (congrArg PhysHom.toFun h)

/-! ### Quotient Functor $Q_\Pi : \mathbf{PhysProc}_\Pi \to \mathbf{AbsProc}$ & Non-Bijectivity -/

/-- Descended abstract region map $\bar{f} : \Pi(U) \to \Pi(V)$ induced by a morphism $f : U \to V$
in $\mathbf{PhysProc}_\Pi$. -/
def PhysPiHom.quotientFun {proj : X → A} {U V : PhysPiRegion proj} (f : U ⟶ V)
    (a : ↥(abstractionMap proj U.carrier)) : ↥(abstractionMap proj V.carrier) :=
  let hmem := (mem_abstractionMap_iff proj U.carrier a.1).mp a.2
  let y := f.toFun ⟨hmem.choose, hmem.choose_spec.1⟩
  ⟨proj y.1, (mem_abstractionMap_iff proj V.carrier (proj y.1)).mpr ⟨y.1, y.2, rfl⟩⟩

lemma PhysPiHom.quotientFun_coe {proj : X → A} {U V : PhysPiRegion proj} (f : U ⟶ V)
    (x : ↥U.carrier) (hx : proj x.1 ∈ abstractionMap proj U.carrier) :
    (PhysPiHom.quotientFun f ⟨proj x.1, hx⟩).1 = proj (f.toFun x).1 := by
  have hmem := (mem_abstractionMap_iff proj U.carrier (proj x.1)).mp hx
  exact f.preserves_equiv ⟨hmem.choose, hmem.choose_spec.1⟩ x hmem.choose_spec.2

/-- Quotient functor $Q_\Pi : \mathbf{PhysProc}_\Pi \to \mathbf{AbsProc}$ mapping each physical
region $U \subseteq X$ to $\Pi(U) \subseteq A$ and each $\Pi$-compatible process $f : U \to V$ to
its descended abstract transition $\bar{f}(\Pi(x)) = \Pi(f(x))$. -/
def quotientFunctor (proj : X → A) : PhysPiRegion proj ⥤ AbsRegion A where
  obj U := ⟨abstractionMap proj U.carrier⟩
  map f := ⟨PhysPiHom.quotientFun f⟩
  map_id U := AbsHom.ext <| funext fun ⟨a, ha⟩ ↦ Subtype.ext <| by
    obtain ⟨x, hxU, rfl⟩ := (mem_abstractionMap_iff proj U.carrier a).mp ha
    exact PhysPiHom.quotientFun_coe (𝟙 U) ⟨x, hxU⟩ ha
  map_comp {U V W} f g := AbsHom.ext <| funext fun ⟨a, ha⟩ ↦ Subtype.ext <| by
    obtain ⟨x, hxU, rfl⟩ := (mem_abstractionMap_iff proj U.carrier a).mp ha
    let y := f.toFun ⟨x, hxU⟩
    have hy : proj y.1 ∈ abstractionMap proj V.carrier :=
      (mem_abstractionMap_iff proj V.carrier (proj y.1)).mpr ⟨y.1, y.2, rfl⟩
    have hb : PhysPiHom.quotientFun f ⟨proj x, ha⟩ = ⟨proj y.1, hy⟩ :=
      Subtype.ext (PhysPiHom.quotientFun_coe f ⟨x, hxU⟩ ha)
    exact (PhysPiHom.quotientFun_coe (f ≫ g) ⟨x, hxU⟩ ha).trans
      ((PhysPiHom.quotientFun_coe g y hy).symm.trans
        (congrArg Subtype.val (congrArg (PhysPiHom.quotientFun g) hb.symm)))

@[simp] lemma quotientFunctor_obj_carrier (proj : X → A) (U : PhysPiRegion proj) :
    ((quotientFunctor proj).obj U).carrier = abstractionMap proj U.carrier := rfl
@[simp] lemma quotientFunctor_map_apply (proj : X → A) {U V : PhysPiRegion proj} (f : U ⟶ V)
    (x : ↥U.carrier) (hx : proj x.1 ∈ abstractionMap proj U.carrier) :
    (((quotientFunctor proj).map f).toFun ⟨proj x.1, hx⟩).1 = proj (f.toFun x).1 :=
  PhysPiHom.quotientFun_coe f x hx

/-- If $F$ maps $U$ into $V$ and preserves transitions with $G$ under $\Pi$, then $G$ maps
$\Pi(U)$ into $\Pi(V)$. -/
theorem mapsTo_abstractionMap_of_preservesTransitionsOn {F : X → X} {G : A → A} {proj : X → A}
    {U V : Set X} (hF : Set.MapsTo F U V) (hTrans : PreservesTransitionsOn F G proj U) :
    Set.MapsTo G (abstractionMap proj U) (abstractionMap proj V) := fun a ha ↦ by
  obtain ⟨x, hxU, rfl⟩ := (mem_abstractionMap_iff proj U a).mp ha
  rw [← (preservesTransitionsOn_iff F G proj U).mp hTrans x hxU]
  exact (mem_abstractionMap_iff proj V (proj (F x))).mpr ⟨F x, hF hxU, rfl⟩

/-- Categorical commutation equivalence: for $F(U) \subseteq V$ and $G(\Pi(U)) \subseteq \Pi(V)$,
dynamical commutation $\Pi(F(x)) = G(\Pi(x))$ on $U$ holds if and only if $F$ preserves
$\Pi$-equivalence on $U$ and $Q_\Pi(F) = G$ in $\mathbf{AbsProc}$. -/
theorem preservesTransitionsOn_iff_quotientFunctor_map_eq {F : X → X} {G : A → A} {proj : X → A}
    {U V : Set X} (hF : Set.MapsTo F U V)
    (hG : Set.MapsTo G (abstractionMap proj U) (abstractionMap proj V)) :
    PreservesTransitionsOn F G proj U ↔ ∃ hEq : PreservesEquivOn F proj U,
      (quotientFunctor proj).map (PhysPiHom.ofMapsTo (U := ⟨U⟩) (V := ⟨V⟩) F hF hEq) =
        AbsHom.ofMapsTo G hG := by
  constructor
  · intro hTrans
    have hTrans' := (preservesTransitionsOn_iff F G proj U).mp hTrans
    have hEq : PreservesEquivOn F proj U := (preservesEquivOn_iff F proj U).mpr
      fun x hx x' hx' hxx' ↦ (hTrans' x hx).trans ((congrArg G hxx').trans (hTrans' x' hx').symm)
    refine ⟨hEq, AbsHom.ext (funext fun ⟨a, ha⟩ ↦ Subtype.ext ?_)⟩
    obtain ⟨x, hxU, rfl⟩ := (mem_abstractionMap_iff proj U a).mp ha
    exact (quotientFunctor_map_apply proj _ ⟨x, hxU⟩ ha).trans (hTrans' x hxU)
  · rintro ⟨hEq, hMap⟩
    refine (preservesTransitionsOn_iff F G proj U).mpr fun x hxU ↦ ?_
    have ha : proj x ∈ abstractionMap proj U :=
      (mem_abstractionMap_iff proj U (proj x)).mpr ⟨x, hxU, rfl⟩
    exact (quotientFunctor_map_apply proj _ ⟨x, hxU⟩ ha).symm.trans
      (congrArg (fun m ↦ (m.toFun ⟨proj x, ha⟩).1) hMap)

/-- Non-bijective quotient realization on `WalkerPoint`: the bounce-phase projection is not
injective and every fiber contains infinitely many microstates, yet `phaseShift` descends via
`quotientFunctor` to a nontrivial abstract involution on $\mathbb{Z}^\times$. -/
theorem exists_manyToOne_quotientFunctor_commutes :
    let proj : WalkerPoint (EuclideanPlane → ℝ) → ℤˣ := WalkerPoint.phase
    ¬ Function.Injective proj ∧ (∀ σ : ℤˣ, (proj ⁻¹' {σ}).Infinite) ∧
      ∃ (F : WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ))
        (G : ℤˣ → ℤˣ) (hEq : PreservesEquivOn F proj Set.univ)
        (hG : Set.MapsTo G (abstractionMap proj Set.univ) (abstractionMap proj Set.univ)),
        G ≠ id ∧ (quotientFunctor proj).map
          (PhysPiHom.ofMapsTo (U := ⟨Set.univ⟩) (V := ⟨Set.univ⟩) F (mapsTo_univ F _) hEq) =
            AbsHom.ofMapsTo G hG := by
  intro proj
  refine ⟨fun hInj ↦ ?_, fun σ ↦ ?_, phaseShift, Neg.neg, ?_⟩
  · let x₀ : WalkerPoint (EuclideanPlane → ℝ) := ⟨0, 0, 1, fun _ ↦ (0 : ℝ)⟩
    let x₁ : WalkerPoint (EuclideanPlane → ℝ) := ⟨0, 0, 1, fun _ ↦ (1 : ℝ)⟩
    have hField : (0 : ℝ) = 1 := congrFun (congrArg WalkerPoint.field (@hInj x₀ x₁ rfl)) 0
    norm_num at hField
  · exact Set.infinite_of_injective_forall_mem
      (f := fun c : ℝ ↦ (⟨0, 0, σ, fun _ ↦ c⟩ : WalkerPoint (EuclideanPlane → ℝ)))
      (fun _ _ hc ↦ congrFun (congrArg WalkerPoint.field hc) 0) (fun _ ↦ rfl)
  · have hTrans : PreservesTransitionsOn phaseShift (Neg.neg : ℤˣ → ℤˣ) proj Set.univ :=
      (preservesTransitionsOn_iff _ _ _ _).mpr fun x _ ↦ phaseShift_phase x
    have hG := mapsTo_abstractionMap_of_preservesTransitionsOn (mapsTo_univ phaseShift _) hTrans
    obtain ⟨hEq, hMap⟩ :=
      (preservesTransitionsOn_iff_quotientFunctor_map_eq (mapsTo_univ phaseShift _) hG).mp hTrans
    exact ⟨hEq, hG, fun hId ↦ absurd (congrArg Units.val (congrFun hId 1)) (by norm_num), hMap⟩

/-! ### Abstraction--Concretization Galois Connection & Categorical Adjunction -/

/-- The direct-image abstraction map $\alpha(U) = \Pi(U)$ and preimage concretization map
$\gamma(S) = \Pi^{-1}(S)$ form a Galois connection $\alpha \dashv \gamma$. -/
theorem galoisConnection_abstraction_concretization (proj : X → A) :
    GaloisConnection (abstractionMap proj) (concretizationMap proj) := fun U S ↦ by
  rw [abstractionMap_def, concretizationMap_def]
  exact Set.image_subset_iff

/-- Explicit inclusion duality $\alpha(U) \subseteq S \iff U \subseteq \gamma(S)$. -/
theorem abstractionMap_subset_iff_subset_concretizationMap (proj : X → A) (U : Set X) (S : Set A) :
    abstractionMap proj U ⊆ S ↔ U ⊆ concretizationMap proj S :=
  galoisConnection_abstraction_concretization proj U S

/-- Categorical adjunction $\alpha \dashv \gamma$ between the powerset preorder categories
$\mathcal{P}(X)$ and $\mathcal{P}(A)$ induced by $\Pi : X \to A$. -/
def abstractionConcretizationAdjunction (proj : X → A) :
    (galoisConnection_abstraction_concretization proj).monotone_l.functor ⊣
      (galoisConnection_abstraction_concretization proj).monotone_u.functor :=
  (galoisConnection_abstraction_concretization proj).adjunction

lemma abstractionConcretizationAdjunction_def (proj : X → A) :
    abstractionConcretizationAdjunction proj =
      (galoisConnection_abstraction_concretization proj).adjunction := rfl

/-- Singleton concretization $\gamma(\{a\}) = \Pi^{-1}(\{a\})$ recovers the physical fiber of
abstract state $a \in A$. -/
theorem concretizationMap_singleton (proj : X → A) (a : A) :
    concretizationMap proj {a} = proj ⁻¹' {a} := concretizationMap_def proj {a}

/-- Canonical fiber basin realization $B_a = \gamma(\{a\})$ induced by $\Pi : X \to A$. -/
def fiberBasinRealization (proj : X → A) : BasinRealization X A :=
  ⟨fun a ↦ concretizationMap proj {a}⟩
@[simp] lemma fiberBasinRealization_basin (proj : X → A) (a : A) :
    (fiberBasinRealization proj).basin a = concretizationMap proj {a} := rfl

/-- Adjoint equivalence $\alpha(F(\gamma(S))) \subseteq G(S) \iff F(\gamma(S)) \subseteq
\gamma(G(S))$ for any abstract region $S \subseteq A$. -/
theorem abstractionMap_image_concretizationMap_subset_iff
    (F : X → X) (G : A → A) (proj : X → A) (S : Set A) :
    abstractionMap proj (F '' concretizationMap proj S) ⊆ G '' S ↔
      F '' concretizationMap proj S ⊆ concretizationMap proj (G '' S) :=
  galoisConnection_abstraction_concretization proj (F '' concretizationMap proj S) (G '' S)

/-- Global transition preservation $\Pi \circ F = G \circ \Pi$ holds if and only if
$F(\gamma(S)) \subseteq \gamma(G(S))$ for every abstract region $S \subseteq A$. -/
theorem preservesTransitionsOn_univ_iff_image_concretizationMap_subset
    (F : X → X) (G : A → A) (proj : X → A) :
    PreservesTransitionsOn F G proj Set.univ ↔
      ∀ S : Set A, F '' concretizationMap proj S ⊆ concretizationMap proj (G '' S) := by
  rw [preservesTransitionsOn_iff]
  constructor
  · rintro hTrans S _ ⟨x, hxS, rfl⟩
    rw [mem_concretizationMap_iff, hTrans x (mem_univ x)]
    exact ⟨proj x, (mem_concretizationMap_iff proj S x).mp hxS, rfl⟩
  · intro hReg x _
    have hx : F x ∈ F '' concretizationMap proj {proj x} :=
      ⟨x, (mem_concretizationMap_iff proj {proj x} x).mpr rfl, rfl⟩
    simpa only [image_singleton, mem_singleton_iff] using
      (mem_concretizationMap_iff proj (G '' {proj x}) (F x)).mp (hReg {proj x} hx)

/-- Global transition preservation $\Pi \circ F = G \circ \Pi$ holds if and only if
$\alpha(F(\gamma(S))) \subseteq G(S)$ for every abstract region $S \subseteq A$. -/
theorem preservesTransitionsOn_univ_iff_abstractionMap_image_subset
    (F : X → X) (G : A → A) (proj : X → A) :
    PreservesTransitionsOn F G proj Set.univ ↔
      ∀ S : Set A, abstractionMap proj (F '' concretizationMap proj S) ⊆ G '' S :=
  (preservesTransitionsOn_univ_iff_image_concretizationMap_subset F G proj).trans
    (forall_congr' fun S ↦ (abstractionMap_image_concretizationMap_subset_iff F G proj S).symm)

/-- Global transition preservation $\Pi \circ F = G \circ \Pi$ holds if and only if singleton
fiber basins satisfy $F(\gamma(\{a\})) \subseteq \gamma(\{G(a)\})$ for every $a \in A$. -/
theorem preservesTransitionsOn_univ_iff_singleton_concretizationMap_subset
    (F : X → X) (G : A → A) (proj : X → A) :
    PreservesTransitionsOn F G proj Set.univ ↔
      ∀ a : A, F '' concretizationMap proj {a} ⊆ concretizationMap proj {G a} :=
  ⟨fun hTrans a ↦ by
    simpa only [image_singleton] using
      (preservesTransitionsOn_univ_iff_image_concretizationMap_subset F G proj).mp hTrans {a},
   fun hSing ↦ (preservesTransitionsOn_iff F G proj Set.univ).mpr fun x _ ↦
    (mem_concretizationMap_iff proj {G (proj x)} (F x)).mp
      (hSing (proj x) ⟨x, (mem_concretizationMap_iff proj {proj x} x).mpr rfl, rfl⟩)⟩

/-- Global transition preservation $\Pi \circ F = G \circ \Pi$ is equivalent to deterministic
basin stability of `fiberBasinRealization proj`. -/
theorem preservesTransitionsOn_univ_iff_isDeterministicBasinStable_fiber
    (F : X → X) (G : A → A) (proj : X → A) :
    PreservesTransitionsOn F G proj Set.univ ↔
      IsDeterministicBasinStable (fiberBasinRealization proj) F G := by
  rw [isDeterministicBasinStable_iff]
  simpa only [fiberBasinRealization_basin] using
    preservesTransitionsOn_univ_iff_singleton_concretizationMap_subset F G proj

/-- Under surjective $\Pi$, exact global transition preservation strengthens regional inclusion
to equality $\alpha(F(\gamma(S))) = G(S)$. -/
theorem abstractionMap_image_concretizationMap_eq_of_surjective {F : X → X} {G : A → A}
    {proj : X → A} (hSurj : Function.Surjective proj)
    (hTrans : PreservesTransitionsOn F G proj Set.univ) (S : Set A) :
    abstractionMap proj (F '' concretizationMap proj S) = G '' S := by
  refine Subset.antisymm
    ((preservesTransitionsOn_univ_iff_abstractionMap_image_subset F G proj).mp hTrans S) ?_
  rintro _ ⟨a, haS, rfl⟩
  obtain ⟨x, rfl⟩ := hSurj a
  exact (mem_abstractionMap_iff proj _ (G (proj x))).mpr
    ⟨F x, ⟨x, (mem_concretizationMap_iff proj S x).mpr haS, rfl⟩,
      (preservesTransitionsOn_iff F G proj Set.univ).mp hTrans x (mem_univ x)⟩

/-! ### Lax $(\varepsilon, \delta)$-Composition & Categorical Internalization of Closure -/

/-- Exact deterministic basin stability is closed under sequential composition. -/
theorem IsDeterministicBasinStable.comp {𝓑 : BasinRealization X A} {F₁ F₂ : X → X} {G₁ G₂ : A → A}
    (h₁ : IsDeterministicBasinStable 𝓑 F₁ G₁) (h₂ : IsDeterministicBasinStable 𝓑 F₂ G₂) :
    IsDeterministicBasinStable 𝓑 (F₂ ∘ F₁) (G₂ ∘ G₁) := by
  rw [isDeterministicBasinStable_iff] at h₁ h₂ ⊢
  exact fun a ↦ Set.image_comp F₂ F₁ _ ▸ (Set.image_mono (h₁ a)).trans (h₂ (G₁ a))

/-- Finite-resolution metric neighborhood basin stability is closed under sequential composition
at fixed tolerance scale $\varepsilon_X$. -/
theorem IsNeighborhoodBasinStable.comp [PseudoEMetricSpace X] {𝓑 : BasinRealization X A}
    {F₁ F₂ : X → X} {G₁ G₂ : A → A} {ε_X : ℝ}
    (h₁ : IsNeighborhoodBasinStable 𝓑 F₁ G₁ ε_X) (h₂ : IsNeighborhoodBasinStable 𝓑 F₂ G₂ ε_X) :
    IsNeighborhoodBasinStable 𝓑 (F₂ ∘ F₁) (G₂ ∘ G₁) ε_X := by
  rw [isNeighborhoodBasinStable_iff] at h₁ h₂ ⊢
  exact fun a ↦ Set.image_comp F₂ F₁ _ ▸ (Set.image_mono (h₁ a)).trans (h₂ (G₁ a))

/-- On closed physical basins, neighborhood basin stability at $\varepsilon_X = 0$ coincides with
exact deterministic basin stability. -/
theorem isDeterministicBasinStable_iff_isNeighborhoodBasinStable_zero [PseudoEMetricSpace X]
    {𝓑 : BasinRealization X A} {F : X → X} {G : A → A} (hClosed : ∀ a : A, IsClosed (𝓑.basin a)) :
    IsDeterministicBasinStable 𝓑 F G ↔ IsNeighborhoodBasinStable 𝓑 F G 0 := by
  rw [isDeterministicBasinStable_iff, isNeighborhoodBasinStable_iff]
  refine forall_congr' fun a ↦ ?_
  rw [Metric.cthickening_zero, Metric.cthickening_zero,
    (hClosed a).closure_eq, (hClosed (G a)).closure_eq]

private lemma ofReal_one_sub_add_le_ofReal_mul_one_sub {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    ENNReal.ofReal (1 - (δ₁ + δ₂)) ≤ ENNReal.ofReal ((1 - δ₁) * (1 - δ₂)) :=
  ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Two-step stochastic lax multiplicative bound: if $K_1$ $(\varepsilon_X, \delta_1)$-implements
$G_1$ with $\delta_1 \le 1$ and $K_2$ $(\varepsilon_2, \delta_2)$-implements $G_2$ on measurable
basins, then $(K_2 \circ_k K_1)(x, B_{G_2(G_1(a))}) \ge (1 - \delta_1)(1 - \delta_2)$ on
$N_{\varepsilon_X}(B_a)$. -/
theorem ofReal_mul_le_comp_of_isRobustImplementation [PseudoEMetricSpace X] [MeasurableSpace X]
    {𝓑 : BasinRealization X A} {K₁ K₂ : Kernel X X} {G₁ G₂ : A → A} {ε_X ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ ≤ 1) (hMeas : ∀ b : A, MeasurableSet (𝓑.basin b))
    (hRob₁ : IsRobustImplementation 𝓑 K₁ G₁ ε_X δ₁)
    (hRob₂ : IsRobustImplementation 𝓑 K₂ G₂ ε₂ δ₂)
    {a : A} {x : X} (hx : x ∈ Metric.cthickening ε_X (𝓑.basin a)) :
    ENNReal.ofReal ((1 - δ₁) * (1 - δ₂)) ≤ (K₂ ∘ₖ K₁) x (𝓑.basin (G₂ (G₁ a))) := by
  rw [isRobustImplementation_iff] at hRob₁ hRob₂
  rw [Kernel.comp_apply' K₂ K₁ x (hMeas (G₂ (G₁ a))), ENNReal.ofReal_mul (sub_nonneg.mpr hδ₁),
    mul_comm]
  have hStep₂ : ∀ y ∈ 𝓑.basin (G₁ a), ENNReal.ofReal (1 - δ₂) ≤ K₂ y (𝓑.basin (G₂ (G₁ a))) :=
    fun y hy ↦ hRob₂.2 (G₁ a) y (Metric.self_subset_cthickening (𝓑.basin (G₁ a)) hy)
  calc
    ENNReal.ofReal (1 - δ₂) * ENNReal.ofReal (1 - δ₁)
      ≤ ENNReal.ofReal (1 - δ₂) * K₁ x (𝓑.basin (G₁ a)) :=
        mul_le_mul_of_nonneg_left (hRob₁.2 a x hx) zero_le
    _ = ∫⁻ _ in 𝓑.basin (G₁ a), ENNReal.ofReal (1 - δ₂) ∂(K₁ x) :=
        (MeasureTheory.setLIntegral_const (𝓑.basin (G₁ a)) _).symm
    _ ≤ ∫⁻ y in 𝓑.basin (G₁ a), K₂ y (𝓑.basin (G₂ (G₁ a))) ∂(K₁ x) :=
        MeasureTheory.setLIntegral_mono' (hMeas (G₁ a)) hStep₂
    _ ≤ ∫⁻ y, K₂ y (𝓑.basin (G₂ (G₁ a))) ∂(K₁ x) := MeasureTheory.setLIntegral_le_lintegral _ _

/-- Combined multiplicative and union-bound lower bounds
$1 - (\delta_1 + \delta_2) \le (1 - \delta_1)(1 - \delta_2) \le
(K_2 \circ_k K_1)(x, B_{G_2(G_1(a))})$ on $N_{\varepsilon_X}(B_a)$. -/
theorem lax_comp_prob_bounds_of_isRobustImplementation [PseudoEMetricSpace X] [MeasurableSpace X]
    {𝓑 : BasinRealization X A} {K₁ K₂ : Kernel X X} {G₁ G₂ : A → A} {ε_X ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₁_le : δ₁ ≤ 1) (hδ₂ : 0 ≤ δ₂) (hMeas : ∀ b : A, MeasurableSet (𝓑.basin b))
    (hRob₁ : IsRobustImplementation 𝓑 K₁ G₁ ε_X δ₁)
    (hRob₂ : IsRobustImplementation 𝓑 K₂ G₂ ε₂ δ₂)
    {a : A} {x : X} (hx : x ∈ Metric.cthickening ε_X (𝓑.basin a)) :
    ENNReal.ofReal (1 - (δ₁ + δ₂)) ≤ ENNReal.ofReal ((1 - δ₁) * (1 - δ₂)) ∧
      ENNReal.ofReal ((1 - δ₁) * (1 - δ₂)) ≤ (K₂ ∘ₖ K₁) x (𝓑.basin (G₂ (G₁ a))) :=
  ⟨ofReal_one_sub_add_le_ofReal_mul_one_sub hδ₁ hδ₂,
    ofReal_mul_le_comp_of_isRobustImplementation hδ₁_le hMeas hRob₁ hRob₂ hx⟩

/-- Lax composition of robust stochastic implementations: if $K_1$
$(\varepsilon_X, \delta_1)$-implements $G_1$ and $K_2$ $(\varepsilon_2, \delta_2)$-implements
$G_2$ on measurable basins with $\delta_1, \delta_2 \ge 0$, then $K_2 \circ_k K_1$
$(\varepsilon_X, \delta_1 + \delta_2)$-implements $G_2 \circ G_1$. -/
theorem IsRobustImplementation.comp [PseudoEMetricSpace X] [MeasurableSpace X]
    {𝓑 : BasinRealization X A} {K₁ K₂ : Kernel X X} {G₁ G₂ : A → A} {ε_X ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hMeas : ∀ b : A, MeasurableSet (𝓑.basin b))
    (hRob₁ : IsRobustImplementation 𝓑 K₁ G₁ ε_X δ₁)
    (hRob₂ : IsRobustImplementation 𝓑 K₂ G₂ ε₂ δ₂) :
    IsRobustImplementation 𝓑 (K₂ ∘ₖ K₁) (G₂ ∘ G₁) ε_X (δ₁ + δ₂) := by
  refine (isRobustImplementation_iff _ _ _ _ _).mpr
    ⟨((isRobustImplementation_iff 𝓑 K₁ G₁ ε_X δ₁).mp hRob₁).1, fun a x hx ↦ ?_⟩
  rcases le_or_gt δ₁ 1 with hδ₁_le | hδ₁_gt
  · exact (ofReal_one_sub_add_le_ofReal_mul_one_sub hδ₁ hδ₂).trans
      (ofReal_mul_le_comp_of_isRobustImplementation hδ₁_le hMeas hRob₁ hRob₂ hx)
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact zero_le

/-- For Markov kernels $K_1, K_2$, lax composition bounds the two-step transition failure
probability $(K_2 \circ_k K_1)(x, B_{G_2(G_1(a))}^c) \le \delta_1 + \delta_2$ on
$N_{\varepsilon_X}(B_a)$. -/
theorem comp_compl_le_of_isRobustImplementation [PseudoEMetricSpace X] [MeasurableSpace X]
    {𝓑 : BasinRealization X A} {K₁ K₂ : Kernel X X} [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {G₁ G₂ : A → A} {ε_X ε₂ δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hMeas : ∀ b : A, MeasurableSet (𝓑.basin b))
    (hRob₁ : IsRobustImplementation 𝓑 K₁ G₁ ε_X δ₁)
    (hRob₂ : IsRobustImplementation 𝓑 K₂ G₂ ε₂ δ₂)
    {a : A} {x : X} (hx : x ∈ Metric.cthickening ε_X (𝓑.basin a)) :
    (K₂ ∘ₖ K₁) x (𝓑.basin (G₂ (G₁ a)))ᶜ ≤ ENNReal.ofReal (δ₁ + δ₂) := by
  have hBound := ((isRobustImplementation_iff _ _ _ _ _).mp
    (IsRobustImplementation.comp hδ₁ hδ₂ hMeas hRob₁ hRob₂)).2 a x hx
  rw [prob_compl_eq_one_sub (hMeas (G₂ (G₁ a)))]
  refine (tsub_le_tsub_left hBound 1).trans ?_
  rcases le_or_gt (δ₁ + δ₂) 1 with hsum | hsum
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hsum)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hsum.le

/-- Controlled morphism-family lift: `PreservesControlledOn F G Θ proj U` holds if and only if
every $F_o$ preserves $\Pi$-equivalence on $U$ and maps under $Q_\Pi$ to $G_{\Theta(o)}$. -/
theorem quotientFunctor_controlled_family {𝓞 : Type w} {𝓤 : Type*}
    {F : 𝓞 → X → X} {G : 𝓤 → A → A} {Θ : 𝓞 → 𝓤} {proj : X → A} {U V : Set X}
    (hF : ∀ o : 𝓞, Set.MapsTo (F o) U V)
    (hG : ∀ o : 𝓞, Set.MapsTo (G (Θ o)) (abstractionMap proj U) (abstractionMap proj V)) :
    PreservesControlledOn F G Θ proj U ↔ ∃ hEq : ∀ o : 𝓞, PreservesEquivOn (F o) proj U,
      ∀ o : 𝓞, (quotientFunctor proj).map
        (PhysPiHom.ofMapsTo (U := ⟨U⟩) (V := ⟨V⟩) (F o) (hF o) (hEq o)) =
          AbsHom.ofMapsTo (G (Θ o)) (hG o) := by
  rw [preservesControlledOn_iff]
  refine ⟨fun hCtrl ↦ ?_, fun ⟨hEq, hMap⟩ o ↦ (preservesTransitionsOn_iff _ _ proj U).mp
    ((preservesTransitionsOn_iff_quotientFunctor_map_eq (hF o) (hG o)).mpr ⟨hEq o, hMap o⟩)⟩
  have hEach := fun o ↦ (preservesTransitionsOn_iff_quotientFunctor_map_eq (hF o) (hG o)).mp
    ((preservesTransitionsOn_iff (F o) (G (Θ o)) proj U).mpr (hCtrl o))
  exact ⟨fun o ↦ Exists.elim (hEach o) fun he _ ↦ he,
    fun o ↦ Exists.elim (hEach o) fun _ hm ↦ hm⟩

/-- Categorical evaluation of a closed-loop physical morphism $\Phi = F_{C(p_Y(\cdot))}$ under
$Q_\Pi$: when $\Phi$ maps $U$ into $V$, preserves $\Pi$-equivalence on $U$, and satisfies
`ImplementsClosedControlledOn`, $Q_\Pi(\Phi)(\Pi(x)) = G_{\Theta(C(p_Y(x)))}(\Pi(x))$. -/
theorem quotientFunctor_closedLoop_apply {X_Y : Type v} {𝓞 : Type w} {𝓤 : Type*}
    {F : 𝓞 → X → X} {p_Y : X → X_Y} {C : X_Y → 𝓞}
    {G : 𝓤 → A → A} {Θ : 𝓞 → 𝓤} {proj : X → A} {U V : PhysPiRegion proj}
    (hMaps : Set.MapsTo (closedLoopMap F p_Y C) U.carrier V.carrier)
    (hEq : PreservesEquivOn (closedLoopMap F p_Y C) proj U.carrier)
    (hClosed : ImplementsClosedControlledOn F p_Y C G Θ proj U.carrier)
    (x : ↥U.carrier) (hx : proj x.1 ∈ abstractionMap proj U.carrier) :
    (((quotientFunctor proj).map (PhysPiHom.ofMapsTo (closedLoopMap F p_Y C) hMaps hEq)).toFun
      ⟨proj x.1, hx⟩).1 = G (Θ (C (p_Y x.1))) (proj x.1) := by
  rw [quotientFunctor_map_apply, PhysPiHom.ofMapsTo_toFun_coe, closedLoopMap_def]
  exact (implementsClosedControlledOn_iff F p_Y C G Θ proj U.carrier).mp hClosed x.1 x.2

/-- Closed computation implementing $G : A \to A$ holds if and only if $\Phi$ descends under
$Q_\Pi$ to $G$. -/
theorem implementsClosedComputationOn_iff_quotientFunctor_map_eq {X_Y : Type v} {𝓞 : Type w}
    {F : 𝓞 → X → X} {p_Y : X → X_Y} {C : X_Y → 𝓞} {G : A → A} {proj : X → A} {U V : Set X}
    (hMaps : Set.MapsTo (closedLoopMap F p_Y C) U V)
    (hG : Set.MapsTo G (abstractionMap proj U) (abstractionMap proj V)) :
    ImplementsClosedComputationOn F p_Y C G proj U ↔
      ∃ hEq : PreservesEquivOn (closedLoopMap F p_Y C) proj U,
        (quotientFunctor proj).map (PhysPiHom.ofMapsTo (closedLoopMap F p_Y C) hMaps hEq) =
          AbsHom.ofMapsTo G hG := by
  rw [implementsClosedComputationOn_iff]
  simp_rw [← closedLoopMap_def]
  rw [← preservesTransitionsOn_iff]
  exact preservesTransitionsOn_iff_quotientFunctor_map_eq hMaps hG

/-! ### Refinement as Natural Transformation -/

/-- If $\Pi' = \rho \circ \Pi$ and $F$ commutes with $G$ under $\Pi$ and with $G'$ under $\Pi'$
on $U$, then $\rho(G(a)) = G'(\rho(a))$ for every $a \in \Pi(U)$. -/
theorem refinement_commutes_on_image {A' : Type w} {F : X → X} {G : A → A} {G' : A' → A'}
    {proj : X → A} {proj' : X → A'} {ρ : A → A'} {U : Set X} (hρ : ∀ x : X, proj' x = ρ (proj x))
    (hG : PreservesTransitionsOn F G proj U) (hG' : PreservesTransitionsOn F G' proj' U) :
    ∀ a ∈ abstractionMap proj U, ρ (G a) = G' (ρ a) := fun a ha ↦ by
  obtain ⟨x, hxU, rfl⟩ := (mem_abstractionMap_iff proj U a).mp ha
  rw [← (preservesTransitionsOn_iff F G proj U).mp hG x hxU, ← hρ (F x),
    (preservesTransitionsOn_iff F G' proj' U).mp hG' x hxU, hρ x]

/-- Regional refinement commutation when $F(U) \subseteq V$ and $\Pi' = \rho \circ \Pi$ holds on
both $U$ and $V$. -/
theorem refinement_commutes_on_image_of_mapsTo {A' : Type w} {F : X → X} {G : A → A}
    {G' : A' → A'} {proj : X → A} {proj' : X → A'} {ρ : A → A'} {U V : Set X}
    (hF : Set.MapsTo F U V) (hρU : ∀ x ∈ U, proj' x = ρ (proj x))
    (hρV : ∀ y ∈ V, proj' y = ρ (proj y)) (hG : PreservesTransitionsOn F G proj U)
    (hG' : PreservesTransitionsOn F G' proj' U) :
    ∀ a ∈ abstractionMap proj U, ρ (G a) = G' (ρ a) := fun a ha ↦ by
  obtain ⟨x, hxU, rfl⟩ := (mem_abstractionMap_iff proj U a).mp ha
  rw [← (preservesTransitionsOn_iff F G proj U).mp hG x hxU, ← hρV (F x) (hF hxU),
    (preservesTransitionsOn_iff F G' proj' U).mp hG' x hxU, hρU x hxU]

/-- Under surjective $\Pi$ and $\Pi' = \rho \circ \Pi$, global commutation with $G$ and $G'$
implies exact abstract refinement commutation $\rho \circ G = G' \circ \rho$. -/
theorem refinement_commutes_of_surjective {A' : Type w} {F : X → X} {G : A → A} {G' : A' → A'}
    {proj : X → A} {proj' : X → A'} {ρ : A → A'} (hρ : ∀ x : X, proj' x = ρ (proj x))
    (hSurj : Function.Surjective proj) (hG : PreservesTransitionsOn F G proj Set.univ)
    (hG' : PreservesTransitionsOn F G' proj' Set.univ) : ρ ∘ G = G' ∘ ρ := funext fun a ↦ by
  obtain ⟨x, rfl⟩ := hSurj a
  exact refinement_commutes_on_image hρ hG hG' (proj x)
    ((mem_abstractionMap_iff proj Set.univ (proj x)).mpr ⟨x, mem_univ x, rfl⟩)

/-- Object of the joint coarse-graining category $\mathbf{PhysProc}_{\Pi, \Pi'}$. -/
@[ext] structure PhysBothPiRegion {A' : Type v} (proj : X → A) (proj' : X → A') where
  /-- Underlying subset $U \subseteq X$ of physical states. -/
  carrier : Set X

/-- Morphism $f : U \to V$ in $\mathbf{PhysProc}_{\Pi, \Pi'}$ preserving both $\Pi$-equivalence
and $\Pi'$-equivalence on $U$. -/
@[ext] structure PhysBothPiHom {A' : Type v} {proj : X → A} {proj' : X → A'}
    (U V : PhysBothPiRegion proj proj') where
  /-- Underlying physical region transition map $U \to V$. -/
  toFun : ↥U.carrier → ↥V.carrier
  /-- Compatibility with the finer coarse-graining $\Pi$. -/
  preserves_left :
    ∀ x x' : ↥U.carrier, proj x.1 = proj x'.1 → proj (toFun x).1 = proj (toFun x').1
  /-- Compatibility with the coarser coarse-graining $\Pi'$. -/
  preserves_right :
    ∀ x x' : ↥U.carrier, proj' x.1 = proj' x'.1 → proj' (toFun x).1 = proj' (toFun x').1

/-- Lift a physical map $F : X \to X$ mapping $U \subseteq V$ and preserving both $\Pi$- and
$\Pi'$-equivalence on $U$ to a morphism in $\mathbf{PhysProc}_{\Pi, \Pi'}$. -/
def PhysBothPiHom.ofMapsTo {A' : Type v} {proj : X → A} {proj' : X → A'} {U V : Set X}
    (F : X → X) (hF : Set.MapsTo F U V) (hL : PreservesEquivOn F proj U)
    (hR : PreservesEquivOn F proj' U) :
    PhysBothPiHom (proj := proj) (proj' := proj') ⟨U⟩ ⟨V⟩ where
  toFun x := ⟨F x.1, hF x.2⟩
  preserves_left x x' h := (preservesEquivOn_iff F proj U).mp hL x.1 x.2 x'.1 x'.2 h
  preserves_right x x' h := (preservesEquivOn_iff F proj' U).mp hR x.1 x.2 x'.1 x'.2 h

lemma PhysBothPiHom.ofMapsTo_def {A' : Type v} {proj : X → A} {proj' : X → A'} {U V : Set X}
    (F : X → X) (hF : Set.MapsTo F U V) (hL : PreservesEquivOn F proj U)
    (hR : PreservesEquivOn F proj' U) :
    PhysBothPiHom.ofMapsTo F hF hL hR =
      ⟨fun x ↦ ⟨F x.1, hF x.2⟩,
        fun x x' h ↦ (preservesEquivOn_iff F proj U).mp hL x.1 x.2 x'.1 x'.2 h,
        fun x x' h ↦ (preservesEquivOn_iff F proj' U).mp hR x.1 x.2 x'.1 x'.2 h⟩ := rfl

@[simp] lemma PhysBothPiHom.ofMapsTo_toFun_coe {A' : Type v} {proj : X → A} {proj' : X → A'}
    {U V : Set X} (F : X → X) (hF : Set.MapsTo F U V) (hL : PreservesEquivOn F proj U)
    (hR : PreservesEquivOn F proj' U) (x : ↥U) :
    ((PhysBothPiHom.ofMapsTo F hF hL hR).toFun x).1 = F x.1 := rfl

/-- Category structure on $\mathbf{PhysProc}_{\Pi, \Pi'}$ under sequential composition. -/
instance instCategoryPhysBothPiRegion {A' : Type v} (proj : X → A) (proj' : X → A') :
    CategoryTheory.Category (PhysBothPiRegion proj proj') where
  Hom := PhysBothPiHom
  id _ := ⟨id, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    fun x x' h ↦ g.preserves_left _ _ (f.preserves_left x x' h),
    fun x x' h ↦ g.preserves_right _ _ (f.preserves_right x x' h)⟩

@[simp] lemma PhysBothPiHom.id_toFun {A' : Type v} {proj : X → A} {proj' : X → A'}
    (U : PhysBothPiRegion proj proj') : (𝟙 U : U ⟶ U).toFun = id := rfl
@[simp] lemma PhysBothPiHom.comp_toFun {A' : Type v} {proj : X → A} {proj' : X → A'}
    {U V W : PhysBothPiRegion proj proj'} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Underlying carrier functor $\mathbf{AbsProc} \to \mathbf{Type}$ sending $S$ to `↥S.carrier`. -/
def absCarrierFunctor (A : Type v) : AbsRegion A ⥤ Type v where
  obj S := ↥S.carrier
  map g := TypeCat.ofHom g.toFun

/-- Left projection functor $\mathbf{PhysProc}_{\Pi, \Pi'} \to \mathbf{PhysProc}_\Pi$. -/
def physBothToLeftFunctor {A' : Type v} (proj : X → A) (proj' : X → A') :
    PhysBothPiRegion proj proj' ⥤ PhysPiRegion proj where
  obj U := ⟨U.carrier⟩
  map f := ⟨f.toFun, f.preserves_left⟩

/-- Right projection functor $\mathbf{PhysProc}_{\Pi, \Pi'} \to \mathbf{PhysProc}_{\Pi'}$. -/
def physBothToRightFunctor {A' : Type v} (proj : X → A) (proj' : X → A') :
    PhysBothPiRegion proj proj' ⥤ PhysPiRegion proj' where
  obj U := ⟨U.carrier⟩
  map f := ⟨f.toFun, f.preserves_right⟩

/-- Carrier-valued quotient functor $Q_\Pi : \mathbf{PhysProc}_{\Pi, \Pi'} \to \mathbf{Type}$
sending $U$ to `↥(abstractionMap proj U.carrier)`. -/
def quotientCarrierFunctorLeft {A' : Type v} (proj : X → A) (proj' : X → A') :
    PhysBothPiRegion proj proj' ⥤ Type v :=
  physBothToLeftFunctor proj proj' ⋙ quotientFunctor proj ⋙ absCarrierFunctor A

/-- Carrier-valued quotient functor $Q_{\Pi'} : \mathbf{PhysProc}_{\Pi, \Pi'} \to \mathbf{Type}$
sending $U$ to `↥(abstractionMap proj' U.carrier)`. -/
def quotientCarrierFunctorRight {A' : Type v} (proj : X → A) (proj' : X → A') :
    PhysBothPiRegion proj proj' ⥤ Type v :=
  physBothToRightFunctor proj proj' ⋙ quotientFunctor proj' ⋙ absCarrierFunctor A'

/-- Natural transformation $\rho : Q_\Pi \Longrightarrow Q_{\Pi'}$ induced by a coarse-graining
refinement $\Pi' = \rho \circ \Pi$, witnessing $\rho_V \circ Q_\Pi(f) = Q_{\Pi'}(f) \circ \rho_U$
across levels of abstraction. -/
def refinementNatTrans {A' : Type v} {proj : X → A} {proj' : X → A'} {ρ : A → A'}
    (hρ : ∀ x : X, proj' x = ρ (proj x)) :
    quotientCarrierFunctorLeft proj proj' ⟶ quotientCarrierFunctorRight proj proj' where
  app U := TypeCat.ofHom fun a ↦ ⟨ρ a.1, by
    obtain ⟨x, hxU, hxa⟩ := (mem_abstractionMap_iff proj U.carrier a.1).mp a.2
    exact (mem_abstractionMap_iff proj' U.carrier (ρ a.1)).mpr
      ⟨x, hxU, (hρ x).trans (congrArg ρ hxa)⟩⟩
  naturality {U V} f := by
    ext ⟨a, ha⟩
    obtain ⟨x, hxU, rfl⟩ := (mem_abstractionMap_iff proj U.carrier a).mp ha
    apply Subtype.ext
    let fL := (physBothToLeftFunctor proj proj').map f
    let fR := (physBothToRightFunctor proj proj').map f
    have hL := PhysPiHom.quotientFun_coe fL ⟨x, hxU⟩ ha
    have hx' : proj' x ∈ abstractionMap proj' U.carrier :=
      (mem_abstractionMap_iff proj' U.carrier (proj' x)).mpr ⟨x, hxU, rfl⟩
    have hSub : (⟨ρ (proj x), (mem_abstractionMap_iff proj' U.carrier (ρ (proj x))).mpr
        ⟨x, hxU, (hρ x).trans (congrArg ρ rfl)⟩⟩ : ↥(abstractionMap proj' U.carrier)) =
          ⟨proj' x, hx'⟩ := Subtype.ext (hρ x).symm
    exact (congrArg ρ hL).trans ((hρ (f.toFun ⟨x, hxU⟩).1).symm.trans
      ((PhysPiHom.quotientFun_coe fR ⟨x, hxU⟩ hx').symm.trans
        (congrArg Subtype.val (congrArg (PhysPiHom.quotientFun fR) hSub.symm))))

@[simp] lemma refinementNatTrans_app_apply_coe {A' : Type v} {proj : X → A} {proj' : X → A'}
    {ρ : A → A'} (hρ : ∀ x : X, proj' x = ρ (proj x))
    (U : PhysBothPiRegion proj proj') (a : ↥(abstractionMap proj U.carrier)) :
    ((refinementNatTrans hρ).app U a).1 = ρ a.1 := rfl

/-- Pointwise naturality $\rho_V(Q_\Pi(f)(a)) = Q_{\Pi'}(f)(\rho_U(a))$ of `refinementNatTrans`. -/
theorem refinementNatTrans_naturality_apply {A' : Type v} {proj : X → A} {proj' : X → A'}
    {ρ : A → A'} (hρ : ∀ x : X, proj' x = ρ (proj x)) {U V : PhysBothPiRegion proj proj'}
    (f : U ⟶ V) (a : ↥(abstractionMap proj U.carrier)) :
    (refinementNatTrans hρ).app V ((quotientCarrierFunctorLeft proj proj').map f a) =
      (quotientCarrierFunctorRight proj proj').map f ((refinementNatTrans hρ).app U a) :=
  CategoryTheory.types_congr_hom ((refinementNatTrans hρ).naturality f) a

/-- Concrete walker instantiation of `PhysBothPiRegion`, `PhysBothPiHom.ofMapsTo`, and
`refinementNatTrans` relating fine half-plane-plus-phase abstraction $\Pi(x) = (\mathbf{r}_0 \ge 0,
\sigma)$ to coarser bounce-phase abstraction $\Pi'(x) = \sigma$ via $\rho = \mathrm{snd}$ under
`phaseShift`. -/
theorem walkerRefinementNatTrans_phaseShift :
    let proj : WalkerPoint (EuclideanPlane → ℝ) → Bool × ℤˣ :=
      fun x ↦ (decide (0 ≤ x.pos 0), x.phase)
    let proj' : WalkerPoint (EuclideanPlane → ℝ) → ℤˣ := WalkerPoint.phase
    let hMaps : Set.MapsTo (phaseShift (𝓗 := EuclideanPlane → ℝ)) Set.univ Set.univ :=
      fun _ _ ↦ trivial
    let hL : PreservesEquivOn (phaseShift (𝓗 := EuclideanPlane → ℝ)) proj Set.univ :=
      (preservesEquivOn_iff ..).mpr fun x _ x' _ h ↦ by
        simp only [proj, phaseShift_pos, phaseShift_phase, Prod.mk.injEq] at h ⊢
        exact ⟨h.1, neg_inj.mpr h.2⟩
    let hR : PreservesEquivOn (phaseShift (𝓗 := EuclideanPlane → ℝ)) proj' Set.univ :=
      (preservesEquivOn_iff ..).mpr fun x _ x' _ h ↦ by
        simp only [proj', phaseShift_phase]; exact neg_inj.mpr h
    let U : PhysBothPiRegion proj proj' := ⟨Set.univ⟩
    let f : U ⟶ U := PhysBothPiHom.ofMapsTo phaseShift hMaps hL hR
    let hρ : ∀ x : WalkerPoint (EuclideanPlane → ℝ), proj' x = Prod.snd (proj x) := fun _ ↦ rfl
    (¬ Function.Injective (Prod.snd : Bool × ℤˣ → ℤˣ)) ∧
      ∀ a : ↥(abstractionMap proj U.carrier),
        (refinementNatTrans hρ).app U ((quotientCarrierFunctorLeft proj proj').map f a) =
          (quotientCarrierFunctorRight proj proj').map f ((refinementNatTrans hρ).app U a) ∧
          ((quotientCarrierFunctorRight proj proj').map f ((refinementNatTrans hρ).app U a)).1 =
            -a.1.2 := by
  intro proj proj' hMaps hL hR U f hρ
  refine ⟨fun hinj ↦
    Bool.false_ne_true (Prod.mk.inj (hinj (a₁ := (false, 1)) (a₂ := (true, 1)) rfl)).1,
    fun a ↦ ⟨refinementNatTrans_naturality_apply hρ f a, ?_⟩⟩
  refine (congrArg Subtype.val (refinementNatTrans_naturality_apply hρ f a).symm).trans ?_
  refine (refinementNatTrans_app_apply_coe hρ U
    ((quotientCarrierFunctorLeft proj proj').map f a)).trans ?_
  obtain ⟨x, hxU, hxa⟩ := (mem_abstractionMap_iff proj U.carrier a.1).mp a.2
  have hcoe : ((quotientCarrierFunctorLeft proj proj').map f a).1 = proj (phaseShift x) := by
    have ha' : (⟨proj x, (mem_abstractionMap_iff proj U.carrier (proj x)).mpr ⟨x, hxU, rfl⟩⟩ :
        ↥(abstractionMap proj U.carrier)) = a := Subtype.ext hxa
    rw [← ha']
    exact PhysPiHom.quotientFun_coe ((physBothToLeftFunctor proj proj').map f) ⟨x, hxU⟩ _
  rw [hcoe]
  simp [proj, ← hxa]

end Papers.arxiv_2607_23902
