module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919,
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2604_04919.Category
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quiver Representations, Stoichiometry, and Functorial Homology

This file formalizes type-$A_2$ quiver representations, the functoriality of stoichiometry on
chemical reaction networks, the homology functor into $\{0, 1\}$-graded vector spaces, and the
identification of steady-state reaction-rate vectors with first homology in Lean with
standard Lean axioms.

Let $\mathbf{A}_2$ be the category with two objects $0, 1$ and unique non-identity morphism
$u : 0 \to 1$, modeled by `Fin 2` with its standard preorder category structure. Representations
of $\mathbf{A}_2$ in real vector spaces (`Fin 2 ⥤ ModuleCat.{u} ℝ`, equivalently
`ComposableArrows (ModuleCat.{u} ℝ) 1`) form a category equivalent to the arrow category
`Arrow (ModuleCat.{u} ℝ)` of linear maps $A : V \to W$ and commutative squares
$A' \circ \varphi_1 = \varphi_0 \circ A$.

To every chemical reaction network $\Gamma = (V, E, s, t)$ we associate its 1-chain space
$C_1(\Gamma) = \mathbb{R}^{(E)}$ (`Γ.E →₀ ℝ`, canonically isomorphic to $\mathbb{R}^E$ when $E$
is finite), its 0-chain space $C_0(\Gamma) = \mathbb{R}^V$ (`Γ.V → ℝ`), and its stoichiometric
boundary operator $S_\Gamma : C_1(\Gamma) \to C_0(\Gamma)$. Linearizing pointed reaction maps
$\varphi_1 : E_* \to E'_*$ (sending the basepoint $e_*$ to $0$) yields a functor
$\mathrm{Stoich} : \mathbf{CRN} \to [\mathbf{A}_2, \mathbf{Vect}]$ whose pushforward on pointed
edge morphisms is faithful. Taking cokernel in degree $0$ and kernel in degree $1$ defines a
functor $H_* : [\mathbf{A}_2, \mathbf{Vect}] \to \mathbf{2grVect}$ (`GradedObject (Fin 2)
(ModuleCat.{u} ℝ)`), making homology $H_*(\Gamma) = (H_0(\Gamma), H_1(\Gamma))$ functorial on
chemical reaction networks. When $E$ is finite, reaction-rate vectors $r \in \mathbb{R}^E$
satisfying the steady-state rate equation $\sum_{A \in E} S_{iA} r_A = 0$ correspond linearly to
$H_1(\Gamma) = \ker S_\Gamma$.

## Main declarations

- `Papers.arxiv_2604_04919.a2Hom`, `Papers.arxiv_2604_04919.isEmpty_a2Hom_one_zero`,
  `Papers.arxiv_2604_04919.uniqueA2HomZeroZero`, `Papers.arxiv_2604_04919.uniqueA2HomOneOne`,
  `Papers.arxiv_2604_04919.uniqueA2HomZeroOne`: morphism structure of the index category
  $\mathbf{A}_2$ (`Fin 2`).
- `Papers.arxiv_2604_04919.quiverRepToArrow`, `Papers.arxiv_2604_04919.arrowToQuiverRep`,
  `Papers.arxiv_2604_04919.quiverRepArrowEquivalence`: explicit categorical equivalence between
  type-$A_2$ quiver representations `Fin 2 ⥤ ModuleCat.{u} ℝ` and `Arrow (ModuleCat.{u} ℝ)`.
- `Papers.arxiv_2604_04919.CRN.chain1`, `Papers.arxiv_2604_04919.CRN.chain0`,
  `Papers.arxiv_2604_04919.CRN.chain1EquivFun`: chain spaces $C_1(\Gamma)$ and $C_0(\Gamma)$ and
  the finite-reaction equivalence $(\Gamma.E \to_0 \mathbb{R}) \simeq_{\mathbb{R}}
  (\Gamma.E \to \mathbb{R})$.
- `Papers.arxiv_2604_04919.pointedPushforward` and
  `Papers.arxiv_2604_04919.pointedPushforward_injective`: linearized pushforward of pointed edge
  maps and its injectivity on pointed morphisms.
- `Papers.arxiv_2604_04919.CRN.stoichLin`, `Papers.arxiv_2604_04919.CRN.stoichFunLin`,
  `Papers.arxiv_2604_04919.CRN.Hom.stoichLin_comm`: stoichiometric boundary linear maps and
  intertwining under CRN morphisms.
- `Papers.arxiv_2604_04919.stoichArrowFunctor`, `Papers.arxiv_2604_04919.stoichFunctor`,
  `Papers.arxiv_2604_04919.stoichFunctorCompToArrowIso`,
  `Papers.arxiv_2604_04919.isZero_stoichArrowFunctor_emptyCRN`: the stoichiometry functors into
  `Arrow (ModuleCat.{u} ℝ)` and `Fin 2 ⥤ ModuleCat.{u} ℝ`, their compatibility isomorphism, and
  preservation of the zero object `emptyCRN`.
- `Papers.arxiv_2604_04919.arrowH0Functor`, `Papers.arxiv_2604_04919.arrowH1Functor`,
  `Papers.arxiv_2604_04919.arrowH0IsoCokernel`, `Papers.arxiv_2604_04919.arrowH1IsoKernel`,
  `Papers.arxiv_2604_04919.arrowHomologyFunctor`,
  `Papers.arxiv_2604_04919.quiverHomologyFunctor`: concrete cokernel ($H_0$) and kernel ($H_1$)
  functors, canonical isomorphisms with categorical (co)kernels, and $\{0, 1\}$-graded homology.
- `Papers.arxiv_2604_04919.crnHomologyFunctor`, `Papers.arxiv_2604_04919.crnH0Functor`,
  `Papers.arxiv_2604_04919.crnH1Functor`,
  `Papers.arxiv_2604_04919.crnHomologyIsoArrowHomology`: functorial homology of chemical
  reaction networks.
- `Papers.arxiv_2604_04919.steadyStateEquivH1`: linear equivalence between steady-state reaction
  rates solving $\sum_{A \in E} S_{iA} r_A = 0$ and $H_1(\Gamma) = \ker S_\Gamma$.

## Source correspondence

- Chapter 3, Definition `defn:quiver-rep-category`: `a2Hom`, `a2_obj_eq_zero_or_one`,
  `isEmpty_a2Hom_one_zero`, `uniqueA2HomZeroZero`, `uniqueA2HomOneOne`, `uniqueA2HomZeroOne`,
  `quiverRepToArrow`, `arrowToQuiverRep`, `quiverRepArrowEquivalence`,
  `quiverRep_naturality_linear`, `arrow_w_linear`.
- Chapter 3, Proposition `prop:quiver`: `CRN.chain1`, `CRN.chain0`, `CRN.chain1EquivFun`,
  `pointedPushforward`, `pointedPushforward_id`, `pointedPushforward_comp`,
  `pointedPushforward_injective`, `CRN.sourceLin`, `CRN.targetLin`, `CRN.stoichLin`,
  `CRN.stoichFunLin`, `CRN.stoichFunLin_comp_chain1EquivFun`, `CRN.Hom.sourceLin_comm`,
  `CRN.Hom.targetLin_comm`, `CRN.Hom.stoichLin_comm`, `stoichArrowFunctor`, `stoichFunctor`,
  `stoichFunctorCompToArrowIso`, `isZero_stoichArrowFunctor_emptyCRN`.
- Chapter 3, Proposition `prop:homology`: `arrowH0Functor`, `arrowH1Functor`,
  `arrowH0IsoCokernel`, `arrowH1IsoKernel`, `arrowHomologyFunctor`, `quiverHomologyFunctor`.
- Chapter 3, unlabelled Corollary following `prop:homology`: `crnHomologyFunctor`, `crnH0Functor`,
  `crnH1Functor`, `crnHomologyIsoArrowHomology`.
- Chapter 4, opening steady-state rate equation (`Sr = 0`): `CRN.steadyStateSubmodule`,
  `steadyStateEquivH1`, `nontrivial_example1CRN_ker_stoichLin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### The index category $\mathbf{A}_2$ and its quiver representations -/

/-- The unique non-identity morphism $u : 0 \to 1$ in the two-object preorder category
$\mathbf{A}_2$ (`Fin 2`). -/
def a2Hom : (0 : Fin 2) ⟶ (1 : Fin 2) :=
  homOfLE (by decide)

/-- Unfolding characterization of `a2Hom`. -/
theorem a2Hom_def : a2Hom = homOfLE (by decide) :=
  rfl

/-- Every object of the index category $\mathbf{A}_2$ (`Fin 2`) is equal to `0` or `1`. -/
theorem a2_obj_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- In $\mathbf{A}_2$ (`Fin 2`), there is no morphism from `1` to `0`. -/
theorem isEmpty_a2Hom_one_zero : IsEmpty ((1 : Fin 2) ⟶ (0 : Fin 2)) :=
  ⟨fun f ↦ absurd (leOfHom f) (by decide)⟩

/-- In $\mathbf{A}_2$ (`Fin 2`), the endomorphism set `(0 : Fin 2) ⟶ 0` has `𝟙 0` as its unique
morphism. -/
@[instance_reducible]
def uniqueA2HomZeroZero : Unique ((0 : Fin 2) ⟶ (0 : Fin 2)) where
  default := 𝟙 (0 : Fin 2)
  uniq _ := Subsingleton.elim _ _

/-- In $\mathbf{A}_2$ (`Fin 2`), the endomorphism set `(1 : Fin 2) ⟶ 1` has `𝟙 1` as its unique
morphism. -/
@[instance_reducible]
def uniqueA2HomOneOne : Unique ((1 : Fin 2) ⟶ (1 : Fin 2)) where
  default := 𝟙 (1 : Fin 2)
  uniq _ := Subsingleton.elim _ _

/-- In $\mathbf{A}_2$ (`Fin 2`), the morphism set `(0 : Fin 2) ⟶ 1` has `a2Hom` as its unique
morphism. -/
@[instance_reducible]
def uniqueA2HomZeroOne : Unique ((0 : Fin 2) ⟶ (1 : Fin 2)) where
  default := a2Hom
  uniq _ := Subsingleton.elim _ _

/-- Every endomorphism of `0 : Fin 2` equals `𝟙 0`. -/
theorem a2_hom_zero_zero_eq_id (f : (0 : Fin 2) ⟶ (0 : Fin 2)) : f = 𝟙 (0 : Fin 2) :=
  uniqueA2HomZeroZero.uniq f

/-- Every endomorphism of `1 : Fin 2` equals `𝟙 1`. -/
theorem a2_hom_one_one_eq_id (f : (1 : Fin 2) ⟶ (1 : Fin 2)) : f = 𝟙 (1 : Fin 2) :=
  uniqueA2HomOneOne.uniq f

/-- Every morphism `(0 : Fin 2) ⟶ (1 : Fin 2)` equals `a2Hom`. -/
theorem a2_hom_zero_one_eq_a2Hom (f : (0 : Fin 2) ⟶ (1 : Fin 2)) : f = a2Hom :=
  uniqueA2HomZeroOne.uniq f

/-- Naturality of a morphism $\varphi : A \Rightarrow A'$ of type-$A_2$ quiver representations
expressed as the linear-map identity $A'(u) \circ \varphi_0 = \varphi_1 \circ A(u)$ (where in the
index convention $V = A(0)$ and $W = A(1)$, the component at $0$ maps domains and the component at
$1$ maps codomains). -/
theorem quiverRep_naturality_linear {F G : Fin 2 ⥤ ModuleCat.{u} ℝ} (φ : F ⟶ G) :
    (G.map a2Hom).hom ∘ₗ (φ.app 0).hom = (φ.app 1).hom ∘ₗ (F.map a2Hom).hom :=
  congrArg ModuleCat.Hom.hom (φ.naturality a2Hom).symm

/-- Commutativity of a morphism in `Arrow (ModuleCat.{u} ℝ)` expressed as the linear-map identity
$A' \circ \varphi_{\mathrm{left}} = \varphi_{\mathrm{right}} \circ A$. -/
theorem arrow_w_linear {A A' : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ A') :
    A'.hom.hom ∘ₗ sq.left.hom = sq.right.hom ∘ₗ A.hom.hom :=
  congrArg ModuleCat.Hom.hom sq.w

/-- The evaluation functor from type-$A_2$ quiver representations `Fin 2 ⥤ ModuleCat.{u} ℝ`
(`ComposableArrows (ModuleCat.{u} ℝ) 1`) to the arrow category `Arrow (ModuleCat.{u} ℝ)`, sending
$A$ to $A(u) : A(0) \to A(1)$ and a natural transformation $\varphi$ to $(\varphi_0, \varphi_1)$. -/
def quiverRepToArrow : (Fin 2 ⥤ ModuleCat.{u} ℝ) ⥤ Arrow (ModuleCat.{u} ℝ) where
  obj F := Arrow.mk (F.map a2Hom)
  map φ := Arrow.homMk (φ.app 0) (φ.app 1) (φ.naturality a2Hom).symm
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl rfl

/-- Domain of `quiverRepToArrow.obj F`. -/
@[simp, grind =]
theorem quiverRepToArrow_obj_left (F : Fin 2 ⥤ ModuleCat.{u} ℝ) :
    (quiverRepToArrow.obj F).left = F.obj 0 :=
  rfl

/-- Codomain of `quiverRepToArrow.obj F`. -/
@[simp, grind =]
theorem quiverRepToArrow_obj_right (F : Fin 2 ⥤ ModuleCat.{u} ℝ) :
    (quiverRepToArrow.obj F).right = F.obj 1 :=
  rfl

/-- Underlying morphism of `quiverRepToArrow.obj F`. -/
@[simp, grind =]
theorem quiverRepToArrow_obj_hom (F : Fin 2 ⥤ ModuleCat.{u} ℝ) :
    (quiverRepToArrow.obj F).hom = F.map a2Hom :=
  rfl

/-- Left (domain) component of `quiverRepToArrow.map φ`. -/
@[simp, grind =]
theorem quiverRepToArrow_map_left {F G : Fin 2 ⥤ ModuleCat.{u} ℝ} (φ : F ⟶ G) :
    (quiverRepToArrow.map φ).left = φ.app 0 :=
  rfl

/-- Right (codomain) component of `quiverRepToArrow.map φ`. -/
@[simp, grind =]
theorem quiverRepToArrow_map_right {F G : Fin 2 ⥤ ModuleCat.{u} ℝ} (φ : F ⟶ G) :
    (quiverRepToArrow.map φ).right = φ.app 1 :=
  rfl

/-- The functor from `Arrow (ModuleCat.{u} ℝ)` to type-$A_2$ quiver representations
`Fin 2 ⥤ ModuleCat.{u} ℝ`, constructed via `ComposableArrows.mk₁`. -/
def arrowToQuiverRep : Arrow (ModuleCat.{u} ℝ) ⥤ (Fin 2 ⥤ ModuleCat.{u} ℝ) where
  obj A := ComposableArrows.mk₁ A.hom
  map sq := ComposableArrows.homMk₁ sq.left sq.right sq.w.symm
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl rfl

/-- Evaluation of `arrowToQuiverRep.obj A` at `0 : Fin 2`. -/
@[simp, grind =]
theorem arrowToQuiverRep_obj_zero (A : Arrow (ModuleCat.{u} ℝ)) :
    (arrowToQuiverRep.obj A).obj 0 = A.left :=
  rfl

/-- Evaluation of `arrowToQuiverRep.obj A` at `1 : Fin 2`. -/
@[simp, grind =]
theorem arrowToQuiverRep_obj_one (A : Arrow (ModuleCat.{u} ℝ)) :
    (arrowToQuiverRep.obj A).obj 1 = A.right :=
  rfl

/-- Evaluation of `arrowToQuiverRep.obj A` on `a2Hom`. -/
@[simp, grind =]
theorem arrowToQuiverRep_obj_map_a2Hom (A : Arrow (ModuleCat.{u} ℝ)) :
    (arrowToQuiverRep.obj A).map a2Hom = A.hom :=
  rfl

/-- Component at `0 : Fin 2` of `arrowToQuiverRep.map sq`. -/
@[simp, grind =]
theorem arrowToQuiverRep_map_app_zero {A B : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ B) :
    (arrowToQuiverRep.map sq).app 0 = sq.left :=
  rfl

/-- Component at `1 : Fin 2` of `arrowToQuiverRep.map sq`. -/
@[simp, grind =]
theorem arrowToQuiverRep_map_app_one {A B : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ B) :
    (arrowToQuiverRep.map sq).app 1 = sq.right :=
  rfl

/-- The categorical equivalence between type-$A_2$ quiver representations
`Fin 2 ⥤ ModuleCat.{u} ℝ` (`ComposableArrows (ModuleCat.{u} ℝ) 1`) and the arrow category
`Arrow (ModuleCat.{u} ℝ)`, upgrading `ComposableArrows.arrowEquiv`. -/
def quiverRepArrowEquivalence : (Fin 2 ⥤ ModuleCat.{u} ℝ) ≌ Arrow (ModuleCat.{u} ℝ) where
  functor := quiverRepToArrow
  inverse := arrowToQuiverRep
  unitIso :=
    NatIso.ofComponents
      (fun F ↦ ComposableArrows.isoMk₁ (Iso.refl (F.obj 0)) (Iso.refl (F.obj 1))
        (by
          change F.map a2Hom ≫ 𝟙 (F.obj 1) = 𝟙 (F.obj 0) ≫ F.map a2Hom
          rw [Category.comp_id, Category.id_comp]))
      (fun φ ↦ by
        apply ComposableArrows.hom_ext₁
        · change φ.app 0 ≫ 𝟙 _ = 𝟙 _ ≫ φ.app 0
          rw [Category.comp_id, Category.id_comp]
        · change φ.app 1 ≫ 𝟙 _ = 𝟙 _ ≫ φ.app 1
          rw [Category.comp_id, Category.id_comp])
  counitIso :=
    NatIso.ofComponents
      (fun A ↦ Arrow.isoMk (Iso.refl A.left) (Iso.refl A.right)
        (by change 𝟙 A.left ≫ A.hom = A.hom ≫ 𝟙 A.right; simp))
      (fun sq ↦ by
        apply Arrow.hom_ext
        · change sq.left ≫ 𝟙 _ = 𝟙 _ ≫ sq.left
          rw [Category.comp_id, Category.id_comp]
        · change sq.right ≫ 𝟙 _ = 𝟙 _ ≫ sq.right
          rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp F := by
    apply Arrow.hom_ext
    · change 𝟙 (F.obj 0) ≫ 𝟙 (F.obj 0) = 𝟙 (F.obj 0)
      exact Category.comp_id _
    · change 𝟙 (F.obj 1) ≫ 𝟙 (F.obj 1) = 𝟙 (F.obj 1)
      exact Category.comp_id _

/-- The forward functor of `quiverRepArrowEquivalence` is `quiverRepToArrow`. -/
@[simp, grind =]
theorem quiverRepArrowEquivalence_functor :
    quiverRepArrowEquivalence.{u}.functor = quiverRepToArrow :=
  rfl

/-- The inverse functor of `quiverRepArrowEquivalence` is `arrowToQuiverRep`. -/
@[simp, grind =]
theorem quiverRepArrowEquivalence_inverse :
    quiverRepArrowEquivalence.{u}.inverse = arrowToQuiverRep :=
  rfl

/-! ### Chain groups, pointed pushforwards, and functoriality of stoichiometry -/

namespace CRN

/-- The 1-chain space $C_1(\Gamma) = \mathbb{R}^{(E)}$ of a chemical reaction network $\Gamma$,
modeled without finiteness assumptions as the free $\mathbb{R}$-vector space `Γ.E →₀ ℝ` generated
by the reaction set $E$. -/
abbrev chain1 (Γ : CRN.{u}) : Type u :=
  Γ.E →₀ ℝ

/-- Unfolding characterization of `CRN.chain1`. -/
theorem chain1_def (Γ : CRN.{u}) : Γ.chain1 = (Γ.E →₀ ℝ) :=
  rfl

/-- The 0-chain space $C_0(\Gamma) = \mathbb{R}^V$ of a chemical reaction network $\Gamma$,
modeled as the species vector space `Γ.V → ℝ`. -/
abbrev chain0 (Γ : CRN.{u}) : Type u :=
  Γ.V → ℝ

/-- Unfolding characterization of `CRN.chain0`. -/
theorem chain0_def (Γ : CRN.{u}) : Γ.chain0 = (Γ.V → ℝ) :=
  rfl

/-- When the reaction set `Γ.E` is finite, the free 1-chain space `Γ.E →₀ ℝ` is canonically
$\mathbb{R}$-linearly equivalent to the function space `Γ.E → ℝ`. -/
noncomputable def chain1EquivFun (Γ : CRN.{u}) [Fintype Γ.E] :
    (Γ.E →₀ ℝ) ≃ₗ[ℝ] (Γ.E → ℝ) :=
  Finsupp.linearEquivFunOnFinite ℝ ℝ Γ.E

/-- Evaluation of `CRN.chain1EquivFun` at a reaction $a \in E$. -/
@[simp, grind =]
theorem chain1EquivFun_apply (Γ : CRN.{u}) [Fintype Γ.E] (c : Γ.E →₀ ℝ) (a : Γ.E) :
    Γ.chain1EquivFun c a = c a :=
  rfl

/-- Evaluation of `(CRN.chain1EquivFun Γ).symm` at a reaction $a \in E$. -/
@[simp, grind =]
theorem chain1EquivFun_symm_apply (Γ : CRN.{u}) [Fintype Γ.E] (r : Γ.E → ℝ) (a : Γ.E) :
    Γ.chain1EquivFun.symm r a = r a := by
  simp [chain1EquivFun]

end CRN

/-- Linearized pushforward $(\varphi_1)_* : (E \to_0 \mathbb{R}) \to_{\mathbb{R}}
(E' \to_0 \mathbb{R})$ of a morphism $\varphi_1 : E_* \to E'_*$ of pointed sets
$(E_*, e_*) = (\mathrm{Option}\,E, \mathrm{none})$, sending the basis vector $e_a$
(`Finsupp.single a 1`) to $e_b$ when $\varphi_1(a) = \mathrm{some}\,b$ and to $0$ when
$\varphi_1(a) = e_*$ (`none`). -/
noncomputable def pointedPushforward {E E' : Type u}
    (φ₁ : (⟨Option E, none⟩ : Pointed.{u}) ⟶ ⟨Option E', none⟩) :
    (E →₀ ℝ) →ₗ[ℝ] (E' →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun a ↦
    (φ₁.toFun (some a)).elim 0 fun b ↦ Finsupp.single b (1 : ℝ)

/-- Unfolding characterization of `pointedPushforward`. -/
theorem pointedPushforward_def {E E' : Type u}
    (φ₁ : (⟨Option E, none⟩ : Pointed.{u}) ⟶ ⟨Option E', none⟩) :
    pointedPushforward φ₁ =
      Finsupp.linearCombination ℝ fun a ↦
        (φ₁.toFun (some a)).elim 0 fun b ↦ Finsupp.single b (1 : ℝ) :=
  rfl

/-- Action of `pointedPushforward` on a single supported reaction vector `Finsupp.single a c`. -/
@[simp, grind =]
theorem pointedPushforward_single {E E' : Type u}
    (φ₁ : (⟨Option E, none⟩ : Pointed.{u}) ⟶ ⟨Option E', none⟩) (a : E) (c : ℝ) :
    pointedPushforward φ₁ (Finsupp.single a c) =
      (φ₁.toFun (some a)).elim 0 fun b ↦ Finsupp.single b c := by
  rw [pointedPushforward, Finsupp.linearCombination_single]
  cases φ₁.toFun (some a) with
  | none => simp
  | some b => simp [Finsupp.smul_single]

/-- If $\varphi_1(\mathrm{some}\,a) = \mathrm{some}\,b$, then `pointedPushforward φ₁` maps
`Finsupp.single a c` to `Finsupp.single b c`. -/
theorem pointedPushforward_single_of_eq_some {E E' : Type u}
    (φ₁ : (⟨Option E, none⟩ : Pointed.{u}) ⟶ ⟨Option E', none⟩) {a : E} {b : E'}
    (h : φ₁.toFun (some a) = some b) (c : ℝ) :
    pointedPushforward φ₁ (Finsupp.single a c) = Finsupp.single b c := by
  rw [pointedPushforward_single, h]
  rfl

/-- If $\varphi_1(\mathrm{some}\,a) = \mathrm{none}$, then `pointedPushforward φ₁` annihilates
`Finsupp.single a c`. -/
theorem pointedPushforward_single_of_eq_none {E E' : Type u}
    (φ₁ : (⟨Option E, none⟩ : Pointed.{u}) ⟶ ⟨Option E', none⟩) {a : E}
    (h : φ₁.toFun (some a) = none) (c : ℝ) :
    pointedPushforward φ₁ (Finsupp.single a c) = 0 := by
  rw [pointedPushforward_single, h]
  rfl

/-- `pointedPushforward` sends the identity pointed morphism to `LinearMap.id`. -/
@[simp, grind =]
theorem pointedPushforward_id (E : Type u) :
    pointedPushforward (𝟙 (⟨Option E, none⟩ : Pointed.{u})) = LinearMap.id := by
  refine Finsupp.lhom_ext fun a c ↦ ?_
  exact pointedPushforward_single _ a c

/-- `pointedPushforward` preserves composition of pointed morphisms (using basepoint preservation
$\psi_1(\mathrm{none}) = \mathrm{none}$ when an edge is collapsed to the basepoint). -/
@[simp, grind =]
theorem pointedPushforward_comp {E E' E'' : Type u}
    (φ₁ : (⟨Option E, none⟩ : Pointed.{u}) ⟶ ⟨Option E', none⟩)
    (ψ₁ : (⟨Option E', none⟩ : Pointed.{u}) ⟶ ⟨Option E'', none⟩) :
    pointedPushforward (φ₁ ≫ ψ₁) =
      (pointedPushforward ψ₁).comp (pointedPushforward φ₁) := by
  refine Finsupp.lhom_ext fun a c ↦ ?_
  rw [pointedPushforward_single, LinearMap.comp_apply, pointedPushforward_single]
  change (ψ₁.toFun (φ₁.toFun (some a))).elim 0 (fun b ↦ Finsupp.single b c) = _
  cases h : φ₁.toFun (some a) with
  | none =>
    rw [ψ₁.map_point]
    simp
  | some b =>
    simp

/-- Linearizing pointed morphisms via `pointedPushforward` is injective: two pointed maps
$f, g : E_* \to E'_*$ inducing the same linear map $(E \to_0 \mathbb{R}) \to_{\mathbb{R}}
(E' \to_0 \mathbb{R})$ are equal. -/
theorem pointedPushforward_injective {E E' : Type u} :
    Function.Injective
      (pointedPushforward : ((⟨Option E, none⟩ : Pointed.{u}) ⟶ ⟨Option E', none⟩) →
        ((E →₀ ℝ) →ₗ[ℝ] (E' →₀ ℝ))) := by
  intro f g h
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.map_point.trans g.map_point.symm
  | some a =>
    have ha := LinearMap.congr_fun h (Finsupp.single a (1 : ℝ))
    rw [pointedPushforward_single, pointedPushforward_single] at ha
    cases hf : f.toFun (some a) with
    | none =>
      cases hg : g.toFun (some a) with
      | none => rfl
      | some b' =>
        rw [hf, hg] at ha
        exact absurd (Finsupp.single_eq_zero.mp ha.symm) one_ne_zero
    | some b =>
      cases hg : g.toFun (some a) with
      | none =>
        rw [hf, hg] at ha
        exact absurd (Finsupp.single_eq_zero.mp ha) one_ne_zero
      | some b' =>
        rw [hf, hg] at ha
        exact congrArg some (Finsupp.single_left_injective one_ne_zero ha)

namespace CRN

/-- Linearized source map $s : C_1(\Gamma) \to C_0(\Gamma)$ extending $e_a \mapsto s(e_a)$. -/
noncomputable def sourceLin (Γ : CRN.{u}) : (Γ.E →₀ ℝ) →ₗ[ℝ] (Γ.V → ℝ) :=
  Finsupp.linearCombination ℝ fun a ↦ Γ.s (some a)

/-- Action of `CRN.sourceLin` on `Finsupp.single a c`. -/
@[simp, grind =]
theorem sourceLin_single (Γ : CRN.{u}) (a : Γ.E) (c : ℝ) :
    Γ.sourceLin (Finsupp.single a c) = c • Γ.s (some a) :=
  Finsupp.linearCombination_single ℝ c a

/-- Linearized target map $t : C_1(\Gamma) \to C_0(\Gamma)$ extending $e_a \mapsto t(e_a)$. -/
noncomputable def targetLin (Γ : CRN.{u}) : (Γ.E →₀ ℝ) →ₗ[ℝ] (Γ.V → ℝ) :=
  Finsupp.linearCombination ℝ fun a ↦ Γ.t (some a)

/-- Action of `CRN.targetLin` on `Finsupp.single a c`. -/
@[simp, grind =]
theorem targetLin_single (Γ : CRN.{u}) (a : Γ.E) (c : ℝ) :
    Γ.targetLin (Finsupp.single a c) = c • Γ.t (some a) :=
  Finsupp.linearCombination_single ℝ c a

/-- The stoichiometric boundary operator $S_\Gamma : C_1(\Gamma) \to C_0(\Gamma)$, defined as the
unique $\mathbb{R}$-linear extension sending each basis reaction $e_a$ to its net stoichiometric
change vector $t(e_a) - s(e_a) \in \mathbb{R}^V$. -/
noncomputable def stoichLin (Γ : CRN.{u}) : (Γ.E →₀ ℝ) →ₗ[ℝ] (Γ.V → ℝ) :=
  Finsupp.linearCombination ℝ fun a ↦ Γ.pointedStoich (some a)

/-- Unfolding characterization of `CRN.stoichLin`. -/
theorem stoichLin_def (Γ : CRN.{u}) :
    Γ.stoichLin = Finsupp.linearCombination ℝ fun a ↦ Γ.pointedStoich (some a) :=
  rfl

/-- Action of `CRN.stoichLin` on a single reaction vector `Finsupp.single a c`. -/
@[simp, grind =]
theorem stoichLin_single (Γ : CRN.{u}) (a : Γ.E) (c : ℝ) :
    Γ.stoichLin (Finsupp.single a c) = c • Γ.pointedStoich (some a) :=
  Finsupp.linearCombination_single ℝ c a

/-- Species-wise evaluation of `CRN.stoichLin` on `Finsupp.single a c`. -/
@[simp, grind =]
theorem stoichLin_single_apply (Γ : CRN.{u}) (a : Γ.E) (c : ℝ) (v : Γ.V) :
    Γ.stoichLin (Finsupp.single a c) v = c * Γ.stoichMatrix v a := by
  rw [stoichLin_single, Pi.smul_apply, smul_eq_mul, pointedStoich_some]

/-- `CRN.stoichLin` equals `CRN.targetLin - CRN.sourceLin`. -/
theorem stoichLin_eq_targetLin_sub_sourceLin (Γ : CRN.{u}) :
    Γ.stoichLin = Γ.targetLin - Γ.sourceLin := by
  refine Finsupp.lhom_ext fun a c ↦ ?_
  simp [pointedStoich_def, smul_sub]

/-- For a chemical reaction network with finitely many reactions `[Fintype Γ.E]`, the matrix
stoichiometric operator $(E \to \mathbb{R}) \to_{\mathbb{R}} (V \to \mathbb{R})$ given by
multiplying by `Γ.stoichMatrix`. -/
def stoichFunLin (Γ : CRN.{u}) [Fintype Γ.E] : (Γ.E → ℝ) →ₗ[ℝ] (Γ.V → ℝ) :=
  Matrix.mulVecLin Γ.stoichMatrix

/-- Unfolding characterization of `CRN.stoichFunLin`. -/
theorem stoichFunLin_def (Γ : CRN.{u}) [Fintype Γ.E] :
    Γ.stoichFunLin = Matrix.mulVecLin Γ.stoichMatrix :=
  rfl

/-- Species-wise evaluation of `CRN.stoichFunLin` as the matrix-vector sum
$\sum_{a \in E} S_{v, a} r_a$. -/
@[simp, grind =]
theorem stoichFunLin_apply (Γ : CRN.{u}) [Fintype Γ.E] (r : Γ.E → ℝ) (v : Γ.V) :
    Γ.stoichFunLin r v = ∑ a : Γ.E, Γ.stoichMatrix v a * r a :=
  rfl

/-- Compatibility of `CRN.stoichFunLin` and `CRN.stoichLin` across the finite-reaction equivalence
`CRN.chain1EquivFun`. -/
theorem stoichFunLin_comp_chain1EquivFun (Γ : CRN.{u}) [Fintype Γ.E] :
    Γ.stoichFunLin ∘ₗ Γ.chain1EquivFun.toLinearMap = Γ.stoichLin := by
  classical
  refine Finsupp.lhom_ext fun a c ↦ ?_
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, stoichFunLin_apply, chain1EquivFun_apply,
    stoichLin_single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finsupp.single_eq_same, mul_comm]
  · intro b _ hba
    exact mul_eq_zero_of_right _ (Finsupp.single_eq_of_ne hba)
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Evaluating `CRN.stoichLin` on `Γ.chain1EquivFun.symm r` recovers `Γ.stoichFunLin r`. -/
@[simp, grind =]
theorem stoichLin_chain1EquivFun_symm (Γ : CRN.{u}) [Fintype Γ.E] (r : Γ.E → ℝ) :
    Γ.stoichLin (Γ.chain1EquivFun.symm r) = Γ.stoichFunLin r := by
  rw [← stoichFunLin_comp_chain1EquivFun]
  simp

namespace Hom

/-- Every CRN morphism intertwines the linearized source maps:
$\varphi_0 \circ s_\Gamma = s_{\Gamma'} \circ (\varphi_1)_*$. -/
theorem sourceLin_comm {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    φ.φ₀ ∘ₗ Γ.sourceLin = Γ'.sourceLin ∘ₗ pointedPushforward φ.φ₁ := by
  let f₁ : (⟨Option Γ.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Γ'.E, none⟩ := φ.φ₁
  change φ.φ₀ ∘ₗ Γ.sourceLin = Γ'.sourceLin ∘ₗ pointedPushforward f₁
  refine Finsupp.lhom_ext fun a c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sourceLin_single, map_smul, φ.comm_s (some a),
    pointedPushforward_single]
  change c • Γ'.s (f₁.toFun (some a)) =
    Γ'.sourceLin ((f₁.toFun (some a)).elim 0 fun b ↦ Finsupp.single b c)
  cases f₁.toFun (some a) with
  | none => simp
  | some b => simp

/-- Every CRN morphism intertwines the linearized target maps:
$\varphi_0 \circ t_\Gamma = t_{\Gamma'} \circ (\varphi_1)_*$. -/
theorem targetLin_comm {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    φ.φ₀ ∘ₗ Γ.targetLin = Γ'.targetLin ∘ₗ pointedPushforward φ.φ₁ := by
  let f₁ : (⟨Option Γ.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Γ'.E, none⟩ := φ.φ₁
  change φ.φ₀ ∘ₗ Γ.targetLin = Γ'.targetLin ∘ₗ pointedPushforward f₁
  refine Finsupp.lhom_ext fun a c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, targetLin_single, map_smul, φ.comm_t (some a),
    pointedPushforward_single]
  change c • Γ'.t (f₁.toFun (some a)) =
    Γ'.targetLin ((f₁.toFun (some a)).elim 0 fun b ↦ Finsupp.single b c)
  cases f₁.toFun (some a) with
  | none => simp
  | some b => simp

/-- Every CRN morphism intertwines the stoichiometric boundary operators:
$\varphi_0 \circ S_\Gamma = S_{\Gamma'} \circ (\varphi_1)_*$. -/
theorem stoichLin_comm {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    φ.φ₀ ∘ₗ Γ.stoichLin = Γ'.stoichLin ∘ₗ pointedPushforward φ.φ₁ := by
  rw [stoichLin_eq_targetLin_sub_sourceLin, stoichLin_eq_targetLin_sub_sourceLin,
    LinearMap.comp_sub, LinearMap.sub_comp, targetLin_comm φ, sourceLin_comm φ]

end Hom

end CRN

/-- The stoichiometry functor `CRN.{u} ⥤ Arrow (ModuleCat.{u} ℝ)` sending each chemical reaction
network $\Gamma$ to its stoichiometric linear map $S_\Gamma : C_1(\Gamma) \to C_0(\Gamma)$ and each
CRN morphism $\varphi = (\varphi_0, \varphi_1)$ to the commutative square
$((\varphi_1)_*, \varphi_0)$. -/
noncomputable def stoichArrowFunctor : CRN.{u} ⥤ Arrow (ModuleCat.{u} ℝ) where
  obj Γ := Arrow.mk (ModuleCat.ofHom Γ.stoichLin)
  map φ :=
    Arrow.homMk (ModuleCat.ofHom (pointedPushforward φ.φ₁)) (ModuleCat.ofHom φ.φ₀)
      (ModuleCat.hom_ext (CRN.Hom.stoichLin_comm φ).symm)
  map_id Γ := by
    apply Arrow.hom_ext
    · change ModuleCat.ofHom (pointedPushforward (𝟙 (⟨Option Γ.E, none⟩ : Pointed.{u}))) = 𝟙 _
      rw [pointedPushforward_id, ModuleCat.ofHom_id]
    · rfl
  map_comp {X Y Z} f g := by
    apply Arrow.hom_ext
    · let f₁ : (⟨Option X.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Y.E, none⟩ := f.φ₁
      let g₁ : (⟨Option Y.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Z.E, none⟩ := g.φ₁
      change ModuleCat.ofHom (pointedPushforward (f₁ ≫ g₁)) =
        ModuleCat.ofHom (pointedPushforward f₁) ≫ ModuleCat.ofHom (pointedPushforward g₁)
      rw [pointedPushforward_comp, ModuleCat.ofHom_comp]
    · rfl

/-- Domain of `stoichArrowFunctor.obj Γ` is $C_1(\Gamma)$. -/
@[simp, grind =]
theorem stoichArrowFunctor_obj_left (Γ : CRN.{u}) :
    (stoichArrowFunctor.obj Γ).left = ModuleCat.of ℝ (Γ.E →₀ ℝ) :=
  rfl

/-- Codomain of `stoichArrowFunctor.obj Γ` is $C_0(\Gamma)$. -/
@[simp, grind =]
theorem stoichArrowFunctor_obj_right (Γ : CRN.{u}) :
    (stoichArrowFunctor.obj Γ).right = ModuleCat.of ℝ (Γ.V → ℝ) :=
  rfl

/-- Underlying arrow of `stoichArrowFunctor.obj Γ` is `ModuleCat.ofHom Γ.stoichLin`. -/
@[simp, grind =]
theorem stoichArrowFunctor_obj_hom (Γ : CRN.{u}) :
    (stoichArrowFunctor.obj Γ).hom = ModuleCat.ofHom Γ.stoichLin :=
  rfl

/-- Left component of `stoichArrowFunctor.map φ` is `pointedPushforward φ.φ₁`. -/
@[simp, grind =]
theorem stoichArrowFunctor_map_left {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    (stoichArrowFunctor.map φ).left = ModuleCat.ofHom (pointedPushforward φ.φ₁) :=
  rfl

/-- Right component of `stoichArrowFunctor.map φ` is `φ.φ₀`. -/
@[simp, grind =]
theorem stoichArrowFunctor_map_right {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    (stoichArrowFunctor.map φ).right = ModuleCat.ofHom φ.φ₀ :=
  rfl

/-- The stoichiometry functor $\mathrm{Stoich} : \mathbf{CRN} \to [\mathbf{A}_2, \mathbf{Vect}]$,
assigning to every chemical reaction network $\Gamma$ the type-$A_2$ quiver representation
$C_1(\Gamma) \xrightarrow{S_\Gamma} C_0(\Gamma)$. -/
noncomputable def stoichFunctor : CRN.{u} ⥤ (Fin 2 ⥤ ModuleCat.{u} ℝ) :=
  stoichArrowFunctor.{u} ⋙ arrowToQuiverRep

/-- Evaluation of `stoichFunctor.obj Γ` at `0 : Fin 2` is $C_1(\Gamma)$. -/
@[simp, grind =]
theorem stoichFunctor_obj_zero (Γ : CRN.{u}) :
    (stoichFunctor.obj Γ).obj 0 = ModuleCat.of ℝ (Γ.E →₀ ℝ) :=
  rfl

/-- Evaluation of `stoichFunctor.obj Γ` at `1 : Fin 2` is $C_0(\Gamma)$. -/
@[simp, grind =]
theorem stoichFunctor_obj_one (Γ : CRN.{u}) :
    (stoichFunctor.obj Γ).obj 1 = ModuleCat.of ℝ (Γ.V → ℝ) :=
  rfl

/-- Evaluation of `stoichFunctor.obj Γ` on `a2Hom` is `ModuleCat.ofHom Γ.stoichLin`. -/
@[simp, grind =]
theorem stoichFunctor_obj_map_a2Hom (Γ : CRN.{u}) :
    (stoichFunctor.obj Γ).map a2Hom = ModuleCat.ofHom Γ.stoichLin :=
  rfl

/-- Component at `0 : Fin 2` of `stoichFunctor.map φ`. -/
@[simp, grind =]
theorem stoichFunctor_map_app_zero {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    (stoichFunctor.map φ).app 0 = ModuleCat.ofHom (pointedPushforward φ.φ₁) :=
  rfl

/-- Component at `1 : Fin 2` of `stoichFunctor.map φ`. -/
@[simp, grind =]
theorem stoichFunctor_map_app_one {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    (stoichFunctor.map φ).app 1 = ModuleCat.ofHom φ.φ₀ :=
  rfl

/-- Canonical natural isomorphism identifying `stoichFunctor ⋙ quiverRepToArrow` with
`stoichArrowFunctor`. -/
noncomputable def stoichFunctorCompToArrowIso :
    stoichFunctor.{u} ⋙ quiverRepToArrow ≅ stoichArrowFunctor.{u} :=
  Functor.associator stoichArrowFunctor.{u} arrowToQuiverRep quiverRepToArrow ≪≫
    Functor.isoWhiskerLeft stoichArrowFunctor.{u} quiverRepArrowEquivalence.counitIso ≪≫
    Functor.rightUnitor stoichArrowFunctor.{u}

/-- An arrow $A$ in a category `C` whose left and right objects are zero objects is itself a zero
object in `Arrow C`. -/
private theorem isZero_arrow_of_isZero {C : Type*} [Category* C] (A : Arrow C)
    (hL : IsZero A.left) (hR : IsZero A.right) : IsZero A where
  unique_to B :=
    ⟨{ default := Arrow.homMk (hL.to_ B.left) (hR.to_ B.right) (hL.eq_of_src _ _)
       uniq := fun _ ↦ Arrow.hom_ext _ _ (hL.eq_of_src _ _) (hR.eq_of_src _ _) }⟩
  unique_from B :=
    ⟨{ default := Arrow.homMk (hL.from_ B.left) (hR.from_ B.right) (hR.eq_of_tgt _ _)
       uniq := fun _ ↦ Arrow.hom_ext _ _ (hL.eq_of_tgt _ _) (hR.eq_of_tgt _ _) }⟩

/-- A type-$A_2$ quiver representation `F` whose values at `0` and `1` are zero objects is itself
a zero object in `Fin 2 ⥤ C`. -/
private theorem isZero_quiverRep_of_isZero {C : Type*} [Category* C] (F : Fin 2 ⥤ C)
    (h₀ : IsZero (F.obj 0)) (h₁ : IsZero (F.obj 1)) : IsZero F where
  unique_to G :=
    ⟨{ default := ComposableArrows.homMk₁ (h₀.to_ (G.obj 0)) (h₁.to_ (G.obj 1))
         (h₀.eq_of_src _ _)
       uniq := fun _ ↦ ComposableArrows.hom_ext₁ (h₀.eq_of_src _ _) (h₁.eq_of_src _ _) }⟩
  unique_from G :=
    ⟨{ default := ComposableArrows.homMk₁ (h₀.from_ (G.obj 0)) (h₁.from_ (G.obj 1))
         (h₁.eq_of_tgt _ _)
       uniq := fun _ ↦ ComposableArrows.hom_ext₁ (h₀.eq_of_tgt _ _) (h₁.eq_of_tgt _ _) }⟩

/-- `stoichArrowFunctor` maps the trivial chemical reaction network `emptyCRN` to a zero object in
`Arrow (ModuleCat.{u} ℝ)`. -/
theorem isZero_stoichArrowFunctor_emptyCRN :
    IsZero (stoichArrowFunctor.obj emptyCRN.{u}) := by
  have hE : Subsingleton (emptyCRN.{u}.E →₀ ℝ) :=
    ⟨fun f g ↦ Finsupp.ext fun a ↦ PEmpty.elim a⟩
  have hV : Subsingleton (emptyCRN.{u}.V → ℝ) := subsingleton_emptyCRN_speciesSpace
  exact isZero_arrow_of_isZero _
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℝ (emptyCRN.{u}.E →₀ ℝ)))
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℝ (emptyCRN.{u}.V → ℝ)))

/-- `stoichFunctor` maps the trivial chemical reaction network `emptyCRN` to a zero object in
`Fin 2 ⥤ ModuleCat.{u} ℝ`. -/
theorem isZero_stoichFunctor_emptyCRN :
    IsZero (stoichFunctor.obj emptyCRN.{u}) := by
  have hE : Subsingleton (emptyCRN.{u}.E →₀ ℝ) :=
    ⟨fun f g ↦ Finsupp.ext fun a ↦ PEmpty.elim a⟩
  have hV : Subsingleton (emptyCRN.{u}.V → ℝ) := subsingleton_emptyCRN_speciesSpace
  exact isZero_quiverRep_of_isZero _
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℝ (emptyCRN.{u}.E →₀ ℝ)))
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℝ (emptyCRN.{u}.V → ℝ)))

/-! ### Functorial homology of quiver representations and chemical reaction networks -/

/-- For any morphism `sq : A ⟶ A'` in `Arrow (ModuleCat.{u} ℝ)`, `sq.right` maps the image of `A`
into the image of `A'`. -/
theorem arrow_range_le_comap {A A' : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ A') :
    LinearMap.range A.hom.hom ≤
      Submodule.comap sq.right.hom (LinearMap.range A'.hom.hom) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨sq.left.hom x, ?_⟩
  exact LinearMap.congr_fun (arrow_w_linear sq) x

/-- Concrete degree-0 homology functor $H_0 : \mathrm{Arrow}(\mathbf{Vect}) \to \mathbf{Vect}$
sending an arrow $A : V \to W$ to its cokernel quotient `W ⧸ LinearMap.range A` and a commutative
square to the induced map `Submodule.mapQ`. -/
noncomputable def arrowH0Functor : Arrow (ModuleCat.{u} ℝ) ⥤ ModuleCat.{u} ℝ where
  obj A := ModuleCat.of ℝ (A.right ⧸ LinearMap.range A.hom.hom)
  map {A A'} sq :=
    ModuleCat.ofHom
      (Submodule.mapQ (LinearMap.range A.hom.hom) (LinearMap.range A'.hom.hom) sq.right.hom
        (arrow_range_le_comap sq))
  map_id A := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, Arrow.id_right, ModuleCat.hom_id, Submodule.mapQ_id]
  map_comp {A B C} f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, Arrow.comp_right, ModuleCat.hom_comp]
    exact Submodule.mapQ_comp (LinearMap.range A.hom.hom) (LinearMap.range B.hom.hom)
      (LinearMap.range C.hom.hom) f.right.hom g.right.hom (arrow_range_le_comap f)
      (arrow_range_le_comap g)

/-- Action of `arrowH0Functor` on objects. -/
@[simp, grind =]
theorem arrowH0Functor_obj (A : Arrow (ModuleCat.{u} ℝ)) :
    arrowH0Functor.obj A = ModuleCat.of ℝ (A.right ⧸ LinearMap.range A.hom.hom) :=
  rfl

/-- Evaluation of `arrowH0Functor.map sq` on a quotient class `Submodule.Quotient.mk y`. -/
@[grind =]
theorem arrowH0Functor_map_mk {A A' : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ A') (y : A.right) :
    (arrowH0Functor.map sq).hom (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (sq.right.hom y) :=
  rfl

/-- Canonical isomorphism identifying `arrowH0Functor.obj A` with the categorical cokernel
`Limits.cokernel A.hom` in `ModuleCat.{u} ℝ`. -/
noncomputable def arrowH0IsoCokernel (A : Arrow (ModuleCat.{u} ℝ)) :
    arrowH0Functor.obj A ≅ Limits.cokernel A.hom :=
  (ModuleCat.cokernelIsoRangeQuotient A.hom).symm

/-- `arrowH0IsoCokernel` intertwines the quotient projection `(LinearMap.range A.hom.hom).mkQ` with
`Limits.cokernel.π A.hom`. -/
@[simp]
theorem mkQ_comp_arrowH0IsoCokernel_hom (A : Arrow (ModuleCat.{u} ℝ)) :
    ModuleCat.ofHom (LinearMap.range A.hom.hom).mkQ ≫ (arrowH0IsoCokernel A).hom =
      Limits.cokernel.π A.hom :=
  ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv A.hom

/-- For any morphism `sq : A ⟶ A'` in `Arrow (ModuleCat.{u} ℝ)`, `sq.left` maps `ker A` into
`ker A'`. -/
theorem arrow_map_mem_ker {A A' : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ A')
    (x : LinearMap.ker A.hom.hom) :
    sq.left.hom x.1 ∈ LinearMap.ker A'.hom.hom := by
  rw [LinearMap.mem_ker]
  have h := LinearMap.congr_fun (arrow_w_linear sq) x.1
  change A'.hom.hom (sq.left.hom x.1) = sq.right.hom (A.hom.hom x.1) at h
  rw [h, LinearMap.mem_ker.mp x.2, map_zero]

/-- Concrete degree-1 homology functor $H_1 : \mathrm{Arrow}(\mathbf{Vect}) \to \mathbf{Vect}$
sending an arrow $A : V \to W$ to its kernel submodule `LinearMap.ker A` and a commutative square
to the restricted domain map `LinearMap.codRestrict`. -/
def arrowH1Functor : Arrow (ModuleCat.{u} ℝ) ⥤ ModuleCat.{u} ℝ where
  obj A := ModuleCat.of ℝ (LinearMap.ker A.hom.hom)
  map {A A'} sq :=
    ModuleCat.ofHom
      (LinearMap.codRestrict (LinearMap.ker A'.hom.hom)
        (sq.left.hom.comp (LinearMap.ker A.hom.hom).subtype) (arrow_map_mem_ker sq))
  map_id _ := by
    apply ModuleCat.hom_ext
    ext
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    ext
    rfl

/-- Action of `arrowH1Functor` on objects. -/
@[simp, grind =]
theorem arrowH1Functor_obj (A : Arrow (ModuleCat.{u} ℝ)) :
    arrowH1Functor.obj A = ModuleCat.of ℝ (LinearMap.ker A.hom.hom) :=
  rfl

/-- Underlying value in `A'.left` of `(arrowH1Functor.map sq).hom x`. -/
@[grind =]
theorem arrowH1Functor_map_coe {A A' : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ A')
    (x : LinearMap.ker A.hom.hom) :
    (((arrowH1Functor.map sq).hom x).1 : A'.left) = sq.left.hom x.1 :=
  rfl

/-- Canonical isomorphism identifying `arrowH1Functor.obj A` with the categorical kernel
`Limits.kernel A.hom` in `ModuleCat.{u} ℝ`. -/
noncomputable def arrowH1IsoKernel (A : Arrow (ModuleCat.{u} ℝ)) :
    arrowH1Functor.obj A ≅ Limits.kernel A.hom :=
  (ModuleCat.kernelIsoKer A.hom).symm

/-- `arrowH1IsoKernel` intertwines `Limits.kernel.ι A.hom` with the submodule inclusion
`(LinearMap.ker A.hom.hom).subtype`. -/
@[simp]
theorem arrowH1IsoKernel_hom_comp_kernel_ι (A : Arrow (ModuleCat.{u} ℝ)) :
    (arrowH1IsoKernel A).hom ≫ Limits.kernel.ι A.hom =
      ModuleCat.ofHom (LinearMap.ker A.hom.hom).subtype :=
  ModuleCat.kernelIsoKer_inv_kernel_ι A.hom

/-- The $\{0, 1\}$-graded homology functor on `Arrow (ModuleCat.{u} ℝ)`, sending an arrow $A$ to
$(H_0(A), H_1(A)) = (\mathrm{coker}\,A, \ker A)$ in `GradedObject (Fin 2) (ModuleCat.{u} ℝ)`. -/
noncomputable def arrowHomologyFunctor :
    Arrow (ModuleCat.{u} ℝ) ⥤ GradedObject (Fin 2) (ModuleCat.{u} ℝ) where
  obj A
    | ⟨0, _⟩ => arrowH0Functor.obj A
    | ⟨1, _⟩ => arrowH1Functor.obj A
  map sq
    | ⟨0, _⟩ => arrowH0Functor.map sq
    | ⟨1, _⟩ => arrowH1Functor.map sq
  map_id A := by
    apply GradedObject.hom_ext
    intro i
    match i with
    | ⟨0, _⟩ => exact arrowH0Functor.map_id A
    | ⟨1, _⟩ => exact arrowH1Functor.map_id A
  map_comp f g := by
    apply GradedObject.hom_ext
    intro i
    match i with
    | ⟨0, _⟩ => exact arrowH0Functor.map_comp f g
    | ⟨1, _⟩ => exact arrowH1Functor.map_comp f g

/-- Degree-0 component of `arrowHomologyFunctor.obj A` is `arrowH0Functor.obj A`. -/
@[simp, grind =]
theorem arrowHomologyFunctor_obj_zero (A : Arrow (ModuleCat.{u} ℝ)) :
    arrowHomologyFunctor.obj A 0 = arrowH0Functor.obj A :=
  rfl

/-- Degree-1 component of `arrowHomologyFunctor.obj A` is `arrowH1Functor.obj A`. -/
@[simp, grind =]
theorem arrowHomologyFunctor_obj_one (A : Arrow (ModuleCat.{u} ℝ)) :
    arrowHomologyFunctor.obj A 1 = arrowH1Functor.obj A :=
  rfl

/-- Degree-0 component of `arrowHomologyFunctor.map sq` is `arrowH0Functor.map sq`. -/
@[simp, grind =]
theorem arrowHomologyFunctor_map_zero {A A' : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ A') :
    arrowHomologyFunctor.map sq 0 = arrowH0Functor.map sq :=
  rfl

/-- Degree-1 component of `arrowHomologyFunctor.map sq` is `arrowH1Functor.map sq`. -/
@[simp, grind =]
theorem arrowHomologyFunctor_map_one {A A' : Arrow (ModuleCat.{u} ℝ)} (sq : A ⟶ A') :
    arrowHomologyFunctor.map sq 1 = arrowH1Functor.map sq :=
  rfl

/-- The $\{0, 1\}$-graded homology functor $H_* : [\mathbf{A}_2, \mathbf{Vect}] \to
\mathbf{2grVect}$, sending a quiver representation $A$ to $H_0(A) = \mathrm{coker}\,A(u)$ in
degree `0` and $H_1(A) = \ker A(u)$ in degree `1`. -/
noncomputable def quiverHomologyFunctor :
    (Fin 2 ⥤ ModuleCat.{u} ℝ) ⥤ GradedObject (Fin 2) (ModuleCat.{u} ℝ) :=
  quiverRepToArrow ⋙ arrowHomologyFunctor

/-- Degree-0 homology of a type-$A_2$ quiver representation `F` is `coker (F.map a2Hom)`. -/
@[simp, grind =]
theorem quiverHomologyFunctor_obj_zero (F : Fin 2 ⥤ ModuleCat.{u} ℝ) :
    quiverHomologyFunctor.obj F 0 =
      ModuleCat.of ℝ (F.obj 1 ⧸ LinearMap.range (F.map a2Hom).hom) :=
  rfl

/-- Degree-1 homology of a type-$A_2$ quiver representation `F` is `ker (F.map a2Hom)`. -/
@[simp, grind =]
theorem quiverHomologyFunctor_obj_one (F : Fin 2 ⥤ ModuleCat.{u} ℝ) :
    quiverHomologyFunctor.obj F 1 =
      ModuleCat.of ℝ (LinearMap.ker (F.map a2Hom).hom) :=
  rfl

/-- Degree-0 induced map of `quiverHomologyFunctor` on a natural transformation `φ`. -/
@[simp, grind =]
theorem quiverHomologyFunctor_map_zero {F G : Fin 2 ⥤ ModuleCat.{u} ℝ} (φ : F ⟶ G) :
    quiverHomologyFunctor.map φ 0 = arrowH0Functor.map (quiverRepToArrow.map φ) :=
  rfl

/-- Degree-1 induced map of `quiverHomologyFunctor` on a natural transformation `φ`. -/
@[simp, grind =]
theorem quiverHomologyFunctor_map_one {F G : Fin 2 ⥤ ModuleCat.{u} ℝ} (φ : F ⟶ G) :
    quiverHomologyFunctor.map φ 1 = arrowH1Functor.map (quiverRepToArrow.map φ) :=
  rfl

/-- The functorial $\{0, 1\}$-graded homology $H_* : \mathbf{CRN} \to \mathbf{2grVect}$ of chemical
reaction networks, defined as the composite `stoichFunctor ⋙ quiverHomologyFunctor`. -/
noncomputable def crnHomologyFunctor :
    CRN.{u} ⥤ GradedObject (Fin 2) (ModuleCat.{u} ℝ) :=
  stoichFunctor.{u} ⋙ quiverHomologyFunctor

/-- The degree-0 homology functor $H_0 : \mathbf{CRN} \to \mathbf{Vect}$ sending $\Gamma$ to
$\mathrm{coker}\,S_\Gamma = \mathbb{R}^V / \mathrm{im}\,S_\Gamma$. -/
noncomputable def crnH0Functor : CRN.{u} ⥤ ModuleCat.{u} ℝ :=
  stoichArrowFunctor.{u} ⋙ arrowH0Functor

/-- The degree-1 homology functor $H_1 : \mathbf{CRN} \to \mathbf{Vect}$ sending $\Gamma$ to
$\ker S_\Gamma$. -/
noncomputable def crnH1Functor : CRN.{u} ⥤ ModuleCat.{u} ℝ :=
  stoichArrowFunctor.{u} ⋙ arrowH1Functor

/-- Degree-0 evaluation of `crnHomologyFunctor.obj Γ` agrees with `crnH0Functor.obj Γ`. -/
@[simp, grind =]
theorem crnHomologyFunctor_obj_zero (Γ : CRN.{u}) :
    crnHomologyFunctor.obj Γ 0 = crnH0Functor.obj Γ :=
  rfl

/-- Degree-1 evaluation of `crnHomologyFunctor.obj Γ` agrees with `crnH1Functor.obj Γ`. -/
@[simp, grind =]
theorem crnHomologyFunctor_obj_one (Γ : CRN.{u}) :
    crnHomologyFunctor.obj Γ 1 = crnH1Functor.obj Γ :=
  rfl

/-- Degree-0 evaluation of `crnHomologyFunctor.map φ` agrees with `crnH0Functor.map φ`. -/
@[simp, grind =]
theorem crnHomologyFunctor_map_zero {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    crnHomologyFunctor.map φ 0 = crnH0Functor.map φ :=
  rfl

/-- Degree-1 evaluation of `crnHomologyFunctor.map φ` agrees with `crnH1Functor.map φ`. -/
@[simp, grind =]
theorem crnHomologyFunctor_map_one {Γ Γ' : CRN.{u}} (φ : Γ ⟶ Γ') :
    crnHomologyFunctor.map φ 1 = crnH1Functor.map φ :=
  rfl

/-- Natural isomorphism identifying `crnHomologyFunctor` (`stoichFunctor ⋙ quiverHomologyFunctor`)
with `stoichArrowFunctor ⋙ arrowHomologyFunctor`. -/
noncomputable def crnHomologyIsoArrowHomology :
    crnHomologyFunctor.{u} ≅ stoichArrowFunctor.{u} ⋙ arrowHomologyFunctor :=
  (Functor.associator stoichFunctor.{u} quiverRepToArrow arrowHomologyFunctor).symm ≪≫
    Functor.isoWhiskerRight stoichFunctorCompToArrowIso.{u} arrowHomologyFunctor

/-! ### Steady-state reaction-rate vectors and $H_1(\Gamma)$ -/

namespace CRN

/-- For a chemical reaction network $\Gamma$ with finitely many reactions `[Fintype Γ.E]`, the
$\mathbb{R}$-submodule of steady-state reaction-rate vectors $r : E \to \mathbb{R}$ solving
$\sum_{a \in E} S_{v, a} r_a = 0$ for every species $v \in V$. -/
def steadyStateSubmodule (Γ : CRN.{u}) [Fintype Γ.E] : Submodule ℝ (Γ.E → ℝ) where
  carrier := {r : Γ.E → ℝ | ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0}
  add_mem' {r₁ r₂} hr₁ hr₂ v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hr₁ v, hr₂ v, add_zero]
  zero_mem' v := by simp
  smul_mem' c {r} hr v := by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ a : Γ.E, Γ.stoichMatrix v a * (c * r a)
          = c * ∑ a : Γ.E, Γ.stoichMatrix v a * r a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
      _ = 0 := by rw [hr v, mul_zero]

/-- Membership in `CRN.steadyStateSubmodule`. -/
@[simp, grind =]
theorem mem_steadyStateSubmodule (Γ : CRN.{u}) [Fintype Γ.E] (r : Γ.E → ℝ) :
    r ∈ Γ.steadyStateSubmodule ↔ ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0 :=
  Iff.rfl

/-- `CRN.steadyStateSubmodule` coincides with `LinearMap.ker Γ.stoichFunLin`. -/
theorem steadyStateSubmodule_eq_ker_stoichFunLin (Γ : CRN.{u}) [Fintype Γ.E] :
    Γ.steadyStateSubmodule = LinearMap.ker Γ.stoichFunLin := by
  ext r
  simp [funext_iff]

end CRN

/-- Additive commutative group structure on steady-state reaction-rate vectors
`{r : Γ.E → ℝ // ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0}`. -/
instance instAddCommGroupSteadyStateRates (Γ : CRN.{u}) [Fintype Γ.E] :
    AddCommGroup {r : Γ.E → ℝ // ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0} :=
  inferInstanceAs (AddCommGroup Γ.steadyStateSubmodule)

/-- Real vector space structure on steady-state reaction-rate vectors
`{r : Γ.E → ℝ // ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0}` solving $S_\Gamma r = 0$. -/
instance instModuleRealSteadyStateRates (Γ : CRN.{u}) [Fintype Γ.E] :
    Module ℝ {r : Γ.E → ℝ // ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0} :=
  inferInstanceAs (Module ℝ Γ.steadyStateSubmodule)

/-- Linear equivalence identifying steady-state reaction-rate vectors $r : E \to \mathbb{R}$
satisfying $\sum_{a \in E} S_{v, a} r_a = 0$ for all $v \in V$ with the first homology group
$H_1(\Gamma) = \ker S_\Gamma$ when `Γ.E` is finite. -/
noncomputable def steadyStateEquivH1 (Γ : CRN.{u}) [Fintype Γ.E] :
    {r : Γ.E → ℝ // ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0} ≃ₗ[ℝ]
      LinearMap.ker Γ.stoichLin where
  toFun r :=
    ⟨Γ.chain1EquivFun.symm r.1, by
      rw [LinearMap.mem_ker, CRN.stoichLin_chain1EquivFun_symm]
      ext v
      exact r.2 v⟩
  map_add' r₁ r₂ := by
    apply Subtype.ext
    exact map_add Γ.chain1EquivFun.symm r₁.1 r₂.1
  map_smul' c r := by
    apply Subtype.ext
    exact map_smul Γ.chain1EquivFun.symm c r.1
  invFun c :=
    ⟨Γ.chain1EquivFun c.1, fun v ↦ by
      have hc : (Γ.stoichFunLin ∘ₗ Γ.chain1EquivFun.toLinearMap) c.1 = 0 := by
        rw [CRN.stoichFunLin_comp_chain1EquivFun]
        exact LinearMap.mem_ker.mp c.2
      exact congrFun hc v⟩
  left_inv r := by
    apply Subtype.ext
    exact Γ.chain1EquivFun.right_inv r.1
  right_inv c := by
    apply Subtype.ext
    exact Γ.chain1EquivFun.left_inv c.1

/-- Evaluating `(steadyStateEquivH1 Γ r).1` at a reaction $a \in E$ yields $r_a$. -/
@[grind =]
theorem steadyStateEquivH1_apply_coe (Γ : CRN.{u}) [Fintype Γ.E]
    (r : {r : Γ.E → ℝ // ∀ v : Γ.V, ∑ a : Γ.E, Γ.stoichMatrix v a * r a = 0}) (a : Γ.E) :
    (steadyStateEquivH1 Γ r).1 a = r.1 a :=
  CRN.chain1EquivFun_symm_apply Γ r.1 a

/-- Evaluating `(steadyStateEquivH1 Γ).symm c` at a reaction $a \in E$ yields $c_a$. -/
@[grind =]
theorem steadyStateEquivH1_symm_apply_coe (Γ : CRN.{u}) [Fintype Γ.E]
    (c : LinearMap.ker Γ.stoichLin) (a : Γ.E) :
    ((steadyStateEquivH1 Γ).symm c).1 a = c.1 a :=
  rfl

/-- In the five-species, six-reaction multimolecular network `example1CRN`, the uniform unit rate
vector $r = (1, 1, 1, 1, 1, 1)$ satisfies the steady-state rate equation $S r = 0$, witnessing
that $H_1(\mathrm{example1CRN}) = \ker S_{\mathrm{example1CRN}}$ is nontrivial. -/
theorem nontrivial_example1CRN_ker_stoichLin :
    Nontrivial (LinearMap.ker example1CRN.stoichLin) := by
  let instE : Fintype example1CRN.E := inferInstanceAs (Fintype (Fin 6))
  have h_ss : ∀ v : example1CRN.V,
      ∑ a : example1CRN.E, example1CRN.stoichMatrix v a * (1 : ℝ) = 0 := by
    intro (v : Fin 5)
    change ∑ a : Fin 6, example1CRN.stoichMatrix v a * (1 : ℝ) = 0
    rw [example1CRN_stoichMatrix_eq, Fin.sum_univ_six]
    fin_cases v
    · change (1 : ℝ) * 1 + 0 * 1 + (-1) * 1 + 0 * 1 + 0 * 1 + 0 * 1 = 0; norm_num
    · change (0 : ℝ) * 1 + 1 * 1 + (-1) * 1 + 0 * 1 + 0 * 1 + 0 * 1 = 0; norm_num
    · change (0 : ℝ) * 1 + 0 * 1 + 1 * 1 + (-1) * 1 + 0 * 1 + 0 * 1 = 0; norm_num
    · change (0 : ℝ) * 1 + 0 * 1 + 1 * 1 + 0 * 1 + (-1) * 1 + 0 * 1 = 0; norm_num
    · change (0 : ℝ) * 1 + 0 * 1 + 0 * 1 + 1 * 1 + 0 * 1 + (-1) * 1 = 0; norm_num
  refine ⟨0, steadyStateEquivH1 example1CRN ⟨fun _ ↦ 1, h_ss⟩, ?_⟩
  intro h
  have h0 : (0 : ℝ) = (steadyStateEquivH1 example1CRN ⟨fun _ ↦ 1, h_ss⟩).1 (0 : Fin 6) :=
    congrArg (fun x : LinearMap.ker example1CRN.stoichLin ↦ x.1 (0 : Fin 6)) h
  have h1 : (steadyStateEquivH1 example1CRN ⟨fun _ ↦ 1, h_ss⟩).1 (0 : Fin 6) = 1 :=
    steadyStateEquivH1_apply_coe example1CRN ⟨fun _ ↦ 1, h_ss⟩ (0 : Fin 6)
  exact zero_ne_one (h0.trans h1)

end Papers.arxiv_2604_04919
