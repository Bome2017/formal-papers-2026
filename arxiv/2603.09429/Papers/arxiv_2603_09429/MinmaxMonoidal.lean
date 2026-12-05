module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Papers.arxiv_2603_09429.ConvexTensor
public import Papers.arxiv_2603_09429.MinmaxBifibration
public import Papers.arxiv_2603_09429.MinmaxEmbeddings

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monoidal Structure on Minmax Problems, Convex/Concave Categories, and Lifts

This module formalizes the real-valued monoidal product on $\mathsf{Minmax}$,
$\mathsf{Conv}$, $\mathsf{Conc}^{\mathrm{op}}$, and $\mathsf{ConvSp}$, its pullback to the
convex-space tensor product `ConvexTensor`, strong monoidality of the embeddings and forgetful
functor, strong monoidality of $(-)^+$ and $(-)^-$ on payoffs, and preservation of Cartesian and
coCartesian lifts from Section 4 (Definition `efr-001N` and Proposition `efr-002D`) of Eigil
Fjeldgren Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`), under standard Lean
axioms. Extended-real monoidal subcategories live in `Papers.«arxiv-2603.09429».EMinmaxMonoidal`.

## Source correspondence

* Definition `efr-001N` & Proposition `efr-002D` (`convex.tex`, lines 161–167):
  `MinmaxProblem.tensorProd`, `MinmaxProblem.convexTensorProd`, `MinmaxProblem.unitProblem`,
  `unitHomTensorFlipDualEquiv`, `nonempty_hom_unit_tensor_flipDual_iff`,
  `nonempty_hom_unit_convexTensor_flipDual_iff`, `MinmaxProblem.tensorFlipDualSwapHom`,
  `MinmaxProblem.tensorFlipDualSwapInv`, `tensorFlipDualStateEquivCostate`,
  `MinmaxProblem.tensorProd_primalVal_eq_add`, `MinmaxProblem.tensorProd_dualVal_eq_add`,
  `MinmaxObj.unitFlipDualIso`, `MinmaxObj.tensorFlipDualSelfIso`,
  `MinmaxObj.tensorFlipDualStateEquivCostate`, `MinmaxObj.reparamLeft_tensorObj`,
  `isStronglyCartesian_reparamLeftHom_tensor`, `MinmaxObj.reparamRight_tensorObj`,
  `isStronglyCocartesian_reparamRightHom_tensor`, `MinmaxObj.cocartesianForwards_tensorObj`,
  `isStronglyCocartesian_cocartesianForwardsHom_tensor`, `MinmaxObj.cartesianBackwards_tensorObj`,
  `isStronglyCartesian_cartesianBackwardsHom_tensor`, `convToMinmaxCoreMonoidal`,
  `concOpToMinmaxCoreMonoidal`, `minmaxForgetCoreMonoidal`.
-/

public section

open CategoryTheory Convexity
open scoped CategoryTheory.MonoidalCategory

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

universe u v

section MonoidalStructure

/-- Monoidal product $L \otimes L' = (X \times X', Y \times Y', (x, x', y, y') \mapsto
L(x, y) + L'(x', y'))$ of minmax problems (Definition `efr-001N`). -/
@[expose, simps]
def MinmaxProblem.tensorProd {X Y X' Y' : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    (L : MinmaxProblem X Y) (L' : MinmaxProblem X' Y') :
    MinmaxProblem (X × X') (Y × Y') where
  payoff p := L.payoff (p.1.1, p.2.1) + L'.payoff (p.1.2, p.2.2)
  convex_left yy :=
    ((L.convex_left yy.1).comp_affine Prod.isAffineMap_fst).add
      ((L'.convex_left yy.2).comp_affine Prod.isAffineMap_snd)
  concave_right xx :=
    ((L.concave_right xx.1).comp_affine Prod.isAffineMap_fst).add
      ((L'.concave_right xx.2).comp_affine Prod.isAffineMap_snd)

/-- Monoidal unit minmax problem $I = (*, *, 0)$ (Definition `efr-001N`). -/
@[expose, simps]
def MinmaxProblem.unitProblem : MinmaxProblem Unit Unit where
  payoff _ := 0
  convex_left _ := IsConvexFn.const 0
  concave_right _ := IsConcaveFn.const 0

/-- A state $I \to L$ is a primal point $x_0 \in X$ with $L(x_0, y) \le 0$ for all $y \in Y$
(Section 4, line 163). -/
theorem nonempty_hom_unit_iff {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) :
    Nonempty (MinmaxHom MinmaxProblem.unitProblem L) ↔
      ∃ x₀ : X, ∀ y : Y, L.payoff (x₀, y) ≤ 0 := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ.fwd (), fun y ↦ φ.payoff_le () y⟩
  · rintro ⟨x₀, hx₀⟩
    exact ⟨⟨ConvexSpace.AffineMap.const (R := ℝ) (X := Unit) x₀,
      ConvexSpace.AffineMap.const (R := ℝ) (X := Y) (), fun _ y ↦ hx₀ y⟩⟩

/-- Explicit equivalence between states $I \to L \otimes L^*$ and saddle-point pairs
$(x, y) \in X \times Y$ satisfying $L(x, y') \le L(x', y)$ for all $x' \in X, y' \in Y$
(`convex.tex`, lines 164–166). -/
@[expose]
noncomputable def unitHomTensorFlipDualEquiv {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) :
    MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual) ≃
      {p : X × Y // ∀ (x' : X) (y' : Y), L.payoff (p.1, y') ≤ L.payoff (x', p.2)} where
  toFun φ := ⟨φ.fwd (), fun x' y' ↦ by
    have h := φ.payoff_le () (y', x')
    rw [MinmaxProblem.tensorProd_payoff, MinmaxProblem.flipDual_payoff,
      MinmaxProblem.unitProblem_payoff] at h
    linarith⟩
  invFun p :=
    { fwd := ConvexSpace.AffineMap.const (R := ℝ) (X := Unit) p.1
      bwd := ConvexSpace.AffineMap.const (R := ℝ) (X := Y × X) ()
      payoff_le := fun _ ⟨y', x'⟩ ↦ by
        rw [MinmaxProblem.tensorProd_payoff, MinmaxProblem.flipDual_payoff,
          MinmaxProblem.unitProblem_payoff]
        simp only [ConvexSpace.AffineMap.const_apply]
        linarith [p.2 x' y'] }
  left_inv φ := MinmaxHom.ext (ConvexSpace.AffineMap.ext (funext fun () ↦ rfl))
    (ConvexSpace.AffineMap.ext (funext fun _ ↦ rfl))
  right_inv p := Subtype.ext rfl

@[simp]
lemma unitHomTensorFlipDualEquiv_apply {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y)
    (φ : MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual)) :
    (unitHomTensorFlipDualEquiv L φ).1 = φ.fwd () :=
  rfl

@[simp]
lemma unitHomTensorFlipDualEquiv_symm_fwd {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y)
    (p : {p : X × Y // ∀ (x' : X) (y' : Y), L.payoff (p.1, y') ≤ L.payoff (x', p.2)})
    (u : Unit) :
    ((unitHomTensorFlipDualEquiv L).symm p).fwd u = p.1 :=
  rfl

@[simp]
lemma unitHomTensorFlipDualEquiv_symm_bwd {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y)
    (p : {p : X × Y // ∀ (x' : X) (y' : Y), L.payoff (p.1, y') ≤ L.payoff (x', p.2)})
    (q : Y × X) :
    ((unitHomTensorFlipDualEquiv L).symm p).bwd q = () :=
  rfl

/-- A state $I \to L \otimes L^*$ is a saddle point / Nash equilibrium $(x, y) \in X \times Y$
satisfying $L(x, y') \le L(x', y)$ for all $x' \in X, y' \in Y$ (Section 4, line 165). -/
theorem nonempty_hom_unit_tensor_flipDual_iff {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    (L : MinmaxProblem X Y) :
    Nonempty (MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual)) ↔
      ∃ (x : X) (y : Y), ∀ (x' : X) (y' : Y), L.payoff (x, y') ≤ L.payoff (x', y) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨(φ.fwd ()).1, (φ.fwd ()).2, fun x' y' ↦ ?_⟩
    have h := φ.payoff_le () (y', x')
    rw [MinmaxProblem.tensorProd_payoff, MinmaxProblem.flipDual_payoff,
      MinmaxProblem.unitProblem_payoff] at h
    linarith
  · rintro ⟨x, y, hxy⟩
    refine ⟨⟨ConvexSpace.AffineMap.const (R := ℝ) (X := Unit) (x, y),
      ConvexSpace.AffineMap.const (R := ℝ) (X := Y × X) (), fun _ ⟨y', x'⟩ ↦ ?_⟩⟩
    rw [MinmaxProblem.tensorProd_payoff, MinmaxProblem.flipDual_payoff,
      MinmaxProblem.unitProblem_payoff]
    simp only [ConvexSpace.AffineMap.const_apply]
    linarith [hxy x' y']

/-- Forward swap morphism `(L ⊗ L^*)^* ⟶ L ⊗ L^*` witnessing the canonical isomorphism
`(L ⊗ L^*)^* ≅ L ⊗ L^*` (`convex.tex`, line 166). -/
@[expose] noncomputable def MinmaxProblem.tensorFlipDualSwapHom {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    MinmaxHom (L.tensorProd L.flipDual).flipDual (L.tensorProd L.flipDual) where
  fwd := { toFun := fun p ↦ (p.2, p.1) }
  bwd := { toFun := fun p ↦ (p.2, p.1) }
  payoff_le _ _ := le_of_eq (by
    simp only [MinmaxProblem.tensorProd_payoff, MinmaxProblem.flipDual_payoff,
      ConvexSpace.AffineMap.coe_mk]
    ring)

/-- Inverse swap morphism `L ⊗ L^* ⟶ (L ⊗ L^*)^*` witnessing `(L ⊗ L^*)^* ≅ L ⊗ L^*`
(`convex.tex`, line 166). -/
@[expose] noncomputable def MinmaxProblem.tensorFlipDualSwapInv {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    MinmaxHom (L.tensorProd L.flipDual) (L.tensorProd L.flipDual).flipDual where
  fwd := { toFun := fun p ↦ (p.2, p.1) }
  bwd := { toFun := fun p ↦ (p.2, p.1) }
  payoff_le _ _ := le_of_eq (by
    simp only [MinmaxProblem.tensorProd_payoff, MinmaxProblem.flipDual_payoff,
      ConvexSpace.AffineMap.coe_mk]
    ring)

@[simp]
lemma MinmaxProblem.tensorFlipDualSwapHom_comp_inv {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    MinmaxHom.comp L.tensorFlipDualSwapHom L.tensorFlipDualSwapInv =
      MinmaxHom.id (L.tensorProd L.flipDual) :=
  MinmaxHom.ext (ConvexSpace.AffineMap.ext (funext fun ⟨_, _⟩ ↦ rfl))
    (ConvexSpace.AffineMap.ext (funext fun ⟨_, _⟩ ↦ rfl))

@[simp]
lemma MinmaxProblem.tensorFlipDualSwapInv_comp_hom {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    MinmaxHom.comp L.tensorFlipDualSwapInv L.tensorFlipDualSwapHom =
      MinmaxHom.id (L.tensorProd L.flipDual).flipDual :=
  MinmaxHom.ext (ConvexSpace.AffineMap.ext (funext fun ⟨_, _⟩ ↦ rfl))
    (ConvexSpace.AffineMap.ext (funext fun ⟨_, _⟩ ↦ rfl))

/-- Canonical isomorphism morphism `I^* ⟶ I` for the unit minmax problem. -/
@[expose] def MinmaxProblem.unitFlipDualHom :
    MinmaxHom MinmaxProblem.unitProblem.flipDual MinmaxProblem.unitProblem where
  fwd := ConvexSpace.AffineMap.id Unit
  bwd := ConvexSpace.AffineMap.id Unit
  payoff_le _ _ := le_of_eq (by simp)

/-- Canonical isomorphism morphism `I ⟶ I^*` for the unit minmax problem. -/
@[expose] def MinmaxProblem.unitFlipDualInv :
    MinmaxHom MinmaxProblem.unitProblem MinmaxProblem.unitProblem.flipDual where
  fwd := ConvexSpace.AffineMap.id Unit
  bwd := ConvexSpace.AffineMap.id Unit
  payoff_le _ _ := le_of_eq (by simp)

/-- Canonical bijection between states `I ⟶ L ⊗ L^*` and costates `L ⊗ L^* ⟶ I` obtained
by duality `(-)^*` and the self-duality swap `(L ⊗ L^*)^* ≅ L ⊗ L^*` (`convex.tex`, line 166). -/
@[expose] noncomputable def tensorFlipDualStateEquivCostate {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual) ≃
      MinmaxHom (L.tensorProd L.flipDual) MinmaxProblem.unitProblem where
  toFun φ := (MinmaxProblem.unitFlipDualHom.comp φ.flipDual).comp L.tensorFlipDualSwapInv
  invFun ψ := (L.tensorFlipDualSwapHom.comp ψ.flipDual).comp MinmaxProblem.unitFlipDualInv
  left_inv _ := MinmaxHom.ext (ConvexSpace.AffineMap.ext (funext fun () ↦ rfl))
    (ConvexSpace.AffineMap.ext (funext fun _ ↦ rfl))
  right_inv _ := MinmaxHom.ext (ConvexSpace.AffineMap.ext (funext fun _ ↦ rfl))
    (ConvexSpace.AffineMap.ext (funext fun () ↦ rfl))

@[simp]
lemma tensorFlipDualStateEquivCostate_apply_bwd {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y)
    (φ : MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual)) (u : Unit) :
    (tensorFlipDualStateEquivCostate L φ).bwd u = Prod.swap (φ.fwd u) :=
  rfl

@[simp]
lemma tensorFlipDualStateEquivCostate_symm_apply_fwd {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y)
    (ψ : MinmaxHom (L.tensorProd L.flipDual) MinmaxProblem.unitProblem) (u : Unit) :
    ((tensorFlipDualStateEquivCostate L).symm ψ).fwd u = Prod.swap (ψ.bwd u) :=
  rfl

/-- Convex-tensor pullback of `L.tensorProd L'` along `ConvexTensor.toProd`, giving a minmax
problem on `ConvexTensor X X' × ConvexTensor Y Y'` (Definition `efr-001N`, `convex.tex`,
line 162). -/
@[expose]
noncomputable def MinmaxProblem.convexTensorProd {X Y X' Y' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    (L : MinmaxProblem X Y) (L' : MinmaxProblem X' Y') :
    MinmaxProblem (ConvexTensor X X') (ConvexTensor Y Y') where
  payoff p := (L.tensorProd L').payoff (ConvexTensor.toProd p.1, ConvexTensor.toProd p.2)
  convex_left yy :=
    ((L.tensorProd L').convex_left (ConvexTensor.toProd yy)).comp_affine
      ConvexTensor.toProd.isAffineMap
  concave_right xx :=
    ((L.tensorProd L').concave_right (ConvexTensor.toProd xx)).comp_affine
      ConvexTensor.toProd.isAffineMap

lemma MinmaxProblem.convexTensorProd_payoff {X Y X' Y' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    (L : MinmaxProblem X Y) (L' : MinmaxProblem X' Y')
    (p : ConvexTensor X X' × ConvexTensor Y Y') :
    (L.convexTensorProd L').payoff p =
      (L.tensorProd L').payoff (ConvexTensor.toProd p.1, ConvexTensor.toProd p.2) :=
  rfl

/-- Evaluation of `MinmaxProblem.convexTensorProd` on pure tensors (`Definition efr-001N`,
`convex.tex:162`). -/
@[simp]
lemma MinmaxProblem.convexTensorProd_pure {X Y X' Y' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    (L : MinmaxProblem X Y) (L' : MinmaxProblem X' Y')
    (x : X) (x' : X') (y : Y) (y' : Y') :
    (L.convexTensorProd L').payoff (ConvexTensor.pure x x', ConvexTensor.pure y y') =
      L.payoff (x, y) + L'.payoff (x', y') := by
  simp [MinmaxProblem.convexTensorProd_payoff]

/-- A state $I \to L \otimes_{\Delta} L^*$ on the convex-tensor pullback exists if and only if
$L$ admits a Nash equilibrium $(x, y) \in X \times Y$. -/
theorem nonempty_hom_unit_convexTensor_flipDual_iff {X Y : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    Nonempty (MinmaxHom MinmaxProblem.unitProblem (L.convexTensorProd L.flipDual)) ↔
      ∃ (x : X) (y : Y), ∀ (x' : X) (y' : Y), L.payoff (x, y') ≤ L.payoff (x', y) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨(ConvexTensor.toProd (φ.fwd ())).1, (ConvexTensor.toProd (φ.fwd ())).2, fun x' y' ↦ ?_⟩
    have h := φ.payoff_le () (ConvexTensor.pure y' x')
    rw [MinmaxProblem.convexTensorProd_payoff, MinmaxProblem.tensorProd_payoff,
      ConvexTensor.toProd_pure, MinmaxProblem.flipDual_payoff,
      MinmaxProblem.unitProblem_payoff] at h
    linarith
  · rintro ⟨x, y, hxy⟩
    refine ⟨⟨ConvexSpace.AffineMap.const (R := ℝ) (X := Unit) (ConvexTensor.pure x y),
      ConvexSpace.AffineMap.const (R := ℝ) (X := ConvexTensor Y X) (), fun _ q ↦ ?_⟩⟩
    rw [MinmaxProblem.convexTensorProd_payoff, MinmaxProblem.tensorProd_payoff,
      ConvexSpace.AffineMap.const_apply, ConvexTensor.toProd_pure, MinmaxProblem.flipDual_payoff,
      MinmaxProblem.unitProblem_payoff]
    linarith [hxy (ConvexTensor.toProd q).2 (ConvexTensor.toProd q).1]

lemma primalVal_ne_bot {A B : Type*} [ConvexSpace ℝ A] [ConvexSpace ℝ B] [Nonempty B]
    (K : MinmaxProblem A B) (a : A) : K.primalVal a ≠ ⊥ :=
  let ⟨b⟩ := ‹Nonempty B›
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun y ↦ (K.payoff (a, y) : EReal)) b))

lemma dualVal_ne_top {A B : Type*} [ConvexSpace ℝ A] [ConvexSpace ℝ B] [Nonempty A]
    (K : MinmaxProblem A B) (b : B) : K.dualVal b ≠ ⊤ :=
  let ⟨a⟩ := ‹Nonempty A›
  ne_of_lt (lt_of_le_of_lt (iInf_le (fun x ↦ (K.payoff (x, b) : EReal)) a) (EReal.coe_lt_top _))

/-- Unconditionally, $(-)^+$ is strong monoidal:
$(L \otimes L')^+(x, x') = L^+(x) + L'^+(x')$ in $\overline{\mathbb{R}}$
(Proposition `efr-002D`). -/
theorem MinmaxProblem.tensorProd_primalVal_eq_add {X Y X' Y' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    (L : MinmaxProblem X Y) (L' : MinmaxProblem X' Y') (x : X) (x' : X') :
    (L.tensorProd L').primalVal (x, x') = L.primalVal x + L'.primalVal x' := by
  by_cases hY : IsEmpty Y
  · have : IsEmpty (Y × Y') := Function.isEmpty Prod.fst
    rw [MinmaxProblem.primalVal_def, MinmaxProblem.primalVal_def,
      MinmaxProblem.primalVal_def, iSup_of_empty (ι := Y × Y'),
      iSup_of_empty (ι := Y), EReal.bot_add]
  by_cases hY' : IsEmpty Y'
  · have : IsEmpty (Y × Y') := Function.isEmpty Prod.snd
    rw [MinmaxProblem.primalVal_def, MinmaxProblem.primalVal_def,
      MinmaxProblem.primalVal_def, iSup_of_empty (ι := Y × Y'),
      iSup_of_empty (ι := Y'), EReal.add_bot]
  rw [not_isEmpty_iff] at hY hY'
  by_cases ht1 : L.primalVal x = ⊤
  · rw [ht1, EReal.top_add_of_ne_bot (primalVal_ne_bot L' x')]
    by_contra hne
    obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne)
    obtain ⟨y₀'⟩ := hY'
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp (ht1 ▸ EReal.coe_lt_top (r - L'.payoff (x', y₀')))
    have hlt : (r : EReal) < (L.tensorProd L').primalVal (x, x') := lt_of_lt_of_le
      (by exact_mod_cast (by linarith [EReal.coe_lt_coe_iff.mp hy] :
        r < L.payoff (x, y) + L'.payoff (x', y₀'))) (le_iSup _ (y, y₀'))
    exact (lt_asymm hlt hr).elim
  by_cases ht2 : L'.primalVal x' = ⊤
  · rw [ht2, EReal.add_top_of_ne_bot (primalVal_ne_bot L x)]
    by_contra hne
    obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne)
    obtain ⟨y₀⟩ := hY
    obtain ⟨y', hy'⟩ := lt_iSup_iff.mp (ht2 ▸ EReal.coe_lt_top (r - L.payoff (x, y₀)))
    have hlt : (r : EReal) < (L.tensorProd L').primalVal (x, x') := lt_of_lt_of_le
      (by exact_mod_cast (by linarith [EReal.coe_lt_coe_iff.mp hy'] :
        r < L.payoff (x, y₀) + L'.payoff (x', y'))) (le_iSup _ (y₀, y'))
    exact (lt_asymm hlt hr).elim
  lift L.primalVal x to ℝ using ⟨ht1, primalVal_ne_bot L x⟩ with s hs
  lift L'.primalVal x' to ℝ using ⟨ht2, primalVal_ne_bot L' x'⟩ with s' hs'
  refine le_antisymm (iSup_le fun ⟨y, y'⟩ ↦ ?_)
    (EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_)
  · have hy1 : (L.payoff (x, y) : EReal) ≤ (s : EReal) :=
      hs.symm ▸ le_iSup (fun z ↦ (L.payoff (x, z) : EReal)) y
    have hy2 : (L'.payoff (x', y') : EReal) ≤ (s' : EReal) :=
      hs'.symm ▸ le_iSup (fun z ↦ (L'.payoff (x', z) : EReal)) y'
    exact_mod_cast add_le_add (EReal.coe_le_coe_iff.mp hy1) (EReal.coe_le_coe_iff.mp hy2)
  · by_contra hle
    have hrs : r < s + s' := by exact_mod_cast (not_le.mp hle)
    let ε := (s + s' - r) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hrs)
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp (hs ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self s hε))
    obtain ⟨y', hy'⟩ := lt_iSup_iff.mp (hs' ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self s' hε))
    have hsum : r < L.payoff (x, y) + L'.payoff (x', y') := by
      have hy1 := EReal.coe_lt_coe_iff.mp hy
      have hy2 := EReal.coe_lt_coe_iff.mp hy'
      dsimp [ε] at hy1 hy2
      linarith
    have hlt : (r : EReal) < (L.tensorProd L').primalVal (x, x') :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hsum)
        (le_iSup (fun z : Y × Y' ↦ ((L.tensorProd L').payoff ((x, x'), z) : EReal)) (y, y'))
    exact (lt_asymm hlt hr).elim

/-- On nonempty primal spaces, $(-)^-$ is strong monoidal:
$(L \otimes L')^-(y, y') = L^-(y) + L'^-(y')$ in $\overline{\mathbb{R}}$
(Proposition `efr-002D`). -/
theorem MinmaxProblem.tensorProd_dualVal_eq_add {X Y X' Y' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ X'] [ConvexSpace ℝ Y']
    [Nonempty X] [Nonempty X']
    (L : MinmaxProblem X Y) (L' : MinmaxProblem X' Y') (y : Y) (y' : Y') :
    (L.tensorProd L').dualVal (y, y') = L.dualVal y + L'.dualVal y' := by
  have heq : (L.tensorProd L').flipDual.primalVal (y, y') =
      (L.flipDual.tensorProd L'.flipDual).primalVal (y, y') := by
    rw [MinmaxProblem.primalVal_def, MinmaxProblem.primalVal_def]
    simp only [MinmaxProblem.flipDual_payoff, MinmaxProblem.tensorProd_payoff]
    congr 1; ext ⟨x, x'⟩; congr 2; ring
  rw [(L.tensorProd L').dualVal_eq_neg_flipDual_primalVal (y, y'), heq,
    MinmaxProblem.tensorProd_primalVal_eq_add, L.flipDual_primalVal, L'.flipDual_primalVal]
  rcases eq_or_ne (L.dualVal y) ⊥ with h1 | h1
  · rw [h1, EReal.bot_add, EReal.neg_bot, EReal.top_add_of_ne_bot (by simp [dualVal_ne_top L' y']),
      EReal.neg_top]
  rcases eq_or_ne (L'.dualVal y') ⊥ with h2 | h2
  · rw [h2, EReal.add_bot, EReal.neg_bot, EReal.add_top_of_ne_bot (by simp [dualVal_ne_top L y]),
      EReal.neg_top]
  lift L.dualVal y to ℝ using ⟨dualVal_ne_top L y, h1⟩ with s
  lift L'.dualVal y' to ℝ using ⟨dualVal_ne_top L' y', h2⟩ with s'
  norm_cast; ring

/-- Product of bundled affine maps between convex spaces. -/
@[expose] def affineProdMap {A B C D : Type*} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    [ConvexSpace ℝ C] [ConvexSpace ℝ D]
    (f : ConvexSpace.AffineMap ℝ A B) (g : ConvexSpace.AffineMap ℝ C D) :
    ConvexSpace.AffineMap ℝ (A × C) (B × D) where
  toFun p := (f p.1, g p.2)

/-- Monoidal product of objects in `MinmaxObj` (Definition `efr-001N`). -/
@[expose] noncomputable def MinmaxObj.tensorObj (M N : MinmaxObj) : MinmaxObj where
  primal := M.primal × N.primal
  dual := M.dual × N.dual
  instPrimal := inferInstance
  instDual := inferInstance
  problem := M.problem.tensorProd N.problem

/-- Monoidal unit in `MinmaxObj.{u, v}` (Definition `efr-001N`). -/
@[expose] def MinmaxObj.unit : MinmaxObj.{u, v} where
  primal := PUnit.{u + 1}
  dual := PUnit.{v + 1}
  instPrimal := instConvexSpacePUnit
  instDual := instConvexSpacePUnit
  problem := ⟨fun _ ↦ 0, fun _ ↦ IsConvexFn.const 0, fun _ ↦ IsConcaveFn.const 0⟩

/-- Monoidal product of morphisms in `MinmaxObj` (Definition `efr-001N`). -/
@[expose] def MinmaxObj.tensorHom {M₁ N₁ M₂ N₂ : MinmaxObj} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    M₁.tensorObj N₁ ⟶ M₂.tensorObj N₂ where
  fwd := affineProdMap f.fwd g.fwd
  bwd := affineProdMap f.bwd g.bwd
  payoff_le p q := add_le_add (f.payoff_le p.1 q.1) (g.payoff_le p.2 q.2)

lemma minmaxObj_eq_of_fun {M N : MinmaxObj.{u, v}} {f g : M ⟶ N}
    (hf : (f.fwd : M.primal → N.primal) = g.fwd)
    (hb : (f.bwd : N.dual → M.dual) = g.bwd) : f = g :=
  MinmaxHom.ext (ConvexSpace.AffineMap.ext hf) (ConvexSpace.AffineMap.ext hb)

/-- Scoped `MonoidalCategoryStruct` instance on `MinmaxObj`. -/
noncomputable scoped instance instMonoidalCategoryStructMinmaxObj :
    MonoidalCategoryStruct (MinmaxObj.{u, v}) where
  tensorObj := MinmaxObj.tensorObj
  whiskerLeft M _ _ g := MinmaxObj.tensorHom (𝟙 M) g
  whiskerRight f N := MinmaxObj.tensorHom f (𝟙 N)
  tensorHom := MinmaxObj.tensorHom
  tensorUnit := MinmaxObj.unit.{u, v}
  associator _ _ _ :=
    { hom := ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) },
        { toFun := fun p ↦ ((p.1, p.2.1), p.2.2) }, fun _ _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) },
        { toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) }, fun _ _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := minmaxObj_eq_of_fun rfl rfl, inv_hom_id := minmaxObj_eq_of_fun rfl rfl }
  leftUnitor _ :=
    { hom := ⟨{ toFun := Prod.snd }, { toFun := fun y ↦ (PUnit.unit, y) },
        fun _ _ ↦ le_of_eq (zero_add _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (PUnit.unit, x) }, { toFun := Prod.snd },
        fun _ _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := minmaxObj_eq_of_fun rfl rfl, inv_hom_id := minmaxObj_eq_of_fun rfl rfl }
  rightUnitor _ :=
    { hom := ⟨{ toFun := Prod.fst }, { toFun := fun y ↦ (y, PUnit.unit) },
        fun _ _ ↦ le_of_eq (add_zero _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (x, PUnit.unit) }, { toFun := Prod.fst },
        fun _ _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := minmaxObj_eq_of_fun rfl rfl, inv_hom_id := minmaxObj_eq_of_fun rfl rfl }

/-- Scoped `MonoidalCategory` instance on `MinmaxObj` (Proposition `efr-002D`). -/
noncomputable scoped instance instMonoidalCategoryMinmaxObj :
    MonoidalCategory (MinmaxObj.{u, v}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ minmaxObj_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ minmaxObj_eq_of_fun rfl rfl) (fun _ _ ↦ minmaxObj_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ minmaxObj_eq_of_fun rfl rfl) (fun _ _ _ ↦ minmaxObj_eq_of_fun rfl rfl)
      (fun _ ↦ minmaxObj_eq_of_fun rfl rfl) (fun _ ↦ minmaxObj_eq_of_fun rfl rfl)
    (fun _ _ _ _ ↦ minmaxObj_eq_of_fun rfl rfl) (fun _ _ ↦ minmaxObj_eq_of_fun rfl rfl)

/-- Self-duality isomorphism `(𝟙_ MinmaxObj).flipDual ≅ 𝟙_ MinmaxObj` for the monoidal unit
(`convex.tex`, line 166). -/
@[expose] def MinmaxObj.unitFlipDualIso :
    (MinmaxObj.unit.{u, v}).flipDual ≅ MinmaxObj.unit.{v, u} where
  hom :=
    { fwd := ConvexSpace.AffineMap.id PUnit.{v + 1}
      bwd := ConvexSpace.AffineMap.id PUnit.{u + 1}
      payoff_le _ _ := by change (0 : ℝ) ≤ -(0 : ℝ); norm_num }
  inv :=
    { fwd := ConvexSpace.AffineMap.id PUnit.{v + 1}
      bwd := ConvexSpace.AffineMap.id PUnit.{u + 1}
      payoff_le _ _ := by change -(0 : ℝ) ≤ (0 : ℝ); norm_num }
  hom_inv_id := minmaxObj_eq_of_fun rfl rfl
  inv_hom_id := minmaxObj_eq_of_fun rfl rfl

/-- Canonical self-duality isomorphism `(M ⊗ M.flipDual).flipDual ≅ M ⊗ M.flipDual` given by
swapping factors (`convex.tex`, line 166). -/
@[expose] noncomputable def MinmaxObj.tensorFlipDualSelfIso (M : MinmaxObj.{u, u}) :
    (M ⊗ M.flipDual).flipDual ≅ M ⊗ M.flipDual where
  hom := M.problem.tensorFlipDualSwapHom
  inv := M.problem.tensorFlipDualSwapInv
  hom_inv_id := minmaxObj_eq_of_fun (funext fun ⟨_, _⟩ ↦ rfl) (funext fun ⟨_, _⟩ ↦ rfl)
  inv_hom_id := minmaxObj_eq_of_fun (funext fun ⟨_, _⟩ ↦ rfl) (funext fun ⟨_, _⟩ ↦ rfl)

/-- Canonical bijection between states `𝟙_ MinmaxObj ⟶ M ⊗ M.flipDual` and costates
`M ⊗ M.flipDual ⟶ 𝟙_ MinmaxObj`, obtained by duality `(-)^*` and
`MinmaxObj.tensorFlipDualSelfIso` (`convex.tex`, line 166). -/
@[expose] noncomputable def MinmaxObj.tensorFlipDualStateEquivCostate (M : MinmaxObj.{u, u}) :
    (𝟙_ (MinmaxObj.{u, u}) ⟶ M ⊗ M.flipDual) ≃ (M ⊗ M.flipDual ⟶ 𝟙_ (MinmaxObj.{u, u})) where
  toFun φ := M.tensorFlipDualSelfIso.inv ≫ φ.flipDual ≫ MinmaxObj.unitFlipDualIso.hom
  invFun ψ := MinmaxObj.unitFlipDualIso.inv ≫ ψ.flipDual ≫ M.tensorFlipDualSelfIso.hom
  left_inv _ := minmaxObj_eq_of_fun (funext fun _ ↦ Prod.ext rfl rfl) (funext fun _ ↦ rfl)
  right_inv _ := minmaxObj_eq_of_fun (funext fun _ ↦ rfl) (funext fun _ ↦ Prod.ext rfl rfl)

@[simp]
lemma MinmaxObj.tensorFlipDualStateEquivCostate_apply_bwd (M : MinmaxObj.{u, u})
    (φ : 𝟙_ (MinmaxObj.{u, u}) ⟶ M ⊗ M.flipDual) (u : PUnit.{u + 1}) :
    (M.tensorFlipDualStateEquivCostate φ).bwd u = Prod.swap (φ.fwd u) :=
  rfl

@[simp]
lemma MinmaxObj.tensorFlipDualStateEquivCostate_symm_apply_fwd (M : MinmaxObj.{u, u})
    (ψ : M ⊗ M.flipDual ⟶ 𝟙_ (MinmaxObj.{u, u})) (u : PUnit.{u + 1}) :
    ((M.tensorFlipDualStateEquivCostate).symm ψ).fwd u = Prod.swap (ψ.bwd u) :=
  rfl

/-- Monoidal product in `ConvObj` (Proposition `efr-002D`). -/
@[expose] noncomputable def ConvObj.tensorObj (X Y : ConvObj.{u}) : ConvObj.{u} :=
  ⟨X.carrier × Y.carrier, inferInstance, fun p ↦ X.fn p.1 + Y.fn p.2,
    (X.convex_fn.comp_affine Prod.isAffineMap_fst).add
      (Y.convex_fn.comp_affine Prod.isAffineMap_snd)⟩

/-- Monoidal unit in `ConvObj.{u}` (Proposition `efr-002D`). -/
@[expose] def ConvObj.unit : ConvObj.{u} :=
  ⟨PUnit.{u + 1}, instConvexSpacePUnit, fun _ ↦ 0, IsConvexFn.const 0⟩

/-- Monoidal product of morphisms in `ConvObj` (Proposition `efr-002D`). -/
@[expose] def ConvObj.tensorHom {X₁ Y₁ X₂ Y₂ : ConvObj.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    X₁.tensorObj X₂ ⟶ Y₁.tensorObj Y₂ :=
  ⟨affineProdMap f.1 g.1, fun p ↦ add_le_add (f.2 p.1) (g.2 p.2)⟩

lemma convObj_eq_of_fun {X Y : ConvObj.{u}} {f g : X ⟶ Y}
    (h : (f.1 : X.carrier → Y.carrier) = g.1) : f = g :=
  Subtype.ext (ConvexSpace.AffineMap.ext h)

/-- Scoped `MonoidalCategoryStruct` instance on `ConvObj`. -/
noncomputable scoped instance instMonoidalCategoryStructConvObj :
    MonoidalCategoryStruct (ConvObj.{u}) where
  tensorObj := ConvObj.tensorObj
  whiskerLeft X _ _ g := ConvObj.tensorHom (𝟙 X) g
  whiskerRight f Y := ConvObj.tensorHom f (𝟙 Y)
  tensorHom := ConvObj.tensorHom
  tensorUnit := ConvObj.unit.{u}
  associator _ _ _ :=
    { hom := ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) }, fun _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) }, fun _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := convObj_eq_of_fun rfl, inv_hom_id := convObj_eq_of_fun rfl }
  leftUnitor _ :=
    { hom := ⟨{ toFun := Prod.snd }, fun _ ↦ le_of_eq (zero_add _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (PUnit.unit, x) }, fun _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := convObj_eq_of_fun rfl, inv_hom_id := convObj_eq_of_fun rfl }
  rightUnitor _ :=
    { hom := ⟨{ toFun := Prod.fst }, fun _ ↦ le_of_eq (add_zero _).symm⟩
      inv := ⟨{ toFun := fun x ↦ (x, PUnit.unit) }, fun _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := convObj_eq_of_fun rfl, inv_hom_id := convObj_eq_of_fun rfl }

/-- Scoped `MonoidalCategory` instance on `ConvObj` (Proposition `efr-002D`). -/
noncomputable scoped instance instMonoidalCategoryConvObj : MonoidalCategory (ConvObj.{u}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ convObj_eq_of_fun rfl)
    (fun _ _ _ _ ↦ convObj_eq_of_fun rfl) (fun _ _ ↦ convObj_eq_of_fun rfl)
    (fun _ _ _ _ ↦ convObj_eq_of_fun rfl) (fun _ _ _ ↦ convObj_eq_of_fun rfl)
      (fun _ ↦ convObj_eq_of_fun rfl) (fun _ ↦ convObj_eq_of_fun rfl)
    (fun _ _ _ _ ↦ convObj_eq_of_fun rfl) (fun _ _ ↦ convObj_eq_of_fun rfl)

/-- Monoidal product in `ConcObj` (Proposition `efr-002D`). -/
@[expose] noncomputable def ConcObj.tensorObj (X Y : ConcObj.{u}) : ConcObj.{u} :=
  ⟨X.carrier × Y.carrier, inferInstance, fun p ↦ X.fn p.1 + Y.fn p.2,
    (X.concave_fn.comp_affine Prod.isAffineMap_fst).add
      (Y.concave_fn.comp_affine Prod.isAffineMap_snd)⟩

/-- Monoidal unit in `ConcObj.{u}` (Proposition `efr-002D`). -/
@[expose] def ConcObj.unit : ConcObj.{u} :=
  ⟨PUnit.{u + 1}, instConvexSpacePUnit, fun _ ↦ 0, IsConcaveFn.const 0⟩

lemma concOp_eq_of_fun {X Y : ConcObj.{u}ᵒᵖ} {f g : X ⟶ Y}
    (h : (f.unop.1 : Y.unop.carrier → X.unop.carrier) = g.unop.1) : f = g :=
  Quiver.Hom.unop_inj (Subtype.ext (ConvexSpace.AffineMap.ext h))

/-- Scoped `MonoidalCategoryStruct` instance on `ConcObjᵒᵖ`. -/
noncomputable scoped instance instMonoidalCategoryStructConcObjOp :
    MonoidalCategoryStruct (ConcObj.{u}ᵒᵖ) where
  tensorObj X Y := Opposite.op (X.unop.tensorObj Y.unop)
  whiskerLeft X _ _ g := Opposite.op ⟨affineProdMap (ConvexSpace.AffineMap.id _) g.unop.1,
    fun p ↦ add_le_add le_rfl (g.unop.2 p.2)⟩
  whiskerRight f Y := Opposite.op ⟨affineProdMap f.unop.1 (ConvexSpace.AffineMap.id _),
    fun p ↦ add_le_add (f.unop.2 p.1) le_rfl⟩
  tensorHom f g := Opposite.op ⟨affineProdMap f.unop.1 g.unop.1,
    fun p ↦ add_le_add (f.unop.2 p.1) (g.unop.2 p.2)⟩
  tensorUnit := Opposite.op ConcObj.unit.{u}
  associator _ _ _ :=
    { hom := Opposite.op ⟨{ toFun := fun p ↦ ((p.1, p.2.1), p.2.2) },
        fun _ ↦ le_of_eq (add_assoc _ _ _).symm⟩
      inv := Opposite.op ⟨{ toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) },
        fun _ ↦ le_of_eq (add_assoc _ _ _)⟩
      hom_inv_id := concOp_eq_of_fun rfl, inv_hom_id := concOp_eq_of_fun rfl }
  leftUnitor _ :=
    { hom := Opposite.op ⟨{ toFun := fun x ↦ (PUnit.unit, x) }, fun _ ↦ le_of_eq (zero_add _).symm⟩
      inv := Opposite.op ⟨{ toFun := Prod.snd }, fun _ ↦ le_of_eq (zero_add _)⟩
      hom_inv_id := concOp_eq_of_fun rfl, inv_hom_id := concOp_eq_of_fun rfl }
  rightUnitor _ :=
    { hom := Opposite.op ⟨{ toFun := fun x ↦ (x, PUnit.unit) }, fun _ ↦ le_of_eq (add_zero _).symm⟩
      inv := Opposite.op ⟨{ toFun := Prod.fst }, fun _ ↦ le_of_eq (add_zero _)⟩
      hom_inv_id := concOp_eq_of_fun rfl, inv_hom_id := concOp_eq_of_fun rfl }

/-- Scoped `MonoidalCategory` instance on `ConcObjᵒᵖ` (Proposition `efr-002D`). -/
noncomputable scoped instance instMonoidalCategoryConcObjOp :
    MonoidalCategory (ConcObj.{u}ᵒᵖ) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ concOp_eq_of_fun rfl) (fun _ _ _ _ ↦ concOp_eq_of_fun rfl)
    (fun _ _ ↦ concOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ concOp_eq_of_fun rfl) (fun _ _ _ ↦ concOp_eq_of_fun rfl)
      (fun _ ↦ concOp_eq_of_fun rfl) (fun _ ↦ concOp_eq_of_fun rfl)
    (fun _ _ _ _ ↦ concOp_eq_of_fun rfl) (fun _ _ ↦ concOp_eq_of_fun rfl)

/-- Left reparametrization commutes with tensor products of minmax problems
(Proposition `efr-002D`). -/
theorem MinmaxProblem.reparamLeft_tensorProd {X Y A X' Y' A' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ A]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y'] [ConvexSpace ℝ A']
    (φ : ConvexSpace.AffineMap ℝ X Y) (ψ : ConvexSpace.AffineMap ℝ X' Y')
    (L' : MinmaxProblem Y A) (K' : MinmaxProblem Y' A') :
    (L'.reparamLeft φ).tensorProd (K'.reparamLeft ψ) =
      (L'.tensorProd K').reparamLeft (affineProdMap φ ψ) := by
  ext ⟨⟨x, x'⟩, ⟨a, a'⟩⟩; rfl

/-- Right reparametrization commutes with tensor products of minmax problems
(Proposition `efr-002D`). -/
theorem MinmaxProblem.reparamRight_tensorProd {X A B X' A' B' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ A'] [ConvexSpace ℝ B']
    (φ : ConvexSpace.AffineMap ℝ B A) (ψ : ConvexSpace.AffineMap ℝ B' A')
    (L : MinmaxProblem X A) (K : MinmaxProblem X' A') :
    (L.reparamRight φ).tensorProd (K.reparamRight ψ) =
      (L.tensorProd K).reparamRight (affineProdMap φ ψ) := by
  ext ⟨⟨x, x'⟩, ⟨b, b'⟩⟩; rfl

/-- Bundled Cartesian lifts preserve tensor products (monoidal fibration;
Proposition `efr-002D`). -/
theorem MinmaxObj.reparamLeft_tensorObj (X X' : ConvexSpaceObj.{u}) (M M' : MinmaxObj.{u, v})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) (φ' : X' ⟶ ⟨M'.primal, M'.instPrimal⟩) :
    (MinmaxObj.reparamLeft X M φ).tensorObj (MinmaxObj.reparamLeft X' M' φ') =
      MinmaxObj.reparamLeft ⟨X.carrier × X'.carrier, inferInstance⟩ (M.tensorObj M')
        (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ')) := by
  dsimp [MinmaxObj.tensorObj, MinmaxProblem.tensorProd, affineProdMap]
  congr 1

/-- Tensor product of canonical Cartesian lifts is strongly Cartesian (Proposition `efr-002D`). -/
theorem isStronglyCartesian_reparamLeftHom_tensor
    (X X' : ConvexSpaceObj.{u}) (M M' : MinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) (φ' : X' ⟶ ⟨M'.primal, M'.instPrimal⟩) :
    minmaxForget.IsStronglyCartesian
      (R := (⟨X.carrier × X'.carrier, inferInstance⟩,
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      ((affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ') :
          (⟨X.carrier × X'.carrier, inferInstance⟩ : ConvexSpaceObj.{u}) ⟶
            ⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩),
        𝟙 (Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ :
          ConvexSpaceObj.{u})))
      (MinmaxObj.tensorHom (MinmaxObj.reparamLeftHom X M φ)
        (MinmaxObj.reparamLeftHom X' M' φ')) :=
  isStronglyCartesian_reparamLeftHom ⟨X.carrier × X'.carrier, inferInstance⟩ (M.tensorObj M')
    (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ'))

/-- Bundled coCartesian lifts preserve tensor products (monoidal opfibration;
Proposition `efr-002D`). -/
theorem MinmaxObj.reparamRight_tensorObj (M M' : MinmaxObj.{u, v}) (B B' : ConvexSpaceObj.{v})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) (φ' : B' ⟶ ⟨M'.dual, M'.instDual⟩) :
    (MinmaxObj.reparamRight M B φ).tensorObj (MinmaxObj.reparamRight M' B' φ') =
      MinmaxObj.reparamRight (M.tensorObj M') ⟨B.carrier × B'.carrier, inferInstance⟩
        (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ')) := by
  dsimp [MinmaxObj.tensorObj, MinmaxProblem.tensorProd, affineProdMap]
  congr 1

/-- Tensor product of canonical coCartesian lifts is strongly coCartesian
(Proposition `efr-002D`). -/
theorem isStronglyCocartesian_reparamRightHom_tensor
    (M M' : MinmaxObj.{u, u}) (B B' : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) (φ' : B' ⟶ ⟨M'.dual, M'.instDual⟩) :
    minmaxForget.IsStronglyCocartesian
      (R := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (⟨B.carrier × B'.carrier, inferInstance⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩ : ConvexSpaceObj.{u}),
        Opposite.op (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ') :
          (⟨B.carrier × B'.carrier, inferInstance⟩ : ConvexSpaceObj.{u}) ⟶
            ⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩))
      (MinmaxObj.tensorHom (MinmaxObj.reparamRightHom M B φ)
        (MinmaxObj.reparamRightHom M' B' φ')) :=
  isStronglyCocartesian_reparamRightHom (M.tensorObj M')
    ⟨B.carrier × B'.carrier, inferInstance⟩
    (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ'))

/-- Monoidal product in `ConvexSpaceObj`. -/
@[expose] noncomputable def ConvexSpaceObj.tensorObj
    (X Y : ConvexSpaceObj.{u}) : ConvexSpaceObj.{u} :=
  ⟨X.carrier × Y.carrier, inferInstance⟩

/-- Monoidal unit in `ConvexSpaceObj.{u}`. -/
@[expose] def ConvexSpaceObj.unit : ConvexSpaceObj.{u} :=
  ⟨PUnit.{u + 1}, instConvexSpacePUnit⟩

/-- Scoped `MonoidalCategoryStruct` instance on `ConvexSpaceObj`. -/
noncomputable scoped instance instMonoidalCategoryStructConvexSpaceObj :
    MonoidalCategoryStruct (ConvexSpaceObj.{u}) where
  tensorObj := ConvexSpaceObj.tensorObj
  whiskerLeft X _ _ g := affineProdMap (ConvexSpace.AffineMap.id X.carrier) g
  whiskerRight f Y := affineProdMap f (ConvexSpace.AffineMap.id Y.carrier)
  tensorHom f g := affineProdMap f g
  tensorUnit := ConvexSpaceObj.unit.{u}
  associator _ _ _ :=
    { hom := { toFun := fun p ↦ (p.1.1, (p.1.2, p.2)) }
      inv := { toFun := fun p ↦ ((p.1, p.2.1), p.2.2) }
      hom_inv_id := ConvexSpace.AffineMap.ext rfl, inv_hom_id := ConvexSpace.AffineMap.ext rfl }
  leftUnitor _ :=
    { hom := { toFun := Prod.snd }, inv := { toFun := fun x ↦ (PUnit.unit, x) }
      hom_inv_id := ConvexSpace.AffineMap.ext rfl, inv_hom_id := ConvexSpace.AffineMap.ext rfl }
  rightUnitor _ :=
    { hom := { toFun := Prod.fst }, inv := { toFun := fun x ↦ (x, PUnit.unit) }
      hom_inv_id := ConvexSpace.AffineMap.ext rfl, inv_hom_id := ConvexSpace.AffineMap.ext rfl }

/-- Scoped `MonoidalCategory` instance on `ConvexSpaceObj`. -/
noncomputable scoped instance instMonoidalCategoryConvexSpaceObj :
    MonoidalCategory (ConvexSpaceObj.{u}) :=
  MonoidalCategory.ofTensorHom (fun _ _ ↦ ConvexSpace.AffineMap.ext rfl)
    (fun _ _ _ _ ↦ ConvexSpace.AffineMap.ext rfl) (fun _ _ ↦ ConvexSpace.AffineMap.ext rfl)
    (fun _ _ _ _ ↦ ConvexSpace.AffineMap.ext rfl) (fun _ _ _ ↦ ConvexSpace.AffineMap.ext rfl)
      (fun _ ↦ ConvexSpace.AffineMap.ext rfl) (fun _ ↦ ConvexSpace.AffineMap.ext rfl)
    (fun _ _ _ _ ↦ ConvexSpace.AffineMap.ext rfl) (fun _ _ ↦ ConvexSpace.AffineMap.ext rfl)

private lemma real_sInf_add_set {S T : Set ℝ} (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hSbdd : BddBelow S) (hTbdd : BddBelow T) :
    sInf {r : ℝ | ∃ a ∈ S, ∃ b ∈ T, a + b = r} = sInf S + sInf T := by
  let U : Set ℝ := {r : ℝ | ∃ a ∈ S, ∃ b ∈ T, a + b = r}
  have hUne : U.Nonempty :=
    let ⟨a₀, ha₀⟩ := hSne; let ⟨b₀, hb₀⟩ := hTne; ⟨a₀ + b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hUbdd : BddBelow U := by
    obtain ⟨m, hm⟩ := hSbdd; obtain ⟨n, hn⟩ := hTbdd
    exact ⟨m + n, fun r ⟨a, ha, b, hb, hr⟩ ↦ hr ▸ add_le_add (hm ha) (hn hb)⟩
  refine le_antisymm ?_ (le_csInf hUne fun r ⟨a, ha, b, hb, hr⟩ ↦
    hr ▸ add_le_add (csInf_le hSbdd ha) (csInf_le hTbdd hb))
  have h1 : ∀ b ∈ T, sInf U - sInf S ≤ b := fun b hb ↦ by
    have h2 : sInf U - b ≤ sInf S := le_csInf hSne fun a ha ↦ by
      have hle : sInf U ≤ a + b := csInf_le hUbdd ⟨a, ha, b, hb, rfl⟩
      linarith
    linarith
  have h3 : sInf U - sInf S ≤ sInf T := le_csInf hTne h1
  linarith

private lemma real_sSup_add_set {S T : Set ℝ} (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hSbdd : BddAbove S) (hTbdd : BddAbove T) :
    sSup {r : ℝ | ∃ a ∈ S, ∃ b ∈ T, a + b = r} = sSup S + sSup T := by
  let U : Set ℝ := {r : ℝ | ∃ a ∈ S, ∃ b ∈ T, a + b = r}
  have hUne : U.Nonempty :=
    let ⟨a₀, ha₀⟩ := hSne; let ⟨b₀, hb₀⟩ := hTne; ⟨a₀ + b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hUbdd : BddAbove U := by
    obtain ⟨m, hm⟩ := hSbdd; obtain ⟨n, hn⟩ := hTbdd
    exact ⟨m + n, fun r ⟨a, ha, b, hb, hr⟩ ↦ hr ▸ add_le_add (hm ha) (hn hb)⟩
  refine le_antisymm (csSup_le hUne fun r ⟨a, ha, b, hb, hr⟩ ↦
    hr ▸ add_le_add (le_csSup hSbdd ha) (le_csSup hTbdd hb)) ?_
  have h1 : ∀ b ∈ T, b ≤ sSup U - sSup S := fun b hb ↦ by
    have h2 : sSup S ≤ sSup U - b := csSup_le hSne fun a ha ↦ by
      have hle : a + b ≤ sSup U := le_csSup hUbdd ⟨a, ha, b, hb, rfl⟩
      linarith
    linarith
  have h3 : sSup T ≤ sSup U - sSup S := csSup_le hTne h1
  linarith

/-- The Cartesian product of two surjective affine maps is surjective. -/
lemma affineProdMap_surjective {A B C D : Type*} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    [ConvexSpace ℝ C] [ConvexSpace ℝ D]
    {f : ConvexSpace.AffineMap ℝ A B} {g : ConvexSpace.AffineMap ℝ C D}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (affineProdMap f g) := fun ⟨b, d⟩ ↦
  let ⟨a, ha⟩ := hf b; let ⟨c, hc⟩ := hg d; ⟨(a, c), Prod.ext ha hc⟩

/-- Fiberwise lower boundedness for `cocartesianForwards` is preserved under
`MinmaxObj.tensorObj`. -/
lemma cocartesianForwards_tensorObj_bddBelow (M M' : MinmaxObj.{u, v})
    (Y Y' : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) (φ' : ⟨M'.primal, M'.instPrimal⟩ ⟶ Y')
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r})
    (hbdd' : ∀ (y' : Y'.carrier) (a' : M'.dual),
      BddBelow {r : ℝ | ∃ x' : M'.primal, ConvexSpaceObj.toAffineMap φ' x' = y' ∧
        M'.problem.payoff (x', a') = r}) :
    ∀ (yy : (Y.tensorObj Y').carrier) (aa : (M.tensorObj M').dual),
      BddBelow {r : ℝ | ∃ xx : (M.tensorObj M').primal,
        ConvexSpaceObj.toAffineMap
          (A := ⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩)
          (B := Y.tensorObj Y')
          (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ')) xx =
          yy ∧
        (M.tensorObj M').problem.payoff (xx, aa) = r} := by
  rintro ⟨y, y'⟩ ⟨a, a'⟩
  obtain ⟨m, hm⟩ := hbdd y a
  obtain ⟨m', hm'⟩ := hbdd' y' a'
  refine ⟨m + m', ?_⟩
  rintro r ⟨⟨x, x'⟩, hxy, rfl⟩
  exact add_le_add (hm ⟨x, congrArg Prod.fst hxy, rfl⟩) (hm' ⟨x', congrArg Prod.snd hxy, rfl⟩)

/-- Fiberwise upper boundedness for `cartesianBackwards` is preserved under
`MinmaxObj.tensorObj`. -/
lemma cartesianBackwards_tensorObj_bddAbove (A A' : ConvexSpaceObj.{v}) (M M' : MinmaxObj.{u, v})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A) (φ' : ⟨M'.dual, M'.instDual⟩ ⟶ A')
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r})
    (hbdd' : ∀ (x' : M'.primal) (a' : A'.carrier),
      BddAbove {r : ℝ | ∃ b' : M'.dual, ConvexSpaceObj.toAffineMap φ' b' = a' ∧
        M'.problem.payoff (x', b') = r}) :
    ∀ (xx : (M.tensorObj M').primal) (aa : (A.tensorObj A').carrier),
      BddAbove {r : ℝ | ∃ bb : (M.tensorObj M').dual,
        ConvexSpaceObj.toAffineMap
          (A := ⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩)
          (B := A.tensorObj A')
          (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ')) bb =
          aa ∧
        (M.tensorObj M').problem.payoff (xx, bb) = r} := by
  rintro ⟨x, x'⟩ ⟨a, a'⟩
  obtain ⟨m, hm⟩ := hbdd x a
  obtain ⟨m', hm'⟩ := hbdd' x' a'
  refine ⟨m + m', ?_⟩
  rintro r ⟨⟨b, b'⟩, hba, rfl⟩
  exact add_le_add (hm ⟨b, congrArg Prod.fst hba, rfl⟩) (hm' ⟨b', congrArg Prod.snd hba, rfl⟩)

/-- CoCartesian forwards (`inf`) lifts of `MinmaxProblem`s commute with tensor products
(Proposition `efr-002D`). -/
theorem MinmaxProblem.cocartesianForwards_tensorProd {X Y A X' Y' A' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ A]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ Y'] [ConvexSpace ℝ A']
    (φ : ConvexSpace.AffineMap ℝ X Y) (φ' : ConvexSpace.AffineMap ℝ X' Y')
    (hsurj : Function.Surjective φ) (hsurj' : Function.Surjective φ')
    (L : MinmaxProblem X A) (L' : MinmaxProblem X' A')
    (hbdd : ∀ (y : Y) (a : A), BddBelow {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r})
    (hbdd' : ∀ (y' : Y') (a' : A'),
      BddBelow {r : ℝ | ∃ x' : X', φ' x' = y' ∧ L'.payoff (x', a') = r})
    (hsurj_prod : Function.Surjective (affineProdMap φ φ'))
    (hbdd_prod : ∀ (yy : Y × Y') (aa : A × A'),
      BddBelow {r : ℝ | ∃ xx : X × X', affineProdMap φ φ' xx = yy ∧
        (L.tensorProd L').payoff (xx, aa) = r}) :
    (MinmaxProblem.cocartesianForwards φ hsurj L hbdd).tensorProd
        (MinmaxProblem.cocartesianForwards φ' hsurj' L' hbdd') =
      MinmaxProblem.cocartesianForwards (affineProdMap φ φ') hsurj_prod
        (L.tensorProd L') hbdd_prod := by
  ext ⟨⟨y, y'⟩, ⟨a, a'⟩⟩
  simp only [MinmaxProblem.tensorProd_payoff, MinmaxProblem.cocartesianForwards_payoff]
  let S : Set ℝ := {r : ℝ | ∃ x : X, φ x = y ∧ L.payoff (x, a) = r}
  let T : Set ℝ := {r : ℝ | ∃ x' : X', φ' x' = y' ∧ L'.payoff (x', a') = r}
  have hSne : S.Nonempty := let ⟨x₀, hx₀⟩ := hsurj y; ⟨L.payoff (x₀, a), x₀, hx₀, rfl⟩
  have hTne : T.Nonempty := let ⟨x₀', hx₀'⟩ := hsurj' y'; ⟨L'.payoff (x₀', a'), x₀', hx₀', rfl⟩
  have hU : {r : ℝ | ∃ xx : X × X', affineProdMap φ φ' xx = (y, y') ∧
      L.payoff (xx.1, a) + L'.payoff (xx.2, a') = r} =
      {r : ℝ | ∃ u ∈ S, ∃ v ∈ T, u + v = r} := by
    ext r
    constructor
    · rintro ⟨⟨x, x'⟩, hxy, rfl⟩
      exact ⟨L.payoff (x, a), ⟨x, congrArg Prod.fst hxy, rfl⟩,
        L'.payoff (x', a'), ⟨x', congrArg Prod.snd hxy, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨x, hx, rfl⟩, v, ⟨x', hx', rfl⟩, rfl⟩
      exact ⟨(x, x'), Prod.ext hx hx', rfl⟩
  exact (real_sInf_add_set hSne hTne (hbdd y a) (hbdd' y' a')).symm.trans (congrArg sInf hU.symm)

/-- Cartesian backwards (`sup`) lifts of `MinmaxProblem`s commute with tensor products
(Proposition `efr-002D`). -/
theorem MinmaxProblem.cartesianBackwards_tensorProd {X A B X' A' B' : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    [ConvexSpace ℝ X'] [ConvexSpace ℝ A'] [ConvexSpace ℝ B']
    (φ : ConvexSpace.AffineMap ℝ B A) (φ' : ConvexSpace.AffineMap ℝ B' A')
    (hsurj : Function.Surjective φ) (hsurj' : Function.Surjective φ')
    (L : MinmaxProblem X B) (L' : MinmaxProblem X' B')
    (hbdd : ∀ (x : X) (a : A), BddAbove {r : ℝ | ∃ b : B, φ b = a ∧ L.payoff (x, b) = r})
    (hbdd' : ∀ (x' : X') (a' : A'),
      BddAbove {r : ℝ | ∃ b' : B', φ' b' = a' ∧ L'.payoff (x', b') = r})
    (hsurj_prod : Function.Surjective (affineProdMap φ φ'))
    (hbdd_prod : ∀ (xx : X × X') (aa : A × A'),
      BddAbove {r : ℝ | ∃ bb : B × B', affineProdMap φ φ' bb = aa ∧
        (L.tensorProd L').payoff (xx, bb) = r}) :
    (MinmaxProblem.cartesianBackwards φ hsurj L hbdd).tensorProd
        (MinmaxProblem.cartesianBackwards φ' hsurj' L' hbdd') =
      MinmaxProblem.cartesianBackwards (affineProdMap φ φ') hsurj_prod
        (L.tensorProd L') hbdd_prod := by
  ext ⟨⟨x, x'⟩, ⟨a, a'⟩⟩
  simp only [MinmaxProblem.tensorProd_payoff, MinmaxProblem.cartesianBackwards_payoff]
  let S : Set ℝ := {r : ℝ | ∃ b : B, φ b = a ∧ L.payoff (x, b) = r}
  let T : Set ℝ := {r : ℝ | ∃ b' : B', φ' b' = a' ∧ L'.payoff (x', b') = r}
  have hSne : S.Nonempty := let ⟨b₀, hb₀⟩ := hsurj a; ⟨L.payoff (x, b₀), b₀, hb₀, rfl⟩
  have hTne : T.Nonempty := let ⟨b₀', hb₀'⟩ := hsurj' a'; ⟨L'.payoff (x', b₀'), b₀', hb₀', rfl⟩
  have hU : {r : ℝ | ∃ bb : B × B', affineProdMap φ φ' bb = (a, a') ∧
      L.payoff (x, bb.1) + L'.payoff (x', bb.2) = r} =
      {r : ℝ | ∃ u ∈ S, ∃ v ∈ T, u + v = r} := by
    ext r
    constructor
    · rintro ⟨⟨b, b'⟩, hba, rfl⟩
      exact ⟨L.payoff (x, b), ⟨b, congrArg Prod.fst hba, rfl⟩,
        L'.payoff (x', b'), ⟨b', congrArg Prod.snd hba, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨b, hb, rfl⟩, v, ⟨b', hb', rfl⟩, rfl⟩
      exact ⟨(b, b'), Prod.ext hb hb', rfl⟩
  exact (real_sSup_add_set hSne hTne (hbdd x a) (hbdd' x' a')).symm.trans (congrArg sSup hU.symm)

private lemma minmaxObj_mk_eq {X Y : Type*} [instX : ConvexSpace ℝ X] [instY : ConvexSpace ℝ Y]
    {P₁ P₂ : MinmaxProblem X Y} (hP : P₁ = P₂) :
    (⟨X, Y, instX, instY, P₁⟩ : MinmaxObj) = ⟨X, Y, instX, instY, P₂⟩ := by
  subst hP
  rfl

/-- Bundled coCartesian forwards (`inf`) lifts preserve tensor products (monoidal opfibration;
Proposition `efr-002D`). -/
theorem MinmaxObj.cocartesianForwards_tensorObj (M M' : MinmaxObj.{u, v})
    (Y Y' : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) (φ' : ⟨M'.primal, M'.instPrimal⟩ ⟶ Y')
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hsurj' : Function.Surjective (ConvexSpaceObj.toAffineMap φ'))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r})
    (hbdd' : ∀ (y' : Y'.carrier) (a' : M'.dual),
      BddBelow {r : ℝ | ∃ x' : M'.primal, ConvexSpaceObj.toAffineMap φ' x' = y' ∧
        M'.problem.payoff (x', a') = r}) :
    (M.cocartesianForwards Y φ hsurj hbdd).tensorObj
        (M'.cocartesianForwards Y' φ' hsurj' hbdd') =
      (M.tensorObj M').cocartesianForwards (Y.tensorObj Y')
        (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ'))
        (affineProdMap_surjective hsurj hsurj')
        (cocartesianForwards_tensorObj_bddBelow M M' Y Y' φ φ' hbdd hbdd') :=
  minmaxObj_mk_eq <|
    MinmaxProblem.cocartesianForwards_tensorProd (ConvexSpaceObj.toAffineMap φ)
      (ConvexSpaceObj.toAffineMap φ') hsurj hsurj' M.problem M'.problem hbdd hbdd'
      (affineProdMap_surjective hsurj hsurj')
      (cocartesianForwards_tensorObj_bddBelow M M' Y Y' φ φ' hbdd hbdd')

private lemma isStronglyCocartesian_of_problem_eq {X Y A B : Type u}
    [instX : ConvexSpace ℝ X] [instY : ConvexSpace ℝ Y]
    [instA : ConvexSpace ℝ A] [instB : ConvexSpace ℝ B]
    {L : MinmaxProblem X Y} {K₁ K₂ : MinmaxProblem A B} (hK : K₁ = K₂)
    {f : (⟨X, instX⟩, Opposite.op (⟨Y, instY⟩ : ConvexSpaceObj.{u})) ⟶
      (⟨A, instA⟩, Opposite.op (⟨B, instB⟩ : ConvexSpaceObj.{u}))}
    {φ₁ : (⟨X, Y, instX, instY, L⟩ : MinmaxObj.{u, u}) ⟶ ⟨A, B, instA, instB, K₁⟩}
    {φ₂ : (⟨X, Y, instX, instY, L⟩ : MinmaxObj.{u, u}) ⟶ ⟨A, B, instA, instB, K₂⟩}
    (hfwd : φ₁.fwd = φ₂.fwd) (hbwd : φ₁.bwd = φ₂.bwd)
    (h : minmaxForget.IsStronglyCocartesian f φ₂) :
    minmaxForget.IsStronglyCocartesian f φ₁ := by
  subst hK
  have heq : φ₁ = φ₂ := MinmaxHom.ext hfwd hbwd
  subst heq
  exact h

/-- Tensor product of canonical coCartesian forwards (`inf`) lifts is strongly coCartesian over
`minmaxForget` (Proposition `efr-002D`). -/
theorem isStronglyCocartesian_cocartesianForwardsHom_tensor
    (M M' : MinmaxObj.{u, u}) (Y Y' : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) (φ' : ⟨M'.primal, M'.instPrimal⟩ ⟶ Y')
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hsurj' : Function.Surjective (ConvexSpaceObj.toAffineMap φ'))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r})
    (hbdd' : ∀ (y' : Y'.carrier) (a' : M'.dual),
      BddBelow {r : ℝ | ∃ x' : M'.primal, ConvexSpaceObj.toAffineMap φ' x' = y' ∧
        M'.problem.payoff (x', a') = r}) :
    minmaxForget.IsStronglyCocartesian
      (R := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y.tensorObj Y',
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      ((affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ') :
          ⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩ ⟶ Y.tensorObj Y'),
        𝟙 (Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ :
          ConvexSpaceObj.{u})))
      (MinmaxObj.tensorHom (M.cocartesianForwardsHom Y φ hsurj hbdd)
        (M'.cocartesianForwardsHom Y' φ' hsurj' hbdd')) := by
  let φ_prod : ⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩ ⟶ Y.tensorObj Y' :=
    affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ')
  have hK := MinmaxProblem.cocartesianForwards_tensorProd (ConvexSpaceObj.toAffineMap φ)
    (ConvexSpaceObj.toAffineMap φ') hsurj hsurj' M.problem M'.problem hbdd hbdd'
    (affineProdMap_surjective hsurj hsurj')
    (cocartesianForwards_tensorObj_bddBelow M M' Y Y' φ φ' hbdd hbdd')
  exact isStronglyCocartesian_of_problem_eq hK rfl (ConvexSpace.AffineMap.ext rfl)
    (isStronglyCocartesian_cocartesianForwardsHom (M.tensorObj M') (Y.tensorObj Y') φ_prod
      (affineProdMap_surjective hsurj hsurj')
      (cocartesianForwards_tensorObj_bddBelow M M' Y Y' φ φ' hbdd hbdd'))

/-- Tensor product of canonical coCartesian forwards (`inf`) lifts is coCartesian over
`minmaxForget` (Proposition `efr-002D`). -/
theorem isCocartesian_cocartesianForwardsHom_tensor
    (M M' : MinmaxObj.{u, u}) (Y Y' : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) (φ' : ⟨M'.primal, M'.instPrimal⟩ ⟶ Y')
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hsurj' : Function.Surjective (ConvexSpaceObj.toAffineMap φ'))
    (hbdd : ∀ (y : Y.carrier) (a : M.dual),
      BddBelow {r : ℝ | ∃ x : M.primal, ConvexSpaceObj.toAffineMap φ x = y ∧
        M.problem.payoff (x, a) = r})
    (hbdd' : ∀ (y' : Y'.carrier) (a' : M'.dual),
      BddBelow {r : ℝ | ∃ x' : M'.primal, ConvexSpaceObj.toAffineMap φ' x' = y' ∧
        M'.problem.payoff (x', a') = r}) :
    minmaxForget.IsCocartesian
      (R := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y.tensorObj Y',
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      ((affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ') :
          ⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩ ⟶ Y.tensorObj Y'),
        𝟙 (Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ :
          ConvexSpaceObj.{u})))
      (MinmaxObj.tensorHom (M.cocartesianForwardsHom Y φ hsurj hbdd)
        (M'.cocartesianForwardsHom Y' φ' hsurj' hbdd')) :=
  let _ := isStronglyCocartesian_cocartesianForwardsHom_tensor
    M M' Y Y' φ φ' hsurj hsurj' hbdd hbdd'
  inferInstance

/-- Bundled Cartesian backwards (`sup`) lifts preserve tensor products (monoidal fibration;
Proposition `efr-002D`). -/
theorem MinmaxObj.cartesianBackwards_tensorObj (A A' : ConvexSpaceObj.{v}) (M M' : MinmaxObj.{u, v})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A) (φ' : ⟨M'.dual, M'.instDual⟩ ⟶ A')
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hsurj' : Function.Surjective (ConvexSpaceObj.toAffineMap φ'))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r})
    (hbdd' : ∀ (x' : M'.primal) (a' : A'.carrier),
      BddAbove {r : ℝ | ∃ b' : M'.dual, ConvexSpaceObj.toAffineMap φ' b' = a' ∧
        M'.problem.payoff (x', b') = r}) :
    (MinmaxObj.cartesianBackwards A M φ hsurj hbdd).tensorObj
        (MinmaxObj.cartesianBackwards A' M' φ' hsurj' hbdd') =
      MinmaxObj.cartesianBackwards (A.tensorObj A') (M.tensorObj M')
        (affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ'))
        (affineProdMap_surjective hsurj hsurj')
        (cartesianBackwards_tensorObj_bddAbove A A' M M' φ φ' hbdd hbdd') :=
  minmaxObj_mk_eq <|
    MinmaxProblem.cartesianBackwards_tensorProd (ConvexSpaceObj.toAffineMap φ)
      (ConvexSpaceObj.toAffineMap φ') hsurj hsurj' M.problem M'.problem hbdd hbdd'
      (affineProdMap_surjective hsurj hsurj')
      (cartesianBackwards_tensorObj_bddAbove A A' M M' φ φ' hbdd hbdd')

private lemma isStronglyCartesian_of_problem_eq {X Y A B : Type u}
    [instX : ConvexSpace ℝ X] [instY : ConvexSpace ℝ Y]
    [instA : ConvexSpace ℝ A] [instB : ConvexSpace ℝ B]
    {L₁ L₂ : MinmaxProblem X Y} (hL : L₁ = L₂) {K : MinmaxProblem A B}
    {f : (⟨X, instX⟩, Opposite.op (⟨Y, instY⟩ : ConvexSpaceObj.{u})) ⟶
      (⟨A, instA⟩, Opposite.op (⟨B, instB⟩ : ConvexSpaceObj.{u}))}
    {φ₁ : (⟨X, Y, instX, instY, L₁⟩ : MinmaxObj.{u, u}) ⟶ ⟨A, B, instA, instB, K⟩}
    {φ₂ : (⟨X, Y, instX, instY, L₂⟩ : MinmaxObj.{u, u}) ⟶ ⟨A, B, instA, instB, K⟩}
    (hfwd : φ₁.fwd = φ₂.fwd) (hbwd : φ₁.bwd = φ₂.bwd)
    (h : minmaxForget.IsStronglyCartesian f φ₂) :
    minmaxForget.IsStronglyCartesian f φ₁ := by
  subst hL
  have heq : φ₁ = φ₂ := MinmaxHom.ext hfwd hbwd
  subst heq
  exact h

/-- Tensor product of canonical Cartesian backwards (`sup`) lifts is strongly Cartesian over
`minmaxForget` (Proposition `efr-002D`). -/
theorem isStronglyCartesian_cartesianBackwardsHom_tensor
    (A A' : ConvexSpaceObj.{u}) (M M' : MinmaxObj.{u, u})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A) (φ' : ⟨M'.dual, M'.instDual⟩ ⟶ A')
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hsurj' : Function.Surjective (ConvexSpaceObj.toAffineMap φ'))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r})
    (hbdd' : ∀ (x' : M'.primal) (a' : A'.carrier),
      BddAbove {r : ℝ | ∃ b' : M'.dual, ConvexSpaceObj.toAffineMap φ' b' = a' ∧
        M'.problem.payoff (x', b') = r}) :
    minmaxForget.IsStronglyCartesian
      (R := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (A.tensorObj A')))
      (S := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩ : ConvexSpaceObj.{u}),
        Opposite.op (affineProdMap (ConvexSpaceObj.toAffineMap φ)
          (ConvexSpaceObj.toAffineMap φ') :
          (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u}) ⟶
            A.tensorObj A'))
      (MinmaxObj.tensorHom (MinmaxObj.cartesianBackwardsHom A M φ hsurj hbdd)
        (MinmaxObj.cartesianBackwardsHom A' M' φ' hsurj' hbdd')) := by
  let φ_prod : (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u}) ⟶
      A.tensorObj A' :=
    affineProdMap (ConvexSpaceObj.toAffineMap φ) (ConvexSpaceObj.toAffineMap φ')
  have hL := MinmaxProblem.cartesianBackwards_tensorProd (ConvexSpaceObj.toAffineMap φ)
    (ConvexSpaceObj.toAffineMap φ') hsurj hsurj' M.problem M'.problem hbdd hbdd'
    (affineProdMap_surjective hsurj hsurj')
    (cartesianBackwards_tensorObj_bddAbove A A' M M' φ φ' hbdd hbdd')
  exact isStronglyCartesian_of_problem_eq hL (ConvexSpace.AffineMap.ext rfl) rfl
    (isStronglyCartesian_cartesianBackwardsHom (A.tensorObj A') (M.tensorObj M') φ_prod
      (affineProdMap_surjective hsurj hsurj')
      (cartesianBackwards_tensorObj_bddAbove A A' M M' φ φ' hbdd hbdd'))

/-- Tensor product of canonical Cartesian backwards (`sup`) lifts is Cartesian over
`minmaxForget` (Proposition `efr-002D`). -/
theorem isCartesian_cartesianBackwardsHom_tensor
    (A A' : ConvexSpaceObj.{u}) (M M' : MinmaxObj.{u, u})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A) (φ' : ⟨M'.dual, M'.instDual⟩ ⟶ A')
    (hsurj : Function.Surjective (ConvexSpaceObj.toAffineMap φ))
    (hsurj' : Function.Surjective (ConvexSpaceObj.toAffineMap φ'))
    (hbdd : ∀ (x : M.primal) (a : A.carrier),
      BddAbove {r : ℝ | ∃ b : M.dual, ConvexSpaceObj.toAffineMap φ b = a ∧
        M.problem.payoff (x, b) = r})
    (hbdd' : ∀ (x' : M'.primal) (a' : A'.carrier),
      BddAbove {r : ℝ | ∃ b' : M'.dual, ConvexSpaceObj.toAffineMap φ' b' = a' ∧
        M'.problem.payoff (x', b') = r}) :
    minmaxForget.IsCartesian
      (R := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (A.tensorObj A')))
      (S := (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩,
        Opposite.op (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨(M.tensorObj M').primal, (M.tensorObj M').instPrimal⟩ : ConvexSpaceObj.{u}),
        Opposite.op (affineProdMap (ConvexSpaceObj.toAffineMap φ)
          (ConvexSpaceObj.toAffineMap φ') :
          (⟨(M.tensorObj M').dual, (M.tensorObj M').instDual⟩ : ConvexSpaceObj.{u}) ⟶
            A.tensorObj A'))
      (MinmaxObj.tensorHom (MinmaxObj.cartesianBackwardsHom A M φ hsurj hbdd)
        (MinmaxObj.cartesianBackwardsHom A' M' φ' hsurj' hbdd')) :=
  let _ := isStronglyCartesian_cartesianBackwardsHom_tensor A A' M M' φ φ' hsurj hsurj' hbdd hbdd'
  inferInstance

/-- Strong monoidal structure on `convToMinmax : ConvObj.{u} ⥤ MinmaxObj.{u, v}`
(Proposition `efr-002D`). -/
noncomputable def convToMinmaxCoreMonoidal : (convToMinmax.{u, v}).CoreMonoidal where
  εIso :=
    { hom := ⟨{ toFun := fun x ↦ x }, { toFun := fun _ ↦ (PUnit.unit : PUnit.{v + 1}) },
        fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun x ↦ x }, { toFun := fun _ ↦ (PUnit.unit : PUnit.{v + 1}) },
        fun _ _ ↦ le_rfl⟩
      hom_inv_id := minmaxObj_eq_of_fun rfl rfl, inv_hom_id := minmaxObj_eq_of_fun rfl rfl }
  μIso _ _ :=
    { hom := ⟨{ toFun := fun p ↦ p },
        { toFun := fun _ ↦ ((PUnit.unit : PUnit.{v + 1}), (PUnit.unit : PUnit.{v + 1})) },
        fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun p ↦ p }, { toFun := fun _ ↦ (PUnit.unit : PUnit.{v + 1}) },
        fun _ _ ↦ le_rfl⟩
      hom_inv_id := minmaxObj_eq_of_fun rfl rfl, inv_hom_id := minmaxObj_eq_of_fun rfl rfl }
  μIso_hom_natural_left _ _ := minmaxObj_eq_of_fun rfl rfl
  μIso_hom_natural_right _ _ := minmaxObj_eq_of_fun rfl rfl
  associativity _ _ _ := minmaxObj_eq_of_fun rfl rfl
  left_unitality _ := minmaxObj_eq_of_fun rfl rfl
  right_unitality _ := minmaxObj_eq_of_fun rfl rfl

/-- Scoped monoidal functor instance for `convToMinmax` (Proposition `efr-002D`). -/
noncomputable scoped instance instFunctorMonoidalConvToMinmax :
    (convToMinmax.{u, v}).Monoidal := convToMinmaxCoreMonoidal.{u, v}.toMonoidal

/-- Strong monoidal structure on `concOpToMinmax : ConcObj.{v}ᵒᵖ ⥤ MinmaxObj.{u, v}`
(Proposition `efr-002D`). -/
noncomputable def concOpToMinmaxCoreMonoidal : (concOpToMinmax.{u, v}).CoreMonoidal where
  εIso :=
    { hom := ⟨{ toFun := fun _ ↦ (PUnit.unit : PUnit.{u + 1}) },
        ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}, fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun _ ↦ (PUnit.unit : PUnit.{u + 1}) },
        ConvexSpace.AffineMap.id (R := ℝ) PUnit.{v + 1}, fun _ _ ↦ le_rfl⟩
      hom_inv_id := minmaxObj_eq_of_fun rfl rfl, inv_hom_id := minmaxObj_eq_of_fun rfl rfl }
  μIso X Y :=
    { hom := ⟨{ toFun := fun _ ↦ (PUnit.unit : PUnit.{u + 1}) },
        ConvexSpace.AffineMap.id (R := ℝ) (X.unop.carrier × Y.unop.carrier), fun _ _ ↦ le_rfl⟩
      inv := ⟨{ toFun := fun _ ↦ ((PUnit.unit : PUnit.{u + 1}), (PUnit.unit : PUnit.{u + 1})) },
        ConvexSpace.AffineMap.id (R := ℝ) (X.unop.carrier × Y.unop.carrier), fun _ _ ↦ le_rfl⟩
      hom_inv_id := minmaxObj_eq_of_fun rfl rfl, inv_hom_id := minmaxObj_eq_of_fun rfl rfl }
  μIso_hom_natural_left _ _ := minmaxObj_eq_of_fun rfl (by ext p; rfl)
  μIso_hom_natural_right _ _ := minmaxObj_eq_of_fun rfl (by ext p; rfl)
  associativity _ _ _ := minmaxObj_eq_of_fun rfl (by ext p; rfl)
  left_unitality _ := minmaxObj_eq_of_fun rfl (by ext x; rfl)
  right_unitality _ := minmaxObj_eq_of_fun rfl (by ext x; rfl)

/-- Scoped monoidal functor instance for `concOpToMinmax` (Proposition `efr-002D`). -/
noncomputable scoped instance instFunctorMonoidalConcOpToMinmax :
    (concOpToMinmax.{u, v}).Monoidal := concOpToMinmaxCoreMonoidal.{u, v}.toMonoidal

lemma minmaxForget_eq_of_fun {A B : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    {f g : A ⟶ B}
    (h1 : (ConvexSpaceObj.toAffineMap f.1 : A.1.carrier → B.1.carrier) =
      ConvexSpaceObj.toAffineMap g.1)
    (h2 : (ConvexSpaceObj.toAffineMap f.2.unop : B.2.unop.carrier → A.2.unop.carrier) =
      ConvexSpaceObj.toAffineMap g.2.unop) : f = g :=
  Prod.ext (ConvexSpaceObj.hom_ext fun x ↦ congr_fun h1 x)
    (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun y ↦ congr_fun h2 y))

/-- Strong monoidal structure on the forgetful functor
`minmaxForget : MinmaxObj.{u, u} ⥤ ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ`
(Proposition `efr-002D`). -/
noncomputable def minmaxForgetCoreMonoidal : (minmaxForget.{u}).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := minmaxForget_eq_of_fun rfl rfl
  μIso_hom_natural_right _ _ := minmaxForget_eq_of_fun rfl rfl
  associativity _ _ _ := minmaxForget_eq_of_fun rfl rfl
  left_unitality _ := minmaxForget_eq_of_fun rfl rfl
  right_unitality _ := minmaxForget_eq_of_fun rfl rfl

/-- Scoped monoidal functor instance for `minmaxForget` (Proposition `efr-002D`). -/
noncomputable scoped instance instFunctorMonoidalMinmaxForget :
    (minmaxForget.{u}).Monoidal := minmaxForgetCoreMonoidal.toMonoidal

end MonoidalStructure

end Papers.arxiv_2603_09429
