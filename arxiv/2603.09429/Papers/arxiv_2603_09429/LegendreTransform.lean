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

public import «Papers».arxiv_2603_09429.EMinmaxBifibration
public import «Papers».arxiv_2603_09429.ZeroConstraints
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.CategoryTheory.Adjunction.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Legendre Transform and Fenchel–Moreau Duality

Formalizes Section 6 (`\section{The Legendre Transform}`, second half) of Eigil Fjeldgren Rischel,
*Convex Duality Made Difficult* (`arXiv:2603.09429v1`, EPTCS 442, 2026), re-exporting
`Papers.«arxiv-2603.09429».ZeroConstraints` under standard Lean axioms:

* **Product stability of Beck–Chevalley squares (`Lemma efr-003C`)**: `HasFiberBeckChevalley`,
  `HasRectBeckChevalley`, `ConvexBaseSquare`, `ConvexBaseSquare.HasBeckChevalley`, slice/product
  stability (`hasBeckChevalley_prodRight_iff_slices`, `HasRectBeckChevalley.prod_right`,
  `ConvexBaseSquare.HasBeckChevalley.prod_right`), and `hasRectBeckChevalley_nondegenerate_witness`.
* **Fenchel–Moreau theorem (`Proposition efr-001V`)**: adjunctions `zeroConstraintAdj` and
  `zeroConstraintDualAdj` (`convexBiconjugate_le_self_of_adjunction`), full $(f|_0)|^0$ squares
  (`fenchel_moreau_full_beck_chevalley_square*`) via `Lemma efr-003C` and `Proposition efr-001U`,
  `convexBiconjugate_eq_self*`, and `legendreTransform_nondegenerate_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

open CategoryTheory Convexity

universe u

section BeckChevalleyProduct

private def prodFiberEquiv {X Y Z : Type*} (φ : X → Y) (y : Y) (z : Z) :
    {p : X × Z // (φ p.1, p.2) = (y, z)} ≃ {x : X // φ x = y} :=
  ⟨fun p ↦ ⟨p.1.1, (Prod.mk.inj p.2).1⟩, fun x ↦ ⟨(x.1, z), Prod.ext x.2 rfl⟩,
    fun p ↦ Subtype.ext (Prod.ext rfl (Prod.mk.inj p.2).2.symm), fun _ ↦ Subtype.ext rfl⟩

private lemma prodFiber_iInf_iSup {X₁ X₂ A₂ B₂ Z C : Type*} (f : X₁ → X₂) (g : A₂ → B₂)
    (F : X₁ × Z → A₂ × C → EReal) (x₂ : X₂) (b₂ : B₂) (z : Z) (c : C) :
    ((⨅ x₁ : {x : X₁ // f x = x₂}, ⨆ a₂ : {a : A₂ // g a = b₂}, F (x₁.1, z) (a₂.1, c)) =
      ⨅ p : {p : X₁ × Z // (f p.1, p.2) = (x₂, z)},
        ⨆ q : {q : A₂ × C // (g q.1, q.2) = (b₂, c)}, F p.1 q.1) ∧
    ((⨆ a₂ : {a : A₂ // g a = b₂}, ⨅ x₁ : {x : X₁ // f x = x₂}, F (x₁.1, z) (a₂.1, c)) =
      ⨆ q : {q : A₂ × C // (g q.1, q.2) = (b₂, c)},
        ⨅ p : {p : X₁ × Z // (f p.1, p.2) = (x₂, z)}, F p.1 q.1) :=
  ⟨(prodFiberEquiv f x₂ z).symm.iInf_congr fun _ ↦
      ((prodFiberEquiv g b₂ c).symm.iSup_congr fun _ ↦ rfl).symm,
    (prodFiberEquiv g b₂ c).symm.iSup_congr fun _ ↦
      ((prodFiberEquiv f x₂ z).symm.iInf_congr fun _ ↦ rfl).symm⟩

/-- Local Beck–Chevalley condition for `M` on `(X₁, A₂)` over `f : X₁ → X₂`: for each `x₂`,
$\inf_{f(x_1) = x_2} \sup_{a_2} M(x_1, a_2) = \sup_{a_2} \inf_{f(x_1) = x_2} M(x_1, a_2)$. -/
def HasFiberBeckChevalley {X₁ X₂ A₂ : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] (f : X₁ → X₂) (M : MinmaxProblem X₁ A₂) : Prop :=
  ∀ x₂ : X₂,
    (⨅ x₁ : {x : X₁ // f x = x₂}, M.primalVal x₁.1) =
    (⨆ a₂ : A₂, ⨅ x₁ : {x : X₁ // f x = x₂}, (M.payoff (x₁.1, a₂) : EReal))

/-- Product extension `M'((x₁, z), (a₂, c)) = M(x₁, a₂)` on `(X₁ × Z, A₂ × C)`. -/
def prodRightMinmax {X₁ A₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    (M : MinmaxProblem X₁ A₂) : MinmaxProblem (X₁ × Z) (A₂ × C) where
  payoff p := M.payoff (p.1.1, p.2.1)
  convex_left p u₁ u₂ θ h0 h1 := by
    dsimp only; rw [(Prod.isAffineMap_fst (X := X₁) (Y := Z)).map_convexCombPair
      h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) u₁ u₂]
    exact M.convex_left p.1 u₁.1 u₂.1 θ h0 h1
  concave_right u := (isConcaveFn_iff _).mpr fun p₁ p₂ θ h0 h1 ↦ by
    dsimp only; rw [(Prod.isAffineMap_fst (X := A₂) (Y := C)).map_convexCombPair
      h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p₁ p₂]
    exact (isConcaveFn_iff _).mp (M.concave_right u.1) p₁.1 p₂.1 θ h0 h1

/-- **Lemma `efr-003C` (Product stability of Beck–Chevalley squares)** when `C` is nonempty. -/
theorem HasFiberBeckChevalley.prod_right {X₁ X₂ A₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C] [Nonempty C]
    {f : X₁ → X₂} {M : MinmaxProblem X₁ A₂} (hBC : HasFiberBeckChevalley f M) :
    let M' : MinmaxProblem (X₁ × Z) (A₂ × C) :=
      { payoff := fun p ↦ M.payoff (p.1.1, p.2.1)
        convex_left := (prodRightMinmax (Z := Z) (C := C) M).convex_left
        concave_right := (prodRightMinmax (Z := Z) (C := C) M).concave_right }
    HasFiberBeckChevalley (fun p : X₁ × Z ↦ (f p.1, p.2)) M' := by
  intro M' ⟨x₂, z⟩; let e := prodFiberEquiv f x₂ z; obtain ⟨c₀⟩ := ‹Nonempty C›
  have hprimal (x₁ : X₁) : M'.primalVal (x₁, z) = M.primalVal x₁ := by
    rw [MinmaxProblem.primalVal_def, MinmaxProblem.primalVal_def]
    exact le_antisymm (iSup_le fun p ↦ le_iSup (fun a₂ : A₂ ↦ (M.payoff (x₁, a₂) : EReal)) p.1)
      (iSup_le fun a₂ ↦ le_iSup (fun p : A₂ × C ↦ (M'.payoff ((x₁, z), p) : EReal)) (a₂, c₀))
  rw [(e.symm.iInf_congr fun x₁ ↦ hprimal x₁.1).symm,
    le_antisymm (iSup_le fun q ↦ (e.symm.iInf_congr fun _ ↦ rfl).ge.trans
      (le_iSup (fun a₂ : A₂ ↦ ⨅ x₁ : {x : X₁ // f x = x₂}, (M.payoff (x₁.1, a₂) : EReal)) q.1))
      (iSup_le fun a₂ ↦ (e.symm.iInf_congr fun _ ↦ rfl).le.trans
        (le_iSup (fun q : A₂ × C ↦ ⨅ p : {p : X₁ × Z // (f p.1, p.2) = (x₂, z)},
          (M'.payoff (p.1, q) : EReal)) (a₂, c₀)))]
  exact hBC x₂

/-- **Lemma `efr-003C` (Product stability without `[Nonempty C]` when fibers are nonempty)**. -/
theorem HasFiberBeckChevalley.prod_right_of_nonempty_fiber {X₁ X₂ A₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    {f : X₁ → X₂} {M : MinmaxProblem X₁ A₂} (hBC : HasFiberBeckChevalley f M)
    (hne : ∀ x₂ : X₂, Nonempty {x : X₁ // f x = x₂}) :
    HasFiberBeckChevalley (fun p : X₁ × Z ↦ (f p.1, p.2))
      (prodRightMinmax (Z := Z) (C := C) M) := by
  intro ⟨x₂, z⟩
  rcases isEmpty_or_nonempty C with hC | _
  · have : IsEmpty (A₂ × C) := ⟨fun q ↦ hC.false q.2⟩; obtain ⟨x₁₀, hx₁₀⟩ := hne x₂
    rw [le_antisymm (iInf_le_of_le ⟨(x₁₀, z), Prod.ext hx₁₀ rfl⟩
      (by rw [MinmaxProblem.primalVal_def]; exact (iSup_of_empty _).le)) bot_le, iSup_of_empty _]
  · exact HasFiberBeckChevalley.prod_right (Z := Z) (C := C) hBC ⟨x₂, z⟩

/-- **Lemma `efr-003C` (Product stability over a surjection)** without `[Nonempty C]`. -/
theorem HasFiberBeckChevalley.prod_right_of_surjective {X₁ X₂ A₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    {f : X₁ → X₂} {M : MinmaxProblem X₁ A₂}
    (hBC : HasFiberBeckChevalley f M) (hsurj : Function.Surjective f) :
    HasFiberBeckChevalley (fun p : X₁ × Z ↦ (f p.1, p.2))
      (prodRightMinmax (Z := Z) (C := C) M) :=
  HasFiberBeckChevalley.prod_right_of_nonempty_fiber hBC fun x₂ ↦
    let ⟨x₁, hx₁⟩ := hsurj x₂; ⟨⟨x₁, hx₁⟩⟩

/-- Rectangular Beck–Chevalley condition for `M` over `f : X₁ → X₂` and `g : A₂ → B₂`
(`Lemma efr-003C`). -/
def HasRectBeckChevalley {X₁ X₂ A₂ B₂ : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂]
    (f : X₁ → X₂) (g : A₂ → B₂) (M : MinmaxProblem X₁ A₂) : Prop :=
  ∀ (x₂ : X₂) (b₂ : B₂),
    (⨅ x₁ : {x : X₁ // f x = x₂}, ⨆ a₂ : {a : A₂ // g a = b₂}, (M.payoff (x₁.1, a₂.1) : EReal)) =
    ⨆ a₂ : {a : A₂ // g a = b₂}, ⨅ x₁ : {x : X₁ // f x = x₂}, (M.payoff (x₁.1, a₂.1) : EReal)

/-- `HasFiberBeckChevalley` is equivalent to `HasRectBeckChevalley` with $B_2 = *$. -/
theorem hasFiberBeckChevalley_iff_hasRectBeckChevalley_unit {X₁ X₂ A₂ : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂]
    (f : X₁ → X₂) (M : MinmaxProblem X₁ A₂) :
    HasFiberBeckChevalley f M ↔ HasRectBeckChevalley f (fun _ : A₂ ↦ ()) M := by
  let eA (u : Unit) : {a : A₂ // () = u} ≃ A₂ :=
    ⟨fun a ↦ a.1, fun a ↦ ⟨a, Subsingleton.elim _ _⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have h1 (x₂ : X₂) (u : Unit) :=
    (iInf_congr fun x₁ : {x : X₁ // f x = x₂} ↦
      ((eA u).iSup_congr fun _ ↦ rfl).trans (M.primalVal_def x₁.1).symm :
      (⨅ x₁ : {x : X₁ // f x = x₂}, ⨆ a₂ : {a : A₂ // () = u}, (M.payoff (x₁.1, a₂.1) : EReal)) =
      ⨅ x₁ : {x : X₁ // f x = x₂}, M.primalVal x₁.1)
  have h2 (x₂ : X₂) (u : Unit) :=
    ((eA u).iSup_congr fun _ ↦ rfl :
      (⨆ a₂ : {a : A₂ // () = u}, ⨅ x₁ : {x : X₁ // f x = x₂}, (M.payoff (x₁.1, a₂.1) : EReal)) =
      ⨆ a₂ : A₂, ⨅ x₁ : {x : X₁ // f x = x₂}, (M.payoff (x₁.1, a₂) : EReal))
  exact ⟨fun h x₂ u ↦ (h1 x₂ u).trans ((h x₂).trans (h2 x₂ u).symm),
    fun h x₂ ↦ (h1 x₂ ()).symm.trans ((h x₂ ()).trans (h2 x₂ ()))⟩

/-- Fiber slice `((x₁, z), (a₂, c)) ↦ M'((x₁, z), (a₂, c))` of a real-valued minmax problem. -/
@[simps]
def MinmaxProblem.slice {X₁ A₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    (M' : MinmaxProblem (X₁ × Z) (A₂ × C)) (z : Z) (c : C) : MinmaxProblem X₁ A₂ where
  payoff p := M'.payoff ((p.1, z), (p.2, c))
  convex_left a := (M'.convex_left (a, c)).comp_affine
    ({ toFun := fun x ↦ (x, z) } : ConvexSpace.AffineMap ℝ X₁ (X₁ × Z)).isAffineMap
  concave_right x := (M'.concave_right (x, z)).comp_affine
    ({ toFun := fun a ↦ (a, c) } : ConvexSpace.AffineMap ℝ A₂ (A₂ × C)).isAffineMap

/-- Slice equivalence for `HasRectBeckChevalley` on `(X₁ × Z, A₂ × C)` without `[Nonempty C]`. -/
theorem hasRectBeckChevalley_prod_right_iff_slices {X₁ X₂ A₂ B₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    (f : X₁ → X₂) (g : A₂ → B₂) (M' : MinmaxProblem (X₁ × Z) (A₂ × C)) :
    HasRectBeckChevalley
        (fun p : X₁ × Z ↦ (f p.1, p.2)) (fun q : A₂ × C ↦ (g q.1, q.2)) M' ↔
      ∀ (z : Z) (c : C), HasRectBeckChevalley f g (M'.slice z c) := by
  have heq (x₂ : X₂) (b₂ : B₂) (z : Z) (c : C) :=
    prodFiber_iInf_iSup f g (fun p q ↦ (M'.payoff (p, q) : EReal)) x₂ b₂ z c
  exact ⟨fun h z c x₂ b₂ ↦ (heq x₂ b₂ z c).1.trans ((h ⟨x₂, z⟩ ⟨b₂,
    c⟩).trans (heq x₂ b₂ z c).2.symm),
    fun h ⟨x₂, z⟩ ⟨b₂, c⟩ ↦ (heq x₂ b₂ z c).1.symm.trans ((h z c x₂ b₂).trans (heq x₂ b₂ z c).2)⟩

/-- **Lemma `efr-003C` (Product stability for `(z, c)`-varying problems)** on `(X₁ × Z, A₂ × C)`. -/
theorem HasRectBeckChevalley.prod_right_slices {X₁ X₂ A₂ B₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    {f : X₁ → X₂} {g : A₂ → B₂} {M' : MinmaxProblem (X₁ × Z) (A₂ × C)}
    (hBC : ∀ (z : Z) (c : C), HasRectBeckChevalley f g (M'.slice z c)) :
    HasRectBeckChevalley
      (fun p : X₁ × Z ↦ (f p.1, p.2)) (fun q : A₂ × C ↦ (g q.1, q.2)) M' :=
  (hasRectBeckChevalley_prod_right_iff_slices f g M').mpr hBC

/-- **Lemma `efr-003C` (Product stability of general rectangular Beck–Chevalley squares)**. -/
theorem HasRectBeckChevalley.prod_right {X₁ X₂ A₂ B₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    {f : X₁ → X₂} {g : A₂ → B₂} {M : MinmaxProblem X₁ A₂}
    (hBC : HasRectBeckChevalley f g M) :
    HasRectBeckChevalley
      (fun p : X₁ × Z ↦ (f p.1, p.2)) (fun q : A₂ × C ↦ (g q.1, q.2))
      (prodRightMinmax (Z := Z) (C := C) M) :=
  HasRectBeckChevalley.prod_right_slices fun _ _ ↦ hBC

/-- Commutative square in $\mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta, \mathrm{op}}$
(`Lemma efr-003C`, `convex.tex`, lines 304–311): `u ≫ q = p ≫ v`. -/
structure ConvexBaseSquare : Type (u + 1) where
  /-- Top-left base object $P_1$. -/ P₁ : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ
  /-- Bottom-left base object $P_2$. -/ P₂ : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ
  /-- Top-right base object $Q_1$. -/ Q₁ : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ
  /-- Bottom-right base object $Q_2$. -/ Q₂ : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ
  /-- Left vertical base morphism $u : P_1 \to P_2$. -/ u : P₁ ⟶ P₂
  /-- Top horizontal base morphism $p : P_1 \to Q_1$. -/ p : P₁ ⟶ Q₁
  /-- Bottom horizontal base morphism $q : P_2 \to Q_2$. -/ q : P₂ ⟶ Q₂
  /-- Right vertical base morphism $v : Q_1 \to Q_2$. -/ v : Q₁ ⟶ Q₂
  /-- Commutativity `u ≫ q = p ≫ v`. -/ comm : u ≫ q = p ≫ v

/-- Bundle an `EMinmaxProblem` over `B : ConvexSpaceObj × ConvexSpaceObjᵒᵖ` as `EMinmaxObj`. -/
def EMinmaxObj.ofBase (B : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ)
    (M : EMinmaxProblem B.1.carrier B.2.unop.carrier) : EMinmaxObj.{u, u} where
  primal := B.1.carrier; dual := B.2.unop.carrier
  instPrimal := B.1.instConvex; instDual := B.2.unop.instConvex; problem := M

/-- CoCartesian pushforward lift of `M` along `φ : R ⟶ S` (`EMinmaxBifibration`). -/
noncomputable def EMinmaxProblem.pushAlong {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem R.1.carrier R.2.unop.carrier) :
    EMinmaxProblem S.1.carrier S.2.unop.carrier :=
  (M.pushForwardsUncond (ConvexSpaceObj.toAffineMap φ.1)).reparamRight
    (ConvexSpaceObj.toAffineMap φ.2.unop)

/-- Payoff formula for `EMinmaxProblem.pushAlong`. -/
@[simp]
lemma EMinmaxProblem.pushAlong_payoff {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem R.1.carrier R.2.unop.carrier)
    (p : S.1.carrier × S.2.unop.carrier) :
    (EMinmaxProblem.pushAlong φ M).payoff p =
      ⨅ r₁ : {r : R.1.carrier // ConvexSpaceObj.toAffineMap φ.1 r = p.1},
        M.payoff (r₁.1, ConvexSpaceObj.toAffineMap φ.2.unop p.2) := rfl

/-- Canonical strongly coCartesian lift morphism over `φ : R ⟶ S`. -/
noncomputable def EMinmaxObj.pushAlongHom {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem R.1.carrier R.2.unop.carrier) :
    EMinmaxObj.ofBase R M ⟶ EMinmaxObj.ofBase S (EMinmaxProblem.pushAlong φ M) :=
  EMinmaxObj.pushForwardsUncondHom (EMinmaxObj.ofBase R M) S.1 φ.1 ≫
    EMinmaxObj.reparamRightHom
      (EMinmaxObj.pushForwardsUncond (EMinmaxObj.ofBase R M) S.1 φ.1) S.2.unop φ.2.unop

/-- `EMinmaxObj.pushAlongHom` is strongly coCartesian over `eminmaxForget`. -/
theorem EMinmaxObj.isStronglyCocartesian_pushAlongHom
    {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem R.1.carrier R.2.unop.carrier) :
    eminmaxForget.IsStronglyCocartesian φ (EMinmaxObj.pushAlongHom φ M) := by
  let f₁ : R ⟶ (S.1, R.2) := (φ.1, 𝟙 R.2); let f₂ : (S.1, R.2) ⟶ S := (𝟙 S.1, φ.2)
  have h₁ := EMinmaxObj.isStronglyCocartesian_pushForwardsUncondHom (EMinmaxObj.ofBase R M) S.1 φ.1
  have h₂ := EMinmaxObj.isStronglyCocartesian_reparamRightHom
    (EMinmaxObj.pushForwardsUncond (EMinmaxObj.ofBase R M) S.1 φ.1) S.2.unop φ.2.unop
  have h := @Functor.IsStronglyCocartesian.comp _ _ _ _ eminmaxForget R (S.1, R.2) S _ _ _
    f₁ f₂ _ _ h₁ h₂
  rwa [show f₁ ≫ f₂ = φ from Prod.ext (Category.comp_id _) (Category.id_comp _)] at h

/-- Cartesian pullback lift of `M` along `φ : R ⟶ S` (`EMinmaxBifibration`). -/
noncomputable def EMinmaxProblem.pullAlong {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem S.1.carrier S.2.unop.carrier) :
    EMinmaxProblem R.1.carrier R.2.unop.carrier :=
  (M.pullBackwardsUncond (ConvexSpaceObj.toAffineMap φ.2.unop)).reparamLeft
    (ConvexSpaceObj.toAffineMap φ.1)

/-- Payoff formula for `EMinmaxProblem.pullAlong`. -/
@[simp]
lemma EMinmaxProblem.pullAlong_payoff {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem S.1.carrier S.2.unop.carrier)
    (p : R.1.carrier × R.2.unop.carrier) :
    (EMinmaxProblem.pullAlong φ M).payoff p =
      ⨆ s₂ : {s : S.2.unop.carrier // ConvexSpaceObj.toAffineMap φ.2.unop s = p.2},
        M.payoff (ConvexSpaceObj.toAffineMap φ.1 p.1, s₂.1) := rfl

/-- Canonical strongly Cartesian lift morphism over `φ : R ⟶ S`. -/
noncomputable def EMinmaxObj.pullAlongHom {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem S.1.carrier S.2.unop.carrier) :
    EMinmaxObj.ofBase R (EMinmaxProblem.pullAlong φ M) ⟶ EMinmaxObj.ofBase S M :=
  EMinmaxObj.reparamLeftHom R.1
    (EMinmaxObj.pullBackwardsUncond R.2.unop (EMinmaxObj.ofBase S M) φ.2.unop) φ.1 ≫
    EMinmaxObj.pullBackwardsUncondHom R.2.unop (EMinmaxObj.ofBase S M) φ.2.unop

/-- `EMinmaxObj.pullAlongHom` is strongly Cartesian over `eminmaxForget`. -/
theorem EMinmaxObj.isStronglyCartesian_pullAlongHom
    {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ}
    (φ : R ⟶ S) (M : EMinmaxProblem S.1.carrier S.2.unop.carrier) :
    eminmaxForget.IsStronglyCartesian φ (EMinmaxObj.pullAlongHom φ M) := by
  let f₁ : R ⟶ (S.1, R.2) := (φ.1, 𝟙 R.2); let f₂ : (S.1, R.2) ⟶ S := (𝟙 S.1, φ.2)
  have h₁ := EMinmaxObj.isStronglyCartesian_reparamLeftHom R.1
    (EMinmaxObj.pullBackwardsUncond R.2.unop (EMinmaxObj.ofBase S M) φ.2.unop) φ.1
  have h₂ := EMinmaxObj.isStronglyCartesian_pullBackwardsUncondHom R.2.unop
    (EMinmaxObj.ofBase S M) φ.2.unop
  have h := @Functor.IsStronglyCartesian.comp _ _ _ _ eminmaxForget R (S.1, R.2) S _ _ _
    f₁ f₂ _ _ h₁ h₂
  rwa [show f₁ ≫ f₂ = φ from Prod.ext (Category.comp_id _) (Category.id_comp _)] at h

/-- Cartesian lift `p^* M ⟶ q^* v_! M` over `sq.u` used in `beckChevalleyComparison`. -/
noncomputable def ConvexBaseSquare.beckChevalleyLift (sq : ConvexBaseSquare.{u})
    (M : EMinmaxProblem sq.Q₁.1.carrier sq.Q₁.2.unop.carrier) :
    EMinmaxObj.ofBase sq.P₁ (EMinmaxProblem.pullAlong sq.p M) ⟶
      EMinmaxObj.ofBase sq.P₂ (EMinmaxProblem.pullAlong sq.q (EMinmaxProblem.pushAlong sq.v M)) :=
  let _ := EMinmaxObj.isStronglyCartesian_pullAlongHom sq.p M
  let _ := EMinmaxObj.isStronglyCocartesian_pushAlongHom sq.v M
  let _ := EMinmaxObj.isStronglyCartesian_pullAlongHom sq.q (EMinmaxProblem.pushAlong sq.v M)
  let _ : eminmaxForget.IsHomLift (sq.u ≫ sq.q)
      (EMinmaxObj.pullAlongHom sq.p M ≫ EMinmaxObj.pushAlongHom sq.v M) := sq.comm ▸ inferInstance
  Functor.IsStronglyCartesian.map eminmaxForget sq.q
    (EMinmaxObj.pullAlongHom sq.q (EMinmaxProblem.pushAlong sq.v M)) (g := sq.u)
    (f' := sq.u ≫ sq.q) rfl (EMinmaxObj.pullAlongHom sq.p M ≫ EMinmaxObj.pushAlongHom sq.v M)

/-- `ConvexBaseSquare.beckChevalleyLift` lifts `sq.u` over `eminmaxForget`. -/
lemma ConvexBaseSquare.isHomLift_beckChevalleyLift (sq : ConvexBaseSquare.{u})
    (M : EMinmaxProblem sq.Q₁.1.carrier sq.Q₁.2.unop.carrier) :
    eminmaxForget.IsHomLift sq.u (sq.beckChevalleyLift M) := by
  have _ := EMinmaxObj.isStronglyCartesian_pullAlongHom sq.p M
  have _ := EMinmaxObj.isStronglyCocartesian_pushAlongHom sq.v M
  have _ := EMinmaxObj.isStronglyCartesian_pullAlongHom sq.q (EMinmaxProblem.pushAlong sq.v M)
  have _ : eminmaxForget.IsHomLift (sq.u ≫ sq.q)
      (EMinmaxObj.pullAlongHom sq.p M ≫ EMinmaxObj.pushAlongHom sq.v M) := sq.comm ▸ inferInstance
  exact Functor.IsStronglyCartesian.map_isHomLift eminmaxForget sq.q
    (EMinmaxObj.pullAlongHom sq.q (EMinmaxProblem.pushAlong sq.v M)) rfl
    (EMinmaxObj.pullAlongHom sq.p M ≫ EMinmaxObj.pushAlongHom sq.v M)

/-- Canonical Beck–Chevalley comparison morphism
`u_! p^* M ⟶ q^* v_! M` over `𝟙 sq.P₂` around `sq : ConvexBaseSquare` (`Lemma efr-003C`). -/
noncomputable def ConvexBaseSquare.beckChevalleyComparison (sq : ConvexBaseSquare.{u})
    (M : EMinmaxProblem sq.Q₁.1.carrier sq.Q₁.2.unop.carrier) :
    EMinmaxObj.ofBase sq.P₂ (EMinmaxProblem.pushAlong sq.u (EMinmaxProblem.pullAlong sq.p M)) ⟶
      EMinmaxObj.ofBase sq.P₂ (EMinmaxProblem.pullAlong sq.q (EMinmaxProblem.pushAlong sq.v M)) :=
  let _ := EMinmaxObj.isStronglyCocartesian_pushAlongHom sq.u (EMinmaxProblem.pullAlong sq.p M)
  let _ := sq.isHomLift_beckChevalleyLift M
  Functor.IsStronglyCocartesian.map eminmaxForget sq.u
    (EMinmaxObj.pushAlongHom sq.u (EMinmaxProblem.pullAlong sq.p M)) (g := 𝟙 sq.P₂)
    (f' := sq.u) (Category.comp_id sq.u).symm (sq.beckChevalleyLift M)

/-- `eminmaxForget.map (sq.beckChevalleyComparison M) = 𝟙 sq.P₂`. -/
lemma ConvexBaseSquare.eminmaxForget_map_beckChevalleyComparison (sq : ConvexBaseSquare.{u})
    (M : EMinmaxProblem sq.Q₁.1.carrier sq.Q₁.2.unop.carrier) :
    eminmaxForget.map (sq.beckChevalleyComparison M) = 𝟙 sq.P₂ := by
  have _ := EMinmaxObj.isStronglyCocartesian_pushAlongHom sq.u (EMinmaxProblem.pullAlong sq.p M)
  have _ := sq.isHomLift_beckChevalleyLift M
  exact (@IsHomLift.eq_of_isHomLift _ _ _ _ eminmaxForget _ _ _ _
    (Functor.IsStronglyCocartesian.map_isHomLift eminmaxForget sq.u _
      (Category.comp_id sq.u).symm (sq.beckChevalleyLift M))).symm

/-- Categorical Beck–Chevalley condition for `M` on `sq : ConvexBaseSquare` (`Lemma efr-003C`). -/
def ConvexBaseSquare.HasBeckChevalley (sq : ConvexBaseSquare.{u})
    (M : EMinmaxProblem sq.Q₁.1.carrier sq.Q₁.2.unop.carrier) : Prop :=
  IsIso (sq.beckChevalleyComparison M)

/-- Fiberwise `EReal` $\inf \sup = \sup \inf$ characterization of
`ConvexBaseSquare.HasBeckChevalley`. -/
theorem ConvexBaseSquare.hasBeckChevalley_iff (sq : ConvexBaseSquare.{u})
    (M : EMinmaxProblem sq.Q₁.1.carrier sq.Q₁.2.unop.carrier) :
    sq.HasBeckChevalley M ↔
      ∀ (x₂ : sq.P₂.1.carrier) (a₂ : sq.P₂.2.unop.carrier),
        (⨅ x₁ : {x : sq.P₁.1.carrier // ConvexSpaceObj.toAffineMap sq.u.1 x = x₂},
          ⨆ b₁ : {b : sq.Q₁.2.unop.carrier //
            ConvexSpaceObj.toAffineMap sq.p.2.unop b = ConvexSpaceObj.toAffineMap sq.u.2.unop a₂},
            M.payoff (ConvexSpaceObj.toAffineMap sq.p.1 x₁.1, b₁.1)) =
        (⨆ b₂ : {b : sq.Q₂.2.unop.carrier // ConvexSpaceObj.toAffineMap sq.q.2.unop b = a₂},
          ⨅ y₁ : {y : sq.Q₁.1.carrier //
            ConvexSpaceObj.toAffineMap sq.v.1 y = ConvexSpaceObj.toAffineMap sq.q.1 x₂},
            M.payoff (y₁.1, ConvexSpaceObj.toAffineMap sq.v.2.unop b₂.1)) := by
  let β := sq.beckChevalleyComparison M; have hmap := sq.eminmaxForget_map_beckChevalleyComparison M
  have hfwd (x : sq.P₂.1.carrier) : β.fwd x = x := DFunLike.congr_fun
    (congr_arg (fun m : sq.P₂ ⟶ sq.P₂ ↦ ConvexSpaceObj.toAffineMap m.1) hmap) x
  have hbwd (a : sq.P₂.2.unop.carrier) : β.bwd a = a := DFunLike.congr_fun
    (congr_arg (fun m : sq.P₂ ⟶ sq.P₂ ↦ ConvexSpaceObj.toAffineMap m.2.unop) hmap) a
  constructor
  · intro hiso x₂ a₂; have _ : IsIso β := hiso; have h1 := β.payoff_le x₂ a₂; rw [hfwd, hbwd] at h1
    have hinv_f (x : sq.P₂.1.carrier) : (inv β).fwd x = x :=
      (congr_arg (inv β).fwd (hfwd x)).symm.trans <| congr_arg (·.fwd x) (IsIso.hom_inv_id β)
    have hinv_b (a : sq.P₂.2.unop.carrier) : (inv β).bwd a = a :=
      (congr_arg (inv β).bwd (hbwd a)).symm.trans <| congr_arg (·.bwd a) (IsIso.inv_hom_id β)
    have h2 := (inv β).payoff_le x₂ a₂; rw [hinv_f, hinv_b] at h2; exact le_antisymm h2 h1
  · intro heq
    refine ⟨⟨⟨{ toFun := id }, { toFun := id }, fun x₂ a₂ ↦ (heq x₂ a₂).le⟩, ?_, ?_⟩⟩ <;>
      exact EMinmaxHom.ext
        (ConvexSpace.AffineMap.ext (funext hfwd)) (ConvexSpace.AffineMap.ext (funext hbwd))

/-- Projection square `(X, *) ⟶ (*, *) / (X, Y) ⟶ (*, Y)` as a `ConvexBaseSquare`. -/
def projBaseSquare (X Y : Type u) [ConvexSpace ℝ X] [ConvexSpace ℝ Y] : ConvexBaseSquare.{u} where
  P₁ := (⟨X, ‹ConvexSpace ℝ X›⟩, Opposite.op pointConvexSpaceObj.{u})
  P₂ := (pointConvexSpaceObj.{u}, Opposite.op pointConvexSpaceObj.{u})
  Q₁ := (⟨X, ‹ConvexSpace ℝ X›⟩, Opposite.op ⟨Y, ‹ConvexSpace ℝ Y›⟩)
  Q₂ := (pointConvexSpaceObj.{u}, Opposite.op ⟨Y, ‹ConvexSpace ℝ Y›⟩)
  u := projSquareTop.{u, u} X; p := projSquareLeft.{u, u} X Y
  q := projSquareRight.{u, u} Y; v := projSquareBot.{u, u} X Y
  comm := (projectionSquare_isPullback.{u, u} X Y).w

/-- `ConvexBaseSquare.HasBeckChevalley` on `projBaseSquare X Y` is equivalent to
`MinmaxProblem.HasProjectionBeckChevalley` (`StrongDuality`, `Proposition efr-0029`). -/
theorem hasBeckChevalley_projBaseSquare_iff_hasProjectionBeckChevalley {X Y : Type u}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (L : MinmaxProblem X Y) :
    (projBaseSquare X Y).HasBeckChevalley L.toEMinmax ↔ L.HasProjectionBeckChevalley := by
  let sq := projBaseSquare.{u} X Y
  rw [sq.hasBeckChevalley_iff L.toEMinmax,
    ← MinmaxProblem.hasStrongDuality_iff_hasProjectionBeckChevalley,
    MinmaxProblem.hasStrongDuality_def]
  let mkE {α : Type u} {P : α → Prop} (hp : ∀ x, P x) : {x : α // P x} ≃ α :=
    ⟨Subtype.val, (⟨·, hp _⟩), fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have hP : (⨅ x₁ : {x : sq.P₁.1.carrier // ConvexSpaceObj.toAffineMap sq.u.1 x = PUnit.unit},
      ⨆ b₁ : {b : sq.Q₁.2.unop.carrier // ConvexSpaceObj.toAffineMap sq.p.2.unop b =
        ConvexSpaceObj.toAffineMap sq.u.2.unop PUnit.unit},
        L.toEMinmax.payoff (ConvexSpaceObj.toAffineMap sq.p.1 x₁.1, b₁.1)) = L.primalOptVal :=
    ((mkE fun _ ↦ rfl).iInf_congr fun x ↦ (L.primalVal_def x.1).trans
      ((mkE fun _ ↦ rfl).iSup_congr fun _ ↦ rfl).symm).trans L.primalOptVal_def.symm
  have hD : (⨆ b₂ : {b : sq.Q₂.2.unop.carrier //
        ConvexSpaceObj.toAffineMap sq.q.2.unop b = PUnit.unit},
      ⨅ y₁ : {y : sq.Q₁.1.carrier // ConvexSpaceObj.toAffineMap sq.v.1 y =
        ConvexSpaceObj.toAffineMap sq.q.1 PUnit.unit},
        L.toEMinmax.payoff (y₁.1, ConvexSpaceObj.toAffineMap sq.v.2.unop b₂.1)) = L.dualOptVal :=
    ((mkE fun _ ↦ rfl).iSup_congr fun y ↦ (L.dualVal_def y.1).trans
      ((mkE fun _ ↦ rfl).iInf_congr fun _ ↦ rfl).symm).trans L.dualOptVal_def.symm
  refine ⟨fun h ↦ by have h0 := h PUnit.unit PUnit.unit; erw [hP, hD] at h0; exact h0,
    fun h x₂ a₂ ↦ ?_⟩
  dsimp only [sq, projBaseSquare, pointConvexSpaceObj] at x₂ a₂
  cases x₂; cases a₂; exact hP.trans (h.trans hD.symm)

/-- Rectangular base square over affine maps `f : X₁ ⟶ X₂` and `g : A₂ ⟶ B₂`. -/
def rectBaseSquare {X₁ X₂ A₂ B₂ : Type u}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ X₂] [ConvexSpace ℝ A₂] [ConvexSpace ℝ B₂]
    (f : ConvexSpace.AffineMap ℝ X₁ X₂) (g : ConvexSpace.AffineMap ℝ A₂ B₂) :
    ConvexBaseSquare.{u} where
  P₁ := (⟨X₁, ‹_›⟩, Opposite.op ⟨B₂, ‹_›⟩); P₂ := (⟨X₂, ‹_›⟩, Opposite.op ⟨B₂, ‹_›⟩)
  Q₁ := (⟨X₁, ‹_›⟩, Opposite.op ⟨A₂, ‹_›⟩); Q₂ := (⟨X₂, ‹_›⟩, Opposite.op ⟨A₂, ‹_›⟩)
  u := (f, 𝟙 _); p := (𝟙 _, Opposite.op g); q := (𝟙 _, Opposite.op g); v := (f, 𝟙 _)
  comm := Prod.ext (ConvexSpaceObj.hom_ext fun _ ↦ rfl)
    (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun _ ↦ rfl))

/-- `HasRectBeckChevalley f g M` is equivalent to
`(rectBaseSquare f g).HasBeckChevalley M.toEMinmax`. -/
theorem hasRectBeckChevalley_iff_hasBeckChevalley {X₁ X₂ A₂ B₂ : Type u}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ X₂] [ConvexSpace ℝ A₂] [ConvexSpace ℝ B₂]
    (f : ConvexSpace.AffineMap ℝ X₁ X₂) (g : ConvexSpace.AffineMap ℝ A₂ B₂)
    (M : MinmaxProblem X₁ A₂) :
    HasRectBeckChevalley f g M ↔ (rectBaseSquare f g).HasBeckChevalley M.toEMinmax := by
  rw [(rectBaseSquare f g).hasBeckChevalley_iff M.toEMinmax]; rfl

/-- Right product of a commutative base square by `(Z, C)` (`Lemma efr-003C`). -/
noncomputable def ConvexBaseSquare.prodRight (sq : ConvexBaseSquare.{u})
    (Z C : ConvexSpaceObj.{u}) : ConvexBaseSquare.{u} :=
  let mp {R S : ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ} (φ : R ⟶ S) :
      (R.1.tensorObj Z, Opposite.op (R.2.unop.tensorObj C)) ⟶
        (S.1.tensorObj Z, Opposite.op (S.2.unop.tensorObj C)) :=
    (affineProdMap (ConvexSpaceObj.toAffineMap φ.1) (ConvexSpace.AffineMap.id Z.carrier),
      Opposite.op (affineProdMap (ConvexSpaceObj.toAffineMap φ.2.unop)
        (ConvexSpace.AffineMap.id C.carrier)))
  { P₁ := (sq.P₁.1.tensorObj Z, Opposite.op (sq.P₁.2.unop.tensorObj C))
    P₂ := (sq.P₂.1.tensorObj Z, Opposite.op (sq.P₂.2.unop.tensorObj C))
    Q₁ := (sq.Q₁.1.tensorObj Z, Opposite.op (sq.Q₁.2.unop.tensorObj C))
    Q₂ := (sq.Q₂.1.tensorObj Z, Opposite.op (sq.Q₂.2.unop.tensorObj C))
    u := mp sq.u, p := mp sq.p, q := mp sq.q, v := mp sq.v
    comm := Prod.ext (ConvexSpaceObj.hom_ext fun ⟨x, _⟩ ↦ Prod.ext (DFunLike.congr_fun
        (congr_arg (fun m : sq.P₁ ⟶ sq.Q₂ ↦ ConvexSpaceObj.toAffineMap m.1) sq.comm) x) rfl)
      (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun ⟨b, _⟩ ↦ Prod.ext (DFunLike.congr_fun
        (congr_arg (fun m : sq.P₁ ⟶ sq.Q₂ ↦ ConvexSpaceObj.toAffineMap m.2.unop) sq.comm) b)
        rfl)) }

/-- Fiber slice `((x, z), (a, c)) ↦ M'((x, z), (a, c))` of an extended-real minmax problem. -/
@[simps]
def EMinmaxProblem.slice {X A Z C : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    (M' : EMinmaxProblem (X × Z) (A × C)) (z : Z) (c : C) : EMinmaxProblem X A where
  payoff p := M'.payoff ((p.1, z), (p.2, c))
  convex_left a := (M'.convex_left (a, c)).comp_affine
    ({ toFun := fun x ↦ (x, z) } : ConvexSpace.AffineMap ℝ X (X × Z)).isAffineMap
  concave_right x := (M'.concave_right (x, z)).comp_affine
    ({ toFun := fun a ↦ (a, c) } : ConvexSpace.AffineMap ℝ A (A × C)).isAffineMap

/-- Product extension `((x₁, z), (a₂, c)) ↦ M(x₁, a₂)` of an extended-real minmax problem. -/
@[simps]
def prodRightEMinmax {X₁ A₂ Z C : Type*}
    [ConvexSpace ℝ X₁] [ConvexSpace ℝ A₂] [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
    (M : EMinmaxProblem X₁ A₂) : EMinmaxProblem (X₁ × Z) (A₂ × C) where
  payoff p := M.payoff (p.1.1, p.2.1)
  convex_left q := (M.convex_left q.1).comp_affine Prod.isAffineMap_fst
  concave_right p := (M.concave_right p.1).comp_affine Prod.isAffineMap_fst

/-- **Lemma `efr-003C` (Categorical slice equivalence for arbitrary problems over product squares)**
without `[Nonempty C]`. -/
theorem ConvexBaseSquare.hasBeckChevalley_prodRight_iff_slices (sq : ConvexBaseSquare.{u})
    (Z C : ConvexSpaceObj.{u})
    (M' : EMinmaxProblem (sq.prodRight Z C).Q₁.1.carrier (sq.prodRight Z C).Q₁.2.unop.carrier) :
    (sq.prodRight Z C).HasBeckChevalley M' ↔
      ∀ (z : Z.carrier) (c : C.carrier), sq.HasBeckChevalley (M'.slice z c) := by
  let _ := Z.instConvex; let _ := C.instConvex
  rw [(sq.prodRight Z C).hasBeckChevalley_iff M']; simp only [ConvexBaseSquare.hasBeckChevalley_iff]
  have heq1 (p₂ : (sq.prodRight Z C).P₂.1.carrier) (q₂ : (sq.prodRight Z C).P₂.2.unop.carrier) :=
    (prodFiber_iInf_iSup (ConvexSpaceObj.toAffineMap sq.u.1)
      (ConvexSpaceObj.toAffineMap sq.p.2.unop)
      (fun x b ↦ M'.payoff (ConvexSpaceObj.toAffineMap (sq.prodRight Z C).p.1 x, b))
      p₂.1 (ConvexSpaceObj.toAffineMap sq.u.2.unop q₂.1) p₂.2 q₂.2).1
  have heq2 (p₂ : (sq.prodRight Z C).P₂.1.carrier) (q₂ : (sq.prodRight Z C).P₂.2.unop.carrier) :=
    (prodFiber_iInf_iSup (ConvexSpaceObj.toAffineMap sq.v.1)
      (ConvexSpaceObj.toAffineMap sq.q.2.unop)
      (fun y b ↦ M'.payoff (y, ConvexSpaceObj.toAffineMap (sq.prodRight Z C).v.2.unop b))
      (ConvexSpaceObj.toAffineMap sq.q.1 p₂.1) q₂.1 p₂.2 q₂.2).2
  exact ⟨fun h z c x₂ a₂ ↦
      (heq1 (x₂, z) (a₂, c)).trans ((h (x₂, z) (a₂, c)).trans (heq2 (x₂, z) (a₂, c)).symm),
    fun h p₂ q₂ ↦ (heq1 p₂ q₂).symm.trans ((h p₂.2 q₂.2 p₂.1 q₂.1).trans (heq2 p₂ q₂))⟩

/-- **Lemma `efr-003C` (Categorical product stability of `ConvexBaseSquare.HasBeckChevalley`)**. -/
theorem ConvexBaseSquare.HasBeckChevalley.prod_right {sq : ConvexBaseSquare.{u}}
    (Z C : ConvexSpaceObj.{u}) {M : EMinmaxProblem sq.Q₁.1.carrier sq.Q₁.2.unop.carrier}
    (hBC : sq.HasBeckChevalley M) :
    let _ := Z.instConvex; let _ := C.instConvex
    (sq.prodRight Z C).HasBeckChevalley (prodRightEMinmax (Z := Z.carrier) (C := C.carrier) M) :=
  let _ := Z.instConvex; let _ := C.instConvex
  (sq.hasBeckChevalley_prodRight_iff_slices Z C _).mpr fun _ _ ↦ by
    change sq.HasBeckChevalley M; exact hBC

end BeckChevalleyProduct

section FenchelMoreau

/-- Canonical zero-dimensional real vector space in universe `u`. -/
abbrev ZeroSpace : Type u := PUnit.{u + 1}

private lemma prod_convexCombPair_eq_ofModule {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (p₁ p₂ : A × B) :
    @convexCombPair ℝ (A × B) _ _ _
      (@Prod.instConvexSpace ℝ _ _ _ A B ConvexSpace.ofModule ConvexSpace.ofModule)
      θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p₁ p₂ =
    @convexCombPair ℝ (A × B) _ _ _ ConvexSpace.ofModule
      θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p₁ p₂ := by
  let _ : ConvexSpace ℝ A := .ofModule; let _ : ConvexSpace ℝ B := .ofModule
  let _ : IsModuleConvexSpace ℝ A := .of_module; let _ : IsModuleConvexSpace ℝ B := .of_module
  ext <;> [rw [Prod.fst_convexCombPair, convexCombPair_eq_sum];
      rw [Prod.snd_convexCombPair, convexCombPair_eq_sum]] <;>
    rw [@convexCombPair_eq_sum ℝ (A × B) _ _ _ _ _ ConvexSpace.ofModule
      (@IsModuleConvexSpace.of_module ℝ (A × B) _ _ _ _ _)] <;> rfl

/-- Re-package a minmax problem on `(X, A × B)` to use `ConvexSpace.ofModule` on `A × B`. -/
def minmaxProblemProdRight {X A B : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (L : @MinmaxProblem X (A × B) ConvexSpace.ofModule
      (@Prod.instConvexSpace ℝ _ _ _ A B ConvexSpace.ofModule ConvexSpace.ofModule)) :
    @MinmaxProblem X (A × B) ConvexSpace.ofModule ConvexSpace.ofModule :=
  let _ : ConvexSpace ℝ X := .ofModule
  let _ : ConvexSpace ℝ A := .ofModule; let _ : ConvexSpace ℝ B := .ofModule
  @MinmaxProblem.mk X (A × B) ConvexSpace.ofModule ConvexSpace.ofModule L.payoff L.convex_left
    fun x ↦ (@isConcaveFn_iff (A × B) ConvexSpace.ofModule _).mpr fun p₁ p₂ θ h0 h1 ↦ by
      rw [← prod_convexCombPair_eq_ofModule θ h0 h1 p₁ p₂]
      exact (@isConcaveFn_iff (A × B) (@Prod.instConvexSpace ℝ _ _ _ A B ConvexSpace.ofModule
        ConvexSpace.ofModule) _).mp (L.concave_right x) p₁ p₂ θ h0 h1

/-- Re-package a minmax problem on `(A × B, Y)` to use `ConvexSpace.ofModule` on `A × B`. -/
def minmaxProblemProdLeft {A B Y : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup Y] [Module ℝ Y]
    (L : @MinmaxProblem (A × B) Y
      (@Prod.instConvexSpace ℝ _ _ _ A B ConvexSpace.ofModule ConvexSpace.ofModule)
      ConvexSpace.ofModule) :
    @MinmaxProblem (A × B) Y ConvexSpace.ofModule ConvexSpace.ofModule :=
  let _ : ConvexSpace ℝ A := .ofModule; let _ : ConvexSpace ℝ B := .ofModule
  let _ : ConvexSpace ℝ Y := .ofModule
  @MinmaxProblem.mk (A × B) Y ConvexSpace.ofModule ConvexSpace.ofModule L.payoff
    (fun y p₁ p₂ θ h0 h1 ↦ by
      have h := @MinmaxProblem.convex_left (A × B) Y (@Prod.instConvexSpace ℝ _ _ _ A B
        ConvexSpace.ofModule ConvexSpace.ofModule) ConvexSpace.ofModule L y p₁ p₂ θ h0 h1
      rwa [prod_convexCombPair_eq_ofModule θ h0 h1 p₁ p₂] at h) L.concave_right

/-- Object of $\mathsf{Minmax}_l$ (`convex.tex`, line 322). -/
structure LinearMinmaxObj : Type (u + 1) where
  /-- Primal real vector space. -/ primal : Type u
  /-- Dual real vector space. -/ dual : Type u
  /-- Additive group on `primal`. -/ instAddPrimal : AddCommGroup primal := by infer_instance
  /-- Real module on `primal`. -/ instModPrimal : Module ℝ primal := by infer_instance
  /-- Additive group on `dual`. -/ instAddDual : AddCommGroup dual := by infer_instance
  /-- Real module on `dual`. -/ instModDual : Module ℝ dual := by infer_instance
  /-- Underlying real-valued minmax problem. -/
  problem : @MinmaxProblem primal dual ConvexSpace.ofModule ConvexSpace.ofModule

/-- Scoped `AddCommGroup` on `M.primal`. -/
scoped instance (M : LinearMinmaxObj.{u}) : AddCommGroup M.primal := M.instAddPrimal
/-- Scoped `Module ℝ` on `M.primal`. -/
scoped instance (M : LinearMinmaxObj.{u}) : Module ℝ M.primal := M.instModPrimal
/-- Scoped `AddCommGroup` on `M.dual`. -/
scoped instance (M : LinearMinmaxObj.{u}) : AddCommGroup M.dual := M.instAddDual
/-- Scoped `Module ℝ` on `M.dual`. -/
scoped instance (M : LinearMinmaxObj.{u}) : Module ℝ M.dual := M.instModDual

/-- Payoff evaluation on a `LinearMinmaxObj`. -/
abbrev LinearMinmaxObj.payoff (M : LinearMinmaxObj.{u}) (p : M.primal × M.dual) : ℝ :=
  @MinmaxProblem.payoff M.primal M.dual ConvexSpace.ofModule ConvexSpace.ofModule M.problem p

/-- Morphism in $\mathsf{Minmax}_l$ (`convex.tex`, line 322). -/
@[ext]
structure LinearMinmaxHom (M N : LinearMinmaxObj.{u}) where
  /-- Forward linear map. -/ fwd : M.primal →ₗ[ℝ] N.primal
  /-- Backward linear map. -/ bwd : N.dual →ₗ[ℝ] M.dual
  /-- Saddle-morphism inequality $L'(\phi^+(x), y') \le L(x, \phi^-(y'))$. -/
  payoff_le : ∀ (x : M.primal) (y' : N.dual), N.payoff (fwd x, y') ≤ M.payoff (x, bwd y')

instance : Category LinearMinmaxObj.{u} where
  Hom := LinearMinmaxHom
  id M := ⟨LinearMap.id, LinearMap.id, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨g.fwd.comp f.fwd, f.bwd.comp g.bwd,
    fun x y'' ↦ (g.payoff_le (f.fwd x) y'').trans (f.payoff_le x (g.bwd y''))⟩

@[ext]
lemma LinearMinmaxObj.hom_ext {M N : LinearMinmaxObj.{u}} {f g : M ⟶ N}
    (hfwd : ∀ x, f.fwd x = g.fwd x) (hbwd : ∀ y, f.bwd y = g.bwd y) : f = g :=
  LinearMinmaxHom.ext (LinearMap.ext hfwd) (LinearMap.ext hbwd)

/-- Forgetful embedding of `LinearMinmaxHom` into `MinmaxHom`. -/
def LinearMinmaxHom.toMinmaxHom {M N : LinearMinmaxObj.{u}} (φ : M ⟶ N) :
    @MinmaxHom M.primal M.dual N.primal N.dual ConvexSpace.ofModule ConvexSpace.ofModule
      ConvexSpace.ofModule ConvexSpace.ofModule M.problem N.problem :=
  let _ : ConvexSpace ℝ M.primal := .ofModule; let _ : ConvexSpace ℝ M.dual := .ofModule
  let _ : ConvexSpace ℝ N.primal := .ofModule; let _ : ConvexSpace ℝ N.dual := .ofModule
  ⟨⟨φ.fwd, isAffineMap_of_linear φ.fwd⟩, ⟨φ.bwd, isAffineMap_of_linear φ.bwd⟩, φ.payoff_le⟩

/-- Endofunctor $(-)|_0 : \mathsf{Minmax}_l \to \mathsf{Minmax}_l$ (`convex.tex`, line 323). -/
noncomputable def zeroConstraintLeftFunctor : LinearMinmaxObj.{u} ⥤ LinearMinmaxObj.{u} where
  obj M :=
    { primal := M.primal, dual := M.dual × Module.Dual ℝ M.primal
      instAddPrimal := M.instAddPrimal, instModPrimal := M.instModPrimal
      instAddDual := inferInstance, instModDual := inferInstance
      problem := minmaxProblemProdRight (@zeroConstrainedLeft M.primal M.dual
        M.instAddPrimal M.instModPrimal ConvexSpace.ofModule M.problem) }
  map φ :=
    { fwd := φ.fwd, bwd := LinearMap.prodMap φ.bwd φ.fwd.dualMap
      payoff_le := fun x ⟨y', α'⟩ ↦ by
        dsimp only [LinearMinmaxObj.payoff, minmaxProblemProdRight, zeroConstrainedLeft]
        simp only [LinearMap.prodMap_apply]; exact sub_le_sub_right (φ.payoff_le x y') _ }
  map_id _ := by ext x <;> rfl
  map_comp _ _ := by ext x <;> rfl

/-- Endofunctor $(-)|^0 : \mathsf{Minmax}_l \to \mathsf{Minmax}_l$ (`convex.tex`, line 323). -/
noncomputable def zeroConstraintRightFunctor : LinearMinmaxObj.{u} ⥤ LinearMinmaxObj.{u} where
  obj M :=
    { primal := M.primal × Module.Dual ℝ M.dual, dual := M.dual
      instAddPrimal := inferInstance, instModPrimal := inferInstance
      instAddDual := M.instAddDual, instModDual := M.instModDual
      problem := minmaxProblemProdLeft (@zeroConstrainedRight M.primal M.dual
        ConvexSpace.ofModule M.instAddDual M.instModDual M.problem) }
  map φ :=
    { fwd := LinearMap.prodMap φ.fwd φ.bwd.dualMap, bwd := φ.bwd
      payoff_le := fun ⟨x, β⟩ y' ↦ by
        dsimp only [LinearMinmaxObj.payoff, minmaxProblemProdLeft, zeroConstrainedRight]
        simp only [LinearMap.prodMap_apply]; exact add_le_add (φ.payoff_le x y') le_rfl }
  map_id _ := by ext x <;> rfl
  map_comp _ _ := by ext x <;> rfl

/-- Hom-set equivalence establishing $(-)|_0 \dashv (-)|^0$ on $\mathsf{Minmax}_l$. -/
noncomputable def zeroConstraintHomEquiv (M N : LinearMinmaxObj.{u}) :
    (zeroConstraintLeftFunctor.obj M ⟶ N) ≃ (M ⟶ zeroConstraintRightFunctor.obj N) where
  toFun Φ :=
    { fwd := LinearMap.prod Φ.fwd
        ((LinearMap.snd ℝ M.dual (Module.Dual ℝ M.primal)).comp Φ.bwd).flip
      bwd := (LinearMap.fst ℝ M.dual (Module.Dual ℝ M.primal)).comp Φ.bwd
      payoff_le := fun x y' ↦ le_sub_iff_add_le.mp (Φ.payoff_le x y') }
  invFun Ψ :=
    { fwd := (LinearMap.fst ℝ N.primal (Module.Dual ℝ N.dual)).comp Ψ.fwd
      bwd := LinearMap.prod Ψ.bwd
        ((LinearMap.snd ℝ N.primal (Module.Dual ℝ N.dual)).comp Ψ.fwd).flip
      payoff_le := fun x y' ↦ le_sub_iff_add_le.mpr (Ψ.payoff_le x y') }
  left_inv _ := by ext x <;> rfl
  right_inv _ := by ext x <;> rfl

/-- Adjunction $(-)|_0 \dashv (-)|^0$ on $\mathsf{Minmax}_l$ (`convex.tex`, line 323). -/
noncomputable def zeroConstraintAdj :
    zeroConstraintLeftFunctor.{u} ⊣ zeroConstraintRightFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := zeroConstraintHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext x <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext x <;> rfl }

private lemma isEConvexFn_add_coe_affine {Z : Type*} [ConvexSpace ℝ Z]
    {f : Z → EReal} (hf : IsEConvexFn f) {h : Z → ℝ} (hh : IsAffineMap ℝ h) :
    IsEConvexFn (fun z ↦ f z + (h z : EReal)) := by
  intro x x' θ h0 h1 hne1 hne2
  have hbt (z : Z) :
      (f z + (h z : EReal) = ⊥ ↔ f z = ⊥) ∧ (f z + (h z : EReal) = ⊤ ↔ f z = ⊤) := by
    rcases eq_or_ne (f z) ⊥ with hz | hz; · simp [hz]
    rcases eq_or_ne (f z) ⊤ with hz' | hz'; · simp [hz']
    lift f z to ℝ using ⟨hz', hz⟩ with r; simp [← EReal.coe_add]
  have hcf := hf x x' θ h0 h1 (fun ⟨a, b⟩ ↦ hne1 ⟨(hbt x).1.mpr a, (hbt x').2.mpr b⟩)
    (fun ⟨a, b⟩ ↦ hne2 ⟨(hbt x).2.mpr a, (hbt x').1.mpr b⟩)
  have hch : h (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') =
      θ * h x + (1 - θ) * h x' := by
    rw [hh.map_convexCombPair h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x',
      convexCombPair_eq_sum]; simp [smul_eq_mul]
  rcases eq_or_lt_of_le h0 with rfl | hθ0
  · simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_one, one_mul, zero_add] at hcf ⊢
    simp only [sub_zero, zero_mul, one_mul, zero_add] at hch; rw [hch]; exact add_le_add hcf le_rfl
  rcases eq_or_lt_of_le h1 with rfl | hθ1
  · simp only [EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul, add_zero] at hcf ⊢
    simp only [sub_self, one_mul, zero_mul, add_zero] at hch; rw [hch]; exact add_le_add hcf le_rfl
  have hmul (t : ℝ) (ht : 0 < t) (a : EReal) (r : ℝ) :
      (t : EReal) * (a + (r : EReal)) = (t : EReal) * a + ((t * r : ℝ) : EReal) := by
    rcases eq_or_ne a ⊥ with rfl | ha; · simp [EReal.coe_mul_bot_of_pos ht]
    rcases eq_or_ne a ⊤ with rfl | hta
    · rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos ht, EReal.top_add_coe]
    lift a to ℝ using ⟨hta, ha⟩; norm_cast; ring
  have hadd (a b : EReal) (r s : ℝ) :
      (a + (r : EReal)) + (b + (s : EReal)) = (a + b) + ((r + s : ℝ) : EReal) := by
    rcases eq_or_ne a ⊥ with rfl | ha; · simp
    rcases eq_or_ne a ⊤ with rfl | hta
    · rcases eq_or_ne b ⊥ with rfl | hb <;> [simp; simp [EReal.top_add_of_ne_bot hb, hb]]
    lift a to ℝ using ⟨hta, ha⟩; rcases eq_or_ne b ⊥ with rfl | hb; · simp
    rcases eq_or_ne b ⊤ with rfl | htb; · simp
    lift b to ℝ using ⟨htb, hb⟩; norm_cast; ring
  rw [hmul θ hθ0, hmul (1 - θ) (sub_pos.mpr hθ1), hadd, ← hch]; exact add_le_add hcf le_rfl

private lemma isEConcaveFn_add_coe_affine {Z : Type*} [ConvexSpace ℝ Z]
    {f : Z → EReal} (hf : IsEConcaveFn f) {h : Z → ℝ} (hh : IsAffineMap ℝ h) :
    IsEConcaveFn (fun z ↦ f z + (h z : EReal)) := by
  unfold IsEConcaveFn
  rw [show (-fun z ↦ f z + (h z : EReal)) = fun z ↦ (-f) z + ((-h z : ℝ) : EReal) by
    ext z; simp only [Pi.neg_apply, EReal.coe_neg]
    rcases eq_or_ne (f z) ⊥ with hz | hz; · simp [hz]
    rcases eq_or_ne (f z) ⊤ with hz' | hz'; · simp [hz']
    lift f z to ℝ using ⟨hz', hz⟩ with r; norm_cast; ring]
  refine isEConvexFn_add_coe_affine hf ⟨fun w ↦ ?_⟩
  let _ : ConvexSpace ℝ ℝ := .ofModule; let _ : IsModuleConvexSpace ℝ ℝ := .of_module
  have hneg : (w.map (fun z ↦ -h z)).sConvexComb = -(w.map h).sConvexComb := by
    rw [sConvexComb_eq_sum, sConvexComb_eq_sum, StdSimplex.weights_map, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (by simp) (fun _ a b ↦ add_smul a b _),
      Finsupp.sum_mapDomain_index (by simp) (fun _ a b ↦ add_smul a b _)]; simp
  exact (hneg.trans (congrArg Neg.neg (hh.map_sConvexComb w).symm)).symm

private lemma ereal_add_coe_le_iff (a b : EReal) (r : ℝ) :
    a + (r : EReal) ≤ b ↔ a ≤ b - (r : EReal) := by
  rcases eq_or_ne a ⊥ with rfl | hna; · simp
  rcases eq_or_ne a ⊤ with rfl | hnta
  · rcases eq_or_ne b ⊤ with rfl | hntb; · simp
    rcases eq_or_ne b ⊥ with rfl | hnbb; · simp
    lift b to ℝ using ⟨hntb, hnbb⟩ with sb; simp [← EReal.coe_sub]
  lift a to ℝ using ⟨hnta, hna⟩ with sa; rcases eq_or_ne b ⊤ with rfl | hntb; · simp
  rcases eq_or_ne b ⊥ with rfl | hnbb; · simp
  lift b to ℝ using ⟨hntb, hnbb⟩ with sb
  simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, le_sub_iff_add_le]

private lemma ereal_iInf_add_coe {ι : Sort*} (f : ι → EReal) (r : ℝ) :
    (⨅ i, f i) + (r : EReal) = ⨅ i, (f i + (r : EReal)) := by
  refine le_antisymm (le_iInf fun i ↦ add_le_add (iInf_le f i) le_rfl) ?_
  have hle (a b : EReal) : a ≤ b + (r : EReal) ↔ a - (r : EReal) ≤ b := by
    simpa [sub_eq_add_neg] using (ereal_add_coe_le_iff a b (-r)).symm
  rw [hle]; exact le_iInf fun i ↦ (hle _ _).mp (iInf_le (fun j ↦ f j + (r : EReal)) i)

/-- Extended-real linear minmax object in $\overline{\mathsf{Minmax}}_l$. -/
structure ELinearMinmaxObj : Type (u + 1) where
  /-- Primal real vector space. -/ primal : Type u
  /-- Dual real vector space. -/ dual : Type u
  /-- Additive group on `primal`. -/ instAddPrimal : AddCommGroup primal := by infer_instance
  /-- Real module on `primal`. -/ instModPrimal : Module ℝ primal := by infer_instance
  /-- Additive group on `dual`. -/ instAddDual : AddCommGroup dual := by infer_instance
  /-- Real module on `dual`. -/ instModDual : Module ℝ dual := by infer_instance
  /-- Underlying extended-real minmax problem. -/
  problem : @EMinmaxProblem primal dual ConvexSpace.ofModule ConvexSpace.ofModule

/-- Scoped `AddCommGroup` on `M.primal`. -/
scoped instance (M : ELinearMinmaxObj.{u}) : AddCommGroup M.primal := M.instAddPrimal
/-- Scoped `Module ℝ` on `M.primal`. -/
scoped instance (M : ELinearMinmaxObj.{u}) : Module ℝ M.primal := M.instModPrimal
/-- Scoped `AddCommGroup` on `M.dual`. -/
scoped instance (M : ELinearMinmaxObj.{u}) : AddCommGroup M.dual := M.instAddDual
/-- Scoped `Module ℝ` on `M.dual`. -/
scoped instance (M : ELinearMinmaxObj.{u}) : Module ℝ M.dual := M.instModDual

/-- Payoff evaluation on an `ELinearMinmaxObj`. -/
abbrev ELinearMinmaxObj.payoff (M : ELinearMinmaxObj.{u}) (p : M.primal × M.dual) : EReal :=
  @EMinmaxProblem.payoff M.primal M.dual ConvexSpace.ofModule ConvexSpace.ofModule M.problem p

/-- Left convexity on an `ELinearMinmaxObj`. -/
abbrev ELinearMinmaxObj.convex_left (M : ELinearMinmaxObj.{u}) (y : M.dual) :
    @IsEConvexFn M.primal ConvexSpace.ofModule (fun x ↦ M.payoff (x, y)) :=
  @EMinmaxProblem.convex_left M.primal M.dual ConvexSpace.ofModule ConvexSpace.ofModule M.problem y

/-- Right concavity on an `ELinearMinmaxObj`. -/
abbrev ELinearMinmaxObj.concave_right (M : ELinearMinmaxObj.{u}) (x : M.primal) :
    @IsEConcaveFn M.dual ConvexSpace.ofModule (fun y ↦ M.payoff (x, y)) :=
  @EMinmaxProblem.concave_right
    M.primal M.dual ConvexSpace.ofModule ConvexSpace.ofModule M.problem x

/-- Morphism in $\overline{\mathsf{Minmax}}_l$. -/
@[ext]
structure ELinearMinmaxHom (M N : ELinearMinmaxObj.{u}) where
  /-- Forward linear map. -/ fwd : M.primal →ₗ[ℝ] N.primal
  /-- Backward linear map. -/ bwd : N.dual →ₗ[ℝ] M.dual
  /-- Saddle-morphism inequality $L'(\phi^+(x), y') \le L(x, \phi^-(y'))$. -/
  payoff_le : ∀ (x : M.primal) (y' : N.dual), N.payoff (fwd x, y') ≤ M.payoff (x, bwd y')

instance : Category ELinearMinmaxObj.{u} where
  Hom := ELinearMinmaxHom
  id M := ⟨LinearMap.id, LinearMap.id, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨g.fwd.comp f.fwd, f.bwd.comp g.bwd,
    fun x y'' ↦ (g.payoff_le (f.fwd x) y'').trans (f.payoff_le x (g.bwd y''))⟩

@[ext]
lemma ELinearMinmaxObj.hom_ext {M N : ELinearMinmaxObj.{u}} {f g : M ⟶ N}
    (hfwd : ∀ x, f.fwd x = g.fwd x) (hbwd : ∀ y, f.bwd y = g.bwd y) : f = g :=
  ELinearMinmaxHom.ext (LinearMap.ext hfwd) (LinearMap.ext hbwd)

/-- Inclusion $\mathsf{Minmax}_l \hookrightarrow \overline{\mathsf{Minmax}}_l$. -/
def linearMinmaxToE : LinearMinmaxObj.{u} ⥤ ELinearMinmaxObj.{u} where
  obj M :=
    let _ : ConvexSpace ℝ M.primal := .ofModule; let _ : ConvexSpace ℝ M.dual := .ofModule
    { primal := M.primal, dual := M.dual, instAddPrimal := M.instAddPrimal
      instModPrimal := M.instModPrimal, instAddDual := M.instAddDual, instModDual := M.instModDual
      problem := @EMinmaxProblem.mk M.primal M.dual ConvexSpace.ofModule ConvexSpace.ofModule
        (fun p ↦ (M.payoff p : EReal)) (fun y ↦ (M.problem.convex_left y).toEConvexFn)
        (fun x ↦ (M.problem.concave_right x).toEConcaveFn) }
  map φ := ⟨φ.fwd, φ.bwd, fun x y' ↦ EReal.coe_le_coe_iff.mpr (φ.payoff_le x y')⟩

/-- Extended-real left zero-constraint endofunctor $(-)|_0$ on $\overline{\mathsf{Minmax}}_l$. -/
noncomputable def ezeroConstraintLeftFunctor : ELinearMinmaxObj.{u} ⥤ ELinearMinmaxObj.{u} where
  obj M :=
    let _ : ConvexSpace ℝ M.primal := .ofModule; let _ : ConvexSpace ℝ M.dual := .ofModule
    let _ : ConvexSpace ℝ (M.dual × Module.Dual ℝ M.primal) := .ofModule
    { primal := M.primal, dual := M.dual × Module.Dual ℝ M.primal
      instAddPrimal := M.instAddPrimal, instModPrimal := M.instModPrimal
      instAddDual := inferInstance, instModDual := inferInstance
      problem := @EMinmaxProblem.mk M.primal (M.dual × Module.Dual ℝ M.primal)
        ConvexSpace.ofModule ConvexSpace.ofModule
        (fun p ↦ M.payoff (p.1, p.2.1) - (p.2.2 p.1 : EReal))
        (fun ⟨y, α⟩ ↦ by
          rw [show (fun x : M.primal ↦ M.payoff (x, y) - (α x : EReal)) =
            fun x ↦ M.payoff (x, y) + ((-α x : ℝ) : EReal) from by ext x; simp [sub_eq_add_neg]]
          exact isEConvexFn_add_coe_affine (M.convex_left y) (isAffineMap_of_linear (-α)))
        (fun x ↦ by
          rw [show (fun q : M.dual × Module.Dual ℝ M.primal ↦
              M.payoff (x, q.1) - (q.2 x : EReal)) =
            fun q ↦ M.payoff (x, q.1) + ((-q.2 x : ℝ) : EReal) from by ext q; simp [sub_eq_add_neg]]
          exact isEConcaveFn_add_coe_affine ((M.concave_right x).comp_affine
            (isAffineMap_of_linear (LinearMap.fst ℝ M.dual (Module.Dual ℝ M.primal))))
            (isAffineMap_of_linear (-(LinearMap.applyₗ x).comp
              (LinearMap.snd ℝ M.dual (Module.Dual ℝ M.primal))))) }
  map φ :=
    { fwd := φ.fwd, bwd := LinearMap.prodMap φ.bwd φ.fwd.dualMap
      payoff_le := fun x ⟨y', α'⟩ ↦ by
        dsimp only [ELinearMinmaxObj.payoff]; simp only [LinearMap.prodMap_apply, sub_eq_add_neg]
        exact add_le_add (φ.payoff_le x y') le_rfl }
  map_id _ := by ext x <;> rfl
  map_comp _ _ := by ext x <;> rfl

/-- Extended-real right zero-constraint endofunctor $(-)|^0$ on $\overline{\mathsf{Minmax}}_l$. -/
noncomputable def ezeroConstraintRightFunctor : ELinearMinmaxObj.{u} ⥤ ELinearMinmaxObj.{u} where
  obj M :=
    let _ : ConvexSpace ℝ M.primal := .ofModule; let _ : ConvexSpace ℝ M.dual := .ofModule
    let _ : ConvexSpace ℝ (M.primal × Module.Dual ℝ M.dual) := .ofModule
    { primal := M.primal × Module.Dual ℝ M.dual, dual := M.dual
      instAddPrimal := inferInstance, instModPrimal := inferInstance
      instAddDual := M.instAddDual, instModDual := M.instModDual
      problem := @EMinmaxProblem.mk (M.primal × Module.Dual ℝ M.dual) M.dual
        ConvexSpace.ofModule ConvexSpace.ofModule
        (fun p ↦ M.payoff (p.1.1, p.2) + (p.1.2 p.2 : EReal))
        (fun y ↦ by
          exact isEConvexFn_add_coe_affine ((M.convex_left y).comp_affine
            (isAffineMap_of_linear (LinearMap.fst ℝ M.primal (Module.Dual ℝ M.dual))))
            (isAffineMap_of_linear ((LinearMap.applyₗ y).comp
              (LinearMap.snd ℝ M.primal (Module.Dual ℝ M.dual)))))
        (fun ⟨x, β⟩ ↦ by
          exact isEConcaveFn_add_coe_affine (M.concave_right x) (isAffineMap_of_linear β)) }
  map φ :=
    { fwd := LinearMap.prodMap φ.fwd φ.bwd.dualMap, bwd := φ.bwd
      payoff_le := fun ⟨x, β⟩ y' ↦ by
        dsimp only [ELinearMinmaxObj.payoff]; simp only [LinearMap.prodMap_apply]
        exact add_le_add (φ.payoff_le x y') le_rfl }
  map_id _ := by ext x <;> rfl
  map_comp _ _ := by ext x <;> rfl

/-- Hom-set equivalence for $(-)|_0 \dashv (-)|^0$ on $\overline{\mathsf{Minmax}}_l$. -/
noncomputable def ezeroConstraintHomEquiv (M N : ELinearMinmaxObj.{u}) :
    (ezeroConstraintLeftFunctor.obj M ⟶ N) ≃ (M ⟶ ezeroConstraintRightFunctor.obj N) where
  toFun Φ :=
    { fwd := LinearMap.prod Φ.fwd
        ((LinearMap.snd ℝ M.dual (Module.Dual ℝ M.primal)).comp Φ.bwd).flip
      bwd := (LinearMap.fst ℝ M.dual (Module.Dual ℝ M.primal)).comp Φ.bwd
      payoff_le := fun x y' ↦ by exact (ereal_add_coe_le_iff _ _ _).mpr (Φ.payoff_le x y') }
  invFun Ψ :=
    { fwd := (LinearMap.fst ℝ N.primal (Module.Dual ℝ N.dual)).comp Ψ.fwd
      bwd := LinearMap.prod Ψ.bwd
        ((LinearMap.snd ℝ N.primal (Module.Dual ℝ N.dual)).comp Ψ.fwd).flip
      payoff_le := fun x y' ↦ by exact (ereal_add_coe_le_iff _ _ _).mp (Ψ.payoff_le x y') }
  left_inv _ := by ext x <;> rfl
  right_inv _ := by ext x <;> rfl

/-- Adjunction $(-)|_0 \dashv (-)|^0$ on $\overline{\mathsf{Minmax}}_l$. -/
noncomputable def ezeroConstraintAdj :
    ezeroConstraintLeftFunctor.{u} ⊣ ezeroConstraintRightFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ezeroConstraintHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext x <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext x <;> rfl }

/-- Linear extended-real convex object $(X, f : X \to \overline{\mathbb{R}})$ in
$\overline{\mathsf{Conv}}_l$. -/
structure EConvLinearObj : Type (u + 1) where
  /-- Underlying real vector space. -/ carrier : Type u
  /-- Additive group on `carrier`. -/ instAdd : AddCommGroup carrier := by infer_instance
  /-- Real module on `carrier`. -/ instMod : Module ℝ carrier := by infer_instance
  /-- Extended-real convex function. -/ fn : carrier → EReal
  /-- Convexity of `fn`. -/ convex_fn : @IsEConvexFn carrier ConvexSpace.ofModule fn

/-- Scoped `AddCommGroup` on `X.carrier`. -/
scoped instance (X : EConvLinearObj.{u}) : AddCommGroup X.carrier := X.instAdd
/-- Scoped `Module ℝ` on `X.carrier`. -/
scoped instance (X : EConvLinearObj.{u}) : Module ℝ X.carrier := X.instMod

instance : Category EConvLinearObj.{u} where
  Hom X Y := {φ : X.carrier →ₗ[ℝ] Y.carrier // ∀ x, Y.fn (φ x) ≤ X.fn x}
  id _ := ⟨LinearMap.id, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x ↦ (g.2 (f.1 x)).trans (f.2 x)⟩

/-- Linear extended-real concave object $(Y, g : Y \to \overline{\mathbb{R}})$ in
$\overline{\mathsf{Conc}}_l$. -/
structure EConcLinearObj : Type (u + 1) where
  /-- Underlying real vector space. -/ carrier : Type u
  /-- Additive group on `carrier`. -/ instAdd : AddCommGroup carrier := by infer_instance
  /-- Real module on `carrier`. -/ instMod : Module ℝ carrier := by infer_instance
  /-- Extended-real concave function. -/ fn : carrier → EReal
  /-- Concavity of `fn`. -/ concave_fn : @IsEConcaveFn carrier ConvexSpace.ofModule fn

/-- Scoped `AddCommGroup` on `Y.carrier`. -/
scoped instance (Y : EConcLinearObj.{u}) : AddCommGroup Y.carrier := Y.instAdd
/-- Scoped `Module ℝ` on `Y.carrier`. -/
scoped instance (Y : EConcLinearObj.{u}) : Module ℝ Y.carrier := Y.instMod

instance : Category EConcLinearObj.{u} where
  Hom X Y := {φ : X.carrier →ₗ[ℝ] Y.carrier // ∀ x, X.fn x ≤ Y.fn (φ x)}
  id _ := ⟨LinearMap.id, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x ↦ (f.2 x).trans (g.2 (f.1 x))⟩

/-- Inclusion $\overline{\mathsf{Conv}}_l \hookrightarrow \overline{\mathsf{Minmax}}_l$. -/
def econvLinearToEMinmax : EConvLinearObj.{u} ⥤ ELinearMinmaxObj.{u} where
  obj X :=
    { primal := X.carrier, dual := ZeroSpace.{u}, instAddPrimal := X.instAdd
      instModPrimal := X.instMod, instAddDual := inferInstance, instModDual := inferInstance
      problem := @EMinmaxProblem.mk X.carrier ZeroSpace.{u}
        ConvexSpace.ofModule ConvexSpace.ofModule (fun p ↦ X.fn p.1) (fun _ ↦ X.convex_fn)
        (fun x ↦ @isEConvexFn_const ZeroSpace.{u} ConvexSpace.ofModule (-X.fn x)) }
  map f := ⟨f.1, 0, fun x _ ↦ f.2 x⟩

/-- Inclusion $\overline{\mathsf{Conc}}_l^{\mathrm{op}} \hookrightarrow
\overline{\mathsf{Minmax}}_l$. -/
def econcLinearOpToEMinmax : EConcLinearObj.{u}ᵒᵖ ⥤ ELinearMinmaxObj.{u} where
  obj Y :=
    { primal := ZeroSpace.{u}, dual := Y.unop.carrier, instAddPrimal := inferInstance
      instModPrimal := inferInstance, instAddDual := Y.unop.instAdd, instModDual := Y.unop.instMod
      problem := @EMinmaxProblem.mk ZeroSpace.{u} Y.unop.carrier
        ConvexSpace.ofModule ConvexSpace.ofModule (fun p ↦ Y.unop.fn p.2)
        (fun y ↦ @isEConvexFn_const ZeroSpace.{u} ConvexSpace.ofModule (Y.unop.fn y))
        (fun _ ↦ Y.unop.concave_fn) }
  map f := ⟨0, f.unop.1, fun _ y' ↦ f.unop.2 y'⟩

/-- Primal supremum functor $(-)^+ : \overline{\mathsf{Minmax}}_l \to
\overline{\mathsf{Conv}}_l$. -/
noncomputable def linearMinmaxPrimal : ELinearMinmaxObj.{u} ⥤ EConvLinearObj.{u} where
  obj M :=
    { carrier := M.primal, instAdd := M.instAddPrimal, instMod := M.instModPrimal
      fn := fun x ↦ ⨆ y : M.dual, M.payoff (x, y)
      convex_fn := let _ : ConvexSpace ℝ M.primal := ConvexSpace.ofModule
        isEConvexFn_iSup_uncond fun y ↦ M.convex_left y }
  map {M _} φ := ⟨φ.fwd, fun x ↦ iSup_le fun y' ↦
    (φ.payoff_le x y').trans (le_iSup (fun y ↦ M.payoff (x, y)) (φ.bwd y'))⟩

/-- Dual infimum functor $(-)^- : \overline{\mathsf{Minmax}}_l \to
\overline{\mathsf{Conc}}_l^{\mathrm{op}}$. -/
noncomputable def elinearMinmaxDual : ELinearMinmaxObj.{u} ⥤ EConcLinearObj.{u}ᵒᵖ where
  obj M := Opposite.op
    { carrier := M.dual, instAdd := M.instAddDual, instMod := M.instModDual
      fn := fun y ↦ ⨅ x : M.primal, M.payoff (x, y)
      concave_fn := let _ : ConvexSpace ℝ M.dual := ConvexSpace.ofModule
        isEConcaveFn_iInf_uncond fun x ↦ M.concave_right x }
  map {_ N} φ := Opposite.op ⟨φ.bwd, fun y' ↦ le_iInf fun x ↦
    (iInf_le (fun x' ↦ N.payoff (x', y')) (φ.fwd x)).trans (φ.payoff_le x y')⟩

/-- Right-adjointness of $(-)^+$ to $\overline{\mathsf{Conv}}_l \hookrightarrow
\overline{\mathsf{Minmax}}_l$ (`convex.tex`, line 326). -/
noncomputable def econvLinearPrimalAdj : econvLinearToEMinmax.{u} ⊣ linearMinmaxPrimal.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ M ↦
        { toFun := fun φ ↦ ⟨φ.fwd, fun x ↦ iSup_le fun y' ↦ φ.payoff_le x y'⟩
          invFun := fun ψ ↦ ⟨ψ.1, 0, fun x y' ↦
            (le_iSup (fun y ↦ M.payoff (ψ.1 x, y)) y').trans (ψ.2 x)⟩
          left_inv := fun _ ↦ by ext x <;> rfl
          right_inv := fun _ ↦ Subtype.ext (by ext x; rfl) }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext x <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ Subtype.ext (by ext x; rfl) }

/-- Left-adjointness of $(-)^-$ to $\overline{\mathsf{Conc}}_l^{\mathrm{op}} \hookrightarrow
\overline{\mathsf{Minmax}}_l$ (`convex.tex`, line 324). -/
noncomputable def elinearMinmaxDualAdj : elinearMinmaxDual.{u} ⊣ econcLinearOpToEMinmax.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M _ ↦
        { toFun := fun ψ ↦ ⟨0, ψ.unop.1, fun x y' ↦ (ψ.unop.2 y').trans
            (iInf_le (fun x' ↦ M.payoff (x', ψ.unop.1 y')) x)⟩
          invFun := fun φ ↦ Opposite.op ⟨φ.bwd, fun y' ↦ le_iInf fun x ↦ φ.payoff_le x y'⟩
          left_inv := fun _ ↦ Quiver.Hom.unop_inj (Subtype.ext (by ext y'; rfl))
          right_inv := fun _ ↦ by ext x <;> rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ Quiver.Hom.unop_inj (Subtype.ext (by ext y'; rfl))
      homEquiv_naturality_right := fun _ _ ↦ by ext x <;> rfl }

/-- Composite adjunction $(-)|_0^- \dashv (-)|^0$ (`convex.tex`, line 324). -/
noncomputable def zeroConstraintDualAdj :
    (ezeroConstraintLeftFunctor.{u} ⋙ elinearMinmaxDual.{u}) ⊣
      (econcLinearOpToEMinmax.{u} ⋙ ezeroConstraintRightFunctor.{u}) :=
  ezeroConstraintAdj.comp elinearMinmaxDualAdj

/-- Unit morphism $L \to (L|_0)^-|^0$ of $(-)|_0^- \dashv (-)|^0$ (`convex.tex`, line 325). -/
noncomputable def zeroConstraintDualUnit (L : ELinearMinmaxObj.{u}) :
    L ⟶ (econcLinearOpToEMinmax.{u} ⋙ ezeroConstraintRightFunctor.{u}).obj
      ((ezeroConstraintLeftFunctor.{u} ⋙ elinearMinmaxDual.{u}).obj L) :=
  zeroConstraintDualAdj.unit.app L

/-- Factorization of the unit $(X, *, f) \to (f|_0)^-|^0$ over $((f|_0)^-|^0)^+$. -/
noncomputable def convexBiconjugateAdjMor {X : Type u} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf : @IsConvexFn X ConvexSpace.ofModule f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let XObj : EConvLinearObj.{u} :=
      ⟨X, inferInstance, inferInstance, fun x ↦ (f x : EReal), hf.toEConvexFn⟩
    XObj ⟶ linearMinmaxPrimal.obj
      ((econcLinearOpToEMinmax.{u} ⋙ ezeroConstraintRightFunctor.{u}).obj
        ((ezeroConstraintLeftFunctor.{u} ⋙ elinearMinmaxDual.{u}).obj
          (econvLinearToEMinmax.obj XObj))) :=
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let XObj : EConvLinearObj.{u} :=
    ⟨X, inferInstance, inferInstance, fun x ↦ (f x : EReal), hf.toEConvexFn⟩
  (econvLinearPrimalAdj.homEquiv XObj _) (zeroConstraintDualUnit (econvLinearToEMinmax.obj XObj))

/-- **Proposition `efr-001V` (First half — adjunction proof of $(f^*)^* \le f$)**. -/
theorem convexBiconjugate_le_self_of_adjunction {X : Type u} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf : @IsConvexFn X ConvexSpace.ofModule f) (x : X) :
    convexBiconjugate f x ≤ (f x : EReal) := by
  let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
  let XObj : EConvLinearObj.{u} :=
    ⟨X, inferInstance, inferInstance, fun y ↦ (f y : EReal), hf.toEConvexFn⟩
  let ψ := convexBiconjugateAdjMor f hf
  have hψ (q : ZeroSpace.{u} × Module.Dual ℝ X) : (ψ.1 x).2 q = q.2 x := by
    dsimp only [ψ, convexBiconjugateAdjMor, zeroConstraintDualUnit, zeroConstraintDualAdj,
      econvLinearPrimalAdj]; rw [Adjunction.comp_unit_app]; rfl
  let e : Module.Dual ℝ X ≃ ZeroSpace.{u} × Module.Dual ℝ X :=
    ⟨(PUnit.unit, ·), Prod.snd, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h1 (α : Module.Dual ℝ X) :
      ((econcLinearOpToEMinmax.{u} ⋙ ezeroConstraintRightFunctor.{u}).obj
        ((ezeroConstraintLeftFunctor.{u} ⋙ elinearMinmaxDual.{u}).obj
          (econvLinearToEMinmax.obj XObj))).payoff (ψ.1 x, e α) =
      ⨅ x' : X, ((f x' - α x' + α x : ℝ) : EReal) := by
    have hv : (((ψ.1 x).2 (PUnit.unit, α) : ℝ) : EReal) = (α x : EReal) :=
      congrArg ((↑) : ℝ → EReal) (hψ (PUnit.unit, α))
    have hs : ((econcLinearOpToEMinmax.{u} ⋙ ezeroConstraintRightFunctor.{u}).obj
        ((ezeroConstraintLeftFunctor.{u} ⋙ elinearMinmaxDual.{u}).obj
          (econvLinearToEMinmax.obj XObj))).payoff (ψ.1 x, e α) =
        (⨅ x' : X, ((f x' : EReal) - (α x' : EReal))) +
          (((ψ.1 x).2 (PUnit.unit, α) : ℝ) : EReal) := rfl
    rw [hs, hv, ereal_iInf_add_coe]
    exact iInf_congr fun x' ↦ by simp [← EReal.coe_sub, ← EReal.coe_add]
  have hconj : convexBiconjugate f x = (linearMinmaxPrimal.obj ((econcLinearOpToEMinmax.{u} ⋙
      ezeroConstraintRightFunctor.{u}).obj ((ezeroConstraintLeftFunctor.{u} ⋙
      elinearMinmaxDual.{u}).obj (econvLinearToEMinmax.obj XObj)))).fn (ψ.1 x) :=
    (convexBiconjugate_def f x).trans (e.iSup_congr h1)
  exact hconj ▸ ψ.2 x

private lemma bc_unit_fiber_of_strongDuality {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f)
    (hsd : let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
      let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
      (zeroConstrainedLeft (convProblem f hf_conv)).HasStrongDuality) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    HasFiberBeckChevalley (fun _ : X ↦ ()) (zeroConstrainedLeft (convProblem f hf_conv)) := by
  intro _ _ u; set L0 := zeroConstrainedLeft (convProblem f hf_conv)
  let e0 : {x : X // () = u} ≃ X :=
    ⟨Subtype.val, (⟨·, Subsingleton.elim _ _⟩), fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [show (⨅ x : {x : X // () = u}, L0.primalVal x.1) = L0.primalOptVal from
      (e0.iInf_congr fun _ ↦ rfl).trans L0.primalOptVal_def.symm,
    show (⨆ p : Unit × Module.Dual ℝ X, ⨅ x : {x : X // () = u}, (L0.payoff (x.1, p) : EReal)) =
      L0.dualOptVal from (iSup_congr fun p ↦
        (e0.iInf_congr fun _ ↦ rfl).trans (L0.dualVal_def p).symm).trans L0.dualOptVal_def.symm]
  exact hsd

/-- **Beck–Chevalley square for Fenchel–Moreau (`convex.tex`, lines 329–342)** via
`HasFiberBeckChevalley.prod_right` and `strong_duality_zeroConstrainedLeft_of_convex`. -/
theorem fenchel_moreau_beck_chevalley_square {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (hf_cont : Continuous f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ (Module.Dual ℝ X)) := ConvexSpace.ofModule
    let L0 := zeroConstrainedLeft (convProblem f hf_conv)
    let L0_prod : MinmaxProblem (X × Module.Dual ℝ (Module.Dual ℝ X))
        ((Unit × Module.Dual ℝ X) × Unit) :=
      { payoff := fun p ↦ L0.payoff (p.1.1, p.2.1)
        convex_left := (prodRightMinmax (Z := Module.Dual ℝ (Module.Dual ℝ X)) (C := Unit)
          L0).convex_left
        concave_right := (prodRightMinmax (Z := Module.Dual ℝ (Module.Dual ℝ X)) (C := Unit)
          L0).concave_right }
    HasFiberBeckChevalley (fun p : X × Module.Dual ℝ (Module.Dual ℝ X) ↦ ((), p.2)) L0_prod :=
  let _ : ConvexSpace ℝ X := .ofModule; let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ (Module.Dual ℝ X)) := .ofModule
  HasFiberBeckChevalley.prod_right (Z := Module.Dual ℝ (Module.Dual ℝ X)) (C := Unit)
    (bc_unit_fiber_of_strongDuality f hf_conv
      (strong_duality_zeroConstrainedLeft_of_convex f hf_conv hf_cont))

/-- **Beck–Chevalley square for Fenchel–Moreau (finite-dimensional without topology)**. -/
theorem fenchel_moreau_beck_chevalley_square_of_finiteDimensional {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ (Module.Dual ℝ X)) := ConvexSpace.ofModule
    let L0 := zeroConstrainedLeft (convProblem f hf_conv)
    HasFiberBeckChevalley (fun p : X × Module.Dual ℝ (Module.Dual ℝ X) ↦ ((), p.2))
      (prodRightMinmax (Z := Module.Dual ℝ (Module.Dual ℝ X)) (C := Unit) L0) :=
  let _ : ConvexSpace ℝ X := .ofModule; let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ (Module.Dual ℝ X)) := .ofModule
  HasFiberBeckChevalley.prod_right_of_nonempty_fiber (Z := Module.Dual ℝ (Module.Dual ℝ X))
    (C := Unit) (bc_unit_fiber_of_strongDuality f hf_conv
      (strong_duality_zeroConstrainedLeft_of_finiteDimensional f hf_conv)) fun _ ↦ ⟨⟨0, rfl⟩⟩

/-- Full $(f|_0)|^0$ minmax problem on $(X \times (X^*)^*, X^*)$ (`convex.tex`, lines 327–333). -/
noncomputable def fenchelMoreauBidualMinmax {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    @MinmaxProblem (X × Module.Dual ℝ (Module.Dual ℝ X)) (Module.Dual ℝ X)
      (@Prod.instConvexSpace ℝ _ _ _ X (Module.Dual ℝ (Module.Dual ℝ X))
        ConvexSpace.ofModule ConvexSpace.ofModule)
      ConvexSpace.ofModule :=
  let _ : ConvexSpace ℝ X := .ofModule; let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  let _ : ConvexSpace ℝ (Module.Dual ℝ (Module.Dual ℝ X)) := .ofModule
  { payoff := fun p ↦ f p.1.1 - p.2 p.1.1 + p.1.2 p.2
    convex_left := fun α p₁ p₂ θ h0 h1 ↦ by
      have hc := hf_conv p₁.1 p₂.1 θ h0 h1; rw [convexCombPair_eq_sum] at hc; dsimp only
      rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair, convexCombPair_eq_sum,
        convexCombPair_eq_sum]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith
    concave_right := fun p ↦ (isConcaveFn_iff _).mpr fun α₁ α₂ θ h0 h1 ↦ by
      dsimp only; rw [convexCombPair_eq_sum]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
      linarith }

/-- Evaluated $(f|_0)|^0$ minmax problem on $(X \times X, X^*)$ (`convex.tex`, line 327). -/
noncomputable def fenchelMoreauEvalMinmax {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    @MinmaxProblem (X × X) (Module.Dual ℝ X)
      (@Prod.instConvexSpace ℝ _ _ _ X X ConvexSpace.ofModule ConvexSpace.ofModule)
      ConvexSpace.ofModule :=
  let _ : ConvexSpace ℝ X := .ofModule; let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  { payoff := fun p ↦ f p.1.1 - p.2 p.1.1 + p.2 p.1.2
    convex_left := fun α p₁ p₂ θ h0 h1 ↦ by
      have hc := hf_conv p₁.1 p₂.1 θ h0 h1; rw [convexCombPair_eq_sum] at hc; dsimp only
      rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair, convexCombPair_eq_sum,
        convexCombPair_eq_sum]
      simp only [map_add, map_smul, smul_eq_mul]; linarith
    concave_right := fun p ↦ (isConcaveFn_iff _).mpr fun α₁ α₂ θ h0 h1 ↦ by
      dsimp only; rw [convexCombPair_eq_sum]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith }

/-- Extend a minmax problem `(W, Dual ℝ X)` trivially across `PUnit.{u + 1}` on the dual factor. -/
def fenchelMoreauProdWrap {X W : Type u} [AddCommGroup X] [Module ℝ X] [ConvexSpace ℝ W]
    (M : @MinmaxProblem W (Module.Dual ℝ X) ‹_› ConvexSpace.ofModule) :
    @MinmaxProblem W (Module.Dual ℝ X × PUnit.{u + 1}) ‹_›
      (@Prod.instConvexSpace ℝ _ _ _ (Module.Dual ℝ X) PUnit.{u + 1}
        ConvexSpace.ofModule instConvexSpacePUnit) :=
  let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  let _ : ConvexSpace ℝ PUnit.{u + 1} := instConvexSpacePUnit
  { payoff := fun p ↦ M.payoff (p.1, p.2.1), convex_left := fun q ↦ M.convex_left q.1
    concave_right := fun p ↦ (M.concave_right p).comp_affine Prod.isAffineMap_fst }

private lemma isConvexFn_add_left {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → ℝ} (hf : @IsConvexFn X ConvexSpace.ofModule f) (x₀ : X) :
    @IsConvexFn X ConvexSpace.ofModule (fun y ↦ f (x₀ + y)) := fun y₁ y₂ θ h0 h1 ↦ by
  let _ : ConvexSpace ℝ X := .ofModule; dsimp only
  rw [show x₀ + convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) y₁ y₂ =
      convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) (x₀ + y₁) (x₀ + y₂) by
    rw [convexCombPair_eq_sum, convexCombPair_eq_sum]
    have hx0 : x₀ = (θ + (1 - θ)) • x₀ := by rw [add_sub_cancel, one_smul]
    nth_rw 1 [hx0]; module]
  exact hf (x₀ + y₁) (x₀ + y₂) θ h0 h1

private lemma hasStrongDuality_slice_of_shift {X : Type u} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (x₀ : X)
    (hsd : let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
      let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
      (zeroConstrainedLeft (convProblem (fun y ↦ f (x₀ + y))
        (isConvexFn_add_left hf_conv x₀))).HasStrongDuality)
    (S : @MinmaxProblem X (Module.Dual ℝ X) ConvexSpace.ofModule ConvexSpace.ofModule)
    (hS : ∀ (x : X) (α : Module.Dual ℝ X),
      @MinmaxProblem.payoff X (Module.Dual ℝ X) ConvexSpace.ofModule ConvexSpace.ofModule S (x, α) =
        f x - α x + α x₀) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    @MinmaxProblem.HasStrongDuality X (Module.Dual ℝ X)
      ConvexSpace.ofModule ConvexSpace.ofModule S := by
  let _ : ConvexSpace ℝ X := .ofModule; let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  set Lg0 := zeroConstrainedLeft (convProblem (fun y ↦ f (x₀ + y)) (isConvexFn_add_left hf_conv x₀))
  let eX : X ≃ X := ⟨fun x ↦ x - x₀, fun y ↦ x₀ + y, fun _ ↦ by simp, fun _ ↦ by simp⟩
  let eA : Module.Dual ℝ X ≃ Unit × Module.Dual ℝ X := ⟨((), ·), Prod.snd, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hpay (x : X) (α : Module.Dual ℝ X) : S.payoff (x, α) = Lg0.payoff (eX x, eA α) := by
    rw [hS]; simp only [Lg0, zeroConstrainedLeft, convProblem, eX, eA, Equiv.coe_fn_mk,
      add_sub_cancel, map_sub]; ring
  rw [MinmaxProblem.hasStrongDuality_def,
    show S.primalOptVal = Lg0.primalOptVal by
      rw [S.primalOptVal_def, Lg0.primalOptVal_def]
      exact (eX.symm.iInf_congr fun y ↦ (S.primalVal_def _).trans <| (eA.symm.iSup_congr fun p ↦ by
        simp [hpay, eX.apply_symm_apply, eA.apply_symm_apply]).symm.trans
        (Lg0.primalVal_def _).symm).symm,
    show S.dualOptVal = Lg0.dualOptVal by
      rw [S.dualOptVal_def, Lg0.dualOptVal_def]
      exact (eA.symm.iSup_congr fun p ↦ (S.dualVal_def _).trans <| (eX.symm.iInf_congr fun y ↦ by
        simp [hpay, eX.apply_symm_apply, eA.apply_symm_apply]).symm.trans
        (Lg0.dualVal_def _).symm).symm]
  exact hsd

private lemma full_bc_from_slice_strongDuality {X Z : Type u} [AddCommGroup X] [Module ℝ X]
    (instZ : ConvexSpace ℝ Z)
    (M : @MinmaxProblem (X × Z) (Module.Dual ℝ X)
      (@Prod.instConvexSpace ℝ _ _ _ X Z ConvexSpace.ofModule instZ) ConvexSpace.ofModule)
    (hsd : let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
      let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
      ∀ z : Z, @MinmaxProblem.HasStrongDuality X (Module.Dual ℝ X)
        ConvexSpace.ofModule ConvexSpace.ofModule
        (@MinmaxProblem.slice X (Module.Dual ℝ X) Z PUnit.{u + 1}
          ConvexSpace.ofModule ConvexSpace.ofModule instZ instConvexSpacePUnit
          (fenchelMoreauProdWrap M) z PUnit.unit)) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (X × Z) :=
      @Prod.instConvexSpace ℝ _ _ _ X Z ConvexSpace.ofModule instZ
    let φ : ConvexSpace.AffineMap ℝ (X × Z) Z := ⟨Prod.snd, Prod.isAffineMap_snd⟩
    let ψ : ConvexSpace.AffineMap ℝ (Module.Dual ℝ X) PUnit.{u + 1} :=
      ConvexSpace.AffineMap.const PUnit.unit
    HasRectBeckChevalley φ ψ M ∧ (rectBaseSquare φ ψ).HasBeckChevalley M.toEMinmax ∧
      ((projBaseSquare.{u} X (Module.Dual ℝ X)).prodRight
        ⟨Z, instZ⟩ pointConvexSpaceObj.{u}).HasBeckChevalley
        (fenchelMoreauProdWrap M).toEMinmax := by
  let _ : ConvexSpace ℝ X := .ofModule; let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  let _ : ConvexSpace ℝ (X × Z) := @Prod.instConvexSpace ℝ _ _ _ X Z ConvexSpace.ofModule instZ
  let _ : ConvexSpace ℝ PUnit.{u + 1} := instConvexSpacePUnit; let Mp := fenchelMoreauProdWrap M
  let e0 {α : Type u} : {x : α // PUnit.unit.{u + 1} = PUnit.unit.{u + 1}} ≃ α :=
    ⟨Subtype.val, (⟨·, rfl⟩), fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have hprod_rect := HasRectBeckChevalley.prod_right_slices (M' := Mp)
    (f := fun _ : X ↦ PUnit.unit.{u + 1}) (g := fun _ : Module.Dual ℝ X ↦ PUnit.unit.{u + 1})
    fun z ⟨⟩ _ _ ↦ by
      have h := hsd z; rw [MinmaxProblem.hasStrongDuality_def, MinmaxProblem.primalOptVal_def,
        MinmaxProblem.dualOptVal_def] at h
      exact ((e0.iInf_congr fun x ↦ ((Mp.slice z PUnit.unit).primalVal_def x.1).trans
        (e0.iSup_congr fun _ ↦ rfl).symm).trans h).trans ((e0.iSup_congr fun α ↦
          ((Mp.slice z PUnit.unit).dualVal_def α.1).trans (e0.iInf_congr fun _ ↦ rfl).symm).symm)
  have hrect : HasRectBeckChevalley (Prod.snd : X × Z → Z)
      (fun _ : Module.Dual ℝ X ↦ PUnit.unit.{u + 1}) M := fun z ⟨⟩ ↦ by
    let eX : {p : X × Z // p.2 = z} ≃ {p : X × Z // (PUnit.unit.{u + 1}, p.2) =
        (PUnit.unit.{u + 1}, z)} := ⟨fun p ↦ ⟨p.1, Prod.ext rfl p.2⟩,
      fun p ↦ ⟨p.1, (Prod.mk.inj p.2).2⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let eA : {α : Module.Dual ℝ X // PUnit.unit.{u + 1} = PUnit.unit.{u + 1}} ≃
        {q : Module.Dual ℝ X × PUnit.{u + 1} // (PUnit.unit.{u + 1}, q.2) =
          (PUnit.unit.{u + 1}, PUnit.unit.{u + 1})} := ⟨fun α ↦ ⟨(α.1, PUnit.unit), rfl⟩,
      fun q ↦ ⟨q.1.1, rfl⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Prod.ext rfl rfl)⟩
    exact (eX.iInf_congr fun _ ↦ (eA.iSup_congr fun _ ↦ rfl).symm).trans
      ((hprod_rect (PUnit.unit, z) (PUnit.unit, PUnit.unit)).trans
        (eA.iSup_congr fun _ ↦ (eX.iInf_congr fun _ ↦ rfl).symm).symm)
  exact ⟨hrect, (hasRectBeckChevalley_iff_hasBeckChevalley _ _ M).mp hrect,
    ((projBaseSquare.{u} X (Module.Dual ℝ X)).hasBeckChevalley_prodRight_iff_slices
      ⟨Z, instZ⟩ pointConvexSpaceObj.{u} Mp.toEMinmax).mpr fun z ⟨⟩ ↦ by
        change (projBaseSquare.{u} X (Module.Dual ℝ X)).HasBeckChevalley
          (Mp.slice z PUnit.unit).toEMinmax
        rw [hasBeckChevalley_projBaseSquare_iff_hasProjectionBeckChevalley,
          ← MinmaxProblem.hasStrongDuality_iff_hasProjectionBeckChevalley]; exact hsd z⟩

/-- **Full $(f|_0)|^0$ Beck–Chevalley square for Fenchel–Moreau (topological vector spaces)** via
`HasRectBeckChevalley.prod_right_slices` and
`ConvexBaseSquare.hasBeckChevalley_prodRight_iff_slices` on `fenchelMoreauEvalMinmax`. -/
theorem fenchel_moreau_full_beck_chevalley_square {X : Type u}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (hf_cont : Continuous f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (X × X) :=
      @Prod.instConvexSpace ℝ _ _ _ X X ConvexSpace.ofModule ConvexSpace.ofModule
    let M := fenchelMoreauEvalMinmax f hf_conv
    HasRectBeckChevalley (Prod.snd : X × X → X)
        (fun _ : Module.Dual ℝ X ↦ PUnit.unit.{u + 1}) M ∧
      (rectBaseSquare ⟨Prod.snd, Prod.isAffineMap_snd⟩
        (ConvexSpace.AffineMap.const (R := ℝ) (X := Module.Dual ℝ X) PUnit.unit)).HasBeckChevalley
        M.toEMinmax ∧
      ((projBaseSquare.{u} X (Module.Dual ℝ X)).prodRight
        ⟨X, ConvexSpace.ofModule⟩ pointConvexSpaceObj.{u}).HasBeckChevalley
        (fenchelMoreauProdWrap M).toEMinmax :=
  full_bc_from_slice_strongDuality ConvexSpace.ofModule (fenchelMoreauEvalMinmax f hf_conv) fun x' ↦
    hasStrongDuality_slice_of_shift f hf_conv x' (strong_duality_zeroConstrainedLeft_of_convex _
      (isConvexFn_add_left hf_conv x') (hf_cont.comp (continuous_const.add continuous_id)))
      _ fun _ _ ↦ rfl

/-- **Full $(f|_0)|^0$ Beck–Chevalley square for Fenchel–Moreau (finite-dimensional spaces)** via
`HasRectBeckChevalley.prod_right_slices`, `ConvexBaseSquare.hasBeckChevalley_prodRight_iff_slices`,
and `Module.evalEquiv` on `fenchelMoreauBidualMinmax`. -/
theorem fenchel_moreau_full_beck_chevalley_square_of_finiteDimensional {X : Type u}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) :
    let _ : ConvexSpace ℝ X := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ X) := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ (Module.Dual ℝ X)) := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (X × Module.Dual ℝ (Module.Dual ℝ X)) :=
      @Prod.instConvexSpace ℝ _ _ _ X (Module.Dual ℝ (Module.Dual ℝ X))
        ConvexSpace.ofModule ConvexSpace.ofModule
    let M := fenchelMoreauBidualMinmax f hf_conv
    HasRectBeckChevalley (Prod.snd : X × Module.Dual ℝ (Module.Dual ℝ X) →
        Module.Dual ℝ (Module.Dual ℝ X))
        (fun _ : Module.Dual ℝ X ↦ PUnit.unit.{u + 1}) M ∧
      (rectBaseSquare ⟨Prod.snd, Prod.isAffineMap_snd⟩
        (ConvexSpace.AffineMap.const (R := ℝ) (X := Module.Dual ℝ X) PUnit.unit)).HasBeckChevalley
        M.toEMinmax ∧
      ((projBaseSquare.{u} X (Module.Dual ℝ X)).prodRight
        ⟨Module.Dual ℝ (Module.Dual ℝ X), ConvexSpace.ofModule⟩
        pointConvexSpaceObj.{u}).HasBeckChevalley (fenchelMoreauProdWrap M).toEMinmax := by
  refine full_bc_from_slice_strongDuality ConvexSpace.ofModule
    (fenchelMoreauBidualMinmax f hf_conv) fun x' ↦ ?_
  let x₀ := (Module.evalEquiv ℝ X).symm x'
  refine hasStrongDuality_slice_of_shift f hf_conv x₀
    (strong_duality_zeroConstrainedLeft_of_finiteDimensional _ (isConvexFn_add_left hf_conv x₀))
    _ fun x α ↦ ?_
  have hx' : x' α = α x₀ := congr_arg (· α) ((Module.evalEquiv ℝ X).apply_symm_apply x').symm
  change f x - α x + x' α = f x - α x + α x₀; rw [hx']

private lemma iInf_iSup_fenchelMoreau_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X → ℝ) (x' : X) :
    (⨅ x : X, ⨆ α : Module.Dual ℝ X, ((f x - α x + α x' : ℝ) : EReal)) = (f x' : EReal) := by
  refine le_antisymm (iInf_le_of_le x' <| iSup_le fun α ↦
    EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl)) (le_iInf fun x ↦ ?_)
  by_cases hx : x = x'
  · subst hx; exact le_iSup_of_le (0 : Module.Dual ℝ X) (by simp)
  · suffices htop : (⨆ α : Module.Dual ℝ X, ((f x - α x + α x' : ℝ) : EReal)) = ⊤ by
      rw [htop]; exact le_top
    refine eq_top_iff.mpr (le_of_not_gt fun hntop ↦ ?_)
    have hnbot : (⨆ α : Module.Dual ℝ X, ((f x - α x + α x' : ℝ) : EReal)) ≠ ⊥ := fun h ↦
      not_lt_of_ge (h ▸ le_iSup (fun α : Module.Dual ℝ X ↦ ((f x - α x + α x' : ℝ) : EReal)) 0)
        (EReal.bot_lt_coe _)
    lift (⨆ α : Module.Dual ℝ X, ((f x - α x + α x' : ℝ) : EReal)) to ℝ
      using ⟨hntop.ne, hnbot⟩ with s hs
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr (Ne.symm hx))
    let α : Module.Dual ℝ X := (s + 1 - f x) • φ
    have hle := le_iSup (fun β : Module.Dual ℝ X ↦ ((f x - β x + β x' : ℝ) : EReal)) α
    rw [← hs, EReal.coe_le_coe_iff] at hle
    have hα : α x' - α x = s + 1 - f x := by rw [← map_sub]; simp [α, smul_eq_mul, hφ]
    linarith

private lemma convexBiconjugate_eq_self_of_rectBC {X Z : Type u} [AddCommGroup X] [Module ℝ X]
    (instZ : ConvexSpace ℝ Z) (f : X → ℝ) (x' : X) (z₀ : Z)
    (M : @MinmaxProblem (X × Z) (Module.Dual ℝ X)
      (@Prod.instConvexSpace ℝ _ _ _ X Z ConvexSpace.ofModule instZ) ConvexSpace.ofModule)
    (hBC : @HasRectBeckChevalley (X × Z) Z (Module.Dual ℝ X) PUnit.{u + 1}
      (@Prod.instConvexSpace ℝ _ _ _ X Z ConvexSpace.ofModule instZ) ConvexSpace.ofModule
      Prod.snd (fun _ ↦ PUnit.unit) M)
    (hpay : ∀ (x : X) (α : Module.Dual ℝ X),
      @MinmaxProblem.payoff (X × Z) (Module.Dual ℝ X)
        (@Prod.instConvexSpace ℝ _ _ _ X Z ConvexSpace.ofModule instZ) ConvexSpace.ofModule
        M ((x, z₀), α) = f x - α x + α x') :
    convexBiconjugate f x' = (f x' : EReal) := by
  let _ : ConvexSpace ℝ X := .ofModule; let _ : ConvexSpace ℝ (Module.Dual ℝ X) := .ofModule
  let _ : ConvexSpace ℝ (X × Z) := @Prod.instConvexSpace ℝ _ _ _ X Z ConvexSpace.ofModule instZ
  let eX : {p : X × Z // p.2 = z₀} ≃ X := ⟨fun p ↦ p.1.1, fun x ↦ ⟨(x, z₀), rfl⟩,
    fun p ↦ Subtype.ext (Prod.ext rfl p.2.symm), fun _ ↦ rfl⟩
  let eA : {α : Module.Dual ℝ X // PUnit.unit = PUnit.unit} ≃ Module.Dual ℝ X :=
    ⟨Subtype.val, (⟨·, rfl⟩), fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have hpay' (x : X) (α : Module.Dual ℝ X) :
      ((M.payoff ((x, z₀), α) : ℝ) : EReal) = ((f x - α x + α x' : ℝ) : EReal) := by rw [hpay]
  have hLHS : (⨅ p : {p : X × Z // p.2 = z₀}, ⨆ α : {α : Module.Dual ℝ X // PUnit.unit =
        PUnit.unit}, (M.payoff (p.1, α.1) : EReal)) = (f x' : EReal) :=
    ((eX.symm.iInf_congr fun x ↦ (eA.symm.iSup_congr fun α ↦ hpay' x α).symm).symm).trans
      (iInf_iSup_fenchelMoreau_eq f x')
  have hRHS : (⨆ α : {α : Module.Dual ℝ X // PUnit.unit = PUnit.unit}, ⨅ p : {p : X × Z //
        p.2 = z₀}, (M.payoff (p.1, α.1) : EReal)) = convexBiconjugate f x' :=
    ((eA.symm.iSup_congr fun α ↦ (eX.symm.iInf_congr fun x ↦ hpay' x α).symm).symm).trans
      (convexBiconjugate_def f x').symm
  exact hRHS.symm.trans ((hBC z₀ PUnit.unit).symm.trans hLHS)

/-- **Proposition `efr-001V` (Fenchel–Moreau theorem on topological vector spaces)**. -/
theorem convexBiconjugate_eq_self_of_continuous {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f)
    (hf_cont : Continuous f) (x' : X) :
    convexBiconjugate f x' = (f x' : EReal) :=
  convexBiconjugate_eq_self_of_rectBC ConvexSpace.ofModule f x' x'
    (fenchelMoreauEvalMinmax f hf_conv)
    (fenchel_moreau_full_beck_chevalley_square f hf_conv hf_cont).1 fun _ _ ↦ rfl

/-- **Proposition `efr-001V` (Fenchel–Moreau theorem on finite-dimensional vector spaces)**. -/
theorem convexBiconjugate_eq_self {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (x' : X) :
    convexBiconjugate f x' = (f x' : EReal) :=
  convexBiconjugate_eq_self_of_rectBC ConvexSpace.ofModule f x' (Module.evalEquiv ℝ X x')
    (fenchelMoreauBidualMinmax f hf_conv)
    (fenchel_moreau_full_beck_chevalley_square_of_finiteDimensional f hf_conv).1 fun _ _ ↦ rfl

/-- **Proposition `efr-001V` (Explicit double-dual `Module.evalEquiv` formulation)**. -/
theorem convexBiconjugate_evalEquiv_eq_self {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf_conv : @IsConvexFn X ConvexSpace.ofModule f) (x' : X) :
    TauCeti.fenchelConjugate (Module.Dual.eval ℝ (Module.Dual ℝ X))
      (convexConjugate f) (Module.evalEquiv ℝ X x') = (f x' : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  simp only [Module.Dual.eval_apply, ← convexBiconjugate_eq_iSup_evalEquiv f x']
  exact convexBiconjugate_eq_self f hf_conv x'

/-- Non-degenerate witness for Fenchel–Legendre duality on $f(x) = x^2 / 2$. -/
theorem legendreTransform_nondegenerate_witness :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    @IsConvexFn ℝ ConvexSpace.ofModule f ∧
      (∀ α : Module.Dual ℝ ℝ, convexConjugate f α = (((α 1) ^ 2 / 2 : ℝ) : EReal)) ∧
      (∀ x : ℝ, convexBiconjugate f x = (f x : EReal)) ∧ f 0 < f 1 := by
  intro _ f
  have hf_conv : @IsConvexFn ℝ ConvexSpace.ofModule f := fun x₁ x₂ θ h0 h1 ↦ by
    rw [convexCombPair_eq_sum]; simp only [f, smul_eq_mul]
    have hsq := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (x₁ - x₂)); linarith
  refine ⟨hf_conv, fun α ↦ ?_, fun x ↦ convexBiconjugate_eq_self f hf_conv x, by norm_num [f]⟩
  rw [convexConjugate_def]; refine le_antisymm (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr <| by
    have hαx : α x = x * α 1 := by simpa [smul_eq_mul] using α.map_smul x (1 : ℝ)
    have hsq := sq_nonneg (x - α 1); dsimp only [f]; rw [hαx]; linarith)
    (le_iSup_of_le (α 1) <| by
      rw [show α (α 1) = α 1 * α 1 by simp]; dsimp only [f]; exact le_of_eq (by congr 1; ring))

/-- Non-degenerate witness for `HasRectBeckChevalley`, `ConvexBaseSquare.HasBeckChevalley`, and
product stability (`Lemma efr-003C`) on nontrivial spaces with quadratic-bilinear payoff. -/
theorem hasRectBeckChevalley_nondegenerate_witness :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let f : ConvexSpace.AffineMap ℝ (ℝ × ℝ) ℝ := ⟨Prod.fst, Prod.isAffineMap_fst⟩
    let g : ConvexSpace.AffineMap ℝ (ℝ × ℝ) ℝ := ⟨Prod.fst, Prod.isAffineMap_fst⟩
    let ZObj : ConvexSpaceObj.{0} := ⟨ℝ, ConvexSpace.ofModule⟩
    ∃ M : MinmaxProblem (ℝ × ℝ) (ℝ × ℝ),
      M.payoff ((0, 0), (0, 0)) ≠ M.payoff ((1, 0), (0, 0)) ∧
        M.payoff ((0, 1), (0, 1)) ≠ M.payoff ((0, 0), (0, 0)) ∧
        HasRectBeckChevalley f g M ∧
        (rectBaseSquare f g).HasBeckChevalley M.toEMinmax ∧
        HasRectBeckChevalley (fun p : (ℝ × ℝ) × ℝ ↦ (f p.1, p.2))
          (fun q : (ℝ × ℝ) × ℝ ↦ (g q.1, q.2)) (prodRightMinmax (Z := ℝ) (C := ℝ) M) ∧
        ((rectBaseSquare f g).prodRight ZObj ZObj).HasBeckChevalley
          (prodRightEMinmax (Z := ℝ) (C := ℝ) M.toEMinmax) := by
  let _ : ConvexSpace ℝ ℝ := .ofModule
  let f : ConvexSpace.AffineMap ℝ (ℝ × ℝ) ℝ := ⟨Prod.fst, Prod.isAffineMap_fst⟩
  let g : ConvexSpace.AffineMap ℝ (ℝ × ℝ) ℝ := ⟨Prod.fst, Prod.isAffineMap_fst⟩
  let M : MinmaxProblem (ℝ × ℝ) (ℝ × ℝ) :=
    { payoff := fun p ↦
        p.1.1 ^ 2 + p.1.2 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2 + 2 * p.1.1 * p.2.1 + 2 * p.1.2 * p.2.2
      convex_left := fun q p₁ p₂ θ h0 h1 ↦ by
        dsimp only; rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair, convexCombPair_eq_sum,
          convexCombPair_eq_sum]; simp only [smul_eq_mul]
        have hθ := mul_nonneg h0 (sub_nonneg.mpr h1)
        nlinarith [hθ, sq_nonneg (p₁.1 - p₂.1), sq_nonneg (p₁.2 - p₂.2)]
      concave_right := fun p ↦ (isConcaveFn_iff _).mpr fun q₁ q₂ θ h0 h1 ↦ by
        dsimp only; rw [Prod.fst_convexCombPair, Prod.snd_convexCombPair, convexCombPair_eq_sum,
          convexCombPair_eq_sum]; simp only [smul_eq_mul]
        have hθ := mul_nonneg h0 (sub_nonneg.mpr h1)
        nlinarith [hθ, sq_nonneg (q₁.1 - q₂.1), sq_nonneg (q₁.2 - q₂.2)] }
  have hrect : HasRectBeckChevalley f g M := fun x₂ b₂ ↦ by
    let c₀ : ℝ := x₂ ^ 2 - b₂ ^ 2 + 2 * x₂ * b₂
    have hL : (⨅ x₁ : {x : ℝ × ℝ // f x = x₂}, ⨆ a₂ : {a : ℝ × ℝ // g a = b₂},
        (M.payoff (x₁.1, a₂.1) : EReal)) ≤ (c₀ : EReal) :=
      iInf_le_of_le ⟨(x₂, 0), rfl⟩ <| iSup_le fun ⟨a, ha⟩ ↦ EReal.coe_le_coe_iff.mpr <| by
        have hsq := sq_nonneg a.2; dsimp only [M, c₀]; rw [show a.1 = b₂ from ha]; linarith
    have hR : (c₀ : EReal) ≤ ⨆ a₂ : {a : ℝ × ℝ // g a = b₂},
        ⨅ x₁ : {x : ℝ × ℝ // f x = x₂}, (M.payoff (x₁.1, a₂.1) : EReal) :=
      le_iSup_of_le ⟨(b₂, 0), rfl⟩ <| le_iInf fun ⟨x, hx⟩ ↦ EReal.coe_le_coe_iff.mpr <| by
        have hsq := sq_nonneg x.2; dsimp only [M, c₀]; rw [show x.1 = x₂ from hx]; linarith
    exact le_antisymm (hL.trans hR) (iSup_le fun a ↦ le_iInf fun x ↦
      (iInf_le (fun x₁ : {x : ℝ × ℝ // f x = x₂} ↦ (M.payoff (x₁.1, a.1) : EReal)) x).trans
        (le_iSup (fun a₂ : {a : ℝ × ℝ // g a = b₂} ↦ (M.payoff (x.1, a₂.1) : EReal)) a))
  have hcat := (hasRectBeckChevalley_iff_hasBeckChevalley f g M).mp hrect
  exact ⟨M, by norm_num [M], by norm_num [M], hrect, hcat, hrect.prod_right, hcat.prod_right _ _⟩

end FenchelMoreau

end Papers.arxiv_2603_09429
