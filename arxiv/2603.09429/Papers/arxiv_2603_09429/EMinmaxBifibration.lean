module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429v1, https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import PaperLib.CategoryTheory.FiberedCategory.Opfibration
public import Papers.arxiv_2603_09429.MinmaxBifibration
public import Papers.arxiv_2603_09429.MinmaxEmbeddings

/-!
# Unconditional Bifibration Structure on Extended-Real Minmax Problems

This module formalizes the full unconditional Grothendieck fibration and opfibration (bifibration)
structure of the forgetful functor
`eminmaxForget : EMinmaxObj.{u, u} ⥤ ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ`
from Proposition `efr-0023` (`convex.tex`, lines 132–140) and Remark `efr-002Q` of Eigil Fjeldgren
Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`).

Unlike the real-valued category `MinmaxObj`, where coCartesian forwards lifts and Cartesian
backwards lifts require surjectivity and fiberwise boundedness hypotheses, passing to
extended-real payoffs `EMinmaxProblem` ($\overline{\mathbb{R}} = [-\infty, \infty]$) makes
both pushforwards (`EMinmaxObj.pushForwardsUncond`) and pullbacks (`EMinmaxObj.pullBackwardsUncond`)
globally defined, yielding full `IsFibered` and `IsOpfibered` instances for `eminmaxForget`.

## Source correspondence

* Proposition `efr-0023` & Remark `efr-002Q` (`convex.tex`, lines 84–90, 132–140):
  `eminmaxForget`, `EMinmaxProblem.reparamLeft`, `EMinmaxProblem.reparamLeftHom`,
  `EMinmaxProblem.isCartesian_reparamLeft`, `EMinmaxProblem.isCartesian_forwards_iff`,
  `EMinmaxObj.reparamLeft`, `EMinmaxObj.reparamLeftHom`,
  `EMinmaxObj.eminmaxForget_map_reparamLeftHom`, `EMinmaxObj.isStronglyCartesian_reparamLeftHom`,
  `EMinmaxObj.isCartesian_reparamLeftHom`, `EMinmaxProblem.reparamRight`,
  `EMinmaxProblem.reparamRightHom`, `EMinmaxProblem.isCoCartesian_reparamRight`,
  `EMinmaxProblem.isCoCartesian_backwards_iff`, `EMinmaxObj.reparamRight`,
  `EMinmaxObj.reparamRightHom`, `EMinmaxObj.eminmaxForget_map_reparamRightHom`,
  `EMinmaxObj.isStronglyCocartesian_reparamRightHom`, `EMinmaxObj.isCocartesian_reparamRightHom`,
  `EMinmaxProblem.isCoCartesian_forwards_iff`, `EMinmaxProblem.isCartesian_backwards_iff`,
  `EMinmaxObj.pushForwardsUncond`, `EMinmaxObj.pushForwardsUncondHom`,
  `EMinmaxObj.eminmaxForget_map_pushForwardsUncondHom`,
  `EMinmaxObj.isStronglyCocartesian_pushForwardsUncondHom`,
  `EMinmaxObj.isCocartesian_pushForwardsUncondHom`, `EMinmaxObj.pullBackwardsUncond`,
  `EMinmaxObj.pullBackwardsUncondHom`, `EMinmaxObj.eminmaxForget_map_pullBackwardsUncondHom`,
  `EMinmaxObj.isStronglyCartesian_pullBackwardsUncondHom`,
  `EMinmaxObj.isCartesian_pullBackwardsUncondHom`, `eminmaxForget_isFibered`,
  `instIsFiberedEMinmaxForget`, `eminmaxForget_isOpfibered`, `instIsOpfiberedEMinmaxForget`, and
  `eminmaxBifibration_nondegenerate_witness`.
-/

@[expose] public section

open CategoryTheory Convexity

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

universe u v u₁ u₂ u₃

section ForgetfulFunctor

/-- The forgetful functor
$\overline{\mathsf{Minmax}} \to \mathsf{Set}^\Delta \times \mathsf{Set}^{\Delta,\mathrm{op}}$
(Proposition `efr-0023` / Remark `efr-002Q`). -/
def eminmaxForget : EMinmaxObj.{u, u} ⥤ ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ where
  obj M := (⟨M.primal, M.instPrimal⟩, Opposite.op ⟨M.dual, M.instDual⟩)
  map f := (f.fwd, Opposite.op f.bwd)

private lemma isStronglyCartesian_of_universal {M₁ M₂ : EMinmaxObj.{u, u}}
    (φ₀ : M₁ ⟶ M₂)
    (hcart : ∀ {a' : EMinmaxObj.{u, u}} (ψ : a' ⟶ M₂)
      (h : ConvexSpace.AffineMap ℝ a'.primal M₁.primal)
      (g : ConvexSpace.AffineMap ℝ M₁.dual a'.dual),
      φ₀.fwd.comp h = ψ.fwd → g.comp φ₀.bwd = ψ.bwd →
      ∃! ψ' : a' ⟶ M₁, ψ'.fwd = h ∧ ψ'.bwd = g) :
    eminmaxForget.IsStronglyCartesian (eminmaxForget.map φ₀) φ₀ where
  universal_property' {a'} g ψ' hlift := by
    have hcomp : g ≫ eminmaxForget.map φ₀ = eminmaxForget.map ψ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ eminmaxForget _ _ _ ψ' hlift
    have hfwd : φ₀.fwd.comp (ConvexSpaceObj.toAffineMap g.1) = ψ'.fwd :=
      ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun
        (congr_arg (fun m : eminmaxForget.obj a' ⟶ eminmaxForget.obj M₂ ↦
          ConvexSpaceObj.toAffineMap m.1) hcomp) z)
    have hbwd : (ConvexSpaceObj.toAffineMap g.2.unop).comp φ₀.bwd = ψ'.bwd :=
      ConvexSpace.AffineMap.ext (funext fun b ↦ DFunLike.congr_fun
        (congr_arg (fun m : eminmaxForget.obj a' ⟶ eminmaxForget.obj M₂ ↦
          ConvexSpaceObj.toAffineMap m.2.unop) hcomp) b)
    obtain ⟨χ, ⟨hχ1, hχ2⟩, huniq⟩ := hcart ψ'
      (ConvexSpaceObj.toAffineMap g.1) (ConvexSpaceObj.toAffineMap g.2.unop) hfwd hbwd
    have hmap : eminmaxForget.map χ = g :=
      Prod.ext (ConvexSpaceObj.hom_ext fun z ↦ DFunLike.congr_fun hχ1 z)
        (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun y ↦ DFunLike.congr_fun hχ2 y))
    refine ⟨χ, ⟨hmap ▸ Functor.IsHomLift.map χ, EMinmaxHom.ext
      (ConvexSpace.AffineMap.ext (funext fun z ↦
        (congr_arg φ₀.fwd (DFunLike.congr_fun hχ1 z)).trans (DFunLike.congr_fun hfwd z)))
      (ConvexSpace.AffineMap.ext (funext fun b ↦
        (DFunLike.congr_fun hχ2 (φ₀.bwd b)).trans (DFunLike.congr_fun hbwd b)))⟩,
      fun χ' ⟨hlift', _⟩ ↦ ?_⟩
    have heq' := @IsHomLift.eq_of_isHomLift _ _ _ _ eminmaxForget _ _ _ χ' hlift'
    exact huniq χ'
      ⟨ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun
          (congr_arg (fun m : eminmaxForget.obj a' ⟶ eminmaxForget.obj M₁ ↦
            ConvexSpaceObj.toAffineMap m.1) heq'.symm) z),
        ConvexSpace.AffineMap.ext (funext fun y ↦ DFunLike.congr_fun
          (congr_arg (fun m : eminmaxForget.obj a' ⟶ eminmaxForget.obj M₁ ↦
            ConvexSpaceObj.toAffineMap m.2.unop) heq'.symm) y)⟩

private lemma isStronglyCocartesian_of_universal {M₁ M₂ : EMinmaxObj.{u, u}}
    (φ₀ : M₁ ⟶ M₂)
    (hcocart : ∀ {b' : EMinmaxObj.{u, u}} (ψ : M₁ ⟶ b')
      (h : ConvexSpace.AffineMap ℝ M₂.primal b'.primal)
      (g : ConvexSpace.AffineMap ℝ b'.dual M₂.dual),
      h.comp φ₀.fwd = ψ.fwd → φ₀.bwd.comp g = ψ.bwd →
      ∃! ψ' : M₂ ⟶ b', ψ'.fwd = h ∧ ψ'.bwd = g) :
    eminmaxForget.IsStronglyCocartesian (eminmaxForget.map φ₀) φ₀ where
  universal_property' {b'} g ψ' hlift := by
    have hcomp : eminmaxForget.map φ₀ ≫ g = eminmaxForget.map ψ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ eminmaxForget _ _ _ ψ' hlift
    have hfwd : (ConvexSpaceObj.toAffineMap g.1).comp φ₀.fwd = ψ'.fwd :=
      ConvexSpace.AffineMap.ext (funext fun x ↦ DFunLike.congr_fun
        (congr_arg (fun m : eminmaxForget.obj M₁ ⟶ eminmaxForget.obj b' ↦
          ConvexSpaceObj.toAffineMap m.1) hcomp) x)
    have hbwd : φ₀.bwd.comp (ConvexSpaceObj.toAffineMap g.2.unop) = ψ'.bwd :=
      ConvexSpace.AffineMap.ext (funext fun c ↦ DFunLike.congr_fun
        (congr_arg (fun m : eminmaxForget.obj M₁ ⟶ eminmaxForget.obj b' ↦
          ConvexSpaceObj.toAffineMap m.2.unop) hcomp) c)
    obtain ⟨χ, ⟨hχ1, hχ2⟩, huniq⟩ := hcocart ψ'
      (ConvexSpaceObj.toAffineMap g.1) (ConvexSpaceObj.toAffineMap g.2.unop) hfwd hbwd
    have hmap : eminmaxForget.map χ = g :=
      Prod.ext (ConvexSpaceObj.hom_ext fun y ↦ DFunLike.congr_fun hχ1 y)
        (Quiver.Hom.unop_inj (ConvexSpaceObj.hom_ext fun c ↦ DFunLike.congr_fun hχ2 c))
    refine ⟨χ, ⟨hmap ▸ Functor.IsHomLift.map χ, EMinmaxHom.ext
      (ConvexSpace.AffineMap.ext (funext fun x ↦
        (DFunLike.congr_fun hχ1 (φ₀.fwd x)).trans (DFunLike.congr_fun hfwd x)))
      (ConvexSpace.AffineMap.ext (funext fun c ↦
        (congr_arg φ₀.bwd (DFunLike.congr_fun hχ2 c)).trans (DFunLike.congr_fun hbwd c)))⟩,
      fun χ' ⟨hlift', _⟩ ↦ ?_⟩
    have heq' := @IsHomLift.eq_of_isHomLift _ _ _ _ eminmaxForget _ _ _ χ' hlift'
    exact huniq χ'
      ⟨ConvexSpace.AffineMap.ext (funext fun y ↦ DFunLike.congr_fun
          (congr_arg (fun m : eminmaxForget.obj M₂ ⟶ eminmaxForget.obj b' ↦
            ConvexSpaceObj.toAffineMap m.1) heq'.symm) y),
        ConvexSpace.AffineMap.ext (funext fun c ↦ DFunLike.congr_fun
          (congr_arg (fun m : eminmaxForget.obj M₂ ⟶ eminmaxForget.obj b' ↦
            ConvexSpaceObj.toAffineMap m.2.unop) heq'.symm) c)⟩

end ForgetfulFunctor

section LeftReparametrization

/-- Reindexing along a forward affine map $\phi : X \to Y$ constructs the Cartesian lift
$(X, A, (x, a) \mapsto L'(\phi(x), a))$ in $\overline{\mathsf{Minmax}}$
(Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
@[simps]
def EMinmaxProblem.reparamLeft {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y) (L' : EMinmaxProblem Y A) :
    EMinmaxProblem X A where
  payoff p := L'.payoff (φ p.1, p.2)
  convex_left a := (L'.convex_left a).comp_affine φ.isAffineMap
  concave_right x := L'.concave_right (φ x)

/-- Canonical Cartesian lift morphism $(\phi, \mathrm{id}_A) : \phi^* L' \to L'$ in
$\overline{\mathsf{Minmax}}$ (Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
@[simps]
def EMinmaxProblem.reparamLeftHom {X Y A : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y) (L' : EMinmaxProblem Y A) :
    EMinmaxHom (L'.reparamLeft φ) L' where
  fwd := φ
  bwd := ConvexSpace.AffineMap.id A
  payoff_le _ _ := le_rfl

/-- Universal Cartesian property of `EMinmaxProblem.reparamLeftHom`
(Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCartesian_reparamLeft {X Y A : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ Y] [ConvexSpace ℝ A] (φ : ConvexSpace.AffineMap ℝ X Y)
    (L' : EMinmaxProblem Y A) :
    ∀ {Z B : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : EMinmaxProblem Z B} (ψ : EMinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A B),
      φ.comp h = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : EMinmaxHom K (L'.reparamLeft φ), ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z B _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun z a ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  have h1 := DFunLike.congr_fun hfwd z
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  rw [EMinmaxProblem.reparamLeft_payoff, h1, hbwd]
  exact ψ.payoff_le z a

/-- Full `iff` characterization of Cartesian forwards morphisms
$(\phi, \mathrm{id}_A) : (X, A, L) \to (Y, A, L')$ in $\overline{\mathsf{Minmax}}$
(Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCartesian_forwards_iff {X : Type u₁} {Y : Type u₂} {A : Type u₃}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ A]
    (φ : ConvexSpace.AffineMap ℝ X Y) (L : EMinmaxProblem X A) (L' : EMinmaxProblem Y A)
    (hφ : ∀ (x : X) (a : A), L'.payoff (φ x, a) ≤ L.payoff (x, a)) :
    (∀ {Z : Type u₁} {B : Type u₃} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : EMinmaxProblem Z B} (ψ : EMinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A B),
      φ.comp h = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : EMinmaxHom K L, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (x : X) (a : A), L.payoff (x, a) = L'.payoff (φ x, a) := by
  constructor
  · intro hcart x a
    obtain ⟨ψ', ⟨hf', hb'⟩, _⟩ := hcart (L'.reparamLeftHom φ)
      (ConvexSpace.AffineMap.id X) (ConvexSpace.AffineMap.id A) rfl rfl
    exact le_antisymm (by have hp := ψ'.payoff_le x a; rwa [hf', hb'] at hp) (hφ x a)
  · intro hL Z B _ _ K ψ h g hfwd hbwd
    refine ⟨⟨h, g, fun z a ↦ ?_⟩, ⟨rfl, rfl⟩,
      fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
    have h1 := DFunLike.congr_fun hfwd z
    simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
    rw [hL, h1, hbwd]
    exact ψ.payoff_le z a

/-- Bundled Cartesian lift of `M : EMinmaxObj` along a forward morphism
`φ : X ⟶ ⟨M.primal, M.instPrimal⟩` (Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
def EMinmaxObj.reparamLeft (X : ConvexSpaceObj.{u}) (M : EMinmaxObj.{u, v})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) : EMinmaxObj.{u, v} where
  primal := X.carrier
  dual := M.dual
  instPrimal := X.instConvex
  instDual := M.instDual
  problem := M.problem.reparamLeft (ConvexSpaceObj.toAffineMap φ)

/-- Canonical Cartesian lift morphism `reparamLeft X M φ ⟶ M` over `(φ, 𝟙 _)`
(Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
def EMinmaxObj.reparamLeftHom (X : ConvexSpaceObj.{u}) (M : EMinmaxObj.{u, v})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) : EMinmaxObj.reparamLeft X M φ ⟶ M :=
  M.problem.reparamLeftHom (ConvexSpaceObj.toAffineMap φ)

/-- Image of `EMinmaxObj.reparamLeftHom` under `eminmaxForget`. -/
@[simp]
lemma EMinmaxObj.eminmaxForget_map_reparamLeftHom (X : ConvexSpaceObj.{u}) (M : EMinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    eminmaxForget.map (EMinmaxObj.reparamLeftHom X M φ) =
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u}))) := rfl

/-- Scoped `IsHomLift` instance for `EMinmaxObj.reparamLeftHom`. -/
scoped instance (X : ConvexSpaceObj.{u}) (M : EMinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    eminmaxForget.IsHomLift
      (R := (X, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (EMinmaxObj.reparamLeftHom X M φ) :=
  Functor.IsHomLift.map (EMinmaxObj.reparamLeftHom X M φ)

/-- `EMinmaxObj.reparamLeftHom` is strongly Cartesian over `eminmaxForget`
(Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
theorem EMinmaxObj.isStronglyCartesian_reparamLeftHom (X : ConvexSpaceObj.{u})
    (M : EMinmaxObj.{u, u}) (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    eminmaxForget.IsStronglyCartesian
      (R := (X, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (EMinmaxObj.reparamLeftHom X M φ) :=
  isStronglyCartesian_of_universal (EMinmaxObj.reparamLeftHom X M φ)
    fun ψ h g hfwd hbwd ↦ by
      dsimp only [EMinmaxObj.reparamLeftHom, EMinmaxProblem.reparamLeftHom_fwd,
        EMinmaxProblem.reparamLeftHom_bwd] at hfwd hbwd
      exact EMinmaxProblem.isCartesian_reparamLeft (ConvexSpaceObj.toAffineMap φ) M.problem ψ h g
        hfwd (ConvexSpace.AffineMap.ext (funext fun y ↦ DFunLike.congr_fun hbwd y))

/-- `EMinmaxObj.reparamLeftHom` is Cartesian over `eminmaxForget`
(Proposition `efr-0023` (1) / Remark `efr-002Q`). -/
theorem EMinmaxObj.isCartesian_reparamLeftHom (X : ConvexSpaceObj.{u}) (M : EMinmaxObj.{u, u})
    (φ : X ⟶ ⟨M.primal, M.instPrimal⟩) :
    eminmaxForget.IsCartesian
      (R := (X, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (EMinmaxObj.reparamLeftHom X M φ) :=
  let _ := EMinmaxObj.isStronglyCartesian_reparamLeftHom X M φ
  inferInstance

end LeftReparametrization

section RightReparametrization

/-- Reindexing along a backward affine map $\phi : B \to A$ constructs the coCartesian lift
$(X, B, (x, b) \mapsto L(x, \phi(b)))$ in $\overline{\mathsf{Minmax}}$
(Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
@[simps]
def EMinmaxProblem.reparamRight {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A) (L : EMinmaxProblem X A) :
    EMinmaxProblem X B where
  payoff p := L.payoff (p.1, φ p.2)
  convex_left b := L.convex_left (φ b)
  concave_right x := (L.concave_right x).comp_affine φ.isAffineMap

/-- Canonical coCartesian lift morphism $(\mathrm{id}_X, \phi) : L \to \phi_* L$ in
$\overline{\mathsf{Minmax}}$ (Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
@[simps]
def EMinmaxProblem.reparamRightHom {X A B : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A) (L : EMinmaxProblem X A) :
    EMinmaxHom L (L.reparamRight φ) where
  fwd := ConvexSpace.AffineMap.id X
  bwd := φ
  payoff_le _ _ := le_rfl

/-- Universal coCartesian property of `EMinmaxProblem.reparamRightHom`
(Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCoCartesian_reparamRight {X A B : Type*} [ConvexSpace ℝ X]
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] (φ : ConvexSpace.AffineMap ℝ B A)
    (L : EMinmaxProblem X A) :
    ∀ {Z C : Type*} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : EMinmaxProblem Z C} (ψ : EMinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ X Z) (g : ConvexSpace.AffineMap ℝ C B),
      h = ψ.fwd → φ.comp g = ψ.bwd →
      ∃! ψ' : EMinmaxHom (L.reparamRight φ) K, ψ'.fwd = h ∧ ψ'.bwd = g := by
  intro Z C _ _ K ψ h g hfwd hbwd
  refine ⟨⟨h, g, fun x c ↦ ?_⟩, ⟨rfl, rfl⟩,
    fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
  have h1 := DFunLike.congr_fun hbwd c
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
  rw [EMinmaxProblem.reparamRight_payoff, hfwd, h1]
  exact ψ.payoff_le x c

/-- Full `iff` characterization of coCartesian backwards morphisms
$(\mathrm{id}_X, \phi) : (X, A, L) \to (X, B, L')$ in $\overline{\mathsf{Minmax}}$
(Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCoCartesian_backwards_iff {X : Type u₁} {A : Type u₂} {B : Type u₃}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (φ : ConvexSpace.AffineMap ℝ B A) (L : EMinmaxProblem X A) (L' : EMinmaxProblem X B)
    (hφ : ∀ (x : X) (b : B), L'.payoff (x, b) ≤ L.payoff (x, φ b)) :
    (∀ {Z : Type u₁} {C : Type u₃} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : EMinmaxProblem Z C} (ψ : EMinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ X Z) (g : ConvexSpace.AffineMap ℝ C B),
      h = ψ.fwd → φ.comp g = ψ.bwd →
      ∃! ψ' : EMinmaxHom L' K, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (x : X) (b : B), L'.payoff (x, b) = L.payoff (x, φ b) := by
  constructor
  · intro hcocart x b
    obtain ⟨ψ', ⟨hf', hb'⟩, _⟩ := hcocart (L.reparamRightHom φ)
      (ConvexSpace.AffineMap.id X) (ConvexSpace.AffineMap.id B) rfl rfl
    exact le_antisymm (hφ x b) (by have hp := ψ'.payoff_le x b; rwa [hf', hb'] at hp)
  · intro hL' Z C _ _ K ψ h g hfwd hbwd
    refine ⟨⟨h, g, fun x c ↦ ?_⟩, ⟨rfl, rfl⟩,
      fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
    have h1 := DFunLike.congr_fun hbwd c
    simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
    rw [hL', hfwd, h1]
    exact ψ.payoff_le x c

/-- Bundled coCartesian lift of `M : EMinmaxObj` along a backward morphism
`φ : B ⟶ ⟨M.dual, M.instDual⟩` (Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
def EMinmaxObj.reparamRight (M : EMinmaxObj.{u, v}) (B : ConvexSpaceObj.{v})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) : EMinmaxObj.{u, v} where
  primal := M.primal
  dual := B.carrier
  instPrimal := M.instPrimal
  instDual := B.instConvex
  problem := M.problem.reparamRight (ConvexSpaceObj.toAffineMap φ)

/-- Canonical coCartesian lift morphism `M ⟶ reparamRight M B φ` over `(𝟙 _, Opposite.op φ)`
(Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
def EMinmaxObj.reparamRightHom (M : EMinmaxObj.{u, v}) (B : ConvexSpaceObj.{v})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) : M ⟶ EMinmaxObj.reparamRight M B φ :=
  M.problem.reparamRightHom (ConvexSpaceObj.toAffineMap φ)

/-- Image of `EMinmaxObj.reparamRightHom` under `eminmaxForget`. -/
@[simp]
lemma EMinmaxObj.eminmaxForget_map_reparamRightHom (M : EMinmaxObj.{u, u}) (B : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    eminmaxForget.map (EMinmaxObj.reparamRightHom M B φ) =
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ) := rfl

/-- Scoped `IsHomLift` instance for `EMinmaxObj.reparamRightHom`. -/
scoped instance (M : EMinmaxObj.{u, u}) (B : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    eminmaxForget.IsHomLift
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op B))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (EMinmaxObj.reparamRightHom M B φ) :=
  Functor.IsHomLift.map (EMinmaxObj.reparamRightHom M B φ)

/-- `EMinmaxObj.reparamRightHom` is strongly coCartesian over `eminmaxForget`
(Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
theorem EMinmaxObj.isStronglyCocartesian_reparamRightHom (M : EMinmaxObj.{u, u})
    (B : ConvexSpaceObj.{u}) (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    eminmaxForget.IsStronglyCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op B))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (EMinmaxObj.reparamRightHom M B φ) :=
  isStronglyCocartesian_of_universal (EMinmaxObj.reparamRightHom M B φ)
    fun ψ h g hfwd hbwd ↦ by
      dsimp only [EMinmaxObj.reparamRightHom, EMinmaxProblem.reparamRightHom_fwd,
        EMinmaxProblem.reparamRightHom_bwd] at hfwd hbwd
      exact EMinmaxProblem.isCoCartesian_reparamRight (ConvexSpaceObj.toAffineMap φ) M.problem ψ h g
        (ConvexSpace.AffineMap.ext (funext fun x ↦ DFunLike.congr_fun hfwd x)) hbwd

/-- `EMinmaxObj.reparamRightHom` is coCartesian over `eminmaxForget`
(Proposition `efr-0023` (4) / Remark `efr-002Q`). -/
theorem EMinmaxObj.isCocartesian_reparamRightHom (M : EMinmaxObj.{u, u}) (B : ConvexSpaceObj.{u})
    (φ : B ⟶ ⟨M.dual, M.instDual⟩) :
    eminmaxForget.IsCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op B))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (EMinmaxObj.reparamRightHom M B φ) :=
  let _ := EMinmaxObj.isStronglyCocartesian_reparamRightHom M B φ
  inferInstance

end RightReparametrization

section UnconditionalPushforwardAndPullback

/-- Full unconditional `iff` characterization of coCartesian forwards morphisms
$(\phi, \mathrm{id}_A) : (X, A, L) \to (Y, A, L')$ in $\overline{\mathsf{Minmax}}$
(Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCoCartesian_forwards_iff {X : Type u₁} {Y : Type u₂} {A : Type u₃}
    [ConvexSpace ℝ X] [ConvexSpace ℝ Y] [ConvexSpace ℝ A]
    (φ : ConvexSpace.AffineMap ℝ X Y) (L : EMinmaxProblem X A) (L' : EMinmaxProblem Y A)
    (hφ : ∀ (x : X) (a : A), L'.payoff (φ x, a) ≤ L.payoff (x, a)) :
    (∀ {Z : Type u₂} {B : Type u₃} [ConvexSpace ℝ Z] [ConvexSpace ℝ B]
      {K : EMinmaxProblem Z B} (ψ : EMinmaxHom L K)
      (h : ConvexSpace.AffineMap ℝ Y Z) (g : ConvexSpace.AffineMap ℝ B A),
      h.comp φ = ψ.fwd → g = ψ.bwd →
      ∃! ψ' : EMinmaxHom L' K, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (y : Y) (a : A),
        L'.payoff (y, a) = ⨅ x : {x : X // φ x = y}, L.payoff (x.1, a) := by
  constructor
  · intro hcocart y a
    obtain ⟨ψ', ⟨hf', hb'⟩, _⟩ := hcocart (L.pushForwardsUncondHom φ)
      (ConvexSpace.AffineMap.id Y) (ConvexSpace.AffineMap.id A) rfl rfl
    refine le_antisymm (le_iInf fun ⟨x, hx⟩ ↦ hx ▸ hφ x a) ?_
    have hp := ψ'.payoff_le y a
    rwa [hf', hb', EMinmaxProblem.pushForwardsUncond_payoff] at hp
  · intro hL' Z B _ _ K ψ h g hfwd hbwd
    refine ⟨⟨h, g, fun y b ↦ ?_⟩, ⟨rfl, rfl⟩,
      fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
    rw [hL' y (g b)]
    refine le_iInf fun ⟨x, hx⟩ ↦ ?_
    have h1 := DFunLike.congr_fun hfwd x
    simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
    have hx' : φ x = y := hx
    change K.payoff (h y, b) ≤ L.payoff (x, g b)
    rw [← hx', h1, hbwd]
    exact ψ.payoff_le x b

/-- Full unconditional `iff` characterization of Cartesian backwards morphisms
$(\mathrm{id}_X, \phi) : (X, A, L) \to (X, B, L')$ in $\overline{\mathsf{Minmax}}$
(Proposition `efr-0023` (3), supremum repair / Remark `efr-002Q`). -/
theorem EMinmaxProblem.isCartesian_backwards_iff {X : Type u₁} {A : Type u₂} {B : Type u₃}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (φ : ConvexSpace.AffineMap ℝ B A) (L : EMinmaxProblem X A) (L' : EMinmaxProblem X B)
    (hφ : ∀ (x : X) (b : B), L'.payoff (x, b) ≤ L.payoff (x, φ b)) :
    (∀ {Z : Type u₁} {C : Type u₂} [ConvexSpace ℝ Z] [ConvexSpace ℝ C]
      {K : EMinmaxProblem Z C} (ψ : EMinmaxHom K L')
      (h : ConvexSpace.AffineMap ℝ Z X) (g : ConvexSpace.AffineMap ℝ A C),
      h = ψ.fwd → g.comp φ = ψ.bwd →
      ∃! ψ' : EMinmaxHom K L, ψ'.fwd = h ∧ ψ'.bwd = g) ↔
      ∀ (x : X) (a : A),
        L.payoff (x, a) = ⨆ b : {b : B // φ b = a}, L'.payoff (x, b.1) := by
  constructor
  · intro hcart x a
    obtain ⟨ψ', ⟨hf', hb'⟩, _⟩ := hcart (L'.pullBackwardsUncondHom φ)
      (ConvexSpace.AffineMap.id X) (ConvexSpace.AffineMap.id A) rfl rfl
    refine le_antisymm ?_ (iSup_le fun ⟨b, hb⟩ ↦ hb ▸ hφ x b)
    have hp := ψ'.payoff_le x a
    rwa [hf', hb', EMinmaxProblem.pullBackwardsUncond_payoff] at hp
  · intro hL Z C _ _ K ψ h g hfwd hbwd
    refine ⟨⟨h, g, fun z a ↦ ?_⟩, ⟨rfl, rfl⟩,
      fun ψ'' ⟨hf'', hb''⟩ ↦ EMinmaxHom.ext hf'' hb''⟩
    rw [hL (h z) a]
    refine iSup_le fun ⟨b, hb⟩ ↦ ?_
    have h1 := DFunLike.congr_fun hbwd b
    simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply] at h1
    have hb' : φ b = a := hb
    change L'.payoff (h z, b) ≤ K.payoff (z, g a)
    rw [hfwd, ← hb', h1]
    exact ψ.payoff_le z b

/-- Bundled unconditional coCartesian lift of `M : EMinmaxObj` along any forward morphism
`φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y` (Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
noncomputable def EMinmaxObj.pushForwardsUncond (M : EMinmaxObj.{u, v}) (Y : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) : EMinmaxObj.{u, v} where
  primal := Y.carrier
  dual := M.dual
  instPrimal := Y.instConvex
  instDual := M.instDual
  problem := M.problem.pushForwardsUncond (ConvexSpaceObj.toAffineMap φ)

/-- Canonical unconditional coCartesian lift morphism `M ⟶ pushForwardsUncond M Y φ` over
`(φ, 𝟙 _)` (Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
noncomputable def EMinmaxObj.pushForwardsUncondHom (M : EMinmaxObj.{u, v})
    (Y : ConvexSpaceObj.{u}) (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) :
    M ⟶ EMinmaxObj.pushForwardsUncond M Y φ :=
  M.problem.pushForwardsUncondHom (ConvexSpaceObj.toAffineMap φ)

/-- Image of `EMinmaxObj.pushForwardsUncondHom` under `eminmaxForget`. -/
@[simp]
lemma EMinmaxObj.eminmaxForget_map_pushForwardsUncondHom (M : EMinmaxObj.{u, u})
    (Y : ConvexSpaceObj.{u}) (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) :
    eminmaxForget.map (EMinmaxObj.pushForwardsUncondHom M Y φ) =
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u}))) := rfl

/-- Scoped `IsHomLift` instance for `EMinmaxObj.pushForwardsUncondHom`. -/
scoped instance (M : EMinmaxObj.{u, u}) (Y : ConvexSpaceObj.{u})
    (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) :
    eminmaxForget.IsHomLift
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (EMinmaxObj.pushForwardsUncondHom M Y φ) :=
  Functor.IsHomLift.map (EMinmaxObj.pushForwardsUncondHom M Y φ)

/-- `EMinmaxObj.pushForwardsUncondHom` is strongly coCartesian over `eminmaxForget`
(Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
theorem EMinmaxObj.isStronglyCocartesian_pushForwardsUncondHom (M : EMinmaxObj.{u, u})
    (Y : ConvexSpaceObj.{u}) (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) :
    eminmaxForget.IsStronglyCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (EMinmaxObj.pushForwardsUncondHom M Y φ) :=
  isStronglyCocartesian_of_universal (EMinmaxObj.pushForwardsUncondHom M Y φ)
    fun ψ h g hfwd hbwd ↦ by
      dsimp only [EMinmaxObj.pushForwardsUncondHom, EMinmaxProblem.pushForwardsUncondHom_fwd,
        EMinmaxProblem.pushForwardsUncondHom_bwd] at hfwd hbwd
      exact EMinmaxProblem.isCoCartesian_pushForwardsUncond (ConvexSpaceObj.toAffineMap φ) M.problem
        ψ h g hfwd (ConvexSpace.AffineMap.ext (funext fun c ↦ DFunLike.congr_fun hbwd c))

/-- `EMinmaxObj.pushForwardsUncondHom` is coCartesian over `eminmaxForget`
(Proposition `efr-0023` (2) / Remark `efr-002Q`). -/
theorem EMinmaxObj.isCocartesian_pushForwardsUncondHom (M : EMinmaxObj.{u, u})
    (Y : ConvexSpaceObj.{u}) (φ : ⟨M.primal, M.instPrimal⟩ ⟶ Y) :
    eminmaxForget.IsCocartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (S := (Y, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (φ, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (EMinmaxObj.pushForwardsUncondHom M Y φ) :=
  let _ := EMinmaxObj.isStronglyCocartesian_pushForwardsUncondHom M Y φ
  inferInstance

/-- Bundled unconditional Cartesian lift of `M : EMinmaxObj` along any backward morphism
`φ : ⟨M.dual, M.instDual⟩ ⟶ A` (Proposition `efr-0023` (3) supremum repair / Remark `efr-002Q`).
-/
noncomputable def EMinmaxObj.pullBackwardsUncond (A : ConvexSpaceObj.{v}) (M : EMinmaxObj.{u, v})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A) : EMinmaxObj.{u, v} where
  primal := M.primal
  dual := A.carrier
  instPrimal := M.instPrimal
  instDual := A.instConvex
  problem := M.problem.pullBackwardsUncond (ConvexSpaceObj.toAffineMap φ)

/-- Canonical unconditional Cartesian lift morphism `pullBackwardsUncond A M φ ⟶ M` over
`(𝟙 _, Opposite.op φ)` (Proposition `efr-0023` (3) supremum repair / Remark `efr-002Q`). -/
noncomputable def EMinmaxObj.pullBackwardsUncondHom (A : ConvexSpaceObj.{v})
    (M : EMinmaxObj.{u, v}) (φ : ⟨M.dual, M.instDual⟩ ⟶ A) :
    EMinmaxObj.pullBackwardsUncond A M φ ⟶ M :=
  M.problem.pullBackwardsUncondHom (ConvexSpaceObj.toAffineMap φ)

/-- Image of `EMinmaxObj.pullBackwardsUncondHom` under `eminmaxForget`. -/
@[simp]
lemma EMinmaxObj.eminmaxForget_map_pullBackwardsUncondHom (A : ConvexSpaceObj.{u})
    (M : EMinmaxObj.{u, u}) (φ : ⟨M.dual, M.instDual⟩ ⟶ A) :
    eminmaxForget.map (EMinmaxObj.pullBackwardsUncondHom A M φ) =
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}),
        (Opposite.op φ : Opposite.op A ⟶
          Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u}))) := rfl

/-- Scoped `IsHomLift` instance for `EMinmaxObj.pullBackwardsUncondHom`. -/
scoped instance (A : ConvexSpaceObj.{u}) (M : EMinmaxObj.{u, u})
    (φ : ⟨M.dual, M.instDual⟩ ⟶ A) :
    eminmaxForget.IsHomLift
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op A))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (EMinmaxObj.pullBackwardsUncondHom A M φ) :=
  Functor.IsHomLift.map (EMinmaxObj.pullBackwardsUncondHom A M φ)

/-- `EMinmaxObj.pullBackwardsUncondHom` is strongly Cartesian over `eminmaxForget`
(Proposition `efr-0023` (3) supremum repair / Remark `efr-002Q`). -/
theorem EMinmaxObj.isStronglyCartesian_pullBackwardsUncondHom (A : ConvexSpaceObj.{u})
    (M : EMinmaxObj.{u, u}) (φ : ⟨M.dual, M.instDual⟩ ⟶ A) :
    eminmaxForget.IsStronglyCartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op A))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (EMinmaxObj.pullBackwardsUncondHom A M φ) :=
  isStronglyCartesian_of_universal (EMinmaxObj.pullBackwardsUncondHom A M φ)
    fun ψ h g hfwd hbwd ↦ by
      dsimp only [EMinmaxObj.pullBackwardsUncondHom, EMinmaxProblem.pullBackwardsUncondHom_fwd,
        EMinmaxProblem.pullBackwardsUncondHom_bwd] at hfwd hbwd
      exact EMinmaxProblem.isCartesian_pullBackwardsUncond (ConvexSpaceObj.toAffineMap φ) M.problem
        ψ h g (ConvexSpace.AffineMap.ext (funext fun z ↦ DFunLike.congr_fun hfwd z)) hbwd

/-- `EMinmaxObj.pullBackwardsUncondHom` is Cartesian over `eminmaxForget`
(Proposition `efr-0023` (3) supremum repair / Remark `efr-002Q`). -/
theorem EMinmaxObj.isCartesian_pullBackwardsUncondHom (A : ConvexSpaceObj.{u})
    (M : EMinmaxObj.{u, u}) (φ : ⟨M.dual, M.instDual⟩ ⟶ A) :
    eminmaxForget.IsCartesian
      (R := (⟨M.primal, M.instPrimal⟩, Opposite.op A))
      (S := (⟨M.primal, M.instPrimal⟩, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
      (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), Opposite.op φ)
      (EMinmaxObj.pullBackwardsUncondHom A M φ) :=
  let _ := EMinmaxObj.isStronglyCartesian_pullBackwardsUncondHom A M φ
  inferInstance

end UnconditionalPushforwardAndPullback

section Bifibration

/-- The forgetful functor
`eminmaxForget : EMinmaxObj.{u, u} ⥤ ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ`
is a Grothendieck fibration (`IsFibered`) (Proposition `efr-0023` / Remark `efr-002Q`). -/
theorem eminmaxForget_isFibered : eminmaxForget.{u}.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun M R f ↦ ?_
  let M₁ := EMinmaxObj.pullBackwardsUncond R.2.unop M f.2.unop
  let φ₁ : M₁ ⟶ M := EMinmaxObj.pullBackwardsUncondHom R.2.unop M f.2.unop
  let f₁ : (⟨M.primal, M.instPrimal⟩, R.2) ⟶ eminmaxForget.obj M :=
    (𝟙 (⟨M.primal, M.instPrimal⟩ : ConvexSpaceObj.{u}), f.2)
  have h₁ : eminmaxForget.IsStronglyCartesian f₁ φ₁ :=
    EMinmaxObj.isStronglyCartesian_pullBackwardsUncondHom R.2.unop M f.2.unop
  let M₂ := EMinmaxObj.reparamLeft R.1 M₁ f.1
  let φ₂ : M₂ ⟶ M₁ := EMinmaxObj.reparamLeftHom R.1 M₁ f.1
  let f₂ : R ⟶ (⟨M.primal, M.instPrimal⟩, R.2) := (f.1, 𝟙 R.2)
  have h₂ : eminmaxForget.IsStronglyCartesian f₂ φ₂ :=
    EMinmaxObj.isStronglyCartesian_reparamLeftHom R.1 M₁ f.1
  have hfac : f₂ ≫ f₁ = f := Prod.ext (Category.comp_id f.1) (Category.id_comp f.2)
  have hcomp : eminmaxForget.IsStronglyCartesian (f₂ ≫ f₁) (φ₂ ≫ φ₁) :=
    Functor.IsStronglyCartesian.comp eminmaxForget
  exact ⟨M₂, φ₂ ≫ φ₁, hfac ▸ hcomp⟩

/-- Scoped `IsFibered` instance for `eminmaxForget`. -/
scoped instance instIsFiberedEMinmaxForget : eminmaxForget.{u}.IsFibered :=
  eminmaxForget_isFibered

/-- The forgetful functor
`eminmaxForget : EMinmaxObj.{u, u} ⥤ ConvexSpaceObj.{u} × ConvexSpaceObj.{u}ᵒᵖ`
is a Grothendieck opfibration (`IsOpfibered`) (Proposition `efr-0023` / Remark `efr-002Q`). -/
theorem eminmaxForget_isOpfibered : eminmaxForget.{u}.IsOpfibered := by
  refine Functor.IsOpfibered.of_exists_isStronglyCocartesian fun M S f ↦ ?_
  let M₁ := EMinmaxObj.pushForwardsUncond M S.1 f.1
  let φ₁ : M ⟶ M₁ := EMinmaxObj.pushForwardsUncondHom M S.1 f.1
  let f₁ : eminmaxForget.obj M ⟶
      (S.1, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})) :=
    (f.1, 𝟙 (Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})))
  have h₁ : eminmaxForget.IsStronglyCocartesian f₁ φ₁ :=
    EMinmaxObj.isStronglyCocartesian_pushForwardsUncondHom M S.1 f.1
  let M₂ := EMinmaxObj.reparamRight M₁ S.2.unop f.2.unop
  let φ₂ : M₁ ⟶ M₂ := EMinmaxObj.reparamRightHom M₁ S.2.unop f.2.unop
  let f₂ : (S.1, Opposite.op (⟨M.dual, M.instDual⟩ : ConvexSpaceObj.{u})) ⟶ S :=
    (𝟙 S.1, f.2)
  have h₂ : eminmaxForget.IsStronglyCocartesian f₂ φ₂ :=
    EMinmaxObj.isStronglyCocartesian_reparamRightHom M₁ S.2.unop f.2.unop
  have hfac : f₁ ≫ f₂ = f := Prod.ext (Category.comp_id f.1) (Category.id_comp f.2)
  have hcomp : eminmaxForget.IsStronglyCocartesian (f₁ ≫ f₂) (φ₁ ≫ φ₂) :=
    Functor.IsStronglyCocartesian.comp eminmaxForget
  exact ⟨M₂, φ₁ ≫ φ₂, hfac ▸ hcomp⟩

/-- Scoped `IsOpfibered` instance for `eminmaxForget`. -/
scoped instance instIsOpfiberedEMinmaxForget : eminmaxForget.{u}.IsOpfibered :=
  eminmaxForget_isOpfibered

end Bifibration

section Witness

/-- Non-degenerate witness showing that `eminmaxForget` admits both Cartesian and coCartesian
lifts even for the unbounded linear payoff $L(x, *) = x$ over $\mathbb{R} \to *$, where the
real-valued infimum does not exist in $\mathbb{R}$ and the extended-real pushforward equals
$\bot \in \overline{\mathbb{R}}$ (and dually the pullback of $L^*$ equals $\top$). -/
theorem eminmaxBifibration_nondegenerate_witness :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ PUnit.{1} := instConvexSpacePUnit
    let X : ConvexSpaceObj.{0} := ⟨ℝ, ConvexSpace.ofModule⟩
    let P : ConvexSpaceObj.{0} := ⟨PUnit.{1}, instConvexSpacePUnit⟩
    ∃ (L : EMinmaxProblem ℝ PUnit.{1}) (φ : X ⟶ P) (σ : X ⟶ X),
      (∀ x : ℝ, L.payoff (x, PUnit.unit) = (x : EReal)) ∧
      (¬ BddBelow {r : ℝ | ∃ x : ℝ, ConvexSpaceObj.toAffineMap φ x = PUnit.unit ∧
        L.payoff (x, PUnit.unit) = (r : EReal)}) ∧
      (let M : EMinmaxObj.{0, 0} :=
         ⟨ℝ, PUnit.{1}, ConvexSpace.ofModule, instConvexSpacePUnit, L⟩
       eminmaxForget.IsStronglyCocartesian
         (R := (X, Opposite.op P)) (S := (P, Opposite.op P))
         (φ, 𝟙 (Opposite.op P)) (EMinmaxObj.pushForwardsUncondHom M P φ) ∧
       eminmaxForget.IsCocartesian
         (R := (X, Opposite.op P)) (S := (P, Opposite.op P))
         (φ, 𝟙 (Opposite.op P)) (EMinmaxObj.pushForwardsUncondHom M P φ) ∧
       (EMinmaxObj.pushForwardsUncond M P φ).problem.payoff (PUnit.unit, PUnit.unit) = ⊥ ∧
       eminmaxForget.IsStronglyCartesian
         (R := (X, Opposite.op P)) (S := (X, Opposite.op P))
         (σ, 𝟙 (Opposite.op P)) (EMinmaxObj.reparamLeftHom X M σ) ∧
       eminmaxForget.IsCartesian
         (R := (X, Opposite.op P)) (S := (X, Opposite.op P))
         (σ, 𝟙 (Opposite.op P)) (EMinmaxObj.reparamLeftHom X M σ) ∧
       (EMinmaxObj.reparamLeft X M σ).problem.payoff ((0 : ℝ), PUnit.unit) ≠
         M.problem.payoff ((0 : ℝ), PUnit.unit) ∧
       (¬ BddAbove {r : ℝ | ∃ y : ℝ, ConvexSpaceObj.toAffineMap φ y = PUnit.unit ∧
         M.flipDual.problem.payoff (PUnit.unit, y) = (r : EReal)}) ∧
       eminmaxForget.IsStronglyCartesian
         (R := (P, Opposite.op P)) (S := (P, Opposite.op X))
         (𝟙 P, Opposite.op φ) (EMinmaxObj.pullBackwardsUncondHom P M.flipDual φ) ∧
       eminmaxForget.IsCartesian
         (R := (P, Opposite.op P)) (S := (P, Opposite.op X))
         (𝟙 P, Opposite.op φ) (EMinmaxObj.pullBackwardsUncondHom P M.flipDual φ) ∧
       (EMinmaxObj.pullBackwardsUncond P M.flipDual φ).problem.payoff
         (PUnit.unit, PUnit.unit) = ⊤) := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  let _ : ConvexSpace ℝ PUnit.{1} := instConvexSpacePUnit
  let X : ConvexSpaceObj.{0} := ⟨ℝ, ConvexSpace.ofModule⟩
  let P : ConvexSpaceObj.{0} := ⟨PUnit.{1}, instConvexSpacePUnit⟩
  let L : EMinmaxProblem ℝ PUnit.{1} :=
    { payoff := fun p ↦ (p.1 : EReal)
      convex_left := fun _ x₁ x₂ θ _ _ _ _ ↦ by
        rw [convexCombPair_eq_sum]
        simp only [smul_eq_mul]
        norm_cast
      concave_right := fun x ↦ isEConvexFn_const (-(x : EReal)) }
  let φ : X ⟶ P := ConvexSpace.AffineMap.const (R := ℝ) (X := ℝ) PUnit.unit
  have hσ_aff : IsAffineMap ℝ (fun x : ℝ ↦ x + 1) :=
    (isVectorAffine_iff_isAffineMap (fun x : ℝ ↦ x + 1)).mp fun n w v hw ↦ by
      simp only [smul_eq_mul, mul_add, mul_one, Finset.sum_add_distrib, hw]
  let σ : X ⟶ X := ⟨fun x : ℝ ↦ x + 1, hσ_aff⟩
  let M : EMinmaxObj.{0, 0} := ⟨ℝ, PUnit.{1}, ConvexSpace.ofModule, instConvexSpacePUnit, L⟩
  have hnbdd : ¬ BddBelow {r : ℝ | ∃ x : ℝ, ConvexSpaceObj.toAffineMap φ x = PUnit.unit ∧
      L.payoff (x, PUnit.unit) = (r : EReal)} := by
    rintro ⟨m, hm⟩
    have hm' : m ≤ m - 1 := hm ⟨m - 1, rfl, rfl⟩
    exact absurd (sub_lt_self m zero_lt_one) (not_lt_of_ge hm')
  have hbot :
      (EMinmaxObj.pushForwardsUncond M P φ).problem.payoff (PUnit.unit, PUnit.unit) = ⊥ := by
    change (⨅ x : {x : ℝ // ConvexSpaceObj.toAffineMap φ x = PUnit.unit}, (x.1 : EReal)) = ⊥
    by_contra hne
    have hntop :
        (⨅ x : {x : ℝ // ConvexSpaceObj.toAffineMap φ x = PUnit.unit}, (x.1 : EReal)) ≠ ⊤ := by
      intro htop
      have hle :
          (⨅ x : {x : ℝ // ConvexSpaceObj.toAffineMap φ x = PUnit.unit}, (x.1 : EReal)) ≤
            (0 : EReal) :=
        iInf_le (fun x : {x : ℝ // ConvexSpaceObj.toAffineMap φ x = PUnit.unit} ↦
          (x.1 : EReal)) ⟨0, rfl⟩
      rw [htop] at hle
      exact EReal.coe_ne_top 0 (top_le_iff.mp hle)
    let a : EReal := ⨅ x : {x : ℝ // ConvexSpaceObj.toAffineMap φ x = PUnit.unit}, (x.1 : EReal)
    have ha : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal hntop hne
    have hle : a ≤ ((a.toReal - 1 : ℝ) : EReal) :=
      iInf_le (fun x : {x : ℝ // ConvexSpaceObj.toAffineMap φ x = PUnit.unit} ↦ (x.1 : EReal))
        ⟨a.toReal - 1, rfl⟩
    rw [← ha] at hle
    exact absurd (sub_lt_self a.toReal zero_lt_one) (not_lt_of_ge (EReal.coe_le_coe_iff.mp hle))
  have hne_shift :
      (EMinmaxObj.reparamLeft X M σ).problem.payoff ((0 : ℝ), PUnit.unit) ≠
        M.problem.payoff ((0 : ℝ), PUnit.unit) := by
    change ((0 + 1 : ℝ) : EReal) ≠ (0 : EReal)
    simp
  have hnbdd_dual :
      ¬ BddAbove {r : ℝ | ∃ y : ℝ, ConvexSpaceObj.toAffineMap φ y = PUnit.unit ∧
        M.flipDual.problem.payoff (PUnit.unit, y) = (r : EReal)} := by
    rintro ⟨m, hm⟩
    have hmem : M.flipDual.problem.payoff (PUnit.unit, (-(m + 1) : ℝ)) =
        ((m + 1 : ℝ) : EReal) := by
      change -((-(m + 1) : ℝ) : EReal) = ((m + 1 : ℝ) : EReal)
      rw [← EReal.coe_neg, neg_neg]
    have hm' : m + 1 ≤ m := hm ⟨(-(m + 1) : ℝ), rfl, hmem⟩
    exact absurd (lt_add_one m) (not_lt_of_ge hm')
  have htop_dual :
      (EMinmaxObj.pullBackwardsUncond P M.flipDual φ).problem.payoff
        (PUnit.unit, PUnit.unit) = ⊤ := by
    change (⨆ y : {y : ℝ // ConvexSpaceObj.toAffineMap φ y = PUnit.unit},
      M.flipDual.problem.payoff (PUnit.unit, y.1)) = ⊤
    by_contra hne
    have hnbot :
        (⨆ y : {y : ℝ // ConvexSpaceObj.toAffineMap φ y = PUnit.unit},
          M.flipDual.problem.payoff (PUnit.unit, y.1)) ≠ ⊥ := by
      intro hbot'
      have h0 : M.flipDual.problem.payoff (PUnit.unit, (0 : ℝ)) = (0 : EReal) := by
        change -((0 : ℝ) : EReal) = 0
        simp
      have hle : (0 : EReal) ≤
          ⨆ y : {y : ℝ // ConvexSpaceObj.toAffineMap φ y = PUnit.unit},
            M.flipDual.problem.payoff (PUnit.unit, y.1) :=
        h0 ▸ le_iSup
          (fun y : {y : ℝ // ConvexSpaceObj.toAffineMap φ y = PUnit.unit} ↦
            M.flipDual.problem.payoff (PUnit.unit, y.1)) ⟨(0 : ℝ), rfl⟩
      rw [hbot'] at hle
      exact EReal.coe_ne_bot 0 (le_bot_iff.mp hle)
    let a : EReal := ⨆ y : {y : ℝ // ConvexSpaceObj.toAffineMap φ y = PUnit.unit},
      M.flipDual.problem.payoff (PUnit.unit, y.1)
    have ha : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal hne hnbot
    have hle : M.flipDual.problem.payoff (PUnit.unit, (-(a.toReal + 1) : ℝ)) ≤ a :=
      le_iSup (fun y : {y : ℝ // ConvexSpaceObj.toAffineMap φ y = PUnit.unit} ↦
        M.flipDual.problem.payoff (PUnit.unit, y.1)) ⟨(-(a.toReal + 1) : ℝ), rfl⟩
    have hval : M.flipDual.problem.payoff (PUnit.unit, (-(a.toReal + 1) : ℝ)) =
        ((a.toReal + 1 : ℝ) : EReal) := by
      change -((-(a.toReal + 1) : ℝ) : EReal) = ((a.toReal + 1 : ℝ) : EReal)
      rw [← EReal.coe_neg, neg_neg]
    rw [hval, ← ha] at hle
    exact absurd (lt_add_one a.toReal) (not_lt_of_ge (EReal.coe_le_coe_iff.mp hle))
  refine ⟨L, φ, σ, fun _ ↦ rfl, hnbdd,
    EMinmaxObj.isStronglyCocartesian_pushForwardsUncondHom M P φ,
    EMinmaxObj.isCocartesian_pushForwardsUncondHom M P φ,
    hbot,
    EMinmaxObj.isStronglyCartesian_reparamLeftHom X M σ,
    EMinmaxObj.isCartesian_reparamLeftHom X M σ,
    hne_shift, hnbdd_dual,
    EMinmaxObj.isStronglyCartesian_pullBackwardsUncondHom P M.flipDual φ,
    EMinmaxObj.isCartesian_pullBackwardsUncondHom P M.flipDual φ,
    htop_dual⟩

end Witness

end Papers.arxiv_2603_09429
