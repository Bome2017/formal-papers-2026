module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Romero Schellhorn, Till Mossakowski,
   Björn Gehrke, "NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics
   for Neurosymbolic Learning", arXiv:2606.19279 (v1), https://arxiv.org/abs/2606.19279.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.FiberedCategory.KleisliBundle
public import PaperLib.CategoryTheory.Monad.KleisliTriple
public import PaperLib.CategoryTheory.Monad.Strong
public import PaperLib.Probability.ProbabilityMassFunction.FinitelySupported
public import Mathlib.CategoryTheory.Monad.Types

/-!
# Computational Monads for NeSyCat Torch: Categorical, Tensor, and Distribution Layers

This module formalizes Section 2, Table 1,
and the categorical monad, Kleisli-triple, state, and strong/commutative monad foundations of
Appendix A of Daniel Romero Schellhorn, Till Mossakowski, and Björn Gehrke,
*NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics for
Neurosymbolic Learning* (`arXiv:2606.19279v1`).

## Main declarations

- **Kleisli triples, Appendix A left-unit witness, and states**:
  - `Papers.arxiv_2606_19279.kleisliTriple_paper_left_unit_counterexample`: Case-1 counterexample
    refuting the literal Appendix A line 641 equation $f^{\mathcal{M}} \circ \eta_A^{\mathcal{M}}
    = f$, repaired via `CategoryTheory.KleisliTriple` (`η A ≫ lift f = f`) from
    `PaperLib.CategoryTheory.Monad.KleisliTriple`.
  - `Papers.arxiv_2606_19279.kleisliPointEquiv`,
    `Papers.arxiv_2606_19279.kleisliHomPointEquiv`: identification of Kleisli points
    $\mathbf{1} \to \mathcal{M}\,S$ in `CategoryTheory.Kleisli (CategoryTheory.ofTypeMonad M)`
    with elements of $\mathcal{M}\,S$.
- **Strong monads, Kock commutativity, and type-level monad morphisms**:
  - `Papers.arxiv_2606_19279.typeRightStrength`,
    `Papers.arxiv_2606_19279.isCommutative_typeRightStrength_iff_commMonad`: canonical
    right tensorial strength on `CategoryTheory.ofTypeMonad M` and equivalence between Kock's
    double-strength commutativity `RightStrength.IsCommutative` and `CategoryTheory.CommMonad`.
  - `Papers.arxiv_2606_19279.TypeMonadHom`,
    `Papers.arxiv_2606_19279.TypeMonadHom.equivMonadHom`: universe-polymorphic monad morphisms
    between type-level monads `M₁ : Type u → Type v₁` and `M₂ : Type u → Type v₂`, bundled and
    identified with `CategoryTheory.MonadHom` when `v₁ = v₂ = u`.
- **The tensor layer $\mathcal{T}$ (`Tens`)**:
  - `Papers.arxiv_2606_19279.Tens`, `Papers.arxiv_2606_19279.Tens.pure`,
    `Papers.arxiv_2606_19279.Tens.bind`, `Papers.arxiv_2606_19279.Tens.map`,
    `Papers.arxiv_2606_19279.Tens.outer`, `Papers.arxiv_2606_19279.Tens.finEquivVec`:
    the finitely supported real weight tensor monad $\mathcal{T}(X) = (X \to_0 \mathbb{R})$ as a
    dedicated structure (no orphan `Finsupp` instances), its `Monad`, `LawfulMonad`, and
    `CategoryTheory.CommMonad` instances, outer product $a \otimes b$, and linear isomorphism
    $\mathcal{T}(\mathrm{Fin}\,m) \simeq_{\mathbb{R}} \mathbb{R}^m$.
- **The probability layer $\mathcal{D}$ (`Dist`)**:
  - `Papers.arxiv_2606_19279.Dist`, `Papers.arxiv_2606_19279.Dist.pure`,
    `Papers.arxiv_2606_19279.Dist.bind`, `Papers.arxiv_2606_19279.Dist.map`,
    `Papers.arxiv_2606_19279.Dist.joint`, `Papers.arxiv_2606_19279.Dist.prod`,
    `Papers.arxiv_2606_19279.Dist.boolEquivIcc`: finitely supported probability distribution
    monad reusing `Finsupp.IsProbMeasure`, equivalences with `{p : PMF X // p.support.Finite}` and
    `Convexity.StdSimplex ℝ X`, two-stage joint distribution $\hat{\rho}(x, y) = f(x)(y)\rho(x)$
    and marginal identities, and $\mathcal{D}(\mathbb{B}) \simeq [0, 1]$.
  - `Papers.arxiv_2606_19279.encDist`, `Papers.arxiv_2606_19279.encDistHom`,
    `Papers.arxiv_2606_19279.encDistMonadHom`: canonical monad morphism
    $\mathrm{enc} : \mathcal{D} \to \mathcal{T}$.

## Source correspondence

- `nesy2026-paper.tex`:
  - Section 2, Definition 1 (lines 110–119), Table 1
    (`\label{tab:monads-nesycat}`, lines 127–149), and "Three monad layers" (lines 152–166):
    `Dist`, `Dist.pure`, `Dist.bind`, `Dist.joint`, `Dist.secondMarginal_joint`,
    `Dist.firstMarginal_joint`, `Dist.boolEquivIcc`, `Tens`, `Tens.pure`, `Tens.bind`,
    `Tens.outer`, `encDist`, `encDistHom`.
  - Section 3.2 (line 318): `typeRightStrength`, `isCommutative_typeRightStrength_iff_commMonad`.
  - Appendix A (`\label{app:cat}`, lines 635–652): `CategoryTheory.KleisliTriple`,
    `kleisliTriple_paper_left_unit_counterexample`, `kleisliPointEquiv`, `kleisliHomPointEquiv`.

## Formalization notes

- Appendix A (`nesy2026-paper.tex`, line 641) prints the
  Kleisli left-unit law as $f^{\mathcal{M}} \circ \eta_A^{\mathcal{M}} = f$ with a spurious
  superscript $\mathcal{M}$ on $\eta_A$. Even when $T(A) = A$ so that the composite is
  well-typed, this fails in general (`kleisliTriple_paper_left_unit_counterexample`); the
  intended law $f^{\mathcal{M}} \circ \eta_A = f$ (`η A ≫ lift f = f`) is formalized in
  `CategoryTheory.KleisliTriple`. See `Papers/arxiv_2606_19279/README.md`.
-/

public section

open scoped BigOperators
open CategoryTheory

namespace Papers.arxiv_2606_19279

universe v₁ v₂ v₃ v u

/-! ### 1. Kleisli Triples, Appendix A L641 Counterexample, and States (Section 2 & Appendix A) -/

section KleisliAndStates

/-- Case-1 counterexample for the typographical discrepancy in Appendix A (`\label{app:cat}`,
line 641 of `nesy2026-paper.tex`), which writes the Kleisli left
unit law as $f^{\mathcal{M}} \circ \eta_A^{\mathcal{M}} = f$ instead of
$f^{\mathcal{M}} \circ \eta_A = f$: even when $T(A) = A$, there exist a category $\mathcal{C}$, a
monad $T$ on $\mathcal{C}$, an object $A$ with $T(A) = A$, and a morphism $f : A \to T(A)$ such
that $\eta_A^* \gg f^* \ne f$. -/
theorem kleisliTriple_paper_left_unit_counterexample :
    ∃ (C : Type) (_ : Category.{0} C) (T : CategoryTheory.Monad C) (A : C) (h : T.obj A = A)
      (f : A ⟶ T.obj A),
      eqToHom h.symm ≫ (KleisliTriple.ofMonad T).lift ((KleisliTriple.ofMonad T).η A) ≫
        (KleisliTriple.ofMonad T).lift f ≠ f :=
  KleisliTriple.exists_monad_obj_eq_and_lift_η_comp_lift_ne

/-- In `Type u`, a function out of the terminal object `PUnit.{u + 1}` into `M S` is canonically
equivalent to an element of `M S` (Appendix A, "States", lines 645–652). -/
def kleisliPointEquiv (M : Type u → Type v) (S : Type u) :
    (PUnit.{u + 1} → M S) ≃ M S :=
  Equiv.punitArrowEquiv (M S)

@[simp, grind =]
lemma kleisliPointEquiv_apply (M : Type u → Type v) (S : Type u) (f : PUnit.{u + 1} → M S) :
    kleisliPointEquiv M S f = f PUnit.unit := (rfl)

@[simp, grind =]
lemma kleisliPointEquiv_symm_apply (M : Type u → Type v) (S : Type u) (m : M S)
    (x : PUnit.{u + 1}) : (kleisliPointEquiv M S).symm m x = m := (rfl)

/-- In the Kleisli category `CategoryTheory.Kleisli (CategoryTheory.ofTypeMonad M)`, a Kleisli
point $\mathbf{1} \to \mathcal{M}\,S$ (a morphism out of the terminal object `PUnit.{u + 1}`) is
canonically equivalent to an element of `M S` (Appendix A, lines 650–652). -/
def kleisliHomPointEquiv (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (S : Type u) :
    (Kleisli.mk (ofTypeMonad M) PUnit.{u + 1} ⟶ Kleisli.mk (ofTypeMonad M) S) ≃ M S where
  toFun f := f.of.hom PUnit.unit
  invFun m := ⟨↾fun _ : PUnit.{u + 1} ↦ (m : (ofTypeMonad M).obj S)⟩
  left_inv f := Kleisli.hom_ext <| by
    ext x
    cases x
    rfl
  right_inv _ := rfl

@[simp, grind =]
lemma kleisliHomPointEquiv_apply (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    (S : Type u)
    (f : Kleisli.mk (ofTypeMonad M) PUnit.{u + 1} ⟶ Kleisli.mk (ofTypeMonad M) S) :
    kleisliHomPointEquiv M S f = f.of.hom PUnit.unit := (rfl)

@[simp, grind =]
lemma kleisliHomPointEquiv_symm_apply (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    (S : Type u) (m : M S) (x : PUnit.{u + 1}) :
    ((kleisliHomPointEquiv M S).symm m).of.hom x = m := (rfl)

end KleisliAndStates

/-! ### 2. Strong Monads, Kock Commutativity, and Type-Level Monad Morphisms -/

section StrongAndCommutative

private def typeStrengthMap {M : Type u → Type u} [_root_.Monad M] {A B : Type u}
    (p : M A × B) : M (A × B) :=
  p.1 >>= fun a ↦ pure (a, p.2)

/-- Every lawful `Monad M` on `Type u` equips the categorical monad `CategoryTheory.ofTypeMonad M`
with a canonical right tensorial strength `M A × B → M (A × B)` (Section 1, line 91 and
Section 5, Proposition 6). -/
def typeRightStrength (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    (ofTypeMonad M).RightStrength where
  app A B := ↾(typeStrengthMap (M := M) (A := A) (B := B))
  naturality f g := by
    ext ⟨(ma : M _), b⟩
    change (Functor.map (f := M) f ma >>= fun a' ↦ Pure.pure (f := M) (a', g b)) =
      Functor.map (f := M) (fun p : _ × _ ↦ (f p.1, g p.2))
        (ma >>= fun a ↦ Pure.pure (f := M) (a, b))
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
  rightUnitor _ := by
    ext ⟨(ma : M _), u⟩
    change Functor.map (f := M) Prod.fst (ma >>= fun a ↦ Pure.pure (f := M) (a, u)) = ma
    simp only [← bind_pure_comp, bind_assoc, pure_bind, bind_pure]
  associator _ _ _ := by
    ext ⟨⟨(ma : M _), b⟩, d⟩
    change Functor.map (f := M) (fun p ↦ (p.1.1, (p.1.2, p.2)))
        ((ma >>= fun a ↦ Pure.pure (f := M) (a, b)) >>= fun p ↦ Pure.pure (f := M) (p, d)) =
      (ma >>= fun a ↦ Pure.pure (f := M) (a, (b, d)))
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
  unit _ _ := by
    ext ⟨a, b⟩
    change ((Pure.pure (f := M) a) >>= fun a' ↦ Pure.pure (f := M) (a', b)) =
      Pure.pure (f := M) (a, b)
    simp only [pure_bind]
  mul _ _ := by
    ext ⟨(mma : M (M _)), b⟩
    change (joinM (m := M) mma >>= fun a ↦ Pure.pure (f := M) (a, b)) =
      joinM (m := M) (Functor.map (f := M) (fun p : M _ × _ ↦ typeStrengthMap p)
        (mma >>= fun ma ↦ Pure.pure (f := M) (ma, b)))
    simp only [joinM, typeStrengthMap, ← bind_pure_comp, bind_assoc, pure_bind, id_eq]

@[simp, grind =]
lemma typeRightStrength_app_apply (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    {A B : Type u} (ma : M A) (b : B) :
    ((typeRightStrength M).app A B).hom (ma, b) = (ma >>= fun a ↦ pure (a, b)) := (rfl)

@[grind =]
lemma typeRightStrength_toLeftStrength_app_apply (M : Type u → Type u) [_root_.Monad M]
    [LawfulMonad M] {A B : Type u} (a : A) (mb : M B) :
    ((typeRightStrength M).toLeftStrength.app A B).hom (a, mb) =
      (mb >>= fun b ↦ pure (a, b)) := by
  change Functor.map (f := M) Prod.swap (mb >>= fun b ↦ Pure.pure (b, a)) =
    (mb >>= fun b ↦ Pure.pure (a, b))
  simp only [← bind_pure_comp, bind_assoc, pure_bind, Prod.swap_prod_mk]

@[simp, grind =]
lemma typeRightStrength_dstLeft_apply (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    {A B : Type u} (ma : M A) (mb : M B) :
    ((typeRightStrength M).dstLeft A B).hom (ma, mb) =
      (ma >>= fun a ↦ mb >>= fun b ↦ pure (a, b)) := by
  change joinM (Functor.map (f := M)
      (fun p : A × M B ↦ ((typeRightStrength M).toLeftStrength.app A B).hom (p.1, p.2))
      (ma >>= fun a ↦ Pure.pure (a, mb))) = _
  simp only [typeRightStrength_toLeftStrength_app_apply, joinM, ← bind_pure_comp, bind_assoc,
    pure_bind, id_eq]

@[simp, grind =]
lemma typeRightStrength_dstRight_apply (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    {A B : Type u} (ma : M A) (mb : M B) :
    ((typeRightStrength M).dstRight A B).hom (ma, mb) =
      (mb >>= fun b ↦ ma >>= fun a ↦ pure (a, b)) := by
  change joinM (Functor.map (f := M)
      (fun p : M A × B ↦ ((typeRightStrength M).app A B).hom (p.1, p.2))
      (((typeRightStrength M).toLeftStrength.app (M A) B).hom (ma, mb))) = _
  simp only [typeRightStrength_toLeftStrength_app_apply, typeRightStrength_app_apply, joinM,
    ← bind_pure_comp, bind_assoc, pure_bind, id_eq]

/-- Kock's characterization (Kock 1970, Section 3.2 line 318): a lawful monad `M` on `Type u` has
a commutative canonical tensorial strength `(typeRightStrength M).IsCommutative` if and only if
independent monadic binds commute (`CategoryTheory.CommMonad M`). -/
theorem isCommutative_typeRightStrength_iff_commMonad (M : Type u → Type u)
    [_root_.Monad M] [LawfulMonad M] :
    (typeRightStrength M).IsCommutative ↔ CommMonad M := by
  rw [Monad.RightStrength.isCommutative_iff]
  refine ⟨fun h ↦ ⟨fun {α β γ} ma mb k ↦ ?_⟩, fun h α β ↦ ?_⟩
  · have hpair : (ma >>= fun a ↦ mb >>= fun b ↦ pure (a, b)) =
        (mb >>= fun b ↦ ma >>= fun a ↦ pure (a, b)) := by
      have hαβ := congrArg
        (fun f : (ofTypeMonad M).obj α × (ofTypeMonad M).obj β ⟶ (ofTypeMonad M).obj (α × β) ↦
          f.hom (ma, mb))
        (h α β)
      rw [typeRightStrength_dstLeft_apply, typeRightStrength_dstRight_apply] at hαβ
      exact hαβ
    have hk := congrArg (fun m : M (α × β) ↦ m >>= fun p ↦ k p.1 p.2) hpair
    simpa only [bind_assoc, pure_bind] using hk
  · ext ⟨(ma : M α), (mb : M β)⟩
    change ((typeRightStrength M).dstLeft α β).hom (ma, mb) =
      ((typeRightStrength M).dstRight α β).hom (ma, mb)
    rw [typeRightStrength_dstLeft_apply, typeRightStrength_dstRight_apply]
    exact CommMonad.bind_comm (M := M) ma mb (fun a b ↦ (pure (a, b) : M (α × β)))

/-- A universe-polymorphic monad morphism `M₁ X → M₂ X` between two type-level monads
`M₁ : Type u → Type v₁` and `M₂ : Type u → Type v₂` preserving `pure` and `>>=` (Section 5,
Proposition 6 and Appendix A, Proposition 7 `\label{prop:pointwise}`). -/
@[ext]
structure TypeMonadHom (M₁ : Type u → Type v₁) (M₂ : Type u → Type v₂)
    [_root_.Monad M₁] [_root_.Monad M₂] where
  /-- Component function `M₁ X → M₂ X` at each type `X : Type u`. -/
  app {X : Type u} : M₁ X → M₂ X
  /-- Preservation of monadic unit `pure`. -/
  map_pure : ∀ {X : Type u} (x : X), app (Pure.pure x) = Pure.pure x
  /-- Preservation of monadic bind `>>=`. -/
  map_bind : ∀ {X Y : Type u} (m : M₁ X) (f : X → M₁ Y),
    app (m >>= f) = (app m >>= fun x ↦ app (f x))

namespace TypeMonadHom

section Combinators

variable {M₁ : Type u → Type v₁} {M₂ : Type u → Type v₂} {M₃ : Type u → Type v₃}
  [_root_.Monad M₁] [_root_.Monad M₂] [_root_.Monad M₃]

/-- Any `TypeMonadHom` between lawful monads preserves functorial `map` (`<$>`). -/
@[simp]
theorem map_map [LawfulMonad M₁] [LawfulMonad M₂] (α : TypeMonadHom M₁ M₂)
    {X Y : Type u} (g : X → Y) (m : M₁ X) :
    α.app (g <$> m) = (g <$> α.app m) := by
  rw [← bind_pure_comp g m, α.map_bind, ← bind_pure_comp g (α.app m)]
  congr 1
  funext x
  exact α.map_pure (g x)

/-- The identity type-level monad morphism. -/
def id (M : Type u → Type v₁) [_root_.Monad M] : TypeMonadHom M M where
  app m := m
  map_pure _ := rfl
  map_bind _ _ := rfl

@[simp, grind =]
lemma id_app (M : Type u → Type v₁) [_root_.Monad M] {X : Type u} (m : M X) :
    (TypeMonadHom.id M).app m = m := (rfl)

/-- Composition of two type-level monad morphisms. -/
def comp (β : TypeMonadHom M₂ M₃) (α : TypeMonadHom M₁ M₂) : TypeMonadHom M₁ M₃ where
  app m := β.app (α.app m)
  map_pure x := by rw [α.map_pure, β.map_pure]
  map_bind m f := by rw [α.map_bind, β.map_bind]

@[simp, grind =]
lemma comp_app (β : TypeMonadHom M₂ M₃) (α : TypeMonadHom M₁ M₂) {X : Type u} (m : M₁ X) :
    (β.comp α).app m = β.app (α.app m) := (rfl)

end Combinators

private def homApp {M₁ M₂ : Type u → Type u} [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] (h : ofTypeMonad M₁ ⟶ ofTypeMonad M₂) {X : Type u}
    (m : M₁ X) : M₂ X :=
  (h.app X).hom m

private lemma homApp_pure {M₁ M₂ : Type u → Type u} [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] (h : ofTypeMonad M₁ ⟶ ofTypeMonad M₂) {X : Type u}
    (x : X) : homApp h (Pure.pure x : M₁ X) = Pure.pure x :=
  congrArg (fun φ : _ ⟶ (ofTypeMonad M₂).obj X ↦ φ.hom x) (h.app_η X)

private lemma homApp_map {M₁ M₂ : Type u → Type u} [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] (h : ofTypeMonad M₁ ⟶ ofTypeMonad M₂) {X Y : Type u}
    (g : X → Y) (m : M₁ X) : homApp h (g <$> m) = g <$> homApp h m :=
  congrArg (fun φ : (ofTypeMonad M₁).obj X ⟶ (ofTypeMonad M₂).obj Y ↦ φ.hom m)
    (h.naturality (↾g))

private lemma homApp_joinM {M₁ M₂ : Type u → Type u} [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] (h : ofTypeMonad M₁ ⟶ ofTypeMonad M₂) {X : Type u}
    (mm : M₁ (M₁ X)) :
    homApp h (joinM (m := M₁) mm) =
      joinM (m := M₂) (homApp h (Functor.map (f := M₁) (homApp h (X := X)) mm)) :=
  congrArg (fun φ : (ofTypeMonad M₁).obj (M₁ X) ⟶ (ofTypeMonad M₂).obj X ↦ φ.hom mm)
    (h.app_μ X)

private lemma homApp_bind {M₁ M₂ : Type u → Type u} [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] (h : ofTypeMonad M₁ ⟶ ofTypeMonad M₂) {X Y : Type u}
    (m : M₁ X) (f : X → M₁ Y) :
    homApp h (m >>= f) = (homApp h m >>= fun x ↦ homApp h (f x)) := by
  have hm : (m >>= f) = joinM (m := M₁) (f <$> m) := by
    dsimp [joinM]
    rw [← bind_pure_comp, bind_assoc]
    simp
  rw [hm, homApp_joinM, homApp_map, homApp_map]
  dsimp [joinM]
  simp only [← bind_pure_comp, bind_assoc, pure_bind, id_eq]

/-- When both monads act on `Type u → Type u` and satisfy `LawfulMonad`, `TypeMonadHom M₁ M₂`
is canonically equivalent to `CategoryTheory.MonadHom (ofTypeMonad M₁) (ofTypeMonad M₂)` (i.e.,
morphisms `ofTypeMonad M₁ ⟶ ofTypeMonad M₂` in `CategoryTheory.Monad (Type u)`). -/
def equivMonadHom (M₁ M₂ : Type u → Type u) [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] :
    TypeMonadHom M₁ M₂ ≃ (ofTypeMonad M₁ ⟶ ofTypeMonad M₂) where
  toFun α :=
    { app X := ↾(α.app (X := X))
      naturality _ _ f := by
        ext (m : M₁ _)
        exact α.map_map f m
      app_η _ := by
        ext x
        exact α.map_pure x
      app_μ X := by
        ext (mm : M₁ (M₁ X))
        change α.app (joinM (m := M₁) mm) =
          joinM (m := M₂) (α.app (Functor.map (f := M₁) (α.app (X := X)) mm))
        dsimp [joinM]
        rw [α.map_bind, α.map_map, ← bind_pure_comp, bind_assoc]
        simp }
  invFun h :=
    { app {X} m := homApp h m
      map_pure := homApp_pure h
      map_bind := homApp_bind h }
  left_inv _ := rfl
  right_inv _ := by
    ext X m
    rfl

@[simp, grind =]
lemma equivMonadHom_apply_app (M₁ M₂ : Type u → Type u) [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] (α : TypeMonadHom M₁ M₂) {X : Type u} (m : M₁ X) :
    ((equivMonadHom M₁ M₂ α).app X).hom m = α.app m := (rfl)

@[simp, grind =]
lemma equivMonadHom_symm_apply_app (M₁ M₂ : Type u → Type u) [_root_.Monad M₁] [_root_.Monad M₂]
    [LawfulMonad M₁] [LawfulMonad M₂] (h : ofTypeMonad M₁ ⟶ ofTypeMonad M₂) {X : Type u}
    (m : M₁ X) :
    ((equivMonadHom M₁ M₂).symm h).app m = (h.app X).hom m := (rfl)

end TypeMonadHom

end StrongAndCommutative

/-! ### 3. The Tensor Layer: Tensor Monad $\mathcal{T}$ (`Tens`, Section 2, Table 1 & Section 4) -/

section TensMonad

/-- The finitely supported real weight tensor monad carrier $\mathcal{T}(X) = (X \to_0 \mathbb{R})$
wrapped as a dedicated structure to avoid orphan `Monad`/`LawfulMonad` instances on `Finsupp`
(Section 2, Table 1 `\label{tab:monads-nesycat}` and Section 4, lines 349–354). -/
@[ext]
structure Tens (X : Type u) : Type u where
  /-- Underlying finitely supported real-valued weight function `X →₀ ℝ`. -/
  toFinsupp : X →₀ ℝ

namespace Tens

variable {X Y Z : Type u}

instance : DFunLike (Tens X) X (fun _ ↦ ℝ) where
  coe w := w.toFinsupp
  coe_injective _ _ h := Tens.ext (Finsupp.ext (congrFun h))

@[simp, grind =]
lemma toFinsupp_apply (w : Tens X) (x : X) : w.toFinsupp x = w x := (rfl)

@[simp]
lemma toFinsupp_inj {w₁ w₂ : Tens X} : w₁.toFinsupp = w₂.toFinsupp ↔ w₁ = w₂ :=
  ⟨fun h ↦ Tens.ext h, congrArg Tens.toFinsupp⟩

/-- Finite support of a weight tensor `w : Tens X`. -/
def support (w : Tens X) : Finset X := w.toFinsupp.support

@[simp, grind =]
lemma mem_support_iff (w : Tens X) (x : X) : x ∈ w.support ↔ w x ≠ 0 :=
  Finsupp.mem_support_iff

/-- Convert an arbitrary function `f : X → ℝ` on a finite type `X` into a tensor `Tens X`. -/
noncomputable def ofFun [Fintype X] (f : X → ℝ) : Tens X :=
  ⟨Finsupp.equivFunOnFinite.symm f⟩

@[simp, grind =]
lemma ofFun_apply [Fintype X] (f : X → ℝ) (x : X) : ofFun f x = f x := (rfl)

noncomputable instance : Zero (Tens X) where
  zero := ⟨0⟩

noncomputable instance : Add (Tens X) where
  add w₁ w₂ := ⟨w₁.toFinsupp + w₂.toFinsupp⟩

noncomputable instance : Neg (Tens X) where
  neg w := ⟨-w.toFinsupp⟩

noncomputable instance : Sub (Tens X) where
  sub w₁ w₂ := ⟨w₁.toFinsupp - w₂.toFinsupp⟩

noncomputable instance : SMul ℕ (Tens X) where
  smul n w := ⟨n • w.toFinsupp⟩

noncomputable instance : SMul ℤ (Tens X) where
  smul k w := ⟨k • w.toFinsupp⟩

noncomputable instance : SMul ℝ (Tens X) where
  smul c w := ⟨c • w.toFinsupp⟩

@[simp, grind =]
lemma zero_apply (x : X) : (0 : Tens X) x = 0 := (rfl)

@[simp, grind =]
lemma add_apply (w₁ w₂ : Tens X) (x : X) : (w₁ + w₂) x = w₁ x + w₂ x := (rfl)

@[simp, grind =]
lemma neg_apply (w : Tens X) (x : X) : (-w) x = -w x := (rfl)

@[simp, grind =]
lemma sub_apply (w₁ w₂ : Tens X) (x : X) : (w₁ - w₂) x = w₁ x - w₂ x := (rfl)

@[simp, grind =]
lemma smul_apply (c : ℝ) (w : Tens X) (x : X) : (c • w) x = c * w x := (rfl)

noncomputable instance : AddCommGroup (Tens X) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  sub_eq_add_neg a b := by ext x; simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero a := by ext x; exact zero_smul ℕ (a x)
  nsmul_succ n a := by
    ext x
    change ((n + 1) • a.toFinsupp) x = (n • a.toFinsupp) x + a x
    rw [succ_nsmul, Finsupp.coe_add, Pi.add_apply]
    rfl
  zsmul := (· • ·)
  zsmul_zero' a := by ext x; exact zero_smul ℤ (a x)
  zsmul_succ' n a := by
    ext x
    change (((n + 1 : ℕ) : ℤ) • a.toFinsupp) x = ((n : ℤ) • a.toFinsupp) x + a x
    simp [add_smul]
  zsmul_neg' n a := by
    ext x
    change (Int.negSucc n • a.toFinsupp) x = -(((n + 1 : ℕ) : ℤ) • a.toFinsupp) x
    rw [Int.negSucc_eq, neg_smul, Finsupp.coe_neg, Pi.neg_apply]
    norm_cast
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]

noncomputable instance : Module ℝ (Tens X) where
  one_smul a := by ext x; simp
  mul_smul c₁ c₂ a := by ext x; simp [mul_assoc]
  smul_zero c := by ext x; simp
  smul_add c a b := by ext x; simp [mul_add]
  add_smul c₁ c₂ a := by ext x; simp [add_mul]
  zero_smul a := by ext x; simp

/-- Canonical $\mathbb{R}$-linear equivalence between `Tens X` and `X →₀ ℝ`. -/
noncomputable def toFinsuppLinear : Tens X ≃ₗ[ℝ] (X →₀ ℝ) where
  toFun := toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma toFinsuppLinear_apply (w : Tens X) : toFinsuppLinear w = w.toFinsupp := (rfl)

@[simp, grind =]
lemma toFinsuppLinear_symm_apply (f : X →₀ ℝ) : (toFinsuppLinear.symm f).toFinsupp = f := (rfl)

/-- The unit (`return` / one-hot basis vector) $\eta_{\mathcal{T}}(x) = e_x \in \mathcal{T}(X)$
(Section 4, line 350). -/
noncomputable def pure (x : X) : Tens X :=
  ⟨Finsupp.single x 1⟩

@[simp, grind =]
lemma pure_toFinsupp (x : X) : (pure x).toFinsupp = Finsupp.single x 1 := (rfl)

@[simp, grind =]
lemma pure_apply [DecidableEq X] (x y : X) :
    pure x y = if x = y then 1 else 0 :=
  Finsupp.single_apply

/-- The linear pushforward bind $(w \mathbin{\bind} f)(y) = \sum_{x \in \mathrm{supp}(w)} w(x)\cdot
f(x)(y)$ on $\mathcal{T}$, defined via `Finsupp.linearCombination` (Section 2, Table 1 and
Section 4, line 353). -/
noncomputable def bind (w : Tens X) (f : X → Tens Y) : Tens Y :=
  ⟨Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp) w.toFinsupp⟩

lemma bind_def_linearCombination (w : Tens X) (f : X → Tens Y) :
    bind w f = ⟨Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp) w.toFinsupp⟩ := (rfl)

@[simp, grind =]
lemma bind_toFinsupp (w : Tens X) (f : X → Tens Y) :
    (bind w f).toFinsupp = Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp) w.toFinsupp :=
  (rfl)

@[simp, grind =]
lemma bind_apply (w : Tens X) (f : X → Tens Y) (y : Y) :
    bind w f y = ∑ x ∈ w.support, w x * f x y := by
  change (w.toFinsupp.sum (fun x r ↦ r • (f x).toFinsupp)) y = _
  rw [Finsupp.sum_apply]
  rfl

/-- On a finite type $X$, `(Tens.bind w f) y` sums `w x * f x y` over all $x \in X$. -/
lemma bind_apply_fintype [Fintype X] (w : Tens X) (f : X → Tens Y) (y : Y) :
    bind w f y = ∑ x : X, w x * f x y := by
  rw [bind_apply]
  exact Finsupp.sum_fintype w.toFinsupp (fun x r ↦ r * f x y) (fun _ ↦ zero_mul _)

/-- Functorial pushforward $\mathcal{T}(g) : \mathcal{T}(X) \to \mathcal{T}(Y)$ along $g : X \to Y$
(Section 4, line 349). -/
noncomputable def map (g : X → Y) (w : Tens X) : Tens Y :=
  bind w (fun x ↦ pure (g x))

@[simp]
lemma map_toFinsupp (g : X → Y) (w : Tens X) :
    (map g w).toFinsupp = Finsupp.mapDomain g w.toFinsupp := by
  ext y
  classical
  simp only [toFinsupp_apply, map, bind_apply, pure_apply, Finsupp.mapDomain_apply_sum_filter,
    mul_ite, mul_one, mul_zero, Finset.sum_filter]
  rfl

/-- On finite types $X$ and $Y$, the functorial pushforward $\mathcal{T}(g)(w)$ at $y \in Y$
marginalizes $w$ over the fiber $\{x \in X \mid g(x) = y\}$ (Section 4, lines 353–358). -/
lemma map_apply_fintype [Fintype X] [DecidableEq Y] (g : X → Y) (w : Tens X) (y : Y) :
    map g w y = ∑ x : X with g x = y, w x := by
  rw [map, bind_apply_fintype]
  simp only [pure_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

@[simp]
lemma pure_bind (x : X) (f : X → Tens Y) : bind (pure x) f = f x := by
  rw [← toFinsupp_inj, bind_toFinsupp, pure_toFinsupp, Finsupp.linearCombination_single_one]

/-- Linearity of `Tens.bind` in its first argument ("linear pushforward", Table 1). -/
@[simp]
lemma bind_add_left (w₁ w₂ : Tens X) (f : X → Tens Y) :
    bind (w₁ + w₂) f = bind w₁ f + bind w₂ f := by
  rw [← toFinsupp_inj]
  exact map_add (Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp))
    w₁.toFinsupp w₂.toFinsupp

@[simp]
lemma bind_smul_left (c : ℝ) (w : Tens X) (f : X → Tens Y) :
    bind (c • w) f = c • bind w f := by
  rw [← toFinsupp_inj]
  exact map_smul (Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp)) c w.toFinsupp

@[simp]
lemma bind_zero_left (f : X → Tens Y) : bind (0 : Tens X) f = 0 := by
  rw [← toFinsupp_inj]
  exact map_zero (Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp))

@[simp]
lemma bind_pure (w : Tens X) : bind w pure = w := by
  rcases w with ⟨w⟩
  induction w using Finsupp.induction_linear with
  | zero => exact bind_zero_left pure
  | add w₁ w₂ hw₁ hw₂ =>
      change bind (⟨w₁⟩ + ⟨w₂⟩) pure = ⟨w₁⟩ + ⟨w₂⟩
      rw [bind_add_left, hw₁, hw₂]
  | single x c =>
      have hsingle : (⟨Finsupp.single x c⟩ : Tens X) = c • pure x := by
        rw [← toFinsupp_inj]
        change Finsupp.single x c = c • (pure x).toFinsupp
        rw [pure_toFinsupp, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, bind_smul_left, pure_bind]

@[simp]
lemma bind_assoc (w : Tens X) (f : X → Tens Y) (g : Y → Tens Z) :
    bind (bind w f) g = bind w (fun x ↦ bind (f x) g) := by
  rcases w with ⟨w⟩
  induction w using Finsupp.induction_linear with
  | zero =>
      change bind (bind (0 : Tens X) f) g = bind (0 : Tens X) (fun x ↦ bind (f x) g)
      simp
  | add w₁ w₂ hw₁ hw₂ =>
      change bind (bind (⟨w₁⟩ + ⟨w₂⟩) f) g = bind (⟨w₁⟩ + ⟨w₂⟩) (fun x ↦ bind (f x) g)
      simp only [bind_add_left] at *
      rw [hw₁, hw₂]
  | single x c =>
      have hsingle : (⟨Finsupp.single x c⟩ : Tens X) = c • pure x := by
        rw [← toFinsupp_inj]
        change Finsupp.single x c = c • (pure x).toFinsupp
        rw [pure_toFinsupp, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, bind_smul_left, pure_bind, bind_smul_left, bind_smul_left, pure_bind]

/-- Commutativity of the tensor monad $\mathcal{T}$ (Section 3.2, line 319). -/
theorem bind_comm (w₁ : Tens X) (w₂ : Tens Y) (k : X → Y → Tens Z) :
    bind w₁ (fun x ↦ bind w₂ (fun y ↦ k x y)) =
      bind w₂ (fun y ↦ bind w₁ (fun x ↦ k x y)) := by
  ext z
  simp only [toFinsupp_apply, bind_apply]
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (w₁ _), mul_assoc]
  rw [Finset.sum_comm]

/-- The outer product $a \otimes b \in \mathcal{T}(X \times Y)$ of two weight tensors
$a \in \mathcal{T}(X)$ and $b \in \mathcal{T}(Y)$, defined monadically by binding $x \leftarrow a$
and $y \leftarrow b$ and returning $(x, y)$ (Section 3.2, line 319 and Section 4, line 354). -/
noncomputable def outer (a : Tens X) (b : Tens Y) : Tens (X × Y) :=
  bind a (fun x ↦ bind b (fun y ↦ pure (x, y)))

/-- Pointwise evaluation $(a \otimes b)(x, y) = a_x\,b_y$ of the tensor outer product
(Section 4, lines 354–357). -/
@[simp, grind =]
lemma outer_apply (a : Tens X) (b : Tens Y) (p : X × Y) :
    outer a b p = a p.1 * b p.2 := by
  classical
  rcases p with ⟨x₀, y₀⟩
  simp only [outer, bind_apply, pure_apply, Prod.mk.injEq]
  have inner_eq : ∀ x : X,
      (∑ y ∈ b.support, b y * (if x = x₀ ∧ y = y₀ then (1 : ℝ) else 0)) =
        if x = x₀ then b y₀ else 0 := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      by_cases hy : y₀ ∈ b.support
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        exact (Finsupp.notMem_support_iff.mp hy).symm
    · simp [hx]
  simp_rw [inner_eq, mul_ite, mul_zero, Finset.sum_ite_eq']
  by_cases hx₀ : x₀ ∈ a.support
  · simp [hx₀]
  · simp only [hx₀, ↓reduceIte]
    rw [← toFinsupp_apply a x₀, Finsupp.notMem_support_iff.mp hx₀, zero_mul]

/-- Canonical $\mathbb{R}$-linear equivalence $\mathcal{T}(\underline{m}) \simeq_{\mathbb{R}}
\mathbb{R}^m$ on finite index sets $\underline{m} = \mathrm{Fin}\,m$ (Table 1 and Section 4,
line 350). -/
noncomputable def finEquivVec (m : ℕ) : Tens (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) :=
  toFinsuppLinear.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m))

@[simp, grind =]
lemma finEquivVec_apply (m : ℕ) (w : Tens (Fin m)) (i : Fin m) :
    finEquivVec m w i = w i := (rfl)

@[simp, grind =]
lemma finEquivVec_symm_apply (m : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    (finEquivVec m).symm v i = v i := (rfl)

@[simp]
lemma ofFun_eq_finEquivVec_symm (m : ℕ) (v : Fin m → ℝ) :
    ofFun v = (finEquivVec m).symm v := by
  ext i
  simp [ofFun_apply, finEquivVec_symm_apply]

noncomputable instance : Monad Tens where
  pure := pure
  bind := bind
  map := map

@[simp]
lemma pure_def (x : X) : (Pure.pure x : Tens X) = pure x := (rfl)

@[simp]
lemma bind_def (w : Tens X) (f : X → Tens Y) : (w >>= f) = bind w f := (rfl)

@[simp]
lemma map_def (g : X → Y) (w : Tens X) : (g <$> w) = map g w := (rfl)

instance : LawfulMonad Tens := LawfulMonad.mk'
  (id_map := bind_pure)
  (pure_bind := pure_bind)
  (bind_assoc := bind_assoc)
  (bind_pure_comp := fun _ _ ↦ rfl)

/-- The tensor monad $\mathcal{T}$ is a commutative monad (`CategoryTheory.CommMonad`,
Section 3.2, line 319). -/
instance : CommMonad Tens where
  bind_comm := bind_comm

end Tens

end TensMonad

/-! ### 4. The Probability Layer: Distribution Monad $\mathcal{D}$ (`Dist`, Section 2, Table 1) -/

section DistMonad

/-- The finitely supported probability distribution monad carrier
$\mathcal{D}(X) = \{\rho : X \to_0 \mathbb{R} \mid \rho.\mathrm{IsProbMeasure}\}$
(Section 2, Table 1 `\label{tab:monads-nesycat}` and line 154). -/
structure Dist (X : Type u) : Type u where
  /-- Underlying finitely supported weight function `X →₀ ℝ`. -/
  toFinsupp : X →₀ ℝ
  /-- Proof that `toFinsupp` is pointwise nonnegative with total mass `1`. -/
  isProbMeasure : toFinsupp.IsProbMeasure

namespace Dist

variable {X Y Z : Type u}

@[ext]
lemma ext_toFinsupp {ρ₁ ρ₂ : Dist X} (h : ρ₁.toFinsupp = ρ₂.toFinsupp) : ρ₁ = ρ₂ := by
  cases ρ₁
  cases ρ₂
  cases h
  rfl

instance : DFunLike (Dist X) X (fun _ ↦ ℝ) where
  coe ρ := ρ.toFinsupp
  coe_injective _ _ h := ext_toFinsupp (Finsupp.ext (congrFun h))

@[ext]
lemma ext {ρ₁ ρ₂ : Dist X} (h : ∀ x, ρ₁ x = ρ₂ x) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

@[simp, grind =]
lemma toFinsupp_apply (ρ : Dist X) (x : X) : ρ.toFinsupp x = ρ x := (rfl)

@[simp]
lemma toFinsupp_inj {ρ₁ ρ₂ : Dist X} : ρ₁.toFinsupp = ρ₂.toFinsupp ↔ ρ₁ = ρ₂ :=
  ⟨ext_toFinsupp, congrArg Dist.toFinsupp⟩

/-- The support of a finitely supported probability distribution $\rho \in \mathcal{D}(X)$. -/
def support (ρ : Dist X) : Finset X := ρ.toFinsupp.support

@[simp, grind =]
lemma mem_support_iff (ρ : Dist X) (x : X) : x ∈ ρ.support ↔ ρ x ≠ 0 :=
  Finsupp.mem_support_iff

/-- Every probability weight $\rho(x)$ of $\rho \in \mathcal{D}(X)$ is nonnegative. -/
lemma nonneg (ρ : Dist X) (x : X) : 0 ≤ ρ x :=
  ρ.isProbMeasure.nonneg x

/-- Every probability weight $\rho(x)$ of $\rho \in \mathcal{D}(X)$ is at most $1$. -/
lemma le_one (ρ : Dist X) (x : X) : ρ x ≤ 1 :=
  ρ.isProbMeasure.le_one x

/-- The total mass $\sum_{x \in \mathrm{supp}(\rho)} \rho(x)$ equals $1$. -/
@[simp]
lemma mass_eq_one (ρ : Dist X) : ρ.toFinsupp.mass = 1 :=
  ρ.isProbMeasure.mass_eq_one

@[simp]
lemma sum_support_eq_one (ρ : Dist X) : ∑ x ∈ ρ.support, ρ x = 1 :=
  ρ.isProbMeasure.mass_eq_one

/-- On a finite type $X$, the sum of $\rho(x)$ over all $x \in X$ equals $1$. -/
@[simp]
lemma sum_univ_eq_one [Fintype X] (ρ : Dist X) : ∑ x : X, ρ x = 1 := by
  have h := ρ.isProbMeasure.mass_eq_one
  rw [Finsupp.mass_apply, Finsupp.sum_fintype ρ.toFinsupp _ (fun _ ↦ rfl)] at h
  exact h

/-- Canonical equivalence between $\mathcal{D}(X)$ and `{η : X →₀ ℝ // η.IsProbMeasure}`. -/
def equivSubtype : Dist X ≃ {η : X →₀ ℝ // η.IsProbMeasure} where
  toFun ρ := ⟨ρ.toFinsupp, ρ.isProbMeasure⟩
  invFun η := ⟨η.1, η.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivSubtype_apply_coe (ρ : Dist X) : (equivSubtype ρ : X →₀ ℝ) = ρ.toFinsupp := (rfl)

@[simp, grind =]
lemma equivSubtype_symm_apply_toFinsupp (η : {η : X →₀ ℝ // η.IsProbMeasure}) :
    (equivSubtype.symm η).toFinsupp = η.1 := (rfl)

/-- Canonical equivalence between $\mathcal{D}(X)$ and finitely supported Mathlib `PMF`s
`{p : PMF X // p.support.Finite}`. -/
noncomputable def equivPMFFiniteSupport : Dist X ≃ {p : PMF X // p.support.Finite} :=
  equivSubtype.trans Finsupp.probMeasureEquivPMFFiniteSupport

/-- Canonical equivalence between $\mathcal{D}(X)$ and Mathlib's standard simplex
`Convexity.StdSimplex ℝ X`. -/
def equivStdSimplex : Dist X ≃ Convexity.StdSimplex ℝ X :=
  equivSubtype.trans Finsupp.probMeasureEquivStdSimplex

/-- The unit (`return` / Dirac delta distribution) $\eta_{\mathcal{D}}(x) \in \mathcal{D}(X)$
assigning all probability mass $1$ to $x$ (Section 2, line 154). -/
noncomputable def pure (x : X) : Dist X :=
  ⟨Finsupp.single x 1, Finsupp.isProbMeasure_single x⟩

@[simp, grind =]
lemma pure_toFinsupp (x : X) : (pure x).toFinsupp = Finsupp.single x 1 := (rfl)

@[simp, grind =]
lemma pure_apply [DecidableEq X] (x y : X) :
    pure x y = if x = y then 1 else 0 :=
  Finsupp.single_apply

@[simp]
lemma pure_apply_self (x : X) : pure x x = 1 := by
  classical
  simp

/-- Monadic bind $(\rho \mathbin{\bind} f)(y) = \sum_{x \in X} f(x)(y)\cdot\rho(x)$ on
$\mathcal{D}$, defined as the Markov linear combination `Finsupp.linearCombination`
(Section 2, line 154). -/
noncomputable def bind (ρ : Dist X) (f : X → Dist Y) : Dist Y :=
  ⟨Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp) ρ.toFinsupp,
    ρ.isProbMeasure.linearCombination (fun x ↦ (f x).isProbMeasure)⟩

@[simp, grind =]
lemma bind_toFinsupp (ρ : Dist X) (f : X → Dist Y) :
    (bind ρ f).toFinsupp =
      Finsupp.linearCombination ℝ (fun x ↦ (f x).toFinsupp) ρ.toFinsupp :=
  (rfl)

/-- Explicit marginalization formula for `Dist.bind`:
$(f \mathbin{\bind} \rho)(y) = \sum_{x \in \mathrm{supp}(\rho)} \rho(x) \cdot f(x)(y)$
(Section 2, line 154). -/
@[simp, grind =]
lemma bind_apply (ρ : Dist X) (f : X → Dist Y) (y : Y) :
    bind ρ f y = ∑ x ∈ ρ.support, ρ x * f x y := by
  change (ρ.toFinsupp.sum (fun x r ↦ r • (f x).toFinsupp)) y = _
  rw [Finsupp.sum_apply]
  rfl

/-- On a finite type $X$, `(bind ρ f) y` sums `f x y * ρ x` over all $x \in X$, matching the paper's
equation $(f \mathbin{\bind} \rho)(y) = \sum_{x \in X} f(x)(y)\cdot\rho(x)$ (Section 2,
line 154). -/
lemma bind_apply_fintype [Fintype X] (ρ : Dist X) (f : X → Dist Y) (y : Y) :
    bind ρ f y = ∑ x : X, f x y * ρ x := by
  rw [bind_apply]
  change ρ.toFinsupp.sum (fun x r ↦ r * f x y) = _
  rw [Finsupp.sum_fintype ρ.toFinsupp (fun x r ↦ r * f x y) (fun _ ↦ zero_mul _)]
  exact Finset.sum_congr rfl (fun x _ ↦ mul_comm (ρ x) (f x y))

/-- Functorial pushforward `Dist.map g ρ` of a distribution $\rho \in \mathcal{D}(X)$ along
$g : X \to Y$. -/
noncomputable def map (g : X → Y) (ρ : Dist X) : Dist Y :=
  bind ρ (fun x ↦ pure (g x))

@[simp]
lemma map_toFinsupp (g : X → Y) (ρ : Dist X) :
    (map g ρ).toFinsupp = Finsupp.mapDomain g ρ.toFinsupp := by
  ext y
  classical
  simp only [toFinsupp_apply, map, bind_apply, pure_apply, Finsupp.mapDomain_apply_sum_filter,
    mul_ite, mul_one, mul_zero, Finset.sum_filter]
  rfl

noncomputable instance : Monad Dist where
  pure := pure
  bind := bind
  map := map

@[simp]
lemma pure_def (x : X) : (Pure.pure x : Dist X) = pure x := (rfl)

@[simp]
lemma bind_def (ρ : Dist X) (f : X → Dist Y) : (ρ >>= f) = bind ρ f := (rfl)

@[simp]
lemma map_def (g : X → Y) (ρ : Dist X) : (g <$> ρ) = map g ρ := (rfl)

@[simp]
lemma pure_bind (x : X) (f : X → Dist Y) : bind (pure x) f = f x := by
  rw [← toFinsupp_inj, bind_toFinsupp, pure_toFinsupp, Finsupp.linearCombination_single_one]

@[simp]
lemma bind_pure (ρ : Dist X) : bind ρ pure = ρ := by
  rw [← toFinsupp_inj]
  exact congrArg Tens.toFinsupp (Tens.bind_pure ⟨ρ.toFinsupp⟩)

@[simp]
lemma bind_assoc (ρ : Dist X) (f : X → Dist Y) (g : Y → Dist Z) :
    bind (bind ρ f) g = bind ρ (fun x ↦ bind (f x) g) := by
  rw [← toFinsupp_inj]
  exact congrArg Tens.toFinsupp
    (Tens.bind_assoc ⟨ρ.toFinsupp⟩ (fun x ↦ ⟨(f x).toFinsupp⟩) (fun y ↦ ⟨(g y).toFinsupp⟩))

instance : LawfulMonad Dist := LawfulMonad.mk'
  (id_map := bind_pure)
  (pure_bind := pure_bind)
  (bind_assoc := bind_assoc)
  (bind_pure_comp := fun _ _ ↦ rfl)

/-- Commutativity of the distribution monad $\mathcal{D}$ (Section 3.2, line 318). -/
instance : CommMonad Dist where
  bind_comm {α β γ} ρ₁ ρ₂ k := by
    rw [← toFinsupp_inj]
    exact congrArg Tens.toFinsupp
      (Tens.bind_comm ⟨ρ₁.toFinsupp⟩ ⟨ρ₂.toFinsupp⟩ (fun a b ↦ ⟨(k a b).toFinsupp⟩))

/-- The joint distribution $\hat{\rho}(x, y) := f(x)(y)\cdot\rho(x)$ on $X \times Y$ induced by
prior $\rho \in \mathcal{D}(X)$ and Markov kernel $f : X \to \mathcal{D}(Y)$
(Section 2, line 154). -/
noncomputable def joint (ρ : Dist X) (f : X → Dist Y) : Dist (X × Y) :=
  bind ρ (fun x ↦ bind (f x) (fun y ↦ pure (x, y)))

/-- Pointwise formula $\hat{\rho}(x, y) = f(x)(y)\cdot\rho(x)$ for the two-stage joint distribution
(Section 2, line 154). -/
@[simp, grind =]
lemma joint_apply (ρ : Dist X) (f : X → Dist Y) (p : X × Y) :
    joint ρ f p = f p.1 p.2 * ρ p.1 := by
  classical
  rcases p with ⟨x₀, y₀⟩
  simp only [joint, bind_apply, pure_apply, Prod.mk.injEq]
  have inner_eq : ∀ x : X,
      (∑ y ∈ (f x).support, f x y * (if x = x₀ ∧ y = y₀ then (1 : ℝ) else 0)) =
        if x = x₀ then f x₀ y₀ else 0 := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      by_cases hy : y₀ ∈ (f x).support
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        exact (Finsupp.notMem_support_iff.mp hy).symm
    · simp [hx]
  simp_rw [inner_eq, mul_ite, mul_zero, Finset.sum_ite_eq']
  by_cases hx₀ : x₀ ∈ ρ.support
  · simp only [hx₀, ↓reduceIte, mul_comm]
  · simp only [hx₀, ↓reduceIte]
    rw [← toFinsupp_apply ρ x₀, Finsupp.notMem_support_iff.mp hx₀, mul_zero]

/-- Marginalizing the joint distribution $\hat{\rho}(x, y) = f(x)(y)\cdot\rho(x)$ over $X$
(projecting onto the second coordinate $Y$) yields $f \mathbin{\bind} \rho$
(Section 2, line 154). -/
@[simp]
theorem secondMarginal_joint (ρ : Dist X) (f : X → Dist Y) :
    map (Prod.snd : X × Y → Y) (joint ρ f) = bind ρ f := by
  rw [map, joint, bind_assoc]
  congr 1
  funext x
  rw [bind_assoc]
  simp

/-- Marginalizing the joint distribution $\hat{\rho}(x, y) = f(x)(y)\cdot\rho(x)$ over $Y$
(projecting onto the first coordinate $X$) recovers $\rho$. -/
@[simp]
theorem firstMarginal_joint (ρ : Dist X) (f : X → Dist Y) :
    map (Prod.fst : X × Y → X) (joint ρ f) = ρ := by
  rw [map, joint, bind_assoc]
  have hconst : (fun x ↦ bind (bind (f x) (fun y ↦ pure (x, y))) (fun p ↦ pure p.1)) = pure := by
    funext x
    rw [bind_assoc]
    ext x'
    classical
    simp only [pure_bind, bind_apply, pure_apply, ← Finset.sum_mul, sum_support_eq_one, one_mul]
  rw [hconst, bind_pure]

/-- Independent product distribution $\rho_1 \otimes \rho_2 \in \mathcal{D}(X \times Y)$
(Section 3.2, line 318). -/
noncomputable def prod (ρ₁ : Dist X) (ρ₂ : Dist Y) : Dist (X × Y) :=
  joint ρ₁ (fun _ ↦ ρ₂)

@[simp, grind =]
lemma prod_apply (ρ₁ : Dist X) (ρ₂ : Dist Y) (p : X × Y) :
    prod ρ₁ ρ₂ p = ρ₁ p.1 * ρ₂ p.2 := by
  rw [prod, joint_apply, mul_comm]

/-! #### Distributions over Booleans as single probabilities (Section 2, lines 155–156) -/

/-- The probability $\rho(\mathbf{True}) \in [0, 1]$ assigned to `true` by a Boolean distribution
$\rho \in \mathcal{D}(\mathbb{B})$ (Section 2, lines 155–156). -/
def trueProb (ρ : Dist Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨ρ true, ρ.nonneg true, ρ.le_one true⟩

@[simp, grind =]
lemma trueProb_coe (ρ : Dist Bool) : (ρ.trueProb : ℝ) = ρ true := (rfl)

lemma false_add_true (ρ : Dist Bool) : ρ false + ρ true = 1 := by
  have h := ρ.sum_univ_eq_one
  simpa [Fintype.sum_bool, add_comm] using h

lemma apply_false_eq_one_sub_true (ρ : Dist Bool) : ρ false = 1 - ρ true := by
  linarith [ρ.false_add_true]

/-- Construct a Boolean probability distribution in $\mathcal{D}(\mathbb{B})$ from a single
probability $p \in [0, 1]$ for `true` (Section 2, lines 155–156). -/
noncomputable def ofTrueProb (p : Set.Icc (0 : ℝ) 1) : Dist Bool :=
  ⟨Finsupp.equivFunOnFinite.symm (fun b : Bool ↦ if b then (p : ℝ) else 1 - (p : ℝ)), by
    rw [Finsupp.isProbMeasure_iff]
    refine ⟨fun b ↦ ?_, ?_⟩
    · cases b
      · change 0 ≤ 1 - (p : ℝ)
        linarith [p.2.2]
      · exact p.2.1
    · rw [Finsupp.mass_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp⟩

@[simp, grind =]
lemma ofTrueProb_true (p : Set.Icc (0 : ℝ) 1) : ofTrueProb p true = (p : ℝ) := (rfl)

@[simp, grind =]
lemma ofTrueProb_false (p : Set.Icc (0 : ℝ) 1) : ofTrueProb p false = 1 - (p : ℝ) := (rfl)

/-- Canonical bijection $\mathcal{D}(\mathbb{B}) \simeq [0, 1]$ identifying distributions over
Booleans with single probabilities for `true` (Section 2, lines 155–156). -/
noncomputable def boolEquivIcc : Dist Bool ≃ Set.Icc (0 : ℝ) 1 where
  toFun := trueProb
  invFun := ofTrueProb
  left_inv ρ := by
    ext b
    cases b
    · simp [apply_false_eq_one_sub_true]
    · rfl
  right_inv p := by
    ext
    rfl

@[simp, grind =]
lemma boolEquivIcc_apply_coe (ρ : Dist Bool) : (boolEquivIcc ρ : ℝ) = ρ true := (rfl)

@[simp, grind =]
lemma boolEquivIcc_symm_apply (p : Set.Icc (0 : ℝ) 1) :
    boolEquivIcc.symm p = ofTrueProb p := (rfl)

end Dist

/-- The canonical encoding inclusion $\mathrm{enc} : \mathcal{D}(X) \to \mathcal{T}(X)$ embedding
finitely supported probability distributions into real weight tensors (Section 2, line 157 and
Section 4, lines 367–377). -/
def encDist {X : Type u} (ρ : Dist X) : Tens X := ⟨ρ.toFinsupp⟩

@[simp, grind =]
lemma encDist_apply {X : Type u} (ρ : Dist X) (x : X) : encDist ρ x = ρ x := (rfl)

/-- The encoding $\mathrm{enc} : \mathcal{D}(X) \to \mathcal{T}(X)$ sends the delta distribution
$\delta_x = \eta_{\mathcal{D}}(x)$ on an element $x$ to the one-hot encoding
$e_x = \eta_{\mathcal{T}}(x)$ on the same element (Section 4, lines 367–368). -/
@[simp]
theorem encDist_pure {X : Type u} (x : X) : encDist (Dist.pure x) = Tens.pure x := (rfl)

/-- The encoding $\mathrm{enc} : \mathcal{D}(X) \to \mathcal{T}(X)$ commutes with monadic bind,
reflecting that "the tensor monad $\mathcal{T}$ works with the same equations" as $\mathcal{D}$
(Section 2, line 157). -/
@[simp]
theorem encDist_bind {X Y : Type u} (ρ : Dist X) (f : X → Dist Y) :
    encDist (Dist.bind ρ f) = Tens.bind (encDist ρ) (fun x ↦ encDist (f x)) := (rfl)

/-- The encoding $\mathrm{enc}$ commutes with functorial pushforward `map`. -/
@[simp]
theorem encDist_map {X Y : Type u} (g : X → Y) (ρ : Dist X) :
    encDist (Dist.map g ρ) = Tens.map g (encDist ρ) := (rfl)

/-- The encoding $\mathrm{enc}$ sends the independent product distribution $\rho_1 \otimes \rho_2$
to the tensor outer product $\mathrm{enc}(\rho_1) \otimes \mathrm{enc}(\rho_2)$. -/
@[simp]
theorem encDist_prod {X Y : Type u} (ρ₁ : Dist X) (ρ₂ : Dist Y) :
    encDist (Dist.prod ρ₁ ρ₂) = Tens.outer (encDist ρ₁) (encDist ρ₂) := by
  ext p
  simp

/-- The canonical inclusion $\mathrm{enc} : \mathcal{D} \to \mathcal{T}$ bundled as a
`TypeMonadHom`. -/
def encDistHom : TypeMonadHom Dist.{u} Tens.{u} where
  app ρ := encDist ρ
  map_pure x := encDist_pure x
  map_bind ρ f := encDist_bind ρ f

@[simp, grind =]
lemma encDistHom_app {X : Type u} (ρ : Dist X) : encDistHom.app ρ = encDist ρ := (rfl)

/-- The canonical inclusion $\mathrm{enc} : \mathcal{D} \to \mathcal{T}$ bundled as a categorical
monad morphism `CategoryTheory.ofTypeMonad Dist ⟶ CategoryTheory.ofTypeMonad Tens`. -/
noncomputable def encDistMonadHom :
    ofTypeMonad Dist.{u} ⟶ ofTypeMonad Tens.{u} :=
  TypeMonadHom.equivMonadHom Dist.{u} Tens.{u} encDistHom

@[simp, grind =]
lemma encDistMonadHom_app {X : Type u} (ρ : Dist X) :
    ((encDistMonadHom.app X).hom ρ) = encDist ρ := (rfl)

end DistMonad

end Papers.arxiv_2606_19279
