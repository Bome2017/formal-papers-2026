module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Function.Conjugate

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Conjugacy, Koopman Operators, and Intertwining Representations

This module formalizes Section 2 (`\label{sec:background}`) and the pointwise multiplicativity
property from Appendix A (`\label{eq:composition_preserves_products}`) of Godara, Tay, and
Mattar, *"Beyond DSA: Conjugacy-based Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`),
using `Function.Semiconj`, `PaperLib.Dynamics.Semigroup.Koopman`, and
`PaperLib.Dynamics.KoopmanOperator.Basic`.

## Main declarations

* `Papers.«arxiv-2607.04493».IsConjugate`, `Papers.«arxiv-2607.04493».IsTopConjugate`:
  state-space and topological conjugacy (`\label{eq:spatial_conjugacy}`).
* `Papers.«arxiv-2607.04493».IsConjugate.equivFixedPointsIterate`,
  `Papers.«arxiv-2607.04493».IsConjugate.ncard_fixedPoints_iterate_eq`: periodic-point bijection
  and equality of periodic-point counts under conjugacy.
* `Papers.«arxiv-2607.04493».compOp`, `Papers.«arxiv-2607.04493».compLinearMap`,
  `Papers.«arxiv-2607.04493».compLinearEquiv`, `Papers.«arxiv-2607.04493».compAlgHom`,
  `Papers.«arxiv-2607.04493».compAlgEquiv`: pullback composition operator $\mathcal{C}_h$
  (`v ↦ v ∘ h`), including multiplicativity (`\label{eq:composition_preserves_products}`).
* `Papers.«arxiv-2607.04493».compOp_comp_discreteKoopmanOp`,
  `Papers.«arxiv-2607.04493».compLinearMap_comp_discreteKoopmanLinearMap`,
  `Papers.«arxiv-2607.04493».compAlgHom_comp_discreteKoopmanAlgHom`,
  `Papers.«arxiv-2607.04493».compMeasurePreserving_comp_koopmanL2CLM`: Koopman intertwining
  $\mathcal{C}_h \mathcal{K}_g = \mathcal{K}_f \mathcal{C}_h$ (`\label{eq:koopman_intertwining}`).
* `Papers.«arxiv-2607.04493».matrix_intertwining_mulVec`,
  `Papers.«arxiv-2607.04493».matrix_intertwining_eq`,
  `Papers.«arxiv-2607.04493».matrix_similarity_iff`: matrix intertwining $P F = G P$ and
  similarity $G = P F P^{-1}$ (`\label{eq:matrix_intertwining}`, `\label{eq:matrix_similarity}`).

## Source correspondence

* Section 2.1 (`\label{sec:bg-conjugacy}`, Eq. `\label{eq:spatial_conjugacy}`) $\leftrightarrow$
  `IsConjugate`, `IsTopConjugate`, `equivFixedPointsIterate`.
* Section 2.2 (`\label{sec:bg-koopman}`) $\leftrightarrow$
  `Dynamics.Semigroup.discreteKoopmanOp`, `Dynamics.Semigroup.discreteKoopmanLinearMap`,
  `MeasureTheory.koopmanL2CLM`.
* Section 2.3 (`\label{sec:bg-composition}`, Eq. `\label{eq:koopman_intertwining}`)
  $\leftrightarrow$ `compOp`, `compLinearMap`, `compAlgHom`, `compOp_comp_discreteKoopmanOp`,
  `compLinearMap_comp_discreteKoopmanLinearMap`, `compMeasurePreserving_comp_koopmanL2CLM`.
* Section 2.4 (`\label{sec:bg-matrix}`, Eqs. `\label{eq:koopman_matrix_representations}`,
  `\label{eq:composition_matrix_condition}`, `\label{eq:matrix_intertwining}`,
  `\label{eq:matrix_similarity}`) $\leftrightarrow$ `matrix_intertwining_mulVec`,
  `matrix_intertwining_eq`, `matrix_similarity_iff`;
  `not_matrix_intertwining_of_linearDependent_finTwo`
  records that linear independence of $\Phi$ is necessary for $P F = G P$ to follow from
  pointwise action on $\Phi(x)$.
* Appendix A (`\label{eq:composition_preserves_products}`) $\leftrightarrow$ `compOp_mul`.
-/

public section

open Filter Function MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2607_04493

/-! ### 1. State-Space and Topological Conjugacy -/

section Conjugacy

/-- Two discrete-time dynamical systems $f : X \to X$ and $g : Y \to Y$ are (state-space)
conjugate if there exists a bijection $h : X \simeq Y$ satisfying $h \circ f = g \circ h$
(`\label{eq:spatial_conjugacy}`). -/
def IsConjugate {X Y : Type*} (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ Y, Function.Semiconj h f g

theorem isConjugate_def {X Y : Type*} (f : X → X) (g : Y → Y) :
    IsConjugate f g = (∃ h : X ≃ Y, Function.Semiconj h f g) := by
  rfl

@[simp, grind =]
theorem isConjugate_iff {X Y : Type*} (f : X → X) (g : Y → Y) :
    IsConjugate f g ↔ ∃ h : X ≃ Y, Function.Semiconj h f g := by
  exact Iff.rfl

/-- Two topological dynamical systems $f : X \to X$ and $g : Y \to Y$ are topologically
conjugate if there exists a homeomorphism $h : X \simeqₜ Y$ satisfying $h \circ f = g \circ h$
(`\label{eq:spatial_conjugacy}`). -/
def IsTopConjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ₜ Y, Function.Semiconj h f g

theorem isTopConjugate_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) :
    IsTopConjugate f g = (∃ h : X ≃ₜ Y, Function.Semiconj h f g) := by
  rfl

@[simp, grind =]
theorem isTopConjugate_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) :
    IsTopConjugate f g ↔ ∃ h : X ≃ₜ Y, Function.Semiconj h f g := by
  exact Iff.rfl

/-- Every topological conjugacy is in particular a state-space conjugacy. -/
theorem IsTopConjugate.isConjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (h : IsTopConjugate f g) : IsConjugate f g := by
  rcases h with ⟨e, he⟩
  exact ⟨e.toEquiv, he⟩

/-- Conjugacy is reflexive. -/
theorem isConjugate_refl {X : Type*} (f : X → X) : IsConjugate f f :=
  ⟨Equiv.refl X, Function.Semiconj.id_left⟩

/-- Conjugacy is symmetric. -/
theorem IsConjugate.symm {X Y : Type*} {f : X → X} {g : Y → Y} (h : IsConjugate f g) :
    IsConjugate g f := by
  rcases h with ⟨e, he⟩
  exact ⟨e.symm, he.inverse_left e.left_inv e.right_inv⟩

/-- Conjugacy is transitive. -/
theorem IsConjugate.trans {X Y Z : Type*} {f : X → X} {g : Y → Y} {k : Z → Z}
    (h₁ : IsConjugate f g) (h₂ : IsConjugate g k) : IsConjugate f k := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, he₂.comp_left he₁⟩

/-- Topological conjugacy is reflexive. -/
theorem isTopConjugate_refl {X : Type*} [TopologicalSpace X] (f : X → X) :
    IsTopConjugate f f :=
  ⟨Homeomorph.refl X, Function.Semiconj.id_left⟩

/-- Topological conjugacy is symmetric. -/
theorem IsTopConjugate.symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (h : IsTopConjugate f g) : IsTopConjugate g f := by
  rcases h with ⟨e, he⟩
  exact ⟨e.symm, he.inverse_left e.left_inv e.right_inv⟩

/-- Topological conjugacy is transitive. -/
theorem IsTopConjugate.trans {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → X} {g : Y → Y} {k : Z → Z}
    (h₁ : IsTopConjugate f g) (h₂ : IsTopConjugate g k) : IsTopConjugate f k := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, he₂.comp_left he₁⟩

/-- A conjugating bijection intertwines all forward iterates $f^{[n]}$ and $g^{[n]}$. -/
theorem semiconj_iterate {X Y : Type*} {h : X → Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) (n : ℕ) :
    Function.Semiconj h (f^[n]) (g^[n]) :=
  hconj.iterate_right n

/-- A conjugating bijection $h : X \simeq Y$ with $h \circ f = g \circ h$ induces a bijection
between the period-$n$ fixed-point sets $\{x \in X \mid f^{[n]}(x) = x\}$ and
$\{y \in Y \mid g^{[n]}(y) = y\}$. -/
def equivFixedPointsIterate {X Y : Type*} {f : X → X} {g : Y → Y}
    (h : X ≃ Y) (hconj : Function.Semiconj h f g) (n : ℕ) :
    Function.fixedPoints (f^[n]) ≃ Function.fixedPoints (g^[n]) where
  toFun x := ⟨h x.1, by
    change g^[n] (h x.1) = h x.1
    rw [← (semiconj_iterate hconj n).eq x.1, x.2]⟩
  invFun y := ⟨h.symm y.1, by
    change f^[n] (h.symm y.1) = h.symm y.1
    have hsymm : Function.Semiconj h.symm g f := hconj.inverse_left h.left_inv h.right_inv
    rw [← (semiconj_iterate hsymm n).eq y.1, y.2]⟩
  left_inv x := Subtype.ext (h.symm_apply_apply x.1)
  right_inv y := Subtype.ext (h.apply_symm_apply y.1)

@[simp]
theorem equivFixedPointsIterate_apply {X Y : Type*} {f : X → X} {g : Y → Y}
    (h : X ≃ Y) (hconj : Function.Semiconj h f g) (n : ℕ)
    (x : Function.fixedPoints (f^[n])) :
    ((equivFixedPointsIterate h hconj n x : Y)) = h x.1 := by
  rfl

/-- Conjugate systems have equal cardinalities (`Nat.card`) of period-$n$ fixed points. -/
theorem IsConjugate.ncard_fixedPoints_iterate_eq {X Y : Type*} {f : X → X} {g : Y → Y}
    (hc : IsConjugate f g) (n : ℕ) :
    Nat.card (Function.fixedPoints (f^[n])) = Nat.card (Function.fixedPoints (g^[n])) := by
  rcases hc with ⟨h, hconj⟩
  exact Nat.card_congr (equivFixedPointsIterate h hconj n)

end Conjugacy

/-! ### 2. Composition Operators and Koopman Intertwining -/

section CompositionOperators

/-- The pullback composition operator $(\mathcal{C}_h v)(x) = v(h(x))$ induced by a map
$h : X \to Y$ (`\label{sec:bg-composition}`). -/
def compOp {X Y F : Type*} (h : X → Y) (v : Y → F) : X → F :=
  v ∘ h

theorem compOp_def {X Y F : Type*} (h : X → Y) (v : Y → F) :
    compOp h v = v ∘ h := by
  rfl

@[simp, grind =]
theorem compOp_apply {X Y F : Type*} (h : X → Y) (v : Y → F) (x : X) :
    compOp h v x = v (h x) := by
  rfl

@[simp]
theorem compOp_id {X F : Type*} (v : X → F) : compOp id v = v := by
  rfl

theorem compOp_comp {X Y Z F : Type*} (h₁ : X → Y) (h₂ : Y → Z) (v : Z → F) :
    compOp (h₂ ∘ h₁) v = compOp h₁ (compOp h₂ v) := by
  rfl

@[simp]
theorem compOp_one {X Y F : Type*} [One F] (h : X → Y) : compOp h (1 : Y → F) = 1 := by
  rfl

/-- Every composition operator preserves pointwise products:
$\mathcal{C}_h(u v) = (\mathcal{C}_h u)(\mathcal{C}_h v)$
(`\label{eq:composition_preserves_products}`). -/
@[simp]
theorem compOp_mul {X Y F : Type*} [Mul F] (h : X → Y) (u v : Y → F) :
    compOp h (u * v) = compOp h u * compOp h v := by
  rfl

/-- Composition operator $\mathcal{C}_h : (Y \to F) \to_\mathbb{k} (X \to F)$ bundled as a
`𝕜`-linear map. -/
def compLinearMap (𝕜 : Type*) {X Y F : Type*} [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]
    (h : X → Y) : (Y → F) →ₗ[𝕜] (X → F) where
  toFun := compOp h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_compLinearMap (𝕜 : Type*) {X Y F : Type*} [Semiring 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] (h : X → Y) :
    (compLinearMap 𝕜 h : (Y → F) → (X → F)) = compOp h := by
  rfl

@[simp, grind =]
theorem compLinearMap_apply (𝕜 : Type*) {X Y F : Type*} [Semiring 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] (h : X → Y) (v : Y → F) (x : X) :
    compLinearMap 𝕜 h v x = v (h x) := by
  rfl

/-- Composition operator $\mathcal{C}_h : (Y \to F) \simeq_\mathbb{k} (X \to F)$ induced by a
bijection $h : X \simeq Y$. -/
def compLinearEquiv (𝕜 : Type*) {X Y F : Type*} [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]
    (h : X ≃ Y) : (Y → F) ≃ₗ[𝕜] (X → F) where
  toFun := compOp h
  invFun := compOp h.symm
  left_inv v := by
    ext y
    simp
  right_inv u := by
    ext x
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem compLinearEquiv_apply (𝕜 : Type*) {X Y F : Type*} [Semiring 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] (h : X ≃ Y) (v : Y → F) (x : X) :
    compLinearEquiv 𝕜 h v x = v (h x) := by
  rfl

@[simp, grind =]
theorem compLinearEquiv_symm_apply (𝕜 : Type*) {X Y F : Type*} [Semiring 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] (h : X ≃ Y) (u : X → F) (y : Y) :
    (compLinearEquiv 𝕜 h).symm u y = u (h.symm y) := by
  rfl

/-- Composition operator $\mathcal{C}_h : (Y \to A) \to_R (X \to A)$ bundled as an `R`-algebra
homomorphism, reflecting multiplicativity (`\label{eq:composition_preserves_products}`). -/
def compAlgHom (R A : Type*) {X Y : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (h : X → Y) : (Y → A) →ₐ[R] (X → A) where
  toFun := compOp h
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =]
theorem compAlgHom_apply (R A : Type*) {X Y : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (h : X → Y) (v : Y → A) (x : X) :
    compAlgHom R A h v x = v (h x) := by
  rfl

/-- Composition operator $\mathcal{C}_h : (Y \to A) \simeq_R (X \to A)$ bundled as an `R`-algebra
isomorphism for a bijection $h : X \simeq Y$. -/
def compAlgEquiv (R A : Type*) {X Y : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (h : X ≃ Y) : (Y → A) ≃ₐ[R] (X → A) where
  toFun := compOp h
  invFun := compOp h.symm
  left_inv v := by
    ext y
    simp
  right_inv u := by
    ext x
    simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =]
theorem compAlgEquiv_apply (R A : Type*) {X Y : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (h : X ≃ Y) (v : Y → A) (x : X) :
    compAlgEquiv R A h v x = v (h x) := by
  rfl

@[simp, grind =]
theorem compAlgEquiv_symm_apply (R A : Type*) {X Y : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (h : X ≃ Y) (u : X → A) (y : Y) :
    (compAlgEquiv R A h).symm u y = u (h.symm y) := by
  rfl

/-- **Operator intertwining (`\label{eq:koopman_intertwining}`)**: if $h \circ f = g \circ h$,
then $\mathcal{C}_h \circ \mathcal{K}_g = \mathcal{K}_f \circ \mathcal{C}_h$ on observables. -/
theorem compOp_comp_discreteKoopmanOp {X Y F : Type*}
    {h : X → Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj h f g) (v : Y → F) :
    compOp h (Dynamics.Semigroup.discreteKoopmanOp g v) =
      Dynamics.Semigroup.discreteKoopmanOp f (compOp h v) := by
  ext x
  simp only [compOp_apply, Dynamics.Semigroup.discreteKoopmanOp_apply, hconj.eq x]

/-- Linear-map Koopman intertwining (`\label{eq:koopman_intertwining}`):
$\mathcal{C}_h \circ \mathcal{K}_g = \mathcal{K}_f \circ \mathcal{C}_h$ in `→ₗ[𝕜]`. -/
theorem compLinearMap_comp_discreteKoopmanLinearMap (𝕜 : Type*) {X Y F : Type*}
    [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]
    {h : X → Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj h f g) :
    (compLinearMap 𝕜 (F := F) h).comp (Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 g) =
      (Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 f).comp (compLinearMap 𝕜 h) := by
  ext v x
  simp only [LinearMap.comp_apply, compLinearMap_apply,
    Dynamics.Semigroup.discreteKoopmanLinearMap_apply, hconj.eq x]

/-- Algebra-homomorphism Koopman intertwining (`\label{eq:koopman_intertwining}`):
$\mathcal{C}_h \circ \mathcal{K}_g = \mathcal{K}_f \circ \mathcal{C}_h$ in `→ₐ[R]`. -/
theorem compAlgHom_comp_discreteKoopmanAlgHom (R A : Type*) {X Y : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A]
    {h : X → Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj h f g) :
    (compAlgHom R A h).comp (Dynamics.Semigroup.discreteKoopmanAlgHom R A g) =
      (Dynamics.Semigroup.discreteKoopmanAlgHom R A f).comp (compAlgHom R A h) := by
  ext v x
  simp only [AlgHom.comp_apply, compAlgHom_apply,
    Dynamics.Semigroup.discreteKoopmanAlgHom_apply, hconj.eq x]

/-- When $h : X \simeq Y$ conjugates $f$ and $g$, $\mathcal{K}_f$ and $\mathcal{K}_g$ are
linearly conjugate via $\mathcal{C}_h$:
$\mathcal{K}_f = \mathcal{C}_h \circ \mathcal{K}_g \circ \mathcal{C}_h^{-1}$. -/
theorem discreteKoopmanLinearMap_eq_conj_of_semiconj (𝕜 : Type*) {X Y F : Type*}
    [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]
    {h : X ≃ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj h f g) :
    Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 (F := F) f =
      (compLinearEquiv 𝕜 h).toLinearMap.comp
        ((Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 g).comp
          (compLinearEquiv 𝕜 h).symm.toLinearMap) := by
  ext u x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, compLinearEquiv_apply,
    Dynamics.Semigroup.discreteKoopmanLinearMap_apply, compLinearEquiv_symm_apply]
  have h1 : h (f x) = g (h x) := hconj.eq x
  rw [← h1, h.symm_apply_apply]

/-- $L^2$ Koopman intertwining (`\label{eq:koopman_intertwining}`): if $f : X \to X$,
$g : Y \to Y$, and $h : X \to Y$ are measure-preserving with $h \circ f = g \circ h$, then the
$L^2$ composition isometry intertwines `koopmanL2CLM g hg` and `koopmanL2CLM f hf`. -/
theorem compMeasurePreserving_comp_koopmanL2CLM {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    {f : X → X} {g : Y → Y} {h : X → Y}
    (hf : MeasurePreserving f μX μX) (hg : MeasurePreserving g μY μY)
    (hh : MeasurePreserving h μX μY) (hconj : Function.Semiconj h f g) :
    (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) h hh).toContinuousLinearMap.comp
        (koopmanL2CLM g hg) =
      (koopmanL2CLM f hf).comp
        (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) h hh).toContinuousLinearMap := by
  ext1 φ
  change (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) h hh) ((koopmanL2CLM g hg) φ) =
    (koopmanL2CLM f hf) ((Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) h hh) φ)
  rw [Lp.compMeasurePreservingₗᵢ_apply, Lp.compMeasurePreservingₗᵢ_apply,
    koopmanL2CLM_apply, koopmanL2CLM_apply, koopmanL2_apply, koopmanL2_apply,
    ← Lp.compMeasurePreserving_comp_apply φ hg hh,
    ← Lp.compMeasurePreserving_comp_apply φ hh hf]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving φ (hg.comp hh),
    Lp.coeFn_compMeasurePreserving φ (hh.comp hf)] with x hx1 hx2
  simp only [hx1, hx2, Function.comp_apply, hconj.eq x]

end CompositionOperators

/-! ### 3. Matrix Representations of the Intertwining Relation -/

section MatrixIntertwining

/-- **Matrix intertwining pointwise identity** (`\label{sec:bg-matrix}`): if
$\Phi(f(x)) = F \Phi(x)$, $\Psi(g(y)) = G \Psi(y)$, $\Psi(h(x)) = P \Phi(x)$, and
$h \circ f = g \circ h$, then $(G P) \Phi(x) = (P F) \Phi(x)$ for every $x \in X$. -/
theorem matrix_intertwining_mulVec {X Y 𝕜 : Type*} {m n : ℕ} [CommSemiring 𝕜]
    {f : X → X} {g : Y → Y} {h : X → Y}
    (Φ : X → Fin m → 𝕜) (Ψ : Y → Fin n → 𝕜)
    (F : Matrix (Fin m) (Fin m) 𝕜) (G : Matrix (Fin n) (Fin n) 𝕜)
    (P : Matrix (Fin n) (Fin m) 𝕜)
    (hconj : Function.Semiconj h f g)
    (hF : ∀ x, Φ (f x) = F *ᵥ Φ x)
    (hG : ∀ y, Ψ (g y) = G *ᵥ Ψ y)
    (hP : ∀ x, Ψ (h x) = P *ᵥ Φ x) (x : X) :
    (G * P) *ᵥ Φ x = (P * F) *ᵥ Φ x := by
  calc
    (G * P) *ᵥ Φ x = G *ᵥ (P *ᵥ Φ x) := (Matrix.mulVec_mulVec (Φ x) G P).symm
    _ = G *ᵥ Ψ (h x) := by rw [hP x]
    _ = Ψ (g (h x)) := (hG (h x)).symm
    _ = Ψ (h (f x)) := by rw [hconj.eq x]
    _ = P *ᵥ Φ (f x) := hP (f x)
    _ = P *ᵥ (F *ᵥ Φ x) := by rw [hF x]
    _ = (P * F) *ᵥ Φ x := Matrix.mulVec_mulVec (Φ x) P F

/-- Over a field $\mathbb{k}$, the coordinate observables $\phi_1, \dots, \phi_m : X \to \mathbb{k}$
are linearly independent if and only if $\{\Phi(x) : x \in X\}$ spans $\mathbb{k}^m$. -/
theorem linearIndependent_obs_iff_span_range_eq_top {X 𝕜 : Type*} {m : ℕ} [Field 𝕜]
    (Φ : X → Fin m → 𝕜) :
    LinearIndependent 𝕜 (fun (i : Fin m) (x : X) ↦ Φ x i) ↔
      Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
  constructor
  · intro hli
    by_contra hne
    have hlt : Submodule.span 𝕜 (Set.range Φ) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let c : Fin m → 𝕜 := fun i ↦ φ (Pi.single i 1)
    have hsum : (∑ i : Fin m, c i • fun x : X ↦ Φ x i) = 0 := by
      ext x
      have hmem : Φ x ∈ Submodule.span 𝕜 (Set.range Φ) :=
        Submodule.subset_span ⟨x, rfl⟩
      have hzero : φ (Φ x) = 0 := hφ hmem
      have hdecomp : Φ x = ∑ i : Fin m, Φ x i • Pi.single i (1 : 𝕜) := by
        ext k
        simp [Pi.single_apply]
      have hlin : φ (Φ x) = ∑ i : Fin m, Φ x i * c i := by
        conv_lhs => rw [hdecomp]
        simp [map_sum, map_smul, smul_eq_mul, c]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hlin.symm.trans hzero
    have hc : ∀ i, c i = 0 := fun i ↦ linearIndependent_iff'.mp hli Finset.univ c hsum i
      (Finset.mem_univ i)
    apply hφ0
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : 𝕜) := by
      ext k
      simp [Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, c, hc]
  · intro hspan
    rw [linearIndependent_iff']
    intro s c hc i hi
    let f : (Fin m → 𝕜) →ₗ[𝕜] 𝕜 :=
      { toFun := fun v ↦ ∑ j ∈ s, c j * v j
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          congr 1
          ext j
          ring }
    have hker : Submodule.span 𝕜 (Set.range Φ) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have hx := congrFun hc x
      simpa [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
    have hf_top : ∀ v : Fin m → 𝕜, f v = 0 := by
      intro v
      have hv : v ∈ Submodule.span 𝕜 (Set.range Φ) := hspan ▸ Submodule.mem_top
      exact hker hv
    have hsingle := hf_top (Pi.single i 1)
    simpa [f, hi, Pi.single_apply] using hsingle

/-- **Matrix intertwining equation** (`\label{eq:matrix_intertwining}`): when the dictionary
vectors $\{\Phi(x) : x \in X\}$ span $\mathbb{k}^m$, pointwise equality
$(G P)\Phi(x) = (P F)\Phi(x)$ for all $x \in X$ yields $P F = G P$. -/
theorem matrix_intertwining_eq {X Y 𝕜 : Type*} {m n : ℕ} [Field 𝕜]
    {f : X → X} {g : Y → Y} {h : X → Y}
    (Φ : X → Fin m → 𝕜) (Ψ : Y → Fin n → 𝕜)
    (F : Matrix (Fin m) (Fin m) 𝕜) (G : Matrix (Fin n) (Fin n) 𝕜)
    (P : Matrix (Fin n) (Fin m) 𝕜)
    (hconj : Function.Semiconj h f g)
    (hF : ∀ x, Φ (f x) = F *ᵥ Φ x)
    (hG : ∀ y, Ψ (g y) = G *ᵥ Ψ y)
    (hP : ∀ x, Ψ (h x) = P *ᵥ Φ x)
    (hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤) :
    P * F = G * P := by
  have hmul : ∀ v : Fin m → 𝕜, (G * P) *ᵥ v = (P * F) *ᵥ v := by
    intro v
    have hv : v ∈ Submodule.span 𝕜 (Set.range Φ) := hspan ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨x, rfl⟩
      exact matrix_intertwining_mulVec Φ Ψ F G P hconj hF hG hP x
    | zero => simp
    | add _ _ _ _ hu hv => simp [Matrix.mulVec_add, hu, hv]
    | smul a _ _ hu => simp [Matrix.mulVec_smul, hu]
  ext j i
  have hcol := congrFun (hmul (Pi.single i 1)) j
  simpa [Matrix.mulVec_single, Matrix.col_apply] using hcol.symm

/-- Corollary of `matrix_intertwining_eq` using linear independence of the observable
functions $\phi_1, \dots, \phi_m : X \to \mathbb{k}$. -/
theorem matrix_intertwining_eq_of_linearIndependent {X Y 𝕜 : Type*} {m n : ℕ} [Field 𝕜]
    {f : X → X} {g : Y → Y} {h : X → Y}
    (Φ : X → Fin m → 𝕜) (Ψ : Y → Fin n → 𝕜)
    (F : Matrix (Fin m) (Fin m) 𝕜) (G : Matrix (Fin n) (Fin n) 𝕜)
    (P : Matrix (Fin n) (Fin m) 𝕜)
    (hconj : Function.Semiconj h f g)
    (hF : ∀ x, Φ (f x) = F *ᵥ Φ x)
    (hG : ∀ y, Ψ (g y) = G *ᵥ Ψ y)
    (hP : ∀ x, Ψ (h x) = P *ᵥ Φ x)
    (hli : LinearIndependent 𝕜 (fun (i : Fin m) (x : X) ↦ Φ x i)) :
    P * F = G * P :=
  matrix_intertwining_eq Φ Ψ F G P hconj hF hG hP
    ((linearIndependent_obs_iff_span_range_eq_top Φ).mp hli)

/-- **Matrix similarity equivalence** (`\label{eq:matrix_similarity}`): when $m = n$ and
$P$ is invertible (`IsUnit P`), $P F = G P$ holds if and only if $G = P F P^{-1}$. -/
theorem matrix_similarity_iff {𝕜 : Type*} {m : ℕ} [CommRing 𝕜]
    (F G P : Matrix (Fin m) (Fin m) 𝕜) (hP : IsUnit P) :
    P * F = G * P ↔ G = P * F * P⁻¹ := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  constructor
  · intro h
    calc
      G = G * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hdet, Matrix.mul_one]
      _ = (G * P) * P⁻¹ := by rw [Matrix.mul_assoc]
      _ = P * F * P⁻¹ := by rw [← h]
  · intro h
    subst h
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.mul_one]

/-- Non-triviality / sharpness check for Section 2.4: without spanning/linear independence of
$\Phi$, the pointwise identities $\Phi(f(x)) = F \Phi(x)$, $\Psi(g(y)) = G \Psi(y)$, and
$\Psi(h(x)) = P \Phi(x)$ do not force $P F = G P$. -/
theorem not_matrix_intertwining_of_linearDependent_finTwo :
    let Φ : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    Function.Semiconj (id : ℝ → ℝ) id id ∧
      (∀ x, Φ (id x) = F *ᵥ Φ x) ∧
      (∀ y, Φ (id y) = G *ᵥ Φ y) ∧
      (∀ x, Φ (id x) = P *ᵥ Φ x) ∧
      P * F ≠ G * P := by
  dsimp only
  refine ⟨Function.Semiconj.id_left, ?_, ?_, ?_, ?_⟩
  · intro _
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · intro _
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · intro _
    simp
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp at h11

end MatrixIntertwining

end Papers.arxiv_2607_04493
