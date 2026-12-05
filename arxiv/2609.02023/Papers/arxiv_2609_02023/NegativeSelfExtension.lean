module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing He, Panyue Zhou, "A negative answer to
   a question on tilting objects and two-term complexes", arXiv:2609.02023,
   https://arxiv.org/abs/2609.02023v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SiltingMutation.AlgebraicEnhancement
public import Papers.arxiv_2609_02023.TiltingPresentation

/-!
# Presentation Subcategory, Negative Self-Extension of $\mathbb{P}_M(T)$, and Main Theorem

This module completes the formalization of Jing He and Panyue Zhou's counterexample
(`arXiv:2609.02023v1`):

1. **Section 2 (`pr(M)`, `F_M`, `\mathbb{P}_M`, and degree-$(-1)$ obstruction)**: defines the
   two-term presentation predicate `IsPresentedBy M X` ($\mathrm{pr}(M)$), the restricted Yoneda
   equivalence `restrictedYoneda` / `restrictedYonedaEquiv`
   ($F_M : \mathrm{add}(M) \xrightarrow{\sim} \mathrm{proj}\,B$ for $B = \mathrm{End}(M)$), the
   presentation functor image `presentationComplex` ($\mathbb{P}_M$), and the degree-$(-1)$
   Hom identification `twoTermNegExtLinearEquiv`.
2. **Section 3.3 Corollary (`T \in \mathrm{pr}(M)`)**: establishes `isPresentedBy_tiltingT` for
   $T = \Sigma\Lambda$ using the presentation triangle $E \xrightarrow{f} C \to T \to \Sigma E$.
3. **Section 4.1 (`\dim_k \mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E) = 1`)**: constructs
   the chain map $g : C \to E$ supported on $P_4 \xrightarrow{\beta\gamma} P_2$ (`mapG`), proves
   `mapG_ne_zero`, classifies all morphisms $C \to E$ as unique scalar multiples of $g$
   (`existsUnique_smul_mapG`), and constructs
   `homCELinearEquiv : (complexC k ⟶ complexE k) ≃ₗ[k] k`.
4. **Section 4.2 (two annihilation conditions)**: proves $gf = 0$ (`mapG_comp_coneInclF`) and
   $fg = 0$ (`coneInclF_comp_mapG`) in $K^b(\mathrm{proj}\,\Lambda)$, together with the explicit
   null-homotopy `annihilationHomotopyH` on $C$.
5. **Section 4.3 & Section 1 Main Theorem**: transfers the 1-dimensional space along the
   restricted Yoneda equivalence to obtain `negativeSelfExtLinearEquiv` identifying
   $\mathrm{Hom}_{K^b(\mathrm{proj}\,B)}(\mathbb{P}_M(T), \Sigma^{-1}\mathbb{P}_M(T)) \simeq_k k$,
   $\dim_k \mathrm{Hom}_{K^b(\mathrm{proj}\,B)}(\mathbb{P}_M(T), \Sigma^{-1}\mathbb{P}_M(T)) = 1$
   (`finrank_negativeSelfExt`), non-tiltingness of $\mathbb{P}_M(T)$
   (`not_isTilting_presentationOfTiltingT`), and the combined main theorem `main_theorem`.

## Main declarations

* `Papers.arxiv_2609_02023.IsPresentedBy`, `Papers.arxiv_2609_02023.restrictedYoneda`,
  `Papers.arxiv_2609_02023.restrictedYonedaEquiv`,
  `Papers.arxiv_2609_02023.presentationComplex`,
  `Papers.arxiv_2609_02023.twoTermNegExtLinearEquiv`: Section 2 definitions and degree-$(-1)$
  two-term Hom identification.
* `Papers.arxiv_2609_02023.isPresentedBy_tiltingT`,
  `Papers.arxiv_2609_02023.isAlgebraicTriangulated_kbProj`: algebraicity of
  $K^b(\mathrm{proj}\,\Lambda)$ and membership $T \in \mathrm{pr}(M)$.
* `Papers.arxiv_2609_02023.gNegOne`, `Papers.arxiv_2609_02023.mapG`,
  `Papers.arxiv_2609_02023.mapG_ne_zero`, `Papers.arxiv_2609_02023.existsUnique_smul_mapG`,
  `Papers.arxiv_2609_02023.homCELinearEquiv`,
  `Papers.arxiv_2609_02023.finrank_hom_complexC_complexE`: computation of
  $\mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E) \simeq_k k$.
* `Papers.arxiv_2609_02023.mapG_comp_coneInclF`,
  `Papers.arxiv_2609_02023.annihilationHomotopyH`,
  `Papers.arxiv_2609_02023.coneInclF_comp_mapG`: annihilation conditions $gf = 0$ and $fg = 0$.
* `Papers.arxiv_2609_02023.presentationOfTiltingT`,
  `Papers.arxiv_2609_02023.isTwoTerm_presentationOfTiltingT`,
  `Papers.arxiv_2609_02023.negativeSelfExtLinearEquiv`,
  `Papers.arxiv_2609_02023.finrank_negativeSelfExt`,
  `Papers.arxiv_2609_02023.not_isPretilting_presentationOfTiltingT`,
  `Papers.arxiv_2609_02023.not_isTilting_presentationOfTiltingT`,
  `Papers.arxiv_2609_02023.main_theorem`: $\dim_k \mathrm{Hom}(\mathbb{P}_M(T),
  \Sigma^{-1}\mathbb{P}_M(T)) = 1$, failure of tilting, and full main theorem.

## Source correspondence

* Section 2 (`tilting-silting.tex`, lines 210–260):
  - `\pr(M)` (lines 215–223): `IsPresentedBy`, `isPresentedBy_def`, `isPresentedBy_iff`.
  - Restricted Yoneda functor and `\PP_M` (lines 224–236): `restrictedYoneda`,
    `restrictedYonedaEquiv`, `presentationComplex`, `isTwoTerm_presentationComplex`.
  - `\label{lem:obstruction}` (lines 240–253): `twoTermNegExtLinearEquiv`.
* Section 3.3 (`tilting-silting.tex`, lines 487–492):
  - `\label{cor:T-prM}`: `isPresentedBy_tiltingT`, `isAlgebraicTriangulated_kbProj`.
* Section 4.1 (`tilting-silting.tex`, lines 499–568):
  - `\label{lem:HomCE}`: `gNegOne`, `mapG`, `mapG_ne_zero`, `existsUnique_smul_mapG`,
    `homCELinearEquiv`, `finrank_hom_complexC_complexE`.
* Section 4.2 (`tilting-silting.tex`, lines 574–624):
  - `\label{lem:annihilation}`: `mapG_comp_coneInclF`, `annihilationHomotopyH`,
    `coneInclF_comp_mapG`.
* Section 4.3 (`tilting-silting.tex`, lines 627–666):
  - `\label{prop:negative-dim}`: `presentationOfTiltingT`, `isTwoTerm_presentationOfTiltingT`,
    `negativeSelfExtLinearEquiv`, `finrank_negativeSelfExt`.
* Section 1 (`tilting-silting.tex`, lines 135–166):
  - `\label{thm:main}`: `not_isPretilting_presentationOfTiltingT`,
    `not_isTilting_presentationOfTiltingT`, `main_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_02023

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ZeroObject

universe u

/-! ### 1. Section 2: Presentation Subcategory $\mathrm{pr}(M)$, Presentation Functor
$\mathbb{P}_M$, and Degree-$(-1)$ Obstruction -/

section PresentationDefinitions

/-- An object $X$ of a pretriangulated category $\mathcal{T}$ belongs to $\mathrm{pr}(M)$
(`IsPresentedBy M X`) if there exists a distinguished triangle
$M^{-1} \xrightarrow{a} M^0 \xrightarrow{b} X \xrightarrow{c} \Sigma M^{-1}$ with
$M^{-1}, M^0 \in \mathrm{add}(M)$. -/
def IsPresentedBy {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [HasFiniteBiproducts T]
    [Pretriangulated T] (M X : T) : Prop :=
  ∃ (MNegOne MZero : T) (a : MNegOne ⟶ MZero) (b : MZero ⟶ X) (c : X ⟶ MNegOne⟦(1 : ℤ)⟧),
    TauCeti.additiveClosure M MNegOne ∧ TauCeti.additiveClosure M MZero ∧
    Triangle.mk a b c ∈ distTriang T

lemma isPresentedBy_def {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [HasFiniteBiproducts T]
    [Pretriangulated T] (M X : T) :
    IsPresentedBy M X =
      ∃ (MNegOne MZero : T) (a : MNegOne ⟶ MZero) (b : MZero ⟶ X) (c : X ⟶ MNegOne⟦(1 : ℤ)⟧),
        TauCeti.additiveClosure M MNegOne ∧ TauCeti.additiveClosure M MZero ∧
        Triangle.mk a b c ∈ distTriang T := rfl

@[simp, grind =]
theorem isPresentedBy_iff {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [HasFiniteBiproducts T]
    [Pretriangulated T] (M X : T) :
    IsPresentedBy M X ↔
      ∃ (MNegOne MZero : T) (a : MNegOne ⟶ MZero) (b : MZero ⟶ X) (c : X ⟶ MNegOne⟦(1 : ℤ)⟧),
        TauCeti.additiveClosure M MNegOne ∧ TauCeti.additiveClosure M MZero ∧
        Triangle.mk a b c ∈ distTriang T := Iff.rfl

/-- Restricted Yoneda functor $F_M = \mathrm{Hom}_{\mathcal{T}}(M, -) : \mathrm{add}(M) \to
\mathrm{proj}\,B$ where $B = \mathrm{End}_{\mathcal{T}}(M)$ (modeled as right $B$-modules). -/
noncomputable def restrictedYoneda {T : Type*} [Category* T] [Preadditive T]
    [HasFiniteBiproducts T] (M : T) :
    (TauCeti.additiveClosure M).FullSubcategory ⥤
      (TauCeti.finiteProjectiveModules (End M)ᵐᵒᵖ).FullSubcategory :=
  TauCeti.projectivizationFunctor M

lemma restrictedYoneda_def {T : Type*} [Category* T] [Preadditive T]
    [HasFiniteBiproducts T] (M : T) :
    restrictedYoneda M = TauCeti.projectivizationFunctor M := rfl

/-- When $\mathcal{T}$ is idempotent complete, $F_M : \mathrm{add}(M) \xrightarrow{\sim}
\mathrm{proj}\,B$ is an equivalence of categories. -/
noncomputable def restrictedYonedaEquiv {T : Type*} [Category* T] [Preadditive T]
    [HasFiniteBiproducts T] [IsIdempotentComplete T] (M : T) :
    (TauCeti.additiveClosure M).FullSubcategory ≌
      (TauCeti.finiteProjectiveModules (End M)ᵐᵒᵖ).FullSubcategory :=
  TauCeti.projectivizationEquivalence M

lemma restrictedYonedaEquiv_def {T : Type*} [Category* T] [Preadditive T]
    [HasFiniteBiproducts T] [IsIdempotentComplete T] (M : T) :
    restrictedYonedaEquiv M = TauCeti.projectivizationEquivalence M := rfl

/-- Two-term complex $\mathbb{P}_M(X) = \bigl(F_M(M^{-1}) \xrightarrow{F_M(a)} F_M(M^0)\bigr)$
in $K^b(\mathrm{proj}\,B)$ associated with an $M$-presentation $M^{-1} \xrightarrow{a} M^0$. -/
noncomputable def presentationComplex {T : Type*} [Category* T] [Preadditive T]
    [HasFiniteBiproducts T] (M : T) {MNegOne MZero : T} (a : MNegOne ⟶ MZero)
    (hNegOne : TauCeti.additiveClosure M MNegOne)
    (hZero : TauCeti.additiveClosure M MZero) :
    TauCeti.HomotopyCategory.Bounded
      (TauCeti.finiteProjectiveModules (End M)ᵐᵒᵖ).FullSubcategory :=
  TauCeti.HomotopyCategory.Bounded.twoTerm
    ((restrictedYoneda M).map (ObjectProperty.homMk a :
      (⟨MNegOne, hNegOne⟩ : (TauCeti.additiveClosure M).FullSubcategory) ⟶
        ⟨MZero, hZero⟩))

/-- Every presentation complex $\mathbb{P}_M(X)$ lies in the bounded two-term subcategory
$K^{[-1,0]}(\mathrm{proj}\,B)$. -/
theorem isTwoTerm_presentationComplex {T : Type*} [Category* T] [Preadditive T]
    [HasFiniteBiproducts T] (M : T) {MNegOne MZero : T} (a : MNegOne ⟶ MZero)
    (hNegOne : TauCeti.additiveClosure M MNegOne)
    (hZero : TauCeti.additiveClosure M MZero) :
    TauCeti.HomotopyCategory.Bounded.IsTwoTerm
      (TauCeti.finiteProjectiveModules (End M)ᵐᵒᵖ).FullSubcategory
      (presentationComplex M a hNegOne hZero) :=
  TauCeti.HomotopyCategory.Bounded.isTwoTerm_twoTerm _

/-- Identification $\mathrm{Hom}_{K^b(\mathcal{A})}(S, \Sigma^{-1} S) \simeq_K
\{ u \in \mathrm{Hom}_{\mathcal{A}}(S^0, S^{-1}) \mid d u = 0 \wedge u d = 0 \}$ for a two-term
complex $S = (S^{-1} \xrightarrow{d} S^0)$. -/
noncomputable def twoTermNegExtLinearEquiv (K : Type*) [Semiring K]
    {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A] [Linear K A]
    {S1 S0 : A} (d : S1 ⟶ S0) :
    (TauCeti.HomotopyCategory.Bounded.twoTerm d ⟶
      (TauCeti.HomotopyCategory.Bounded.twoTerm d)⟦(-1 : ℤ)⟧) ≃ₗ[K]
      HomotopyCategory.twoTermNegShiftSubmodule K d d :=
  TauCeti.HomotopyCategory.Bounded.twoTermHomShiftNegOneLinearEquiv K d d

end PresentationDefinitions

/-! ### 2. Section 3.3 Corollary: Algebraicity of $K^b(\mathrm{proj}\,\Lambda)$ and
$T \in \mathrm{pr}(M)$ -/

section CounterexamplePresentation
variable (k : Type u) [Field k]

/-- $K^b(\mathrm{proj}\,\Lambda)$ is a $k$-linear algebraic triangulated category. -/
theorem isAlgebraicTriangulated_kbProj :
    CategoryTheory.Triangulated.IsAlgebraicTriangulated.{u, u, u + 1, u, u + 1} k (KbProj k) :=
  TauCeti.HomotopyCategory.Bounded.isAlgebraicTriangulated_bounded_finiteProjectiveModules
    k (CounterexampleAlg k)ᵐᵒᵖ

/-- The tilting object $T = \Sigma\Lambda$ belongs to $\mathrm{pr}(M)$ via the triangle
$E \xrightarrow{f} C \to T \to \Sigma E$. -/
theorem isPresentedBy_tiltingT : IsPresentedBy (siltingM k) (tiltingT k) :=
  ⟨complexE k, complexC k, coneInclF k, coneProjP k, -(mapSmallE k)⟦(1 : ℤ)⟧',
    additiveClosure_complexE k, additiveClosure_complexC k, presentationTriangleT k⟩

/-! ### 3. Section 4.1: Computation of $\mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E)$ -/

/-- Degree-$(-1)$ morphism $g^{-1} = (0, 0, 0, 0, \beta\gamma) : C^{-1} \to E^{-1} = P_2$. -/
noncomputable def gNegOne :
    P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) ⟶ P2 k :=
  biprod.desc 0 (biprod.desc 0 (biprod.desc 0 (betaGammaHom k)))

lemma gNegOne_def : gNegOne k =
    biprod.desc 0 (biprod.desc 0 (biprod.desc 0 (betaGammaHom k))) := rfl

@[simp, grind =] theorem inl_gNegOne : biprod.inl ≫ gNegOne k = 0 := by simp [gNegOne_def]
@[simp, grind =] theorem inl_inl_inr_gNegOne :
    biprod.inl ≫ biprod.inl ≫ biprod.inr ≫ gNegOne k = 0 := by simp [gNegOne_def]
@[simp, grind =] theorem inr_inl_inr_gNegOne :
    biprod.inr ≫ biprod.inl ≫ biprod.inr ≫ gNegOne k = 0 := by simp [gNegOne_def]
@[simp, grind =] theorem inl_inr_inr_gNegOne :
    biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ gNegOne k = 0 := by simp [gNegOne_def]
@[simp, grind =] theorem inr_inr_inr_gNegOne :
    biprod.inr ≫ biprod.inr ≫ biprod.inr ≫ gNegOne k = betaGammaHom k := by simp [gNegOne_def]

@[simp, grind =] theorem gNegOne_comp_dE : gNegOne k ≫ dE k = 0 := by
  apply biprod.hom_ext'
  · simp [gNegOne_def]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [gNegOne_def]

/-- Chain map $g : C \to E$ in `KbProj k` with $g^0 = 0$ and $g^{-1} = (0, 0, 0, 0,
\beta\gamma)$. -/
noncomputable def mapG : complexC k ⟶ complexE k :=
  TauCeti.HomotopyCategory.Bounded.twoTermHom (dC k) (dE k) (gNegOne k) 0
    (by simp) ≫ (complexEIsoTwoTerm k).inv

lemma mapG_def : mapG k =
    TauCeti.HomotopyCategory.Bounded.twoTermHom (dC k) (dE k) (gNegOne k) 0
      (by simp) ≫ (complexEIsoTwoTerm k).inv := rfl

/-- The homotopy class $[g] \in \mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E)$ is nonzero. -/
theorem mapG_ne_zero : mapG k ≠ 0 := by
  intro h0
  have htwo : TauCeti.HomotopyCategory.Bounded.twoTermHom (dC k) (dE k) (gNegOne k) 0
      (by simp) = 0 := by
    have h1 := h0 =≫ (complexEIsoTwoTerm k).hom
    rw [mapG_def, Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] at h1
    exact h1
  obtain ⟨h, hh1, hh0⟩ :=
    (TauCeti.HomotopyCategory.Bounded.twoTermHom_eq_zero_iff (dC k) (dE k) (gNegOne k) 0
      (by simp)).mp htwo
  let h₂ : P3 k ⟶ P2 k := biprod.inl ≫ biprod.inr ≫ h
  let h₃ : P3 k ⟶ P2 k := biprod.inr ≫ biprod.inr ≫ h
  obtain ⟨c₂, hc₂⟩ := (existsUnique_smul_betaHom k h₂).exists
  obtain ⟨c₃, hc₃⟩ := (existsUnique_smul_betaHom k h₃).exists
  have hh₂_alpha : h₂ ≫ alphaHom k = 0 := by
    have h1 := (biprod.inl ≫ biprod.inr) ≫= (hh0 =≫ biprod.fst)
    simpa [h₂, Category.assoc] using h1.symm
  have hc₂0 : c₂ = 0 := by
    rw [hc₂, Linear.smul_comp, betaHom_comp_alphaHom] at hh₂_alpha
    exact (smul_eq_zero.mp hh₂_alpha).resolve_right (alphaBetaHom_ne_zero k)
  have hh₃_gamma : gammaHom k ≫ h₃ = betaGammaHom k := by
    have h1 := (biprod.inr ≫ biprod.inr ≫ biprod.inr) ≫= hh1
    simpa [h₃, Category.assoc, eZeroHom_def] using h1.symm
  have hc₃1 : c₃ = 1 := by
    rw [hc₃, Linear.comp_smul, gammaHom_comp_betaHom] at hh₃_gamma
    have hsub : (c₃ - 1) • betaGammaHom k = 0 := by
      rw [sub_smul, one_smul, hh₃_gamma, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (betaGammaHom_ne_zero k))
  have hh₃_alpha : h₃ ≫ alphaHom k = 0 := by
    have h1 := (biprod.inr ≫ biprod.inr) ≫= (hh0 =≫ biprod.fst)
    simpa [h₃, Category.assoc] using h1.symm
  rw [hc₃, hc₃1, one_smul, betaHom_comp_alphaHom] at hh₃_alpha
  exact alphaBetaHom_ne_zero k hh₃_alpha

private lemma twoTermHom_complexC_complexE_eq
    (u₁ : P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) ⟶ P2 k)
    (u₀ : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P1 k ⊞ (P3 k ⊞ P3 k))
    (hu : dC k ≫ u₀ = u₁ ≫ dE k)
    (t v c : k)
    (hr : (biprod.inl : P2 k ⟶ _) ≫ u₁ = 0)
    (hp1 : biprod.inl ≫ biprod.inl ≫ biprod.inr ≫ u₁ = 0)
    (hs : biprod.inr ≫ biprod.inl ≫ biprod.inr ≫ u₁ = 0)
    (ht : biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ u₁ = t • betaHom k)
    (hv : biprod.inr ≫ biprod.inr ≫ biprod.inr ≫ u₁ = v • betaGammaHom k)
    (hA : (biprod.inl : P1 k ⟶ _) ≫ u₀ ≫ biprod.fst = 0)
    (hB : biprod.inl ≫ biprod.inr ≫ u₀ ≫ biprod.fst = t • alphaBetaHom k)
    (hc : biprod.inr ≫ biprod.inr ≫ u₀ ≫ biprod.fst = c • alphaBetaHom k)
    (hD : biprod.inl ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.fst = 0)
    (hE₁ : biprod.inr ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.fst = 0)
    (hF : biprod.inl ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.snd = 0)
    (hG : biprod.inr ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.snd = 0) :
    TauCeti.HomotopyCategory.Bounded.twoTermHom (dC k) (dE k) u₁ u₀ hu =
      (v - c) • TauCeti.HomotopyCategory.Bounded.twoTermHom (dC k) (dE k) (gNegOne k) 0
        (by simp) := by
  let h : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P2 k :=
    biprod.desc 0 (biprod.desc (t • betaHom k) (c • betaHom k))
  rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_smul,
    TauCeti.HomotopyCategory.Bounded.twoTermHom_eq_iff]
  refine ⟨h, ?_, ?_⟩
  · apply biprod.hom_ext'
    · simp [h, hr, dE_def, biprod.lift_desc]
    · apply biprod.hom_ext' <;> apply biprod.hom_ext'
      · simp [h, hp1, eZeroHom_def]
      · simp [h, hs, eZeroHom_def]
      · simp [h, ht, eZeroHom_def]
      · rw [hv, sub_smul, add_comm]
        simp [h, eZeroHom_def, Linear.comp_smul, gammaHom_comp_betaHom]
  · have hA_snd_fst : (biprod.inl : P1 k ⟶ _) ≫ u₀ ≫ biprod.snd ≫ biprod.fst = 0 := by
      have h1 := (biprod.inl ≫ biprod.inl ≫ biprod.inr) ≫= (hu =≫ (biprod.snd ≫ biprod.fst))
      simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inl_desc_assoc,
        dE_comp_snd_assoc, comp_zero] at h1
      exact h1
    have hA_snd_snd : (biprod.inl : P1 k ⟶ _) ≫ u₀ ≫ biprod.snd ≫ biprod.snd = 0 := by
      have h1 := (biprod.inl ≫ biprod.inl ≫ biprod.inr) ≫= (hu =≫ (biprod.snd ≫ biprod.snd))
      simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inl_desc_assoc,
        dE_comp_snd_assoc, comp_zero] at h1
      exact h1
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [h, hA]
      · apply biprod.hom_ext
        · simp [h, hA_snd_fst]
        · simp [h, hA_snd_snd]
    · apply biprod.hom_ext' <;>
      · apply biprod.hom_ext
        · simp [h, hB, hc, Linear.smul_comp, betaHom_comp_alphaHom]
        · apply biprod.hom_ext
          · simp [h, hD, hE₁]
          · simp [h, hF, hG]

private lemma chainMap_complexC_complexE_vanish
    (u₁ : P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) ⟶ P2 k)
    (u₀ : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P1 k ⊞ (P3 k ⊞ P3 k))
    (hu : dC k ≫ u₀ = u₁ ≫ dE k)
    (r s t A B D E₁ F G : k)
    (hr : (biprod.inl : P2 k ⟶ _) ≫ u₁ = r • 𝟙 (P2 k))
    (hp1 : biprod.inl ≫ biprod.inl ≫ biprod.inr ≫ u₁ = 0)
    (hs : biprod.inr ≫ biprod.inl ≫ biprod.inr ≫ u₁ = s • 𝟙 (P2 k))
    (ht : biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ u₁ = t • betaHom k)
    (hA : (biprod.inl : P1 k ⟶ _) ≫ u₀ ≫ biprod.fst = A • 𝟙 (P1 k))
    (hB : biprod.inl ≫ biprod.inr ≫ u₀ ≫ biprod.fst = B • alphaBetaHom k)
    (hD : biprod.inl ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.fst = D • 𝟙 (P3 k))
    (hE₁ : biprod.inr ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.fst = E₁ • 𝟙 (P3 k))
    (hF : biprod.inl ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.snd = F • 𝟙 (P3 k))
    (hG : biprod.inr ≫ biprod.inr ≫ u₀ ≫ biprod.snd ≫ biprod.snd = G • 𝟙 (P3 k)) :
    r = 0 ∧ s = 0 ∧ A = 0 ∧ D = 0 ∧ E₁ = 0 ∧ F = 0 ∧ G = 0 ∧ B = t := by
  have hD0 : D = 0 := by
    have h1 := (biprod.inl ≫ biprod.inr ≫ biprod.inr) ≫= (hu =≫ (biprod.snd ≫ biprod.fst))
    simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inr_desc_assoc,
      biprod.inl_desc_assoc, hD, dE_comp_snd_assoc, comp_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right (fun h0 ↦
      gammaHom_ne_zero k (by rw [← Category.comp_id (gammaHom k), h0, comp_zero]))
  have hE₁0 : E₁ = 0 := by
    have h1 := (biprod.inr ≫ biprod.inr ≫ biprod.inr) ≫= (hu =≫ (biprod.snd ≫ biprod.fst))
    simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inr_desc_assoc, hE₁,
      Linear.comp_smul, Category.comp_id, dE_comp_snd_assoc, comp_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right (gammaHom_ne_zero k)
  have hF0 : F = 0 := by
    have h1 := (biprod.inl ≫ biprod.inr ≫ biprod.inr) ≫= (hu =≫ (biprod.snd ≫ biprod.snd))
    simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inr_desc_assoc,
      biprod.inl_desc_assoc, hF, dE_comp_snd_assoc, comp_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right (fun h0 ↦
      gammaHom_ne_zero k (by rw [← Category.comp_id (gammaHom k), h0, comp_zero]))
  have hG0 : G = 0 := by
    have h1 := (biprod.inr ≫ biprod.inr ≫ biprod.inr) ≫= (hu =≫ (biprod.snd ≫ biprod.snd))
    simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inr_desc_assoc, hG,
      Linear.comp_smul, Category.comp_id, dE_comp_snd_assoc, comp_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right (gammaHom_ne_zero k)
  have hA0 : A = 0 := by
    have h1 := (biprod.inl ≫ biprod.inl ≫ biprod.inr) ≫= (hu =≫ biprod.fst)
    simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inl_desc_assoc, hA] at h1
    rw [← Category.assoc _ u₁ (dE k ≫ biprod.fst),
      ← Category.assoc _ (biprod.inr ≫ u₁) (dE k ≫ biprod.fst),
      ← Category.assoc _ (biprod.inl ≫ biprod.inr ≫ u₁) (dE k ≫ biprod.fst),
      hp1, zero_comp] at h1
    exact (smul_eq_zero.mp h1).resolve_right (fun h0 ↦
      alphaHom_ne_zero k (by rw [← Category.comp_id (alphaHom k), h0, comp_zero]))
  have hr0 : r = 0 := by
    have hdE : dE k = alphaHom k ≫ biprod.inl := by
      apply biprod.hom_ext <;> simp
    have h1 := biprod.inl ≫= (hu =≫ biprod.fst)
    simp only [Category.assoc, inl_dC_assoc] at h1
    rw [hdE, Category.assoc, hA, hA0, zero_smul, comp_zero, ← Category.assoc, hr] at h1
    simp only [Category.assoc, biprod.inl_fst, Category.comp_id, Linear.smul_comp,
      Category.id_comp] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right (alphaHom_ne_zero k)
  have hs0 : s = 0 := by
    have h1 := (biprod.inr ≫ biprod.inl ≫ biprod.inr) ≫= (hu =≫ biprod.fst)
    simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, zero_comp] at h1
    have hassoc :
        biprod.inr ≫ biprod.inl ≫ biprod.inr ≫ u₁ ≫ dE k ≫ biprod.fst =
          (biprod.inr ≫ biprod.inl ≫ biprod.inr ≫ u₁) ≫ dE k ≫ biprod.fst := by
      simp only [Category.assoc]
    rw [hassoc, hs] at h1
    simp only [dE_comp_fst, Linear.smul_comp, Category.id_comp] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right (alphaHom_ne_zero k)
  have hBt : B = t := by
    have h1 := (biprod.inl ≫ biprod.inr ≫ biprod.inr) ≫= (hu =≫ biprod.fst)
    simp only [Category.assoc, inr_dC_assoc, eZeroHom_def, biprod.inr_desc_assoc,
      biprod.inl_desc_assoc] at h1
    have hassoc :
        biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ u₁ ≫ dE k ≫ biprod.fst =
          (biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ u₁) ≫ dE k ≫ biprod.fst := by
      simp only [Category.assoc]
    rw [hB, hassoc, ht] at h1
    simp only [dE_comp_fst, Linear.smul_comp, betaHom_comp_alphaHom] at h1
    have hsub : (B - t) • alphaBetaHom k = 0 := by
      rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (alphaBetaHom_ne_zero k))
  exact ⟨hr0, hs0, hA0, hD0, hE₁0, hF0, hG0, hBt⟩

private lemma exists_smul_id_projMod (i : Fin 4) (f : projMod k i ⟶ projMod k i) :
    ∃ c : k, f = c • 𝟙 (projMod k i) :=
  ⟨endProjModLinearEquiv k i f,
    ((endProjModLinearEquiv k i).symm_apply_apply f).symm.trans
      (endProjModLinearEquiv_symm_apply k i _)⟩

/-- Every morphism $u \in \mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E)$ is a scalar multiple
of $[g]$. -/
theorem exists_smul_mapG (u : complexC k ⟶ complexE k) : ∃ c : k, u = c • mapG k := by
  obtain ⟨u₁, u₀, hu, hu_eq⟩ :=
    TauCeti.HomotopyCategory.Bounded.exists_twoTermHom (u ≫ (complexEIsoTwoTerm k).hom)
  let i1 : P2 k ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) := biprod.inl
  let i2 : P1 k ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
    biprod.inl ≫ biprod.inl ≫ biprod.inr
  let i3 : P2 k ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
    biprod.inr ≫ biprod.inl ≫ biprod.inr
  let i4 : P3 k ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
    biprod.inl ≫ biprod.inr ≫ biprod.inr
  let i5 : P4 k ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
    biprod.inr ≫ biprod.inr ≫ biprod.inr
  let j1 : P1 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k) := biprod.inl
  let j2 : P3 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k) := biprod.inl ≫ biprod.inr
  let j3 : P3 k ⟶ P1 k ⊞ (P3 k ⊞ P3 k) := biprod.inr ≫ biprod.inr
  let q1 : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P1 k := biprod.fst
  let q2 : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P3 k := biprod.snd ≫ biprod.fst
  let q3 : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P3 k := biprod.snd ≫ biprod.snd
  obtain ⟨r, hr⟩ := exists_smul_id_projMod k 1 (i1 ≫ u₁)
  have hp1 : biprod.inl ≫ biprod.inl ≫ biprod.inr ≫ u₁ = 0 :=
    hom_projMod_eq_zero_of_lt (by decide) (i2 ≫ u₁)
  obtain ⟨s, hs⟩ := exists_smul_id_projMod k 1 (i3 ≫ u₁)
  obtain ⟨t, ht⟩ := (existsUnique_smul_betaHom k (i4 ≫ u₁)).exists
  obtain ⟨v, hv⟩ := (existsUnique_smul_betaGammaHom k (i5 ≫ u₁)).exists
  obtain ⟨A, hA⟩ := exists_smul_id_projMod k 0 (j1 ≫ u₀ ≫ q1)
  obtain ⟨B, hB⟩ := (existsUnique_smul_alphaBetaHom k (j2 ≫ u₀ ≫ q1)).exists
  obtain ⟨c, hc⟩ := (existsUnique_smul_alphaBetaHom k (j3 ≫ u₀ ≫ q1)).exists
  obtain ⟨D, hD⟩ := exists_smul_id_projMod k 2 (j2 ≫ u₀ ≫ q2)
  obtain ⟨E₁, hE₁⟩ := exists_smul_id_projMod k 2 (j3 ≫ u₀ ≫ q2)
  obtain ⟨F, hF⟩ := exists_smul_id_projMod k 2 (j2 ≫ u₀ ≫ q3)
  obtain ⟨G, hG⟩ := exists_smul_id_projMod k 2 (j3 ≫ u₀ ≫ q3)
  dsimp only [i1, i2, i3, i4, i5, j1, j2, j3, q1, q2, q3] at hr hs ht hv hA hB hc hD hE₁ hF hG
  simp only [Category.assoc] at hp1 hs ht hv hB hc hD hE₁ hF hG
  obtain ⟨hr0, hs0, hA0, hD0, hE₁0, hF0, hG0, hBt⟩ :=
    chainMap_complexC_complexE_vanish k u₁ u₀ hu r s t A B D E₁ F G
      hr hp1 hs ht hA hB hD hE₁ hF hG
  have htwo_eq := twoTermHom_complexC_complexE_eq k u₁ u₀ hu t v c
    (by simp [hr, hr0]) hp1 (by simp [hs, hs0]) ht hv (by simp [hA, hA0])
    (by rw [hB, hBt]) hc (by simp [hD, hD0]) (by simp [hE₁, hE₁0])
    (by simp [hF, hF0]) (by simp [hG, hG0])
  have hfin := (hu_eq.trans htwo_eq) =≫ (complexEIsoTwoTerm k).inv
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.smul_comp, ← mapG_def] at hfin
  exact ⟨v - c, hfin⟩

/-- Every morphism $u \in \mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E)$ is a unique scalar
multiple of $[g]$. -/
theorem existsUnique_smul_mapG (u : complexC k ⟶ complexE k) : ∃! c : k, u = c • mapG k := by
  obtain ⟨c, hc⟩ := exists_smul_mapG k u
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  have hdiff : (c' - c) • mapG k = 0 := by rw [sub_smul, ← hc', ← hc, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (mapG_ne_zero k))

/-- $k$-linear isomorphism $\mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E) \simeq_k k$ sending
$[g] \mapsto 1$. -/
noncomputable def homCELinearEquiv : (complexC k ⟶ complexE k) ≃ₗ[k] k where
  toFun u := (exists_smul_mapG k u).choose
  map_add' u₁ u₂ := by
    have h1 := (exists_smul_mapG k u₁).choose_spec
    have h2 := (exists_smul_mapG k u₂).choose_spec
    have h12 := (exists_smul_mapG k (u₁ + u₂)).choose_spec
    have hdiff :
        ((exists_smul_mapG k (u₁ + u₂)).choose -
          ((exists_smul_mapG k u₁).choose + (exists_smul_mapG k u₂).choose)) •
          mapG k = 0 := by
      rw [sub_smul, add_smul, ← h12, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (mapG_ne_zero k))
  map_smul' a u := by
    have h1 := (exists_smul_mapG k u).choose_spec
    have ha := (exists_smul_mapG k (a • u)).choose_spec
    have hdiff :
        ((exists_smul_mapG k (a • u)).choose - a * (exists_smul_mapG k u).choose) •
          mapG k = 0 := by
      rw [sub_smul, mul_smul, ← ha, ← h1, sub_self]
    simpa [smul_eq_mul] using
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (mapG_ne_zero k))
  invFun c := c • mapG k
  left_inv u := ((exists_smul_mapG k u).choose_spec).symm
  right_inv c := by
    have hc := (exists_smul_mapG k (c • mapG k)).choose_spec
    have hdiff : ((exists_smul_mapG k (c • mapG k)).choose - c) • mapG k = 0 := by
      rw [sub_smul, ← hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (mapG_ne_zero k))

@[simp, grind =] theorem homCELinearEquiv_symm_apply (c : k) :
    (homCELinearEquiv k).symm c = c • mapG k := rfl

@[simp, grind =] theorem homCELinearEquiv_mapG : homCELinearEquiv k (mapG k) = 1 := by
  simpa using (homCELinearEquiv k).apply_symm_apply 1

/-- $\dim_k \mathrm{Hom}_{K^b(\mathrm{proj}\,\Lambda)}(C, E) = 1$. -/
theorem finrank_hom_complexC_complexE : Module.finrank k (complexC k ⟶ complexE k) = 1 :=
  (homCELinearEquiv k).finrank_eq.trans (Module.finrank_self k)

/-! ### 4. Section 4.2: Two Annihilation Conditions $gf = 0$ and $fg = 0$ -/

/-- First annihilation condition $g \circ f = 0$ (diagrammatic $f \gg g = 0$) in
$K^b(\mathrm{proj}\,\Lambda)$. -/
@[simp, grind =] theorem coneInclF_comp_mapG : coneInclF k ≫ mapG k = 0 := by
  rw [coneInclF_def, mapG_def]
  rw [Category.assoc, ← Category.assoc (TauCeti.HomotopyCategory.Bounded.twoTermHom _ _ _ _ _),
    TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
  have h1 : biprod.inl ≫ gNegOne k = 0 := inl_gNegOne k
  have h0 :
      𝟙 (P1 k ⊞ (P3 k ⊞ P3 k)) ≫ (0 : P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P1 k ⊞ (P3 k ⊞ P3 k)) = 0 :=
    comp_zero
  have hmid : TauCeti.HomotopyCategory.Bounded.twoTermHom (dE k) (dE k)
      (biprod.inl ≫ gNegOne k) (𝟙 _ ≫ 0) (by simp) = 0 := by
    refine (?_ : TauCeti.HomotopyCategory.Bounded.twoTermHom (dE k) (dE k) _ _ _ =
      TauCeti.HomotopyCategory.Bounded.twoTermHom (dE k) (dE k) 0 0 (by simp)).trans
      (TauCeti.HomotopyCategory.Bounded.twoTermHom_zero (dE k) (dE k))
    congr 1
  rw [hmid, zero_comp, comp_zero]

/-- Explicit null-homotopy $h : C^0 \to C^{-1}$ supported on the third summand $P_3$ with column
$(\beta, -\alpha\beta, 0, 0, 0)^T$ witnessing $fg \sim 0$ on $C$. -/
noncomputable def annihilationHomotopyH :
    P1 k ⊞ (P3 k ⊞ P3 k) ⟶ P2 k ⊞ ((P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) :=
  biprod.desc 0
    (biprod.desc 0
      (betaHom k ≫ biprod.inl - alphaBetaHom k ≫ biprod.inl ≫ biprod.inl ≫ biprod.inr))

/-- Second annihilation condition $f \circ g = 0$ (diagrammatic $g \gg f = 0$) in
$K^b(\mathrm{proj}\,\Lambda)$, witnessed by `annihilationHomotopyH`. -/
@[simp, grind =] theorem mapG_comp_coneInclF : mapG k ≫ coneInclF k = 0 := by
  rw [mapG_def, coneInclF_def]
  rw [Category.assoc, Iso.inv_hom_id_assoc, TauCeti.HomotopyCategory.Bounded.twoTermHom_comp]
  rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_eq_zero_iff]
  have hga : gammaHom k ≫ alphaBetaHom k ≫
      (biprod.inl : P1 k ⟶ P1 k ⊞ P2 k) ≫
      (biprod.inl : P1 k ⊞ P2 k ⟶ (P1 k ⊞ P2 k) ⊞ (P3 k ⊞ P4 k)) = 0 := by
    simp [← Category.assoc, gammaHom_comp_alphaBetaHom]
  refine ⟨annihilationHomotopyH k, ?_, ?_⟩
  · apply biprod.hom_ext'
    · rw [← Category.assoc, inl_gNegOne, zero_comp]
      simp [annihilationHomotopyH, dE_def, biprod.lift_desc]
    · apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [annihilationHomotopyH, eZeroHom_def, Preadditive.comp_sub, hga]
  · apply biprod.hom_ext'
    · simp [annihilationHomotopyH]
    · apply biprod.hom_ext'
      · simp [annihilationHomotopyH]
      · apply biprod.hom_ext <;>
          simp [annihilationHomotopyH, betaHom_comp_alphaHom]

/-! ### 5. Section 4.3 & Section 1:
$\dim_k \mathrm{Hom}_{K^b(\mathrm{proj}\,B)}(\mathbb{P}_M(T), \Sigma^{-1}\mathbb{P}_M(T)) = 1$
and Main Theorem -/

attribute [local irreducible] siltingM

/-- Image of $f : E \to C$ under the restricted Yoneda functor $F_M$. -/
noncomputable def coneInclF_projMap :
    (restrictedYoneda (siltingM k)).obj
      ⟨complexE k, additiveClosure_complexE k⟩ ⟶
    (restrictedYoneda (siltingM k)).obj
      ⟨complexC k, additiveClosure_complexC k⟩ :=
  (restrictedYoneda (siltingM k)).map
    (ObjectProperty.homMk (coneInclF k) :
      (⟨complexE k, additiveClosure_complexE k⟩ :
        (TauCeti.additiveClosure (siltingM k)).FullSubcategory) ⟶
        ⟨complexC k, additiveClosure_complexC k⟩)

/-- Two-term presentation complex $\mathbb{P}_M(T) = (F_M(E) \xrightarrow{F_M(f)} F_M(C))$
in $K^b(\mathrm{proj}\,B)$ where $B = \mathrm{End}_{K^b(\mathrm{proj}\,\Lambda)}(M)$. -/
noncomputable def presentationOfTiltingT :
    TauCeti.HomotopyCategory.Bounded
      (TauCeti.finiteProjectiveModules (End (siltingM k))ᵐᵒᵖ).FullSubcategory :=
  TauCeti.HomotopyCategory.Bounded.twoTerm (coneInclF_projMap k)

lemma presentationOfTiltingT_def :
    presentationOfTiltingT k =
      presentationComplex (siltingM k) (coneInclF k)
        (additiveClosure_complexE k) (additiveClosure_complexC k) := rfl

/-- $\mathbb{P}_M(T)$ lies in the bounded two-term subcategory $K^{[-1,0]}(\mathrm{proj}\,B)$. -/
theorem isTwoTerm_presentationOfTiltingT :
    TauCeti.HomotopyCategory.Bounded.IsTwoTerm
      (TauCeti.finiteProjectiveModules (End (siltingM k))ᵐᵒᵖ).FullSubcategory
      (presentationOfTiltingT k) :=
  isTwoTerm_presentationComplex (siltingM k) (coneInclF k)
    (additiveClosure_complexE k) (additiveClosure_complexC k)

/-- $k$-linear isomorphism
$\mathrm{Hom}_{K^b(\mathrm{proj}\,B)}(\mathbb{P}_M(T), \Sigma^{-1}\mathbb{P}_M(T)) \simeq_k k$. -/
noncomputable def negativeSelfExtLinearEquiv :
    (presentationOfTiltingT k ⟶ (presentationOfTiltingT k)⟦(-1 : ℤ)⟧) ≃ₗ[k] k :=
  let mkGen {A B : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
      [Category.{u} B] [Preadditive B] [HasZeroObject B] [Linear k B]
      (F : A ⥤ B) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
      {EObj CObj : A} (fHom : EObj ⟶ CObj)
      (eCE : (CObj ⟶ EObj) ≃ₗ[k] k)
      (hf_left : ∀ u : CObj ⟶ EObj, fHom ≫ u = 0)
      (hf_right : ∀ u : CObj ⟶ EObj, u ≫ fHom = 0) :
      (TauCeti.HomotopyCategory.Bounded.twoTerm (F.map fHom) ⟶
        (TauCeti.HomotopyCategory.Bounded.twoTerm (F.map fHom))⟦(-1 : ℤ)⟧) ≃ₗ[k] k :=
    let ff := Functor.FullyFaithful.ofFullyFaithful F
    let subEquiv :
        HomotopyCategory.twoTermNegShiftSubmodule k (F.map fHom) (F.map fHom) ≃ₗ[k]
          (CObj ⟶ EObj) :=
      { toFun := fun φ ↦ ff.preimage φ.1
        map_add' := fun φ₁ φ₂ ↦
          ff.map_injective (by
            change F.map (ff.preimage (φ₁.1 + φ₂.1)) =
              F.map (ff.preimage φ₁.1 + ff.preimage φ₂.1)
            rw [F.map_add, ff.map_preimage, ff.map_preimage, ff.map_preimage])
        map_smul' := fun a φ ↦
          ff.map_injective (by
            change F.map (ff.preimage (a • φ.1)) = F.map (a • ff.preimage φ.1)
            rw [F.map_smul, ff.map_preimage, ff.map_preimage])
        invFun := fun u ↦
          ⟨F.map u,
            (HomotopyCategory.mem_twoTermNegShiftSubmodule_iff k _ _ _).mpr
              ⟨by rw [← F.map_comp, hf_left u, F.map_zero],
               by rw [← F.map_comp, hf_right u, F.map_zero]⟩⟩
        left_inv := fun φ ↦ Subtype.ext (ff.map_preimage φ.1)
        right_inv := fun u ↦ ff.preimage_map u }
    (TauCeti.HomotopyCategory.Bounded.twoTermHomShiftNegOneLinearEquiv k _ _).trans
      (subEquiv.trans eCE)
  let ESub : (TauCeti.additiveClosure (siltingM k)).FullSubcategory :=
    ⟨complexE k, additiveClosure_complexE k⟩
  let CSub : (TauCeti.additiveClosure (siltingM k)).FullSubcategory :=
    ⟨complexC k, additiveClosure_complexC k⟩
  let eSub : (CSub ⟶ ESub) ≃ₗ[k] (complexC k ⟶ complexE k) :=
    { toFun := InducedCategory.Hom.hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun (u : complexC k ⟶ complexE k) ↦ (ObjectProperty.homMk u : CSub ⟶ ESub)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpres :
      presentationOfTiltingT k =
        TauCeti.HomotopyCategory.Bounded.twoTerm
          ((TauCeti.projectivizationFunctor (siltingM k)).map
            (ObjectProperty.homMk (coneInclF k) : ESub ⟶ CSub)) := rfl
  hpres ▸
    mkGen (TauCeti.projectivizationFunctor (siltingM k))
      (ObjectProperty.homMk (coneInclF k) : ESub ⟶ CSub)
      (eSub.trans (homCELinearEquiv k))
      (fun u ↦ ObjectProperty.hom_ext _ <| by
        change coneInclF k ≫ u.hom = 0
        obtain ⟨c, hc⟩ := exists_smul_mapG k u.hom
        rw [hc, Linear.comp_smul, coneInclF_comp_mapG, smul_zero])
      (fun u ↦ ObjectProperty.hom_ext _ <| by
        change u.hom ≫ coneInclF k = 0
        obtain ⟨c, hc⟩ := exists_smul_mapG k u.hom
        rw [hc, Linear.smul_comp, mapG_comp_coneInclF, smul_zero])

/-- The negative self-extension space
$\mathrm{Hom}_{K^b(\mathrm{proj}\,B)}(\mathbb{P}_M(T), \Sigma^{-1}\mathbb{P}_M(T))$ has
$k$-dimension $1$. -/
theorem finrank_negativeSelfExt :
    Module.finrank k
      (presentationOfTiltingT k ⟶ (presentationOfTiltingT k)⟦(-1 : ℤ)⟧) = 1 := by
  rw [LinearEquiv.finrank_eq (negativeSelfExtLinearEquiv k)]
  exact Module.finrank_self k

/-- $\mathbb{P}_M(T)$ has a nonzero degree-$(-1)$ self-extension and is not pretilting. -/
theorem not_isPretilting_presentationOfTiltingT :
    ¬ IsPretilting (presentationOfTiltingT k) := fun hPre ↦ by
  have : Nontrivial (presentationOfTiltingT k ⟶ (presentationOfTiltingT k)⟦(-1 : ℤ)⟧) :=
    (negativeSelfExtLinearEquiv k).toEquiv.nontrivial
  obtain ⟨ψ₁, ψ₂, hne⟩ :=
    exists_pair_ne (presentationOfTiltingT k ⟶ (presentationOfTiltingT k)⟦(-1 : ℤ)⟧)
  exact hne ((hPre (-1) (by omega) ψ₁).trans (hPre (-1) (by omega) ψ₂).symm)

/-- Consequently, $\mathbb{P}_M(T)$ is not a tilting complex in $K^b(\mathrm{proj}\,B)$. -/
theorem not_isTilting_presentationOfTiltingT :
    ¬ IsTilting (presentationOfTiltingT k) :=
  fun hTilt ↦ not_isPretilting_presentationOfTiltingT k hTilt.isPretilting

/-- **Main Theorem (`arXiv:2609.02023v1`, Theorem 1.1)**: over any field $k$, for
$\Lambda = k(1 \xrightarrow{\alpha} 2 \xrightarrow{\beta} 3 \xrightarrow{\gamma} 4) /
(\alpha\beta\gamma)$ and $M = X \oplus Y \oplus Z \oplus W \in K^b(\mathrm{proj}\,\Lambda)$:
1. $M$ is a silting object of $K^b(\mathrm{proj}\,\Lambda)$;
2. $T = \Sigma\Lambda$ is a tilting object of $K^b(\mathrm{proj}\,\Lambda)$ belonging to
   $\mathrm{pr}(M)$;
3. for $B = \mathrm{End}_{K^b(\mathrm{proj}\,\Lambda)}(M)$,
   $\dim_k \mathrm{Hom}_{K^b(\mathrm{proj}\,B)}(\mathbb{P}_M(T), \Sigma^{-1}\mathbb{P}_M(T)) = 1$,
   and consequently $\mathbb{P}_M(T)$ is not tilting. -/
theorem main_theorem :
    IsSilting (siltingM k) ∧
    (IsTilting (tiltingT k) ∧ IsPresentedBy (siltingM k) (tiltingT k)) ∧
    (Module.finrank k
      (presentationOfTiltingT k ⟶ (presentationOfTiltingT k)⟦(-1 : ℤ)⟧) = 1 ∧
      ¬ IsTilting (presentationOfTiltingT k)) :=
  ⟨isSilting_siltingM k,
   ⟨isTilting_tiltingT k, isPresentedBy_tiltingT k⟩,
   ⟨finrank_negativeSelfExt k, not_isTilting_presentationOfTiltingT k⟩⟩

end CounterexamplePresentation

end Papers.arxiv_2609_02023
