module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Pei, Yunhe Sheng, "From
   Lie--Rinehart Algebras to $F$-Manifold Algebras", arXiv:2608.12802 (v1),
   https://arxiv.org/abs/2608.12802v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Poisson.Polynomial.Darboux
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Papers.arxiv_2608_12802.Construction
public import Papers.arxiv_2608_12802.TraceRigidity
public import Papers.arxiv_2608_12802.Truncations
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Examples of Associated $F$-Manifold Algebras

This module formalizes algebraic and geometric examples of the $F$-manifold algebra `A ⊕ L`
associated to a Lie--Rinehart algebra `(A, L)`:

1. **Lie algebroids**: For any smooth Lie algebroid `A` over a finite-dimensional Hausdorff smooth
   manifold `M`, `C^∞⟮I, M; ℝ⟯ ⊕ A.Sections` carries an $F$-manifold algebra structure,
   specializing to the tangent Lie algebroid `C^∞⟮I, M; ℝ⟯ ⊕ 𝔛(M)` and instantiated concretely
   on `M = ℝ`.
2. **The polynomial derivation algebra**: Over `𝕜[X]`, `𝕜[X] ⊕ Der_𝕜(𝕜[X])` is a non-Poisson
   $F$-manifold algebra with explicit product, bracket, Leibnizator, and Witt-type basis relations
   (including the excluded boundary cases `[e_{-1}, e_{-1}] = 0` and `[e_{-1}, u_0] = 0`).
3. **The cotangent $F$-manifold algebra of a Poisson algebra**: For any Poisson algebra `(A, B)`,
   `A ⊕ Ω[A⁄𝕜]` carries the cotangent $F$-manifold algebra structure whose Leibnizator recovers
   the Poisson bracket via the projective trace formula when `Ω[A⁄𝕜]` is finite projective of
   constant rank `r`.
4. **The symplectic affine plane**: Over `𝕜[x, y]` with `{x, y} = 1`, `A ⊕ A dx ⊕ A dy` is a
   non-Poisson $F$-manifold algebra of constant cotangent stalk rank `2`.

## Main declarations

- **Lie algebroids**:
  `lieAlgebroidBracket`, `isFManifoldAlgebra_lieAlgebroidBracket`, `lieAlgebroid_mul_mk`,
  `lieAlgebroid_mul_inl_add_inr`, `lieAlgebroidBracket_mk`, `lieAlgebroidBracket_inl_add_inr`,
  `lieAlgebroidBracket_mk_fst_apply`, `lieAlgebroid_leibnizator`,
  `lieAlgebroid_leibnizator_inl_add_inr`, `lieAlgebroidTruncationEquiv`,
  `tangentAlgebroidBracket`, `isFManifoldAlgebra_tangentAlgebroidBracket`,
  `tangentAlgebroidBracket_mk`, `tangentAlgebroidBracket_mk_fst_apply`,
  `tangentAlgebroidBracket_mk_snd_apply`, `tangentAlgebroid_leibnizator`,
  `isFManifoldAlgebra_tangentAlgebroidBracket_real`,
  `not_isPoissonBracket_tangentAlgebroidBracket_real`.
- **Polynomial derivation algebra**:
  `polyDerivStructure`, `polyDerivBracket`, `isFManifoldAlgebra_polyDerivBracket`,
  `derivation_polynomial_eq_smul_derivative'`, `polyDerivStructure_anchor_smul`,
  `lie_smul_derivative'`, `polyDeriv_mul_mk`, `polyDerivBracket_mk`, `polyDeriv_leibnizator`,
  `polyDeriv_leibnizator_two`, `polyDeriv_leibnizator_X_derivative'`,
  `polyDeriv_leibnizator_X_derivative'_ne_zero`, `not_isPoissonBracket_polyDerivBracket`,
  `wittU`, `wittE`, `wittU_mul_wittU`, `wittU_mul_wittE`, `wittE_mul_wittE`,
  `polyDerivBracket_wittE_wittE`, `polyDerivBracket_wittE_neg_one_self`,
  `polyDerivBracket_wittE_wittU`, `polyDerivBracket_wittE_neg_one_wittU_zero`,
  `polyDerivBracket_wittU_wittU`, `leibnizator_wittU_pos`, `leibnizator_wittU_zero`.
- **Cotangent $F$-manifold algebra of a Poisson algebra**:
  `cotangentStructure`, `cotangentFManifoldBracket`,
  `isFManifoldAlgebra_cotangentFManifoldBracket`, `cotangentStructure_anchor_D`,
  `cotangent_bracket_D_D`, `cotangent_bracket_smul_D`, `cotangentFManifold_mul_mk`,
  `cotangentFManifold_mul_inl_add_inr`, `cotangentFManifoldBracket_mk`,
  `cotangentFManifoldBracket_inl_add_inr`, `cotangentFManifold_leibnizator`,
  `cotangentFManifold_leibnizator_D`, `isPoissonBracket_cotangentFManifoldBracket_iff`,
  `poissonBracket_eq_trace_leibnizator`.
- **Symplectic affine plane**:
  `symplecticPlaneDx`, `symplecticPlaneDy`, `symplecticPlane_bracket_X_Y`,
  `symplecticPlane_anchor_dx`, `symplecticPlane_anchor_dy`, `symplecticPlane_bracket_dx_dy`,
  `symplecticPlane_F_bracket_dx_base`, `symplecticPlane_F_bracket_dy_base`,
  `symplecticPlane_F_bracket_dx_dy`, `symplecticPlane_bracket_oneForms`,
  `symplecticPlane_F_bracket`, `symplecticPlane_leibnizator_dx_dy`,
  `symplecticPlane_leibnizator_X_dx_dy`, `symplecticPlane_leibnizator_X_dx_dy_ne_zero`,
  `not_isPoissonBracket_symplecticPlane`, `symplecticPlaneCotangentBasis`,
  `symplecticPlane_finite`, `symplecticPlane_projective`, `symplecticPlane_rankAtStalk`,
  `symplecticPlane_poissonBracket_eq_trace`.

## Source correspondence

From `From_Lie-Rinehart_Algebras_to_F-Manifold_Algebras_final.tex`
(arXiv:2608.12802v1, Section 4, `sec:examples`):
- Subsection 4.1 (Lie algebroids): `lieAlgebroidBracket`, `isFManifoldAlgebra_lieAlgebroidBracket`,
  `\label{eq:lie-algebroid-F-product}` (`lieAlgebroid_mul_mk`),
  `\label{eq:lie-algebroid-F-bracket}` (`lieAlgebroidBracket_mk`,
  `lieAlgebroidBracket_mk_fst_apply`),
  `\label{eq:lie-algebroid-Leibnizator}` (`lieAlgebroid_leibnizator`),
  `tangentAlgebroidBracket`, `isFManifoldAlgebra_tangentAlgebroidBracket`.
- Subsection 4.2 (Polynomial derivation algebra): `polyDerivStructure`, `polyDerivBracket`,
  `isFManifoldAlgebra_polyDerivBracket`, `\label{eq:poly-product}` (`polyDeriv_mul_mk`),
  `\label{eq:poly-bracket}` (`polyDerivBracket_mk`),
  `\label{eq:poly-Leibnizator}` (`polyDeriv_leibnizator`),
  `not_isPoissonBracket_polyDerivBracket`, Witt-type basis (`wittU`, `wittE`,
  `wittU_mul_wittU`..`leibnizator_wittU_zero`).
- Subsection 4.3 (Cotangent $F$-manifold algebra of a Poisson algebra): `cotangentStructure`,
  `cotangentFManifoldBracket`, `isFManifoldAlgebra_cotangentFManifoldBracket`,
  `\label{eq:cot-anchor}` (`cotangentStructure_anchor_D`),
  `\label{eq:cot-exact}` (`cotangent_bracket_D_D`),
  `\label{eq:cot-bracket-adf}` (`cotangent_bracket_smul_D`),
  `\label{eq:cot-F-product}` (`cotangentFManifold_mul_mk`),
  `\label{eq:cot-F-bracket}` (`cotangentFManifoldBracket_mk`),
  `\label{eq:cot-Leibnizator}` (`cotangentFManifold_leibnizator`),
  `\label{eq:cot-exact-Leibnizator}` (`cotangentFManifold_leibnizator_D`),
  `\label{eq:poisson-from-cotangent-trace}` (`poissonBracket_eq_trace_leibnizator`).
- Subsection 4.4 (Symplectic affine plane): `symplecticPlaneDx`, `symplecticPlaneDy`,
  `symplecticPlane_anchor_dx`, `symplecticPlane_anchor_dy`, `symplecticPlane_bracket_dx_dy`,
  `symplecticPlane_bracket_oneForms`, `symplecticPlane_F_bracket`,
  `\label{eq:symplectic-plane-Leibnizator}` (`symplecticPlane_leibnizator_dx_dy`),
  `not_isPoissonBracket_symplecticPlane`, `symplecticPlane_poissonBracket_eq_trace`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped LieRinehartAlgebra

namespace Papers.arxiv_2608_12802

/-! ### 1. Lie Algebroids and the Tangent Lie Algebroid -/

section LieAlgebroids

open Bundle Manifold VectorField
open scoped ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Product formula `(f + X) * (g + Y) = fg + fY + gX` in `C^∞⟮I, M; ℝ⟯ ⊕ A.Sections`. -/
@[simp, grind =]
theorem lieAlgebroid_mul_mk (A : TauCeti.LieAlgebroid I F V)
    (f g : C^∞⟮I, M; ℝ⟯) (X Y : A.Sections) :
    (⟨f, X⟩ * ⟨g, Y⟩ : FManifoldCarrier C^∞⟮I, M; ℝ⟯ A.Sections) =
      ⟨f * g, f • Y + g • X⟩ :=
  rfl

/-- Product formula in direct-sum embedding notation `inl f + inr X` for a Lie algebroid. -/
theorem lieAlgebroid_mul_inl_add_inr (A : TauCeti.LieAlgebroid I F V)
    (f g : C^∞⟮I, M; ℝ⟯) (X Y : A.Sections) :
    (FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections f +
        FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections X) *
      (FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections g +
        FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections Y) =
      FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections (f * g) +
        FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections (f • Y + g • X) := by
  rw [← FManifoldCarrier.mk_eq_inl_add_inr, ← FManifoldCarrier.mk_eq_inl_add_inr,
    ← FManifoldCarrier.mk_eq_inl_add_inr]
  rfl

/-- First-order truncation isomorphism identifying `Sym(A.Sections) / I^2` with
`FManifoldCarrier C^∞⟮I, M; ℝ⟯ A.Sections`. -/
noncomputable def lieAlgebroidTruncationEquiv (A : TauCeti.LieAlgebroid I F V) :
    (SymmetricAlgebra C^∞⟮I, M; ℝ⟯ A.Sections ⧸
        posDegIdeal C^∞⟮I, M; ℝ⟯ A.Sections ^ 2) ≃ₐ[C^∞⟮I, M; ℝ⟯]
      FManifoldCarrier C^∞⟮I, M; ℝ⟯ A.Sections :=
  quotientPosDegIdealSqAlgEquiv C^∞⟮I, M; ℝ⟯ A.Sections

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- Semidirect $F$-manifold Lie bracket on `FManifoldCarrier C^∞⟮I, M; ℝ⟯ A.Sections` associated
to a smooth Lie algebroid `A : TauCeti.LieAlgebroid I F V`. -/
noncomputable def lieAlgebroidBracket (A : TauCeti.LieAlgebroid I F V) :
    FManifoldCarrier C^∞⟮I, M; ℝ⟯ A.Sections →ₗ[ℝ]
      FManifoldCarrier C^∞⟮I, M; ℝ⟯ A.Sections →ₗ[ℝ]
      FManifoldCarrier C^∞⟮I, M; ℝ⟯ A.Sections :=
  semidirectBracket (LieRinehartStructure.ofLieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯ A.Sections)

/-- Definitional unfolding of `lieAlgebroidBracket A`. -/
theorem lieAlgebroidBracket_def (A : TauCeti.LieAlgebroid I F V) :
    lieAlgebroidBracket A =
      semidirectBracket (LieRinehartStructure.ofLieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯ A.Sections) :=
  rfl

/-- For any smooth Lie algebroid `A` over a finite-dimensional Hausdorff smooth manifold `M`,
`C^∞⟮I, M; ℝ⟯ ⊕ A.Sections` equipped with `lieAlgebroidBracket A` is an $F$-manifold algebra. -/
theorem isFManifoldAlgebra_lieAlgebroidBracket (A : TauCeti.LieAlgebroid I F V) :
    (lieAlgebroidBracket A).IsFManifoldAlgebra :=
  isFManifoldAlgebra_semidirectBracket
    (LieRinehartStructure.ofLieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯ A.Sections)

/-- Bracket formula `[f + X, g + Y] = ρ(X)(g) - ρ(Y)(f) + [X, Y]_E` for a Lie algebroid. -/
@[simp, grind =]
theorem lieAlgebroidBracket_mk (A : TauCeti.LieAlgebroid I F V)
    (f g : C^∞⟮I, M; ℝ⟯) (X Y : A.Sections) :
    lieAlgebroidBracket A ⟨f, X⟩ ⟨g, Y⟩ =
      ⟨A.anchorDeriv (A.sectionsEquiv X) g - A.anchorDeriv (A.sectionsEquiv Y) f, ⁅X, Y⁆⟩ :=
  rfl

/-- Bracket formula in direct-sum embedding notation `inl f + inr X` for a Lie algebroid. -/
theorem lieAlgebroidBracket_inl_add_inr (A : TauCeti.LieAlgebroid I F V)
    (f g : C^∞⟮I, M; ℝ⟯) (X Y : A.Sections) :
    lieAlgebroidBracket A
        (FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections f +
          FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections X)
        (FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections g +
          FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections Y) =
      FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections
          (A.anchorDeriv (A.sectionsEquiv X) g - A.anchorDeriv (A.sectionsEquiv Y) f) +
        FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections ⁅X, Y⁆ := by
  rw [← FManifoldCarrier.mk_eq_inl_add_inr, ← FManifoldCarrier.mk_eq_inl_add_inr,
    ← FManifoldCarrier.mk_eq_inl_add_inr]
  rfl

/-- Pointwise evaluation at `x : M` of the base-function component of
`lieAlgebroidBracket A ⟨f, X⟩ ⟨g, Y⟩`. -/
theorem lieAlgebroidBracket_mk_fst_apply (A : TauCeti.LieAlgebroid I F V)
    (f g : C^∞⟮I, M; ℝ⟯) (X Y : A.Sections) (x : M) :
    (lieAlgebroidBracket A ⟨f, X⟩ ⟨g, Y⟩).fst x =
      mvfderiv I g x (A.anchor x (A.sectionsEquiv X x)) -
        mvfderiv I f x (A.anchor x (A.sectionsEquiv Y x)) := by
  rw [lieAlgebroidBracket_mk, ContMDiffMap.coe_sub, Pi.sub_apply,
    TauCeti.LieAlgebroid.anchorDeriv_apply, TauCeti.LieAlgebroid.anchorDeriv_apply]

/-- Leibnizator formula `P_{f+X}(g+Y, h+Z) = ρ(Y)(f) Z + ρ(Z)(f) Y` for a Lie algebroid. -/
@[grind =]
theorem lieAlgebroid_leibnizator (A : TauCeti.LieAlgebroid I F V)
    (f g h : C^∞⟮I, M; ℝ⟯) (X Y Z : A.Sections) :
    LinearMap.hertlingManinDefect (lieAlgebroidBracket A) ⟨f, X⟩ ⟨g, Y⟩ ⟨h, Z⟩ =
      ⟨0, A.anchorDeriv (A.sectionsEquiv Y) f • Z +
        A.anchorDeriv (A.sectionsEquiv Z) f • Y⟩ :=
  leibnizator_formula (LieRinehartStructure.ofLieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯ A.Sections)
    f g h X Y Z

/-- Leibnizator formula in direct-sum embedding notation `inl f + inr X` for a Lie algebroid. -/
theorem lieAlgebroid_leibnizator_inl_add_inr (A : TauCeti.LieAlgebroid I F V)
    (f g h : C^∞⟮I, M; ℝ⟯) (X Y Z : A.Sections) :
    LinearMap.hertlingManinDefect (lieAlgebroidBracket A)
        (FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections f +
          FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections X)
        (FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections g +
          FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections Y)
        (FManifoldCarrier.inlAlgHom ℝ C^∞⟮I, M; ℝ⟯ A.Sections h +
          FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections Z) =
      FManifoldCarrier.inrLinearMap C^∞⟮I, M; ℝ⟯ A.Sections
        (A.anchorDeriv (A.sectionsEquiv Y) f • Z +
          A.anchorDeriv (A.sectionsEquiv Z) f • Y) := by
  rw [← FManifoldCarrier.mk_eq_inl_add_inr, ← FManifoldCarrier.mk_eq_inl_add_inr,
    ← FManifoldCarrier.mk_eq_inl_add_inr, lieAlgebroid_leibnizator]
  rfl

variable (I M) in
/-- Semidirect $F$-manifold bracket on `C^∞⟮I, M; ℝ⟯ ⊕ 𝔛(M)` associated to the tangent Lie
algebroid `TauCeti.LieAlgebroid.tangent I M`. -/
noncomputable def tangentAlgebroidBracket :
    FManifoldCarrier C^∞⟮I, M; ℝ⟯ (TauCeti.LieAlgebroid.tangent I M).Sections →ₗ[ℝ]
      FManifoldCarrier C^∞⟮I, M; ℝ⟯ (TauCeti.LieAlgebroid.tangent I M).Sections →ₗ[ℝ]
      FManifoldCarrier C^∞⟮I, M; ℝ⟯ (TauCeti.LieAlgebroid.tangent I M).Sections :=
  lieAlgebroidBracket (TauCeti.LieAlgebroid.tangent I M)

/-- The tangent Lie algebroid direct sum `C^∞⟮I, M; ℝ⟯ ⊕ 𝔛(M)` equipped with
`tangentAlgebroidBracket I M` is an $F$-manifold algebra. -/
theorem isFManifoldAlgebra_tangentAlgebroidBracket :
    (tangentAlgebroidBracket I M).IsFManifoldAlgebra :=
  isFManifoldAlgebra_lieAlgebroidBracket (TauCeti.LieAlgebroid.tangent I M)

/-- Bracket formula `[f + X, g + Y] = X(g) - Y(f) + [X, Y]` for the tangent Lie algebroid. -/
@[simp, grind =]
theorem tangentAlgebroidBracket_mk (f g : C^∞⟮I, M; ℝ⟯)
    (X Y : (TauCeti.LieAlgebroid.tangent I M).Sections) :
    tangentAlgebroidBracket I M ⟨f, X⟩ ⟨g, Y⟩ =
      ⟨(TauCeti.LieAlgebroid.tangent I M).anchorDeriv
          ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv X) g -
        (TauCeti.LieAlgebroid.tangent I M).anchorDeriv
          ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv Y) f, ⁅X, Y⁆⟩ :=
  rfl

/-- Pointwise evaluation at `x : M` of the base-function component of
`tangentAlgebroidBracket I M ⟨f, X⟩ ⟨g, Y⟩`. -/
theorem tangentAlgebroidBracket_mk_fst_apply (f g : C^∞⟮I, M; ℝ⟯)
    (X Y : (TauCeti.LieAlgebroid.tangent I M).Sections) (x : M) :
    (tangentAlgebroidBracket I M ⟨f, X⟩ ⟨g, Y⟩).fst x =
      mvfderiv I g x ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv X x) -
        mvfderiv I f x ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv Y x) := by
  rw [tangentAlgebroidBracket, lieAlgebroidBracket_mk_fst_apply,
    TauCeti.LieAlgebroid.tangent_anchor_apply, TauCeti.LieAlgebroid.tangent_anchor_apply]

/-- Pointwise evaluation at `x : M` of the vector-field component of
`tangentAlgebroidBracket I M ⟨f, X⟩ ⟨g, Y⟩`. -/
theorem tangentAlgebroidBracket_mk_snd_apply (f g : C^∞⟮I, M; ℝ⟯)
    (X Y : (TauCeti.LieAlgebroid.tangent I M).Sections) (x : M) :
    (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv
        (tangentAlgebroidBracket I M ⟨f, X⟩ ⟨g, Y⟩).snd x =
      mlieBracket I ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv X)
        ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv Y) x := by
  rw [tangentAlgebroidBracket_mk, TauCeti.LieAlgebroid.sectionsEquiv_lie,
    TauCeti.LieAlgebroid.tangent_bracket_apply]

/-- Leibnizator formula `P_{f+X}(g+Y, h+Z) = Y(f) Z + Z(f) Y` for the tangent Lie algebroid. -/
@[grind =]
theorem tangentAlgebroid_leibnizator (f g h : C^∞⟮I, M; ℝ⟯)
    (X Y Z : (TauCeti.LieAlgebroid.tangent I M).Sections) :
    LinearMap.hertlingManinDefect (tangentAlgebroidBracket I M) ⟨f, X⟩ ⟨g, Y⟩ ⟨h, Z⟩ =
      ⟨0, (TauCeti.LieAlgebroid.tangent I M).anchorDeriv
          ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv Y) f • Z +
        (TauCeti.LieAlgebroid.tangent I M).anchorDeriv
          ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv Z) f • Y⟩ :=
  lieAlgebroid_leibnizator (TauCeti.LieAlgebroid.tangent I M) f g h X Y Z

/-- Concrete manifold instantiation on `M = ℝ`: the tangent Lie algebroid $F$-manifold algebra
`C^∞(ℝ) ⊕ 𝔛(ℝ)` is an $F$-manifold algebra. -/
theorem isFManifoldAlgebra_tangentAlgebroidBracket_real :
    (tangentAlgebroidBracket (modelWithCornersSelf ℝ ℝ) ℝ).IsFManifoldAlgebra :=
  isFManifoldAlgebra_tangentAlgebroidBracket

/-- Concrete non-Poisson witness on `M = ℝ`: the tangent Lie algebroid $F$-manifold algebra
`C^∞(ℝ) ⊕ 𝔛(ℝ)` is not a Poisson algebra. -/
theorem not_isPoissonBracket_tangentAlgebroidBracket_real :
    ¬ (tangentAlgebroidBracket (modelWithCornersSelf ℝ ℝ) ℝ).IsPoissonBracket := by
  intro hP
  let f : C^∞⟮modelWithCornersSelf ℝ ℝ, ℝ; ℝ⟯ := ContMDiffMap.id
  let T := TauCeti.LieAlgebroid.tangent (modelWithCornersSelf ℝ ℝ) ℝ
  let v : TangentSpace (modelWithCornersSelf ℝ ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)
  obtain ⟨c, hc, hcx⟩ := FiberBundle.exists_contMDiff_section_eq
    (modelWithCornersSelf ℝ ℝ) ℝ ∞ v
  let X : T.Sections := T.sectionsEquiv.symm ⟨c, hc⟩
  have hdef := hP.hertlingManinDefect_eq_zero ⟨f, 0⟩ ⟨0, X⟩ ⟨0, X⟩
  rw [tangentAlgebroid_leibnizator] at hdef
  have hsnd := congrArg (fun z ↦ T.sectionsEquiv z.snd (0 : ℝ)) hdef
  have hX0 : T.sectionsEquiv X (0 : ℝ) = v := by simp [X, hcx]
  have hderiv : T.anchorDeriv (T.sectionsEquiv X) f 0 = (1 : ℝ) := by
    rw [TauCeti.LieAlgebroid.anchorDeriv_apply, TauCeti.LieAlgebroid.tangent_anchor_apply, hX0,
      mvfderiv_eq_fderiv]
    change fderiv ℝ id (0 : ℝ) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ) v) = 1
    rw [fderiv_id]
    simp [v]
  change T.sectionsEquiv
      (T.anchorDeriv (T.sectionsEquiv X) f • X +
        T.anchorDeriv (T.sectionsEquiv X) f • X) 0 =
      T.sectionsEquiv 0 0 at hsnd
  rw [map_add, map_smul, map_zero, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
    hderiv, one_smul, hX0] at hsnd
  have h2 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)) hsnd
  simp [v] at h2

end LieAlgebroids

/-! ### 2. The Polynomial Derivation Algebra -/

section PolynomialDerivations

/-- Bundled Lie--Rinehart structure on `(𝕜[X], Der_𝕜(𝕜[X]))` over a commutative ring `𝕜`. -/
noncomputable def polyDerivStructure (𝕜 : Type*) [CommRing 𝕜] :
    LieRinehartStructure 𝕜 (Polynomial 𝕜) (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)) :=
  LieRinehartStructure.ofLieRinehartAlgebra 𝕜 (Polynomial 𝕜)
    (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜))

/-- Semidirect $F$-manifold Lie bracket on `𝕜[X] ⊕ Der_𝕜(𝕜[X])`. -/
noncomputable def polyDerivBracket (𝕜 : Type*) [CommRing 𝕜] :
    FManifoldCarrier (Polynomial 𝕜) (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)) →ₗ[𝕜]
      FManifoldCarrier (Polynomial 𝕜) (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)) →ₗ[𝕜]
      FManifoldCarrier (Polynomial 𝕜) (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)) :=
  semidirectBracket (polyDerivStructure 𝕜)

/-- Definitional unfolding of `polyDerivBracket 𝕜`. -/
theorem polyDerivBracket_def (𝕜 : Type*) [CommRing 𝕜] :
    polyDerivBracket 𝕜 = semidirectBracket (polyDerivStructure 𝕜) :=
  rfl

/-- Over any commutative ring `𝕜`, `𝕜[X] ⊕ Der_𝕜(𝕜[X])` with `polyDerivBracket 𝕜` is an
$F$-manifold algebra. -/
theorem isFManifoldAlgebra_polyDerivBracket (𝕜 : Type*) [CommRing 𝕜] :
    (polyDerivBracket 𝕜).IsFManifoldAlgebra :=
  isFManifoldAlgebra_semidirectBracket (polyDerivStructure 𝕜)

/-- Every `𝕜`-derivation of `Polynomial 𝕜` has the form `f • D` with `f = δ X` and
`D = Polynomial.derivative'`. -/
theorem derivation_polynomial_eq_smul_derivative' {𝕜 : Type*} [CommRing 𝕜]
    (δ : Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)) :
    δ = δ Polynomial.X • Polynomial.derivative' := by
  refine Polynomial.derivation_ext ?_
  simp [smul_eq_mul]

/-- The anchor of `f • D` evaluates on a polynomial `b` as `f * derivative b`. -/
@[simp, grind =]
theorem polyDerivStructure_anchor_smul {𝕜 : Type*} [CommRing 𝕜] (f b : Polynomial 𝕜) :
    (polyDerivStructure 𝕜).anchor (f • Polynomial.derivative') b =
      f * Polynomial.derivative b :=
  rfl

/-- The Lie bracket of polynomial derivations satisfies
`[f D, g D] = (f * g' - g * f') D`. -/
@[simp, grind =]
theorem lie_smul_derivative' {𝕜 : Type*} [CommRing 𝕜] (f g : Polynomial 𝕜) :
    ⁅f • (Polynomial.derivative' (R := 𝕜)), g • (Polynomial.derivative' (R := 𝕜))⁆ =
      (f * Polynomial.derivative g - g * Polynomial.derivative f) • Polynomial.derivative' := by
  refine Polynomial.derivation_ext (R := 𝕜) (A := Polynomial 𝕜) ?_
  simp [Derivation.commutator_apply, smul_eq_mul]
  ring

/-- Product formula `(a + f D) * (b + g D) = ab + (ag + bf) D` in `𝕜[X] ⊕ Der_𝕜(𝕜[X])`. -/
@[simp, grind =]
theorem polyDeriv_mul_mk {𝕜 : Type*} [CommRing 𝕜] (a b f g : Polynomial 𝕜) :
    (⟨a, f • Polynomial.derivative'⟩ * ⟨b, g • Polynomial.derivative'⟩ :
        FManifoldCarrier (Polynomial 𝕜) (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜))) =
      ⟨a * b, (a * g + b * f) • Polynomial.derivative'⟩ := by
  refine FManifoldCarrier.ext rfl ?_
  rw [FManifoldCarrier.mul_snd, smul_smul, smul_smul, ← add_smul]

/-- Semidirect bracket formula `[a + f D, b + g D] = (f b' - g a') + (f g' - g f') D` in
`𝕜[X] ⊕ Der_𝕜(𝕜[X])`. -/
@[simp, grind =]
theorem polyDerivBracket_mk {𝕜 : Type*} [CommRing 𝕜] (a b f g : Polynomial 𝕜) :
    polyDerivBracket 𝕜 ⟨a, f • Polynomial.derivative'⟩ ⟨b, g • Polynomial.derivative'⟩ =
      ⟨f * Polynomial.derivative b - g * Polynomial.derivative a,
        (f * Polynomial.derivative g - g * Polynomial.derivative f) • Polynomial.derivative'⟩ := by
  rw [polyDerivBracket_def, semidirectBracket_mk, polyDerivStructure_anchor_smul,
    polyDerivStructure_anchor_smul]
  congr 1
  exact lie_smul_derivative' f g

/-- Leibnizator formula `P_{a + f D}(b + g D, c + h D) = a' (gh + hg) D` in
`𝕜[X] ⊕ Der_𝕜(𝕜[X])`. -/
theorem polyDeriv_leibnizator {𝕜 : Type*} [CommRing 𝕜] (a b c f g h : Polynomial 𝕜) :
    LinearMap.hertlingManinDefect (polyDerivBracket 𝕜)
        ⟨a, f • Polynomial.derivative'⟩
        ⟨b, g • Polynomial.derivative'⟩
        ⟨c, h • Polynomial.derivative'⟩ =
      ⟨0, (Polynomial.derivative a * (g * h + h * g)) • Polynomial.derivative'⟩ := by
  rw [polyDerivBracket_def, leibnizator_formula, polyDerivStructure_anchor_smul,
    polyDerivStructure_anchor_smul, smul_smul, smul_smul, ← add_smul]
  congr 2
  ring

/-- Leibnizator formula `P_{a + f D}(b + g D, c + h D) = (2 a' g h) D` in
`𝕜[X] ⊕ Der_𝕜(𝕜[X])`. -/
theorem polyDeriv_leibnizator_two {𝕜 : Type*} [CommRing 𝕜] (a b c f g h : Polynomial 𝕜) :
    LinearMap.hertlingManinDefect (polyDerivBracket 𝕜)
        ⟨a, f • Polynomial.derivative'⟩
        ⟨b, g • Polynomial.derivative'⟩
        ⟨c, h • Polynomial.derivative'⟩ =
      ⟨0, (2 * Polynomial.derivative a * g * h) • Polynomial.derivative'⟩ := by
  rw [polyDeriv_leibnizator]
  congr 2
  ring

/-- Evaluation of the Leibnizator on `(X, D, D)` yields `P_X(D, D) = 2 D`. -/
theorem polyDeriv_leibnizator_X_derivative' (𝕜 : Type*) [CommRing 𝕜] :
    LinearMap.hertlingManinDefect (polyDerivBracket 𝕜)
        ⟨Polynomial.X, 0⟩ ⟨0, Polynomial.derivative'⟩ ⟨0, Polynomial.derivative'⟩ =
      ⟨0, (2 : Polynomial 𝕜) • Polynomial.derivative'⟩ := by
  have h := polyDeriv_leibnizator_two (𝕜 := 𝕜) Polynomial.X 0 0 0 1 1
  simpa using h

/-- Over any characteristic-zero field `𝕜`, the Leibnizator `P_X(D, D) = 2 D` is nonzero. -/
theorem polyDeriv_leibnizator_X_derivative'_ne_zero (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    LinearMap.hertlingManinDefect (polyDerivBracket 𝕜)
        ⟨Polynomial.X, 0⟩ ⟨0, Polynomial.derivative'⟩ ⟨0, Polynomial.derivative'⟩ ≠ 0 := by
  rw [polyDeriv_leibnizator_X_derivative']
  intro h0
  have hsnd := Derivation.congr_fun (congrArg FManifoldCarrier.snd h0) Polynomial.X
  simp at hsnd

/-- Over any characteristic-zero field `𝕜`, `polyDerivBracket 𝕜` is not a Poisson bracket. -/
theorem not_isPoissonBracket_polyDerivBracket (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ¬ (polyDerivBracket 𝕜).IsPoissonBracket :=
  fun hP ↦ polyDeriv_leibnizator_X_derivative'_ne_zero 𝕜
    (hP.hertlingManinDefect_eq_zero ⟨Polynomial.X, 0⟩ ⟨0, Polynomial.derivative'⟩
      ⟨0, Polynomial.derivative'⟩)

/-- Base basis element `u_r = ⟨X^r, 0⟩` (`r ≥ 0`) of `𝕜[X] ⊕ Der_𝕜(𝕜[X])`. -/
noncomputable def wittU (𝕜 : Type*) [CommRing 𝕜] (r : ℕ) :
    FManifoldCarrier (Polynomial 𝕜) (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)) :=
  ⟨Polynomial.X ^ r, 0⟩

/-- Derivation basis element `e_m = ⟨0, X^{m+1} D⟩` (`m ≥ -1`) of `𝕜[X] ⊕ Der_𝕜(𝕜[X])`. -/
noncomputable def wittE (𝕜 : Type*) [CommRing 𝕜] (m : ℤ) (_hm : -1 ≤ m) :
    FManifoldCarrier (Polynomial 𝕜) (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)) :=
  ⟨0, (Polynomial.X (R := 𝕜) ^ (m + 1).toNat) • Polynomial.derivative'⟩

/-- Product relation `u_r * u_s = u_{r + s}` in the Witt-type basis. -/
@[simp, grind =]
theorem wittU_mul_wittU (𝕜 : Type*) [CommRing 𝕜] (r s : ℕ) :
    wittU 𝕜 r * wittU 𝕜 s = wittU 𝕜 (r + s) := by
  refine FManifoldCarrier.ext ?_ ?_
  · simp [wittU, pow_add]
  · simp [wittU]

/-- Product relation `u_r * e_m = e_{r + m}` in the Witt-type basis. -/
@[simp, grind =]
theorem wittU_mul_wittE (𝕜 : Type*) [CommRing 𝕜] (r : ℕ) (m : ℤ) (hm : -1 ≤ m) :
    wittU 𝕜 r * wittE 𝕜 m hm = wittE 𝕜 (r + m) (by omega) := by
  refine FManifoldCarrier.ext ?_ ?_
  · simp [wittU, wittE]
  · have hexp : r + (m + 1).toNat = (r + m + 1).toNat := by omega
    simp [wittU, wittE, smul_smul, ← pow_add, hexp]

/-- Product relation `e_m * e_n = 0` in the Witt-type basis. -/
@[simp, grind =]
theorem wittE_mul_wittE (𝕜 : Type*) [CommRing 𝕜]
    (m n : ℤ) (hm : -1 ≤ m) (hn : -1 ≤ n) :
    wittE 𝕜 m hm * wittE 𝕜 n hn = 0 := by
  refine FManifoldCarrier.ext ?_ ?_ <;> simp [wittE]

private lemma zsmul_wittE (𝕜 : Type*) [CommRing 𝕜] (c m : ℤ) (hm : -1 ≤ m) :
    c • wittE 𝕜 m hm =
      ⟨0, ((c : Polynomial 𝕜) * Polynomial.X ^ (m + 1).toNat) • Polynomial.derivative'⟩ := by
  refine FManifoldCarrier.ext ?_ ?_
  · simp [wittE]
  · simp only [FManifoldCarrier.smul_snd, wittE, ← Int.cast_smul_eq_zsmul (Polynomial 𝕜),
      smul_smul]

private lemma zsmul_wittU (𝕜 : Type*) [CommRing 𝕜] (c : ℤ) (r : ℕ) :
    c • wittU 𝕜 r = ⟨(c : Polynomial 𝕜) * Polynomial.X ^ r, 0⟩ := by
  refine FManifoldCarrier.ext ?_ ?_
  · simp only [FManifoldCarrier.smul_fst, wittU, ← Int.cast_smul_eq_zsmul (Polynomial 𝕜),
      smul_eq_mul]
  · exact smul_zero c

/-- Witt bracket relation `[e_m, e_n] = (n - m) e_{m + n}` for `m + n ≥ -1`. -/
theorem polyDerivBracket_wittE_wittE (𝕜 : Type*) [CommRing 𝕜]
    (m n : ℤ) (hm : -1 ≤ m) (hn : -1 ≤ n) (hmn : -1 ≤ m + n) :
    polyDerivBracket 𝕜 (wittE 𝕜 m hm) (wittE 𝕜 n hn) =
      (n - m : ℤ) • wittE 𝕜 (m + n) hmn := by
  rw [wittE, wittE]
  have hbr := polyDerivBracket_mk (𝕜 := 𝕜) 0 0
    (Polynomial.X ^ (m + 1).toNat) (Polynomial.X ^ (n + 1).toNat)
  simp only [Polynomial.derivative_zero, mul_zero, sub_self] at hbr
  rw [hbr, zsmul_wittE]
  congr 2
  set p : ℕ := (m + 1).toNat
  set q : ℕ := (n + 1).toNat
  rcases eq_or_lt_of_le (Nat.zero_le p) with hp0 | hppos
  · have hqpos : 0 < q := by omega
    have hexp : q - 1 = (m + n + 1).toNat := by omega
    have hcoeff : ((n - m : ℤ) : Polynomial 𝕜) = (q : Polynomial 𝕜) := by
      have hnm : n - m = (q : ℤ) := by omega
      rw [hnm, Int.cast_natCast]
    rw [← hp0, pow_zero, one_mul, Polynomial.derivative_one, mul_zero, sub_zero,
      Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, hexp, hcoeff]
  · rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hqpos
    · have hexp : p - 1 = (m + n + 1).toNat := by omega
      have hcoeff : ((n - m : ℤ) : Polynomial 𝕜) = -(p : Polynomial 𝕜) := by
        have hnm : n - m = -(p : ℤ) := by omega
        rw [hnm, Int.cast_neg, Int.cast_natCast]
      rw [← hq0, pow_zero, Polynomial.derivative_one, mul_zero, one_mul, zero_sub,
        Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, hexp, hcoeff, neg_mul]
    · have hexp1 : p + (q - 1) = (m + n + 1).toNat := by omega
      have hexp2 : q + (p - 1) = (m + n + 1).toNat := by omega
      have hcoeff : ((n - m : ℤ) : Polynomial 𝕜) = (q : Polynomial 𝕜) - (p : Polynomial 𝕜) := by
        have hnm : n - m = (q : ℤ) - (p : ℤ) := by omega
        rw [hnm, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      rw [Polynomial.derivative_X_pow, Polynomial.derivative_X_pow,
        Polynomial.C_eq_natCast, Polynomial.C_eq_natCast, mul_left_comm, ← pow_add, hexp1,
        mul_left_comm (Polynomial.X ^ q), ← pow_add, hexp2, hcoeff, sub_mul]

/-- Excluded boundary Witt bracket `[e_{-1}, e_{-1}] = 0`. -/
@[simp, grind =]
theorem polyDerivBracket_wittE_neg_one_self (𝕜 : Type*) [CommRing 𝕜] :
    polyDerivBracket 𝕜 (wittE 𝕜 (-1) le_rfl) (wittE 𝕜 (-1) le_rfl) = 0 := by
  rw [wittE]
  have hbr := polyDerivBracket_mk (𝕜 := 𝕜) 0 0
    (Polynomial.X ^ (-1 + 1 : ℤ).toNat) (Polynomial.X ^ (-1 + 1 : ℤ).toNat)
  simp only [Polynomial.derivative_zero, mul_zero, sub_self, zero_smul] at hbr
  exact hbr

/-- Witt action bracket `[e_m, u_r] = r u_{m + r}` for `m + r ≥ 0`. -/
theorem polyDerivBracket_wittE_wittU (𝕜 : Type*) [CommRing 𝕜]
    (m : ℤ) (hm : -1 ≤ m) (r : ℕ) (hmr : 0 ≤ m + r) :
    polyDerivBracket 𝕜 (wittE 𝕜 m hm) (wittU 𝕜 r) =
      (r : ℤ) • wittU 𝕜 (m + r).toNat := by
  rw [wittE, wittU]
  have hbr := polyDerivBracket_mk (𝕜 := 𝕜) 0 (Polynomial.X ^ r)
    (Polynomial.X ^ (m + 1).toNat) 0
  simp only [zero_smul, zero_mul, sub_zero, Polynomial.derivative_zero, mul_zero] at hbr
  rw [hbr, zsmul_wittU]
  congr 1
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · simp
  · have hexp : (m + 1).toNat + (r - 1) = (m + r).toNat := by omega
    rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, mul_left_comm, ← pow_add, hexp,
      Int.cast_natCast]

/-- Excluded boundary Witt action bracket `[e_{-1}, u_0] = 0`. -/
@[simp, grind =]
theorem polyDerivBracket_wittE_neg_one_wittU_zero (𝕜 : Type*) [CommRing 𝕜] :
    polyDerivBracket 𝕜 (wittE 𝕜 (-1) le_rfl) (wittU 𝕜 0) = 0 := by
  rw [wittE, wittU, pow_zero]
  have hbr := polyDerivBracket_mk (𝕜 := 𝕜) 0 1
    (Polynomial.X ^ (-1 + 1 : ℤ).toNat) 0
  simp only [zero_smul, Polynomial.derivative_one, mul_zero, zero_mul, sub_self,
    Polynomial.derivative_zero] at hbr
  exact hbr

/-- Base-algebra bracket `[u_r, u_s] = 0` in the Witt-type basis. -/
@[simp, grind =]
theorem polyDerivBracket_wittU_wittU (𝕜 : Type*) [CommRing 𝕜] (r s : ℕ) :
    polyDerivBracket 𝕜 (wittU 𝕜 r) (wittU 𝕜 s) = 0 := by
  rw [wittU, wittU]
  have hbr := polyDerivBracket_mk (𝕜 := 𝕜) (Polynomial.X ^ r) (Polynomial.X ^ s) 0 0
  simp only [zero_smul, zero_mul, sub_self] at hbr
  exact hbr

/-- Leibnizator in the Witt-type basis for `r ≥ 1`:
`P_{u_r}(e_m, e_n) = 2 r e_{m + n + r}`. -/
theorem leibnizator_wittU_pos (𝕜 : Type*) [CommRing 𝕜]
    (r : ℕ) (hr : 1 ≤ r) (m n : ℤ) (hm : -1 ≤ m) (hn : -1 ≤ n) :
    LinearMap.hertlingManinDefect (polyDerivBracket 𝕜)
        (wittU 𝕜 r) (wittE 𝕜 m hm) (wittE 𝕜 n hn) =
      (2 * r : ℕ) • wittE 𝕜 (m + n + r) (by omega) := by
  rw [wittU, wittE, wittE]
  have hdef := polyDeriv_leibnizator_two (𝕜 := 𝕜) (Polynomial.X ^ r) 0 0 0
    (Polynomial.X ^ (m + 1).toNat) (Polynomial.X ^ (n + 1).toNat)
  simp only [zero_smul] at hdef
  rw [hdef]
  have hexp : (r - 1) + (m + 1).toNat + (n + 1).toNat = (m + n + r + 1).toNat := by omega
  refine FManifoldCarrier.ext ?_ ?_
  · simp [wittE]
  · simp only [FManifoldCarrier.smul_snd, wittE, ← Nat.cast_smul_eq_nsmul (Polynomial 𝕜),
      smul_smul, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, Nat.cast_mul,
      Nat.cast_ofNat]
    congr 1
    calc
      2 * ((r : Polynomial 𝕜) * Polynomial.X ^ (r - 1)) * Polynomial.X ^ (m + 1).toNat *
          Polynomial.X ^ (n + 1).toNat
        = (2 * (r : Polynomial 𝕜)) *
            (Polynomial.X ^ (r - 1) * Polynomial.X ^ (m + 1).toNat *
              Polynomial.X ^ (n + 1).toNat) := by ring
      _ = (2 * (r : Polynomial 𝕜)) * Polynomial.X ^ (m + n + r + 1).toNat := by
          rw [← pow_add, ← pow_add, hexp]

/-- Leibnizator in the Witt-type basis for `r = 0`: `P_{u_0}(e_m, e_n) = 0`. -/
@[grind =]
theorem leibnizator_wittU_zero (𝕜 : Type*) [CommRing 𝕜]
    (m n : ℤ) (hm : -1 ≤ m) (hn : -1 ≤ n) :
    LinearMap.hertlingManinDefect (polyDerivBracket 𝕜)
        (wittU 𝕜 0) (wittE 𝕜 m hm) (wittE 𝕜 n hn) = 0 := by
  rw [wittU, wittE, wittE, pow_zero]
  have hdef := polyDeriv_leibnizator_two (𝕜 := 𝕜) 1 0 0 0
    (Polynomial.X ^ (m + 1).toNat) (Polynomial.X ^ (n + 1).toNat)
  simp only [zero_smul, Polynomial.derivative_one, mul_zero, zero_mul] at hdef
  exact hdef

end PolynomialDerivations

/-! ### 3. The Cotangent $F$-Manifold Algebra of a Poisson Algebra -/

section CotangentPoisson

variable {𝕜 A : Type*} [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A]
  {B : A →ₗ[𝕜] A →ₗ[𝕜] A} (hB : B.IsPoissonBracket)

/-- Bundled cotangent Lie--Rinehart structure `(A, Ω[A⁄𝕜])` associated to a Poisson bracket
`B` (`hB : B.IsPoissonBracket`). -/
noncomputable def cotangentStructure :
    LieRinehartStructure 𝕜 A hB.CotangentLieRinehart :=
  LieRinehartStructure.ofLieRinehartAlgebra 𝕜 A hB.CotangentLieRinehart

/-- Semidirect $F$-manifold Lie bracket on `FManifoldCarrier A hB.CotangentLieRinehart`
(`A ⊕ Ω[A⁄𝕜]`) associated to a Poisson algebra `(A, B)`. -/
noncomputable def cotangentFManifoldBracket :
    FManifoldCarrier A hB.CotangentLieRinehart →ₗ[𝕜]
      FManifoldCarrier A hB.CotangentLieRinehart →ₗ[𝕜]
      FManifoldCarrier A hB.CotangentLieRinehart :=
  semidirectBracket (cotangentStructure hB)

/-- Definitional unfolding of `cotangentFManifoldBracket hB`. -/
theorem cotangentFManifoldBracket_def :
    cotangentFManifoldBracket hB = semidirectBracket (cotangentStructure hB) :=
  rfl

/-- For every Poisson algebra `(A, B)`, `FManifoldCarrier A hB.CotangentLieRinehart` equipped with
`cotangentFManifoldBracket hB` is an $F$-manifold algebra. -/
theorem isFManifoldAlgebra_cotangentFManifoldBracket :
    (cotangentFManifoldBracket hB).IsFManifoldAlgebra :=
  isFManifoldAlgebra_semidirectBracket (cotangentStructure hB)

/-- Cotangent anchor evaluation on exact differentials: `π♯(df)(g) = {f, g}`. -/
@[simp, grind =]
theorem cotangentStructure_anchor_D (f g : A) :
    (cotangentStructure hB).anchor
        (hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A f)) g = B f g :=
  cotangentLieRinehart_anchor_D hB f g

/-- Koszul bracket on exact differentials: `[df, dg]_π = d{f, g}`. -/
@[grind =]
theorem cotangent_bracket_D_D (f g : A) :
    ⁅hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A f),
        hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A g)⁆ =
      hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A (B f g)) :=
  hB.lie_toCotangentLieRinehart_D f g

/-- Koszul bracket on scaled exact differentials:
`[a df, b dg]_π = ab d{f, g} + a {f, b} dg + b {a, g} df`. -/
theorem cotangent_bracket_smul_D (a b f g : A) :
    ⁅a • hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A f),
        b • hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A g)⁆ =
      (a * b) • hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A (B f g)) +
        (a * B f b) • hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A g) +
        (b * B a g) • hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A f) := by
  change
    ⁅hB.toCotangentLieRinehart (a • KaehlerDifferential.D 𝕜 A f),
        hB.toCotangentLieRinehart (b • KaehlerDifferential.D 𝕜 A g)⁆ = _
  rw [hB.lie_toCotangentLieRinehart, hB.koszulBracket_smul_D_smul_D, map_sub, map_add,
    map_smul, map_smul, map_smul, hB.skew a g, mul_neg, neg_smul, sub_eq_add_neg]

/-- Product formula `(a + α) * (b + η) = ab + a η + b α` in `A ⊕ Ω[A⁄𝕜]`. -/
@[simp, grind =]
theorem cotangentFManifold_mul_mk (a b : A) (α η : hB.CotangentLieRinehart) :
    (⟨a, α⟩ * ⟨b, η⟩ : FManifoldCarrier A hB.CotangentLieRinehart) =
      ⟨a * b, a • η + b • α⟩ :=
  rfl

/-- Product formula in direct-sum embedding notation `inl a + inr α` for `A ⊕ Ω[A⁄𝕜]`. -/
theorem cotangentFManifold_mul_inl_add_inr (a b : A) (α η : hB.CotangentLieRinehart) :
    (FManifoldCarrier.inlAlgHom 𝕜 A hB.CotangentLieRinehart a +
        FManifoldCarrier.inrLinearMap A hB.CotangentLieRinehart α) *
      (FManifoldCarrier.inlAlgHom 𝕜 A hB.CotangentLieRinehart b +
        FManifoldCarrier.inrLinearMap A hB.CotangentLieRinehart η) =
      FManifoldCarrier.inlAlgHom 𝕜 A hB.CotangentLieRinehart (a * b) +
        FManifoldCarrier.inrLinearMap A hB.CotangentLieRinehart (a • η + b • α) := by
  rw [← FManifoldCarrier.mk_eq_inl_add_inr, ← FManifoldCarrier.mk_eq_inl_add_inr,
    ← FManifoldCarrier.mk_eq_inl_add_inr]
  rfl

/-- Bracket formula `[a + α, b + η] = π♯(α)(b) - π♯(η)(a) + [α, η]_π` in `A ⊕ Ω[A⁄𝕜]`. -/
@[simp, grind =]
theorem cotangentFManifoldBracket_mk (a b : A) (α η : hB.CotangentLieRinehart) :
    cotangentFManifoldBracket hB ⟨a, α⟩ ⟨b, η⟩ =
      ⟨(cotangentStructure hB).anchor α b - (cotangentStructure hB).anchor η a, ⁅α, η⁆⟩ :=
  rfl

/-- Bracket formula in direct-sum embedding notation `inl a + inr α` for `A ⊕ Ω[A⁄𝕜]`. -/
theorem cotangentFManifoldBracket_inl_add_inr (a b : A) (α η : hB.CotangentLieRinehart) :
    cotangentFManifoldBracket hB
        (FManifoldCarrier.inlAlgHom 𝕜 A hB.CotangentLieRinehart a +
          FManifoldCarrier.inrLinearMap A hB.CotangentLieRinehart α)
        (FManifoldCarrier.inlAlgHom 𝕜 A hB.CotangentLieRinehart b +
          FManifoldCarrier.inrLinearMap A hB.CotangentLieRinehart η) =
      FManifoldCarrier.inlAlgHom 𝕜 A hB.CotangentLieRinehart
          ((cotangentStructure hB).anchor α b - (cotangentStructure hB).anchor η a) +
        FManifoldCarrier.inrLinearMap A hB.CotangentLieRinehart ⁅α, η⁆ := by
  rw [← FManifoldCarrier.mk_eq_inl_add_inr, ← FManifoldCarrier.mk_eq_inl_add_inr,
    ← FManifoldCarrier.mk_eq_inl_add_inr]
  rfl

/-- Leibnizator formula `P_{a + α}(b + η, c + γ) = π♯(η)(a) γ + π♯(γ)(a) η` in
`A ⊕ Ω[A⁄𝕜]`. -/
@[grind =]
theorem cotangentFManifold_leibnizator (a b c : A) (α η γ : hB.CotangentLieRinehart) :
    LinearMap.hertlingManinDefect (cotangentFManifoldBracket hB) ⟨a, α⟩ ⟨b, η⟩ ⟨c, γ⟩ =
      ⟨0, (cotangentStructure hB).anchor η a • γ + (cotangentStructure hB).anchor γ a • η⟩ :=
  leibnizator_formula (cotangentStructure hB) a b c α η γ

/-- Leibnizator formula on exact differentials:
`P_a(df, dg) = {f, a} dg + {g, a} df`. -/
@[grind =]
theorem cotangentFManifold_leibnizator_D (a f g : A) :
    LinearMap.hertlingManinDefect (cotangentFManifoldBracket hB)
        ⟨a, 0⟩
        ⟨0, hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A f)⟩
        ⟨0, hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A g)⟩ =
      ⟨0, hB.toCotangentLieRinehart
        (B f a • KaehlerDifferential.D 𝕜 A g + B g a • KaehlerDifferential.D 𝕜 A f)⟩ := by
  rw [cotangentFManifold_leibnizator, cotangentStructure_anchor_D, cotangentStructure_anchor_D,
    map_add, map_smul, map_smul]

/-- Characterization of when the cotangent $F$-manifold algebra `A ⊕ Ω[A⁄𝕜]` is Poisson. -/
theorem isPoissonBracket_cotangentFManifoldBracket_iff :
    (cotangentFManifoldBracket hB).IsPoissonBracket ↔
      ∀ (a : A) (α η : hB.CotangentLieRinehart),
        (cotangentStructure hB).anchor α a • η + (cotangentStructure hB).anchor η a • α = 0 :=
  isPoissonBracket_semidirectBracket_iff (cotangentStructure hB)

end CotangentPoisson

section CotangentTrace

/-- Trace recovery formula `{f, a} = (r + 1)⁻¹ • Tr(η ↦ P_a(df, η))` when `Ω[A⁄𝕜]` is a
finite projective `A`-module of constant stalk rank `r` over a characteristic-zero field `𝕜`. -/
theorem poissonBracket_eq_trace_leibnizator
    {𝕜 A : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    {B : A →ₗ[𝕜] A →ₗ[𝕜] A} (hB : B.IsPoissonBracket)
    [Module.Finite A hB.CotangentLieRinehart] [Module.Projective A hB.CotangentLieRinehart]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk hB.CotangentLieRinehart p = r)
    (f a : A) :
    B f a =
      ((r + 1 : 𝕜)⁻¹) •
        LinearMap.projectiveTrace A hB.CotangentLieRinehart
          (leibnizatorEnd (cotangentStructure hB) a
            (hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A f))) := by
  rw [← cotangentStructure_anchor_D hB f a]
  exact anchor_eq_trace_leibnizator hrank (cotangentStructure hB)
    (hB.toCotangentLieRinehart (KaehlerDifferential.D 𝕜 A f)) a

end CotangentTrace

/-! ### 4. The Symplectic Affine Plane -/

section SymplecticAffinePlane

/-- Coordinate `1`-form `dx` in the cotangent Lie--Rinehart module of `𝕜[x, y]`. -/
noncomputable def symplecticPlaneDx (𝕜 : Type*) [CommRing 𝕜] :
    (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart :=
  (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).toCotangentLieRinehart
    (KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inl ())))

/-- Definitional unfolding of `symplecticPlaneDx 𝕜`. -/
theorem symplecticPlaneDx_def (𝕜 : Type*) [CommRing 𝕜] :
    symplecticPlaneDx 𝕜 =
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).toCotangentLieRinehart
        (KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inl ()))) :=
  rfl

/-- Coordinate `1`-form `dy` in the cotangent Lie--Rinehart module of `𝕜[x, y]`. -/
noncomputable def symplecticPlaneDy (𝕜 : Type*) [CommRing 𝕜] :
    (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart :=
  (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).toCotangentLieRinehart
    (KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inr ())))

/-- Definitional unfolding of `symplecticPlaneDy 𝕜`. -/
theorem symplecticPlaneDy_def (𝕜 : Type*) [CommRing 𝕜] :
    symplecticPlaneDy 𝕜 =
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).toCotangentLieRinehart
        (KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inr ()))) :=
  rfl

/-- Canonical Darboux relation `{x, y} = 1` on `𝕜[x, y]`. -/
@[grind =]
theorem symplecticPlane_bracket_X_Y (𝕜 : Type*) [CommRing 𝕜] :
    MvPolynomial.darbouxBracket 𝕜 Unit
        (MvPolynomial.X (Sum.inl ())) (MvPolynomial.X (Sum.inr ())) = 1 :=
  MvPolynomial.darbouxBracket_X_inl_X_inr_self ()

/-- Anchor evaluation `ρ(dx)(a) = ∂_y a` on the symplectic affine plane. -/
@[simp, grind =]
theorem symplecticPlane_anchor_dx (𝕜 : Type*) [CommRing 𝕜]
    (a : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    (cotangentStructure (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)).anchor
        (symplecticPlaneDx 𝕜) a =
      MvPolynomial.pderiv (Sum.inr ()) a := by
  rw [symplecticPlaneDx_def, cotangentStructure_anchor_D, MvPolynomial.darbouxBracket_X_inl_left]

/-- Anchor evaluation `ρ(dy)(a) = -∂_x a` on the symplectic affine plane. -/
@[simp, grind =]
theorem symplecticPlane_anchor_dy (𝕜 : Type*) [CommRing 𝕜]
    (a : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    (cotangentStructure (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)).anchor
        (symplecticPlaneDy 𝕜) a =
      -MvPolynomial.pderiv (Sum.inl ()) a := by
  rw [symplecticPlaneDy_def, cotangentStructure_anchor_D, MvPolynomial.darbouxBracket_X_inr_left]

/-- Koszul bracket `[dx, dy]_π = d{x, y} = 0` on the symplectic affine plane. -/
@[simp, grind =]
theorem symplecticPlane_bracket_dx_dy (𝕜 : Type*) [CommRing 𝕜] :
    ⁅symplecticPlaneDx 𝕜, symplecticPlaneDy 𝕜⁆ = 0 := by
  rw [symplecticPlaneDx_def, symplecticPlaneDy_def, cotangent_bracket_D_D,
    symplecticPlane_bracket_X_Y, Derivation.map_one_eq_zero, map_zero]

/-- Generator bracket `[dx, a] = ∂_y a` in the cotangent $F$-manifold algebra of `𝕜[x, y]`. -/
@[grind =]
theorem symplecticPlane_F_bracket_dx_base (𝕜 : Type*) [CommRing 𝕜]
    (a : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    cotangentFManifoldBracket (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)
        ⟨0, symplecticPlaneDx 𝕜⟩ ⟨a, 0⟩ =
      ⟨MvPolynomial.pderiv (Sum.inr ()) a, 0⟩ := by
  simp

/-- Generator bracket `[dy, a] = -∂_x a` in the cotangent $F$-manifold algebra of `𝕜[x, y]`. -/
@[grind =]
theorem symplecticPlane_F_bracket_dy_base (𝕜 : Type*) [CommRing 𝕜]
    (a : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    cotangentFManifoldBracket (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)
        ⟨0, symplecticPlaneDy 𝕜⟩ ⟨a, 0⟩ =
      ⟨-MvPolynomial.pderiv (Sum.inl ()) a, 0⟩ := by
  simp

/-- Generator bracket `[dx, dy] = 0` in the cotangent $F$-manifold algebra of `𝕜[x, y]`. -/
@[grind =]
theorem symplecticPlane_F_bracket_dx_dy (𝕜 : Type*) [CommRing 𝕜] :
    cotangentFManifoldBracket (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)
        ⟨0, symplecticPlaneDx 𝕜⟩ ⟨0, symplecticPlaneDy 𝕜⟩ = 0 := by
  refine FManifoldCarrier.ext ?_ ?_ <;> simp

private lemma koszulBracket_darboux_oneForms (𝕜 : Type*) [CommRing 𝕜]
    (f g h k : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).koszulBracket
        (f • KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inl ())) +
          g • KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inr ())))
        (h • KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inl ())) +
          k • KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜)
            (MvPolynomial.X (Sum.inr ()))) =
      (f * MvPolynomial.pderiv (Sum.inr ()) h - h * MvPolynomial.pderiv (Sum.inr ()) f -
          g * MvPolynomial.pderiv (Sum.inl ()) h + k * MvPolynomial.pderiv (Sum.inl ()) f) •
        KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inl ())) +
      (f * MvPolynomial.pderiv (Sum.inr ()) k - h * MvPolynomial.pderiv (Sum.inr ()) g -
          g * MvPolynomial.pderiv (Sum.inl ()) k + k * MvPolynomial.pderiv (Sum.inl ()) g) •
        KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inr ())) := by
  set hDarb := MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit
  set dx₀ := KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inl ()))
  set dy₀ := KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inr ()))
  have hxx : hDarb.koszulBracket (f • dx₀) (h • dx₀) =
      (f * MvPolynomial.pderiv (Sum.inr ()) h - h * MvPolynomial.pderiv (Sum.inr ()) f) • dx₀ := by
    rw [hDarb.koszulBracket_smul_D_smul_D, MvPolynomial.darbouxBracket_X_inl_X_inl, map_zero,
      smul_zero, zero_add, MvPolynomial.darbouxBracket_X_inl_left,
      MvPolynomial.darbouxBracket_X_inl_left, ← sub_smul]
  have hxy : hDarb.koszulBracket (f • dx₀) (k • dy₀) =
      (k * MvPolynomial.pderiv (Sum.inl ()) f) • dx₀ +
        (f * MvPolynomial.pderiv (Sum.inr ()) k) • dy₀ := by
    rw [hDarb.koszulBracket_smul_D_smul_D, MvPolynomial.darbouxBracket_X_inl_X_inr_self,
      Derivation.map_one_eq_zero, smul_zero, zero_add, MvPolynomial.darbouxBracket_X_inl_left,
      MvPolynomial.darbouxBracket_X_inr_left, mul_neg, neg_smul, sub_neg_eq_add, add_comm]
  have hyx : hDarb.koszulBracket (g • dy₀) (h • dx₀) =
      -(g * MvPolynomial.pderiv (Sum.inl ()) h) • dx₀ -
        (h * MvPolynomial.pderiv (Sum.inr ()) g) • dy₀ := by
    rw [hDarb.koszulBracket_smul_D_smul_D, MvPolynomial.darbouxBracket_X_inr_X_inl_self,
      map_neg, Derivation.map_one_eq_zero, neg_zero, smul_zero, zero_add,
      MvPolynomial.darbouxBracket_X_inr_left, MvPolynomial.darbouxBracket_X_inl_left,
      mul_neg, neg_smul, sub_eq_add_neg, add_comm]
  have hyy : hDarb.koszulBracket (g • dy₀) (k • dy₀) =
      (-g * MvPolynomial.pderiv (Sum.inl ()) k + k * MvPolynomial.pderiv (Sum.inl ()) g) • dy₀ := by
    rw [hDarb.koszulBracket_smul_D_smul_D, MvPolynomial.darbouxBracket_X_inr_X_inr, map_zero,
      smul_zero, zero_add, MvPolynomial.darbouxBracket_X_inr_left,
      MvPolynomial.darbouxBracket_X_inr_left, mul_neg, mul_neg, ← neg_mul, neg_smul,
      sub_neg_eq_add, ← add_smul]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hxx, hxy, hyx, hyy]
  rw [sub_eq_add_neg (-(g * MvPolynomial.pderiv (Sum.inl ()) h) • dx₀)
      ((h * MvPolynomial.pderiv (Sum.inr ()) g) • dy₀),
    ← add_assoc (_ • dx₀) (_ • dx₀) (-((h * MvPolynomial.pderiv (Sum.inr ()) g) • dy₀)),
    add_assoc ((k * MvPolynomial.pderiv (Sum.inl ()) f) • dx₀)
      ((f * MvPolynomial.pderiv (Sum.inr ()) k) • dy₀) (_ • dy₀),
    add_add_add_comm,
    add_left_comm (-((h * MvPolynomial.pderiv (Sum.inr ()) g) • dy₀)),
    ← add_assoc ((f * MvPolynomial.pderiv (Sum.inr ()) k) • dy₀)
      (-((h * MvPolynomial.pderiv (Sum.inr ()) g) • dy₀)) (_ • dy₀)]
  congr 1
  · rw [neg_smul, ← sub_eq_add_neg, ← sub_smul, ← add_smul]
  · rw [← sub_eq_add_neg, ← sub_smul, ← add_smul, ← add_assoc, neg_mul, ← sub_eq_add_neg]

/-- General `1`-form Koszul bracket on the symplectic affine plane:
`[f dx + g dy, h dx + k dy]_π = (f ∂_y h - h ∂_y f - g ∂_x h + k ∂_x f) dx +
(f ∂_y k - h ∂_y g - g ∂_x k + k ∂_x g) dy`. -/
theorem symplecticPlane_bracket_oneForms (𝕜 : Type*) [CommRing 𝕜]
    (f g h k : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    ⁅f • symplecticPlaneDx 𝕜 + g • symplecticPlaneDy 𝕜,
        h • symplecticPlaneDx 𝕜 + k • symplecticPlaneDy 𝕜⁆ =
      (f * MvPolynomial.pderiv (Sum.inr ()) h - h * MvPolynomial.pderiv (Sum.inr ()) f -
          g * MvPolynomial.pderiv (Sum.inl ()) h + k * MvPolynomial.pderiv (Sum.inl ()) f) •
        symplecticPlaneDx 𝕜 +
      (f * MvPolynomial.pderiv (Sum.inr ()) k - h * MvPolynomial.pderiv (Sum.inr ()) g -
          g * MvPolynomial.pderiv (Sum.inl ()) k + k * MvPolynomial.pderiv (Sum.inl ()) g) •
        symplecticPlaneDy 𝕜 := by
  set hDarb := MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit
  set dx₀ := KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inl ()))
  set dy₀ := KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) (MvPolynomial.X (Sum.inr ()))
  have h1 : f • symplecticPlaneDx 𝕜 + g • symplecticPlaneDy 𝕜 =
      hDarb.toCotangentLieRinehart (f • dx₀ + g • dy₀) := by
    rw [symplecticPlaneDx_def, symplecticPlaneDy_def, map_add, map_smul, map_smul]
  have h2 : h • symplecticPlaneDx 𝕜 + k • symplecticPlaneDy 𝕜 =
      hDarb.toCotangentLieRinehart (h • dx₀ + k • dy₀) := by
    rw [symplecticPlaneDx_def, symplecticPlaneDy_def, map_add, map_smul, map_smul]
  rw [h1, h2, hDarb.lie_toCotangentLieRinehart, koszulBracket_darboux_oneForms,
    map_add, map_smul, map_smul, ← symplecticPlaneDx_def, ← symplecticPlaneDy_def]

/-- Full $F$-manifold bracket on `A ⊕ A dx ⊕ A dy` for the symplectic affine plane:
`[a + f dx + g dy, b + h dx + k dy] =
(f ∂_y b - g ∂_x b - h ∂_y a + k ∂_x a) + [f dx + g dy, h dx + k dy]_π`. -/
theorem symplecticPlane_F_bracket (𝕜 : Type*) [CommRing 𝕜]
    (a b f g h k : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    cotangentFManifoldBracket (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)
        ⟨a, f • symplecticPlaneDx 𝕜 + g • symplecticPlaneDy 𝕜⟩
        ⟨b, h • symplecticPlaneDx 𝕜 + k • symplecticPlaneDy 𝕜⟩ =
      ⟨f * MvPolynomial.pderiv (Sum.inr ()) b - g * MvPolynomial.pderiv (Sum.inl ()) b -
          h * MvPolynomial.pderiv (Sum.inr ()) a + k * MvPolynomial.pderiv (Sum.inl ()) a,
        (f * MvPolynomial.pderiv (Sum.inr ()) h - h * MvPolynomial.pderiv (Sum.inr ()) f -
            g * MvPolynomial.pderiv (Sum.inl ()) h + k * MvPolynomial.pderiv (Sum.inl ()) f) •
          symplecticPlaneDx 𝕜 +
        (f * MvPolynomial.pderiv (Sum.inr ()) k - h * MvPolynomial.pderiv (Sum.inr ()) g -
            g * MvPolynomial.pderiv (Sum.inl ()) k + k * MvPolynomial.pderiv (Sum.inl ()) g) •
          symplecticPlaneDy 𝕜⟩ := by
  rw [cotangentFManifoldBracket_mk, symplecticPlane_bracket_oneForms]
  congr 1
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, symplecticPlane_anchor_dx, symplecticPlane_anchor_dy]
  ring

/-- Leibnizator on coordinate `1`-forms in the symplectic affine plane:
`P_a(dx, dy) = (∂_y a) dy - (∂_x a) dx`. -/
@[grind =]
theorem symplecticPlane_leibnizator_dx_dy (𝕜 : Type*) [CommRing 𝕜]
    (a : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    LinearMap.hertlingManinDefect
        (cotangentFManifoldBracket (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit))
        ⟨a, 0⟩ ⟨0, symplecticPlaneDx 𝕜⟩ ⟨0, symplecticPlaneDy 𝕜⟩ =
      ⟨0, MvPolynomial.pderiv (Sum.inr ()) a • symplecticPlaneDy 𝕜 -
        MvPolynomial.pderiv (Sum.inl ()) a • symplecticPlaneDx 𝕜⟩ := by
  rw [cotangentFManifold_leibnizator, symplecticPlane_anchor_dx, symplecticPlane_anchor_dy,
    neg_smul, sub_eq_add_neg]

/-- Evaluation at `a = x` gives `P_x(dx, dy) = -dx`. -/
theorem symplecticPlane_leibnizator_X_dx_dy (𝕜 : Type*) [CommRing 𝕜] :
    LinearMap.hertlingManinDefect
        (cotangentFManifoldBracket (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit))
        ⟨MvPolynomial.X (Sum.inl ()), 0⟩ ⟨0, symplecticPlaneDx 𝕜⟩ ⟨0, symplecticPlaneDy 𝕜⟩ =
      ⟨0, -symplecticPlaneDx 𝕜⟩ := by
  rw [symplecticPlane_leibnizator_dx_dy, MvPolynomial.pderiv_X_of_ne (by simp),
    MvPolynomial.pderiv_X_self, zero_smul, one_smul, zero_sub]

/-- Over any nontrivial commutative ring `𝕜`, `P_x(dx, dy) = -dx ≠ 0`. -/
theorem symplecticPlane_leibnizator_X_dx_dy_ne_zero (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] :
    LinearMap.hertlingManinDefect
        (cotangentFManifoldBracket (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit))
        ⟨MvPolynomial.X (Sum.inl ()), 0⟩ ⟨0, symplecticPlaneDx 𝕜⟩ ⟨0, symplecticPlaneDy 𝕜⟩ ≠ 0 := by
  rw [symplecticPlane_leibnizator_X_dx_dy]
  intro h0
  have hdx : symplecticPlaneDx 𝕜 = 0 := neg_eq_zero.mp (congrArg FManifoldCarrier.snd h0)
  have hzero :
      (0 : (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart).ofCotangent =
        0 :=
    rfl
  have hcoord := congrArg
    (fun z ↦ (KaehlerDifferential.mvPolynomialBasis 𝕜 (Unit ⊕ Unit)).repr z.ofCotangent
      (Sum.inl ())) hdx
  rw [symplecticPlaneDx_def, LinearMap.IsPoissonBracket.toCotangentLieRinehart_apply,
    KaehlerDifferential.mvPolynomialBasis_repr_D_X, hzero, map_zero] at hcoord
  simp at hcoord

/-- Over any nontrivial commutative ring `𝕜`, the cotangent $F$-manifold algebra of the
symplectic affine plane is not a Poisson algebra. -/
theorem not_isPoissonBracket_symplecticPlane (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] :
    ¬ (cotangentFManifoldBracket
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)).IsPoissonBracket :=
  fun hP ↦ symplecticPlane_leibnizator_X_dx_dy_ne_zero 𝕜
    (hP.hertlingManinDefect_eq_zero
      ⟨MvPolynomial.X (Sum.inl ()), 0⟩ ⟨0, symplecticPlaneDx 𝕜⟩ ⟨0, symplecticPlaneDy 𝕜⟩)

/-- Free `𝕜[x, y]`-module basis `{dx, dy}` of the cotangent Lie--Rinehart module
`hDarb.CotangentLieRinehart`. -/
noncomputable def symplecticPlaneCotangentBasis (𝕜 : Type*) [CommRing 𝕜] :
    Module.Basis (Unit ⊕ Unit) (MvPolynomial (Unit ⊕ Unit) 𝕜)
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart :=
  (KaehlerDifferential.mvPolynomialBasis 𝕜 (Unit ⊕ Unit)).map
    (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).toCotangentLieRinehart

/-- Evaluation of `symplecticPlaneCotangentBasis 𝕜` on `Sum.inl ()` is `dx`. -/
@[simp, grind =]
theorem symplecticPlaneCotangentBasis_inl (𝕜 : Type*) [CommRing 𝕜] :
    symplecticPlaneCotangentBasis 𝕜 (Sum.inl ()) = symplecticPlaneDx 𝕜 := by
  simp [symplecticPlaneCotangentBasis, symplecticPlaneDx_def]

/-- Evaluation of `symplecticPlaneCotangentBasis 𝕜` on `Sum.inr ()` is `dy`. -/
@[simp, grind =]
theorem symplecticPlaneCotangentBasis_inr (𝕜 : Type*) [CommRing 𝕜] :
    symplecticPlaneCotangentBasis 𝕜 (Sum.inr ()) = symplecticPlaneDy 𝕜 := by
  simp [symplecticPlaneCotangentBasis, symplecticPlaneDy_def]

/-- The cotangent Lie--Rinehart module of the symplectic affine plane is finitely generated. -/
instance symplecticPlane_finite (𝕜 : Type*) [CommRing 𝕜] :
    Module.Finite (MvPolynomial (Unit ⊕ Unit) 𝕜)
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart :=
  Module.Finite.of_basis (symplecticPlaneCotangentBasis 𝕜)

/-- The cotangent Lie--Rinehart module of the symplectic affine plane is projective. -/
instance symplecticPlane_projective (𝕜 : Type*) [CommRing 𝕜] :
    Module.Projective (MvPolynomial (Unit ⊕ Unit) 𝕜)
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart :=
  Module.Projective.of_basis (symplecticPlaneCotangentBasis 𝕜)

/-- Over any nontrivial commutative ring `𝕜`, the cotangent Lie--Rinehart module of the
symplectic affine plane has constant stalk rank `2`. -/
theorem symplecticPlane_rankAtStalk (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜]
    (p : PrimeSpectrum (MvPolynomial (Unit ⊕ Unit) 𝕜)) :
    Module.rankAtStalk
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart p = 2 := by
  have : Module.Free (MvPolynomial (Unit ⊕ Unit) 𝕜)
      (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart :=
    Module.Free.of_basis (symplecticPlaneCotangentBasis 𝕜)
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    Module.finrank_eq_card_basis (symplecticPlaneCotangentBasis 𝕜)]
  decide

/-- Trace recovery on the symplectic affine plane over a characteristic-zero field `𝕜`:
`{f, a} = (1 / 3) • Tr(η ↦ P_a(df, η))`. -/
theorem symplecticPlane_poissonBracket_eq_trace (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (f a : MvPolynomial (Unit ⊕ Unit) 𝕜) :
    MvPolynomial.darbouxBracket 𝕜 Unit f a =
      ((3 : 𝕜)⁻¹) •
        LinearMap.projectiveTrace (MvPolynomial (Unit ⊕ Unit) 𝕜)
          (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).CotangentLieRinehart
          (leibnizatorEnd
            (cotangentStructure (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)) a
            ((MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit).toCotangentLieRinehart
              (KaehlerDifferential.D 𝕜 (MvPolynomial (Unit ⊕ Unit) 𝕜) f))) := by
  rw [poissonBracket_eq_trace_leibnizator
    (MvPolynomial.isPoissonBracket_darbouxBracket 𝕜 Unit)
    (symplecticPlane_rankAtStalk 𝕜) f a]
  norm_num

end SymplecticAffinePlane

end Papers.arxiv_2608_12802
