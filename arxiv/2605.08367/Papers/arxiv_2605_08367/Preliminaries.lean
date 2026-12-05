module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Preliminaries on Spacelike and Marginally Trapped Surfaces in Minkowski 4-Space

This module formalizes the foundational surface-theoretic definitions and formulas of Section 2
(lines 121–152 and 210) of Miroslav Maksimović and Velichka Milousheva,
*"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), under standard Lean axioms on top of
`PaperLib.Geometry.PseudoRiemannian.MovingFrame`:

1. Minkowski 4-space $\mathbb{R}^4_1$ (`Minkowski31`) of signature $(3, 1)$ with inner product
   $g_0 = dx_1^2 + dx_2^2 + dx_3^2 - dx_4^2$ (`minkowski31Sign`, `minkowski31Bilin`,
   `minkowski31Inner`), nondegeneracy, and rigid motions (`IsMinkowski31LinearIsometry`,
   `RelatedByMinkowski31MotionOn`).
2. Coordinate partial derivative operators `partialU` and `partialV` on $\mathbb{R} \times
   \mathbb{R}$ with Fréchet derivative bridges, smoothness preservation on open domains,
   Leibniz/quotient/chain rules, and Schwarz symmetry (`partialU_partialV_eq_partialV_partialU`).
3. Spacelike immersed surfaces (`IsSpacelikeSurfaceOn`), first fundamental form coefficients
   (`firstFundE`, `firstFundF`, `firstFundG`, `firstFundDisc`), orthogonal splitting
   $\mathbb{R}^4_1 = T_p M^2 \oplus N_p M^2$ with signature $(2, 0)$ on $T_p M^2$ and $(1, 1)$ on
   $N_p M^2$, Gauss and Weingarten formulas (`gauss_formula`, `weingarten_formula`), mean curvature
   vector field (`meanCurvatureVec`), minimal surfaces (`IsMinimalSurfaceOn`), and marginally
   trapped surfaces (`IsMarginallyTrappedOn`).

The principal moving frame, curvature invariants, and compatibility partial differential equations
of Section 2 (lines 153–210) are formalized in `Papers.arxiv_2605_08367.PrincipalFrame`.

## Main declarations

- `Papers.arxiv_2605_08367.Minkowski31`, `Papers.arxiv_2605_08367.minkowski31Inner`,
  `Papers.arxiv_2605_08367.IsMinkowski31LinearIsometry`,
  `Papers.arxiv_2605_08367.RelatedByMinkowski31MotionOn`
- `Papers.arxiv_2605_08367.partialU`, `Papers.arxiv_2605_08367.partialV`,
  `Papers.arxiv_2605_08367.partialU_partialV_eq_partialV_partialU`
- `Papers.arxiv_2605_08367.IsSpacelikeSurfaceOn`, `Papers.arxiv_2605_08367.tangentSubspace`,
  `Papers.arxiv_2605_08367.normalSubspace`, `Papers.arxiv_2605_08367.secondFundForm`,
  `Papers.arxiv_2605_08367.shapeOpAt`, `Papers.arxiv_2605_08367.gauss_formula`,
  `Papers.arxiv_2605_08367.weingarten_formula`, `Papers.arxiv_2605_08367.meanCurvatureVec`,
  `Papers.arxiv_2605_08367.IsMinimalSurfaceOn`,
  `Papers.arxiv_2605_08367.IsMarginallyTrappedOn`

## Source correspondence

- `canpmts.tex`, Section 2 (lines 121–152, 210):
  - Minkowski metric $g_0$ and motions (lines 123–127, 210): `Minkowski31`, `minkowski31Inner`,
    `IsMinkowski31LinearIsometry`, `RelatedByMinkowski31MotionOn`
  - Spacelike splitting $\mathbb{R}^4_1 = T_p M^2 \oplus N_p M^2$, Gauss–Weingarten formulas, and
    minimal / marginally trapped surfaces (lines 128–152): `IsSpacelikeSurfaceOn`,
    `IsSpacelikeSurfaceOn.isCompl_tangentSubspace_normalSubspace`,
    `IsSpacelikeSurfaceOn.exists_orthonormal_normalSubspace`, `gauss_formula`,
    `weingarten_formula`, `meanCurvatureVec`, `IsMinimalSurfaceOn`, `IsMarginallyTrappedOn`

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2605_08367

section Minkowski31

/-- Four-dimensional Minkowski space $\mathbb{R}^4_1$ modeled on `Fin 4 → ℝ`. -/
abbrev Minkowski31 : Type := Fin 4 → ℝ
/-- Causal sign vector `![1, 1, 1, -1]` of Minkowski 4-space $\mathbb{R}^4_1$. -/
def minkowski31Sign : Fin 4 → ℝ := PseudoEuclidean.pseudoEuclideanSign 4 1
/-- Definitional unfolding of `minkowski31Sign`. -/
theorem minkowski31Sign_def : minkowski31Sign = PseudoEuclidean.pseudoEuclideanSign 4 1 := rfl
@[simp, grind =] theorem minkowski31Sign_zero : minkowski31Sign 0 = 1 := by simp [minkowski31Sign]
@[simp, grind =] theorem minkowski31Sign_one : minkowski31Sign 1 = 1 := by simp [minkowski31Sign]
@[simp, grind =] theorem minkowski31Sign_two : minkowski31Sign 2 = 1 := by simp [minkowski31Sign]
@[simp, grind =] theorem minkowski31Sign_three : minkowski31Sign 3 = -1 := by simp [minkowski31Sign]
/-- The signature `(3, 1)` weight vector `minkowski31Sign` is a causal sign vector. -/
theorem isCausalSignVec_minkowski31Sign : PseudoEuclidean.IsCausalSignVec minkowski31Sign :=
  PseudoEuclidean.isCausalSignVec_pseudoEuclideanSign 4 1
/-- Canonical symmetric bilinear form of signature `(3, 1)` on `Minkowski31`. -/
def minkowski31Bilin : LinearMap.BilinForm ℝ Minkowski31 :=
  PseudoEuclidean.signedBilinForm minkowski31Sign
/-- Definitional unfolding of `minkowski31Bilin`. -/
theorem minkowski31Bilin_def :
    minkowski31Bilin = PseudoEuclidean.signedBilinForm minkowski31Sign := rfl
/-- Indefinite Lorentzian inner product `u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3`. -/
def minkowski31Inner (u v : Minkowski31) : ℝ := PseudoEuclidean.signedInner minkowski31Sign u v
/-- Definitional unfolding of `minkowski31Inner`. -/
theorem minkowski31Inner_def (u v : Minkowski31) :
    minkowski31Inner u v = PseudoEuclidean.signedInner minkowski31Sign u v := rfl
@[simp, grind =] theorem minkowski31Inner_apply (u v : Minkowski31) :
    minkowski31Inner u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 := by
  rw [minkowski31Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_four]
  simp only [minkowski31Sign_zero, minkowski31Sign_one, minkowski31Sign_two, minkowski31Sign_three]
  ring
/-- Symmetry of `minkowski31Inner`. -/
theorem minkowski31Inner_comm (u v : Minkowski31) : minkowski31Inner u v = minkowski31Inner v u :=
  PseudoEuclidean.signedInner_comm minkowski31Sign u v
/-- Left zero vanishing of `minkowski31Inner`. -/
theorem minkowski31Inner_zero_left (v : Minkowski31) : minkowski31Inner 0 v = 0 :=
  PseudoEuclidean.signedInner_zero_left minkowski31Sign v
/-- Right zero vanishing of `minkowski31Inner`. -/
theorem minkowski31Inner_zero_right (u : Minkowski31) : minkowski31Inner u 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right minkowski31Sign u
/-- Left additivity of `minkowski31Inner`. -/
theorem minkowski31Inner_add_left (u₁ u₂ v : Minkowski31) :
    minkowski31Inner (u₁ + u₂) v = minkowski31Inner u₁ v + minkowski31Inner u₂ v :=
  PseudoEuclidean.signedInner_add_left minkowski31Sign u₁ u₂ v
/-- Right additivity of `minkowski31Inner`. -/
theorem minkowski31Inner_add_right (u v₁ v₂ : Minkowski31) :
    minkowski31Inner u (v₁ + v₂) = minkowski31Inner u v₁ + minkowski31Inner u v₂ :=
  PseudoEuclidean.signedInner_add_right minkowski31Sign u v₁ v₂
/-- Left subtractivity of `minkowski31Inner`. -/
theorem minkowski31Inner_sub_left (u₁ u₂ v : Minkowski31) :
    minkowski31Inner (u₁ - u₂) v = minkowski31Inner u₁ v - minkowski31Inner u₂ v :=
  PseudoEuclidean.signedInner_sub_left minkowski31Sign u₁ u₂ v
/-- Right subtractivity of `minkowski31Inner`. -/
theorem minkowski31Inner_sub_right (u v₁ v₂ : Minkowski31) :
    minkowski31Inner u (v₁ - v₂) = minkowski31Inner u v₁ - minkowski31Inner u v₂ :=
  PseudoEuclidean.signedInner_sub_right minkowski31Sign u v₁ v₂
/-- Left negation compatibility of `minkowski31Inner`. -/
theorem minkowski31Inner_neg_left (u v : Minkowski31) :
    minkowski31Inner (-u) v = -minkowski31Inner u v :=
  PseudoEuclidean.signedInner_neg_left minkowski31Sign u v
/-- Right negation compatibility of `minkowski31Inner`. -/
theorem minkowski31Inner_neg_right (u v : Minkowski31) :
    minkowski31Inner u (-v) = -minkowski31Inner u v :=
  PseudoEuclidean.signedInner_neg_right minkowski31Sign u v
/-- Left scalar homogeneity of `minkowski31Inner`. -/
theorem minkowski31Inner_smul_left (c : ℝ) (u v : Minkowski31) :
    minkowski31Inner (c • u) v = c * minkowski31Inner u v :=
  PseudoEuclidean.signedInner_smul_left minkowski31Sign c u v
/-- Right scalar homogeneity of `minkowski31Inner`. -/
theorem minkowski31Inner_smul_right (c : ℝ) (u v : Minkowski31) :
    minkowski31Inner u (c • v) = c * minkowski31Inner u v :=
  PseudoEuclidean.signedInner_smul_right minkowski31Sign c u v
/-- Left nondegeneracy of `minkowski31Inner`. -/
theorem eq_zero_of_forall_minkowski31Inner {u : Minkowski31}
    (hu : ∀ v : Minkowski31, minkowski31Inner u v = 0) : u = 0 :=
  PseudoEuclidean.eq_zero_of_forall_signedInner isCausalSignVec_minkowski31Sign hu
/-- Nondegeneracy characterization `(∀ v, minkowski31Inner u v = 0) ↔ u = 0`. -/
theorem minkowski31Inner_eq_zero_forall_iff (u : Minkowski31) :
    (∀ v : Minkowski31, minkowski31Inner u v = 0) ↔ u = 0 :=
  PseudoEuclidean.signedInner_eq_zero_forall_iff isCausalSignVec_minkowski31Sign u
/-- A linear equivalence `L : Minkowski31 ≃ₗ[ℝ] Minkowski31` preserving `minkowski31Inner`. -/
def IsMinkowski31LinearIsometry (L : Minkowski31 ≃ₗ[ℝ] Minkowski31) : Prop :=
  ∀ u v : Minkowski31, minkowski31Inner (L u) (L v) = minkowski31Inner u v
/-- Definitional unfolding of `IsMinkowski31LinearIsometry`. -/
theorem isMinkowski31LinearIsometry_def (L : Minkowski31 ≃ₗ[ℝ] Minkowski31) :
    IsMinkowski31LinearIsometry L =
      (∀ u v : Minkowski31, minkowski31Inner (L u) (L v) = minkowski31Inner u v) := rfl
@[simp, grind =] theorem isMinkowski31LinearIsometry_iff {L : Minkowski31 ≃ₗ[ℝ] Minkowski31} :
    IsMinkowski31LinearIsometry L ↔
      ∀ u v : Minkowski31, minkowski31Inner (L u) (L v) = minkowski31Inner u v := Iff.rfl
/-- Identity Lorentzian linear isometry of `Minkowski31`. -/
theorem IsMinkowski31LinearIsometry.refl :
    IsMinkowski31LinearIsometry (LinearEquiv.refl ℝ Minkowski31) := fun _ _ ↦ rfl
/-- Inverse of a Lorentzian linear isometry. -/
theorem IsMinkowski31LinearIsometry.symm {L : Minkowski31 ≃ₗ[ℝ] Minkowski31}
    (hL : IsMinkowski31LinearIsometry L) : IsMinkowski31LinearIsometry L.symm :=
  fun u v ↦ by simpa using (hL (L.symm u) (L.symm v)).symm
/-- Composition of Lorentzian linear isometries. -/
theorem IsMinkowski31LinearIsometry.trans {L₁ L₂ : Minkowski31 ≃ₗ[ℝ] Minkowski31}
    (hL₁ : IsMinkowski31LinearIsometry L₁) (hL₂ : IsMinkowski31LinearIsometry L₂) :
    IsMinkowski31LinearIsometry (L₁.trans L₂) :=
  fun u v ↦ (hL₂ (L₁ u) (L₁ v)).trans (hL₁ u v)
/-- Congruence of parametrized surfaces on `D` by a rigid motion of $\mathbb{R}^4_1$. -/
def RelatedByMinkowski31MotionOn (z₁ z₂ : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) : Prop :=
  ∃ (L : Minkowski31 ≃ₗ[ℝ] Minkowski31) (a : Minkowski31),
    IsMinkowski31LinearIsometry L ∧ ∀ p ∈ D, z₂ p = L (z₁ p) + a
/-- Definitional unfolding of `RelatedByMinkowski31MotionOn`. -/
theorem relatedByMinkowski31MotionOn_def (z₁ z₂ : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    RelatedByMinkowski31MotionOn z₁ z₂ D =
      (∃ (L : Minkowski31 ≃ₗ[ℝ] Minkowski31) (a : Minkowski31),
        IsMinkowski31LinearIsometry L ∧ ∀ p ∈ D, z₂ p = L (z₁ p) + a) := rfl
@[simp, grind =] theorem relatedByMinkowski31MotionOn_iff
    {z₁ z₂ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} :
    RelatedByMinkowski31MotionOn z₁ z₂ D ↔
      ∃ (L : Minkowski31 ≃ₗ[ℝ] Minkowski31) (a : Minkowski31),
        IsMinkowski31LinearIsometry L ∧ ∀ p ∈ D, z₂ p = L (z₁ p) + a := Iff.rfl
/-- Reflexivity of `RelatedByMinkowski31MotionOn`. -/
theorem RelatedByMinkowski31MotionOn.refl (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    RelatedByMinkowski31MotionOn z z D :=
  ⟨LinearEquiv.refl ℝ Minkowski31, 0, IsMinkowski31LinearIsometry.refl, fun _ _ ↦ by simp⟩
/-- Symmetry of `RelatedByMinkowski31MotionOn`. -/
theorem RelatedByMinkowski31MotionOn.symm {z₁ z₂ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (h : RelatedByMinkowski31MotionOn z₁ z₂ D) : RelatedByMinkowski31MotionOn z₂ z₁ D := by
  rcases h with ⟨L, a, hL, hz⟩
  refine ⟨L.symm, -L.symm a, hL.symm, fun p hp ↦ ?_⟩
  have h1 := congr_arg L.symm (hz p hp)
  rw [map_add, LinearEquiv.symm_apply_apply] at h1
  exact eq_add_neg_of_add_eq h1.symm
/-- Transitivity of `RelatedByMinkowski31MotionOn`. -/
theorem RelatedByMinkowski31MotionOn.trans {z₁ z₂ z₃ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (h₁₂ : RelatedByMinkowski31MotionOn z₁ z₂ D) (h₂₃ : RelatedByMinkowski31MotionOn z₂ z₃ D) :
    RelatedByMinkowski31MotionOn z₁ z₃ D := by
  rcases h₁₂ with ⟨L₁, a₁, hL₁, hz₁⟩
  rcases h₂₃ with ⟨L₂, a₂, hL₂, hz₂⟩
  refine ⟨L₁.trans L₂, L₂ a₁ + a₂, hL₁.trans hL₂, fun p hp ↦ ?_⟩
  rw [hz₂ p hp, hz₁ p hp, map_add, LinearEquiv.trans_apply, add_assoc]
/-- Monotonicity of `RelatedByMinkowski31MotionOn` under domain restriction. -/
theorem RelatedByMinkowski31MotionOn.mono {z₁ z₂ : ℝ × ℝ → Minkowski31} {D D' : Set (ℝ × ℝ)}
    (h : RelatedByMinkowski31MotionOn z₁ z₂ D) (hsub : D' ⊆ D) :
    RelatedByMinkowski31MotionOn z₁ z₂ D' :=
  let ⟨L, a, hL, hz⟩ := h; ⟨L, a, hL, fun p hp ↦ hz p (hsub hp)⟩

end Minkowski31

section PartialDerivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial derivative with respect to the first parameter `u` on `ℝ × ℝ`. -/
noncomputable def partialU (f : ℝ × ℝ → F) (p : ℝ × ℝ) : F := deriv (fun u ↦ f (u, p.2)) p.1
/-- Partial derivative with respect to the second parameter `v` on `ℝ × ℝ`. -/
noncomputable def partialV (f : ℝ × ℝ → F) (p : ℝ × ℝ) : F := deriv (fun v ↦ f (p.1, v)) p.2
/-- Definitional unfolding of `partialU`. -/
theorem partialU_def (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    partialU f p = deriv (fun u ↦ f (u, p.2)) p.1 := rfl
/-- Definitional unfolding of `partialV`. -/
theorem partialV_def (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    partialV f p = deriv (fun v ↦ f (p.1, v)) p.2 := rfl
/-- Evaluation of `partialU` from a 1D `HasDerivAt` along the horizontal slice. -/
theorem HasDerivAt.partialU_eq {f : ℝ × ℝ → F} {p : ℝ × ℝ} {v : F}
    (h : HasDerivAt (fun u ↦ f (u, p.2)) v p.1) : partialU f p = v := h.deriv
/-- Evaluation of `partialV` from a 1D `HasDerivAt` along the vertical slice. -/
theorem HasDerivAt.partialV_eq {f : ℝ × ℝ → F} {p : ℝ × ℝ} {v : F}
    (h : HasDerivAt (fun v ↦ f (p.1, v)) v p.2) : partialV f p = v := h.deriv
/-- Local congruence of `partialU` under equality in `𝓝 p`. -/
theorem EventuallyEq.partialU_eq {f₁ f₂ : ℝ × ℝ → F} {p : ℝ × ℝ} (h : f₁ =ᶠ[𝓝 p] f₂) :
    partialU f₁ p = partialU f₂ p :=
  Filter.EventuallyEq.deriv_eq ((continuousAt_id.prodMk continuousAt_const).eventually h)
/-- Local congruence of `partialV` under equality in `𝓝 p`. -/
theorem EventuallyEq.partialV_eq {f₁ f₂ : ℝ × ℝ → F} {p : ℝ × ℝ} (h : f₁ =ᶠ[𝓝 p] f₂) :
    partialV f₁ p = partialV f₂ p :=
  Filter.EventuallyEq.deriv_eq ((continuousAt_const.prodMk continuousAt_id).eventually h)
@[simp] theorem partialU_const (c : F) (p : ℝ × ℝ) : partialU (fun _ ↦ c) p = 0 := deriv_const p.1 c
@[simp] theorem partialV_const (c : F) (p : ℝ × ℝ) : partialV (fun _ ↦ c) p = 0 := deriv_const p.2 c
@[simp] theorem partialU_zero (p : ℝ × ℝ) : partialU (0 : ℝ × ℝ → F) p = 0 := deriv_const p.1 0
@[simp] theorem partialV_zero (p : ℝ × ℝ) : partialV (0 : ℝ × ℝ → F) p = 0 := deriv_const p.2 0
@[simp] theorem partialU_neg (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    partialU (fun q ↦ -f q) p = -partialU f p := deriv.neg
@[simp] theorem partialV_neg (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    partialV (fun q ↦ -f q) p = -partialV f p := deriv.neg
@[simp] theorem partialU_const_smul (c : ℝ) (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    partialU (fun q ↦ c • f q) p = c • partialU f p :=
  deriv_const_smul_field c (fun u ↦ f (u, p.2))
@[simp] theorem partialV_const_smul (c : ℝ) (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    partialV (fun q ↦ c • f q) p = c • partialV f p :=
  deriv_const_smul_field c (fun v ↦ f (p.1, v))
@[simp] theorem partialU_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialU (fun q ↦ c * f q) p = c * partialU f p := deriv_const_mul_field c
@[simp] theorem partialV_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialV (fun q ↦ c * f q) p = c * partialV f p := deriv_const_mul_field c
@[simp] theorem partialU_mul_const (f : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    partialU (fun q ↦ f q * c) p = partialU f p * c := deriv_mul_const_field c
@[simp] theorem partialV_mul_const (f : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    partialV (fun q ↦ f q * c) p = partialV f p * c := deriv_mul_const_field c
@[simp] theorem partialU_fst (p : ℝ × ℝ) : partialU Prod.fst p = 1 := deriv_id p.1
@[simp] theorem partialV_fst (p : ℝ × ℝ) : partialV Prod.fst p = 0 := deriv_const p.2 p.1
@[simp] theorem partialU_snd (p : ℝ × ℝ) : partialU Prod.snd p = 0 := deriv_const p.1 p.2
@[simp] theorem partialV_snd (p : ℝ × ℝ) : partialV Prod.snd p = 1 := deriv_id p.2
/-- Horizontal slice derivative `HasDerivAt` induced by `HasFDerivAt f L p`. -/
theorem hasDerivAt_sliceU_of_hasFDerivAt {f : ℝ × ℝ → F} {L : ℝ × ℝ →L[ℝ] F} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) : HasDerivAt (fun u ↦ f (u, p.2)) (L (1, 0)) p.1 :=
  hf.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
/-- Vertical slice derivative `HasDerivAt` induced by `HasFDerivAt f L p`. -/
theorem hasDerivAt_sliceV_of_hasFDerivAt {f : ℝ × ℝ → F} {L : ℝ × ℝ →L[ℝ] F} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) : HasDerivAt (fun v ↦ f (p.1, v)) (L (0, 1)) p.2 :=
  hf.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
/-- Evaluation `partialU f p = L (1, 0)` from `HasFDerivAt f L p`. -/
theorem partialU_eq_of_hasFDerivAt {f : ℝ × ℝ → F} {L : ℝ × ℝ →L[ℝ] F} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) : partialU f p = L (1, 0) :=
  (hasDerivAt_sliceU_of_hasFDerivAt hf).deriv
/-- Evaluation `partialV f p = L (0, 1)` from `HasFDerivAt f L p`. -/
theorem partialV_eq_of_hasFDerivAt {f : ℝ × ℝ → F} {L : ℝ × ℝ →L[ℝ] F} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) : partialV f p = L (0, 1) :=
  (hasDerivAt_sliceV_of_hasFDerivAt hf).deriv
/-- Decomposition `L d = d.1 • partialU f p + d.2 • partialV f p` of the Fréchet derivative. -/
theorem hasFDerivAt_apply_eq_partialU_add_partialV {f : ℝ × ℝ → F} {L : ℝ × ℝ →L[ℝ] F}
    {p d : ℝ × ℝ} (hf : HasFDerivAt f L p) :
    L d = d.1 • partialU f p + d.2 • partialV f p := by
  have hd : d = d.1 • (1, 0) + d.2 • (0, 1) := by ext <;> simp
  rw [partialU_eq_of_hasFDerivAt hf, partialV_eq_of_hasFDerivAt hf]
  conv_lhs => rw [hd]
  rw [map_add, map_smul, map_smul]
/-- Horizontal slice `HasDerivAt` at `p ∈ D` for a smooth map `f` on an open set `D`. -/
theorem hasDerivAt_partialU_of_contDiffOn {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (hp : p ∈ D) :
    HasDerivAt (fun u ↦ f (u, p.2)) (partialU f p) p.1 := by
  have hdf := (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  simpa [partialU_eq_of_hasFDerivAt hdf.hasFDerivAt] using
    hasDerivAt_sliceU_of_hasFDerivAt hdf.hasFDerivAt
/-- Vertical slice `HasDerivAt` at `p ∈ D` for a smooth map `f` on an open set `D`. -/
theorem hasDerivAt_partialV_of_contDiffOn {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (hp : p ∈ D) :
    HasDerivAt (fun v ↦ f (p.1, v)) (partialV f p) p.2 := by
  have hdf := (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  simpa [partialV_eq_of_hasFDerivAt hdf.hasFDerivAt] using
    hasDerivAt_sliceV_of_hasFDerivAt hdf.hasFDerivAt
/-- Horizontal slice differentiability at `p ∈ D` for a smooth map `f` on an open set `D`. -/
theorem differentiableAt_sliceU_of_contDiffOn {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (hp : p ∈ D) :
    DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1 :=
  (hasDerivAt_partialU_of_contDiffOn hf hD hp).differentiableAt
/-- Vertical slice differentiability at `p ∈ D` for a smooth map `f` on an open set `D`. -/
theorem differentiableAt_sliceV_of_contDiffOn {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (hp : p ∈ D) :
    DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2 :=
  (hasDerivAt_partialV_of_contDiffOn hf hD hp).differentiableAt
/-- Smoothness preservation of `partialU` on an open set `D`. -/
theorem ContDiffOn.partialU {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) : ContDiffOn ℝ ∞ (partialU f) D := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) D := hf.fderiv_of_isOpen hD (by simp)
  refine ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hfd).congr
    fun p hp ↦ partialU_eq_of_hasFDerivAt
      (((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)
/-- Smoothness preservation of `partialV` on an open set `D`. -/
theorem ContDiffOn.partialV {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) : ContDiffOn ℝ ∞ (partialV f) D := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) D := hf.fderiv_of_isOpen hD (by simp)
  refine ((ContinuousLinearMap.apply ℝ F ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hfd).congr
    fun p hp ↦ partialV_eq_of_hasFDerivAt
      (((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)
/-- Sum rule for `partialU` under horizontal slice differentiability. -/
theorem partialU_add {f g : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun u ↦ g (u, p.2)) p.1) :
    partialU (fun q ↦ f q + g q) p = partialU f p + partialU g p := deriv_add hf hg
/-- Sum rule for `partialV` under vertical slice differentiability. -/
theorem partialV_add {f g : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2)
    (hg : DifferentiableAt ℝ (fun v ↦ g (p.1, v)) p.2) :
    partialV (fun q ↦ f q + g q) p = partialV f p + partialV g p := deriv_add hf hg
/-- Difference rule for `partialU` under horizontal slice differentiability. -/
theorem partialU_sub {f g : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun u ↦ g (u, p.2)) p.1) :
    partialU (fun q ↦ f q - g q) p = partialU f p - partialU g p := deriv_sub hf hg
/-- Difference rule for `partialV` under vertical slice differentiability. -/
theorem partialV_sub {f g : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2)
    (hg : DifferentiableAt ℝ (fun v ↦ g (p.1, v)) p.2) :
    partialV (fun q ↦ f q - g q) p = partialV f p - partialV g p := deriv_sub hf hg
/-- Scalar Leibniz rule for `partialU` of a product `f * g : ℝ × ℝ → ℝ`. -/
theorem partialU_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun u ↦ g (u, p.2)) p.1) :
    partialU (fun q ↦ f q * g q) p = partialU f p * g p + f p * partialU g p :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv
/-- Scalar Leibniz rule for `partialV` of a product `f * g : ℝ × ℝ → ℝ`. -/
theorem partialV_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2)
    (hg : DifferentiableAt ℝ (fun v ↦ g (p.1, v)) p.2) :
    partialV (fun q ↦ f q * g q) p = partialV f p * g p + f p * partialV g p :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv
/-- Reciprocal rule for `partialU`. -/
theorem partialU_inv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1) (hp : f p ≠ 0) :
    partialU (fun q ↦ (f q)⁻¹) p = -partialU f p / f p ^ 2 := (hf.hasDerivAt.inv hp).deriv
/-- Reciprocal rule for `partialV`. -/
theorem partialV_inv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2) (hp : f p ≠ 0) :
    partialV (fun q ↦ (f q)⁻¹) p = -partialV f p / f p ^ 2 := (hf.hasDerivAt.inv hp).deriv
/-- Quotient rule for `partialU`. -/
theorem partialU_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun u ↦ g (u, p.2)) p.1) (hp : g p ≠ 0) :
    partialU (fun q ↦ f q / g q) p = (partialU f p * g p - f p * partialU g p) / g p ^ 2 :=
  (hf.hasDerivAt.div hg.hasDerivAt hp).deriv
/-- Quotient rule for `partialV`. -/
theorem partialV_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2)
    (hg : DifferentiableAt ℝ (fun v ↦ g (p.1, v)) p.2) (hp : g p ≠ 0) :
    partialV (fun q ↦ f q / g q) p = (partialV f p * g p - f p * partialV g p) / g p ^ 2 :=
  (hf.hasDerivAt.div hg.hasDerivAt hp).deriv
/-- Leibniz rule for `partialU` of scalar multiplication `g q • W q`. -/
theorem partialU_smul {g : ℝ × ℝ → ℝ} {W : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ (fun u ↦ g (u, p.2)) p.1)
    (hW : DifferentiableAt ℝ (fun u ↦ W (u, p.2)) p.1) :
    partialU (fun q ↦ g q • W q) p = partialU g p • W p + g p • partialU W p := by
  have hd : HasDerivAt (fun u ↦ g (u, p.2) • W (u, p.2))
      (g p • partialU W p + partialU g p • W p) p.1 := hg.hasDerivAt.smul hW.hasDerivAt
  rw [partialU_def, hd.deriv, add_comm]
/-- Leibniz rule for `partialV` of scalar multiplication `g q • W q`. -/
theorem partialV_smul {g : ℝ × ℝ → ℝ} {W : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ (fun v ↦ g (p.1, v)) p.2)
    (hW : DifferentiableAt ℝ (fun v ↦ W (p.1, v)) p.2) :
    partialV (fun q ↦ g q • W q) p = partialV g p • W p + g p • partialV W p := by
  have hd : HasDerivAt (fun v ↦ g (p.1, v) • W (p.1, v))
      (g p • partialV W p + partialV g p • W p) p.2 := hg.hasDerivAt.smul hW.hasDerivAt
  rw [partialV_def, hd.deriv, add_comm]
/-- Chain rule for `partialU` of `Real.sqrt ∘ f` at `f p ≠ 0`. -/
theorem partialU_sqrt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1) (hp : f p ≠ 0) :
    partialU (fun q ↦ Real.sqrt (f q)) p = partialU f p / (2 * Real.sqrt (f p)) :=
  (hf.hasDerivAt.sqrt hp).deriv
/-- Chain rule for `partialV` of `Real.sqrt ∘ f` at `f p ≠ 0`. -/
theorem partialV_sqrt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2) (hp : f p ≠ 0) :
    partialV (fun q ↦ Real.sqrt (f q)) p = partialV f p / (2 * Real.sqrt (f p)) :=
  (hf.hasDerivAt.sqrt hp).deriv
/-- Chain rule for `partialU` of `Real.log ∘ f` at `f p ≠ 0`. -/
theorem partialU_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1) (hp : f p ≠ 0) :
    partialU (fun q ↦ Real.log (f q)) p = partialU f p / f p :=
  ((HasDerivAt.comp p.1 (Real.hasDerivAt_log hp) hf.hasDerivAt).deriv).trans (inv_mul_eq_div _ _)
/-- Chain rule for `partialV` of `Real.log ∘ f` at `f p ≠ 0`. -/
theorem partialV_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2) (hp : f p ≠ 0) :
    partialV (fun q ↦ Real.log (f q)) p = partialV f p / f p :=
  ((HasDerivAt.comp p.2 (Real.hasDerivAt_log hp) hf.hasDerivAt).deriv).trans (inv_mul_eq_div _ _)
/-- Product rule for `partialU` of `minkowski31Inner`. -/
theorem partialU_minkowski31Inner {W₁ W₂ : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ (fun u ↦ W₁ (u, p.2)) p.1)
    (h₂ : DifferentiableAt ℝ (fun u ↦ W₂ (u, p.2)) p.1) :
    partialU (fun q ↦ minkowski31Inner (W₁ q) (W₂ q)) p =
      minkowski31Inner (partialU W₁ p) (W₂ p) + minkowski31Inner (W₁ p) (partialU W₂ p) :=
  (PseudoEuclidean.hasDerivAt_signedInner minkowski31Sign h₁.hasDerivAt h₂.hasDerivAt).deriv
/-- Product rule for `partialV` of `minkowski31Inner`. -/
theorem partialV_minkowski31Inner {W₁ W₂ : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ (fun v ↦ W₁ (p.1, v)) p.2)
    (h₂ : DifferentiableAt ℝ (fun v ↦ W₂ (p.1, v)) p.2) :
    partialV (fun q ↦ minkowski31Inner (W₁ q) (W₂ q)) p =
      minkowski31Inner (partialV W₁ p) (W₂ p) + minkowski31Inner (W₁ p) (partialV W₂ p) :=
  (PseudoEuclidean.hasDerivAt_signedInner minkowski31Sign h₁.hasDerivAt h₂.hasDerivAt).deriv
/-- Smoothness of `p ↦ minkowski31Inner (f p) (g p)` on `D`. -/
theorem ContDiffOn.minkowski31Inner {f g : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    ContDiffOn ℝ n (fun p ↦ minkowski31Inner (f p) (g p)) D := by
  have hfc := contDiffOn_pi.mp hf; have hgc := contDiffOn_pi.mp hg
  simpa only [minkowski31Inner_apply] using
    (((hfc 0).mul (hgc 0)).add ((hfc 1).mul (hgc 1)) |>.add ((hfc 2).mul (hgc 2))).sub
      ((hfc 3).mul (hgc 3))
/-- Schwarz symmetry `partialU (partialV f) p = partialV (partialU f) p` on an open set `D`. -/
theorem partialU_partialV_eq_partialV_partialU {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (hp : p ∈ D) :
    partialU (partialV f) p = partialV (partialU f) p := by
  have hfAt : ContDiffAt ℝ ∞ f p := hf.contDiffAt (hD.mem_nhds hp)
  have hsymm := hfAt.isSymmSndFDerivAt (by simp)
  have hfdOn : ContDiffOn ℝ ∞ (fderiv ℝ f) D := hf.fderiv_of_isOpen hD (by simp)
  have hfd := (hfdOn.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  let evU := ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))
  let evV := ContinuousLinearMap.apply ℝ F ((0 : ℝ), (1 : ℝ))
  have heqU : (fun q ↦ evU (fderiv ℝ f q)) =ᶠ[𝓝 p] partialU f := by
    filter_upwards [hD.mem_nhds hp] with q hq
    exact (partialU_eq_of_hasFDerivAt
      (((hf.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt)).symm
  have heqV : (fun q ↦ evV (fderiv ℝ f q)) =ᶠ[𝓝 p] partialV f := by
    filter_upwards [hD.mem_nhds hp] with q hq
    exact (partialV_eq_of_hasFDerivAt
      (((hf.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt)).symm
  have hdU := (evU.hasFDerivAt.comp p hfd.hasFDerivAt).congr_of_eventuallyEq heqU.symm
  have hdV := (evV.hasFDerivAt.comp p hfd.hasFDerivAt).congr_of_eventuallyEq heqV.symm
  rw [partialU_eq_of_hasFDerivAt hdV, partialV_eq_of_hasFDerivAt hdU]
  exact hsymm (1, 0) (0, 1)

end PartialDerivatives

section SpacelikeSurface

/-- First fundamental form coefficient $E = \langle z_u, z_u \rangle$. -/
noncomputable def firstFundE (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  minkowski31Inner (partialU z p) (partialU z p)
/-- First fundamental form coefficient $F = \langle z_u, z_v \rangle$. -/
noncomputable def firstFundF (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  minkowski31Inner (partialU z p) (partialV z p)
/-- First fundamental form coefficient $G = \langle z_v, z_v \rangle$. -/
noncomputable def firstFundG (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  minkowski31Inner (partialV z p) (partialV z p)
/-- First fundamental form discriminant $\Delta = E G - F^2$. -/
noncomputable def firstFundDisc (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  firstFundE z p * firstFundG z p - firstFundF z p ^ 2
/-- Definitional unfolding of `firstFundE`. -/
theorem firstFundE_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    firstFundE z p = minkowski31Inner (partialU z p) (partialU z p) := rfl
/-- Definitional unfolding of `firstFundF`. -/
theorem firstFundF_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    firstFundF z p = minkowski31Inner (partialU z p) (partialV z p) := rfl
/-- Definitional unfolding of `firstFundG`. -/
theorem firstFundG_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    firstFundG z p = minkowski31Inner (partialV z p) (partialV z p) := rfl
/-- Definitional unfolding of `firstFundDisc`. -/
theorem firstFundDisc_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    firstFundDisc z p = firstFundE z p * firstFundG z p - firstFundF z p ^ 2 := rfl
/-- Symmetry identity `⟨z_v, z_u⟩ = firstFundF z p`. -/
theorem firstFundF_symm (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    minkowski31Inner (partialV z p) (partialU z p) = firstFundF z p :=
  minkowski31Inner_comm (partialV z p) (partialU z p)
/-- Smooth spacelike surface `z : ℝ × ℝ → Minkowski31` on an open set `D`. -/
def IsSpacelikeSurfaceOn (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ ∞ z D ∧ ∀ p ∈ D, 0 < firstFundE z p ∧ 0 < firstFundDisc z p
/-- Definitional unfolding of `IsSpacelikeSurfaceOn`. -/
theorem isSpacelikeSurfaceOn_def (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    IsSpacelikeSurfaceOn z D =
      (IsOpen D ∧ ContDiffOn ℝ ∞ z D ∧ ∀ p ∈ D, 0 < firstFundE z p ∧ 0 < firstFundDisc z p) := rfl
@[simp, grind =] theorem isSpacelikeSurfaceOn_iff {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} :
    IsSpacelikeSurfaceOn z D ↔
      IsOpen D ∧ ContDiffOn ℝ ∞ z D ∧ ∀ p ∈ D, 0 < firstFundE z p ∧ 0 < firstFundDisc z p :=
  Iff.rfl
/-- Openness of `D` for a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.isOpen {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : IsOpen D := hz.1
/-- Smoothness of `z` on `D` for a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.contDiffOn {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ z D := hz.2.1
/-- Strict positivity `0 < firstFundE z p` on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.firstFundE_pos {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : 0 < firstFundE z p := (hz.2.2 p hp).1
/-- Strict positivity `0 < firstFundDisc z p` on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.firstFundDisc_pos {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : 0 < firstFundDisc z p :=
  (hz.2.2 p hp).2
/-- Strict positivity `0 < firstFundG z p` on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.firstFundG_pos {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : 0 < firstFundG z p := by
  have hE := hz.firstFundE_pos hp; have hD := hz.firstFundDisc_pos hp
  rw [firstFundDisc_def] at hD
  exact (mul_pos_iff_of_pos_left hE).mp (by nlinarith [sq_nonneg (firstFundF z p)])
/-- Nonvanishing `firstFundE z p ≠ 0` on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.firstFundE_ne_zero {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : firstFundE z p ≠ 0 :=
  (hz.firstFundE_pos hp).ne'
/-- Nonvanishing `firstFundG z p ≠ 0` on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.firstFundG_ne_zero {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : firstFundG z p ≠ 0 :=
  (hz.firstFundG_pos hp).ne'
/-- Nonvanishing `firstFundDisc z p ≠ 0` on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.firstFundDisc_ne_zero {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : firstFundDisc z p ≠ 0 :=
  (hz.firstFundDisc_pos hp).ne'
/-- Restriction of a spacelike surface to an open subset `D' ⊆ D`. -/
theorem IsSpacelikeSurfaceOn.mono {z : ℝ × ℝ → Minkowski31} {D D' : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (hD' : IsOpen D') (hsub : D' ⊆ D) :
    IsSpacelikeSurfaceOn z D' :=
  ⟨hD', hz.contDiffOn.mono hsub, fun p hp ↦ hz.2.2 p (hsub hp)⟩
/-- Smoothness of `partialU z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_partialU {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (partialU z) D :=
  ContDiffOn.partialU hz.contDiffOn hz.isOpen
/-- Smoothness of `partialV z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_partialV {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (partialV z) D :=
  ContDiffOn.partialV hz.contDiffOn hz.isOpen
/-- Smoothness of `firstFundE z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_firstFundE {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (firstFundE z) D :=
  ContDiffOn.minkowski31Inner hz.contDiffOn_partialU hz.contDiffOn_partialU
/-- Smoothness of `firstFundF z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_firstFundF {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (firstFundF z) D :=
  ContDiffOn.minkowski31Inner hz.contDiffOn_partialU hz.contDiffOn_partialV
/-- Smoothness of `firstFundG z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_firstFundG {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (firstFundG z) D :=
  ContDiffOn.minkowski31Inner hz.contDiffOn_partialV hz.contDiffOn_partialV
/-- Smoothness of `firstFundDisc z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_firstFundDisc {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (firstFundDisc z) D :=
  (hz.contDiffOn_firstFundE.mul hz.contDiffOn_firstFundG).sub (hz.contDiffOn_firstFundF.pow 2)
/-- Linear map sending tangent coordinates `X : ℝ × ℝ` to `X.1 • z_u + X.2 • z_v`. -/
noncomputable def tangentEmbed (z : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) : Minkowski31 :=
  X.1 • partialU z p + X.2 • partialV z p
/-- Definitional unfolding of `tangentEmbed`. -/
theorem tangentEmbed_def (z : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) :
    tangentEmbed z p X = X.1 • partialU z p + X.2 • partialV z p := rfl
/-- Minkowski inner product of two embedded tangent vectors in terms of `E, F, G`. -/
theorem minkowski31Inner_tangentEmbed (z : ℝ × ℝ → Minkowski31) (p X Y : ℝ × ℝ) :
    minkowski31Inner (tangentEmbed z p X) (tangentEmbed z p Y) =
      X.1 * Y.1 * firstFundE z p + (X.1 * Y.2 + X.2 * Y.1) * firstFundF z p +
        X.2 * Y.2 * firstFundG z p := by
  simp only [tangentEmbed_def, firstFundE_def, firstFundF_def, firstFundG_def,
    minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, minkowski31Inner_comm (partialV z p) (partialU z p)]; ring
/-- Tangent subspace $T_p M^2 = \mathrm{span}_{\mathbb{R}}\{z_u(p), z_v(p)\} \le \mathbb{R}^4_1$. -/
noncomputable def tangentSubspace (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    Submodule ℝ Minkowski31 := Submodule.span ℝ {partialU z p, partialV z p}
/-- Definitional unfolding of `tangentSubspace`. -/
theorem tangentSubspace_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    tangentSubspace z p = Submodule.span ℝ {partialU z p, partialV z p} := rfl
/-- Every `tangentEmbed z p X` lies in `tangentSubspace z p`. -/
theorem tangentEmbed_mem_tangentSubspace (z : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) :
    tangentEmbed z p X ∈ tangentSubspace z p :=
  Submodule.add_mem _ (Submodule.smul_mem _ X.1 (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ X.2 (Submodule.subset_span (by simp)))
/-- Characterization of `tangentSubspace z p` as the range of `tangentEmbed z p`. -/
theorem mem_tangentSubspace_iff_exists_tangentEmbed (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ)
    (v : Minkowski31) : v ∈ tangentSubspace z p ↔ ∃ X : ℝ × ℝ, tangentEmbed z p X = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨X, hX⟩ ↦ hX ▸ tangentEmbed_mem_tangentSubspace z p X⟩
  rcases Submodule.mem_span_pair.mp hv with ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
/-- Normal subspace $N_p M^2 = \{w \in \mathbb{R}^4_1 \mid \langle w, z_u \rangle = 0 \land
\langle w, z_v \rangle = 0\}$. -/
def normalSubspace (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Submodule ℝ Minkowski31 where
  carrier := {w | minkowski31Inner w (partialU z p) = 0 ∧ minkowski31Inner w (partialV z p) = 0}
  zero_mem' := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ :=
    ⟨by rw [minkowski31Inner_add_left, hw₁.1, hw₂.1, add_zero],
     by rw [minkowski31Inner_add_left, hw₁.2, hw₂.2, add_zero]⟩
  smul_mem' c {w} hw :=
    ⟨by rw [minkowski31Inner_smul_left, hw.1, mul_zero],
     by rw [minkowski31Inner_smul_left, hw.2, mul_zero]⟩
@[simp, grind =] theorem mem_normalSubspace_iff {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    {w : Minkowski31} : w ∈ normalSubspace z p ↔
      minkowski31Inner w (partialU z p) = 0 ∧ minkowski31Inner w (partialV z p) = 0 := Iff.rfl
/-- Orthogonality between `tangentSubspace z p` and `normalSubspace z p`. -/
theorem minkowski31Inner_tangent_normal_eq_zero {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    {v w : Minkowski31} (hv : v ∈ tangentSubspace z p) (hw : w ∈ normalSubspace z p) :
    minkowski31Inner v w = 0 := by
  rcases (mem_tangentSubspace_iff_exists_tangentEmbed z p v).mp hv with ⟨X, rfl⟩
  rw [minkowski31Inner_comm, tangentEmbed_def, minkowski31Inner_add_right,
    minkowski31Inner_smul_right, minkowski31Inner_smul_right, hw.1, hw.2]; ring
/-- Positive-definiteness of `minkowski31Inner` on `tangentEmbed` for a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.minkowski31Inner_tangentEmbed_pos {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D)
    {X : ℝ × ℝ} (hX : X ≠ 0) :
    0 < minkowski31Inner (tangentEmbed z p X) (tangentEmbed z p X) := by
  have hE := hz.firstFundE_pos hp; have hD := hz.firstFundDisc_pos hp
  rw [firstFundDisc_def] at hD
  have hid : firstFundE z p * minkowski31Inner (tangentEmbed z p X) (tangentEmbed z p X) =
      (firstFundE z p * X.1 + firstFundF z p * X.2) ^ 2 +
        (firstFundE z p * firstFundG z p - firstFundF z p ^ 2) * X.2 ^ 2 := by
    rw [minkowski31Inner_tangentEmbed]; ring
  refine (mul_pos_iff_of_pos_left hE).mp (hid ▸ ?_)
  by_cases hX2 : X.2 = 0
  · simpa [hX2] using sq_pos_of_ne_zero (mul_ne_zero hE.ne' fun h1 ↦ hX (Prod.ext h1 hX2))
  · linarith [mul_pos hD (sq_pos_of_ne_zero hX2),
      sq_nonneg (firstFundE z p * X.1 + firstFundF z p * X.2)]
/-- Positive-definiteness (signature `(2, 0)`) of `minkowski31Inner` on `tangentSubspace z p`. -/
theorem IsSpacelikeSurfaceOn.minkowski31Inner_pos_of_mem_tangentSubspace
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) {v : Minkowski31} (hv : v ∈ tangentSubspace z p) (hv0 : v ≠ 0) :
    0 < minkowski31Inner v v := by
  rcases (mem_tangentSubspace_iff_exists_tangentEmbed z p v).mp hv with ⟨X, rfl⟩
  exact hz.minkowski31Inner_tangentEmbed_pos hp fun hX ↦ hv0 (by simp [tangentEmbed_def, hX])
/-- Nonnegativity of `minkowski31Inner v v` for all `v ∈ tangentSubspace z p`. -/
theorem IsSpacelikeSurfaceOn.minkowski31Inner_nonneg_of_mem_tangentSubspace
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) {v : Minkowski31} (hv : v ∈ tangentSubspace z p) :
    0 ≤ minkowski31Inner v v :=
  if hv0 : v = 0 then by simp [hv0]
  else (hz.minkowski31Inner_pos_of_mem_tangentSubspace hp hv hv0).le
/-- Linear independence of `partialU z p` and `partialV z p` on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.linearIndependent_partial {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    LinearIndependent ℝ ![partialU z p, partialV z p] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
  have h0 : ¬ ((c 0, c 1) ≠ (0 : ℝ × ℝ)) := fun hne ↦ by
    have hpos := hz.minkowski31Inner_tangentEmbed_pos hp hne
    have hzero : tangentEmbed z p (c 0, c 1) = 0 := by simpa [tangentEmbed_def] using hc
    rw [hzero, minkowski31Inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  push Not at h0
  intro i; fin_cases i <;> [exact congr_arg Prod.fst h0; exact congr_arg Prod.snd h0]
/-- Orthogonal projection `Minkowski31 →ₗ[ℝ] Minkowski31` onto `tangentSubspace z p`. -/
noncomputable def tangentProj (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    Minkowski31 →ₗ[ℝ] Minkowski31 :=
  ((firstFundDisc z p)⁻¹ •
      (firstFundG z p • minkowski31Bilin.flip (partialU z p) -
        firstFundF z p • minkowski31Bilin.flip (partialV z p))).smulRight (partialU z p) +
    ((firstFundDisc z p)⁻¹ •
      (-firstFundF z p • minkowski31Bilin.flip (partialU z p) +
        firstFundE z p • minkowski31Bilin.flip (partialV z p))).smulRight (partialV z p)
@[simp, grind =] theorem tangentProj_apply (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ)
    (w : Minkowski31) :
    tangentProj z p w =
      ((firstFundG z p * minkowski31Inner w (partialU z p) -
          firstFundF z p * minkowski31Inner w (partialV z p)) / firstFundDisc z p) •
        partialU z p +
      ((-firstFundF z p * minkowski31Inner w (partialU z p) +
          firstFundE z p * minkowski31Inner w (partialV z p)) / firstFundDisc z p) •
        partialV z p := by
  have hU : (minkowski31Bilin.flip (partialU z p)) w = minkowski31Inner w (partialU z p) := rfl
  have hV : (minkowski31Bilin.flip (partialV z p)) w = minkowski31Inner w (partialV z p) := rfl
  ext i
  simp only [tangentProj, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, hU, hV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
/-- Orthogonal projection `Minkowski31 →ₗ[ℝ] Minkowski31` onto `normalSubspace z p`. -/
noncomputable def normalProj (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    Minkowski31 →ₗ[ℝ] Minkowski31 := LinearMap.id - tangentProj z p
@[simp, grind =] theorem normalProj_apply (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (w : Minkowski31) :
    normalProj z p w = w - tangentProj z p w := rfl
/-- Decomposition identity `tangentProj z p w + normalProj z p w = w`. -/
theorem tangentProj_add_normalProj (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (w : Minkowski31) :
    tangentProj z p w + normalProj z p w = w := add_sub_cancel _ _
/-- Every `tangentProj z p w` belongs to `tangentSubspace z p`. -/
theorem tangentProj_mem_tangentSubspace (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (w : Minkowski31) :
    tangentProj z p w ∈ tangentSubspace z p := by
  rw [tangentProj_apply]
  exact tangentEmbed_mem_tangentSubspace z p
    ((firstFundG z p * minkowski31Inner w (partialU z p) -
        firstFundF z p * minkowski31Inner w (partialV z p)) / firstFundDisc z p,
     (-firstFundF z p * minkowski31Inner w (partialU z p) +
        firstFundE z p * minkowski31Inner w (partialV z p)) / firstFundDisc z p)
/-- Pairing `tangentProj z p w` with `partialU z p` when `firstFundDisc z p ≠ 0`. -/
theorem minkowski31Inner_tangentProj_partialU {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (w : Minkowski31) :
    minkowski31Inner (tangentProj z p w) (partialU z p) = minkowski31Inner w (partialU z p) := by
  rw [tangentProj_apply, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    minkowski31Inner_smul_left, ← firstFundE_def, firstFundF_symm]
  have hEq : firstFundE z p * firstFundG z p - firstFundF z p ^ 2 = firstFundDisc z p := rfl
  field_simp [hΔ]; linear_combination minkowski31Inner w (partialU z p) * hEq
/-- Pairing `tangentProj z p w` with `partialV z p` when `firstFundDisc z p ≠ 0`. -/
theorem minkowski31Inner_tangentProj_partialV {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (w : Minkowski31) :
    minkowski31Inner (tangentProj z p w) (partialV z p) = minkowski31Inner w (partialV z p) := by
  rw [tangentProj_apply, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    minkowski31Inner_smul_left, ← firstFundF_def, ← firstFundG_def]
  have hEq : firstFundE z p * firstFundG z p - firstFundF z p ^ 2 = firstFundDisc z p := rfl
  field_simp [hΔ]; linear_combination minkowski31Inner w (partialV z p) * hEq
/-- Every `normalProj z p w` belongs to `normalSubspace z p` when `firstFundDisc z p ≠ 0`. -/
theorem normalProj_mem_normalSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (w : Minkowski31) : normalProj z p w ∈ normalSubspace z p :=
  ⟨by rw [normalProj_apply, minkowski31Inner_sub_left,
        minkowski31Inner_tangentProj_partialU hΔ, sub_self],
   by rw [normalProj_apply, minkowski31Inner_sub_left,
        minkowski31Inner_tangentProj_partialV hΔ, sub_self]⟩
/-- `tangentProj z p` acts as the identity on `tangentSubspace z p` when `firstFundDisc z p ≠ 0`. -/
theorem tangentProj_eq_self_of_mem_tangentSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) {v : Minkowski31} (hv : v ∈ tangentSubspace z p) :
    tangentProj z p v = v := by
  rcases (mem_tangentSubspace_iff_exists_tangentEmbed z p v).mp hv with ⟨X, rfl⟩
  rw [tangentProj_apply, tangentEmbed_def, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    minkowski31Inner_smul_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    minkowski31Inner_smul_left, ← firstFundE_def, ← firstFundF_def, ← firstFundG_def,
    firstFundF_symm]
  have hEq : firstFundE z p * firstFundG z p - firstFundF z p ^ 2 = firstFundDisc z p := rfl
  have hc1 : (firstFundG z p * (X.1 * firstFundE z p + X.2 * firstFundF z p) -
      firstFundF z p * (X.1 * firstFundF z p + X.2 * firstFundG z p)) /
        firstFundDisc z p = X.1 := by field_simp [hΔ]; linear_combination X.1 * hEq
  have hc2 : (-firstFundF z p * (X.1 * firstFundE z p + X.2 * firstFundF z p) +
      firstFundE z p * (X.1 * firstFundF z p + X.2 * firstFundG z p)) /
        firstFundDisc z p = X.2 := by field_simp [hΔ]; linear_combination X.2 * hEq
  rw [hc1, hc2]
/-- `normalProj z p` vanishes on `tangentSubspace z p` when `firstFundDisc z p ≠ 0`. -/
theorem normalProj_eq_zero_of_mem_tangentSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) {v : Minkowski31} (hv : v ∈ tangentSubspace z p) :
    normalProj z p v = 0 := by
  rw [normalProj_apply, tangentProj_eq_self_of_mem_tangentSubspace hΔ hv, sub_self]
/-- `tangentProj z p` vanishes on `normalSubspace z p`. -/
theorem tangentProj_eq_zero_of_mem_normalSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    {w : Minkowski31} (hw : w ∈ normalSubspace z p) : tangentProj z p w = 0 := by
  rw [tangentProj_apply, hw.1, hw.2]; simp
/-- `normalProj z p` acts as the identity on `normalSubspace z p`. -/
theorem normalProj_eq_self_of_mem_normalSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    {w : Minkowski31} (hw : w ∈ normalSubspace z p) : normalProj z p w = w := by
  rw [normalProj_apply, tangentProj_eq_zero_of_mem_normalSubspace hw, sub_zero]
/-- Direct-sum decomposition $\mathbb{R}^4_1 = T_p M^2 \oplus N_p M^2$ on a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.isCompl_tangentSubspace_normalSubspace
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) : IsCompl (tangentSubspace z p) (normalSubspace z p) := by
  have hΔ := hz.firstFundDisc_ne_zero hp
  refine ⟨Submodule.disjoint_def.mpr fun v hvt hvn ↦ ?_,
          codisjoint_iff.mpr (eq_top_iff.mpr fun w _ ↦ ?_)⟩
  · rw [← tangentProj_eq_self_of_mem_tangentSubspace hΔ hvt,
      tangentProj_eq_zero_of_mem_normalSubspace hvn]
  · rw [← tangentProj_add_normalProj z p w]
    exact Submodule.add_mem_sup (tangentProj_mem_tangentSubspace z p w)
      (normalProj_mem_normalSubspace hΔ w)
/-- The tangent space $T_p M^2$ of a spacelike surface has dimension `2`. -/
theorem IsSpacelikeSurfaceOn.finrank_tangentSubspace {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    Module.finrank ℝ (tangentSubspace z p) = 2 := by
  have hrange : Set.range ![partialU z p, partialV z p] = {partialU z p, partialV z p} := by
    ext x; simp [or_comm]
  rw [tangentSubspace_def, ← hrange, finrank_span_eq_card (hz.linearIndependent_partial hp),
    Fintype.card_fin]
/-- The normal space $N_p M^2$ of a spacelike surface has dimension `2`. -/
theorem IsSpacelikeSurfaceOn.finrank_normalSubspace {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    Module.finrank ℝ (normalSubspace z p) = 2 := by
  have hc := hz.isCompl_tangentSubspace_normalSubspace hp
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (tangentSubspace z p) (normalSubspace z p)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_fin_fun, hz.finrank_tangentSubspace hp] at hsum; omega
private lemma minkowski31Inner_self_pos_of_orth_timelike {w u : Minkowski31}
    (hu : minkowski31Inner u u = -1) (hwu : minkowski31Inner w u = 0) (hw : w ≠ 0) :
    0 < minkowski31Inner w w := by
  rw [minkowski31Inner_apply] at hu hwu ⊢
  have hu3_ge : 1 ≤ u 3 ^ 2 := by
    linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hlag : u 3 ^ 2 * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2 - w 3 * w 3) =
      (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) +
        ((w 0 * u 1 - w 1 * u 0) ^ 2 + (w 0 * u 2 - w 2 * u 0) ^ 2 +
          (w 1 * u 2 - w 2 * u 1) ^ 2) := by
    linear_combination -(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * hu +
      (w 3 * u 3 + w 0 * u 0 + w 1 * u 1 + w 2 * u 2) * hwu
  have hpos_sum : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    by_contra hle
    have h0 := sq_nonneg (w 0); have h1 := sq_nonneg (w 1); have h2 := sq_nonneg (w 2)
    have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hw1 : w 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hw2 : w 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hm : w 3 * u 3 = 0 := by rw [hw0, hw1, hw2] at hwu; linarith
    have hu3_ne : u 3 ≠ 0 := fun h ↦ by rw [h] at hu3_ge; norm_num at hu3_ge
    have hw3 : w 3 = 0 := (mul_eq_zero.mp hm).resolve_right hu3_ne
    exact hw (by ext i; fin_cases i <;> assumption)
  have hnn : 0 ≤ (w 0 * u 1 - w 1 * u 0) ^ 2 + (w 0 * u 2 - w 2 * u 0) ^ 2 +
      (w 1 * u 2 - w 2 * u 1) ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hu3_pos : 0 < u 3 ^ 2 := by linarith
  have hlhs_pos : 0 < u 3 ^ 2 * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2 - w 3 * w 3) := by linarith
  exact (mul_pos_iff_of_pos_left hu3_pos).mp hlhs_pos
/-- Lorentzian signature `(1, 1)` of `minkowski31Inner` on `normalSubspace z p` at each point of a
spacelike surface. -/
theorem IsSpacelikeSurfaceOn.exists_orthonormal_normalSubspace {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ u₁ ∈ normalSubspace z p, ∃ u₂ ∈ normalSubspace z p,
      minkowski31Inner u₁ u₁ = 1 ∧ minkowski31Inner u₂ u₂ = -1 ∧ minkowski31Inner u₁ u₂ = 0 := by
  have hΔ := hz.firstFundDisc_ne_zero hp
  let e₃ : Minkowski31 := ![0, 0, 0, 1]; let n := normalProj z p e₃
  have hn_mem : n ∈ normalSubspace z p := normalProj_mem_normalSubspace hΔ e₃
  have ht_mem : tangentProj z p e₃ ∈ tangentSubspace z p := tangentProj_mem_tangentSubspace z p e₃
  have hn_neg : minkowski31Inner n n < 0 := by
    have he₃_sq : minkowski31Inner e₃ e₃ = -1 := by simp [e₃]
    have horth := minkowski31Inner_tangent_normal_eq_zero ht_mem hn_mem
    have ht_nn := hz.minkowski31Inner_nonneg_of_mem_tangentSubspace hp ht_mem
    have hcalc : minkowski31Inner e₃ e₃ =
        minkowski31Inner (tangentProj z p e₃) (tangentProj z p e₃) + minkowski31Inner n n := by
      conv_lhs => rw [← tangentProj_add_normalProj z p e₃]
      rw [minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_add_right,
        horth, minkowski31Inner_comm n _, horth]; ring
    linarith
  let u₂ : Minkowski31 := (Real.sqrt (-minkowski31Inner n n))⁻¹ • n
  have hu₂_mem : u₂ ∈ normalSubspace z p := Submodule.smul_mem _ _ hn_mem
  have hu₂_sq : minkowski31Inner u₂ u₂ = -1 := by
    rw [minkowski31Inner_smul_left, minkowski31Inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt (neg_pos.mpr hn_neg).le, inv_neg, neg_mul, inv_mul_cancel₀ hn_neg.ne]
  let φ : normalSubspace z p →ₗ[ℝ] ℝ :=
    (minkowski31Bilin.flip u₂).comp (normalSubspace z p).subtype
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hr_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    rw [hz.finrank_normalSubspace hp] at hrk; omega
  obtain ⟨x, hx_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hker_pos
  let w : Minkowski31 := x.1.1
  have hwu₂ : minkowski31Inner w u₂ = 0 := LinearMap.mem_ker.mp x.2
  have hw_pos : 0 < minkowski31Inner w w :=
    minkowski31Inner_self_pos_of_orth_timelike hu₂_sq hwu₂
      (fun hw0 ↦ hx_ne (Subtype.ext (Subtype.ext hw0)))
  refine ⟨(Real.sqrt (minkowski31Inner w w))⁻¹ • w, Submodule.smul_mem _ _ x.1.2, u₂, hu₂_mem,
    ?_, hu₂_sq, ?_⟩
  · rw [minkowski31Inner_smul_left, minkowski31Inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
  · rw [minkowski31Inner_smul_left, hwu₂, mul_zero]
/-- Ambient directional derivative $\nabla'_X W(p) = X_1 W_u(p) + X_2 W_v(p)$. -/
noncomputable def ambientDeriv (W : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) : Minkowski31 :=
  X.1 • partialU W p + X.2 • partialV W p
/-- Definitional unfolding of `ambientDeriv`. -/
theorem ambientDeriv_def (W : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) :
    ambientDeriv W p X = X.1 • partialU W p + X.2 • partialV W p := rfl
/-- Induced tangential Levi-Civita covariant derivative $\nabla_X W = (\nabla'_X W)^\top$. -/
noncomputable def surfaceCovDeriv (z W : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) : Minkowski31 :=
  tangentProj z p (ambientDeriv W p X)
/-- Definitional unfolding of `surfaceCovDeriv`. -/
theorem surfaceCovDeriv_def (z W : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) :
    surfaceCovDeriv z W p X = tangentProj z p (ambientDeriv W p X) := rfl
/-- Normal-valued second fundamental tensor $\sigma(X, Y)$ of `z` at `p`. -/
noncomputable def secondFundForm (z : ℝ × ℝ → Minkowski31) (p X Y : ℝ × ℝ) : Minkowski31 :=
  (X.1 * Y.1) • normalProj z p (partialU (partialU z) p) +
    (X.1 * Y.2 + X.2 * Y.1) • normalProj z p (partialU (partialV z) p) +
    (X.2 * Y.2) • normalProj z p (partialV (partialV z) p)
/-- Definitional unfolding of `secondFundForm`. -/
theorem secondFundForm_def (z : ℝ × ℝ → Minkowski31) (p X Y : ℝ × ℝ) :
    secondFundForm z p X Y =
      (X.1 * Y.1) • normalProj z p (partialU (partialU z) p) +
        (X.1 * Y.2 + X.2 * Y.1) • normalProj z p (partialU (partialV z) p) +
        (X.2 * Y.2) • normalProj z p (partialV (partialV z) p) := rfl
/-- Symmetry $\sigma(X, Y) = \sigma(Y, X)$ of `secondFundForm`. -/
theorem secondFundForm_symm (z : ℝ × ℝ → Minkowski31) (p X Y : ℝ × ℝ) :
    secondFundForm z p X Y = secondFundForm z p Y X := by
  ext i; simp only [secondFundForm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Left additivity of `secondFundForm`. -/
theorem secondFundForm_add_left (z : ℝ × ℝ → Minkowski31) (p X₁ X₂ Y : ℝ × ℝ) :
    secondFundForm z p (X₁ + X₂) Y = secondFundForm z p X₁ Y + secondFundForm z p X₂ Y := by
  ext i; simp only [secondFundForm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Prod.fst_add, Prod.snd_add]; ring
/-- Right additivity of `secondFundForm`. -/
theorem secondFundForm_add_right (z : ℝ × ℝ → Minkowski31) (p X Y₁ Y₂ : ℝ × ℝ) :
    secondFundForm z p X (Y₁ + Y₂) = secondFundForm z p X Y₁ + secondFundForm z p X Y₂ := by
  rw [secondFundForm_symm, secondFundForm_add_left, secondFundForm_symm z p Y₁,
    secondFundForm_symm z p Y₂]
/-- Left scalar homogeneity of `secondFundForm`. -/
theorem secondFundForm_smul_left (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (c : ℝ) (X Y : ℝ × ℝ) :
    secondFundForm z p (c • X) Y = c • secondFundForm z p X Y := by
  ext i; simp only [secondFundForm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd]; ring
/-- Right scalar homogeneity of `secondFundForm`. -/
theorem secondFundForm_smul_right (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (c : ℝ) (X Y : ℝ × ℝ) :
    secondFundForm z p X (c • Y) = c • secondFundForm z p X Y := by
  rw [secondFundForm_symm, secondFundForm_smul_left, secondFundForm_symm]
/-- Bilinear expansion of `secondFundForm z p X Y` in standard coordinate vectors. -/
theorem secondFundForm_expand (z : ℝ × ℝ → Minkowski31) (p X Y : ℝ × ℝ) :
    secondFundForm z p X Y =
      (X.1 * Y.1) • secondFundForm z p (1, 0) (1, 0) +
        (X.1 * Y.2 + X.2 * Y.1) • secondFundForm z p (1, 0) (0, 1) +
        (X.2 * Y.2) • secondFundForm z p (0, 1) (0, 1) := by simp [secondFundForm_def]
/-- `secondFundForm` takes values in `normalSubspace z p` when `firstFundDisc z p ≠ 0`. -/
theorem secondFundForm_mem_normalSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (X Y : ℝ × ℝ) : secondFundForm z p X Y ∈ normalSubspace z p :=
  Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (normalProj_mem_normalSubspace hΔ _))
      (Submodule.smul_mem _ _ (normalProj_mem_normalSubspace hΔ _)))
    (Submodule.smul_mem _ _ (normalProj_mem_normalSubspace hΔ _))
/-- Normal projection of the ambient derivative of a smooth tangent field equals
`secondFundForm`. -/
theorem normalProj_ambientDeriv_tangentEmbed {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hz : IsSpacelikeSurfaceOn z D)
    (hY : ContDiffOn ℝ ∞ Y D) (hp : p ∈ D) (X : ℝ × ℝ) :
    normalProj z p (ambientDeriv (fun q ↦ tangentEmbed z q (Y q)) p X) =
      secondFundForm z p X (Y p) := by
  have hΔ := hz.firstFundDisc_ne_zero hp
  have hY1 : ContDiffOn ℝ ∞ (fun q ↦ (Y q).1) D := contDiff_fst.comp_contDiffOn hY
  have hY2 : ContDiffOn ℝ ∞ (fun q ↦ (Y q).2) D := contDiff_snd.comp_contDiffOn hY
  have hdU1 := differentiableAt_sliceU_of_contDiffOn hY1 hz.isOpen hp
  have hdU2 := differentiableAt_sliceU_of_contDiffOn hY2 hz.isOpen hp
  have hdV1 := differentiableAt_sliceV_of_contDiffOn hY1 hz.isOpen hp
  have hdV2 := differentiableAt_sliceV_of_contDiffOn hY2 hz.isOpen hp
  have hdzU_U := differentiableAt_sliceU_of_contDiffOn hz.contDiffOn_partialU hz.isOpen hp
  have hdzV_U := differentiableAt_sliceU_of_contDiffOn hz.contDiffOn_partialV hz.isOpen hp
  have hdzU_V := differentiableAt_sliceV_of_contDiffOn hz.contDiffOn_partialU hz.isOpen hp
  have hdzV_V := differentiableAt_sliceV_of_contDiffOn hz.contDiffOn_partialV hz.isOpen hp
  have hpU : partialU (fun q ↦ tangentEmbed z q (Y q)) p =
      partialU (fun q ↦ (Y q).1) p • partialU z p + (Y p).1 • partialU (partialU z) p +
        (partialU (fun q ↦ (Y q).2) p • partialV z p + (Y p).2 • partialU (partialV z) p) := by
    simp only [tangentEmbed_def]
    rw [partialU_add (hdU1.smul hdzU_U) (hdU2.smul hdzV_U),
      partialU_smul hdU1 hdzU_U, partialU_smul hdU2 hdzV_U]
  have hpV : partialV (fun q ↦ tangentEmbed z q (Y q)) p =
      partialV (fun q ↦ (Y q).1) p • partialU z p + (Y p).1 • partialV (partialU z) p +
        (partialV (fun q ↦ (Y q).2) p • partialV z p + (Y p).2 • partialV (partialV z) p) := by
    simp only [tangentEmbed_def]
    rw [partialV_add (hdV1.smul hdzU_V) (hdV2.smul hdzV_V),
      partialV_smul hdV1 hdzU_V, partialV_smul hdV2 hdzV_V]
  have hnU : normalProj z p (partialU z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z p (1, 0))
  have hnV : normalProj z p (partialV z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z p (0, 1))
  rw [ambientDeriv_def, hpU, hpV,
    (partialU_partialV_eq_partialV_partialU hz.contDiffOn hz.isOpen hp).symm]
  simp only [map_add, map_smul, hnU, hnV, smul_zero, zero_add, secondFundForm_def]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Gauss formula $\nabla'_X Y = \nabla_X Y + \sigma(X, Y)$ along a spacelike surface `z`. -/
theorem gauss_formula {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {Y : ℝ × ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} (hz : IsSpacelikeSurfaceOn z D) (hY : ContDiffOn ℝ ∞ Y D) (hp : p ∈ D)
    (X : ℝ × ℝ) :
    ambientDeriv (fun q ↦ tangentEmbed z q (Y q)) p X =
      surfaceCovDeriv z (fun q ↦ tangentEmbed z q (Y q)) p X + secondFundForm z p X (Y p) := by
  rw [surfaceCovDeriv_def, ← normalProj_ambientDeriv_tangentEmbed hz hY hp X,
    tangentProj_add_normalProj]
/-- Pointwise Weingarten shape operator $A_{\xi_0} X \in T_p M^2$ associated to `ξ₀`. -/
noncomputable def shapeOpAt (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (ξ₀ : Minkowski31)
    (X : ℝ × ℝ) : Minkowski31 :=
  let b₁ := minkowski31Inner (secondFundForm z p X (1, 0)) ξ₀
  let b₂ := minkowski31Inner (secondFundForm z p X (0, 1)) ξ₀
  ((firstFundG z p * b₁ - firstFundF z p * b₂) / firstFundDisc z p) • partialU z p +
    ((-firstFundF z p * b₁ + firstFundE z p * b₂) / firstFundDisc z p) • partialV z p
/-- Definitional unfolding of `shapeOpAt`. -/
theorem shapeOpAt_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (ξ₀ : Minkowski31) (X : ℝ × ℝ) :
    shapeOpAt z p ξ₀ X =
      (((firstFundG z p * minkowski31Inner (secondFundForm z p X (1, 0)) ξ₀ -
          firstFundF z p * minkowski31Inner (secondFundForm z p X (0, 1)) ξ₀) /
            firstFundDisc z p) • partialU z p +
        ((-firstFundF z p * minkowski31Inner (secondFundForm z p X (1, 0)) ξ₀ +
            firstFundE z p * minkowski31Inner (secondFundForm z p X (0, 1)) ξ₀) /
              firstFundDisc z p) • partialV z p) := rfl
/-- `shapeOpAt z p ξ₀ X` always lies in `tangentSubspace z p`. -/
theorem shapeOpAt_mem_tangentSubspace (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (ξ₀ : Minkowski31)
    (X : ℝ × ℝ) : shapeOpAt z p ξ₀ X ∈ tangentSubspace z p :=
  tangentEmbed_mem_tangentSubspace z p
    ((firstFundG z p * minkowski31Inner (secondFundForm z p X (1, 0)) ξ₀ -
        firstFundF z p * minkowski31Inner (secondFundForm z p X (0, 1)) ξ₀) / firstFundDisc z p,
     (-firstFundF z p * minkowski31Inner (secondFundForm z p X (1, 0)) ξ₀ +
        firstFundE z p * minkowski31Inner (secondFundForm z p X (0, 1)) ξ₀) / firstFundDisc z p)
/-- Shape-operator duality $\langle A_{\xi_0} X, Y \rangle = \langle \sigma(X, Y), \xi_0 \rangle$
when `firstFundDisc z p ≠ 0`. -/
theorem minkowski31Inner_shapeOpAt_tangentEmbed {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (ξ₀ : Minkowski31) (X Y : ℝ × ℝ) :
    minkowski31Inner (shapeOpAt z p ξ₀ X) (tangentEmbed z p Y) =
      minkowski31Inner (secondFundForm z p X Y) ξ₀ := by
  have hy : Y = Y.1 • (1, 0) + Y.2 • (0, 1) := by ext <;> simp
  conv_rhs => rw [hy, secondFundForm_add_right, secondFundForm_smul_right,
    secondFundForm_smul_right, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    minkowski31Inner_smul_left]
  rw [shapeOpAt_def, tangentEmbed_def, minkowski31Inner_add_right, minkowski31Inner_smul_right,
    minkowski31Inner_smul_right, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    minkowski31Inner_smul_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    minkowski31Inner_smul_left, ← firstFundE_def, ← firstFundF_def, ← firstFundG_def,
    firstFundF_symm]
  have hEq : firstFundE z p * firstFundG z p - firstFundF z p ^ 2 = firstFundDisc z p := rfl
  field_simp [hΔ]
  linear_combination
    (Y.1 * minkowski31Inner (secondFundForm z p X (1, 0)) ξ₀ +
      Y.2 * minkowski31Inner (secondFundForm z p X (0, 1)) ξ₀) * hEq
/-- Normal connection $D_X \xi = (\nabla'_X \xi)^\perp$ along `z`. -/
noncomputable def normalConnDeriv (z ξ : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) : Minkowski31 :=
  normalProj z p (ambientDeriv ξ p X)
/-- Definitional unfolding of `normalConnDeriv`. -/
theorem normalConnDeriv_def (z ξ : ℝ × ℝ → Minkowski31) (p X : ℝ × ℝ) :
    normalConnDeriv z ξ p X = normalProj z p (ambientDeriv ξ p X) := rfl
/-- `normalConnDeriv z ξ p X` belongs to `normalSubspace z p` when `firstFundDisc z p ≠ 0`. -/
theorem normalConnDeriv_mem_normalSubspace {z ξ : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (X : ℝ × ℝ) : normalConnDeriv z ξ p X ∈ normalSubspace z p :=
  normalProj_mem_normalSubspace hΔ _
/-- Weingarten formula $\nabla'_X \xi = -A_{\xi(p)} X + D_X \xi$ for a smooth normal field `ξ`. -/
theorem weingarten_formula {z ξ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hz : IsSpacelikeSurfaceOn z D) (hξ : ContDiffOn ℝ ∞ ξ D)
    (hξn : ∀ q ∈ D, ξ q ∈ normalSubspace z q) (hp : p ∈ D) (X : ℝ × ℝ) :
    ambientDeriv ξ p X = -shapeOpAt z p (ξ p) X + normalConnDeriv z ξ p X := by
  have hξp := hξn p hp
  have hdξU := differentiableAt_sliceU_of_contDiffOn hξ hz.isOpen hp
  have hdξV := differentiableAt_sliceV_of_contDiffOn hξ hz.isOpen hp
  have hdzU_U := differentiableAt_sliceU_of_contDiffOn hz.contDiffOn_partialU hz.isOpen hp
  have hdzV_U := differentiableAt_sliceU_of_contDiffOn hz.contDiffOn_partialV hz.isOpen hp
  have hdzU_V := differentiableAt_sliceV_of_contDiffOn hz.contDiffOn_partialU hz.isOpen hp
  have hdzV_V := differentiableAt_sliceV_of_contDiffOn hz.contDiffOn_partialV hz.isOpen hp
  have heqU : (fun q ↦ minkowski31Inner (ξ q) (partialU z q)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hz.isOpen.mem_nhds hp] with q hq using (hξn q hq).1
  have heqV : (fun q ↦ minkowski31Inner (ξ q) (partialV z q)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hz.isOpen.mem_nhds hp] with q hq using (hξn q hq).2
  have h0_UU : minkowski31Inner (partialU ξ p) (partialU z p) +
      minkowski31Inner (ξ p) (partialU (partialU z) p) = 0 := by
    rw [← partialU_minkowski31Inner hdξU hdzU_U, EventuallyEq.partialU_eq heqU, partialU_zero]
  have h0_VU : minkowski31Inner (partialV ξ p) (partialU z p) +
      minkowski31Inner (ξ p) (partialU (partialV z) p) = 0 := by
    rw [(partialU_partialV_eq_partialV_partialU hz.contDiffOn hz.isOpen hp),
      ← partialV_minkowski31Inner hdξV hdzU_V, EventuallyEq.partialV_eq heqU, partialV_zero]
  have h0_UV : minkowski31Inner (partialU ξ p) (partialV z p) +
      minkowski31Inner (ξ p) (partialU (partialV z) p) = 0 := by
    rw [← partialU_minkowski31Inner hdξU hdzV_U, EventuallyEq.partialU_eq heqV, partialU_zero]
  have h0_VV : minkowski31Inner (partialV ξ p) (partialV z p) +
      minkowski31Inner (ξ p) (partialV (partialV z) p) = 0 := by
    rw [← partialV_minkowski31Inner hdξV hdzV_V, EventuallyEq.partialV_eq heqV, partialV_zero]
  have hni : ∀ w, minkowski31Inner (normalProj z p w) (ξ p) = minkowski31Inner (ξ p) w := fun w ↦ by
    rw [normalProj_apply, minkowski31Inner_sub_left,
      minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p w) hξp,
      sub_zero, minkowski31Inner_comm]
  have hb1 : minkowski31Inner (ambientDeriv ξ p X) (partialU z p) =
      -minkowski31Inner (secondFundForm z p X (1, 0)) (ξ p) := by
    simp only [ambientDeriv_def, secondFundForm_def, mul_one, mul_zero, add_zero, zero_add,
      zero_smul, minkowski31Inner_add_left, minkowski31Inner_smul_left, hni]
    linear_combination X.1 * h0_UU + X.2 * h0_VU
  have hb2 : minkowski31Inner (ambientDeriv ξ p X) (partialV z p) =
      -minkowski31Inner (secondFundForm z p X (0, 1)) (ξ p) := by
    simp only [ambientDeriv_def, secondFundForm_def, mul_one, mul_zero, add_zero, zero_add,
      zero_smul, minkowski31Inner_add_left, minkowski31Inner_smul_left, hni]
    linear_combination X.1 * h0_UV + X.2 * h0_VV
  have ht : tangentProj z p (ambientDeriv ξ p X) = -shapeOpAt z p (ξ p) X := by
    rw [tangentProj_apply, hb1, hb2, shapeOpAt_def]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [normalConnDeriv_def, ← ht, tangentProj_add_normalProj]
/-- Mean curvature vector field $H = \frac{1}{2} \mathrm{tr}\,\sigma$. -/
noncomputable def meanCurvatureVec (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  (2 * firstFundDisc z p)⁻¹ •
    (firstFundG z p • secondFundForm z p (1, 0) (1, 0) -
      (2 * firstFundF z p) • secondFundForm z p (1, 0) (0, 1) +
      firstFundE z p • secondFundForm z p (0, 1) (0, 1))
/-- Definitional unfolding of `meanCurvatureVec`. -/
theorem meanCurvatureVec_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    meanCurvatureVec z p =
      (2 * firstFundDisc z p)⁻¹ •
        (firstFundG z p • secondFundForm z p (1, 0) (1, 0) -
          (2 * firstFundF z p) • secondFundForm z p (1, 0) (0, 1) +
          firstFundE z p • secondFundForm z p (0, 1) (0, 1)) := rfl
/-- `meanCurvatureVec z p` belongs to `normalSubspace z p` when `firstFundDisc z p ≠ 0`. -/
theorem meanCurvatureVec_mem_normalSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) : meanCurvatureVec z p ∈ normalSubspace z p := by
  rw [meanCurvatureVec_def]
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) <;>
    exact Submodule.smul_mem _ _ (secondFundForm_mem_normalSubspace hΔ _ _)
private lemma contDiffOn_normalProj_comp {z W : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (hW : ContDiffOn ℝ ∞ W D) :
    ContDiffOn ℝ ∞ (fun p ↦ normalProj z p (W p)) D := by
  have h1 := ContDiffOn.minkowski31Inner hW hz.contDiffOn_partialU
  have h2 := ContDiffOn.minkowski31Inner hW hz.contDiffOn_partialV
  have hΔ : ∀ p ∈ D, firstFundDisc z p ≠ 0 := fun p hp ↦ hz.firstFundDisc_ne_zero hp
  have hc1 := ((hz.contDiffOn_firstFundG.mul h1).sub (hz.contDiffOn_firstFundF.mul h2)).div
    hz.contDiffOn_firstFundDisc hΔ
  have hc2 := ((hz.contDiffOn_firstFundF.neg.mul h1).add (hz.contDiffOn_firstFundE.mul h2)).div
    hz.contDiffOn_firstFundDisc hΔ
  exact (hW.sub ((hc1.smul hz.contDiffOn_partialU).add (hc2.smul hz.contDiffOn_partialV))).congr
    fun p _ ↦ by simp [normalProj_apply, tangentProj_apply]
/-- Smoothness of `secondFundForm z · X Y` on `D` for constant `X, Y`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_secondFundForm {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) (X Y : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p ↦ secondFundForm z p X Y) D :=
  (((contDiffOn_const (c := X.1 * Y.1)).smul
      (contDiffOn_normalProj_comp hz (ContDiffOn.partialU hz.contDiffOn_partialU hz.isOpen))).add
    ((contDiffOn_const (c := X.1 * Y.2 + X.2 * Y.1)).smul
      (contDiffOn_normalProj_comp hz (ContDiffOn.partialU hz.contDiffOn_partialV hz.isOpen)))).add
    ((contDiffOn_const (c := X.2 * Y.2)).smul
      (contDiffOn_normalProj_comp hz (ContDiffOn.partialV hz.contDiffOn_partialV hz.isOpen)))
/-- Smoothness of `meanCurvatureVec z` on `D` for a spacelike surface. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_meanCurvatureVec {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) :
    ContDiffOn ℝ ∞ (meanCurvatureVec z) D := by
  have hinv := ((contDiffOn_const (c := (2 : ℝ))).mul hz.contDiffOn_firstFundDisc).inv
    fun p hp ↦ mul_ne_zero two_ne_zero (hz.firstFundDisc_ne_zero hp)
  have hsum := ((hz.contDiffOn_firstFundG.smul (hz.contDiffOn_secondFundForm (1, 0) (1, 0))).sub
    (((contDiffOn_const (c := (2 : ℝ))).mul hz.contDiffOn_firstFundF).smul
      (hz.contDiffOn_secondFundForm (1, 0) (0, 1)))).add
    (hz.contDiffOn_firstFundE.smul (hz.contDiffOn_secondFundForm (0, 1) (0, 1)))
  exact (hinv.smul hsum).congr fun _ _ ↦ rfl
/-- Orthonormal-trace formula $H(p) = \frac{1}{2}(\sigma(X, X) + \sigma(Y, Y))$ for any tangent
coordinate pair `X, Y : ℝ × ℝ` whose embedded tangent vectors are orthonormal at `p`. -/
theorem meanCurvatureVec_eq_of_orthonormal {z : ℝ × ℝ → Minkowski31} {p X Y : ℝ × ℝ}
    (hXX : minkowski31Inner (tangentEmbed z p X) (tangentEmbed z p X) = 1)
    (hYY : minkowski31Inner (tangentEmbed z p Y) (tangentEmbed z p Y) = 1)
    (hXY : minkowski31Inner (tangentEmbed z p X) (tangentEmbed z p Y) = 0) :
    meanCurvatureVec z p = (2 : ℝ)⁻¹ • (secondFundForm z p X X + secondFundForm z p Y Y) := by
  rw [minkowski31Inner_tangentEmbed] at hXX hYY hXY
  set E := firstFundE z p; set F := firstFundF z p
  set G := firstFundG z p; set Δ := firstFundDisc z p
  have hΔ_def : Δ = E * G - F ^ 2 := rfl
  let d := X.1 * Y.2 - X.2 * Y.1
  have hdet : Δ * d ^ 2 = 1 := by
    dsimp only [d]; rw [hΔ_def]
    linear_combination (X.1 * X.1 * E + (X.1 * X.2 + X.2 * X.1) * F + X.2 * X.2 * G) * hYY +
      hXX - (X.1 * Y.1 * E + (X.1 * Y.2 + X.2 * Y.1) * F + X.2 * Y.2 * G) * hXY
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hdet; norm_num at hdet
  have hcG : G * d ^ 2 = X.1 ^ 2 + Y.1 ^ 2 := by
    dsimp only [d]; linear_combination Y.1 ^ 2 * hXX - 2 * X.1 * Y.1 * hXY + X.1 ^ 2 * hYY
  have hcF : -F * d ^ 2 = X.1 * X.2 + Y.1 * Y.2 := by
    dsimp only [d]
    linear_combination Y.1 * Y.2 * hXX - (X.1 * Y.2 + X.2 * Y.1) * hXY + X.1 * X.2 * hYY
  have hcE : E * d ^ 2 = X.2 ^ 2 + Y.2 ^ 2 := by
    dsimp only [d]; linear_combination Y.2 ^ 2 * hXX - 2 * X.2 * Y.2 * hXY + X.2 ^ 2 * hYY
  have h1 : X.1 * X.1 + Y.1 * Y.1 = G / Δ := by
    rw [eq_div_iff hΔ_ne]; linear_combination Δ * hcG.symm + G * hdet
  have h2 : (X.1 * X.2 + X.2 * X.1) + (Y.1 * Y.2 + Y.2 * Y.1) = 2 * (-F / Δ) := by
    have h2' : X.1 * X.2 + Y.1 * Y.2 = -F / Δ := by
      rw [eq_div_iff hΔ_ne]; linear_combination Δ * hcF.symm - F * hdet
    linear_combination 2 * h2'
  have h3 : X.2 * X.2 + Y.2 * Y.2 = E / Δ := by
    rw [eq_div_iff hΔ_ne]; linear_combination Δ * hcE.symm + E * hdet
  rw [secondFundForm_expand z p X X, secondFundForm_expand z p Y Y, meanCurvatureVec_def]
  ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  calc (2 * Δ)⁻¹ * (G * secondFundForm z p (1, 0) (1, 0) i -
        2 * F * secondFundForm z p (1, 0) (0, 1) i + E * secondFundForm z p (0, 1) (0, 1) i)
    _ = 2⁻¹ * ((G / Δ) * secondFundForm z p (1, 0) (1, 0) i +
          (2 * (-F / Δ)) * secondFundForm z p (1, 0) (0, 1) i +
          (E / Δ) * secondFundForm z p (0, 1) (0, 1) i) := by field_simp [hΔ_ne]; ring
    _ = _ := by rw [← h1, ← h2, ← h3]; ring
/-- A spacelike surface `z` on `D` is minimal if `meanCurvatureVec z p = 0` for all `p ∈ D`. -/
def IsMinimalSurfaceOn (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) : Prop :=
  IsSpacelikeSurfaceOn z D ∧ ∀ p ∈ D, meanCurvatureVec z p = 0
/-- Definitional unfolding of `IsMinimalSurfaceOn`. -/
theorem isMinimalSurfaceOn_def (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    IsMinimalSurfaceOn z D = (IsSpacelikeSurfaceOn z D ∧ ∀ p ∈ D, meanCurvatureVec z p = 0) := rfl
@[simp, grind =] theorem isMinimalSurfaceOn_iff {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} :
    IsMinimalSurfaceOn z D ↔ IsSpacelikeSurfaceOn z D ∧ ∀ p ∈ D, meanCurvatureVec z p = 0 :=
  Iff.rfl
/-- A spacelike surface `z` on `D` is marginally trapped (quasi-minimal) if its mean curvature
vector is lightlike (`H ≠ 0` and `⟨H, H⟩ = 0`) at every `p ∈ D`. -/
def IsMarginallyTrappedOn (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) : Prop :=
  IsSpacelikeSurfaceOn z D ∧
    ∀ p ∈ D, meanCurvatureVec z p ≠ 0 ∧
      minkowski31Inner (meanCurvatureVec z p) (meanCurvatureVec z p) = 0
/-- Definitional unfolding of `IsMarginallyTrappedOn`. -/
theorem isMarginallyTrappedOn_def (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    IsMarginallyTrappedOn z D =
      (IsSpacelikeSurfaceOn z D ∧
        ∀ p ∈ D, meanCurvatureVec z p ≠ 0 ∧
          minkowski31Inner (meanCurvatureVec z p) (meanCurvatureVec z p) = 0) := rfl
@[simp, grind =] theorem isMarginallyTrappedOn_iff {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} :
    IsMarginallyTrappedOn z D ↔
      IsSpacelikeSurfaceOn z D ∧
        ∀ p ∈ D, meanCurvatureVec z p ≠ 0 ∧
          minkowski31Inner (meanCurvatureVec z p) (meanCurvatureVec z p) = 0 := Iff.rfl

end SpacelikeSurface

end Papers.arxiv_2605_08367
