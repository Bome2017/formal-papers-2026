module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.VectorBundle.Riemannian.Basic

import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Pullback

/-!
# Core Definitions for Hyperbolic Vector Bundle Automorphisms and Hölder Linearization

This module defines the foundational objects and predicates for the Hartman–Grobman theorem on
continuous and smooth vector bundles over compact metric bases (`arXiv:2607.26603`, Section 1):

- Continuous bundle norms (`IsBundleNorm`, `IsContinuousBundleNorm`), uniform equivalence
  (`IsUniformlyEquivBundleNorms`), and the canonical Riemannian fiber norm
  (`riemannianBundleNorm`).
- Continuous bundle maps (`IsContinuousBundleMap`), fiberwise transport along base equalities
  (`bundleFiberTransport`), backward inverse step (`bundleInvStep`), and forward/backward bundle
  iterates (`bundleFwdIter`, `bundleBwdIter`).
- Hyperbolic vector bundle automorphisms (`IsHyperbolicBundleAutoWith`, `IsHyperbolicBundleAuto`),
  adapted splitting norms (`IsAdaptedBundleNorm`, `IsMaxSplittingNorm`), and uniform two-sided
  fiber bounds (`HasTwoSidedBundleBounds`).
- Admissible Lipschitz-bounded perturbations `C^{0,1}_b(E; \delta)` (`IsAdmissiblePerturbation`,
  `bundlePerturbationBound`), fiberwise and basewise Hölder conditions (`IsFiberHolder`,
  `IsBaseHolderAuto`, `IsBaseHolderFiberMap`), and bundle conjugacies covering the identity
  (`IsConjugacyOverId`).

All declarations live in `namespace Papers.arxiv_2607_26603`.

## Main declarations

- `IsBundleNorm`, `IsContinuousBundleNorm`, `IsUniformlyEquivBundleNorms`, `riemannianBundleNorm`
- `bundleFiberTransport`, `bundleInvStep`, `bundleFwdIter`, `bundleBwdIter`,
  `continuous_bundleInvStep`
- `IsHyperbolicBundleAutoWith`, `IsHyperbolicBundleAuto`, `IsAdaptedBundleNorm`,
  `IsMaxSplittingNorm`, `HasTwoSidedBundleBounds`
- `IsAdmissiblePerturbation`, `bundlePerturbationBound`, `IsFiberHolder`, `IsFiberBounded`,
  `IsConjugacyOverId`, `IsLinearTrivCover`, `IsBiLipschitzHomeomorph`, `IsBaseHolderAuto`,
  `IsBaseHolderFiberMap`, `IsLocalBaseHolderFiberMap`

## Source correspondence

- Section 1 (`arXiv:2607.26603`, lines 164–258): continuous Riemannian bundle setup, hyperbolic
  bundle automorphisms, adapted norm conditions (1.2)–(1.3), two-sided bounds (repaired form of
  the unnumbered display at line 208), perturbation class `C^{0,1}_b(E; \delta)` (`B_\phi` in
  (1.4)), fiberwise Hölder regularity, and basewise Hölder conditions (1.7)–(1.8).

## Formalization Notes

- Line 208 in `arXiv:2607.26603` defines `\ell` as a lower bound on `\sup_x \|A_x\|` rather than
  a fiberwise lower norm bound `\ell \|v\|_x^* \le \|A_x(v)\|_{f(x)}^*`; see
  `README.md#formalization-notes`. Here `HasTwoSidedBundleBounds` formalizes the repaired
  two-sided fiberwise bound.
-/

@[expose] public section

open Bundle Function Set Topology
open scoped Topology

namespace Papers.arxiv_2607_26603

section FiberTransport

variable {X : Type*} (E : X → Type*)

/-- Continuous linear equivalence between two fibers `E x` and `E y` along an equality
`h : x = y`. -/
def bundleFiberTransport [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {x y : X} (h : x = y) : E x ≃L[ℝ] E y :=
  h ▸ ContinuousLinearEquiv.refl ℝ (E x)

@[simp]
lemma bundleFiberTransport_rfl [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (x : X) (v : E x) :
    bundleFiberTransport E (rfl : x = x) v = v :=
  rfl

@[simp]
lemma norm_bundleFiberTransport [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    {x y : X} (h : x = y) (v : E x) :
    ‖bundleFiberTransport E h v‖ = ‖v‖ := by
  subst h
  rfl

@[simp]
lemma bundleFiberTransport_symm_apply [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {x y : X} (h : x = y) (w : E y) :
    (bundleFiberTransport E h).symm w = bundleFiberTransport E h.symm w := by
  subst h
  rfl

@[simp]
lemma bundleFiberTransport_trans [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {x y z : X} (h₁ : x = y) (h₂ : y = z) (v : E x) :
    bundleFiberTransport E h₂ (bundleFiberTransport E h₁ v) =
      bundleFiberTransport E (h₁.trans h₂) v := by
  subst h₁ h₂
  rfl

lemma totalSpace_mk_bundleFiberTransport {F : Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    {a b : X} (hab : a = b) (u : E a) :
    (⟨b, bundleFiberTransport E hab u⟩ : TotalSpace F E) = ⟨a, u⟩ := by
  subst hab
  rfl

end FiberTransport

section BundleNorms

variable {X : Type*} {F : Type*} {E : X → Type*}

/-- Fiberwise norm axioms for `nrm : ∀ x : X, E x → ℝ`: nonnegativity, definiteness,
absolute `ℝ`-homogeneity, and the triangle inequality on every fiber `E x`. -/
def IsBundleNorm [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (nrm : ∀ x : X, E x → ℝ) : Prop :=
  (∀ (x : X) (v : E x), 0 ≤ nrm x v) ∧
    (∀ (x : X) (v : E x), nrm x v = 0 → v = 0) ∧
    (∀ (x : X) (c : ℝ) (v : E x), nrm x (c • v) = |c| * nrm x v) ∧
    (∀ (x : X) (u v : E x), nrm x (u + v) ≤ nrm x u + nrm x v)

lemma isBundleNorm_def [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (nrm : ∀ x : X, E x → ℝ) :
    IsBundleNorm nrm =
      ((∀ (x : X) (v : E x), 0 ≤ nrm x v) ∧
        (∀ (x : X) (v : E x), nrm x v = 0 → v = 0) ∧
        (∀ (x : X) (c : ℝ) (v : E x), nrm x (c • v) = |c| * nrm x v) ∧
        (∀ (x : X) (u v : E x), nrm x (u + v) ≤ nrm x u + nrm x v)) :=
  rfl

@[simp, grind =]
lemma isBundleNorm_iff [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    {nrm : ∀ x : X, E x → ℝ} :
    IsBundleNorm nrm ↔
      (∀ (x : X) (v : E x), 0 ≤ nrm x v) ∧
        (∀ (x : X) (v : E x), nrm x v = 0 → v = 0) ∧
        (∀ (x : X) (c : ℝ) (v : E x), nrm x (c • v) = |c| * nrm x v) ∧
        (∀ (x : X) (u v : E x), nrm x (u + v) ≤ nrm x u + nrm x v) :=
  Iff.rfl

section IsBundleNormAPI

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {nrm : ∀ x : X, E x → ℝ}
  (hnrm : IsBundleNorm nrm)

include hnrm

lemma IsBundleNorm.nonneg (x : X) (v : E x) : 0 ≤ nrm x v :=
  hnrm.1 x v

lemma IsBundleNorm.eq_zero_of_map_eq_zero {x : X} {v : E x} (hv : nrm x v = 0) : v = 0 :=
  hnrm.2.1 x v hv

lemma IsBundleNorm.smul (x : X) (c : ℝ) (v : E x) : nrm x (c • v) = |c| * nrm x v :=
  hnrm.2.2.1 x c v

lemma IsBundleNorm.add_le (x : X) (u v : E x) : nrm x (u + v) ≤ nrm x u + nrm x v :=
  hnrm.2.2.2 x u v

lemma IsBundleNorm.zero (x : X) : nrm x 0 = 0 := by
  simpa using hnrm.smul x 0 0

lemma IsBundleNorm.eq_zero_iff {x : X} {v : E x} : nrm x v = 0 ↔ v = 0 :=
  ⟨hnrm.eq_zero_of_map_eq_zero, fun hv ↦ hv ▸ hnrm.zero x⟩

lemma IsBundleNorm.pos_of_ne_zero {x : X} {v : E x} (hv : v ≠ 0) : 0 < nrm x v :=
  lt_of_le_of_ne (hnrm.nonneg x v) (Ne.symm (mt hnrm.eq_zero_of_map_eq_zero hv))

lemma IsBundleNorm.neg (x : X) (v : E x) : nrm x (-v) = nrm x v := by
  simpa using hnrm.smul x (-1) v

lemma IsBundleNorm.sub_le (x : X) (u v : E x) : nrm x (u - v) ≤ nrm x u + nrm x v := by
  rw [sub_eq_add_neg, ← hnrm.neg x v]
  exact hnrm.add_le x u (-v)

lemma IsBundleNorm.abs_sub_le (x : X) (u v : E x) : |nrm x u - nrm x v| ≤ nrm x (u - v) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := hnrm.add_le x (u - v) v
    rw [sub_add_cancel] at h
    linarith
  · have h := hnrm.add_le x (v - u) u
    rw [sub_add_cancel, show v - u = -(u - v) by abel, hnrm.neg] at h
    linarith

lemma IsBundleNorm.sum_le {ι : Type*} (s : Finset ι) (x : X) (f : ι → E x) :
    nrm x (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hnrm.zero x]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hnrm.add_le x (f a) _).trans (add_le_add le_rfl ih)

/-- Bundled `AddGroupNorm (E x)` induced on fiber `x` by a bundle norm. -/
def IsBundleNorm.toAddGroupNorm (x : X) : AddGroupNorm (E x) where
  toFun := nrm x
  map_zero' := hnrm.zero x
  add_le' := hnrm.add_le x
  neg' := hnrm.neg x
  eq_zero_of_map_eq_zero' _ := hnrm.eq_zero_of_map_eq_zero

end IsBundleNormAPI

/-- A continuous bundle norm on `E → X` is a fiberwise norm that is jointly continuous on the
total space `TotalSpace F E`. -/
def IsContinuousBundleNorm (F : Type*) (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] (nrm : ∀ x : X, E x → ℝ) : Prop :=
  IsBundleNorm nrm ∧ Continuous (fun p : TotalSpace F E ↦ nrm p.proj p.2)

lemma isContinuousBundleNorm_def (F : Type*) (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] (nrm : ∀ x : X, E x → ℝ) :
    IsContinuousBundleNorm F E nrm =
      (IsBundleNorm nrm ∧ Continuous (fun p : TotalSpace F E ↦ nrm p.proj p.2)) :=
  rfl

@[simp, grind =]
lemma isContinuousBundleNorm_iff {F : Type*} {E : X → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    {nrm : ∀ x : X, E x → ℝ} :
    IsContinuousBundleNorm F E nrm ↔
      IsBundleNorm nrm ∧ Continuous (fun p : TotalSpace F E ↦ nrm p.proj p.2) :=
  Iff.rfl

/-- Uniform equivalence of two fiberwise norms `nrm₁, nrm₂` over `X`. -/
def IsUniformlyEquivBundleNorms (E : X → Type*) (nrm₁ nrm₂ : ∀ x : X, E x → ℝ) : Prop :=
  ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
    ∀ (x : X) (v : E x), r₁ * nrm₁ x v ≤ nrm₂ x v ∧ nrm₂ x v ≤ r₂ * nrm₁ x v

lemma isUniformlyEquivBundleNorms_def (E : X → Type*) (nrm₁ nrm₂ : ∀ x : X, E x → ℝ) :
    IsUniformlyEquivBundleNorms E nrm₁ nrm₂ =
      (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
        ∀ (x : X) (v : E x), r₁ * nrm₁ x v ≤ nrm₂ x v ∧ nrm₂ x v ≤ r₂ * nrm₁ x v) :=
  rfl

@[simp, grind =]
lemma isUniformlyEquivBundleNorms_iff {E : X → Type*} {nrm₁ nrm₂ : ∀ x : X, E x → ℝ} :
    IsUniformlyEquivBundleNorms E nrm₁ nrm₂ ↔
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
        ∀ (x : X) (v : E x), r₁ * nrm₁ x v ≤ nrm₂ x v ∧ nrm₂ x v ≤ r₂ * nrm₁ x v :=
  Iff.rfl

lemma IsUniformlyEquivBundleNorms.refl (E : X → Type*) (nrm : ∀ x : X, E x → ℝ) :
    IsUniformlyEquivBundleNorms E nrm nrm :=
  ⟨1, 1, one_pos, one_pos, fun x v ↦ by simp⟩

lemma IsUniformlyEquivBundleNorms.symm {E : X → Type*} {nrm₁ nrm₂ : ∀ x : X, E x → ℝ}
    (h : IsUniformlyEquivBundleNorms E nrm₁ nrm₂) :
    IsUniformlyEquivBundleNorms E nrm₂ nrm₁ := by
  rcases h with ⟨r₁, r₂, hr₁, hr₂, hle⟩
  refine ⟨r₂⁻¹, r₁⁻¹, inv_pos.mpr hr₂, inv_pos.mpr hr₁, fun x v ↦ ?_⟩
  have hx := hle x v
  constructor
  · rw [inv_mul_le_iff₀ hr₂]
    linarith [hx.2]
  · rw [le_inv_mul_iff₀ hr₁]
    linarith [hx.1]

lemma IsUniformlyEquivBundleNorms.trans {E : X → Type*} {nrm₁ nrm₂ nrm₃ : ∀ x : X, E x → ℝ}
    (h₁₂ : IsUniformlyEquivBundleNorms E nrm₁ nrm₂)
    (h₂₃ : IsUniformlyEquivBundleNorms E nrm₂ nrm₃) :
    IsUniformlyEquivBundleNorms E nrm₁ nrm₃ := by
  rcases h₁₂ with ⟨a₁, a₂, ha₁, ha₂, h12⟩
  rcases h₂₃ with ⟨b₁, b₂, hb₁, hb₂, h23⟩
  refine ⟨b₁ * a₁, b₂ * a₂, mul_pos hb₁ ha₁, mul_pos hb₂ ha₂, fun x v ↦ ?_⟩
  constructor
  · calc (b₁ * a₁) * nrm₁ x v = b₁ * (a₁ * nrm₁ x v) := mul_assoc _ _ _
      _ ≤ b₁ * nrm₂ x v := mul_le_mul_of_nonneg_left (h12 x v).1 hb₁.le
      _ ≤ nrm₃ x v := (h23 x v).1
  · calc nrm₃ x v ≤ b₂ * nrm₂ x v := (h23 x v).2
      _ ≤ b₂ * (a₂ * nrm₁ x v) := mul_le_mul_of_nonneg_left (h12 x v).2 hb₂.le
      _ = (b₂ * a₂) * nrm₁ x v := (mul_assoc _ _ _).symm

/-- Canonical fiber norm induced by the Riemannian bundle structure on `E`. -/
def riemannianBundleNorm (E : X → Type*) [∀ x, NormedAddCommGroup (E x)]
    (x : X) (v : E x) : ℝ :=
  ‖v‖

@[simp, grind =]
lemma riemannianBundleNorm_apply (E : X → Type*) [∀ x, NormedAddCommGroup (E x)]
    (x : X) (v : E x) : riemannianBundleNorm E x v = ‖v‖ :=
  rfl

/-- The Riemannian fiber norm is a continuous bundle norm on any continuous Riemannian
vector bundle. -/
theorem isContinuousBundleNorm_riemannian [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] :
    IsContinuousBundleNorm F E (riemannianBundleNorm E) := by
  refine ⟨⟨fun x v ↦ norm_nonneg v, fun x v hv ↦ norm_eq_zero.mp hv, ?_, ?_⟩, ?_⟩
  · intro x c v
    simpa only [riemannianBundleNorm_apply, Real.norm_eq_abs] using norm_smul c v
  · intro x u v
    exact norm_add_le u v
  · simpa only [riemannianBundleNorm] using TauCeti.continuous_norm_bundle F E

end BundleNorms

section BundleMapsAndIterates

variable {X : Type*} {F : Type*} {E : X → Type*}

/-- Continuity on total space of a fiberwise map `Φ : ∀ x, E x → E (g x)` covering `g : X → X`. -/
def IsContinuousBundleMap (F : Type*) (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    (g : X → X) (Φ : ∀ x : X, E x → E (g x)) : Prop :=
  Continuous (fun p : TotalSpace F E ↦ TotalSpace.mk' F (g p.proj) (Φ p.proj p.2))

lemma isContinuousBundleMap_def (F : Type*) (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    (g : X → X) (Φ : ∀ x : X, E x → E (g x)) :
    IsContinuousBundleMap F E g Φ =
      Continuous (fun p : TotalSpace F E ↦ TotalSpace.mk' F (g p.proj) (Φ p.proj p.2)) :=
  rfl

@[simp, grind =]
lemma isContinuousBundleMap_iff {F : Type*} {E : X → Type*}
    [TopologicalSpace (TotalSpace F E)] {g : X → X} {Φ : ∀ x : X, E x → E (g x)} :
    IsContinuousBundleMap F E g Φ ↔
      Continuous (fun p : TotalSpace F E ↦ TotalSpace.mk' F (g p.proj) (Φ p.proj p.2)) :=
  Iff.rfl

section Iterates

variable [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))

/-- One-step inverse bundle automorphism `E x ≃L[ℝ] E (f.symm x)` associated to `A`. -/
noncomputable def bundleInvStep (x : X) : E x ≃L[ℝ] E (f.symm x) :=
  (bundleFiberTransport E (f.apply_symm_apply x).symm).trans (A (f.symm x)).symm

@[simp]
lemma A_apply_bundleInvStep (x : X) (v : E x) :
    A (f.symm x) (bundleInvStep f A x v) =
      bundleFiberTransport E (f.apply_symm_apply x).symm v :=
  (A (f.symm x)).apply_symm_apply _

private lemma bundleInvStep_apply_A_aux (x z : X) (hz : x = z) (hfz : f z = f x) (v : E x) :
    (A z).symm (bundleFiberTransport E hfz.symm (A x v)) = bundleFiberTransport E hz v := by
  subst hz
  simp

lemma bundleInvStep_apply_A (x : X) (v : E x) :
    bundleInvStep f A (f x) (A x v) = bundleFiberTransport E (f.symm_apply_apply x).symm v :=
  bundleInvStep_apply_A_aux f A x (f.symm (f x)) (f.symm_apply_apply x).symm
    (f.apply_symm_apply (f x)) v

/-- Forward `n`-th iterate `E x ≃L[ℝ] E ((f^[n]) x)` of the bundle automorphism `A`. -/
noncomputable def bundleFwdIter : ∀ (n : ℕ) (x : X), E x ≃L[ℝ] E ((f^[n]) x)
  | 0, x => ContinuousLinearEquiv.refl ℝ (E x)
  | n + 1, x => (A x).trans (bundleFwdIter n (f x))

lemma bundleFwdIter_zero (x : X) (v : E x) : bundleFwdIter f A 0 x v = v :=
  rfl

lemma bundleFwdIter_succ (n : ℕ) (x : X) (v : E x) :
    bundleFwdIter f A (n + 1) x v = bundleFwdIter f A n (f x) (A x v) :=
  rfl

/-- Backward `n`-th iterate `E x ≃L[ℝ] E ((f.symm^[n]) x)` of the bundle automorphism `A`. -/
noncomputable def bundleBwdIter : ∀ (n : ℕ) (x : X), E x ≃L[ℝ] E ((f.symm^[n]) x)
  | 0, x => ContinuousLinearEquiv.refl ℝ (E x)
  | n + 1, x => (bundleInvStep f A x).trans (bundleBwdIter n (f.symm x))

lemma bundleBwdIter_zero (x : X) (v : E x) : bundleBwdIter f A 0 x v = v :=
  rfl

lemma bundleBwdIter_succ (n : ℕ) (x : X) (v : E x) :
    bundleBwdIter f A (n + 1) x v = bundleBwdIter f A n (f.symm x) (bundleInvStep f A x v) :=
  rfl

lemma bundleFwdIter_commute {P : ∀ x : X, E x →L[ℝ] E x}
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) (n : ℕ) (x : X) (v : E x) :
    bundleFwdIter f A n x (P x v) = P ((f^[n]) x) (bundleFwdIter f A n x v) := by
  induction n generalizing x v with
  | zero => rfl
  | succ n ih =>
    rw [bundleFwdIter_succ, bundleFwdIter_succ]
    have hx : A x (P x v) = P (f x) (A x v) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
        DFunLike.congr_fun (hcomm x) v
    rw [hx]
    exact ih (f x) (A x v)

lemma bundleInvStep_commute {P : ∀ x : X, E x →L[ℝ] E x}
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) (x : X) (v : E x) :
    bundleInvStep f A x (P x v) = P (f.symm x) (bundleInvStep f A x v) := by
  apply (A (f.symm x)).injective
  have hc : ∀ w : E (f.symm x),
      A (f.symm x) (P (f.symm x) w) = P (f (f.symm x)) (A (f.symm x) w) := fun w ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
      DFunLike.congr_fun (hcomm (f.symm x)) w
  rw [A_apply_bundleInvStep, hc, A_apply_bundleInvStep]
  have htr : ∀ {y z : X} (hyz : y = z) (u : E y),
      bundleFiberTransport E hyz (P y u) = P z (bundleFiberTransport E hyz u) := by
    intro y z hyz u
    subst hyz
    rfl
  exact htr (f.apply_symm_apply x).symm v

lemma bundleBwdIter_commute {P : ∀ x : X, E x →L[ℝ] E x}
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) (n : ℕ) (x : X) (v : E x) :
    bundleBwdIter f A n x (P x v) = P ((f.symm^[n]) x) (bundleBwdIter f A n x v) := by
  induction n generalizing x v with
  | zero => rfl
  | succ n ih =>
    rw [bundleBwdIter_succ, bundleBwdIter_succ, bundleInvStep_commute f A hcomm]
    exact ih (f.symm x) (bundleInvStep f A x v)

lemma bundleFwdIter_mem_range {P : ∀ x : X, E x →L[ℝ] E x}
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) (n : ℕ) {x : X} {v : E x}
    (hv : v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x)) :
    bundleFwdIter f A n x v ∈
      LinearMap.range (P ((f^[n]) x) : E ((f^[n]) x) →ₗ[ℝ] E ((f^[n]) x)) := by
  rcases hv with ⟨w, rfl⟩
  exact ⟨bundleFwdIter f A n x w, (bundleFwdIter_commute f A hcomm n x w).symm⟩

lemma bundleBwdIter_mem_ker {P : ∀ x : X, E x →L[ℝ] E x}
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) (n : ℕ) {x : X} {v : E x}
    (hv : v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x)) :
    bundleBwdIter f A n x v ∈
      LinearMap.ker (P ((f.symm^[n]) x) : E ((f.symm^[n]) x) →ₗ[ℝ] E ((f.symm^[n]) x)) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
  rw [← bundleBwdIter_commute f A hcomm n x v, hv, map_zero]

end Iterates

section ContinuousInverse

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- If `A : ∀ x, E x ≃L[ℝ] E (f x)` is continuous on total space and `f : X ≃ₜ X` is a
homeomorphism on a finite-rank vector bundle, then `bundleInvStep f A` is continuous on total
space. -/
theorem continuous_bundleInvStep (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) :
    IsContinuousBundleMap F E f.symm (fun x v ↦ bundleInvStep f A x v) := by
  rw [isContinuousBundleMap_iff] at hA ⊢
  let _ : ∀ x, Nonempty (E x) := fun x ↦ ⟨0⟩
  let fc : C(X, X) := ⟨f, f.continuous⟩
  let _ : ∀ x, TopologicalSpace ((fc *ᵖ E) x) :=
    fun x ↦ inferInstanceAs (TopologicalSpace (E (fc x)))
  let _ : ∀ x, IsTopologicalAddGroup ((fc *ᵖ E) x) :=
    fun x ↦ inferInstanceAs (IsTopologicalAddGroup (E (fc x)))
  let _ : ∀ x, ContinuousSMul ℝ ((fc *ᵖ E) x) :=
    fun x ↦ inferInstanceAs (ContinuousSMul ℝ (E (fc x)))
  let _ : FiberBundle F (⇑fc *ᵖ E) := FiberBundle.pullback (f := fc)
  let _ : VectorBundle ℝ F (⇑fc *ᵖ E) := VectorBundle.pullback (𝕜 := ℝ) fc
  let e : ∀ x : X, E x ≃L[ℝ] (fc *ᵖ E) x := fun x ↦ A x
  have he : Continuous (fun p : TotalSpace F E ↦
      TotalSpace.mk' F (E := fc *ᵖ E) p.proj (e p.proj p.2)) := by
    rw [(inducing_pullbackTotalSpaceEmbedding F E fc).continuous_iff]
    refine (FiberBundle.continuous_proj F E).prodMk ?_
    exact hA
  have hsymm : Continuous (fun q : TotalSpace F (fc *ᵖ E) ↦
      TotalSpace.mk' F (E := E) q.proj ((e q.proj).symm q.2)) :=
    TauCeti.continuous_bundle_symm e he
  let liftBack : TotalSpace F E → TotalSpace F (fc *ᵖ E) := fun p ↦
    TotalSpace.mk' F (E := fc *ᵖ E) (f.symm p.proj)
      (bundleFiberTransport E (f.apply_symm_apply p.proj).symm p.2)
  have hback : Continuous liftBack := by
    rw [(inducing_pullbackTotalSpaceEmbedding F E fc).continuous_iff]
    refine (f.symm.continuous.comp (FiberBundle.continuous_proj F E)).prodMk ?_
    exact continuous_id.congr fun p ↦ (totalSpace_mk_bundleFiberTransport E
      (f.apply_symm_apply p.proj).symm p.2).symm
  exact hsymm.comp hback

end ContinuousInverse

end BundleMapsAndIterates

section HyperbolicSetup

variable {X : Type*} {F : Type*} {E : X → Type*}

/-- Hyperbolic vector bundle automorphism `A : ∀ x, E x ≃L[ℝ] E (f x)` covering `f : X ≃ₜ X`
with continuous splitting projection `P`, constant `C > 0`, and rate `λ ∈ (0, 1)`. -/
def IsHyperbolicBundleAutoWith (F : Type*) (E : X → Type*) [TopologicalSpace X]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)] (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (P : ∀ x : X, E x →L[ℝ] E x) (C lam : ℝ) : Prop :=
  0 < C ∧ 0 < lam ∧ lam < 1 ∧
    IsContinuousBundleMap F E f (fun x v ↦ A x v) ∧
    (∀ x : X, IsIdempotentElem (P x)) ∧
    (∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) ∧
    IsContinuousBundleMap F E id (fun x v ↦ P x v) ∧
    (∀ (x : X) (n : ℕ) (v : E x),
      v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x) →
        ‖bundleFwdIter f A n x v‖ ≤ C * lam ^ n * ‖v‖) ∧
    (∀ (x : X) (n : ℕ) (v : E x),
      v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) →
        ‖bundleBwdIter f A n x v‖ ≤ C * lam ^ n * ‖v‖)

lemma isHyperbolicBundleAutoWith_def (F : Type*) (E : X → Type*) [TopologicalSpace X]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)] (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (P : ∀ x : X, E x →L[ℝ] E x) (C lam : ℝ) :
    IsHyperbolicBundleAutoWith F E f A P C lam =
      (0 < C ∧ 0 < lam ∧ lam < 1 ∧
        IsContinuousBundleMap F E f (fun x v ↦ A x v) ∧
        (∀ x : X, IsIdempotentElem (P x)) ∧
        (∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
          (P (f x)).comp (A x).toContinuousLinearMap) ∧
        IsContinuousBundleMap F E id (fun x v ↦ P x v) ∧
        (∀ (x : X) (n : ℕ) (v : E x),
          v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x) →
            ‖bundleFwdIter f A n x v‖ ≤ C * lam ^ n * ‖v‖) ∧
        (∀ (x : X) (n : ℕ) (v : E x),
          v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) →
            ‖bundleBwdIter f A n x v‖ ≤ C * lam ^ n * ‖v‖)) :=
  rfl

@[simp, grind =]
lemma isHyperbolicBundleAutoWith_iff {F : Type*} {E : X → Type*} [TopologicalSpace X]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)] {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ} :
    IsHyperbolicBundleAutoWith F E f A P C lam ↔
      0 < C ∧ 0 < lam ∧ lam < 1 ∧
        IsContinuousBundleMap F E f (fun x v ↦ A x v) ∧
        (∀ x : X, IsIdempotentElem (P x)) ∧
        (∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
          (P (f x)).comp (A x).toContinuousLinearMap) ∧
        IsContinuousBundleMap F E id (fun x v ↦ P x v) ∧
        (∀ (x : X) (n : ℕ) (v : E x),
          v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x) →
            ‖bundleFwdIter f A n x v‖ ≤ C * lam ^ n * ‖v‖) ∧
        (∀ (x : X) (n : ℕ) (v : E x),
          v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) →
            ‖bundleBwdIter f A n x v‖ ≤ C * lam ^ n * ‖v‖) :=
  Iff.rfl

/-- Existential hyperbolic vector bundle automorphism predicate. -/
def IsHyperbolicBundleAuto (F : Type*) (E : X → Type*) [TopologicalSpace X]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)] (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) : Prop :=
  ∃ P C lam, IsHyperbolicBundleAutoWith F E f A P C lam

lemma isHyperbolicBundleAuto_def (F : Type*) (E : X → Type*) [TopologicalSpace X]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)] (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) :
    IsHyperbolicBundleAuto F E f A = ∃ P C lam, IsHyperbolicBundleAutoWith F E f A P C lam :=
  rfl

@[simp, grind =]
lemma isHyperbolicBundleAuto_iff {F : Type*} {E : X → Type*} [TopologicalSpace X]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)] {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} :
    IsHyperbolicBundleAuto F E f A ↔ ∃ P C lam, IsHyperbolicBundleAutoWith F E f A P C lam :=
  Iff.rfl

/-- One-step adapted contraction property (1.2)–(1.3) for a fiber norm `nrm` under `A` and `P`
with rate `τ ∈ (0, 1)`. -/
def IsAdaptedBundleNorm [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (P : ∀ x : X, E x →L[ℝ] E x) (nrm : ∀ x : X, E x → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ τ < 1 ∧
    (∀ (x : X) (v : E x),
      v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x) → nrm (f x) (A x v) ≤ τ * nrm x v) ∧
    (∀ (x : X) (v : E x),
      v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) →
        nrm (f.symm x) (bundleInvStep f A x v) ≤ τ * nrm x v)

lemma isAdaptedBundleNorm_def [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] (f : X ≃ₜ X)
    (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x) (nrm : ∀ x : X, E x → ℝ)
    (τ : ℝ) :
    IsAdaptedBundleNorm f A P nrm τ =
      (0 < τ ∧ τ < 1 ∧
        (∀ (x : X) (v : E x),
          v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x) → nrm (f x) (A x v) ≤ τ * nrm x v) ∧
        (∀ (x : X) (v : E x),
          v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) →
            nrm (f.symm x) (bundleInvStep f A x v) ≤ τ * nrm x v)) :=
  rfl

@[simp, grind =]
lemma isAdaptedBundleNorm_iff [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] {f : X ≃ₜ X}
    {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} {τ : ℝ} :
    IsAdaptedBundleNorm f A P nrm τ ↔
      0 < τ ∧ τ < 1 ∧
        (∀ (x : X) (v : E x),
          v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x) → nrm (f x) (A x v) ≤ τ * nrm x v) ∧
        (∀ (x : X) (v : E x),
          v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) →
            nrm (f.symm x) (bundleInvStep f A x v) ≤ τ * nrm x v) :=
  Iff.rfl

/-- Max-splitting property `nrm x v = max (nrm x (P x v)) (nrm x (v - P x v))` of the adapted
bundle norm. -/
def IsMaxSplittingNorm [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x)
    (nrm : ∀ x : X, E x → ℝ) : Prop :=
  ∀ (x : X) (v : E x), nrm x v = max (nrm x (P x v)) (nrm x (v - P x v))

lemma isMaxSplittingNorm_def [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x)
    (nrm : ∀ x : X, E x → ℝ) :
    IsMaxSplittingNorm P nrm =
      (∀ (x : X) (v : E x), nrm x v = max (nrm x (P x v)) (nrm x (v - P x v))) :=
  rfl

@[simp, grind =]
lemma isMaxSplittingNorm_iff [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} :
    IsMaxSplittingNorm P nrm ↔
      ∀ (x : X) (v : E x), nrm x v = max (nrm x (P x v)) (nrm x (v - P x v)) :=
  Iff.rfl

lemma IsMaxSplittingNorm.proj_le [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} (hmax : IsMaxSplittingNorm P nrm) (x : X) (v : E x) :
    nrm x (P x v) ≤ nrm x v := by
  rw [hmax x v]
  exact le_max_left _ _

lemma IsMaxSplittingNorm.sub_proj_le [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} (hmax : IsMaxSplittingNorm P nrm) (x : X) (v : E x) :
    nrm x (v - P x v) ≤ nrm x v := by
  rw [hmax x v]
  exact le_max_right _ _

/-- Uniform two-sided fiber norm bounds `ℓ * nrm x v ≤ nrm (f x) (A x v) ≤ L * nrm x v` for
constants `0 < ℓ ≤ L`. -/
def HasTwoSidedBundleBounds [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (f : X → X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (nrm : ∀ x : X, E x → ℝ) (ℓ L : ℝ) : Prop :=
  0 < ℓ ∧ ℓ ≤ L ∧
    ∀ (x : X) (v : E x), ℓ * nrm x v ≤ nrm (f x) (A x v) ∧ nrm (f x) (A x v) ≤ L * nrm x v

lemma hasTwoSidedBundleBounds_def [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (f : X → X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (nrm : ∀ x : X, E x → ℝ) (ℓ L : ℝ) :
    HasTwoSidedBundleBounds f A nrm ℓ L =
      (0 < ℓ ∧ ℓ ≤ L ∧
        ∀ (x : X) (v : E x),
          ℓ * nrm x v ≤ nrm (f x) (A x v) ∧ nrm (f x) (A x v) ≤ L * nrm x v) :=
  rfl

@[simp, grind =]
lemma hasTwoSidedBundleBounds_iff [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {f : X → X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {nrm : ∀ x : X, E x → ℝ} {ℓ L : ℝ} :
    HasTwoSidedBundleBounds f A nrm ℓ L ↔
      0 < ℓ ∧ ℓ ≤ L ∧
        ∀ (x : X) (v : E x),
          ℓ * nrm x v ≤ nrm (f x) (A x v) ∧ nrm (f x) (A x v) ≤ L * nrm x v :=
  Iff.rfl

end HyperbolicSetup

section PerturbationsAndHolder

variable {X : Type*} {F : Type*} {E : X → Type*}

/-- Admissible perturbation class `C^{0,1}_b(E; \delta)` over `A` with respect to `nrm`:
`0 ≤ δ < min (1 - τ) ℓ`, continuous on total space, fiberwise `δ`-Lipschitz, `A_x + φ_x` is a
homeomorphism on each fiber, and `φ` is uniformly bounded. -/
def IsAdmissiblePerturbation (F : Type*) (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (f : X → X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (nrm : ∀ x : X, E x → ℝ)
    (τ ℓ δ : ℝ) (φ : ∀ x : X, E x → E (f x)) : Prop :=
  0 ≤ δ ∧ δ < min (1 - τ) ℓ ∧
    IsContinuousBundleMap F E f φ ∧
    (∀ (x : X) (v₁ v₂ : E x), nrm (f x) (φ x v₁ - φ x v₂) ≤ δ * nrm x (v₁ - v₂)) ∧
    (∀ x : X, ∃ g : E x ≃ₜ E (f x), ⇑g = fun v ↦ A x v + φ x v) ∧
    (∃ B : ℝ, ∀ (x : X) (v : E x), nrm (f x) (φ x v) ≤ B)

lemma isAdmissiblePerturbation_def (F : Type*) (E : X → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (f : X → X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (nrm : ∀ x : X, E x → ℝ) (τ ℓ δ : ℝ) (φ : ∀ x : X, E x → E (f x)) :
    IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ =
      (0 ≤ δ ∧ δ < min (1 - τ) ℓ ∧
        IsContinuousBundleMap F E f φ ∧
        (∀ (x : X) (v₁ v₂ : E x), nrm (f x) (φ x v₁ - φ x v₂) ≤ δ * nrm x (v₁ - v₂)) ∧
        (∀ x : X, ∃ g : E x ≃ₜ E (f x), ⇑g = fun v ↦ A x v + φ x v) ∧
        (∃ B : ℝ, ∀ (x : X) (v : E x), nrm (f x) (φ x v) ≤ B)) :=
  rfl

@[simp, grind =]
lemma isAdmissiblePerturbation_iff {F : Type*} {E : X → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {f : X → X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {nrm : ∀ x : X, E x → ℝ} {τ ℓ δ : ℝ} {φ : ∀ x : X, E x → E (f x)} :
    IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ ↔
      0 ≤ δ ∧ δ < min (1 - τ) ℓ ∧
        IsContinuousBundleMap F E f φ ∧
        (∀ (x : X) (v₁ v₂ : E x), nrm (f x) (φ x v₁ - φ x v₂) ≤ δ * nrm x (v₁ - v₂)) ∧
        (∀ x : X, ∃ g : E x ≃ₜ E (f x), ⇑g = fun v ↦ A x v + φ x v) ∧
        (∃ B : ℝ, ∀ (x : X) (v : E x), nrm (f x) (φ x v) ≤ B) :=
  Iff.rfl

/-- Uniform supremum bound `B_φ` defined by (1.4) for a bounded perturbation `φ`. -/
noncomputable def bundlePerturbationBound (F : Type*) (E : X → Type*) (f : X → X)
    (nrm : ∀ x : X, E x → ℝ) (φ : ∀ x : X, E x → E (f x)) : ℝ :=
  sSup (Set.range fun p : TotalSpace F E ↦ nrm (f p.proj) (φ p.proj p.2))

lemma bundlePerturbationBound_def (F : Type*) (E : X → Type*) (f : X → X)
    (nrm : ∀ x : X, E x → ℝ) (φ : ∀ x : X, E x → E (f x)) :
    bundlePerturbationBound F E f nrm φ =
      sSup (Set.range fun p : TotalSpace F E ↦ nrm (f p.proj) (φ p.proj p.2)) :=
  rfl

lemma apply_le_bundlePerturbationBound {nrm : ∀ x : X, E x → ℝ}
    {f : X → X} {φ : ∀ x : X, E x → E (f x)}
    (hbd : ∃ B : ℝ, ∀ (x : X) (v : E x), nrm (f x) (φ x v) ≤ B) (x : X) (v : E x) :
    nrm (f x) (φ x v) ≤ bundlePerturbationBound F E f nrm φ := by
  rcases hbd with ⟨B, hB⟩
  exact le_csSup ⟨B, by rintro _ ⟨p, rfl⟩; exact hB p.proj p.2⟩ ⟨⟨x, v⟩, rfl⟩

lemma bundlePerturbationBound_nonneg [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] {nrm : ∀ x : X, E x → ℝ} (hnrm : IsBundleNorm nrm)
    {f : X → X} {φ : ∀ x : X, E x → E (f x)}
    (hbd : ∃ B : ℝ, ∀ (x : X) (v : E x), nrm (f x) (φ x v) ≤ B) :
    0 ≤ bundlePerturbationBound F E f nrm φ := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    exact (hnrm.nonneg (f x₀) (φ x₀ 0)).trans (apply_le_bundlePerturbationBound hbd x₀ 0)
  · have hE : IsEmpty (TotalSpace F E) := ⟨fun p ↦ hX ⟨p.proj⟩⟩
    rw [bundlePerturbationBound_def, Set.range_eq_empty, Real.sSup_empty]

/-- Fiberwise `(M, α)`-Hölder continuity of `h : ∀ x, E x → E x` with respect to `nrm`. -/
def IsFiberHolder (E : X → Type*) [∀ x, AddCommGroup (E x)] (nrm : ∀ x : X, E x → ℝ)
    (M α : ℝ) (h : ∀ x : X, E x → E x) : Prop :=
  0 ≤ M ∧ 0 < α ∧ ∀ (x : X) (v₁ v₂ : E x), nrm x (h x v₁ - h x v₂) ≤ M * nrm x (v₁ - v₂) ^ α

lemma isFiberHolder_def (E : X → Type*) [∀ x, AddCommGroup (E x)] (nrm : ∀ x : X, E x → ℝ)
    (M α : ℝ) (h : ∀ x : X, E x → E x) :
    IsFiberHolder E nrm M α h =
      (0 ≤ M ∧ 0 < α ∧
        ∀ (x : X) (v₁ v₂ : E x), nrm x (h x v₁ - h x v₂) ≤ M * nrm x (v₁ - v₂) ^ α) :=
  rfl

@[simp, grind =]
lemma isFiberHolder_iff {E : X → Type*} [∀ x, AddCommGroup (E x)] {nrm : ∀ x : X, E x → ℝ}
    {M α : ℝ} {h : ∀ x : X, E x → E x} :
    IsFiberHolder E nrm M α h ↔
      0 ≤ M ∧ 0 < α ∧
        ∀ (x : X) (v₁ v₂ : E x), nrm x (h x v₁ - h x v₂) ≤ M * nrm x (v₁ - v₂) ^ α :=
  Iff.rfl

/-- Uniform fiberwise boundedness of `h : ∀ x, E x → E x` with respect to `nrm`. -/
def IsFiberBounded (E : X → Type*) (nrm : ∀ x : X, E x → ℝ)
    (h : ∀ x : X, E x → E x) : Prop :=
  ∃ B : ℝ, ∀ (x : X) (v : E x), nrm x (h x v) ≤ B

lemma isFiberBounded_def (E : X → Type*) (nrm : ∀ x : X, E x → ℝ) (h : ∀ x : X, E x → E x) :
    IsFiberBounded E nrm h = (∃ B : ℝ, ∀ (x : X) (v : E x), nrm x (h x v) ≤ B) :=
  rfl

@[simp, grind =]
lemma isFiberBounded_iff {E : X → Type*} {nrm : ∀ x : X, E x → ℝ} {h : ∀ x : X, E x → E x} :
    IsFiberBounded E nrm h ↔ ∃ B : ℝ, ∀ (x : X) (v : E x), nrm x (h x v) ≤ B :=
  Iff.rfl

/-- Fiberwise semiconjugacy `H (f x) (G₁ x v) = G₂ x (H x v)` for maps covering `f`. -/
def IsConjugacyOverId (f : X → X) (G₁ G₂ : ∀ x : X, E x → E (f x))
    (H : ∀ x : X, E x → E x) : Prop :=
  ∀ (x : X) (v : E x), H (f x) (G₁ x v) = G₂ x (H x v)

lemma isConjugacyOverId_def (f : X → X) (G₁ G₂ : ∀ x : X, E x → E (f x))
    (H : ∀ x : X, E x → E x) :
    IsConjugacyOverId f G₁ G₂ H = (∀ (x : X) (v : E x), H (f x) (G₁ x v) = G₂ x (H x v)) :=
  rfl

@[simp, grind =]
lemma isConjugacyOverId_iff {f : X → X} {G₁ G₂ : ∀ x : X, E x → E (f x)}
    {H : ∀ x : X, E x → E x} :
    IsConjugacyOverId f G₁ G₂ H ↔ ∀ (x : X) (v : E x), H (f x) (G₁ x v) = G₂ x (H x v) :=
  Iff.rfl

/-- Covering of `X` by linear trivializations `e : ι → Trivialization F (π F E)`. -/
def IsLinearTrivCover (F : Type*) (E : X → Type*) [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] {ι : Type*} (e : ι → Trivialization F (π F E)) : Prop :=
  (∀ i : ι, (e i).IsLinear ℝ) ∧ (⋃ i : ι, (e i).baseSet) = Set.univ

lemma isLinearTrivCover_def (F : Type*) (E : X → Type*) [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] {ι : Type*} (e : ι → Trivialization F (π F E)) :
    IsLinearTrivCover F E e =
      ((∀ i : ι, (e i).IsLinear ℝ) ∧ (⋃ i : ι, (e i).baseSet) = Set.univ) :=
  rfl

@[simp, grind =]
lemma isLinearTrivCover_iff {F : Type*} {E : X → Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] {ι : Type*} {e : ι → Trivialization F (π F E)} :
    IsLinearTrivCover F E e ↔
      (∀ i : ι, (e i).IsLinear ℝ) ∧ (⋃ i : ι, (e i).baseSet) = Set.univ :=
  Iff.rfl

/-- Bi-Lipschitz condition for a homeomorphism `f : X ≃ₜ X` with lower inverse constant `ℓf` and
upper constant `Lf`. -/
def IsBiLipschitzHomeomorph [PseudoMetricSpace X] (f : X ≃ₜ X) (ℓf Lf : ℝ) : Prop :=
  0 < ℓf ∧ 0 < Lf ∧
    (∀ x y : X, dist (f x) (f y) ≤ Lf * dist x y) ∧
    (∀ x y : X, dist (f.symm x) (f.symm y) ≤ ℓf * dist x y)

lemma isBiLipschitzHomeomorph_def [PseudoMetricSpace X] (f : X ≃ₜ X) (ℓf Lf : ℝ) :
    IsBiLipschitzHomeomorph f ℓf Lf =
      (0 < ℓf ∧ 0 < Lf ∧
        (∀ x y : X, dist (f x) (f y) ≤ Lf * dist x y) ∧
        (∀ x y : X, dist (f.symm x) (f.symm y) ≤ ℓf * dist x y)) :=
  rfl

@[simp, grind =]
lemma isBiLipschitzHomeomorph_iff [PseudoMetricSpace X] {f : X ≃ₜ X} {ℓf Lf : ℝ} :
    IsBiLipschitzHomeomorph f ℓf Lf ↔
      0 < ℓf ∧ 0 < Lf ∧
        (∀ x y : X, dist (f x) (f y) ≤ Lf * dist x y) ∧
        (∀ x y : X, dist (f.symm x) (f.symm y) ≤ ℓf * dist x y) :=
  Iff.rfl

/-- Basewise `β`-Hölder condition (1.7) for linear bundle automorphism `A` along trivializing cover
`e`. -/
def IsBaseHolderAuto [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (f : X → X) (A : ∀ x : X, E x →L[ℝ] E (f x))
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (M_A β : ℝ) : Prop :=
  0 < M_A ∧ 0 < β ∧ β < 1 ∧
    ∀ (i j : ι) (x x' : X),
      x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
      f x ∈ (e j).baseSet → f x' ∈ (e j).baseSet →
      ‖((e j).continuousLinearMapAt ℝ (f x)).comp ((A x).comp ((e i).symmL ℝ x)) -
        ((e j).continuousLinearMapAt ℝ (f x')).comp ((A x').comp ((e i).symmL ℝ x'))‖ ≤
          M_A * dist x x' ^ β

lemma isBaseHolderAuto_def [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (f : X → X) (A : ∀ x : X, E x →L[ℝ] E (f x))
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (M_A β : ℝ) :
    IsBaseHolderAuto f A e M_A β =
      (0 < M_A ∧ 0 < β ∧ β < 1 ∧
        ∀ (i j : ι) (x x' : X),
          x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
          f x ∈ (e j).baseSet → f x' ∈ (e j).baseSet →
          ‖((e j).continuousLinearMapAt ℝ (f x)).comp ((A x).comp ((e i).symmL ℝ x)) -
            ((e j).continuousLinearMapAt ℝ (f x')).comp ((A x').comp ((e i).symmL ℝ x'))‖ ≤
              M_A * dist x x' ^ β) :=
  rfl

@[simp, grind =]
lemma isBaseHolderAuto_iff [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X → X} {A : ∀ x : X, E x →L[ℝ] E (f x)}
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ] {M_A β : ℝ} :
    IsBaseHolderAuto f A e M_A β ↔
      0 < M_A ∧ 0 < β ∧ β < 1 ∧
        ∀ (i j : ι) (x x' : X),
          x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
          f x ∈ (e j).baseSet → f x' ∈ (e j).baseSet →
          ‖((e j).continuousLinearMapAt ℝ (f x)).comp ((A x).comp ((e i).symmL ℝ x)) -
            ((e j).continuousLinearMapAt ℝ (f x')).comp ((A x').comp ((e i).symmL ℝ x'))‖ ≤
              M_A * dist x x' ^ β :=
  Iff.rfl

/-- Basewise `β`-Hölder condition (1.8) for fiberwise map `φ : ∀ x, E x → E (f x)` along
trivializing cover `e`. -/
def IsBaseHolderFiberMap [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (f : X → X) (φ : ∀ x : X, E x → E (f x))
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (M_φ β : ℝ) : Prop :=
  0 < M_φ ∧ 0 < β ∧ β < 1 ∧
    ∀ (i j : ι) (x x' : X) (v : F),
      x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
      f x ∈ (e j).baseSet → f x' ∈ (e j).baseSet →
      ‖(e j).continuousLinearMapAt ℝ (f x) (φ x ((e i).symmL ℝ x v)) -
        (e j).continuousLinearMapAt ℝ (f x') (φ x' ((e i).symmL ℝ x' v))‖ ≤
          M_φ * dist x x' ^ β * ‖v‖

lemma isBaseHolderFiberMap_def [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (f : X → X) (φ : ∀ x : X, E x → E (f x))
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (M_φ β : ℝ) :
    IsBaseHolderFiberMap f φ e M_φ β =
      (0 < M_φ ∧ 0 < β ∧ β < 1 ∧
        ∀ (i j : ι) (x x' : X) (v : F),
          x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
          f x ∈ (e j).baseSet → f x' ∈ (e j).baseSet →
          ‖(e j).continuousLinearMapAt ℝ (f x) (φ x ((e i).symmL ℝ x v)) -
            (e j).continuousLinearMapAt ℝ (f x') (φ x' ((e i).symmL ℝ x' v))‖ ≤
              M_φ * dist x x' ^ β * ‖v‖) :=
  rfl

@[simp, grind =]
lemma isBaseHolderFiberMap_iff [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X → X} {φ : ∀ x : X, E x → E (f x)}
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ] {M_φ β : ℝ} :
    IsBaseHolderFiberMap f φ e M_φ β ↔
      0 < M_φ ∧ 0 < β ∧ β < 1 ∧
        ∀ (i j : ι) (x x' : X) (v : F),
          x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
          f x ∈ (e j).baseSet → f x' ∈ (e j).baseSet →
          ‖(e j).continuousLinearMapAt ℝ (f x) (φ x ((e i).symmL ℝ x v)) -
            (e j).continuousLinearMapAt ℝ (f x') (φ x' ((e i).symmL ℝ x' v))‖ ≤
              M_φ * dist x x' ^ β * ‖v‖ :=
  Iff.rfl

/-- Basewise `(Mtilde, alphatilde, α)`-Hölder continuity of fiberwise map `h : ∀ x, E x → E x`
covering `id_X` in trivializations `e`. -/
def IsLocalBaseHolderFiberMap [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (Mtilde alphatilde α : ℝ) (h : ∀ x : X, E x → E x) : Prop :=
  0 < Mtilde ∧ 0 < alphatilde ∧
    ∀ (i : ι) (x x' : X) (v : F),
      x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
      ‖(e i).continuousLinearMapAt ℝ x (h x ((e i).symmL ℝ x v)) -
        (e i).continuousLinearMapAt ℝ x' (h x' ((e i).symmL ℝ x' v))‖ ≤
          Mtilde * dist x x' ^ alphatilde * ‖v‖ ^ α

lemma isLocalBaseHolderFiberMap_def [PseudoMetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (Mtilde alphatilde α : ℝ) (h : ∀ x : X, E x → E x) :
    IsLocalBaseHolderFiberMap e Mtilde alphatilde α h =
      (0 < Mtilde ∧ 0 < alphatilde ∧
        ∀ (i : ι) (x x' : X) (v : F),
          x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
          ‖(e i).continuousLinearMapAt ℝ x (h x ((e i).symmL ℝ x v)) -
            (e i).continuousLinearMapAt ℝ x' (h x' ((e i).symmL ℝ x' v))‖ ≤
              Mtilde * dist x x' ^ alphatilde * ‖v‖ ^ α) :=
  rfl

@[simp, grind =]
lemma isLocalBaseHolderFiberMap_iff [PseudoMetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {Mtilde alphatilde α : ℝ} {h : ∀ x : X, E x → E x} :
    IsLocalBaseHolderFiberMap e Mtilde alphatilde α h ↔
      0 < Mtilde ∧ 0 < alphatilde ∧
        ∀ (i : ι) (x x' : X) (v : F),
          x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
          ‖(e i).continuousLinearMapAt ℝ x (h x ((e i).symmL ℝ x v)) -
            (e i).continuousLinearMapAt ℝ x' (h x' ((e i).symmL ℝ x' v))‖ ≤
              Mtilde * dist x x' ^ alphatilde * ‖v‖ ^ α :=
  Iff.rfl

end PerturbationsAndHolder

end Papers.arxiv_2607_26603
