module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeightedNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Semigroups.Dissipative.Basic
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Foundational Definitions for Irregular Infinite-Dimensional DAEs

This module establishes the shared definitions, operator-pencil resolvent API, weighted energy
inner-product space, dissipative-Hamiltonian orthogonal decomposition, and the Hilbert-space
Lumer--Phillips characterization needed across the formalization of `arXiv:2611.12721v1`.

## Main declarations

* `Papers.arxiv_2611_12721.GeneratesContractionSemigroup`: predicate that a complex partial
  linear map generates a complex-linear contraction semigroup.
* `Papers.arxiv_2611_12721.hilbert_lumer_phillips`: Lumer--Phillips theorem on complex Hilbert
  spaces.
* `Papers.arxiv_2611_12721.IsEResolventAt`, `Papers.arxiv_2611_12721.eResolventSet`,
  `Papers.arxiv_2611_12721.eResolvent`, `Papers.arxiv_2611_12721.rightEResolvent`,
  `Papers.arxiv_2611_12721.leftEResolvent`: operator-pencil resolvents `(s E - A)⁻¹` and
  left/right `E`-resolvents.
* `Papers.arxiv_2611_12721.IsRegularPair`, `Papers.arxiv_2611_12721.IsIrregularPair`,
  `Papers.arxiv_2611_12721.IsERadial`: regular/irregular pairs and `E`-radiality.
* `Papers.arxiv_2611_12721.EnergySpace`: complete weighted inner-product space induced by a
  positive coercive operator `T`.
* `Papers.arxiv_2611_12721.dynSubspace`, `Papers.arxiv_2611_12721.algSubspace`,
  `Papers.arxiv_2611_12721.tildeE`, `Papers.arxiv_2611_12721.DynSpace`,
  `Papers.arxiv_2611_12721.constrainedDom`, `Papers.arxiv_2611_12721.reducedOp`: the
  dissipative-Hamiltonian orthogonal decomposition and reduced dynamic operator.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`):
  Section 2, and
  Section 3 `\label{defn-radiality}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace NNReal Topology

namespace Papers.arxiv_2611_12721

/-! ### Complex contraction semigroup generation and Hilbert Lumer--Phillips -/

/-- A partial linear operator `B : Y →ₗ.[ℂ] Y` generates a complex-linear strongly continuous
contraction semigroup on the complex inner-product space `Y`. -/
def GeneratesContractionSemigroup {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (B : Y →ₗ.[ℂ] Y) : Prop :=
  ∃ (S : TauCeti.Semigroups.ContractionSemigroup Y)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
    S.toStronglyContinuousSemigroup.complexGenerator hS = B

theorem generatesContractionSemigroup_def {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (B : Y →ₗ.[ℂ] Y) :
    GeneratesContractionSemigroup B =
      (∃ (S : TauCeti.Semigroups.ContractionSemigroup Y)
        (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
        S.toStronglyContinuousSemigroup.complexGenerator hS = B) := by
  rfl

/-- **Hilbert-space Lumer--Phillips Theorem**: on a complex Hilbert space `Y`,
a linear operator `B` generates a complex-linear contraction semigroup if and only if `B` is
dissipative (`Re ⟪B x, x⟫ ≤ 0` for all `x ∈ D(B)`) and `I - B` is surjective. -/
theorem hilbert_lumer_phillips {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (B : Y →ₗ.[ℂ] Y) :
    GeneratesContractionSemigroup B ↔
      (∀ x : B.domain, (⟪B x, (x : Y)⟫_ℂ).re ≤ 0) ∧
        Function.Surjective (fun x : B.domain ↦ (x : Y) - B x) := by
  let _ : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal ℂ Y
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hgen :
        (S.toStronglyContinuousSemigroup.complexGenerator hS).restrictScalars ℝ =
          S.toStronglyContinuousSemigroup.generator :=
      S.toStronglyContinuousSemigroup.complexGenerator_restrictScalars hS
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx : (x : Y) ∈ S.toStronglyContinuousSemigroup.generator.domain := by
        rw [← hgen]
        exact (LinearPMap.mem_restrictScalars_domain ℝ _).mpr x.2
      have hineq := S.real_inner_generator_nonpos ⟨(x : Y), hx⟩
      have heq :
          S.toStronglyContinuousSemigroup.generator ⟨(x : Y), hx⟩ =
            S.toStronglyContinuousSemigroup.complexGenerator hS x := by
        have h1 :
            S.toStronglyContinuousSemigroup.generator ⟨(x : Y), hx⟩ =
              ((S.toStronglyContinuousSemigroup.complexGenerator hS).restrictScalars ℝ)
                ⟨(x : Y), (LinearPMap.mem_restrictScalars_domain ℝ _).mpr x.2⟩ :=
          LinearPMap.congr_fun hgen.symm hx ((LinearPMap.mem_restrictScalars_domain ℝ _).mpr x.2)
        rw [h1, LinearPMap.restrictScalars_apply]
      rw [heq, real_inner_eq_re_inner, RCLike.re_to_complex] at hineq
      exact hineq
    · obtain ⟨x, hx⟩ := S.isMDissipative_generator.smul_sub_surjective one_pos y
      have hx' : (x : Y) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain := by
        rw [← LinearPMap.mem_restrictScalars_domain ℝ, hgen]
        exact x.2
      refine ⟨⟨(x : Y), hx'⟩, ?_⟩
      have heq :
          S.toStronglyContinuousSemigroup.generator x =
            S.toStronglyContinuousSemigroup.complexGenerator hS ⟨(x : Y), hx'⟩ := by
        have h1 :
            S.toStronglyContinuousSemigroup.generator x =
              ((S.toStronglyContinuousSemigroup.complexGenerator hS).restrictScalars ℝ)
                ⟨(x : Y), (LinearPMap.mem_restrictScalars_domain ℝ _).mpr hx'⟩ :=
          LinearPMap.congr_fun hgen.symm x.2 ((LinearPMap.mem_restrictScalars_domain ℝ _).mpr hx')
        rw [h1, LinearPMap.restrictScalars_apply]
      dsimp only
      rw [← heq]
      simpa only [one_smul] using hx
  · rintro ⟨hdiss, hsurj⟩
    have hBdiss : TauCeti.Semigroups.IsDissipative (B.restrictScalars ℝ) := by
      refine (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun x ↦ ?_
      have hx : (x : Y) ∈ B.domain :=
        (LinearPMap.mem_restrictScalars_domain ℝ B).mp x.2
      change ⟪(B.restrictScalars ℝ) x, (x : Y)⟫_ℝ ≤ 0
      rw [real_inner_eq_re_inner, RCLike.re_to_complex, LinearPMap.restrictScalars_apply]
      exact hdiss ⟨(x : Y), hx⟩
    have hm : TauCeti.Semigroups.IsMDissipative (B.restrictScalars ℝ) := by
      refine hBdiss.isMDissipative one_pos fun y ↦ ?_
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨⟨(x : Y), (LinearPMap.mem_restrictScalars_domain ℝ B).mpr x.2⟩, ?_⟩
      simpa only [one_smul, LinearPMap.restrictScalars_apply] using hx
    have hdomOrth : (B.domain.restrictScalars ℝ)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨x, hx⟩ := hsurj y
      dsimp only at hx
      have h0 : ⟪y, (x : Y)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hy (x : Y) x.2
      have hx0 : ‖(x : Y)‖ ^ 2 ≤ 0 := by
        have hre : ‖(x : Y)‖ ^ 2 - (⟪B x, (x : Y)⟫_ℂ).re = 0 := by
          have hsub : ⟪(x : Y) - B x, (x : Y)⟫_ℝ = 0 := by rwa [hx]
          rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_eq_re_inner,
            RCLike.re_to_complex] at hsub
          exact hsub
        linarith [hdiss x]
      have hxzero : (x : Y) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx0 (sq_nonneg _)))
      have hxsub : x = 0 := Subtype.ext hxzero
      have hBx : B x = 0 := by rw [hxsub]; exact B.map_zero
      rw [← hx, hxzero, hBx, sub_zero]
    have hdense : Dense ((B.restrictScalars ℝ).domain : Set Y) := by
      have htop : (B.domain.restrictScalars ℝ).topologicalClosure = ⊤ :=
        Submodule.topologicalClosure_eq_top_iff.mpr hdomOrth
      have hd : Dense ((B.domain.restrictScalars ℝ : Submodule ℝ Y) : Set Y) :=
        Submodule.dense_iff_topologicalClosure_eq_top.mpr htop
      simpa only [LinearPMap.restrictScalars_domain] using hd
    obtain ⟨S, hSgen⟩ := hm.exists_contractionSemigroup_generator_eq hdense
    have hS : S.toStronglyContinuousSemigroup.IsComplexLinear :=
      S.toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars hSgen
    exact ⟨S, hS,
      S.toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars hS hSgen⟩

/-! ### Operator-pencil resolvents, regularity, and E-radiality -/

section PencilResolvent

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- `R : Z →L[ℂ] X` is the `E`-resolvent `(s E - A)⁻¹` of the pencil `(E, A)` at `s : ℂ`. -/
structure IsEResolventAt (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) (R : Z →L[ℂ] X) : Prop where
  /-- The range of `R` is contained in `D(A)`. -/
  mem_domain : ∀ z : Z, R z ∈ A.domain
  /-- Right inverse: `(s E - A)(R z) = z` for all `z : Z`. -/
  pencil_apply : ∀ z : Z, s • E (R z) - A ⟨R z, mem_domain z⟩ = z
  /-- Left inverse: `R((s E - A) x) = x` for all `x ∈ D(A)`. -/
  apply_pencil : ∀ x : A.domain, R (s • E (x : X) - A x) = (x : X)

theorem IsEResolventAt.unique {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ} {R₁ R₂ : Z →L[ℂ] X}
    (h₁ : IsEResolventAt E A s R₁) (h₂ : IsEResolventAt E A s R₂) : R₁ = R₂ := by
  ext z
  have h := h₁.apply_pencil ⟨R₂ z, h₂.mem_domain z⟩
  dsimp only at h
  rw [h₂.pencil_apply z] at h
  exact h

theorem IsEResolventAt.pencil_injective {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ} {R : Z →L[ℂ] X}
    (h : IsEResolventAt E A s R) :
    Function.Injective (fun x : A.domain ↦ s • E (x : X) - A x) := by
  intro x₁ x₂ hx
  apply Subtype.ext
  have h1 := h.apply_pencil x₁
  have h2 := h.apply_pencil x₂
  dsimp only at hx
  rw [hx] at h1
  exact h1.symm.trans h2

theorem IsEResolventAt.pencil_surjective {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ} {R : Z →L[ℂ] X}
    (h : IsEResolventAt E A s R) :
    Function.Surjective (fun x : A.domain ↦ s • E (x : X) - A x) :=
  fun z ↦ ⟨⟨R z, h.mem_domain z⟩, h.pencil_apply z⟩

theorem IsEResolventAt.pencil_bijective {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ} {R : Z →L[ℂ] X}
    (h : IsEResolventAt E A s R) :
    Function.Bijective (fun x : A.domain ↦ s • E (x : X) - A x) :=
  ⟨h.pencil_injective, h.pencil_surjective⟩

/-- The `E`-resolvent set `ρ(E, A)` consists of all `s : ℂ` for which `(s E - A)⁻¹ ∈ L(Z, X)`. -/
def eResolventSet (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) : Set ℂ :=
  { s : ℂ | ∃ R : Z →L[ℂ] X, IsEResolventAt E A s R }

theorem mem_eResolventSet_iff (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    s ∈ eResolventSet E A ↔ ∃ R : Z →L[ℂ] X, IsEResolventAt E A s R :=
  Iff.rfl

theorem IsEResolventAt.mem_eResolventSet {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ} {R : Z →L[ℂ] X}
    (h : IsEResolventAt E A s R) : s ∈ eResolventSet E A :=
  ⟨R, h⟩

/-- The operator-pencil resolvent `(s E - A)⁻¹ : Z →L[ℂ] X` (totalized to `0` outside `ρ(E, A)`). -/
noncomputable def eResolvent (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) : Z →L[ℂ] X := by
  classical
  exact if h : s ∈ eResolventSet E A then Classical.choose h else 0

theorem eResolvent_eq_of_isEResolventAt {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ} {R : Z →L[ℂ] X}
    (h : IsEResolventAt E A s R) : eResolvent E A s = R := by
  classical
  have hs : s ∈ eResolventSet E A := h.mem_eResolventSet
  rw [eResolvent]
  split_ifs
  exact (Classical.choose_spec hs).unique h

theorem isEResolventAt_eResolvent {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ}
    (hs : s ∈ eResolventSet E A) : IsEResolventAt E A s (eResolvent E A s) := by
  classical
  rw [eResolvent]
  split_ifs
  exact Classical.choose_spec hs

theorem eResolvent_mem_domain {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ}
    (hs : s ∈ eResolventSet E A) (z : Z) : eResolvent E A s z ∈ A.domain :=
  (isEResolventAt_eResolvent hs).mem_domain z

theorem smul_map_eResolvent_sub {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ}
    (hs : s ∈ eResolventSet E A) (z : Z) :
    s • E (eResolvent E A s z) - A ⟨eResolvent E A s z, eResolvent_mem_domain hs z⟩ = z :=
  (isEResolventAt_eResolvent hs).pencil_apply z

theorem eResolvent_smul_sub_apply {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ}
    (hs : s ∈ eResolventSet E A) (x : A.domain) :
    eResolvent E A s (s • E (x : X) - A x) = (x : X) :=
  (isEResolventAt_eResolvent hs).apply_pencil x

/-- The `E`-resolvent identity:
`(s E - A)⁻¹ - (t E - A)⁻¹ = (t - s) • (s E - A)⁻¹ ∘ E ∘ (t E - A)⁻¹`. -/
theorem eResolvent_sub_eResolvent {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s t : ℂ}
    (hs : s ∈ eResolventSet E A) (ht : t ∈ eResolventSet E A) :
    eResolvent E A s - eResolvent E A t =
      (t - s) • ((eResolvent E A s).comp (E.comp (eResolvent E A t))) := by
  ext z
  have h1 :
      eResolvent E A s (s • E (eResolvent E A t z) - A ⟨eResolvent E A t z,
        eResolvent_mem_domain ht z⟩) = eResolvent E A t z :=
    eResolvent_smul_sub_apply hs ⟨eResolvent E A t z, eResolvent_mem_domain ht z⟩
  have h2 :
      s • E (eResolvent E A t z) - A ⟨eResolvent E A t z, eResolvent_mem_domain ht z⟩ =
        z + (s - t) • E (eResolvent E A t z) := by
    conv_rhs => lhs; rw [← smul_map_eResolvent_sub ht z]
    rw [sub_smul]
    abel
  rw [h2, map_add, map_smul] at h1
  simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.sub_apply,
    Pi.smul_apply, Function.comp_apply]
  have h3 :
      eResolvent E A s z - eResolvent E A t z =
        (-(s - t)) • eResolvent E A s (E (eResolvent E A t z)) := by
    apply sub_eq_of_eq_add
    calc
      eResolvent E A s z =
          (eResolvent E A s z + (s - t) • eResolvent E A s (E (eResolvent E A t z))) +
            (-(s - t)) • eResolvent E A s (E (eResolvent E A t z)) := by
          rw [neg_smul, add_neg_cancel_right]
      _ = eResolvent E A t z + (-(s - t)) • eResolvent E A s (E (eResolvent E A t z)) := by
          rw [h1]
      _ = (-(s - t)) • eResolvent E A s (E (eResolvent E A t z)) + eResolvent E A t z :=
          add_comm _ _
  rw [h3, neg_sub]

/-- Right `E`-resolvent `R^E(s, A) = (s E - A)⁻¹ E`. -/
def rightEResolvent (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) : X →L[ℂ] X :=
  (eResolvent E A s).comp E

theorem rightEResolvent_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    rightEResolvent E A s = (eResolvent E A s).comp E := by
  rfl

@[simp]
theorem rightEResolvent_apply (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) (x : X) :
    rightEResolvent E A s x = eResolvent E A s (E x) := by
  rfl

/-- Left `E`-resolvent `L^E(s, A) = E (s E - A)⁻¹`. -/
def leftEResolvent (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) : Z →L[ℂ] Z :=
  E.comp (eResolvent E A s)

theorem leftEResolvent_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    leftEResolvent E A s = E.comp (eResolvent E A s) := by
  rfl

@[simp]
theorem leftEResolvent_apply (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) (z : Z) :
    leftEResolvent E A s z = E (eResolvent E A s z) := by
  rfl

/-- Hilbert-space identity for right `E`-resolvents:
`R^E(s, A) - R^E(t, A) = (t - s) • R^E(s, A) ∘ R^E(t, A)`. -/
theorem rightEResolvent_sub_rightEResolvent {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s t : ℂ}
    (hs : s ∈ eResolventSet E A) (ht : t ∈ eResolventSet E A) :
    rightEResolvent E A s - rightEResolvent E A t =
      (t - s) • ((rightEResolvent E A s).comp (rightEResolvent E A t)) := by
  ext x
  have h := congrArg (fun T : Z →L[ℂ] X ↦ T (E x)) (eResolvent_sub_eResolvent hs ht)
  simpa only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.sub_apply,
    Pi.smul_apply, Function.comp_apply, rightEResolvent_apply] using h

/-- Hilbert-space identity for left `E`-resolvents:
`L^E(s, A) - L^E(t, A) = (t - s) • L^E(s, A) ∘ L^E(t, A)`. -/
theorem leftEResolvent_sub_leftEResolvent {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s t : ℂ}
    (hs : s ∈ eResolventSet E A) (ht : t ∈ eResolventSet E A) :
    leftEResolvent E A s - leftEResolvent E A t =
      (t - s) • ((leftEResolvent E A s).comp (leftEResolvent E A t)) := by
  ext z
  have h := congrArg E (congrArg (fun T : Z →L[ℂ] X ↦ T z) (eResolvent_sub_eResolvent hs ht))
  simpa only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, Pi.sub_apply, Pi.smul_apply, Function.comp_apply,
    leftEResolvent_apply] using h

/-- For a closed operator `A : X →ₗ.[ℂ] Z` between Banach spaces, bijectivity of
`s E - A : D(A) → Z` implies `s ∈ ρ(E, A)`. -/
theorem isEResolventAt_of_bijective [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hcl : A.IsClosed) {s : ℂ}
    (hbij : Function.Bijective (fun x : A.domain ↦ s • E (x : X) - A x)) :
    ∃ R : Z →L[ℂ] X, IsEResolventAt E A s R := by
  have _ : CompleteSpace A.graph := hcl.completeSpace_coe
  let T : A.graph →L[ℂ] Z :=
    { toFun := fun p ↦ s • E p.1.1 - p.1.2
      map_add' := fun p q ↦ by simp [smul_add]; abel
      map_smul' := fun c p ↦ by simp [smul_sub, smul_comm c s]
      cont := by
        refine Continuous.sub ?_ (continuous_snd.comp continuous_subtype_val)
        refine Continuous.const_smul ?_ s
        exact E.continuous.comp (continuous_fst.comp continuous_subtype_val) }
  have hTbij : Function.Bijective T := by
    constructor
    · intro p q hpq
      obtain ⟨⟨x, y⟩, hxy⟩ := p
      obtain ⟨⟨x', y'⟩, hxy'⟩ := q
      obtain ⟨z, hz, rfl⟩ := A.mem_graph_iff.mp hxy
      obtain ⟨z', hz', rfl⟩ := A.mem_graph_iff.mp hxy'
      subst hz hz'
      have heq := hbij.1 hpq
      subst heq
      rfl
    · intro z
      obtain ⟨x, hx⟩ := hbij.2 z
      refine ⟨⟨((x : X), A x), A.mem_graph x⟩, hx⟩
  let Teq : A.graph ≃L[ℂ] Z :=
    ContinuousLinearEquiv.ofBijective T
      ((LinearMap.ker_eq_bot).mpr hTbij.1)
      ((LinearMap.range_eq_top).mpr hTbij.2)
  let fstGraph : A.graph →L[ℂ] X :=
    (ContinuousLinearMap.fst ℂ X Z).comp A.graph.subtypeL
  let R : Z →L[ℂ] X := fstGraph.comp Teq.symm.toContinuousLinearMap
  have hmem : ∀ z : Z, R z ∈ A.domain := by
    intro z
    have hp := (Teq.symm z).2
    obtain ⟨x, hx, _⟩ := A.mem_graph_iff.mp hp
    change ((Teq.symm z : A.graph) : X × Z).1 ∈ A.domain
    rw [← hx]
    exact x.2
  refine ⟨R, ⟨hmem, fun z ↦ ?_, fun x ↦ ?_⟩⟩
  · have hp := (Teq.symm z).2
    obtain ⟨x, hx, hAx⟩ := A.mem_graph_iff.mp hp
    have hRx : R z = (x : X) := hx.symm
    have hAx' : A ⟨R z, hmem z⟩ = ((Teq.symm z : A.graph) : X × Z).2 := by
      rw [← hAx]
      congr 1
      exact Subtype.ext hRx
    rw [hAx']
    exact Teq.apply_symm_apply z
  · let p : A.graph := ⟨((x : X), A x), A.mem_graph x⟩
    have hsym : Teq.symm (s • E (x : X) - A x) = p := by
      change Teq.symm (Teq p) = p
      exact Teq.symm_apply_apply p
    change fstGraph (Teq.symm (s • E (x : X) - A x)) = (x : X)
    rw [hsym]
    rfl

/-- `s ∈ ρ(E, A)` iff `s E - A : D(A) → Z` is bijective, provided `A` is closed. -/
theorem mem_eResolventSet_iff_bijective [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hcl : A.IsClosed) (s : ℂ) :
    s ∈ eResolventSet E A ↔
      Function.Bijective (fun x : A.domain ↦ s • E (x : X) - A x) :=
  ⟨fun hs ↦ (isEResolventAt_eResolvent hs).pencil_bijective,
    fun hbij ↦ isEResolventAt_of_bijective hcl hbij |>.imp fun _ h ↦ h⟩

/-- The pair `(E, A)` is regular (`\label{section2}` Def.) if `ρ(E, A)` is nonempty. -/
def IsRegularPair (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) : Prop :=
  ∃ s : ℂ, s ∈ eResolventSet E A

theorem isRegularPair_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) :
    IsRegularPair E A = (∃ s : ℂ, s ∈ eResolventSet E A) := by
  rfl

/-- The pair `(E, A)` is irregular if `ρ(E, A)` is empty. -/
def IsIrregularPair (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) : Prop :=
  ¬ IsRegularPair E A

theorem isIrregularPair_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) :
    IsIrregularPair E A = (¬ IsRegularPair E A) := by
  rfl

/-- `E`-radiality (`(E, 0)`-radiality): every real `s > 0` lies in
`ρ(E, A)` and there exists `K > 0` such that `‖(R^E(s, A))^n‖ ≤ K / s^n` and
`‖(L^E(s, A))^n‖ ≤ K / s^n` for all `n : ℕ` and all `s > 0`. -/
def IsERadial (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) : Prop :=
  (∀ s : ℝ, 0 < s → (s : ℂ) ∈ eResolventSet E A) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (s : ℝ), 0 < s →
      ‖rightEResolvent E A (s : ℂ) ^ n‖ ≤ K / s ^ n ∧
        ‖leftEResolvent E A (s : ℂ) ^ n‖ ≤ K / s ^ n

theorem isERadial_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) :
    IsERadial E A =
      ((∀ s : ℝ, 0 < s → (s : ℂ) ∈ eResolventSet E A) ∧
        ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (s : ℝ), 0 < s →
          ‖rightEResolvent E A (s : ℂ) ^ n‖ ≤ K / s ^ n ∧
            ‖leftEResolvent E A (s : ℂ) ^ n‖ ≤ K / s ^ n) := by
  rfl

end PencilResolvent

/-! ### Coercive positive operators and weighted inner-product space -/

section CoerciveEnergy

/-- Any positive, boundedly invertible operator `T` on a complex Hilbert space `H` is coercive:
`∃ c > 0, ∀ x, c * ‖x‖^2 ≤ Re ⟪x, T x⟫`. -/
theorem isCoercive_of_isPositive_isUnit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsPositive) (hunit : IsUnit T) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
  obtain ⟨u, hu⟩ := hunit
  let Tinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  have hTTinv : T.comp Tinv = ContinuousLinearMap.id ℂ H := by
    change T * Tinv = 1
    rw [← hu]
    exact Units.mul_inv u
  have hTnonneg : (0 : H →L[ℂ] H) ≤ T := by simpa [ContinuousLinearMap.le_def] using hT
  let M : ℝ := ‖Tinv‖ ^ 2 * ‖T‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, fun x ↦ ?_⟩
  rw [inv_mul_le_iff₀ hM]
  by_cases hx : x = 0
  · simp [hx]
  have hsq : ‖x‖ ^ 4 ≤ (⟪x, T x⟫_ℂ).re * (⟪Tinv x, T (Tinv x)⟫_ℂ).re := by
    have hdeform := ContinuousLinearMap.sq_norm_deformedInner_le hTnonneg x (Tinv x)
    have hTx : T (Tinv x) = x := by
      have := congrArg (fun f : H →L[ℂ] H ↦ f x) hTTinv
      simpa using this
    rw [hTx, RCLike.re_to_complex, RCLike.re_to_complex] at hdeform
    have hdeform' : ‖⟪x, x⟫_ℂ‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re * (⟪Tinv x, T (Tinv x)⟫_ℂ).re := by
      simpa only [hTx] using hdeform
    rw [inner_self_eq_norm_sq_to_K] at hdeform'
    have hnorm4 : ‖(‖x‖ : ℂ) ^ 2‖ ^ 2 = ‖x‖ ^ 4 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
      ring
    simpa only [hnorm4, Complex.coe_algebraMap, Complex.ofReal_pow] using hdeform'
  have hbound : (⟪Tinv x, T (Tinv x)⟫_ℂ).re ≤ M * ‖x‖ ^ 2 := by
    have h1 : (⟪Tinv x, T (Tinv x)⟫_ℂ).re ≤ ‖T‖ * ‖Tinv x‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using T.re_deformedInner_self_le (Tinv x)
    have h2 : ‖Tinv x‖ ^ 2 ≤ ‖Tinv‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖Tinv x‖ ^ 2 ≤ (‖Tinv‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (Tinv.le_opNorm x) 2
        _ = ‖Tinv‖ ^ 2 * ‖x‖ ^ 2 := by ring
    calc (⟪Tinv x, T (Tinv x)⟫_ℂ).re
        ≤ ‖T‖ * (‖Tinv‖ ^ 2 * ‖x‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg T))
      _ = ‖Tinv‖ ^ 2 * ‖T‖ * ‖x‖ ^ 2 := by ring
      _ ≤ M * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hmul : ‖x‖ ^ 4 ≤ (⟪x, T x⟫_ℂ).re * (M * ‖x‖ ^ 2) :=
    hsq.trans (mul_le_mul_of_nonneg_left hbound (by
      simpa [RCLike.re_to_complex] using
        ContinuousLinearMap.re_deformedInner_self_nonneg hTnonneg x))
  have hmul' : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ ((⟪x, T x⟫_ℂ).re * M) * ‖x‖ ^ 2 := by
    calc ‖x‖ ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ 4 := by ring
      _ ≤ (⟪x, T x⟫_ℂ).re * (M * ‖x‖ ^ 2) := hmul
      _ = ((⟪x, T x⟫_ℂ).re * M) * ‖x‖ ^ 2 := by ring
  linarith [le_of_mul_le_mul_right hmul' hxpos]

/-- Type wrapper equipping a complex inner-product space `H` with the weighted inner product
`⟪x, y⟫_T = ⟪x, T y⟫_H` induced by a positive coercive operator `T : H →L[ℂ] H`. -/
structure EnergySpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) where
  /-- The underlying vector in `H`. -/
  val : H

namespace EnergySpace

section Instances

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : H →L[ℂ] H} {hT : T.IsPositive}
  {hc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re}

@[ext]
theorem ext {x y : EnergySpace T hT hc} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance instAddCommGroup : AddCommGroup (EnergySpace T hT hc) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg x := ⟨-x.val⟩
  neg_add_cancel _ := ext (neg_add_cancel _)
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := ext (add_comm _ _)

instance instModule : Module ℂ (EnergySpace T hT hc) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem val_zero : (0 : EnergySpace T hT hc).val = 0 := by rfl
@[simp] theorem val_add (x y : EnergySpace T hT hc) : (x + y).val = x.val + y.val := by rfl
@[simp]
theorem val_sub (x y : EnergySpace T hT hc) : (x - y).val = x.val - y.val := by
  simp only [sub_eq_add_neg]; rfl
@[simp] theorem val_neg (x : EnergySpace T hT hc) : (-x).val = -x.val := by rfl
@[simp] theorem val_smul (c : ℂ) (x : EnergySpace T hT hc) : (c • x).val = c • x.val := by rfl

/-- The `InnerProductSpace.Core` structure underlying `EnergySpace T hT hc`. -/
@[instance_reducible]
def energyCore (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) :
    InnerProductSpace.Core ℂ (EnergySpace T hT hc) where
  inner x y := ⟪x.val, T y.val⟫_ℂ
  conj_inner_symm x y := by
    rw [inner_conj_symm, hT.inner_left_eq_inner_right]
  re_inner_nonneg x := hT.re_inner_nonneg_right x.val
  definite x hx := by
    obtain ⟨c, hcpos, hcoer⟩ := hc
    have hre : (⟪x.val, T x.val⟫_ℂ).re = 0 := by rw [hx, Complex.zero_re]
    have hnorm : c * ‖x.val‖ ^ 2 ≤ 0 := by linarith [hcoer x.val]
    have hsq0 : ‖x.val‖ ^ 2 ≤ 0 := by nlinarith
    have hx0 : x.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    exact ext hx0
  add_left x y z := by simp [inner_add_left]
  smul_left x y r := by simp [inner_smul_left]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (EnergySpace T hT hc) :=
  (energyCore T hT hc).toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (EnergySpace T hT hc) :=
  let _ := energyCore T hT hc
  { toInner := (energyCore T hT hc).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)).norm_smul_le
    norm_sq_eq_re_inner x := by
      change (Real.sqrt (RCLike.re ⟪x.val, T x.val⟫_ℂ)) ^ 2 = RCLike.re ⟪x.val, T x.val⟫_ℂ
      exact Real.sq_sqrt (hT.re_inner_nonneg_right x.val)
    conj_inner_symm := (energyCore T hT hc).conj_inner_symm
    add_left := (energyCore T hT hc).add_left
    smul_left := (energyCore T hT hc).smul_left }

@[simp]
theorem inner_eq (x y : EnergySpace T hT hc) : ⟪x, y⟫_ℂ = ⟪x.val, T y.val⟫_ℂ := by
  rfl

theorem norm_sq_eq (x : EnergySpace T hT hc) : ‖x‖ ^ 2 = (⟪x.val, T x.val⟫_ℂ).re := by
  rw [@norm_sq_eq_re_inner ℂ (EnergySpace T hT hc), inner_eq, RCLike.re_to_complex]

theorem norm_le_sqrt_mul (x : EnergySpace T hT hc) : ‖x‖ ≤ Real.sqrt ‖T‖ * ‖x.val‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt ‖T‖ * ‖x.val‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow, Real.sq_sqrt (norm_nonneg T)]
    simpa [RCLike.re_to_complex] using T.re_deformedInner_self_le x.val
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

theorem coercive_norm_le (x : EnergySpace T hT hc) :
    ∃ c : ℝ, 0 < c ∧ c * ‖x.val‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨c, hcpos, hcoer⟩ := hc
  refine ⟨c, hcpos, ?_⟩
  rw [norm_sq_eq]
  exact hcoer x.val

/-- Bounded linear isomorphism identifying `EnergySpace T hT hc` with `H`. -/
noncomputable def toUnderlying : EnergySpace T hT hc ≃L[ℂ] H :=
  let toFunLin : EnergySpace T hT hc →ₗ[ℂ] H :=
    { toFun := val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invFunLin : H →ₗ[ℂ] EnergySpace T hT hc :=
    { toFun := fun x ↦ ⟨x⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let c : ℝ := Classical.choose hc
  let hc_spec : 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := Classical.choose_spec hc
  { toLinearEquiv :=
      { toFun := val
        invFun := fun x ↦ ⟨x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := by
      have hbound : ∀ x : EnergySpace T hT hc, ‖toFunLin x‖ ≤ (Real.sqrt c)⁻¹ * ‖x‖ := by
        intro x
        have hsq : ‖toFunLin x‖ ^ 2 ≤ ((Real.sqrt c)⁻¹ * ‖x‖) ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hc_spec.1.le, norm_sq_eq]
          rw [inv_mul_eq_div, le_div_iff₀ hc_spec.1, mul_comm]
          exact hc_spec.2 x.val
        rw [← Real.sqrt_sq (norm_nonneg _),
          ← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))]
        exact Real.sqrt_le_sqrt hsq
      exact (toFunLin.mkContinuous (Real.sqrt c)⁻¹ hbound).continuous
    continuous_invFun := by
      have hbound : ∀ x : H, ‖invFunLin x‖ ≤ Real.sqrt ‖T‖ * ‖x‖ := fun x ↦ norm_le_sqrt_mul ⟨x⟩
      exact (invFunLin.mkContinuous (Real.sqrt ‖T‖) hbound).continuous }

@[simp]
theorem toUnderlying_apply (x : EnergySpace T hT hc) : toUnderlying x = x.val := by
  rfl

@[simp]
theorem toUnderlying_symm_val (x : H) :
    (toUnderlying (T := T) (hT := hT) (hc := hc) |>.symm x).val = x := by
  rfl

noncomputable instance instCompleteSpace [CompleteSpace H] :
    CompleteSpace (EnergySpace T hT hc) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e : EnergySpace T hT hc ≃L[ℂ] H := toUnderlying
  have hu' : CauchySeq (fun n ↦ e (u n)) :=
    e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨e.symm y, ?_⟩
  have ht := (e.symm.continuous.continuousAt (x := y)).tendsto.comp hy
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using ht

end Instances

end EnergySpace

end CoerciveEnergy

/-! ### Dissipative-Hamiltonian orthogonal decomposition -/

section Decomposition

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- The dynamic subspace `X₁ := ran(Q* E) ⊆ X`. -/
def dynSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) : Submodule ℂ X :=
  LinearMap.range ((Q : X →L[ℂ] Z).adjoint ∘L E : X →ₗ[ℂ] X)

theorem dynSubspace_def (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) :
    dynSubspace E Q = LinearMap.range ((Q : X →L[ℂ] Z).adjoint ∘L E : X →ₗ[ℂ] X) := by
  rfl

/-- The algebraic subspace `X₂ := ker E ⊆ X`. -/
def algSubspace (E : X →L[ℂ] Z) : Submodule ℂ X :=
  LinearMap.ker (E : X →ₗ[ℂ] Z)

omit [CompleteSpace X] [CompleteSpace Z] in
theorem algSubspace_def (E : X →L[ℂ] Z) :
    algSubspace E = LinearMap.ker (E : X →ₗ[ℂ] Z) := by
  rfl

omit [CompleteSpace X] [CompleteSpace Z] in
theorem mem_algSubspace_iff (E : X →L[ℂ] Z) (x : X) : x ∈ algSubspace E ↔ E x = 0 := by
  rfl

/-- Since `Q*` is invertible, `ker(Q* E) = ker E`. -/
theorem ker_adjoint_comp_eq_algSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) :
    LinearMap.ker ((Q : X →L[ℂ] Z).adjoint ∘L E : X →ₗ[ℂ] X) = algSubspace E := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    algSubspace_def]
  constructor
  · intro hx
    refine ext_inner_left ℂ fun z ↦ ?_
    have hz : (Q : X →L[ℂ] Z).adjoint (E x) = 0 := hx
    obtain ⟨w, hw⟩ := Q.surjective z
    rw [inner_zero_right, ← hw, ← ContinuousLinearEquiv.coe_coe Q,
      ← ContinuousLinearMap.adjoint_inner_right (Q : X →L[ℂ] Z) w (E x), hz, inner_zero_right]
  · intro hx
    rw [hx, map_zero]

/-- `Q* E` has closed range whenever `ran E` is closed. -/
theorem isClosed_dynSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z)) :
    IsClosed (dynSubspace E Q : Set X) := by
  have hbij : Function.Bijective ((Q : X →L[ℂ] Z).adjoint) := by
    refine ⟨fun z₁ z₂ h ↦ ?_, fun x ↦ ?_⟩
    · refine ext_inner_left ℂ fun y ↦ ?_
      obtain ⟨x, rfl⟩ := Q.surjective y
      rw [← ContinuousLinearEquiv.coe_coe Q,
        ← ContinuousLinearMap.adjoint_inner_right (Q : X →L[ℂ] Z) x z₁, h,
        ContinuousLinearMap.adjoint_inner_right (Q : X →L[ℂ] Z) x z₂]
    · have hadj : ((Q : X →L[ℂ] Z).adjoint).comp (Q.symm : Z →L[ℂ] X).adjoint =
          ContinuousLinearMap.id ℂ X := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have h1 : (Q.symm : Z →L[ℂ] X).comp (Q : X →L[ℂ] Z) = ContinuousLinearMap.id ℂ X := by
          ext u; simp
        rw [h1, ContinuousLinearMap.adjoint_id]
      refine ⟨(Q.symm : Z →L[ℂ] X).adjoint x, ?_⟩
      exact congrArg (fun f : X →L[ℂ] X ↦ f x) hadj
  let QadjEq : Z ≃L[ℂ] X :=
    ContinuousLinearEquiv.ofBijective (Q : X →L[ℂ] Z).adjoint
      ((LinearMap.ker_eq_bot).mpr hbij.1)
      ((LinearMap.range_eq_top).mpr hbij.2)
  have hset :
      (dynSubspace E Q : Set X) = QadjEq.symm ⁻¹' (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z) := by
    ext x
    simp only [SetLike.mem_coe, dynSubspace_def, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Set.mem_preimage]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      apply QadjEq.injective
      rw [QadjEq.apply_symm_apply]
      exact hu
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      change QadjEq (E u) = x
      rw [hu, QadjEq.apply_symm_apply]
  rw [hset]
  exact hEclosed.preimage QadjEq.symm.continuous

theorem dynSubspace_eq_algSubspace_orthogonal (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    dynSubspace E Q = (algSubspace E)ᗮ := by
  have hcl : IsClosed (dynSubspace E Q : Set X) := isClosed_dynSubspace E Q hEclosed
  have _ : CompleteSpace (dynSubspace E Q) := hcl.completeSpace_coe
  have hsub : (dynSubspace E Q)ᗮ = algSubspace E := by
    ext x
    rw [← ker_adjoint_comp_eq_algSubspace E Q]
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, dynSubspace_def,
      LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    constructor
    · intro hx
      have hself : ⟪x, ((Q : X →L[ℂ] Z).adjoint ∘L E) x⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (hx _ ⟨x, rfl⟩)
      refine ext_inner_left ℂ fun w ↦ ?_
      rw [inner_zero_right]
      have hcs := ContinuousLinearMap.sq_norm_deformedInner_le
        (by simpa [ContinuousLinearMap.le_def] using hEQ) w x
      rw [RCLike.re_to_complex, RCLike.re_to_complex, hself, Complex.zero_re, mul_zero] at hcs
      have hnorm0 : ‖⟪w, ((Q : X →L[ℂ] Z).adjoint ∘L E) x⟫_ℂ‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      exact norm_eq_zero.mp hnorm0
    · rintro hx _ ⟨u, rfl⟩
      change ⟪((Q : X →L[ℂ] Z).adjoint ∘L E) u, x⟫_ℂ = 0
      rw [hEQ.inner_left_eq_inner_right, ContinuousLinearMap.comp_apply, hx, inner_zero_right]
  rw [← hsub, Submodule.orthogonal_orthogonal]

/-- Orthogonal complement decomposition `X₁ ⊥ X₂`. -/
theorem dynSubspace_inf_algSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    dynSubspace E Q ⊓ algSubspace E = ⊥ := by
  rw [dynSubspace_eq_algSubspace_orthogonal E Q hEclosed hEQ, inf_comm]
  exact Submodule.inf_orthogonal_eq_bot _

/-- Orthogonal complement decomposition `X₁ ⊔ X₂ = ⊤`. -/
theorem dynSubspace_sup_algSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    dynSubspace E Q ⊔ algSubspace E = ⊤ := by
  have hclKer : IsClosed (algSubspace E : Set X) :=
    isClosed_singleton.preimage E.continuous
  have _ : CompleteSpace (algSubspace E) := hclKer.completeSpace_coe
  rw [dynSubspace_eq_algSubspace_orthogonal E Q hEclosed hEQ, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- The restricted operator `Ẽ := (Q* E)|_{X₁} ∈ L(X₁)`. -/
def tildeE (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) :
    dynSubspace E Q →L[ℂ] dynSubspace E Q :=
  ((Q : X →L[ℂ] Z).adjoint ∘L E).codRestrict (dynSubspace E Q)
    (fun x ↦ ⟨x, rfl⟩) |>.comp (dynSubspace E Q).subtypeL

@[simp]
theorem coe_tildeE_apply (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (x : dynSubspace E Q) :
    (tildeE E Q x : X) = (Q : X →L[ℂ] Z).adjoint (E (x : X)) := by
  rfl

theorem tildeE_isPositive (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    (tildeE E Q).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, Submodule.coe_inner, coe_tildeE_apply]
    exact hEQ.inner_left_eq_inner_right (x : X) (y : X)
  · simp only [Submodule.coe_inner, coe_tildeE_apply]
    exact hEQ.inner_nonneg_left (x : X)

theorem tildeE_bijective (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    Function.Bijective (tildeE E Q) := by
  have hcl := isClosed_dynSubspace E Q hEclosed
  have _ : CompleteSpace (dynSubspace E Q) := hcl.completeSpace_coe
  constructor
  · intro x₁ x₂ h
    apply Subtype.ext
    have hker : (x₁ - x₂ : X) ∈ LinearMap.ker ((Q : X →L[ℂ] Z).adjoint ∘L E : X →ₗ[ℂ] X) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, map_sub]
      have h' := congrArg Subtype.val h
      simp only [coe_tildeE_apply] at h'
      rw [map_sub, h', sub_self]
    rw [ker_adjoint_comp_eq_algSubspace] at hker
    have hdyn : (x₁ - x₂ : X) ∈ dynSubspace E Q := Submodule.sub_mem _ x₁.2 x₂.2
    have hbot : (x₁ - x₂ : X) ∈ (⊥ : Submodule ℂ X) := by
      rw [← dynSubspace_inf_algSubspace E Q hEclosed hEQ]
      exact ⟨hdyn, hker⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hbot)
  · rintro ⟨y, u, hu⟩
    have hsup := dynSubspace_sup_algSubspace E Q hEclosed hEQ
    have hu' : u ∈ dynSubspace E Q ⊔ algSubspace E := hsup.symm ▸ Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu'
    refine ⟨⟨u₁, hu₁⟩, Subtype.ext ?_⟩
    dsimp only
    rw [coe_tildeE_apply, ← hu]
    have hu₂0 : E u₂ = 0 := hu₂
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, map_add, hu₂0,
      map_zero, add_zero]

theorem isUnit_tildeE (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    IsUnit (tildeE E Q) := by
  have hcl := isClosed_dynSubspace E Q hEclosed
  have _ : CompleteSpace (dynSubspace E Q) := hcl.completeSpace_coe
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr (tildeE_bijective E Q hEclosed hEQ)

theorem tildeE_coercive (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : dynSubspace E Q, c * ‖x‖ ^ 2 ≤ (⟪x, tildeE E Q x⟫_ℂ).re := by
  have hcl := isClosed_dynSubspace E Q hEclosed
  have _ : CompleteSpace (dynSubspace E Q) := hcl.completeSpace_coe
  exact isCoercive_of_isPositive_isUnit (tildeE_isPositive E Q hEQ)
    (isUnit_tildeE E Q hEclosed hEQ)

/-- Bounded inverse `Ẽ⁻¹ ∈ L(X₁)`. -/
noncomputable def tildeEInv (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    dynSubspace E Q ≃L[ℂ] dynSubspace E Q :=
  have _ : CompleteSpace (dynSubspace E Q) := (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  let hbij := tildeE_bijective E Q hEclosed hEQ
  ContinuousLinearEquiv.ofBijective (tildeE E Q)
    ((LinearMap.ker_eq_bot).mpr hbij.1)
    ((LinearMap.range_eq_top).mpr hbij.2)

@[simp]
theorem tildeEInv_apply (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) (x : dynSubspace E Q) :
    tildeEInv E Q hEclosed hEQ x = tildeE E Q x := by
  rfl

/-- The Hilbert space `(X₁, ⟨·, ·⟩_{X₁})` with `⟨x, y⟩_{X₁} = ⟨x, Ẽ y⟩_X`. -/
abbrev DynSpace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :=
  EnergySpace (tildeE E Q) (tildeE_isPositive E Q hEQ) (tildeE_coercive E Q hEclosed hEQ)

/-- Constrained domain `D := { x ∈ D(A Q) : Q* A Q x ∈ X₁ }`. -/
def constrainedDom (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z) :
    Submodule ℂ X where
  carrier :=
    { x : X | ∃ hx : Q x ∈ A.domain, (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, hx⟩) ∈ dynSubspace E Q }
  zero_mem' := by
    have h0mem : Q (0 : X) ∈ A.domain := by rw [map_zero]; exact A.domain.zero_mem
    refine ⟨h0mem, ?_⟩
    have h0 : (⟨Q (0 : X), h0mem⟩ : A.domain) = 0 := Subtype.ext (map_zero Q)
    rw [h0, A.map_zero, map_zero]
    exact (dynSubspace E Q).zero_mem
  add_mem' := by
    rintro x y ⟨hx, hQx⟩ ⟨hy, hQy⟩
    have hmem : Q (x + y) ∈ A.domain := by rw [map_add]; exact A.domain.add_mem hx hy
    refine ⟨hmem, ?_⟩
    have heq : (⟨Q (x + y), hmem⟩ : A.domain) = ⟨Q x, hx⟩ + ⟨Q y, hy⟩ := by ext; simp
    rw [heq, A.map_add, map_add]
    exact (dynSubspace E Q).add_mem hQx hQy
  smul_mem' := by
    rintro c x ⟨hx, hQx⟩
    have hmem : Q (c • x) ∈ A.domain := by rw [map_smul]; exact A.domain.smul_mem c hx
    refine ⟨hmem, ?_⟩
    have heq : (⟨Q (c • x), hmem⟩ : A.domain) = c • ⟨Q x, hx⟩ := by ext; simp
    rw [heq, A.map_smul, map_smul]
    exact (dynSubspace E Q).smul_mem c hQx

theorem mem_constrainedDom_iff (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z) (x : X) :
    x ∈ constrainedDom E Q A ↔
      ∃ hx : Q x ∈ A.domain, (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, hx⟩) ∈ dynSubspace E Q := by
  rfl

/-- Complementary codomain space `Z₁ = ran E`. -/
def outDynSubspace (E : X →L[ℂ] Z) : Submodule ℂ Z :=
  LinearMap.range (E : X →ₗ[ℂ] Z)

/-- Complementary codomain space `Z₂ = Z₁ᗮ = ker(E Q⁻¹)`. -/
def outAlgSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) : Submodule ℂ Z :=
  LinearMap.ker ((E.comp (Q.symm : Z →L[ℂ] X) : Z →ₗ[ℂ] Z))

theorem outDynSubspace_orthogonal_eq_outAlgSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    (outDynSubspace E)ᗮ = outAlgSubspace E Q := by
  have hpos : (E.comp (Q.symm : Z →L[ℂ] X)).IsPositive := by
    have hid : E.comp (Q.symm : Z →L[ℂ] X) =
        (Q.symm : Z →L[ℂ] X).adjoint ∘L ((Q : X →L[ℂ] Z).adjoint ∘L E) ∘L (Q.symm : Z →L[ℂ] X) := by
      ext u
      have hcomp : ((Q : X →L[ℂ] Z).comp (Q.symm : Z →L[ℂ] X)) = ContinuousLinearMap.id ℂ Z := by
        ext w; simp
      have hadj : (Q.symm : Z →L[ℂ] X).adjoint.comp (Q : X →L[ℂ] Z).adjoint =
          ContinuousLinearMap.id ℂ Z := by
        rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun f : Z →L[ℂ] Z ↦ f (E (Q.symm u))) hadj.symm
    rw [hid]
    exact hEQ.adjoint_conj (Q.symm : Z →L[ℂ] X)
  ext z
  simp only [Submodule.mem_orthogonal, outDynSubspace, outAlgSubspace, LinearMap.mem_range,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  constructor
  · intro hz
    have hself : ⟪z, E (Q.symm z)⟫_ℂ = 0 := inner_eq_zero_symm.mp (hz _ ⟨Q.symm z, rfl⟩)
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [inner_zero_right]
    have hcs := ContinuousLinearMap.sq_norm_deformedInner_le
      (by simpa [ContinuousLinearMap.le_def] using hpos) w z
    rw [RCLike.re_to_complex, RCLike.re_to_complex] at hcs
    have hzre : (⟪z, (E.comp (Q.symm : Z →L[ℂ] X)) z⟫_ℂ).re = 0 := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hself, Complex.zero_re]
    rw [hzre, mul_zero] at hcs
    have hnorm0 : ‖⟪w, (E.comp (Q.symm : Z →L[ℂ] X)) z⟫_ℂ‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    exact norm_eq_zero.mp hnorm0
  · rintro hz _ ⟨x, rfl⟩
    rw [inner_eq_zero_symm]
    simp only [ContinuousLinearEquiv.coe_coe] at hz
    have h1 : ⟪z, E x⟫_ℂ = ⟪(E.comp (Q.symm : Z →L[ℂ] X)) z, Q x⟫_ℂ := by
      calc ⟪z, E x⟫_ℂ = ⟪z, (E.comp (Q.symm : Z →L[ℂ] X)) (Q x)⟫_ℂ := by simp
        _ = ⟪(E.comp (Q.symm : Z →L[ℂ] X)) z, Q x⟫_ℂ := (hpos.isSymmetric z (Q x)).symm
    simp only [h1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hz,
      inner_zero_left]

omit [CompleteSpace X] [CompleteSpace Z] in
theorem image_algSubspace_eq_outAlgSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) :
    (Q '' (algSubspace E : Set X)) = (outAlgSubspace E Q : Set Z) := by
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, algSubspace_def, outAlgSubspace, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Q.symm_apply_apply] using hx
  · intro hz
    exact ⟨Q.symm z, hz, Q.apply_symm_apply z⟩

/-- Domain of the reduced operator `A_r` on `DynSpace E Q`. -/
def reducedDom (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    Submodule ℂ (DynSpace E Q hEclosed hEQ) where
  carrier := { x₁ : DynSpace E Q hEclosed hEQ |
    ∃ x₂ ∈ algSubspace E, (x₁.val : X) + x₂ ∈ constrainedDom E Q A }
  zero_mem' := ⟨0, (algSubspace E).zero_mem, by
    simp only [EnergySpace.val_zero, Submodule.coe_zero, add_zero]
    exact (constrainedDom E Q A).zero_mem⟩
  add_mem' := by
    rintro x₁ y₁ ⟨x₂, hx₂, hx⟩ ⟨y₂, hy₂, hy⟩
    refine ⟨x₂ + y₂, (algSubspace E).add_mem hx₂ hy₂, ?_⟩
    simp only [EnergySpace.val_add, Submodule.coe_add]
    have heq : (x₁.val : X) + (y₁.val : X) + (x₂ + y₂) =
        ((x₁.val : X) + x₂) + ((y₁.val : X) + y₂) := by abel
    rw [heq]
    exact (constrainedDom E Q A).add_mem hx hy
  smul_mem' := by
    rintro c x₁ ⟨x₂, hx₂, hx⟩
    refine ⟨c • x₂, (algSubspace E).smul_mem c hx₂, ?_⟩
    simp only [EnergySpace.val_smul, Submodule.coe_smul]
    have heq : c • (x₁.val : X) + c • x₂ = c • ((x₁.val : X) + x₂) := by rw [smul_add]
    rw [heq]
    exact (constrainedDom E Q A).smul_mem c hx

theorem mem_reducedDom_iff (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x₁ : DynSpace E Q hEclosed hEQ) :
    x₁ ∈ reducedDom E Q A hEclosed hEQ ↔
      ∃ x₂ ∈ algSubspace E, (x₁.val : X) + x₂ ∈ constrainedDom E Q A := by
  rfl

/-- Under `X₂ ∩ D = {0}`, the algebraic companion `x₂ ∈ X₂` in `D(A_r)` is unique. -/
theorem unique_alg_companion (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hker : algSubspace E ⊓ constrainedDom E Q A = ⊥)
    {x₁ : X} {x₂ x₂' : X} (hx₂ : x₂ ∈ algSubspace E) (hx₂' : x₂' ∈ algSubspace E)
    (hD : x₁ + x₂ ∈ constrainedDom E Q A) (hD' : x₁ + x₂' ∈ constrainedDom E Q A) :
    x₂ = x₂' := by
  have hsub : x₂ - x₂' ∈ algSubspace E ⊓ constrainedDom E Q A := by
    refine ⟨(algSubspace E).sub_mem hx₂ hx₂', ?_⟩
    have heq : x₂ - x₂' = (x₁ + x₂) - (x₁ + x₂') := by abel
    rw [heq]
    exact (constrainedDom E Q A).sub_mem hD hD'
  rw [hker] at hsub
  exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hsub)

/-- The reduced operator `A_r : D(A_r) ⊂ X₁ → X₁`. -/
noncomputable def reducedOp (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker : algSubspace E ⊓ constrainedDom E Q A = ⊥) :
    DynSpace E Q hEclosed hEQ →ₗ.[ℂ] DynSpace E Q hEclosed hEQ where
  domain := reducedDom E Q A hEclosed hEQ
  toFun :=
    { toFun := fun x₁ ↦
        let hx := (mem_constrainedDom_iff E Q A _).mp (Classical.choose_spec x₁.2).2
        ⟨(tildeEInv E Q hEclosed hEQ).symm
          ⟨(Q : X →L[ℂ] Z).adjoint (A ⟨Q ((x₁.1.val : X) + Classical.choose x₁.2), hx.1⟩),
            hx.2⟩⟩
      map_add' := fun x₁ y₁ ↦ by
        apply EnergySpace.ext
        apply (tildeEInv E Q hEclosed hEQ).injective
        simp only [EnergySpace.val_add, map_add, ContinuousLinearEquiv.apply_symm_apply]
        apply Subtype.ext
        dsimp only [Submodule.coe_add]
        have hsx := Classical.choose_spec x₁.2
        have hsy := Classical.choose_spec y₁.2
        have hsxy := Classical.choose_spec (x₁ + y₁).2
        have huniq :
            Classical.choose (x₁ + y₁).2 =
              Classical.choose x₁.2 + Classical.choose y₁.2 := by
          refine unique_alg_companion E Q A hker hsxy.1 ((algSubspace E).add_mem hsx.1 hsy.1)
            hsxy.2 ?_
          have heq :
              ((x₁ + y₁).1.val : X) + (Classical.choose x₁.2 + Classical.choose y₁.2) =
                ((x₁.1.val : X) + Classical.choose x₁.2) +
                  ((y₁.1.val : X) + Classical.choose y₁.2) := by
            simp only [EnergySpace.val_add, Submodule.coe_add]
            abel
          rw [heq]
          exact (constrainedDom E Q A).add_mem hsx.2 hsy.2
        have hdomEq :
            (⟨Q (((x₁ + y₁).1.val : X) + Classical.choose (x₁ + y₁).2),
              ((mem_constrainedDom_iff E Q A _).mp hsxy.2).1⟩ : A.domain) =
              ⟨Q ((x₁.1.val : X) + Classical.choose x₁.2),
                ((mem_constrainedDom_iff E Q A _).mp hsx.2).1⟩ +
              ⟨Q ((y₁.1.val : X) + Classical.choose y₁.2),
                ((mem_constrainedDom_iff E Q A _).mp hsy.2).1⟩ := by
          apply Subtype.ext
          simp only [Submodule.coe_add]
          rw [huniq]
          simp only [EnergySpace.val_add, Submodule.coe_add]
          rw [← map_add]
          congr 1
          abel
        have hA :
            A ⟨Q (((x₁ + y₁).1.val : X) + Classical.choose (x₁ + y₁).2),
                ((mem_constrainedDom_iff E Q A _).mp hsxy.2).1⟩ =
              A ⟨Q ((x₁.1.val : X) + Classical.choose x₁.2),
                  ((mem_constrainedDom_iff E Q A _).mp hsx.2).1⟩ +
                A ⟨Q ((y₁.1.val : X) + Classical.choose y₁.2),
                  ((mem_constrainedDom_iff E Q A _).mp hsy.2).1⟩ := by
          rw [hdomEq, A.map_add]
        simpa only [EnergySpace.val_add, Submodule.coe_add, map_add] using
          congrArg (Q : X →L[ℂ] Z).adjoint hA
      map_smul' := fun c x₁ ↦ by
        apply EnergySpace.ext
        apply (tildeEInv E Q hEclosed hEQ).injective
        simp only [EnergySpace.val_smul, ContinuousLinearEquiv.map_smul,
          ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply]
        apply Subtype.ext
        dsimp only [Submodule.coe_smul]
        have hsx := Classical.choose_spec x₁.2
        have hscx := Classical.choose_spec (c • x₁).2
        have huniq : Classical.choose (c • x₁).2 = c • Classical.choose x₁.2 := by
          refine unique_alg_companion E Q A hker hscx.1 ((algSubspace E).smul_mem c hsx.1)
            hscx.2 ?_
          have heq :
              ((c • x₁).1.val : X) + c • Classical.choose x₁.2 =
                c • ((x₁.1.val : X) + Classical.choose x₁.2) := by
            simp only [EnergySpace.val_smul, Submodule.coe_smul, smul_add]
          rw [heq]
          exact (constrainedDom E Q A).smul_mem c hsx.2
        have hdomEq :
            (⟨Q (((c • x₁).1.val : X) + Classical.choose (c • x₁).2),
              ((mem_constrainedDom_iff E Q A _).mp hscx.2).1⟩ : A.domain) =
              c • ⟨Q ((x₁.1.val : X) + Classical.choose x₁.2),
                ((mem_constrainedDom_iff E Q A _).mp hsx.2).1⟩ := by
          apply Subtype.ext
          simp only [SetLike.val_smul]
          rw [huniq]
          simp only [EnergySpace.val_smul, Submodule.coe_smul, ← smul_add, map_smul]
        have hA :
            A ⟨Q (((c • x₁).1.val : X) + Classical.choose (c • x₁).2),
                ((mem_constrainedDom_iff E Q A _).mp hscx.2).1⟩ =
              c • A ⟨Q ((x₁.1.val : X) + Classical.choose x₁.2),
                ((mem_constrainedDom_iff E Q A _).mp hsx.2).1⟩ := by
          rw [hdomEq, A.map_smul]
        simpa only [EnergySpace.val_smul, Submodule.coe_smul, map_smul] using
          congrArg (Q : X →L[ℂ] Z).adjoint hA }

@[simp]
theorem reducedOp_domain (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker : algSubspace E ⊓ constrainedDom E Q A = ⊥) :
    (reducedOp E Q A hEclosed hEQ hker).domain = reducedDom E Q A hEclosed hEQ := by
  rfl

theorem reducedOp_apply_eq (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker : algSubspace E ⊓ constrainedDom E Q A = ⊥)
    (x₁ : (reducedOp E Q A hEclosed hEQ hker).domain)
    {x₂ : X} (hx₂ : x₂ ∈ algSubspace E) (hx : (x₁.1.val : X) + x₂ ∈ constrainedDom E Q A) :
    tildeE E Q (reducedOp E Q A hEclosed hEQ hker x₁).val =
      ⟨(Q : X →L[ℂ] Z).adjoint (A ⟨Q ((x₁.1.val : X) + x₂),
        ((mem_constrainedDom_iff E Q A _).mp hx).1⟩),
        ((mem_constrainedDom_iff E Q A _).mp hx).2⟩ := by
  change tildeE E Q ((tildeEInv E Q hEclosed hEQ).symm _) = _
  rw [← tildeEInv_apply E Q hEclosed hEQ, (tildeEInv E Q hEclosed hEQ).apply_symm_apply]
  apply Subtype.ext
  have huniq : Classical.choose x₁.2 = x₂ :=
    unique_alg_companion E Q A hker (Classical.choose_spec x₁.2).1 hx₂
      (Classical.choose_spec x₁.2).2 hx
  have hdomEq :
      (⟨Q ((x₁.1.val : X) + Classical.choose x₁.2),
        ((mem_constrainedDom_iff E Q A _).mp (Classical.choose_spec x₁.2).2).1⟩ : A.domain) =
        ⟨Q ((x₁.1.val : X) + x₂), ((mem_constrainedDom_iff E Q A _).mp hx).1⟩ := by
    apply Subtype.ext
    dsimp only
    rw [huniq]
  change
    (Q : X →L[ℂ] Z).adjoint
      (A ⟨Q ((x₁.1.val : X) + Classical.choose x₁.2),
        ((mem_constrainedDom_iff E Q A _).mp (Classical.choose_spec x₁.2).2).1⟩) =
      (Q : X →L[ℂ] Z).adjoint (A ⟨Q ((x₁.1.val : X) + x₂),
        ((mem_constrainedDom_iff E Q A _).mp hx).1⟩)
  rw [hdomEq]

end Decomposition

end Papers.arxiv_2611_12721

end
