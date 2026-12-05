module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, "Spectral
   Numbers in Tate Rabinowitz Floer Homology", arXiv:2609.39951,
   https://arxiv.org/abs/2609.39951, DOI: https://doi.org/10.3842/SIGMA.2026.098. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2609_39951.OscillatorSpectrum
public import Papers.arxiv_2609_39951.TateRabinowitzAction
public import TauCeti.Geometry.Manifold.ContMDiff.Pi
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.MFDeriv.Pi

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Iterated Tate Rabinowitz Action Functional and Multi-Oscillator Critical Orbits

This module formalizes finite products of exact symplectic manifolds, the componentwise `m`-torus
reparametrization action on the smooth free loop space, the `m`-fold iterated Tate space
`𝒯^m_M = (𝓛_M × ℝ) ×_{T^m} (𝓛_ℂ × ℝ)^m`, the descended `m`-fold iterated Rabinowitz action
functional `𝔄^H_κ`, and the smooth symplectic geometry of `m` uncoupled harmonic oscillators on
`ℂ^m` under standard Lean axioms.

For the multi-oscillator Hamiltonian `μ_{E, ϖ}(z) = ∑_i π ϖ_i ‖z_i‖² - E` on `ℂ^m`, we prove that
its sublevel set `{μ_{E, ϖ} ≤ 0}` is a nonempty compact convex ellipsoid when `0 < E` and `ϖ > 0`,
compute its Hamiltonian vector field `(X_{μ_{E, ϖ}}(z))_i = 2π ϖ_i i z_i`, construct the smooth
coordinate critical orbits `coordOscillatorLoop E ϖ i₀ d r` together with their `T^m`-equivariance
and critical action `E * (d / ϖ_{i₀})`, verify the smooth critical generator action formula
`𝔄^{E, ϖ}_κ(u^±_{ν, k}) = ⟨κ, k⟩ + E Ω_ν` on `MultiOscillatorSpectrum`, and prove that when the
frequency ratios `ϖ_i / ϖ_j` (`i ≠ j`) are irrational every nonconstant critical point (`τ ≠ 0`) is
uniquely a coordinate critical orbit `(coordOscillatorLoop E ϖ i₀ d r, d / ϖ_{i₀})`.

## Main declarations

* `Papers.arxiv_2609_39951.piSmoothOneForm`, `Papers.arxiv_2609_39951.piSmoothTwoForm`,
  `Papers.arxiv_2609_39951.isExactSymplecticForm_pi`: direct-sum smooth one-forms and two-forms
  on finite manifold products `∀ i : Fin m, M i`, preserving exact symplectic structures.
* `Papers.arxiv_2609_39951.piSumHamiltonian`, `Papers.arxiv_2609_39951.piSmoothLoopEquiv`,
  `Papers.arxiv_2609_39951.rabinowitzAction_pi`: separable sum Hamiltonians, componentwise smooth
  loop decomposition, and additivity of the Rabinowitz action functional.
* `Papers.arxiv_2609_39951.RealTorus`, `Papers.arxiv_2609_39951.torusReparamLoop`,
  `Papers.arxiv_2609_39951.IteratedTateSpace`,
  `Papers.arxiv_2609_39951.iteratedTateRabinowitzAction`: the `m`-torus `T^m`, its componentwise
  domain action on `𝓛_M`, the quotient space `𝒯^m_M`, and the descended `m`-fold iterated
  Rabinowitz action functional `𝔄^H_κ`.
* `Papers.arxiv_2609_39951.complexTupleSymplecticForm`,
  `Papers.arxiv_2609_39951.complexTupleLiouvilleForm`,
  `Papers.arxiv_2609_39951.multiOscillatorHamiltonian`,
  `Papers.arxiv_2609_39951.multiOscillatorIteratedTateAction`: exact symplectic structure,
  ellipsoid Hamiltonian `μ_{E, ϖ}`, and iterated Tate action `𝔄^{E, ϖ}_κ` on `ℂ^m`.
* `Papers.arxiv_2609_39951.coordOscillatorLoop`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.criticalTatePoint`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.iteratedTateAction_criticalTatePoint`,
  `Papers.arxiv_2609_39951.existsUnique_coordOscillatorLoop_of_isRabinowitzCriticalPoint`,
  `Papers.arxiv_2609_39951.nonconstMultiOscillatorCriticalEquiv`: smooth coordinate critical
  orbits, critical Tate representatives and action formula `⟨κ, k⟩ + E Ω_ν`, and complete
  uniqueness and classification of nonconstant critical orbits under irrational frequency ratios.

## Source correspondence

* `rabquant16.tex`, Section 5 ("The iterated Tate Rabinowitz action
  functional", lines 700–740) and Section 6 ("Several uncoupled harmonic oscillators", smooth
  symplectic geometry and critical orbits on lines 742–815, 834–861).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set MeasureTheory Filter Function
open scoped Manifold ContDiff Real

namespace Papers.arxiv_2609_39951

/-! ### Section 5: Finite product exact symplectic manifolds and separable Hamiltonians -/

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hj_int : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      have hsub : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih hj_int hf hj
      induction s using Finset.induction_on with
      | empty => exact intervalIntegrable_const
      | insert k t hk iht =>
        exact ((hsub k (Finset.mem_insert_self k t)).add
          (iht fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))).congr
          fun _ _ ↦ (Finset.sum_insert hk).symm
    have hcongr : (∫ t in a..b, ∑ i ∈ insert j s, f i t) =
        ∫ t in a..b, (f j t + ∑ i ∈ s, f i t) :=
      intervalIntegral.integral_congr fun _ _ ↦ Finset.sum_insert hj
    rw [hcongr, intervalIntegral.integral_add hj_int hs_int, Finset.sum_insert hj,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Separable sum Hamiltonian `H(x_1, …, x_m) = ∑_{i=1}^m H_i(x_i)` on `∀ i : Fin m, M i`. -/
def piSumHamiltonian {m : ℕ} {M : Fin m → Type*} (H : ∀ i : Fin m, M i → ℝ)
    (x : ∀ i : Fin m, M i) : ℝ :=
  ∑ i : Fin m, H i (x i)

/-- Unfolding formula for `piSumHamiltonian`. -/
theorem piSumHamiltonian_def {m : ℕ} {M : Fin m → Type*} (H : ∀ i : Fin m, M i → ℝ)
    (x : ∀ i : Fin m, M i) : piSumHamiltonian H x = ∑ i : Fin m, H i (x i) := (rfl)

@[simp, grind =]
theorem piSumHamiltonian_apply {m : ℕ} {M : Fin m → Type*} (H : ∀ i : Fin m, M i → ℝ)
    (x : ∀ i : Fin m, M i) : piSumHamiltonian H x = ∑ i : Fin m, H i (x i) := (rfl)

section ProductManifold

variable {m : ℕ}
  {Eₘ : Fin m → Type*} [∀ i, NormedAddCommGroup (Eₘ i)] [∀ i, NormedSpace ℝ (Eₘ i)]
  {Hₘ : Fin m → Type*} [∀ i, TopologicalSpace (Hₘ i)]
  {I : ∀ i, ModelWithCorners ℝ (Eₘ i) (Hₘ i)}
  {M : Fin m → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Hₘ i) (M i)]

/-- Identification of `TangentSpace (ModelWithCorners.pi I) x` with the coordinate product
`∀ i, TangentSpace (I i) (x i)`. -/
def tangentSpacePiEquiv (x : ∀ i : Fin m, M i) :
    TangentSpace (ModelWithCorners.pi I) x ≃L[ℝ] ∀ i : Fin m, TangentSpace (I i) (x i) :=
  ContinuousLinearEquiv.refl ℝ (∀ i : Fin m, Eₘ i)

theorem tangentSpacePiEquiv_symm_apply (x : ∀ i : Fin m, M i)
    (v : ∀ i : Fin m, TangentSpace (I i) (x i)) :
    tangentSpacePiEquiv x ((tangentSpacePiEquiv x).symm v) = v :=
  (tangentSpacePiEquiv x).apply_symm_apply v

section SmoothForms

variable [∀ i, IsManifold (I i) ∞ (M i)]

private theorem coe_sum_smoothForm {k : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → TauCeti.SmoothForm (ModelWithCorners.pi I) (∀ i : Fin m, M i) ℝ k)
    (x : ∀ i : Fin m, M i) (v : Fin k → TangentSpace (ModelWithCorners.pi I) x) :
    (∑ j ∈ s, φ j).1 x v = ∑ j ∈ s, (φ j).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TauCeti.SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, ih]

private theorem eval₂_sum_smoothTwoForm {ι : Type*} (s : Finset ι)
    (φ : ι → TauCeti.SmoothTwoForm (ModelWithCorners.pi I) (∀ i : Fin m, M i))
    (x : ∀ i : Fin m, M i) (u w : TangentSpace (ModelWithCorners.pi I) x) :
    (∑ j ∈ s, φ j).eval₂ x u w = ∑ j ∈ s, (φ j).eval₂ x u w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, TauCeti.SmoothBundleForm.eval₂_apply]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TauCeti.SmoothBundleForm.eval₂_add, ih]

/-- Direct-sum smooth one-form `λ = ⨁_{i=1}^m λ_i = ∑_i pr_i^* λ_i` on `∀ i : Fin m, M i`. -/
def piSmoothOneForm (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1) :
    TauCeti.SmoothForm (ModelWithCorners.pi I) (∀ i : Fin m, M i) ℝ 1 :=
  ∑ i : Fin m, TauCeti.SmoothForm.mpullback (Function.eval i) contMDiff_apply (α i)

/-- Unfolding formula for `piSmoothOneForm`. -/
theorem piSmoothOneForm_def (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1) :
    piSmoothOneForm α =
      ∑ i : Fin m, TauCeti.SmoothForm.mpullback (Function.eval i) contMDiff_apply (α i) := (rfl)

/-- Coordinate evaluation of `piSmoothOneForm` on a tangent vector of `∀ i : Fin m, M i`. -/
@[simp, grind =]
theorem piSmoothOneForm_apply (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1)
    (x : ∀ i : Fin m, M i) (v : Fin 1 → TangentSpace (ModelWithCorners.pi I) x) :
    (piSmoothOneForm α).1 x v =
      ∑ i : Fin m, (α i).1 (x i) (fun k ↦ tangentSpacePiEquiv x (v k) i) := by
  rw [piSmoothOneForm_def, coe_sum_smoothForm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.SmoothForm.mpullback_apply]; congr 1; funext k
  change mfderiv (ModelWithCorners.pi I) (I i) (fun y : ∀ j, M j ↦ y i) x (v k) = _
  rw [TauCeti.mfderiv_apply]; rfl

/-- Direct-sum smooth two-form `σ = ⨁_{i=1}^m σ_i = ∑_i pr_i^* σ_i` on `∀ i : Fin m, M i`. -/
def piSmoothTwoForm (σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i)) :
    TauCeti.SmoothTwoForm (ModelWithCorners.pi I) (∀ i : Fin m, M i) :=
  ∑ i : Fin m, TauCeti.SmoothForm.mpullback (Function.eval i) contMDiff_apply (σ i)

/-- Unfolding formula for `piSmoothTwoForm`. -/
theorem piSmoothTwoForm_def (σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i)) :
    piSmoothTwoForm σ =
      ∑ i : Fin m, TauCeti.SmoothForm.mpullback (Function.eval i) contMDiff_apply (σ i) := (rfl)

/-- Coordinate evaluation of `piSmoothTwoForm` on two tangent vectors of `∀ i : Fin m, M i`. -/
@[grind =]
theorem piSmoothTwoForm_eval₂ (σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i))
    (x : ∀ i : Fin m, M i) (u w : TangentSpace (ModelWithCorners.pi I) x) :
    (piSmoothTwoForm σ).eval₂ x u w =
      ∑ i : Fin m, (σ i).eval₂ (x i) (tangentSpacePiEquiv x u i) (tangentSpacePiEquiv x w i) := by
  rw [piSmoothTwoForm_def, eval₂_sum_smoothTwoForm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.SmoothForm.eval₂_mpullback]
  change (σ i).eval₂ (x i)
    (mfderiv (ModelWithCorners.pi I) (I i) (fun y : ∀ j, M j ↦ y i) x u)
    (mfderiv (ModelWithCorners.pi I) (I i) (fun y : ∀ j, M j ↦ y i) x w) = _
  rw [TauCeti.mfderiv_apply]; rfl

/-- Closed factors give a closed direct-sum two-form `piSmoothTwoForm σ`. -/
theorem isClosed_piSmoothTwoForm {σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i)}
    (hσ : ∀ i : Fin m, (σ i).IsClosed) : (piSmoothTwoForm σ).IsClosed := by
  rw [piSmoothTwoForm_def, TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
    ((hσ i).mpullback (Function.eval i) contMDiff_apply)

/-- Fiberwise nondegenerate factors give a fiberwise nondegenerate `piSmoothTwoForm σ`. -/
theorem isNondegenerate_piSmoothTwoForm {σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i)}
    (hσ : ∀ i : Fin m, (σ i).IsNondegenerate) : (piSmoothTwoForm σ).IsNondegenerate := by
  classical
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x u hu
  refine (tangentSpacePiEquiv x).injective ?_
  rw [map_zero]; funext i
  refine (TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp (hσ i)) (x i)
    (tangentSpacePiEquiv x u i) fun w_i ↦ ?_
  have hw := hu ((tangentSpacePiEquiv x).symm (Pi.single i w_i))
  rw [piSmoothTwoForm_eval₂, tangentSpacePiEquiv_symm_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hw
  · rwa [Pi.single_eq_same] at hw
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, TauCeti.SmoothBundleForm.eval₂_zero_right]

/-- Symplectic factors give a symplectic direct-sum two-form `piSmoothTwoForm σ`. -/
theorem isSymplectic_piSmoothTwoForm {σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i)}
    (hσ : ∀ i : Fin m, (σ i).IsSymplectic) : (piSmoothTwoForm σ).IsSymplectic :=
  ⟨isClosed_piSmoothTwoForm fun i ↦ (hσ i).isClosed,
    isNondegenerate_piSmoothTwoForm fun i ↦ (hσ i).isNondegenerate⟩

/-- Exterior derivative linearity and pullback naturality on `piSmoothOneForm`. -/
theorem mextDerivₗ_piSmoothOneForm (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1) :
    TauCeti.mextDerivₗ (ModelWithCorners.pi I) (F := ℝ) 1 (piSmoothOneForm α) =
      piSmoothTwoForm (fun i ↦ TauCeti.mextDerivₗ (I i) (F := ℝ) 1 (α i)) := by
  rw [piSmoothOneForm_def, piSmoothTwoForm_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    TauCeti.SmoothForm.mextDerivₗ_mpullback (Function.eval i) contMDiff_apply 1 (α i)

/-- **Product of exact symplectic manifolds**: if each `(M_i, σ_i = dα_i)` is exact symplectic,
then `(∏_i M_i, ⨁_i σ_i = d(⨁_i α_i))` is exact symplectic. -/
theorem isExactSymplecticForm_pi {σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i)}
    {α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1}
    (h : ∀ i : Fin m, IsExactSymplecticForm (σ i) (α i)) :
    IsExactSymplecticForm (piSmoothTwoForm σ) (piSmoothOneForm α) := by
  rw [isExactSymplecticForm_iff]
  refine ⟨isSymplectic_piSmoothTwoForm fun i ↦ (h i).isSymplectic, ?_⟩
  have hσ_eq : σ = fun i ↦ TauCeti.mextDerivₗ (I i) (F := ℝ) 1 (α i) :=
    funext fun i ↦ Subtype.ext ((TauCeti.mextDerivₗ_apply (I i) 1 (α i)).trans
      (h i).eq_mextDeriv.symm).symm
  have hd := congrArg Subtype.val (mextDerivₗ_piSmoothOneForm α)
  rw [TauCeti.mextDerivₗ_apply, ← hσ_eq] at hd
  exact hd.symm

end SmoothForms

/-- Smoothness of `piSumHamiltonian H` when every component Hamiltonian `H_i` is smooth. -/
theorem contMDiff_piSumHamiltonian {H : ∀ i : Fin m, M i → ℝ}
    (hH : ∀ i : Fin m, ContMDiff (I i) 𝓘(ℝ, ℝ) ∞ (H i)) :
    ContMDiff (ModelWithCorners.pi I) 𝓘(ℝ, ℝ) ∞ (piSumHamiltonian H) :=
  ContMDiff.sum fun i _ ↦ (hH i).comp contMDiff_apply

private theorem mvfderiv_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → (∀ i : Fin m, M i) → ℝ) (x : ∀ i : Fin m, M i)
    (hf : ∀ j ∈ s, MDifferentiableAt (ModelWithCorners.pi I) 𝓘(ℝ, ℝ) (f j) x)
    (u : TangentSpace (ModelWithCorners.pi I) x) :
    mvfderiv (ModelWithCorners.pi I) (fun y ↦ ∑ j ∈ s, f j y) x u =
      ∑ j ∈ s, mvfderiv (ModelWithCorners.pi I) (f j) x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [mvfderiv_const]; rfl
  | insert a s ha ih =>
    have hfa : MDifferentiableAt (ModelWithCorners.pi I) 𝓘(ℝ, ℝ) (f a) x :=
      hf a (Finset.mem_insert_self a s)
    have hfs : MDifferentiableAt (ModelWithCorners.pi I) 𝓘(ℝ, ℝ) (fun y ↦ ∑ j ∈ s, f j y) x := by
      have hsm : ∀ j ∈ s, MDifferentiableAt (ModelWithCorners.pi I) 𝓘(ℝ, ℝ) (f j) x :=
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      clear ih hfa hf ha
      induction s using Finset.induction_on with
      | empty => exact mdifferentiableAt_const
      | insert b t hb iht =>
        have hfun' : (fun y ↦ ∑ j ∈ insert b t, f j y) = f b + fun y ↦ ∑ j ∈ t, f j y :=
          funext fun _ ↦ Finset.sum_insert hb
        rw [hfun']
        exact (hsm b (Finset.mem_insert_self b t)).add
          (iht fun j hj ↦ hsm j (Finset.mem_insert_of_mem hj))
    have hfun : (fun y ↦ ∑ j ∈ insert a s, f j y) = f a + fun y ↦ ∑ j ∈ s, f j y :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, mvfderiv_add hfa hfs, add_apply, Finset.sum_insert ha,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Coordinatewise formula for `rabinowitzHamVectorField` of `piSumHamiltonian H` on a product of
finite-dimensional nondegenerate symplectic manifolds. -/
theorem rabinowitzHamVectorField_pi [∀ i, IsManifold (I i) ∞ (M i)]
    [∀ i, FiniteDimensional ℝ (Eₘ i)] {σ : ∀ i : Fin m, TauCeti.SmoothTwoForm (I i) (M i)}
    (hσ : ∀ i : Fin m, (σ i).IsNondegenerate) {H : ∀ i : Fin m, M i → ℝ} {x : ∀ i : Fin m, M i}
    (hH : ∀ i : Fin m, MDifferentiableAt (I i) 𝓘(ℝ, ℝ) (H i) (x i)) :
    tangentSpacePiEquiv x (rabinowitzHamVectorField (piSmoothTwoForm σ) (piSumHamiltonian H) x) =
      fun i ↦ rabinowitzHamVectorField (σ i) (H i) (x i) := by
  have hnd_pi : (piSmoothTwoForm σ).IsNondegenerate := isNondegenerate_piSmoothTwoForm hσ
  have heq : (tangentSpacePiEquiv x).symm (fun i ↦ rabinowitzHamVectorField (σ i) (H i) (x i)) =
      rabinowitzHamVectorField (piSmoothTwoForm σ) (piSumHamiltonian H) x := by
    refine eq_of_sub_eq_zero <|
      (TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hnd_pi) x _ fun u ↦ ?_
    rw [sub_eq_add_neg, TauCeti.SmoothBundleForm.eval₂_add_left,
      TauCeti.SmoothBundleForm.eval₂_neg_left, eval₂_rabinowitzHamVectorField_left hnd_pi,
      neg_neg, TauCeti.SmoothBundleForm.eval₂_swap, piSmoothTwoForm_eval₂,
      tangentSpacePiEquiv_symm_apply]
    have hmv : mvfderiv (ModelWithCorners.pi I) (piSumHamiltonian H) x u =
        ∑ i : Fin m,
          (σ i).eval₂ (x i) (tangentSpacePiEquiv x u i)
            (rabinowitzHamVectorField (σ i) (H i) (x i)) := by
      rw [show piSumHamiltonian H = fun y ↦ ∑ i : Fin m, H i (y i) from rfl,
        mvfderiv_finset_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eval₂_rabinowitzHamVectorField (hσ i), mvfderiv_apply_eq_mfderiv_apply,
          mvfderiv_apply_eq_mfderiv_apply]
        have hcomp := mfderiv_comp x (hH i) (TauCeti.hasMFDerivAt_apply i x).mdifferentiableAt
        change mfderiv (ModelWithCorners.pi I) 𝓘(ℝ, ℝ) ((H i) ∘ fun y : ∀ j, M j ↦ y i) x u = _
        rw [hcomp, ContinuousLinearMap.comp_apply, TauCeti.mfderiv_apply]; rfl
      · exact fun i _ ↦ (hH i).comp x (TauCeti.hasMFDerivAt_apply i x).mdifferentiableAt
    linarith [hmv]
  rw [← heq, tangentSpacePiEquiv_symm_apply]

/-- Canonical equivalence identifying a smooth loop in `∀ i : Fin m, M i` with an `m`-tuple of
smooth coordinate loops. -/
def piSmoothLoopEquiv :
    SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i) ≃
      (∀ i : Fin m, SmoothLoopSpace (I i) (M i)) where
  toFun v i := ⟨fun t ↦ v t i, contMDiff_apply.comp v.contMDiff⟩
  invFun f := ⟨fun t i ↦ f i t, contMDiff_pi_iff.mpr fun i ↦ (f i).contMDiff⟩
  left_inv v := by ext t; rfl
  right_inv f := by funext i; ext t; rfl

@[simp, grind =]
theorem piSmoothLoopEquiv_apply (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i))
    (i : Fin m) (t : AddCircle (1 : ℝ)) : piSmoothLoopEquiv v i t = v t i := (rfl)

@[simp, grind =]
theorem piSmoothLoopEquiv_symm_apply (f : ∀ i : Fin m, SmoothLoopSpace (I i) (M i))
    (t : AddCircle (1 : ℝ)) (i : Fin m) : piSmoothLoopEquiv.symm f t i = f i t := (rfl)

/-- Coordinate evaluation of `curveVelocity` for a smooth loop in `∀ i : Fin m, M i`. -/
theorem curveVelocity_piSmoothLoop
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) (t : ℝ) (i : Fin m) :
    tangentSpacePiEquiv (v (t : AddCircle (1 : ℝ)))
        (TauCeti.Manifold.curveVelocity (ModelWithCorners.pi I)
          (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t) i =
      TauCeti.Manifold.curveVelocity (I i)
        (fun s : ℝ ↦ piSmoothLoopEquiv v i (s : AddCircle (1 : ℝ))) t := by
  rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
  have hmd : ∀ j : Fin m,
      MDifferentiableAt 𝓘(ℝ, ℝ) (I j) (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ)) j) t := fun j ↦ by
    have hl := contMDiff_loopLift (piSmoothLoopEquiv v j)
    rw [loopLift_def] at hl
    exact (hl.mdifferentiable (by simp)) t
  change (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.pi I) (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t
    (1 : TangentSpace 𝓘(ℝ, ℝ) t) : ∀ j, Eₘ j) i = _
  rw [TauCeti.mfderiv_pi hmd]; rfl

/-- **Additivity of the one-form loop integral on finite manifold products**:
`∫_{S¹} v^* (⨁_i α_i) = ∑_i ∫_{S¹} v_i^* α_i`. -/
theorem integralTopForm_mpullback_piSmoothOneForm [∀ i, IsManifold (I i) ∞ (M i)]
    (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) :
    TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
        (TauCeti.SmoothForm.mpullback v v.contMDiff (piSmoothOneForm α)).1 =
      ∑ i : Fin m, TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
        (TauCeti.SmoothForm.mpullback (piSmoothLoopEquiv v i)
          (piSmoothLoopEquiv v i).contMDiff (α i)).1 := by
  rw [integralTopForm_mpullback_eq_pathIntegral, TauCeti.pathIntegral_def]
  have hcongr :
      (∫ t in (0 : ℝ)..1, (piSmoothOneForm α).1 (v (t : AddCircle (1 : ℝ)))
          fun _ ↦ TauCeti.Manifold.curveVelocity (ModelWithCorners.pi I)
            (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t) =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin m, (α i).1 (piSmoothLoopEquiv v i (t : AddCircle (1 : ℝ)))
          fun _ ↦ TauCeti.Manifold.curveVelocity (I i)
            (fun s : ℝ ↦ piSmoothLoopEquiv v i (s : AddCircle (1 : ℝ))) t :=
    intervalIntegral.integral_congr fun t _ ↦ (piSmoothOneForm_apply α _ _).trans <|
      Finset.sum_congr rfl fun i _ ↦ congrArg ((α i).1 (v (t : AddCircle (1 : ℝ)) i))
        (funext fun _ ↦ curveVelocity_piSmoothLoop v t i)
  rw [hcongr, intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integralTopForm_mpullback_eq_pathIntegral, TauCeti.pathIntegral_def]
  · intro i _
    have hl := contMDiff_loopLift (piSmoothLoopEquiv v i)
    rw [loopLift_def] at hl
    exact ((α i).isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity
      (hl.of_le (by simp)) 0 1

/-- **Product decomposition of the Rabinowitz action functional**: for continuous (in particular
smooth) Hamiltonians `H_i : M_i → ℝ`,
`𝒜^{∑_i H_i}(v, τ) = ∑_{i=1}^m 𝒜^{H_i}(v_i, τ)`. -/
theorem rabinowitzAction_pi [∀ i, IsManifold (I i) ∞ (M i)]
    (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1)
    {H : ∀ i : Fin m, M i → ℝ} (hH : ∀ i : Fin m, Continuous (H i))
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) (τ : ℝ) :
    rabinowitzAction (piSmoothOneForm α) (piSumHamiltonian H) (v, τ) =
      ∑ i : Fin m, rabinowitzAction (α i) (H i) (piSmoothLoopEquiv v i, τ) := by
  rw [rabinowitzAction_mk, integralTopForm_mpullback_piSmoothOneForm]
  have hHint : (∫ t in (0 : ℝ)..1, piSumHamiltonian H (v (t : AddCircle (1 : ℝ)))) =
      ∑ i : Fin m, ∫ t in (0 : ℝ)..1, H i (piSmoothLoopEquiv v i (t : AddCircle (1 : ℝ))) := by
    refine intervalIntegral_finset_sum Finset.univ _ 0 1 fun i _ ↦ ?_
    have hl := (contMDiff_loopLift (piSmoothLoopEquiv v i)).continuous
    rw [loopLift_def] at hl
    exact ((hH i).comp hl).intervalIntegrable 0 1
  rw [hHint, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (rabinowitzAction_mk (α i) (H i) _ τ).symm

/-! ### Torus action, iterated Tate space, and `m`-fold iterated Rabinowitz action functional -/

/-- The `m`-dimensional real torus `T^m = (S¹)^m = Fin m → AddCircle (1 : ℝ)`. -/
abbrev RealTorus (m : ℕ) : Type := Fin m → AddCircle (1 : ℝ)

/-- Componentwise domain reparametrization `(ρ_* v)(t)_i = v_i(t + ρ_i)` of a smooth loop in
`∀ i : Fin m, M i` by `ρ ∈ T^m`. -/
def torusReparamLoop (ρ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) :
    SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i) :=
  piSmoothLoopEquiv.symm fun i ↦ reparamLoop (ρ i) (piSmoothLoopEquiv v i)

/-- Unfolding formula for `torusReparamLoop`. -/
theorem torusReparamLoop_def (ρ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) :
    torusReparamLoop ρ v =
      piSmoothLoopEquiv.symm fun i ↦ reparamLoop (ρ i) (piSmoothLoopEquiv v i) := (rfl)

@[simp, grind =]
theorem torusReparamLoop_apply (ρ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i))
    (t : AddCircle (1 : ℝ)) (i : Fin m) :
    torusReparamLoop ρ v t i = v (t + ρ i) i := by
  rw [torusReparamLoop_def, piSmoothLoopEquiv_symm_apply, reparamLoop_apply,
    piSmoothLoopEquiv_apply]

@[simp, grind =]
theorem piSmoothLoopEquiv_torusReparamLoop (ρ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) (i : Fin m) :
    piSmoothLoopEquiv (torusReparamLoop ρ v) i = reparamLoop (ρ i) (piSmoothLoopEquiv v i) := by
  rw [torusReparamLoop_def, Equiv.apply_symm_apply]

@[simp]
theorem torusReparamLoop_zero (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) :
    torusReparamLoop 0 v = v := by ext t i; simp

theorem torusReparamLoop_add (ρ₁ ρ₂ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) :
    torusReparamLoop (ρ₁ + ρ₂) v = torusReparamLoop ρ₁ (torusReparamLoop ρ₂ v) := by
  ext t i; simp only [torusReparamLoop_apply, Pi.add_apply, ← add_assoc]

/-- Additive action of `RealTorus m` on `SmoothLoopSpace` of `∀ i : Fin m, M i`. -/
instance instAddActionRealTorusLoopSpace :
    AddAction (RealTorus m) (SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) where
  vadd := torusReparamLoop
  zero_vadd := torusReparamLoop_zero
  add_vadd := torusReparamLoop_add

@[simp]
theorem vadd_realTorus_loopSpace_apply (ρ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i))
    (t : AddCircle (1 : ℝ)) (i : Fin m) : (ρ +ᵥ v) t i = v (t + ρ i) i :=
  torusReparamLoop_apply ρ v t i

/-- **Invariance of the product Rabinowitz action under `T^m`**: for continuous `H_i : M_i → ℝ`,
`𝒜^{∑_i H_i}(ρ_* v, τ) = 𝒜^{∑_i H_i}(v, τ)`. -/
theorem rabinowitzAction_torusReparam [∀ i, IsManifold (I i) ∞ (M i)]
    (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1)
    {H : ∀ i : Fin m, M i → ℝ} (hH : ∀ i : Fin m, Continuous (H i))
    (ρ : RealTorus m) (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) (τ : ℝ) :
    rabinowitzAction (piSmoothOneForm α) (piSumHamiltonian H) (torusReparamLoop ρ v, τ) =
      rabinowitzAction (piSmoothOneForm α) (piSumHamiltonian H) (v, τ) := by
  rw [rabinowitzAction_pi α hH, rabinowitzAction_pi α hH]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piSmoothLoopEquiv_torusReparamLoop, ← reparamPair_mk, rabinowitzAction_reparamPair]

end ProductManifold

section IteratedTateSpace

variable {m : ℕ}
  {Eₘ : Fin m → Type*} [∀ i, NormedAddCommGroup (Eₘ i)] [∀ i, NormedSpace ℝ (Eₘ i)]
  {Hₘ : Fin m → Type*} [∀ i, TopologicalSpace (Hₘ i)]
  (I : ∀ i, ModelWithCorners ℝ (Eₘ i) (Hₘ i))
  (M : Fin m → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Hₘ i) (M i)]

/-- Diagonal `T^m`-orbit equivalence relation on `(𝓛_M × ℝ) × (𝓛_ℂ × ℝ)^m`, identifying
`((v, τ), w)` with `((torusReparamLoop ρ v, τ), fun i ↦ (targetRotateLoop (ρ i) (w i).1, (w i).2))`.
-/
def iteratedTateSetoid :
    Setoid ((SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i) × ℝ) ×
      (Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ)) where
  r x y := ∃ ρ : RealTorus m,
    y = ((torusReparamLoop ρ x.1.1, x.1.2),
      fun i ↦ (targetRotateLoop (ρ i) (x.2 i).1, (x.2 i).2))
  iseqv :=
    { refl := fun ⟨⟨_, _⟩, _⟩ ↦ ⟨0, Prod.ext (Prod.ext (by simp) rfl)
        (funext fun _ ↦ Prod.ext (by simp) rfl)⟩
      symm := by
        rintro x _ ⟨ρ, rfl⟩; refine ⟨-ρ, ?_⟩; dsimp only
        refine Prod.ext (Prod.ext ?_ rfl) (funext fun i ↦ Prod.ext ?_ rfl)
        · rw [← torusReparamLoop_add, neg_add_cancel, torusReparamLoop_zero]
        · symm
          change targetRotateLoop (-ρ i) (targetRotateLoop (ρ i) (x.2 i).1) = (x.2 i).1
          rw [← targetRotateLoop_add, neg_add_cancel, targetRotateLoop_zero]
      trans := by
        rintro x _ _ ⟨ρ₁, rfl⟩ ⟨ρ₂, rfl⟩; refine ⟨ρ₂ + ρ₁, ?_⟩; dsimp only
        refine Prod.ext (Prod.ext (torusReparamLoop_add ρ₂ ρ₁ x.1.1).symm rfl)
          (funext fun i ↦ Prod.ext (targetRotateLoop_add (ρ₂ i) (ρ₁ i) (x.2 i).1).symm rfl) }

/-- The **iterated Tate space** `𝒯^m_M = (𝓛_M × ℝ) ×_{T^m} (𝓛_ℂ × ℝ)^m`. -/
abbrev IteratedTateSpace : Type _ := Quotient (iteratedTateSetoid I M)

variable {I M}

/-- Quotient constructor `[p, w] ∈ IteratedTateSpace I M`. -/
def mkIteratedTateSpace (p : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i) × ℝ)
    (w : Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) : IteratedTateSpace I M :=
  Quotient.mk (iteratedTateSetoid I M) (p, w)

/-- Unfolding formula for `mkIteratedTateSpace`. -/
theorem mkIteratedTateSpace_def (p : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i) × ℝ)
    (w : Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    mkIteratedTateSpace p w = Quotient.mk (iteratedTateSetoid I M) (p, w) := (rfl)

/-- Quotient identification in `IteratedTateSpace` under the diagonal `T^m`-action. -/
@[simp]
theorem mkIteratedTateSpace_torusReparam (ρ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) (τ : ℝ)
    (w : Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    mkIteratedTateSpace (torusReparamLoop ρ v, τ)
        (fun i ↦ (targetRotateLoop (ρ i) (w i).1, (w i).2)) =
      mkIteratedTateSpace (v, τ) w := by
  rw [mkIteratedTateSpace_def, mkIteratedTateSpace_def]
  exact (Quotient.sound (s := iteratedTateSetoid I M) (a := ((v, τ), w))
    (b := ((torusReparamLoop ρ v, τ), fun i ↦ (targetRotateLoop (ρ i) (w i).1, (w i).2)))
    ⟨ρ, rfl⟩).symm

/-- Exact quotient equality criterion in `IteratedTateSpace`. -/
theorem mkIteratedTateSpace_eq_iff
    {p₁ p₂ : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i) × ℝ}
    {w₁ w₂ : Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ} :
    mkIteratedTateSpace p₁ w₁ = mkIteratedTateSpace p₂ w₂ ↔
      ∃ ρ : RealTorus m, p₂ = (torusReparamLoop ρ p₁.1, p₁.2) ∧
        w₂ = fun i ↦ (targetRotateLoop (ρ i) (w₁ i).1, (w₁ i).2) := by
  rw [mkIteratedTateSpace_def, mkIteratedTateSpace_def, Quotient.eq]
  change (∃ ρ : RealTorus m, (p₂, w₂) =
    ((torusReparamLoop ρ p₁.1, p₁.2),
      fun i ↦ (targetRotateLoop (ρ i) (w₁ i).1, (w₁ i).2))) ↔ _
  simp [Prod.ext_iff]

section ActionFunctional

variable [∀ i, IsManifold (I i) ∞ (M i)]

/-- The **`m`-fold iterated Rabinowitz action functional**
`𝔄^H_κ([v, τ, w, η]) = 𝒜^H(v, τ) + ∑_{i=1}^m 𝒜^{μ_{κ_i}}(w_i, η_i)`
well-defined on `IteratedTateSpace I M`. -/
def iteratedTateRabinowitzAction (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1)
    (H : ∀ i : Fin m, M i → ℝ) (κ : Fin m → ℝ) : IteratedTateSpace I M → ℝ :=
  Quotient.lift (s := iteratedTateSetoid I M)
    (fun x ↦ (∑ i : Fin m, rabinowitzAction (α i) (H i) (piSmoothLoopEquiv x.1.1 i, x.1.2)) +
      ∑ i : Fin m, rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian (κ i)) (x.2 i))
    (by
      rintro ⟨⟨v, τ⟩, w⟩ _ ⟨ρ, rfl⟩; dsimp only; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [piSmoothLoopEquiv_torusReparamLoop, ← reparamPair_mk, rabinowitzAction_reparamPair]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rabinowitzAction_targetRotateLoop])

/-- Componentwise evaluation of `iteratedTateRabinowitzAction` on `mkIteratedTateSpace (v, τ) w`. -/
@[simp, grind =]
theorem iteratedTateRabinowitzAction_mk (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1)
    (H : ∀ i : Fin m, M i → ℝ) (κ : Fin m → ℝ)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) (τ : ℝ)
    (w : Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    iteratedTateRabinowitzAction α H κ (mkIteratedTateSpace (v, τ) w) =
      (∑ i : Fin m, rabinowitzAction (α i) (H i) (piSmoothLoopEquiv v i, τ)) +
        ∑ i : Fin m, rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian (κ i)) (w i) :=
  (rfl)

/-- Product-action evaluation of `iteratedTateRabinowitzAction` on continuous Hamiltonians `H_i`:
`𝔄^H_κ([v, τ, w]) = 𝒜^{∑_i H_i}(v, τ) + ∑_{i=1}^m 𝒜^{μ_{κ_i}}(w_i)`. -/
theorem iteratedTateRabinowitzAction_mk_eq_pi
    (α : ∀ i : Fin m, TauCeti.SmoothForm (I i) (M i) ℝ 1)
    {H : ∀ i : Fin m, M i → ℝ} (hH : ∀ i : Fin m, Continuous (H i)) (κ : Fin m → ℝ)
    (v : SmoothLoopSpace (ModelWithCorners.pi I) (∀ i : Fin m, M i)) (τ : ℝ)
    (w : Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    iteratedTateRabinowitzAction α H κ (mkIteratedTateSpace (v, τ) w) =
      rabinowitzAction (piSmoothOneForm α) (piSumHamiltonian H) (v, τ) +
        ∑ i : Fin m,
          rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian (κ i)) (w i) := by
  rw [iteratedTateRabinowitzAction_mk, rabinowitzAction_pi α hH]

end ActionFunctional

end IteratedTateSpace

/-! ### Section 6: Smooth multi-oscillator geometry on `ℂ^m` -/

section MultiOscillatorGeometry

/-- Identification of `TangentSpace (ModelWithCorners.pi fun _ ↦ 𝓘(ℝ, ℂ)) z` with `Fin m → ℂ`. -/
def tangentSpaceComplexTupleEquiv {m : ℕ} (z : Fin m → ℂ) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) z ≃L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearEquiv.refl ℝ (Fin m → ℂ)

/-- Standard direct-sum smooth symplectic two-form `ω_{ℂ^m} = ⨁_{i=1}^m ω_ℂ` on `Fin m → ℂ`. -/
def complexTupleSymplecticForm (m : ℕ) :
    TauCeti.SmoothTwoForm (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ) :=
  piSmoothTwoForm fun _ : Fin m ↦ complexSymplecticForm

/-- Unfolding formula for `complexTupleSymplecticForm`. -/
theorem complexTupleSymplecticForm_def (m : ℕ) :
    complexTupleSymplecticForm m = piSmoothTwoForm fun _ : Fin m ↦ complexSymplecticForm := (rfl)

/-- Coordinate evaluation of `complexTupleSymplecticForm` on `Fin m → ℂ`. -/
@[grind =]
theorem complexTupleSymplecticForm_eval₂ (m : ℕ) (z : Fin m → ℂ)
    (u w : TangentSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) z) :
    (complexTupleSymplecticForm m).eval₂ z u w =
      ∑ i : Fin m,
        ((tangentSpaceComplexTupleEquiv z u i).re * (tangentSpaceComplexTupleEquiv z w i).im -
          (tangentSpaceComplexTupleEquiv z u i).im * (tangentSpaceComplexTupleEquiv z w i).re) := by
  rw [complexTupleSymplecticForm_def, piSmoothTwoForm_eval₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexSymplecticForm_eval₂]; rfl

/-- Standard radial Liouville one-form `λ_{ℂ^m} = ⨁_{i=1}^m λ_ℂ` on `Fin m → ℂ`. -/
def complexTupleLiouvilleForm (m : ℕ) :
    TauCeti.SmoothForm (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ) ℝ 1 :=
  piSmoothOneForm fun _ : Fin m ↦ complexLiouvilleForm

/-- Unfolding formula for `complexTupleLiouvilleForm`. -/
theorem complexTupleLiouvilleForm_def (m : ℕ) :
    complexTupleLiouvilleForm m = piSmoothOneForm fun _ : Fin m ↦ complexLiouvilleForm := (rfl)

/-- `(ℂ^m, ω_{ℂ^m}, λ_{ℂ^m})` is an exact symplectic manifold. -/
theorem isExactSymplecticForm_complexTuple (m : ℕ) :
    IsExactSymplecticForm (complexTupleSymplecticForm m) (complexTupleLiouvilleForm m) :=
  isExactSymplecticForm_pi fun _ ↦ isExactSymplecticForm_complex

/-- Multi-oscillator Hamiltonian `μ_{E, ϖ}(z_1, …, z_m) = (∑_{i=1}^m π ϖ_i ‖z_i‖²) - E` on
`Fin m → ℂ`. -/
def multiOscillatorHamiltonian {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (z : Fin m → ℂ) : ℝ :=
  (∑ i : Fin m, Real.pi * ϖ i * ‖z i‖ ^ 2) - E

/-- Unfolding formula for `multiOscillatorHamiltonian`. -/
theorem multiOscillatorHamiltonian_def {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (z : Fin m → ℂ) :
    multiOscillatorHamiltonian E ϖ z = (∑ i : Fin m, Real.pi * ϖ i * ‖z i‖ ^ 2) - E := (rfl)

@[simp, grind =]
theorem multiOscillatorHamiltonian_apply {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (z : Fin m → ℂ) :
    multiOscillatorHamiltonian E ϖ z = (∑ i : Fin m, Real.pi * ϖ i * ‖z i‖ ^ 2) - E := (rfl)

/-- Real-coordinate formula for `multiOscillatorHamiltonian`. -/
theorem multiOscillatorHamiltonian_eq_re_im {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (z : Fin m → ℂ) :
    multiOscillatorHamiltonian E ϖ z =
      (∑ i : Fin m, Real.pi * ϖ i * ((z i).re ^ 2 + (z i).im ^ 2)) - E := by
  rw [multiOscillatorHamiltonian_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `multiOscillatorHamiltonian E ϖ` is `C^∞` on `Fin m → ℂ`. -/
theorem contDiff_multiOscillatorHamiltonian {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) :
    ContDiff ℝ ∞ (multiOscillatorHamiltonian E ϖ) := by
  rw [funext (multiOscillatorHamiltonian_eq_re_im E ϖ)]
  refine (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_).sub contDiff_const
  have hproj : ContDiff ℝ ∞ (fun z : Fin m → ℂ ↦ z i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℂ) i).contDiff
  exact ((Complex.reCLM.contDiff.comp hproj).pow 2).add ((Complex.imCLM.contDiff.comp hproj).pow 2)

/-- `multiOscillatorHamiltonian E ϖ` is smooth on `(Fin m → ℂ, ModelWithCorners.pi _)`. -/
theorem contMDiff_multiOscillatorHamiltonian {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (multiOscillatorHamiltonian E ϖ) := by
  rw [funext (multiOscillatorHamiltonian_eq_re_im E ϖ)]
  refine (ContMDiff.sum fun i _ ↦ ?_).sub contMDiff_const
  exact (contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).add
    (Complex.imCLM.contDiff.pow 2))).contMDiff.comp contMDiff_apply

/-- Continuity of `multiOscillatorHamiltonian E ϖ`. -/
theorem continuous_multiOscillatorHamiltonian {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) :
    Continuous (multiOscillatorHamiltonian E ϖ) :=
  (contDiff_multiOscillatorHamiltonian E ϖ).continuous

/-- **Convexity of the ellipsoid sublevel set** `{z | μ_{E, ϖ}(z) ≤ 0}` for `ϖ ≥ 0`. -/
theorem convex_sublevel_multiOscillatorHamiltonian {m : ℕ} (E : ℝ) {ϖ : Fin m → ℝ}
    (hϖ : ∀ i : Fin m, 0 ≤ ϖ i) :
    Convex ℝ {z : Fin m → ℂ | multiOscillatorHamiltonian E ϖ z ≤ 0} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, multiOscillatorHamiltonian_apply] at hz₁ hz₂ ⊢
  have hcoord (i : Fin m) : Real.pi * ϖ i * ‖(a • z₁ + b • z₂) i‖ ^ 2 ≤
      a * (Real.pi * ϖ i * ‖z₁ i‖ ^ 2) + b * (Real.pi * ϖ i * ‖z₂ i‖ ^ 2) := by
    have htri : ‖(a • z₁ + b • z₂) i‖ ≤ a * ‖z₁ i‖ + b * ‖z₂ i‖ :=
      (norm_add_le (a • z₁ i) (b • z₂ i)).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖(a • z₁ + b • z₂) i‖ ^ 2 ≤ (a * ‖z₁ i‖ + b * ‖z₂ i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖z₁ i‖ + b * ‖z₂ i‖) ^ 2 ≤ a * ‖z₁ i‖ ^ 2 + b * ‖z₂ i‖ ^ 2 := by
      have hid : a * ‖z₁ i‖ ^ 2 + b * ‖z₂ i‖ ^ 2 - (a * ‖z₁ i‖ + b * ‖z₂ i‖) ^ 2 =
          a * b * (‖z₁ i‖ - ‖z₂ i‖) ^ 2 := by
        rw [show a = 1 - b by linarith]; ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖z₁ i‖ - ‖z₂ i‖)), hid]
    have hmul := mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (mul_nonneg Real.pi_pos.le (hϖ i))
    linarith
  have hsum : (∑ i : Fin m, Real.pi * ϖ i * ‖(a • z₁ + b • z₂) i‖ ^ 2) ≤
      a * (∑ i : Fin m, Real.pi * ϖ i * ‖z₁ i‖ ^ 2) +
        b * (∑ i : Fin m, Real.pi * ϖ i * ‖z₂ i‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have haE := mul_le_mul_of_nonneg_left (show ∑ i, Real.pi * ϖ i * ‖z₁ i‖ ^ 2 ≤ E by linarith) ha
  have hbE := mul_le_mul_of_nonneg_left (show ∑ i, Real.pi * ϖ i * ‖z₂ i‖ ^ 2 ≤ E by linarith) hb
  have habE : a * E + b * E = E := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Compactness of the ellipsoid sublevel set** `{z | μ_{E, ϖ}(z) ≤ 0}` when `∀ i, 0 < ϖ i`. -/
theorem isCompact_sublevel_multiOscillatorHamiltonian {m : ℕ} (E : ℝ) {ϖ : Fin m → ℝ}
    (hϖ : ∀ i : Fin m, 0 < ϖ i) :
    IsCompact {z : Fin m → ℂ | multiOscillatorHamiltonian E ϖ z ≤ 0} := by
  let R : Fin m → ℝ := fun i ↦ Real.sqrt (max E 0 / (Real.pi * ϖ i))
  have hbox : IsCompact (Set.univ.pi fun i : Fin m ↦ Metric.closedBall (0 : ℂ) (R i)) :=
    isCompact_univ_pi fun i ↦ ProperSpace.isCompact_closedBall (0 : ℂ) (R i)
  refine hbox.of_isClosed_subset
    (isClosed_le (continuous_multiOscillatorHamiltonian E ϖ) continuous_const) fun z hz i _ ↦ ?_
  simp only [Set.mem_ofPred_eq, multiOscillatorHamiltonian_apply] at hz
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (z i))]
  refine Real.sqrt_le_sqrt ((le_div_iff₀ (mul_pos Real.pi_pos (hϖ i))).mpr ?_)
  rw [mul_comm]
  have hterm : Real.pi * ϖ i * ‖z i‖ ^ 2 ≤ ∑ j : Fin m, Real.pi * ϖ j * ‖z j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin m ↦ Real.pi * ϖ j * ‖z j‖ ^ 2)
      (fun j _ ↦ mul_nonneg (mul_nonneg Real.pi_pos.le (hϖ j).le) (sq_nonneg ‖z j‖))
      (Finset.mem_univ i)
  exact (hterm.trans (by linarith)).trans (le_max_left E 0)

/-- For `0 < E` and `∀ i, 0 < ϖ i`, `{z | μ_{E, ϖ}(z) ≤ 0}` is a nonempty compact convex ellipsoid
in `ℂ^m`. -/
theorem isCompact_and_convex_sublevel_multiOscillatorHamiltonian {m : ℕ} {E : ℝ} (hE : 0 < E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i) :
    IsCompact {z : Fin m → ℂ | multiOscillatorHamiltonian E ϖ z ≤ 0} ∧
      Convex ℝ {z : Fin m → ℂ | multiOscillatorHamiltonian E ϖ z ≤ 0} ∧
      {z : Fin m → ℂ | multiOscillatorHamiltonian E ϖ z ≤ 0}.Nonempty :=
  ⟨isCompact_sublevel_multiOscillatorHamiltonian E hϖ,
    convex_sublevel_multiOscillatorHamiltonian E fun i ↦ (hϖ i).le, ⟨0, by simp [hE.le]⟩⟩

/-- **Hamiltonian vector field of `multiOscillatorHamiltonian` on `ℂ^m`**:
`(X_{μ_{E, ϖ}}(z))_i = 2π ϖ_i i z_i`. -/
@[simp]
theorem rabinowitzHamVectorField_multiOscillatorHamiltonian {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ)
    (z : Fin m → ℂ) (i : Fin m) :
    tangentSpaceComplexTupleEquiv z
        (rabinowitzHamVectorField (complexTupleSymplecticForm m)
          (multiOscillatorHamiltonian E ϖ) z) i =
      (2 * Real.pi * ϖ i * Complex.I) * z i := by
  have : NeZero m := ⟨Nat.ne_of_gt i.pos⟩
  have hnd : ∀ _ : Fin m, complexSymplecticForm.IsNondegenerate :=
    fun _ ↦ isExactSymplecticForm_complex.isNondegenerate
  let Hc : Fin m → ℂ → ℝ := fun j ζ ↦ Real.pi * ϖ j * ‖ζ‖ ^ 2 - E / (m : ℝ)
  have hHc_re (j : Fin m) : Hc j = fun ζ : ℂ ↦
      Real.pi * ϖ j * (ζ.re ^ 2 + ζ.im ^ 2) - E / (m : ℝ) := by
    funext ζ; dsimp only [Hc]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hH_eq : multiOscillatorHamiltonian E ϖ = piSumHamiltonian Hc := by
    funext y
    rw [multiOscillatorHamiltonian_apply, piSumHamiltonian_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ E (Nat.cast_ne_zero.mpr (NeZero.ne m))]
  have hHc_md (j : Fin m) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (Hc j) (z j) := by
    have hsm : ContDiff ℝ ∞ (Hc j) := by
      rw [hHc_re j]
      exact (contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).add
        (Complex.imCLM.contDiff.pow 2))).sub contDiff_const
    exact (hsm.differentiable (by simp) (z j)).mdifferentiableAt
  have hpi := congrFun
    (rabinowitzHamVectorField_pi (I := fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) hnd hHc_md) i
  rw [← complexTupleSymplecticForm_def, ← hH_eq] at hpi
  have hX : rabinowitzHamVectorField complexSymplecticForm (Hc i) =
      fun ζ : ℂ ↦ (NormedSpace.fromTangentSpace ζ).symm
        ((2 * Real.pi * ϖ i * Complex.I) * ζ) := by
    symm
    rw [← eq_rabinowitzHamVectorField_iff isExactSymplecticForm_complex.isNondegenerate]
    intro ζ u
    rw [complexSymplecticForm_eval₂, ContinuousLinearEquiv.apply_symm_apply]
    have hfd : HasFDerivAt (Hc i) ((2 * Real.pi * ϖ i * ζ.re) • Complex.reCLM +
        (2 * Real.pi * ϖ i * ζ.im) • Complex.imCLM) ζ := by
      rw [hHc_re i]
      refine ((((Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)).const_mul
        (Real.pi * ϖ i)).sub_const (E / (m : ℝ))).congr_fderiv ?_
      ext ξ; simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        smul_eq_mul, nsmul_eq_mul]; ring
    rw [mvfderiv_eq_fderiv, hfd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    let u' : ℂ := NormedSpace.fromTangentSpace ζ u
    change u'.re * ((2 * ↑Real.pi * ↑(ϖ i) * Complex.I) * ζ).im -
        u'.im * ((2 * ↑Real.pi * ↑(ϖ i) * Complex.I) * ζ).re =
      ((2 * Real.pi * ϖ i * ζ.re) • Complex.reCLM +
        (2 * Real.pi * ϖ i * ζ.im) • Complex.imCLM) u'
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hpi' := congrArg (NormedSpace.fromTangentSpace (z i)) hpi
  rw [congrFun hX (z i), ContinuousLinearEquiv.apply_symm_apply] at hpi'
  exact hpi'

/-- Decomposition of the multi-oscillator Rabinowitz action into coordinate actions plus `E * τ`. -/
theorem rabinowitzAction_multiOscillatorHamiltonian_eq_sum {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ)
    (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ)) (τ : ℝ) :
    rabinowitzAction (complexTupleLiouvilleForm m) (multiOscillatorHamiltonian E ϖ) (v, τ) =
      (∑ i : Fin m, rabinowitzAction complexLiouvilleForm
        (fun z : ℂ ↦ Real.pi * ϖ i * ‖z‖ ^ 2) (piSmoothLoopEquiv v i, τ)) + E * τ := by
  let H₀ : Fin m → ℂ → ℝ := fun i z ↦ Real.pi * ϖ i * ‖z‖ ^ 2
  have hH₀_cont : ∀ i : Fin m, Continuous (H₀ i) :=
    fun _ ↦ continuous_const.mul (continuous_norm.pow 2)
  have hpi := rabinowitzAction_pi (fun _ : Fin m ↦ complexLiouvilleForm) hH₀_cont v τ
  rw [← complexTupleLiouvilleForm_def] at hpi
  rw [← hpi, rabinowitzAction_mk, rabinowitzAction_mk]
  have hsub : (∫ t in (0 : ℝ)..1, multiOscillatorHamiltonian E ϖ (v (t : AddCircle (1 : ℝ)))) =
      (∫ t in (0 : ℝ)..1, piSumHamiltonian H₀ (v (t : AddCircle (1 : ℝ)))) - E := by
    have hsm : ContMDiff (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (piSumHamiltonian H₀) := contMDiff_piSumHamiltonian fun i ↦ by
      have heq : H₀ i = fun ζ : ℂ ↦ Real.pi * ϖ i * (ζ.re ^ 2 + ζ.im ^ 2) := by
        funext ζ; dsimp only [H₀]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact (contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).add
        (Complex.imCLM.contDiff.pow 2))).contMDiff
    have hl := (contMDiff_loopLift v).continuous
    rw [loopLift_def] at hl
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ piSumHamiltonian H₀ (v (t : AddCircle (1 : ℝ)))) volume 0 1 :=
      (hsm.continuous.comp hl).intervalIntegrable 0 1
    have heq : (fun t : ℝ ↦ multiOscillatorHamiltonian E ϖ (v (t : AddCircle (1 : ℝ)))) =
        fun t : ℝ ↦ piSumHamiltonian H₀ (v (t : AddCircle (1 : ℝ))) - E := rfl
    rw [heq, intervalIntegral.integral_sub hint intervalIntegrable_const]
    simp
  rw [hsub]; ring

/-- `T^m`-invariance of the multi-oscillator Rabinowitz action functional on `ℂ^m`. -/
@[simp]
theorem rabinowitzAction_multiOscillatorHamiltonian_torusReparam {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ)
    (ρ : RealTorus m)
    (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ)) (τ : ℝ) :
    rabinowitzAction (complexTupleLiouvilleForm m) (multiOscillatorHamiltonian E ϖ)
        (torusReparamLoop ρ v, τ) =
      rabinowitzAction (complexTupleLiouvilleForm m) (multiOscillatorHamiltonian E ϖ) (v, τ) := by
  rw [rabinowitzAction_multiOscillatorHamiltonian_eq_sum,
    rabinowitzAction_multiOscillatorHamiltonian_eq_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piSmoothLoopEquiv_torusReparamLoop, ← reparamPair_mk, rabinowitzAction_reparamPair]

/-- The **multi-oscillator `m`-fold iterated Tate Rabinowitz action functional**
`𝔄^{E, ϖ}_κ = 𝔄^{μ_{E, ϖ}}_κ : 𝒯^m_{ℂ^m} → ℝ`. -/
def multiOscillatorIteratedTateAction {m : ℕ} (E : ℝ) (ϖ κ : Fin m → ℝ) :
    IteratedTateSpace (fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (fun _ : Fin m ↦ ℂ) → ℝ :=
  Quotient.lift
    (s := iteratedTateSetoid (fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (fun _ : Fin m ↦ ℂ))
    (fun x ↦ rabinowitzAction (complexTupleLiouvilleForm m) (multiOscillatorHamiltonian E ϖ) x.1 +
      ∑ i : Fin m, rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian (κ i)) (x.2 i))
    (by
      rintro ⟨⟨v, τ⟩, w⟩ _ ⟨ρ, rfl⟩; dsimp only
      rw [rabinowitzAction_multiOscillatorHamiltonian_torusReparam]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rabinowitzAction_targetRotateLoop])

/-- Evaluation of `multiOscillatorIteratedTateAction` on `mkIteratedTateSpace (v, τ) w`. -/
@[simp, grind =]
theorem multiOscillatorIteratedTateAction_mk {m : ℕ} (E : ℝ) (ϖ κ : Fin m → ℝ)
    (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ)) (τ : ℝ)
    (w : Fin m → SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    multiOscillatorIteratedTateAction E ϖ κ (mkIteratedTateSpace (v, τ) w) =
      rabinowitzAction (complexTupleLiouvilleForm m) (multiOscillatorHamiltonian E ϖ) (v, τ) +
        ∑ i : Fin m, rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian (κ i)) (w i) :=
  (rfl)

/-- For `m ≥ 1` (`[NeZero m]`), `multiOscillatorIteratedTateAction E ϖ κ` coincides with
`iteratedTateRabinowitzAction` for the equal-energy-split coordinate Hamiltonians
`z_i ↦ π ϖ_i ‖z_i‖² - E / m`. -/
theorem multiOscillatorIteratedTateAction_eq_iteratedTateRabinowitzAction
    {m : ℕ} [NeZero m] (E : ℝ) (ϖ κ : Fin m → ℝ) :
    multiOscillatorIteratedTateAction E ϖ κ =
      iteratedTateRabinowitzAction (fun _ : Fin m ↦ complexLiouvilleForm)
        (fun i z ↦ Real.pi * ϖ i * ‖z‖ ^ 2 - E / (m : ℝ)) κ := by
  funext q; refine Quotient.inductionOn q fun ⟨⟨v, τ⟩, w⟩ ↦ ?_
  let Hc : Fin m → ℂ → ℝ := fun i z ↦ Real.pi * ϖ i * ‖z‖ ^ 2 - E / (m : ℝ)
  have hHc : ∀ i : Fin m, Continuous (Hc i) :=
    fun _ ↦ (continuous_const.mul (continuous_norm.pow 2)).sub continuous_const
  change multiOscillatorIteratedTateAction E ϖ κ (mkIteratedTateSpace (v, τ) w) =
    iteratedTateRabinowitzAction (fun _ : Fin m ↦ complexLiouvilleForm) Hc κ
      (mkIteratedTateSpace (v, τ) w)
  rw [multiOscillatorIteratedTateAction_mk, iteratedTateRabinowitzAction_mk_eq_pi _ hHc]
  congr 1; rw [complexTupleLiouvilleForm_def]
  have hH_eq : multiOscillatorHamiltonian E ϖ = piSumHamiltonian Hc := by
    funext z
    rw [multiOscillatorHamiltonian_apply, piSumHamiltonian_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ E (Nat.cast_ne_zero.mpr (NeZero.ne m))]
  rw [hH_eq]

end MultiOscillatorGeometry

/-! ### Coordinate critical orbits, smooth critical action formula, and orbit classification -/

section CoordinateCriticalOrbits

private theorem curveVelocity_complexTuple_apply {m : ℕ}
    (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ))
    (t : ℝ) (j : Fin m) :
    tangentSpaceComplexTupleEquiv (v (t : AddCircle (1 : ℝ)))
        (TauCeti.Manifold.curveVelocity (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ))
          (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t) j =
      deriv (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ)) j) t := by
  have hcv := congrArg
    (NormedSpace.fromTangentSpace
      (piSmoothLoopEquiv (I := fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) v j (t : AddCircle (1 : ℝ))))
    (curveVelocity_piSmoothLoop (I := fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) v t j)
  rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.curveVelocity_eq_deriv] at hcv
  exact hcv

/-- Smooth coordinate oscillator loop in `ℂ^m` moving in coordinate `i₀` along
`targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d)` and `0` in all coordinates `j ≠ i₀`. -/
def coordOscillatorLoop {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (i₀ : Fin m) (d : ℤ)
    (r : AddCircle (1 : ℝ)) :
    SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ) := by
  classical
  exact piSmoothLoopEquiv.symm fun j ↦
    if j = i₀ then targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) else constSmoothLoop 0

/-- Component loop of `coordOscillatorLoop` in coordinate `j`. -/
theorem piSmoothLoopEquiv_coordOscillatorLoop {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (i₀ : Fin m)
    (d : ℤ) (r : AddCircle (1 : ℝ)) (j : Fin m) :
    piSmoothLoopEquiv (coordOscillatorLoop E ϖ i₀ d r) j =
      if j = i₀ then targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) else constSmoothLoop 0 := by
  classical
  dsimp only [coordOscillatorLoop]; rw [Equiv.apply_symm_apply]

/-- Unfolding formula for `coordOscillatorLoop` at `(t, j)`. -/
theorem coordOscillatorLoop_def {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (i₀ : Fin m)
    (d : ℤ) (r : AddCircle (1 : ℝ)) (t : AddCircle (1 : ℝ)) (j : Fin m) :
    coordOscillatorLoop E ϖ i₀ d r t j =
      if j = i₀ then targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) t else 0 := by
  rw [← piSmoothLoopEquiv_apply, piSmoothLoopEquiv_coordOscillatorLoop]; split_ifs <;> simp

@[simp, grind =]
theorem coordOscillatorLoop_apply {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (i₀ : Fin m)
    (d : ℤ) (r : AddCircle (1 : ℝ)) (t : AddCircle (1 : ℝ)) (j : Fin m) :
    coordOscillatorLoop E ϖ i₀ d r t j =
      if j = i₀ then targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) t else 0 :=
  coordOscillatorLoop_def E ϖ i₀ d r t j

@[simp]
theorem piSmoothLoopEquiv_coordOscillatorLoop_self {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ) (i₀ : Fin m)
    (d : ℤ) (r : AddCircle (1 : ℝ)) :
    piSmoothLoopEquiv (coordOscillatorLoop E ϖ i₀ d r) i₀ =
      targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) := by
  rw [piSmoothLoopEquiv_coordOscillatorLoop]; simp

theorem piSmoothLoopEquiv_coordOscillatorLoop_of_ne {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ)
    {i₀ j : Fin m} (hj : j ≠ i₀) (d : ℤ) (r : AddCircle (1 : ℝ)) :
    piSmoothLoopEquiv (coordOscillatorLoop E ϖ i₀ d r) j = constSmoothLoop 0 := by
  rw [piSmoothLoopEquiv_coordOscillatorLoop]; simp [hj]

/-- Zero-multiplier critical points `(v, 0)` on `ℂ^m` are constant loops on `{μ_{E, ϖ} = 0}`. -/
theorem isRabinowitzCriticalPoint_zero_multiOscillator_iff {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ)
    (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ)) :
    IsRabinowitzCriticalPoint (complexTupleSymplecticForm m) (multiOscillatorHamiltonian E ϖ)
        (v, 0) ↔
      ∃ z₀ : Fin m → ℂ, multiOscillatorHamiltonian E ϖ z₀ = 0 ∧ v = constSmoothLoop z₀ :=
  isRabinowitzCriticalPoint_zero_iff (complexTupleSymplecticForm m)
    (multiOscillatorHamiltonian E ϖ) v

/-- **Critical-point property of coordinate oscillator orbits** (for all `d : ℤ`, both `d ≠ 0`
and `d = 0`): when `0 ≤ E` and `∀ i, 0 < ϖ i`, `(coordOscillatorLoop E ϖ i₀ d r, d / ϖ i₀)` is a
critical point of the multi-oscillator Rabinowitz action functional. -/
theorem isRabinowitzCriticalPoint_coordOscillatorLoop {m : ℕ} {E : ℝ} (hE : 0 ≤ E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i) (i₀ : Fin m) (d : ℤ) (r : AddCircle (1 : ℝ)) :
    IsRabinowitzCriticalPoint (complexTupleSymplecticForm m) (multiOscillatorHamiltonian E ϖ)
      (coordOscillatorLoop E ϖ i₀ d r, (d : ℝ) / ϖ i₀) := by
  have hplane := isRabinowitzCriticalPoint_planeWindingLoop (div_nonneg hE (hϖ i₀).le) d r
  rw [isRabinowitzCriticalPoint_iff_real] at hplane ⊢
  rcases hplane with ⟨hp_vel, hp_H⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine (tangentSpaceComplexTupleEquiv _).injective ?_
    funext j
    rw [curveVelocity_complexTuple_apply, map_smul, Pi.smul_apply,
      rabinowitzHamVectorField_multiOscillatorHamiltonian]
    by_cases hj : j = i₀
    · subst hj
      have hfun : (fun s : ℝ ↦ coordOscillatorLoop E ϖ j d r (s : AddCircle (1 : ℝ)) j) =
          fun s : ℝ ↦ targetRotateLoop r (planeWindingLoop (E / ϖ j) d) (s : AddCircle (1 : ℝ)) :=
        funext fun s ↦ by simp
      rw [hfun, coordOscillatorLoop_apply]; simp only [↓reduceIte]
      have hp_t := congrArg (NormedSpace.fromTangentSpace
        (targetRotateLoop r (planeWindingLoop (E / ϖ j) d) (t : AddCircle (1 : ℝ)))) (hp_vel t)
      rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.curveVelocity_eq_deriv, map_smul,
        rabinowitzHamVectorField_planeMomentHamiltonian, Complex.real_smul] at hp_t
      rw [hp_t, Complex.real_smul]
      have hne : (ϖ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hϖ j).ne'
      push_cast; field_simp [hne]
    · have hfun : (fun s : ℝ ↦ coordOscillatorLoop E ϖ i₀ d r (s : AddCircle (1 : ℝ)) j) =
          fun _ : ℝ ↦ (0 : ℂ) := funext fun _ ↦ by simp [hj]
      rw [hfun, deriv_const, coordOscillatorLoop_apply]; simp [hj]
  · rw [multiOscillatorHamiltonian_apply, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
      (fun j _ hj ↦ by simp [hj])]
    simp only [coordOscillatorLoop_apply, ↓reduceIte]
    have hp_t := hp_H t; rw [planeMomentHamiltonian_apply] at hp_t
    have hnorm : Real.pi *
        ‖targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) (t : AddCircle (1 : ℝ))‖ ^ 2 =
        E / ϖ i₀ := by linarith
    calc Real.pi * ϖ i₀ *
          ‖targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) (t : AddCircle (1 : ℝ))‖ ^ 2 - E
        = ϖ i₀ * (Real.pi *
            ‖targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) (t : AddCircle (1 : ℝ))‖ ^ 2) -
            E := by ring
      _ = ϖ i₀ * (E / ϖ i₀) - E := by rw [hnorm]
      _ = 0 := by rw [mul_div_cancel₀ E (hϖ i₀).ne', sub_self]

/-- **Rabinowitz action of a coordinate critical orbit**: for `0 ≤ E` and `∀ i, 0 < ϖ i`,
`𝒜^{μ_{E, ϖ}}(coordOscillatorLoop E ϖ i₀ d r, d / ϖ i₀) = E * (d / ϖ i₀)`. -/
@[simp]
theorem rabinowitzAction_coordOscillatorLoop {m : ℕ} {E : ℝ} (hE : 0 ≤ E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i) (i₀ : Fin m) (d : ℤ) (r : AddCircle (1 : ℝ)) :
    rabinowitzAction (complexTupleLiouvilleForm m) (multiOscillatorHamiltonian E ϖ)
        (coordOscillatorLoop E ϖ i₀ d r, (d : ℝ) / ϖ i₀) =
      E * ((d : ℝ) / ϖ i₀) := by
  have hcrit := isRabinowitzCriticalPoint_coordOscillatorLoop hE hϖ i₀ d r
  rw [isRabinowitzCriticalPoint_iff] at hcrit
  rw [rabinowitzAction_mk]
  have hH_zero : (∫ t in (0 : ℝ)..1,
      multiOscillatorHamiltonian E ϖ (coordOscillatorLoop E ϖ i₀ d r (t : AddCircle (1 : ℝ)))) =
      0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦
      hcrit.2 (t : AddCircle (1 : ℝ))).trans intervalIntegral.integral_zero
  rw [hH_zero, mul_zero, sub_zero, complexTupleLiouvilleForm_def,
    integralTopForm_mpullback_piSmoothOneForm,
    Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
  · rw [piSmoothLoopEquiv_coordOscillatorLoop_self]
    have hκ : 0 ≤ E / ϖ i₀ := div_nonneg hE (hϖ i₀).le
    have hplane := rabinowitzAction_targetRotateLoop_planeWindingLoop hκ d r
    have hplane_crit := isRabinowitzCriticalPoint_planeWindingLoop hκ d r
    rw [isRabinowitzCriticalPoint_iff] at hplane_crit
    have hpH_zero : (∫ t in (0 : ℝ)..1, planeMomentHamiltonian (E / ϖ i₀)
        (targetRotateLoop r (planeWindingLoop (E / ϖ i₀) d) (t : AddCircle (1 : ℝ)))) = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦
        hplane_crit.2 (t : AddCircle (1 : ℝ))).trans intervalIntegral.integral_zero
    rw [rabinowitzAction_mk, hpH_zero, mul_zero, sub_zero] at hplane
    rw [hplane]; ring
  · intro j _ hj
    rw [piSmoothLoopEquiv_coordOscillatorLoop_of_ne E ϖ hj,
      integralTopForm_mpullback_eq_pathIntegral]; simp

/-- **Torus reparametrization equivariance of `coordOscillatorLoop`**: under `ρ ∈ T^m`,
`coordOscillatorLoop E ϖ i₀ d r` shifts its phase by `d • ρ i₀`. -/
@[simp]
theorem torusReparamLoop_coordOscillatorLoop {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ)
    (i₀ : Fin m) (d : ℤ) (r : AddCircle (1 : ℝ)) (ρ : RealTorus m) :
    torusReparamLoop ρ (coordOscillatorLoop E ϖ i₀ d r) =
      coordOscillatorLoop E ϖ i₀ d (r + d • ρ i₀) := by
  apply piSmoothLoopEquiv.injective; funext j
  rw [piSmoothLoopEquiv_torusReparamLoop]
  by_cases hj : j = i₀
  · subst hj
    rw [piSmoothLoopEquiv_coordOscillatorLoop_self, piSmoothLoopEquiv_coordOscillatorLoop_self,
      reparamLoop_targetRotateLoop_planeWindingLoop]
  · rw [piSmoothLoopEquiv_coordOscillatorLoop_of_ne E ϖ hj,
      piSmoothLoopEquiv_coordOscillatorLoop_of_ne E ϖ hj]; ext t; simp

/-- Standard-basis weight formulation of `torusReparamLoop_coordOscillatorLoop`: the phase shift
under `ρ ∈ T^m` is `∑_j (d • e_{i₀})_j • ρ_j`. -/
theorem torusReparamLoop_coordOscillatorLoop_stdBasisInt {m : ℕ} (E : ℝ) (ϖ : Fin m → ℝ)
    (i₀ : Fin m) (d : ℤ) (r : AddCircle (1 : ℝ)) (ρ : RealTorus m) :
    torusReparamLoop ρ (coordOscillatorLoop E ϖ i₀ d r) =
      coordOscillatorLoop E ϖ i₀ d (r + ∑ j : Fin m, (d • stdBasisInt m i₀) j • ρ j) := by
  rw [torusReparamLoop_coordOscillatorLoop]; congr 2
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
  · simp [Pi.smul_apply]
  · intro j _ hj; simp [Pi.smul_apply, stdBasisInt_apply, hj]

namespace MultiOscillatorSpectrum

/-- Smooth critical representative in `IteratedTateSpace` for `S : MultiOscillatorSpectrum ϖ`,
shifted index `ν`, lattice vector `k ∈ ℤ^m`, phase `r ∈ S¹`, and auxiliary phases `θ`. -/
def criticalTatePoint {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)
    (E : ℝ) (κ : Fin m → ℝ) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    IteratedTateSpace (fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (fun _ : Fin m ↦ ℂ) :=
  mkIteratedTateSpace
    (coordOscillatorLoop E ϖ (S.coordIdx ν) (S.mult ν) r, S.omegaSeq ν)
    fun j ↦ (targetRotateLoop (θ j) (planeWindingLoop (κ j) (k j)), (k j : ℝ))

/-- Unfolding formula for `MultiOscillatorSpectrum.criticalTatePoint`. -/
theorem criticalTatePoint_def {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)
    (E : ℝ) (κ : Fin m → ℝ) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    S.criticalTatePoint E κ ν k r θ =
      mkIteratedTateSpace
        (coordOscillatorLoop E ϖ (S.coordIdx ν) (S.mult ν) r, S.omegaSeq ν)
        fun j ↦ (targetRotateLoop (θ j) (planeWindingLoop (κ j) (k j)), (k j : ℝ)) := (rfl)

/-- Gauge reduction in `IteratedTateSpace`: the auxiliary torus phases `θ ∈ T^m` can be absorbed
into the single `S¹` phase `r - μ(ν) • θ_{ι(ν)}`. -/
theorem criticalTatePoint_gauge_zero {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)
    (E : ℝ) (κ : Fin m → ℝ) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    S.criticalTatePoint E κ ν k r θ =
      S.criticalTatePoint E κ ν k (r - S.mult ν • θ (S.coordIdx ν)) 0 := by
  rw [criticalTatePoint_def, criticalTatePoint_def]
  have htor := mkIteratedTateSpace_torusReparam θ
    (coordOscillatorLoop E ϖ (S.coordIdx ν) (S.mult ν) (r - S.mult ν • θ (S.coordIdx ν)))
    (S.omegaSeq ν)
    (fun j ↦ (targetRotateLoop ((0 : Fin m → AddCircle (1 : ℝ)) j)
      (planeWindingLoop (κ j) (k j)), (k j : ℝ)))
  rw [torusReparamLoop_coordOscillatorLoop, sub_add_cancel] at htor
  refine Eq.trans ?_ htor
  congr 1; funext j; simp only [Pi.zero_apply, targetRotateLoop_zero]

/-- Upstairs components of `S.criticalTatePoint` are genuine Rabinowitz critical points on `ℂ^m`
and on each auxiliary `ℂ` factor when `0 < E`, `∀ i, 0 < ϖ i`, and `∀ i, 0 < κ i`. -/
theorem isRabinowitzCriticalPoint_criticalTatePoint_upstairs {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) {E : ℝ} (hE : 0 < E) (hϖ : ∀ i, 0 < ϖ i)
    {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    IsRabinowitzCriticalPoint (complexTupleSymplecticForm m) (multiOscillatorHamiltonian E ϖ)
        (coordOscillatorLoop E ϖ (S.coordIdx ν) (S.mult ν) r, S.omegaSeq ν) ∧
      ∀ j : Fin m, IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian (κ j))
        (targetRotateLoop (θ j) (planeWindingLoop (κ j) (k j)), (k j : ℝ)) := by
  rw [S.omegaSeq_eq_mult ν]
  exact ⟨isRabinowitzCriticalPoint_coordOscillatorLoop hE.le hϖ (S.coordIdx ν) (S.mult ν) r,
    fun j ↦ isRabinowitzCriticalPoint_planeWindingLoop (hκ j).le (k j) (θ j)⟩

/-- **Smooth Critical Action Formula** on `IteratedTateSpace`: for `0 < E`, `∀ i, 0 < ϖ i`, and
`∀ i, 0 < κ i`, `𝔄^{E, ϖ}_κ(S.criticalTatePoint E κ ν k r θ) = ⟨κ, k⟩ + E Ω_ν`. -/
@[simp]
theorem iteratedTateAction_criticalTatePoint {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) {E : ℝ} (hE : 0 < E) (hϖ : ∀ i, 0 < ϖ i)
    {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    multiOscillatorIteratedTateAction E ϖ κ (S.criticalTatePoint E κ ν k r θ) =
      dotIntReal κ k + E * S.omegaSeq ν := by
  rw [criticalTatePoint_def, multiOscillatorIteratedTateAction_mk]
  have h1 : rabinowitzAction (complexTupleLiouvilleForm m) (multiOscillatorHamiltonian E ϖ)
      (coordOscillatorLoop E ϖ (S.coordIdx ν) (S.mult ν) r, S.omegaSeq ν) = E * S.omegaSeq ν := by
    rw [S.omegaSeq_eq_mult ν, rabinowitzAction_coordOscillatorLoop hE.le hϖ]
  have h2 : (∑ j : Fin m, rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian (κ j))
      (targetRotateLoop (θ j) (planeWindingLoop (κ j) (k j)), (k j : ℝ))) = dotIntReal κ k := by
    rw [dotIntReal_def]
    exact Finset.sum_congr rfl fun j _ ↦
      rabinowitzAction_targetRotateLoop_planeWindingLoop (hκ j).le (k j) (θ j)
  rw [h1, h2, add_comm]

/-- Compatibility with the combinatorial generator action `S.genAction`:
`𝔄^{E, ϖ}_κ(S.criticalTatePoint E κ ν k r θ) = S.genAction E κ ν k`. -/
theorem iteratedTateAction_criticalTatePoint_eq_genAction {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) {E : ℝ} (hE : 0 < E) (hϖ : ∀ i, 0 < ϖ i)
    {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    multiOscillatorIteratedTateAction E ϖ κ (S.criticalTatePoint E κ ν k r θ) =
      S.genAction E κ ν k := by
  rw [S.iteratedTateAction_criticalTatePoint hE hϖ hκ, S.genAction_apply]

end MultiOscillatorSpectrum

/-! ### Complete classification of nonconstant critical orbits under irrational frequency ratios -/

/-- Injectivity of the coordinate critical-orbit parametrization `(i₀, d, r)` when `0 < E` and
`∀ i, 0 < ϖ i`. -/
theorem coordOscillatorPair_eq_iff {m : ℕ} {E : ℝ} (hE : 0 < E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i)
    {i₁ i₂ : Fin m} {d₁ d₂ : ℤ} {r₁ r₂ : AddCircle (1 : ℝ)} :
    (coordOscillatorLoop E ϖ i₁ d₁ r₁, (d₁ : ℝ) / ϖ i₁) =
        (coordOscillatorLoop E ϖ i₂ d₂ r₂, (d₂ : ℝ) / ϖ i₂) ↔
      i₁ = i₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  injection heq with hv hτ
  have hR₁_pos : 0 < Real.sqrt ((E / ϖ i₁) / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (div_pos hE (hϖ i₁)) Real.pi_pos)
  have hR₁_ne : (Real.sqrt ((E / ϖ i₁) / Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hR₁_pos.ne'
  have hi : i₁ = i₂ := by
    by_contra hne
    have hpt := congrFun (congrArg (fun u ↦ u (0 : AddCircle (1 : ℝ))) hv) i₁
    simp only [coordOscillatorLoop_apply, ↓reduceIte, hne, targetRotateLoop_apply,
      circleRotate_apply, planeWindingLoop_zero_pt] at hpt
    have hnorm := congrArg norm hpt
    rw [norm_mul, Circle.norm_coe, one_mul, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg hR₁_pos.le] at hnorm
    exact hR₁_pos.ne' hnorm
  subst hi
  have hd : d₁ = d₂ := Int.cast_injective (by
    have h := congrArg (· * ϖ i₁) hτ
    simpa only [div_mul_cancel₀ _ (hϖ i₁).ne'] using h)
  subst hd
  have hpt := congrFun (congrArg (fun u ↦ u (0 : AddCircle (1 : ℝ))) hv) i₁
  simp only [coordOscillatorLoop_apply, ↓reduceIte, targetRotateLoop_apply, circleRotate_apply,
    planeWindingLoop_zero_pt] at hpt
  have hcirc : AddCircle.toCircle r₁ = AddCircle.toCircle r₂ :=
    Subtype.ext (mul_right_cancel₀ hR₁_ne hpt)
  exact ⟨rfl, rfl, (AddCircle.homeomorphCircle one_ne_zero).injective (by
    rwa [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply])⟩

private theorem eq_mul_exp_of_hasDerivAt {γ : ℝ → ℂ} {ω₀ : ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (((2 * Real.pi * ω₀ : ℝ) : ℂ) * Complex.I * γ t) t) (t : ℝ) :
    γ t = γ 0 * Complex.exp (((2 * Real.pi * ω₀ * t : ℝ) : ℂ) * Complex.I) := by
  let q : ℝ → ℂ := fun s ↦
    Complex.exp (-(((2 * Real.pi * ω₀ * s : ℝ) : ℂ) * Complex.I)) * γ s
  have hq_deriv : ∀ s : ℝ, HasDerivAt q 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(((2 * Real.pi * ω₀ * u : ℝ) : ℂ) * Complex.I))
        (-(((2 * Real.pi * ω₀ : ℝ) : ℂ) * Complex.I)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * ω₀ * u) (2 * Real.pi * ω₀) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * ω₀)
      exact ((h1.ofReal_comp).mul_const Complex.I).neg
    refine (((Complex.hasDerivAt_exp _).comp s hlin).mul (hγ s)).congr_deriv ?_
    dsimp only [Function.comp_apply]; push_cast; ring
  have hqt : q t = γ 0 := by
    have h0 : q 0 = γ 0 := by dsimp only [q]; simp
    rw [← h0]
    exact is_const_of_deriv_eq_zero (fun s ↦ (hq_deriv s).differentiableAt)
      (fun s ↦ (hq_deriv s).deriv) t 0
  dsimp only [q] at hqt
  calc γ t
      = Complex.exp (((2 * Real.pi * ω₀ * t : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-(((2 * Real.pi * ω₀ * t : ℝ) : ℂ) * Complex.I)) * γ t) := by
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = γ 0 * Complex.exp (((2 * Real.pi * ω₀ * t : ℝ) : ℂ) * Complex.I) := by rw [hqt, mul_comm]

/-- **Classification of nonconstant critical orbits under irrational frequency ratios**: when
`0 < E`, `∀ i, 0 < ϖ i`, and `∀ i j, i ≠ j → Irrational (ϖ i / ϖ j)`, a pair `(v, τ)` with
`τ ≠ 0` is a critical point of `μ_{E, ϖ}` on `ℂ^m` if and only if it is a coordinate winding orbit
`(coordOscillatorLoop E ϖ i₀ d r, d / ϖ i₀)` with `d ≠ 0`. -/
theorem isRabinowitzCriticalPoint_multiOscillator_ne_zero_iff {m : ℕ} {E : ℝ} (hE : 0 < E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j))
    (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ))
    {τ : ℝ} (hτ : τ ≠ 0) :
    IsRabinowitzCriticalPoint (complexTupleSymplecticForm m) (multiOscillatorHamiltonian E ϖ)
        (v, τ) ↔
      ∃ (i₀ : Fin m) (d : ℤ) (r : AddCircle (1 : ℝ)),
        d ≠ 0 ∧ τ = (d : ℝ) / ϖ i₀ ∧ v = coordOscillatorLoop E ϖ i₀ d r := by
  constructor
  · intro hcrit
    rw [isRabinowitzCriticalPoint_iff] at hcrit
    rcases hcrit with ⟨hvel, hH⟩
    have hv_coord (i : Fin m) (t : ℝ) : v (t : AddCircle (1 : ℝ)) i =
        v 0 i * Complex.exp (((2 * Real.pi * (ϖ i * τ) * t : ℝ) : ℂ) * Complex.I) := by
      let γ : ℝ → ℂ := fun s ↦ v (s : AddCircle (1 : ℝ)) i
      have hγ_sm : ContDiff ℝ ∞ γ := by
        have hl := contMDiff_loopLift (piSmoothLoopEquiv v i)
        rw [loopLift_def] at hl; exact contMDiff_iff_contDiff.mp hl
      have hγ_d (s : ℝ) :
          HasDerivAt γ (((2 * Real.pi * (ϖ i * τ) : ℝ) : ℂ) * Complex.I * γ s) s := by
        have hd0 := ((hγ_sm.differentiable (by simp)) s).hasDerivAt
        have hvi := congrFun
          (congrArg (tangentSpaceComplexTupleEquiv (v (s : AddCircle (1 : ℝ)))) (hvel s)) i
        rw [curveVelocity_complexTuple_apply, map_smul, Pi.smul_apply,
          rabinowitzHamVectorField_multiOscillatorHamiltonian, Complex.real_smul] at hvi
        refine hd0.congr_deriv ?_; dsimp only [γ] at hvi ⊢; rw [hvi]; push_cast; ring
      simpa only [γ, Nat.cast_zero, QuotientAddGroup.mk_zero] using eq_mul_exp_of_hasDerivAt hγ_d t
    have hactive_int (i : Fin m) (hvi : v 0 i ≠ 0) :
        ∃ d : ℤ, d ≠ 0 ∧ ϖ i * τ = (d : ℝ) := by
      have hper : v ((1 : ℝ) : AddCircle (1 : ℝ)) i = v 0 i := by
        simpa [loopLift_apply] using congrFun (loopLift_one_eq_zero v) i
      rw [hv_coord i 1, mul_one] at hper
      obtain ⟨d, hd_eq⟩ := Complex.exp_eq_one_iff.mp
        (mul_left_cancel₀ hvi (hper.trans (mul_one (v 0 i)).symm))
      have hmul : ϖ i * τ = (d : ℝ) := by
        have hdiv : ((2 * Real.pi * (ϖ i * τ) : ℝ) : ℂ) = (d : ℂ) * (2 * Real.pi : ℂ) :=
          mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hd_eq)
        have hreal : 2 * Real.pi * (ϖ i * τ) = (d : ℝ) * (2 * Real.pi) := by exact_mod_cast hdiv
        nlinarith [Real.pi_pos]
      exact ⟨d, fun hd0 ↦ mul_ne_zero (hϖ i).ne' hτ (by rwa [hd0, Int.cast_zero] at hmul), hmul⟩
    have hH0 := hH 0; rw [multiOscillatorHamiltonian_apply] at hH0
    have hexists_i₀ : ∃ i₀ : Fin m, v 0 i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : (∑ i : Fin m, Real.pi * ϖ i * ‖v 0 i‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i, norm_zero, sq, mul_zero, mul_zero]
      rw [hsum0] at hH0; linarith
    obtain ⟨i₀, hi₀_ne⟩ := hexists_i₀
    obtain ⟨d, hd_ne, hϖτ⟩ := hactive_int i₀ hi₀_ne
    have hvanish (j : Fin m) (hj : j ≠ i₀) : v 0 j = 0 := by
      by_contra hj_ne
      obtain ⟨d', _, hϖjτ⟩ := hactive_int j hj_ne
      refine hirr i₀ j hj.symm ⟨(d : ℚ) / (d' : ℚ), ?_⟩
      push_cast
      calc ((d : ℝ) / (d' : ℝ)) = (ϖ i₀ * τ) / (ϖ j * τ) := by rw [hϖτ, hϖjτ]
        _ = ϖ i₀ / ϖ j := mul_div_mul_right (ϖ i₀) (ϖ j) hτ
    let R : ℝ := Real.sqrt ((E / ϖ i₀) / Real.pi)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (div_pos hE (hϖ i₀)) Real.pi_pos)
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hv0_norm : ‖v 0 i₀‖ = R := by
      have hsum_i₀ : (∑ j : Fin m, Real.pi * ϖ j * ‖v 0 j‖ ^ 2) =
          Real.pi * ϖ i₀ * ‖v 0 i₀‖ ^ 2 :=
        Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) fun j _ hj ↦ by
          rw [hvanish j hj, norm_zero, sq, mul_zero, mul_zero]
      rw [hsum_i₀] at hH0
      have hsq : ‖v 0 i₀‖ ^ 2 = (E / ϖ i₀) / Real.pi := by
        have h1 : ϖ i₀ ≠ 0 := (hϖ i₀).ne'
        have h2 := Real.pi_ne_zero
        field_simp [h1, h2]; linarith
      rw [← Real.sqrt_sq (norm_nonneg (v 0 i₀)), hsq]
    let u : Circle := ⟨v 0 i₀ / (R : ℂ), by
      change v 0 i₀ / (R : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, hv0_norm, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']⟩
    let r : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm u
    have htoCircle_r : (AddCircle.toCircle r : ℂ) * (R : ℂ) = v 0 i₀ := by
      have hr : AddCircle.homeomorphCircle one_ne_zero r = u :=
        (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply u
      rw [AddCircle.homeomorphCircle_apply] at hr
      rw [congrArg Subtype.val hr, div_mul_cancel₀ _ hR_ne]
    have hτ_eq : τ = (d : ℝ) / ϖ i₀ := by
      have h1 : ϖ i₀ ≠ 0 := (hϖ i₀).ne'
      field_simp [h1]; linarith [hϖτ]
    refine ⟨i₀, d, r, hd_ne, hτ_eq, ?_⟩
    apply SmoothLoopSpace.ext_real; intro t; funext j
    rw [hv_coord j t, coordOscillatorLoop_apply]
    by_cases hj : j = i₀
    · subst hj
      simp only [↓reduceIte, hϖτ, targetRotateLoop_apply, circleRotate_apply,
        planeWindingLoop_coe, ← mul_assoc]
      dsimp only [R] at htoCircle_r
      rw [htoCircle_r]
    · simp [hj, hvanish j hj]
  · rintro ⟨i₀, d, r, _, rfl, rfl⟩
    exact isRabinowitzCriticalPoint_coordOscillatorLoop hE.le hϖ i₀ d r

/-- **Unique classification of nonconstant critical orbits (`τ ≠ 0`) under irrational frequency
ratios**: every critical point `(v, τ)` with `τ ≠ 0` is `(coordOscillatorLoop E ϖ i₀ d r, d / ϖ i₀)`
for a unique triple `(i₀, d, r) ∈ Fin m × ℤ × AddCircle (1 : ℝ)` (with `d ≠ 0`). -/
theorem existsUnique_coordOscillatorLoop_of_isRabinowitzCriticalPoint {m : ℕ} {E : ℝ}
    (hE : 0 < E) {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j))
    {v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ)} {τ : ℝ}
    (hcrit : IsRabinowitzCriticalPoint (complexTupleSymplecticForm m)
      (multiOscillatorHamiltonian E ϖ) (v, τ)) (hτ : τ ≠ 0) :
    ∃! q : Fin m × ℤ × AddCircle (1 : ℝ), q.2.1 ≠ 0 ∧
      (v, τ) = (coordOscillatorLoop E ϖ q.1 q.2.1 q.2.2, (q.2.1 : ℝ) / ϖ q.1) := by
  obtain ⟨i₀, d, r, hd, hτ_eq, hv_eq⟩ :=
    (isRabinowitzCriticalPoint_multiOscillator_ne_zero_iff hE hϖ hirr v hτ).mp hcrit
  refine ⟨(i₀, d, r), ⟨hd, Prod.ext hv_eq hτ_eq⟩, ?_⟩
  rintro ⟨i₁, d₁, r₁⟩ ⟨_, heq⟩
  obtain ⟨rfl, rfl, rfl⟩ :=
    (coordOscillatorPair_eq_iff hE hϖ).mp (heq.symm.trans (Prod.ext hv_eq hτ_eq))
  rfl

/-- Forward parametrization `(i₀, d, r) ↦ (coordOscillatorLoop E ϖ i₀ d r, d / ϖ i₀)` of the
nonconstant multi-oscillator critical locus. -/
def nonconstMultiOscillatorCriticalOfTriple {m : ℕ} {E : ℝ} (hE : 0 < E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i)
    (q : Fin m × {d : ℤ // d ≠ 0} × AddCircle (1 : ℝ)) :
    {p : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ) × ℝ //
      IsRabinowitzCriticalPoint (complexTupleSymplecticForm m)
        (multiOscillatorHamiltonian E ϖ) p ∧ p.2 ≠ 0} :=
  ⟨(coordOscillatorLoop E ϖ q.1 q.2.1.1 q.2.2, (q.2.1.1 : ℝ) / ϖ q.1),
    isRabinowitzCriticalPoint_coordOscillatorLoop hE.le hϖ q.1 q.2.1.1 q.2.2,
    div_ne_zero (Int.cast_ne_zero.mpr q.2.1.2) (hϖ q.1).ne'⟩

/-- **Canonical bijection** between `Fin m × (ℤ \ {0}) × S¹` and the nonconstant critical locus
`{(v, τ) ∈ crit 𝒜^{μ_{E, ϖ}} | τ ≠ 0}` when `∀ i j, i ≠ j → Irrational (ϖ i / ϖ j)`. -/
def nonconstMultiOscillatorCriticalEquiv {m : ℕ} {E : ℝ} (hE : 0 < E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j)) :
    (Fin m × {d : ℤ // d ≠ 0} × AddCircle (1 : ℝ)) ≃
      {p : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ, ℂ)) (Fin m → ℂ) × ℝ //
        IsRabinowitzCriticalPoint (complexTupleSymplecticForm m)
          (multiOscillatorHamiltonian E ϖ) p ∧ p.2 ≠ 0} :=
  Equiv.ofBijective (nonconstMultiOscillatorCriticalOfTriple hE hϖ)
    ⟨by
      rintro ⟨i₁, ⟨d₁, _⟩, r₁⟩ ⟨i₂, ⟨d₂, _⟩, r₂⟩ heq
      obtain ⟨rfl, hd_eq, rfl⟩ := (coordOscillatorPair_eq_iff hE hϖ).mp (congrArg Subtype.val heq)
      subst hd_eq; rfl,
    by
      rintro ⟨⟨v, τ⟩, hcrit, hτ⟩
      obtain ⟨i₀, d, r, hd, rfl, rfl⟩ :=
        (isRabinowitzCriticalPoint_multiOscillator_ne_zero_iff hE hϖ hirr v hτ).mp hcrit
      exact ⟨(i₀, ⟨d, hd⟩, r), rfl⟩⟩

@[simp, grind =]
theorem nonconstMultiOscillatorCriticalEquiv_apply_fst {m : ℕ} {E : ℝ} (hE : 0 < E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j))
    (i₀ : Fin m) (d : {d : ℤ // d ≠ 0}) (r : AddCircle (1 : ℝ)) :
    ((nonconstMultiOscillatorCriticalEquiv hE hϖ hirr (i₀, d, r)).1).1 =
      coordOscillatorLoop E ϖ i₀ d.1 r := (rfl)

@[simp, grind =]
theorem nonconstMultiOscillatorCriticalEquiv_apply_snd {m : ℕ} {E : ℝ} (hE : 0 < E)
    {ϖ : Fin m → ℝ} (hϖ : ∀ i : Fin m, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j))
    (i₀ : Fin m) (d : {d : ℤ // d ≠ 0}) (r : AddCircle (1 : ℝ)) :
    ((nonconstMultiOscillatorCriticalEquiv hE hϖ hirr (i₀, d, r)).1).2 =
      (d.1 : ℝ) / ϖ i₀ := (rfl)

/-- Intended-domain non-vacuity check on `ℂ²` (`m = 2`) with positive irrational frequency vector
`ϖ = (1, √2)`. -/
theorem twoOscillator_irrational_nonvacuous :
    ∃ (E : ℝ) (ϖ : Fin 2 → ℝ)
      (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ, ℂ)) (Fin 2 → ℂ)) (τ : ℝ),
      0 < E ∧ (∀ i, 0 < ϖ i) ∧ (∀ i j : Fin 2, i ≠ j → Irrational (ϖ i / ϖ j)) ∧
      IsRabinowitzCriticalPoint (complexTupleSymplecticForm 2)
        (multiOscillatorHamiltonian E ϖ) (v, τ) ∧ τ ≠ 0 ∧
      rabinowitzAction (complexTupleLiouvilleForm 2) (multiOscillatorHamiltonian E ϖ) (v, τ) =
        1 / Real.sqrt 2 := by
  let ϖ : Fin 2 → ℝ := ![1, Real.sqrt 2]
  have hϖ : ∀ i : Fin 2, 0 < ϖ i := fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr zero_lt_two
  have hirr : ∀ i j : Fin 2, i ≠ j → Irrational (ϖ i / ϖ j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change Irrational (1 / Real.sqrt 2); rw [one_div]; exact irrational_sqrt_two.inv
    · change Irrational (Real.sqrt 2 / 1); rw [div_one]; exact irrational_sqrt_two
    · exact False.elim (hij rfl)
  refine ⟨1, ϖ, coordOscillatorLoop 1 ϖ 1 1 0, ((1 : ℤ) : ℝ) / ϖ 1,
    zero_lt_one, hϖ, hirr,
    isRabinowitzCriticalPoint_coordOscillatorLoop zero_le_one hϖ 1 1 0,
    div_ne_zero (by norm_num) (hϖ 1).ne', ?_⟩
  rw [rabinowitzAction_coordOscillatorLoop zero_le_one hϖ 1 1 0, one_mul]
  norm_num [ϖ]

end CoordinateCriticalOrbits

end Papers.arxiv_2609_39951
