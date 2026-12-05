module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.GenericIdentifiability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# ODE Case Studies: SI Model and HIV Model Formulations, Uniqueness, and Scaling

Formalizes the Section 4.1 SI model (`\label{sec:4.1}`, `\eqref{eq:SI}`, `\eqref{eq:parms}`),
including ODE conservation, Riccati uniqueness, and complete structural local non-identifiability,
together with the Section 4.2 HIV model setup (`\eqref{eq:hiv}`, `tab:HIV_param`), Grönwall
trajectory uniqueness, and scaling invariance of HIV ODE trajectories.

## Main declarations

- **SI model**: `siAdmissible`, `siThetaStar`, `IsSITrajectory`,
  `si_conservation`, `siReducedModel`, `isSITrajectory_iff_siReducedModel`, `siOutputODE`,
  `siCombinationMap`, `siLevelSetParam`, `si_riccati_unique_on_Icc`,
  `siReducedModel_isObsEquivalentOn_of_combination_eq`,
  `siReducedModel_isStructurallyNonIdentifiableCoord`,
  `not_isStructurallyGloballyIdentifiable_siReducedModel`.
- **HIV model setup (`\eqref{eq:hiv}`, `tab:HIV_param`)**: `hivAdmissible6`, `hivThetaStar6`,
  `hivCombinationMap6`, `hivScale6`, `hivAdmissible9`, `hivODEModel`, `hivSteadyEmbed`,
  `hivCombinationMap9`, `hivODEModel_trajectory_unique`, `hivScale9`,
  `hivODEModel_isTrajectory_hivScale9`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 4.1 (`\label{sec:4.1}`, `\eqref{eq:SI}`, `\eqref{eq:parms}`) and Section 4.2
  (`\eqref{eq:hiv}`, `tab:HIV_param`).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function MvPolynomial
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_13243

/-- Entrywise quotient formula for `evalJacobianMatrix` on `ξ.regularDomain`. -/
theorem evalJacobianMatrix_eq_div {d q : ℕ} (ξ : RationalCombinationMap d q)
    {θ : EuclideanSpace ℝ (Fin d)} (hreg : θ ∈ ξ.regularDomain) (j : Fin q) (i : Fin d) :
    evalJacobianMatrix ξ θ j i =
      evalPoly (rationalJacobianPolyNum ξ j i) θ / (evalPoly (ξ.den j) θ) ^ 2 := by
  rw [evalJacobianMatrix_apply, evalPoly_rationalJacobianPolyNum ξ hreg j i,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (hreg j))]

private lemma Icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t ∈ Ico a b) :
    Icc a b ∈ 𝓝[Ici t] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun _ ⟨hu1, hu2⟩ ↦ ⟨ht.1.trans hu2, hu1.le⟩⟩

private lemma isOpen_proj_Ioo {d : ℕ} (k : Fin d) (a b : ℝ) :
    IsOpen (EuclideanSpace.proj (𝕜 := ℝ) k ⁻¹' Ioo a b) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

private lemma not_globallyIdentifiable_of_nonIdentifiableCoord {p n m : ℕ}
    (M : ParametricODEModel p n m) {I : Set ℝ} (hopen : IsOpen M.admissible)
    (hne : M.admissible.Nonempty) {i : Fin (p + n)}
    (hnon : IsStructurallyNonIdentifiableCoord M I i) :
    ¬ IsStructurallyGloballyIdentifiable M I := by
  intro hglob
  have hpos : 0 < (volume.restrict M.admissible) Set.univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hopen.measure_pos volume hne
  have hne0 : volume.restrict M.admissible ≠ 0 := fun h0 ↦ by
    rw [h0] at hpos; exact lt_irrefl _ hpos
  have : (ae (volume.restrict M.admissible)).NeBot := ae_neBot.mpr hne0
  obtain ⟨θStar, h1, h2⟩ := ((isStructurallyNonIdentifiableCoord_iff M).mp hnon |>.and
    ((isStructurallyGloballyIdentifiable_iff M).mp hglob)).exists
  exact h1 ⟨Set.univ, isOpen_univ, mem_univ _, fun θ hθ heq ↦ congrArg (· i) (h2 θ hθ.1 heq)⟩

/-! ### 1. SI Model Case Study (`\label{sec:4.1}`, `\eqref{eq:SI}`, `\eqref{eq:parms}`) -/

section SICaseStudy

/-- Admissible parameter box for the 4-parameter SI model `(β, ρ, γ, I₀) ∈ ℝ^4`. -/
def siAdmissible : Set (EuclideanSpace ℝ (Fin 4)) :=
  {θ | θ 0 ∈ Ioo (1e-5 : ℝ) 1e-3 ∧ θ 1 ∈ Ioo (0.01 : ℝ) 1 ∧
    θ 2 ∈ Ioo (0.01 : ℝ) 1 ∧ θ 3 ∈ Ioo (1 : ℝ) 500}

theorem siAdmissible_def : siAdmissible = {θ : EuclideanSpace ℝ (Fin 4) |
    θ 0 ∈ Ioo (1e-5 : ℝ) 1e-3 ∧ θ 1 ∈ Ioo (0.01 : ℝ) 1 ∧
    θ 2 ∈ Ioo (0.01 : ℝ) 1 ∧ θ 3 ∈ Ioo (1 : ℝ) 500} := by rfl

@[simp, grind =]
theorem mem_siAdmissible_iff (θ : EuclideanSpace ℝ (Fin 4)) :
    θ ∈ siAdmissible ↔ θ 0 ∈ Ioo (1e-5 : ℝ) 1e-3 ∧ θ 1 ∈ Ioo (0.01 : ℝ) 1 ∧
      θ 2 ∈ Ioo (0.01 : ℝ) 1 ∧ θ 3 ∈ Ioo (1 : ℝ) 500 := by exact Iff.rfl

theorem isOpen_siAdmissible : IsOpen siAdmissible := by
  have heq : siAdmissible =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) ⁻¹' Ioo (1e-5 : ℝ) 1e-3) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) ⁻¹' Ioo (0.01 : ℝ) 1) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) ⁻¹' Ioo (0.01 : ℝ) 1) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) ⁻¹' Ioo (1 : ℝ) 500) := by
    ext θ; simp [and_assoc]
  rw [heq]
  exact (((isOpen_proj_Ioo 0 _ _).inter (isOpen_proj_Ioo 1 _ _)).inter
    (isOpen_proj_Ioo 2 _ _)).inter (isOpen_proj_Ioo 3 _ _)

theorem measurableSet_siAdmissible : MeasurableSet siAdmissible :=
  isOpen_siAdmissible.measurableSet

/-- Ground-truth SI parameter vector `\boldsymbol{\theta}^* = (2.5×10^{-4}, 0.25, 0.6, 40)`. -/
def siThetaStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2.5e-4, 0.25, 0.6, 40]

theorem siThetaStar_def :
    siThetaStar = WithLp.toLp 2 ![(2.5e-4 : ℝ), 0.25, 0.6, 40] := by rfl

@[simp, grind =]
theorem siThetaStar_apply (i : Fin 4) :
    siThetaStar i = ![(2.5e-4 : ℝ), 0.25, 0.6, 40] i := by rfl

theorem siThetaStar_mem_siAdmissible : siThetaStar ∈ siAdmissible := by
  simp only [mem_siAdmissible_iff, siThetaStar_apply, mem_Ioo]; norm_num

/-- Explicit 2-state SI ODE trajectory predicate (`\eqref{eq:SI}`). -/
def IsSITrajectory (N β γ I₀ : ℝ) (Iset : Set ℝ) (I S : ℝ → ℝ) : Prop :=
  0 ∈ Iset ∧ S 0 = N - I₀ ∧ I 0 = I₀ ∧
    ∀ t ∈ Iset, HasDerivWithinAt S (-β * S t * I t + γ * I t) Iset t ∧
      HasDerivWithinAt I (β * S t * I t - γ * I t) Iset t

theorem isSITrajectory_def (N β γ I₀ : ℝ) (Iset : Set ℝ) (I S : ℝ → ℝ) :
    IsSITrajectory N β γ I₀ Iset I S =
      (0 ∈ Iset ∧ S 0 = N - I₀ ∧ I 0 = I₀ ∧
        ∀ t ∈ Iset, HasDerivWithinAt S (-β * S t * I t + γ * I t) Iset t ∧
          HasDerivWithinAt I (β * S t * I t - γ * I t) Iset t) := by rfl

@[simp, grind =]
theorem isSITrajectory_iff (N β γ I₀ : ℝ) (Iset : Set ℝ) (I S : ℝ → ℝ) :
    IsSITrajectory N β γ I₀ Iset I S ↔
      0 ∈ Iset ∧ S 0 = N - I₀ ∧ I 0 = I₀ ∧
        ∀ t ∈ Iset, HasDerivWithinAt S (-β * S t * I t + γ * I t) Iset t ∧
          HasDerivWithinAt I (β * S t * I t - γ * I t) Iset t := by exact Iff.rfl

/-- Total population conservation `S(t) + I(t) = N` along any 2-state SI trajectory. -/
theorem si_conservation {N β γ I₀ T : ℝ} {I S : ℝ → ℝ}
    (hT : 0 ≤ T) (h : IsSITrajectory N β γ I₀ (Icc 0 T) I S) :
    ∀ t ∈ Icc 0 T, S t + I t = N := by
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; linarith [h.2.1, h.2.2.1]
  · have hd : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ S s + I s) 0 (Icc 0 T) u := fun u hu ↦ by
      have ha := (h.2.2.2 u hu).1.add (h.2.2.2 u hu).2
      convert ha using 1; ring
    have hconst := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hd u hu).differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hd u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT_pos u hu)]
        simp)
      ht h.1
    rw [hconst]; linarith [h.2.1, h.2.2.1]

/-- Reduced 1-state SI parametric ODE model with `S = N - I` and output `y = ρ I`. -/
def siReducedModel (N : ℝ) : ParametricODEModel 3 1 1 where
  drift x βvec := WithLp.toLp 2 fun _ ↦ (βvec 0 * N - βvec 2) * x 0 - βvec 0 * x 0 ^ 2
  obs x βvec := WithLp.toLp 2 fun _ ↦ βvec 1 * x 0
  admissible := siAdmissible

@[simp, grind =]
theorem siReducedModel_drift_apply (N : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (βvec : EuclideanSpace ℝ (Fin 3)) (j : Fin 1) :
    (siReducedModel N).drift x βvec j =
      (βvec 0 * N - βvec 2) * x 0 - βvec 0 * x 0 ^ 2 := by rfl

@[simp, grind =]
theorem siReducedModel_obs_apply (N : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (βvec : EuclideanSpace ℝ (Fin 3)) (j : Fin 1) :
    (siReducedModel N).obs x βvec j = βvec 1 * x 0 := by rfl

@[simp, grind =]
theorem siReducedModel_admissible (N : ℝ) :
    (siReducedModel N).admissible = siAdmissible := by rfl

private lemma hasDerivWithinAt_fin1 {f : ℝ → EuclideanSpace ℝ (Fin 1)}
    {v : EuclideanSpace ℝ (Fin 1)} {Iset : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f v Iset t ↔ HasDerivWithinAt (fun u ↦ f u 0) (v 0) Iset t := by
  constructor
  · intro h
    exact (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have hf : (fun u ↦ f u 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = f := by
      ext u j; fin_cases j; simp
    have hv : v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = v := by
      ext j; fin_cases j; simp
    simpa [hf, hv] using h.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- Equivalence between the 2-state SI ODE (`S_0 = N - I_0`) and the 1-state `siReducedModel`. -/
theorem isSITrajectory_iff_siReducedModel (N : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    {T : ℝ} (hT : 0 ≤ T) (x : ℝ → EuclideanSpace ℝ (Fin 1)) :
    (∃ S, IsSITrajectory N (θ 0) (θ 2) (θ 3) (Icc 0 T) (fun t ↦ x t 0) S) ↔
      (siReducedModel N).IsTrajectory θ (Icc 0 T) x := by
  have hcast0 : Fin.castAdd 1 (0 : Fin 3) = 0 := rfl
  have hcast2 : Fin.castAdd 1 (2 : Fin 3) = 2 := rfl
  constructor
  · rintro ⟨S, hS⟩
    have hcons := si_conservation hT hS
    refine ⟨hS.1, ?_, fun t ht ↦ ?_⟩
    · ext j; fin_cases j; exact hS.2.2.1
    · rw [hasDerivWithinAt_fin1, siReducedModel_drift_apply, splitParam_fst_apply,
        splitParam_fst_apply, hcast0, hcast2]
      have hId := (hS.2.2.2 t ht).2
      rw [eq_sub_of_add_eq (hcons t ht)] at hId
      convert hId using 1; ring
  · intro hx
    have hx0 : x 0 0 = θ 3 := by simpa using congrArg (· (0 : Fin 1)) hx.2.1
    refine ⟨fun t ↦ N - x t 0, hx.1, by simp [hx0], hx0, fun t ht ↦ ?_⟩
    have hxd := hasDerivWithinAt_fin1.mp (hx.2.2 t ht)
    rw [siReducedModel_drift_apply, splitParam_fst_apply, splitParam_fst_apply, hcast0, hcast2]
      at hxd
    refine ⟨?_, ?_⟩
    · convert (hasDerivWithinAt_const t (Icc 0 T) N).sub hxd using 1; ring
    · convert hxd using 1; ring

/-- Input–output Riccati ODE `y' = (β N - γ) y - (β / ρ) y^2` for `y = ρ I`.
-/
theorem siOutputODE (N : ℝ) {θ : EuclideanSpace ℝ (Fin 4)} (hρ : θ 1 ≠ 0)
    {Iset : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hx : (siReducedModel N).IsTrajectory θ Iset x) :
    let y : ℝ → ℝ := fun t ↦ (siReducedModel N).outputAt θ x t 0
    y 0 = θ 1 * θ 3 ∧
      ∀ t ∈ Iset, HasDerivWithinAt y ((θ 0 * N - θ 2) * y t - (θ 0 / θ 1) * y t ^ 2) Iset t := by
  intro y
  have hy_fun : y = fun u ↦ θ 1 * x u 0 := rfl
  refine ⟨by rw [hy_fun]; simp [hx.2.1], fun t ht ↦ ?_⟩
  have hx0 := (hasDerivWithinAt_fin1.mp (hx.2.2 t ht)).const_mul (θ 1)
  rw [siReducedModel_drift_apply, splitParam_fst_apply, splitParam_fst_apply,
    show Fin.castAdd 1 (0 : Fin 3) = 0 from rfl,
    show Fin.castAdd 1 (2 : Fin 3) = 2 from rfl, ← hy_fun] at hx0
  exact hx0.congr_deriv (by rw [hy_fun]; field_simp [hρ])

/-- Rational identifiable combination map `ξ(θ) = (β N - γ, β / ρ, ρ I₀)` for the SI model. -/
def siCombinationMap (N : ℝ) : RationalCombinationMap 4 3 where
  num := ![X 0 * C N - X 2, X 0, X 1 * X 3]
  den := ![1, X 1, 1]

@[simp, grind =]
theorem siCombinationMap_num (N : ℝ) (j : Fin 3) :
    (siCombinationMap N).num j = ![X 0 * C N - X 2, X 0, X 1 * X 3] j := by rfl

@[simp, grind =]
theorem siCombinationMap_den (N : ℝ) (j : Fin 3) :
    (siCombinationMap N).den j = ![1, X 1, 1] j := by rfl

theorem siCombinationMap_den_ne_zero (N : ℝ) (j : Fin 3) : (siCombinationMap N).den j ≠ 0 := by
  fin_cases j <;> simp [siCombinationMap_den, MvPolynomial.X_ne_zero]

theorem siAdmissible_subset_regularDomain (N : ℝ) :
    siAdmissible ⊆ (siCombinationMap N).regularDomain := by
  intro θ hθ j
  have h1 : θ 1 ≠ 0 := by linarith [(mem_siAdmissible_iff θ).mp hθ |>.2.1.1]
  fin_cases j <;> simp [siCombinationMap_den, evalPoly_apply, h1]

/-- Explicit 1D level-set parameterization `\eqref{eq:parms}` in terms of `ρ`. -/
def siLevelSetParam (N : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![c 1 * ρ, ρ, c 1 * ρ * N - c 0, c 2 / ρ]

theorem siLevelSetParam_def (N : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    siLevelSetParam N c ρ = WithLp.toLp 2 ![c 1 * ρ, ρ, c 1 * ρ * N - c 0, c 2 / ρ] := by rfl

@[simp, grind =]
theorem siLevelSetParam_apply (N : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (k : Fin 4) :
    siLevelSetParam N c ρ k = ![c 1 * ρ, ρ, c 1 * ρ * N - c 0, c 2 / ρ] k := by rfl

theorem siCombinationMap_eval_siLevelSetParam (N : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    (siCombinationMap N).eval (siLevelSetParam N c ρ) = c := by
  ext j; fin_cases j
  · simp [siCombinationMap_num, siCombinationMap_den, evalPoly_apply]
  · simp [siCombinationMap_num, siCombinationMap_den, evalPoly_apply, hρ]
  · simpa [siCombinationMap_num, siCombinationMap_den, evalPoly_apply] using
      mul_div_cancel₀ _ hρ

theorem eq_siLevelSetParam_of_eval_eq (N : ℝ) {θ : EuclideanSpace ℝ (Fin 4)} (hρ : θ 1 ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : (siCombinationMap N).eval θ = c) :
    θ = siLevelSetParam N c (θ 1) := by
  have hj : ∀ j : Fin 3, (siCombinationMap N).eval θ j = c j := fun j ↦ congrArg (· j) hc
  have h0 : θ 0 * N - θ 2 = c 0 := by
    simpa [siCombinationMap_num, siCombinationMap_den, evalPoly_apply] using hj 0
  have h1 : θ 0 / θ 1 = c 1 := by
    simpa [siCombinationMap_num, siCombinationMap_den, evalPoly_apply] using hj 1
  have h2 : θ 1 * θ 3 = c 2 := by
    simpa [siCombinationMap_num, siCombinationMap_den, evalPoly_apply] using hj 2
  have h0_eq : θ 0 = c 1 * θ 1 := (div_eq_iff hρ).mp h1
  ext k; fin_cases k
  · exact h0_eq
  · rfl
  · change θ 2 = c 1 * θ 1 * N - c 0; rw [h0_eq] at h0; linarith
  · change θ 3 = c 2 / θ 1; exact (eq_div_iff hρ).mpr (by linarith)

/-- Grönwall uniqueness on `[0, T]` for the scalar Riccati ODE `y' = c₀ y - c₁ y^2`. -/
theorem si_riccati_unique_on_Icc {c₀ c₁ T : ℝ} (hT : 0 ≤ T) {y₁ y₂ : ℝ → ℝ} (hy0 : y₁ 0 = y₂ 0)
    (h₁ : ∀ t ∈ Icc 0 T, HasDerivWithinAt y₁ (c₀ * y₁ t - c₁ * y₁ t ^ 2) (Icc 0 T) t)
    (h₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt y₂ (c₀ * y₂ t - c₁ * y₂ t ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, y₁ t = y₂ t := by
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | _
  · rw [le_antisymm ht.2 ht.1]; exact hy0
  · have hc₁ : ContinuousOn y₁ (Icc 0 T) := fun u hu ↦ (h₁ u hu).continuousWithinAt
    have hc₂ : ContinuousOn y₂ (Icc 0 T) := fun u hu ↦ (h₂ u hu).continuousWithinAt
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc₁
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc₂
    let K : ℝ := |c₀| + |c₁| * (max M₁ 0 + max M₂ 0)
    have hbound : ∀ u ∈ Ico (0 : ℝ) T,
        ‖(c₀ * y₁ u - c₁ * y₁ u ^ 2) - (c₀ * y₂ u - c₁ * y₂ u ^ 2)‖ ≤ K * ‖y₁ u - y₂ u‖ := by
      intro u hu
      have hm₁ : |y₁ u| ≤ max M₁ 0 := (hM₁ u ⟨hu.1, hu.2.le⟩).trans (le_max_left _ _)
      have hm₂ : |y₂ u| ≤ max M₂ 0 := (hM₂ u ⟨hu.1, hu.2.le⟩).trans (le_max_left _ _)
      have hid : (c₀ * y₁ u - c₁ * y₁ u ^ 2) - (c₀ * y₂ u - c₁ * y₂ u ^ 2) =
          (c₀ - c₁ * (y₁ u + y₂ u)) * (y₁ u - y₂ u) := by ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |c₀ - c₁ * (y₁ u + y₂ u)|
          ≤ |c₀| + |c₁ * (y₁ u + y₂ u)| := abs_sub _ _
        _ = |c₀| + |c₁| * |y₁ u + y₂ u| := by rw [abs_mul]
        _ ≤ |c₀| + |c₁| * (|y₁ u| + |y₂ u|) := by gcongr; exact abs_add_le _ _
        _ ≤ |c₀| + |c₁| * (max M₁ 0 + max M₂ 0) := by gcongr
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := T)
      (f := fun u ↦ y₁ u - y₂ u)
      (f' := fun u ↦ (c₀ * y₁ u - c₁ * y₁ u ^ 2) - (c₀ * y₂ u - c₁ * y₂ u ^ 2))
      (hc₁.sub hc₂)
      (fun u hu ↦ ((h₁ u ⟨hu.1, hu.2.le⟩).sub (h₂ u ⟨hu.1, hu.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici hu))
      (sub_eq_zero.mpr hy0) hbound
    exact sub_eq_zero.mp (hzero t ht)

/-- Observational equivalence along fibers of `siCombinationMap` on `siAdmissible`. -/
theorem siReducedModel_isObsEquivalentOn_of_combination_eq (N : ℝ) {T : ℝ}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin 4)} (hθ₁ : θ₁ ∈ siAdmissible) (hθ₂ : θ₂ ∈ siAdmissible)
    (hξ : (siCombinationMap N).eval θ₁ = (siCombinationMap N).eval θ₂) :
    (siReducedModel N).IsObsEquivalentOn (Icc 0 T) θ₁ θ₂ := by
  intro x₁ x₂ hx₁ hx₂ t ht
  have hT : 0 ≤ T := hx₁.1.2
  have hρ₁ : θ₁ 1 ≠ 0 := by linarith [(mem_siAdmissible_iff θ₁).mp hθ₁ |>.2.1.1]
  have hρ₂ : θ₂ 1 ≠ 0 := by linarith [(mem_siAdmissible_iff θ₂).mp hθ₂ |>.2.1.1]
  have hj : ∀ j : Fin 3, (siCombinationMap N).eval θ₁ j = (siCombinationMap N).eval θ₂ j :=
    fun j ↦ congrArg (· j) hξ
  have h0 : θ₁ 0 * N - θ₁ 2 = θ₂ 0 * N - θ₂ 2 := by
    simpa [siCombinationMap_num, siCombinationMap_den, evalPoly_apply] using hj 0
  have h1 : θ₁ 0 / θ₁ 1 = θ₂ 0 / θ₂ 1 := by
    simpa [siCombinationMap_num, siCombinationMap_den, evalPoly_apply] using hj 1
  have h2 : θ₁ 1 * θ₁ 3 = θ₂ 1 * θ₂ 3 := by
    simpa [siCombinationMap_num, siCombinationMap_den, evalPoly_apply] using hj 2
  obtain ⟨hy₁0, hy₁d⟩ := siOutputODE N hρ₁ hx₁
  obtain ⟨hy₂0, hy₂d⟩ := siOutputODE N hρ₂ hx₂
  have hy0 : (siReducedModel N).outputAt θ₁ x₁ 0 0 =
      (siReducedModel N).outputAt θ₂ x₂ 0 0 := (hy₁0.trans h2).trans hy₂0.symm
  have hy₂d' : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (siReducedModel N).outputAt θ₂ x₂ s 0)
      ((θ₁ 0 * N - θ₁ 2) * (siReducedModel N).outputAt θ₂ x₂ u 0 -
        (θ₁ 0 / θ₁ 1) * (siReducedModel N).outputAt θ₂ x₂ u 0 ^ 2) (Icc 0 T) u := fun u hu ↦ by
    rw [h0, h1]; exact hy₂d u hu
  have heq := si_riccati_unique_on_Icc hT hy0 hy₁d hy₂d' t ht
  ext j; fin_cases j; exact heq

private lemma evalJacobianMatrix_siCombinationMap (N : ℝ) {θ : EuclideanSpace ℝ (Fin 4)}
    (hρ : θ 1 ≠ 0) (j : Fin 3) (i : Fin 4) :
    evalJacobianMatrix (siCombinationMap N) θ j i =
      if j = 0 then (if i = 0 then N else if i = 2 then -1 else 0)
      else if j = 1 then (if i = 0 then (θ 1)⁻¹ else if i = 1 then -θ 0 / θ 1 ^ 2 else 0)
      else (if i = 1 then θ 3 else if i = 3 then θ 1 else 0) := by
  have hreg : θ ∈ (siCombinationMap N).regularDomain := fun k ↦ by
    fin_cases k <;> simp [siCombinationMap_den, evalPoly_apply, hρ]
  have h10 : θ 1 / θ 1 ^ 2 = (θ 1)⁻¹ := by rw [sq, div_mul_cancel_left₀ hρ]
  rw [evalJacobianMatrix_eq_div (siCombinationMap N) hreg j i]
  fin_cases j
  · fin_cases i <;> simp [siCombinationMap_num, siCombinationMap_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]
  · fin_cases i
    · simpa [siCombinationMap_num, siCombinationMap_den, rationalJacobianPolyNum_apply,
        evalPoly_apply, MvPolynomial.pderiv_X] using h10
    all_goals simp [siCombinationMap_num, siCombinationMap_den, rationalJacobianPolyNum_apply,
      evalPoly_apply, MvPolynomial.pderiv_X]
  · fin_cases i <;> simp [siCombinationMap_num, siCombinationMap_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]

private lemma si_minor_det_ne_zero_tac (σ : Fin 3 → Fin 4)
    (hne : let J := evalJacobianMatrix (siCombinationMap 10000) siThetaStar
      J 0 (σ 0) * (J 1 (σ 1) * J 2 (σ 2) - J 1 (σ 2) * J 2 (σ 1)) -
      J 0 (σ 1) * (J 1 (σ 0) * J 2 (σ 2) - J 1 (σ 2) * J 2 (σ 0)) +
      J 0 (σ 2) * (J 1 (σ 0) * J 2 (σ 1) - J 1 (σ 1) * J 2 (σ 0)) ≠ 0) :
    ((evalJacobianMatrix (siCombinationMap 10000) siThetaStar).submatrix id σ).det ≠ 0 := by
  rw [Matrix.det_fin_three]; simp only [Matrix.submatrix_apply, id_eq]
  convert hne using 1; ring

theorem si_minor_det_excl0_ne_zero :
    ((evalJacobianMatrix (siCombinationMap 10000) siThetaStar).submatrix id ![1, 2, 3]).det ≠
      0 := by
  have hρ : siThetaStar 1 ≠ 0 := by simp; norm_num
  refine si_minor_det_ne_zero_tac ![1, 2, 3] ?_
  dsimp only; simp_rw [evalJacobianMatrix_siCombinationMap 10000 hρ]
  simp [siThetaStar_apply]; norm_num

theorem si_minor_det_excl1_ne_zero :
    ((evalJacobianMatrix (siCombinationMap 10000) siThetaStar).submatrix id ![0, 2, 3]).det ≠
      0 := by
  have hρ : siThetaStar 1 ≠ 0 := by simp; norm_num
  refine si_minor_det_ne_zero_tac ![0, 2, 3] ?_
  dsimp only; simp_rw [evalJacobianMatrix_siCombinationMap 10000 hρ]
  simp [siThetaStar_apply]; norm_num

theorem si_minor_det_excl2_ne_zero :
    ((evalJacobianMatrix (siCombinationMap 10000) siThetaStar).submatrix id ![0, 1, 3]).det ≠
      0 := by
  have hρ : siThetaStar 1 ≠ 0 := by simp; norm_num
  refine si_minor_det_ne_zero_tac ![0, 1, 3] ?_
  dsimp only; simp_rw [evalJacobianMatrix_siCombinationMap 10000 hρ]
  simp [siThetaStar_apply]; norm_num

theorem si_minor_det_excl3_ne_zero :
    ((evalJacobianMatrix (siCombinationMap 10000) siThetaStar).submatrix id ![0, 1, 2]).det ≠
      0 := by
  have hρ : siThetaStar 1 ≠ 0 := by simp; norm_num
  refine si_minor_det_ne_zero_tac ![0, 1, 2] ?_
  dsimp only; simp_rw [evalJacobianMatrix_siCombinationMap 10000 hρ]
  simp [siThetaStar_apply]; norm_num

/-- Every parameter coordinate `(β, ρ, γ, I₀)` of the SI model is structurally locally
non-identifiable. -/
theorem siReducedModel_isStructurallyNonIdentifiableCoord (T : ℝ) (i : Fin 4) :
    IsStructurallyNonIdentifiableCoord (siReducedModel 10000) (Icc 0 T) i := by
  have hreg : siThetaStar ∈ (siCombinationMap 10000).regularDomain :=
    siAdmissible_subset_regularDomain 10000 siThetaStar_mem_siAdmissible
  have hobs : ∀ θ₁ ∈ (siReducedModel 10000).admissible,
      ∀ θ₂ ∈ (siReducedModel 10000).admissible,
      (siCombinationMap 10000).eval θ₁ = (siCombinationMap 10000).eval θ₂ →
      (siReducedModel 10000).IsObsEquivalentOn (Icc 0 T) θ₁ θ₂ :=
    fun θ₁ h₁ θ₂ h₂ hξ ↦ siReducedModel_isObsEquivalentOn_of_combination_eq 10000 h₁ h₂ hξ
  fin_cases i
  · exact isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero (siReducedModel 10000)
      (siCombinationMap 10000) (Icc 0 T) 0 isOpen_siAdmissible
      (siCombinationMap_den_ne_zero 10000) hobs ![1, 2, 3]
      (fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk) hreg si_minor_det_excl0_ne_zero
  · exact isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero (siReducedModel 10000)
      (siCombinationMap 10000) (Icc 0 T) 1 isOpen_siAdmissible
      (siCombinationMap_den_ne_zero 10000) hobs ![0, 2, 3]
      (fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk) hreg si_minor_det_excl1_ne_zero
  · exact isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero (siReducedModel 10000)
      (siCombinationMap 10000) (Icc 0 T) 2 isOpen_siAdmissible
      (siCombinationMap_den_ne_zero 10000) hobs ![0, 1, 3]
      (fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk) hreg si_minor_det_excl2_ne_zero
  · exact isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero (siReducedModel 10000)
      (siCombinationMap 10000) (Icc 0 T) 3 isOpen_siAdmissible
      (siCombinationMap_den_ne_zero 10000) hobs ![0, 1, 2]
      (fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk) hreg si_minor_det_excl3_ne_zero

theorem not_isStructurallyGloballyIdentifiable_siReducedModel (T : ℝ) :
    ¬ IsStructurallyGloballyIdentifiable (siReducedModel 10000) (Icc 0 T) :=
  not_globallyIdentifiable_of_nonIdentifiableCoord (siReducedModel 10000) isOpen_siAdmissible
    ⟨siThetaStar, siThetaStar_mem_siAdmissible⟩
    (siReducedModel_isStructurallyNonIdentifiableCoord T 0)

end SICaseStudy

/-! ### 2. HIV Model Formulation, Uniqueness, and Scaling Equivalence -/

section HIVSetup

/-- Prior support box for the 6-parameter HIV model `(β, ρ, δ, c, λ, N)` (`tab:HIV_param`). -/
def hivAdmissible6 : Set (EuclideanSpace ℝ (Fin 6)) :=
  {θ | θ 0 ∈ Ioo (1e-6 : ℝ) 1e-3 ∧ θ 1 ∈ Ioo (1e-3 : ℝ) 0.1 ∧
    θ 2 ∈ Ioo (0.01 : ℝ) 2 ∧ θ 3 ∈ Ioo (1 : ℝ) 10 ∧
    θ 4 ∈ Ioo (1 : ℝ) 100 ∧ θ 5 ∈ Ioo (100 : ℝ) 5000}

theorem hivAdmissible6_def : hivAdmissible6 = {θ : EuclideanSpace ℝ (Fin 6) |
    θ 0 ∈ Ioo (1e-6 : ℝ) 1e-3 ∧ θ 1 ∈ Ioo (1e-3 : ℝ) 0.1 ∧
    θ 2 ∈ Ioo (0.01 : ℝ) 2 ∧ θ 3 ∈ Ioo (1 : ℝ) 10 ∧
    θ 4 ∈ Ioo (1 : ℝ) 100 ∧ θ 5 ∈ Ioo (100 : ℝ) 5000} := by rfl

@[simp, grind =]
theorem mem_hivAdmissible6_iff (θ : EuclideanSpace ℝ (Fin 6)) :
    θ ∈ hivAdmissible6 ↔ θ 0 ∈ Ioo (1e-6 : ℝ) 1e-3 ∧ θ 1 ∈ Ioo (1e-3 : ℝ) 0.1 ∧
      θ 2 ∈ Ioo (0.01 : ℝ) 2 ∧ θ 3 ∈ Ioo (1 : ℝ) 10 ∧
      θ 4 ∈ Ioo (1 : ℝ) 100 ∧ θ 5 ∈ Ioo (100 : ℝ) 5000 := by exact Iff.rfl

theorem isOpen_hivAdmissible6 : IsOpen hivAdmissible6 := by
  have heq : hivAdmissible6 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6) ⁻¹' Ioo (1e-6 : ℝ) 1e-3) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6) ⁻¹' Ioo (1e-3 : ℝ) 0.1) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6) ⁻¹' Ioo (0.01 : ℝ) 2) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6) ⁻¹' Ioo (1 : ℝ) 10) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) ⁻¹' Ioo (1 : ℝ) 100) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) ⁻¹' Ioo (100 : ℝ) 5000) := by
    ext θ; simp [and_assoc]
  rw [heq]
  exact (((((isOpen_proj_Ioo 0 _ _).inter (isOpen_proj_Ioo 1 _ _)).inter
    (isOpen_proj_Ioo 2 _ _)).inter (isOpen_proj_Ioo 3 _ _)).inter
    (isOpen_proj_Ioo 4 _ _)).inter (isOpen_proj_Ioo 5 _ _)

/-- Ground-truth 6-parameter HIV vector (`tab:HIV_param`). -/
def hivThetaStar6 : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![2.4e-5, 0.01, 0.5, 3, 10, 1000]

theorem hivThetaStar6_def :
    hivThetaStar6 = WithLp.toLp 2 ![(2.4e-5 : ℝ), 0.01, 0.5, 3, 10, 1000] := by rfl

@[simp, grind =]
theorem hivThetaStar6_apply (i : Fin 6) :
    hivThetaStar6 i = ![(2.4e-5 : ℝ), 0.01, 0.5, 3, 10, 1000] i := by rfl

theorem hivThetaStar6_mem_hivAdmissible6 : hivThetaStar6 ∈ hivAdmissible6 := by
  simp only [mem_hivAdmissible6_iff, hivThetaStar6_apply, mem_Ioo]
  norm_num

/-- Maximal set of 5 identifiable combinations `(λ N / c, c, ρ, β, δ)` for the HIV model. -/
def hivCombinationMap6 : RationalCombinationMap 6 5 where
  num := ![X 4 * X 5, X 3, X 1, X 0, X 2]
  den := ![X 3, 1, 1, 1, 1]

@[simp, grind =]
theorem hivCombinationMap6_num (j : Fin 5) :
    hivCombinationMap6.num j = ![X 4 * X 5, X 3, X 1, X 0, X 2] j := by rfl

@[simp, grind =]
theorem hivCombinationMap6_den (j : Fin 5) :
    hivCombinationMap6.den j = ![X 3, 1, 1, 1, 1] j := by rfl

theorem hivCombinationMap6_den_ne_zero (j : Fin 5) : hivCombinationMap6.den j ≠ 0 := by
  fin_cases j <;> simp [hivCombinationMap6_den, MvPolynomial.X_ne_zero]

theorem hivAdmissible6_subset_regularDomain :
    hivAdmissible6 ⊆ hivCombinationMap6.regularDomain := by
  intro θ hθ j
  have h3 : θ 3 ≠ 0 := by linarith [(mem_hivAdmissible6_iff θ).mp hθ |>.2.2.2.1.1]
  fin_cases j <;> simp [hivCombinationMap6_den, evalPoly_apply, h3]

/-- Scaling symmetry `(λ, N) ↦ (α λ, N / α)` on the 6-parameter HIV space. -/
def hivScale6 (α : ℝ) (θ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![θ 0, θ 1, θ 2, θ 3, α * θ 4, θ 5 / α]

@[simp, grind =]
theorem hivScale6_apply (α : ℝ) (θ : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    hivScale6 α θ i = ![θ 0, θ 1, θ 2, θ 3, α * θ 4, θ 5 / α] i := by rfl

theorem hivCombinationMap6_eval_hivScale6 {α : ℝ} (hα : α ≠ 0)
    (θ : EuclideanSpace ℝ (Fin 6)) :
    hivCombinationMap6.eval (hivScale6 α θ) = hivCombinationMap6.eval θ := by
  ext j; fin_cases j <;> simp [hivCombinationMap6_num, hivCombinationMap6_den, evalPoly_apply]
  field_simp [hα]

/-- Open bounded 9-parameter admissible domain `(β, ρ, δ, c, λ, N, T₀, T*₀, V₀)` for the
3-state HIV ODE system. -/
def hivAdmissible9 : Set (EuclideanSpace ℝ (Fin (6 + 3))) :=
  {θ | (splitParam θ).1 ∈ hivAdmissible6 ∧
    θ 6 ∈ Ioo (0 : ℝ) 1e5 ∧ θ 7 ∈ Ioo (-1 : ℝ) 1e5 ∧ θ 8 ∈ Ioo (0 : ℝ) 1e5}

@[simp, grind =]
theorem mem_hivAdmissible9_iff (θ : EuclideanSpace ℝ (Fin (6 + 3))) :
    θ ∈ hivAdmissible9 ↔ (splitParam θ).1 ∈ hivAdmissible6 ∧
      θ 6 ∈ Ioo (0 : ℝ) 1e5 ∧ θ 7 ∈ Ioo (-1 : ℝ) 1e5 ∧ θ 8 ∈ Ioo (0 : ℝ) 1e5 := by
  exact Iff.rfl

theorem isOpen_hivAdmissible9 : IsOpen hivAdmissible9 := by
  have heq : hivAdmissible9 =
      ((fun θ : EuclideanSpace ℝ (Fin (6 + 3)) ↦ (splitParam θ).1) ⁻¹' hivAdmissible6) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 9) ⁻¹' Ioo (0 : ℝ) 1e5) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 9) ⁻¹' Ioo (-1 : ℝ) 1e5) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (8 : Fin 9) ⁻¹' Ioo (0 : ℝ) 1e5) := by
    ext θ; simp [and_assoc]
  have hsplit : Continuous fun θ : EuclideanSpace ℝ (Fin (6 + 3)) ↦ (splitParam θ).1 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (Fin.castAdd 3 i)).continuous)
  rw [heq]
  exact (((isOpen_hivAdmissible6.preimage hsplit).inter (isOpen_proj_Ioo 6 _ _)).inter
    (isOpen_proj_Ioo 7 _ _)).inter (isOpen_proj_Ioo 8 _ _)

/-- 3-state HIV ODE system (`\eqref{eq:hiv}`) with observation `y(t) = V(t)`. -/
def hivODEModel : ParametricODEModel 6 3 1 where
  drift x βvec := WithLp.toLp 2 ![
    βvec 4 - βvec 1 * x 0 - βvec 0 * x 0 * x 2,
    βvec 0 * x 0 * x 2 - βvec 2 * x 1,
    βvec 5 * βvec 2 * x 1 - βvec 3 * x 2]
  obs x _ := WithLp.toLp 2 fun _ ↦ x 2
  admissible := hivAdmissible9

@[simp, grind =]
theorem hivODEModel_drift_apply (x : EuclideanSpace ℝ (Fin 3))
    (βvec : EuclideanSpace ℝ (Fin 6)) (j : Fin 3) :
    hivODEModel.drift x βvec j = ![
      βvec 4 - βvec 1 * x 0 - βvec 0 * x 0 * x 2,
      βvec 0 * x 0 * x 2 - βvec 2 * x 1,
      βvec 5 * βvec 2 * x 1 - βvec 3 * x 2] j := by rfl

@[simp, grind =]
theorem hivODEModel_obs_apply (x : EuclideanSpace ℝ (Fin 3))
    (βvec : EuclideanSpace ℝ (Fin 6)) (j : Fin 1) :
    hivODEModel.obs x βvec j = x 2 := by rfl

@[simp, grind =]
theorem hivODEModel_admissible : hivODEModel.admissible = hivAdmissible9 := by rfl

/-- Disease-free steady-state embedding `θ ↦ (θ, λ / ρ, 0, V₀) ∈ ℝ^9`. -/
def hivSteadyEmbed (V₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin (6 + 3)) :=
  joinParam θ (WithLp.toLp 2 ![θ 4 / θ 1, 0, V₀])

@[simp, grind =]
theorem hivSteadyEmbed_apply (V₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 6)) (k : Fin 9) :
    hivSteadyEmbed V₀ θ k =
      ![θ 0, θ 1, θ 2, θ 3, θ 4, θ 5, θ 4 / θ 1, 0, V₀] k := by
  fin_cases k <;> rfl

@[simp]
theorem splitParam_fst_hivSteadyEmbed (V₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 6)) :
    (splitParam (hivSteadyEmbed V₀ θ)).1 = θ := by
  ext i; fin_cases i <;> simp

theorem hivSteadyEmbed_1_hivThetaStar6_mem_hivAdmissible9 :
    hivSteadyEmbed 1 hivThetaStar6 ∈ hivAdmissible9 := by
  refine ⟨by rw [splitParam_fst_hivSteadyEmbed]; exact hivThetaStar6_mem_hivAdmissible6, ?_, ?_, ?_⟩
  all_goals simp [mem_Ioo]; norm_num

/-- 8 identifiable rational combinations `(λ N / c, c, ρ, β, δ, T₀ / λ, T*₀ / λ, V₀)` for
the full 9-parameter HIV initial-value problem. -/
def hivCombinationMap9 : RationalCombinationMap 9 8 where
  num := ![X 4 * X 5, X 3, X 1, X 0, X 2, X 6, X 7, X 8]
  den := ![X 3, 1, 1, 1, 1, X 4, X 4, 1]

@[simp, grind =]
theorem hivCombinationMap9_num (j : Fin 8) :
    hivCombinationMap9.num j = ![X 4 * X 5, X 3, X 1, X 0, X 2, X 6, X 7, X 8] j := by rfl

@[simp, grind =]
theorem hivCombinationMap9_den (j : Fin 8) :
    hivCombinationMap9.den j = ![X 3, 1, 1, 1, 1, X 4, X 4, 1] j := by rfl

theorem hivCombinationMap9_den_ne_zero (j : Fin 8) : hivCombinationMap9.den j ≠ 0 := by
  fin_cases j <;> simp [hivCombinationMap9_den, MvPolynomial.X_ne_zero]

theorem hivAdmissible9_subset_regularDomain :
    hivAdmissible9 ⊆ hivCombinationMap9.regularDomain := by
  intro θ hθ j
  have hmem := (mem_hivAdmissible9_iff θ).mp hθ |>.1
  have h3 : θ 3 ≠ 0 := by
    have := (mem_hivAdmissible6_iff _).mp hmem |>.2.2.2.1.1
    rw [splitParam_fst_apply] at this; exact (by linarith : θ (Fin.castAdd 3 3) ≠ 0)
  have h4 : θ 4 ≠ 0 := by
    have := (mem_hivAdmissible6_iff _).mp hmem |>.2.2.2.2.1.1
    rw [splitParam_fst_apply] at this; exact (by linarith : θ (Fin.castAdd 3 4) ≠ 0)
  fin_cases j <;> simp [hivCombinationMap9_den, evalPoly_apply, h3, h4]

private lemma norm_fin3_le_sum (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2),
    abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]

/-- Grönwall ODE trajectory uniqueness for the 3-state HIV model on `[0, Tmax]`. -/
theorem hivODEModel_trajectory_unique {θ : EuclideanSpace ℝ (Fin (6 + 3))} {Tmax : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx₁ : hivODEModel.IsTrajectory θ (Icc 0 Tmax) x₁)
    (hx₂ : hivODEModel.IsTrajectory θ (Icc 0 Tmax) x₂) :
    ∀ t ∈ Icc 0 Tmax, x₁ t = x₂ t := by
  let βvec := (splitParam θ).1
  have hc₁ : ContinuousOn x₁ (Icc 0 Tmax) := fun t ht ↦ (hx₁.2.2 t ht).continuousWithinAt
  have hc₂ : ContinuousOn x₂ (Icc 0 Tmax) := fun t ht ↦ (hx₂.2.2 t ht).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Tmax)).exists_bound_of_continuousOn hc₁
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Tmax)).exists_bound_of_continuousOn hc₂
  let M : ℝ := max M₁ 0 + max M₂ 0
  let K : ℝ := (|βvec 1| + |βvec 0| * M) + (|βvec 2| + |βvec 0| * M) +
    (|βvec 5 * βvec 2| + |βvec 3|)
  have hbound : ∀ t ∈ Ico (0 : ℝ) Tmax,
      ‖hivODEModel.drift (x₁ t) βvec - hivODEModel.drift (x₂ t) βvec‖ ≤
        K * ‖x₁ t - x₂ t‖ := by
    intro t ht
    have hdx : ∀ k : Fin 3, |x₁ t k - x₂ t k| ≤ ‖x₁ t - x₂ t‖ := fun k ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ t - x₂ t) k
    have hx₁_k : ∀ k : Fin 3, |x₁ t k| ≤ max M₁ 0 := fun k ↦
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ t) k)
        ((hM₁ t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
    have hx₂_k : ∀ k : Fin 3, |x₂ t k| ≤ max M₂ 0 := fun k ↦
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₂ t) k)
        ((hM₂ t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
    have hprod : |x₁ t 0 * x₁ t 2 - x₂ t 0 * x₂ t 2| ≤ M * ‖x₁ t - x₂ t‖ := by
      rw [show x₁ t 0 * x₁ t 2 - x₂ t 0 * x₂ t 2 =
        (x₁ t 0 - x₂ t 0) * x₁ t 2 + x₂ t 0 * (x₁ t 2 - x₂ t 2) by ring]
      calc |(x₁ t 0 - x₂ t 0) * x₁ t 2 + x₂ t 0 * (x₁ t 2 - x₂ t 2)|
          ≤ |x₁ t 0 - x₂ t 0| * |x₁ t 2| + |x₂ t 0| * |x₁ t 2 - x₂ t 2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ ‖x₁ t - x₂ t‖ * max M₁ 0 + max M₂ 0 * ‖x₁ t - x₂ t‖ :=
            add_le_add (mul_le_mul (hdx 0) (hx₁_k 2) (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul (hx₂_k 0) (hdx 2) (abs_nonneg _) (le_max_right M₂ 0))
        _ = M * ‖x₁ t - x₂ t‖ := by dsimp [M]; ring
    have hc0 : |hivODEModel.drift (x₁ t) βvec 0 - hivODEModel.drift (x₂ t) βvec 0| ≤
        (|βvec 1| + |βvec 0| * M) * ‖x₁ t - x₂ t‖ := by
      rw [show hivODEModel.drift (x₁ t) βvec 0 - hivODEModel.drift (x₂ t) βvec 0 =
        -βvec 1 * (x₁ t 0 - x₂ t 0) - βvec 0 * (x₁ t 0 * x₁ t 2 - x₂ t 0 * x₂ t 2) by
        simp [hivODEModel_drift_apply]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul]
      have := hdx 0; nlinarith [abs_nonneg (βvec 0), abs_nonneg (βvec 1)]
    have hc1 : |hivODEModel.drift (x₁ t) βvec 1 - hivODEModel.drift (x₂ t) βvec 1| ≤
        (|βvec 2| + |βvec 0| * M) * ‖x₁ t - x₂ t‖ := by
      rw [show hivODEModel.drift (x₁ t) βvec 1 - hivODEModel.drift (x₂ t) βvec 1 =
        βvec 0 * (x₁ t 0 * x₁ t 2 - x₂ t 0 * x₂ t 2) - βvec 2 * (x₁ t 1 - x₂ t 1) by
        simp [hivODEModel_drift_apply]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := hdx 1; nlinarith [abs_nonneg (βvec 0), abs_nonneg (βvec 2)]
    have hc2 : |hivODEModel.drift (x₁ t) βvec 2 - hivODEModel.drift (x₂ t) βvec 2| ≤
        (|βvec 5 * βvec 2| + |βvec 3|) * ‖x₁ t - x₂ t‖ := by
      rw [show hivODEModel.drift (x₁ t) βvec 2 - hivODEModel.drift (x₂ t) βvec 2 =
        (βvec 5 * βvec 2) * (x₁ t 1 - x₂ t 1) - βvec 3 * (x₁ t 2 - x₂ t 2) by
        simp [hivODEModel_drift_apply]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (βvec 5 * βvec 2), abs_mul (βvec 3)]
      have := hdx 1; have := hdx 2; nlinarith [abs_nonneg (βvec 5 * βvec 2), abs_nonneg (βvec 3)]
    exact (norm_fin3_le_sum _).trans (by
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      dsimp [K]; linarith)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := Tmax)
    (f := fun t ↦ x₁ t - x₂ t)
    (f' := fun t ↦ hivODEModel.drift (x₁ t) βvec - hivODEModel.drift (x₂ t) βvec)
    (hc₁.sub hc₂)
    (fun t ht ↦ ((hx₁.2.2 t ⟨ht.1, ht.2.le⟩).sub
      (hx₂.2.2 t ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici ht))
    (sub_eq_zero.mpr (hx₁.2.1.trans hx₂.2.1.symm)) hbound
  intro t ht; exact sub_eq_zero.mp (hzero t ht)

/-- Scaling symmetry `(λ, N, T₀, T*₀) ↦ (α λ, N / α, α T₀, α T*₀)` on `ℝ^9`. -/
def hivScale9 (α : ℝ) (θ : EuclideanSpace ℝ (Fin 9)) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 ![θ 0, θ 1, θ 2, θ 3, α * θ 4, θ 5 / α, α * θ 6, α * θ 7, θ 8]

@[simp, grind =]
theorem hivScale9_apply (α : ℝ) (θ : EuclideanSpace ℝ (Fin 9)) (k : Fin 9) :
    hivScale9 α θ k =
      ![θ 0, θ 1, θ 2, θ 3, α * θ 4, θ 5 / α, α * θ 6, α * θ 7, θ 8] k := by rfl

/-- Scaling invariance of 3-state HIV ODE trajectories (`α ≠ 0`). -/
theorem hivODEModel_isTrajectory_hivScale9 {α : ℝ} (hα : α ≠ 0)
    {θ : EuclideanSpace ℝ (Fin 9)} {Iset : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : hivODEModel.IsTrajectory θ Iset x) :
    hivODEModel.IsTrajectory (hivScale9 α θ) Iset
      (fun t ↦ WithLp.toLp 2 ![α * x t 0, α * x t 1, x t 2]) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![α * v 0, α * v 1, v 2]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp <;> ring
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 3)).continuous
        · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 3)).continuous
        · exact (EuclideanSpace.proj (2 : Fin 3)).continuous) }
  refine ⟨hx.1, ?_, fun t ht ↦ ?_⟩
  · ext k; fin_cases k <;> simp [hx.2.1]
  · refine (L.hasFDerivAt.comp_hasDerivWithinAt t (hx.2.2 t ht)).congr_deriv ?_
    ext k; fin_cases k <;> simp [L, hivODEModel_drift_apply, splitParam_fst_apply]
    · ring
    · ring
    · field_simp [hα]

end HIVSetup

end Papers.arxiv_2607_13243
