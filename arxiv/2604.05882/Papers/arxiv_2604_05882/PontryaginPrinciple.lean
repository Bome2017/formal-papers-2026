module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Shuo Wang, "Lecture Note for Bounded
   Controls in Continuous-Time and Control of Several Variables", arXiv:2604.05882,
   https://arxiv.org/abs/2604.05882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05882.Defs
public import PaperLib.Optimization.Control.MayerValueFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Basic.Real.Basic

/-!
# Smooth Finite-Horizon and Box-Constrained Pontryagin Maximum Principles

Formalization of Theorems 1 and 2 of Louis Shuo Wang's lecture note *Lecture Note for Bounded
Controls in Continuous-Time and Control of Several Variables* (`arXiv:2604.05882`, `ch8.tex`),
including the smooth Bolza-to-Mayer reduction via `ContDiffBump` localization, multi-state and
multi-control componentwise forms, interior stationarity, box control bounds, minimization
duality, endpoint variants, Mangasarian sufficiency bridges, and joint non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2604_05882.pontryagin_smooth_finite_horizon`: multi-state, multi-control smooth
  finite-horizon Pontryagin Maximum Principle (Theorem 2).
- `Papers.arxiv_2604_05882.pontryagin_smooth_finite_horizon_min`: minimization form and
  equivalence with maximizing the negative-cost Hamiltonian.
- `Papers.arxiv_2604_05882.pontryagin_smooth_finite_horizon_euclidean`,
  `Papers.arxiv_2604_05882.pontryagin_box_control_euclidean`,
  `Papers.arxiv_2604_05882.pontryagin_smooth_finite_horizon_no_payoff`: componentwise Euclidean
  form, interior stationarity, box projection bounds, and zero-payoff endpoint variant.
- `Papers.arxiv_2604_05882.pontryagin_box_scalar`: scalar box-constrained Pontryagin Maximum
  Principle with complementary sign conditions (Theorem 1).

## Source correspondence

- `ch8.tex:502-529` (Theorem 1, PMP with box-constrained scalar control):
  `pontryagin_box_scalar`, `pontryagin_box_scalar_real`.
- `ch8.tex:578-595` (Theorem 2, Pontryagin principle smooth finite-horizon form, and
  minimization Remark): `pontryagin_smooth_finite_horizon`,
  `pontryagin_smooth_finite_horizon_of_bounded`, `pontryagin_smooth_finite_horizon_min`.
- `ch8.tex:597-637` (Componentwise Form, Control Bounds, and Endpoint Variants):
  `pontryagin_smooth_finite_horizon_euclidean`, `pontryagin_box_control_euclidean`,
  `pontryagin_smooth_finite_horizon_no_payoff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2604_05882

/-! ### Hamiltonian gradients and partial derivatives -/

section HamiltonianGradients

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Costate gradient of `Dynamics.pontryaginHamiltonian`: `∇_p H(t, x, p, u) = g t x u`. -/
theorem hasGradientAt_pontryaginHamiltonian_costate
    (g : ℝ → E → V → E) (f : ℝ → E → V → ℝ) (t : ℝ) (x p₀ : E) (u : V) :
    HasGradientAt (fun p ↦ Dynamics.pontryaginHamiltonian g f t x p u) (g t x u) p₀ := by
  have h2 : HasFDerivAt (fun p : E ↦ inner ℝ p (g t x u))
      (InnerProductSpace.toDual ℝ E (g t x u)) p₀ := by
    rw [show (fun p : E ↦ inner ℝ p (g t x u)) = InnerProductSpace.toDual ℝ E (g t x u) by
      ext p; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]]
    exact (InnerProductSpace.toDual ℝ E (g t x u)).hasFDerivAt
  have hsum : HasFDerivAt (fun p ↦ Dynamics.pontryaginHamiltonian g f t x p u)
      (InnerProductSpace.toDual ℝ E (g t x u)) p₀ := by
    simpa only [Dynamics.pontryaginHamiltonian_def] using h2.const_add (f t x u)
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hsum.hasGradientAt

/-- Costate gradient evaluation `gradient (fun p ↦ H(t, x, p, u)) p₀ = g t x u`. -/
theorem gradient_pontryaginHamiltonian_costate
    (g : ℝ → E → V → E) (f : ℝ → E → V → ℝ) (t : ℝ) (x p₀ : E) (u : V) :
    gradient (fun p ↦ Dynamics.pontryaginHamiltonian g f t x p u) p₀ = g t x u :=
  (hasGradientAt_pontryaginHamiltonian_costate g f t x p₀ u).gradient

/-- State gradient formula for `Dynamics.pontryaginHamiltonian`. -/
theorem hasGradientAt_pontryaginHamiltonian_state
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {t : ℝ} {x p : E} {u : V}
    (hg : DifferentiableAt ℝ (fun y ↦ g t y u) x)
    (hf : DifferentiableAt ℝ (fun y ↦ f t y u) x) :
    HasGradientAt (fun y ↦ Dynamics.pontryaginHamiltonian g f t y p u)
      ((fderiv ℝ (fun y ↦ g t y u) x).adjoint p + gradient (fun y ↦ f t y u) x) x := by
  have hg' := (innerSL ℝ p).hasFDerivAt.comp x hg.hasFDerivAt
  rw [show (innerSL ℝ p).comp (fderiv ℝ (fun y ↦ g t y u) x) =
      InnerProductSpace.toDual ℝ E ((fderiv ℝ (fun y ↦ g t y u) x).adjoint p) by
    ext h; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]] at hg'
  have hsum : HasFDerivAt (fun y ↦ Dynamics.pontryaginHamiltonian g f t y p u)
      (InnerProductSpace.toDual ℝ E
        ((fderiv ℝ (fun y ↦ g t y u) x).adjoint p + gradient (fun y ↦ f t y u) x)) x := by
    rw [map_add, add_comm]; exact hf.hasGradientAt.hasFDerivAt.fun_add hg'
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hsum.hasGradientAt

/-- Control gradient formula for `Dynamics.pontryaginHamiltonian` when `V` is a Hilbert space. -/
theorem hasGradientAt_pontryaginHamiltonian_control
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {t : ℝ} {x p : E} {u : V}
    (hg : DifferentiableAt ℝ (fun v ↦ g t x v) u)
    (hf : DifferentiableAt ℝ (fun v ↦ f t x v) u) :
    HasGradientAt (fun v ↦ Dynamics.pontryaginHamiltonian g f t x p v)
      ((fderiv ℝ (fun v ↦ g t x v) u).adjoint p + gradient (fun v ↦ f t x v) u) u := by
  have hg' := (innerSL ℝ p).hasFDerivAt.comp u hg.hasFDerivAt
  rw [show (innerSL ℝ p).comp (fderiv ℝ (fun v ↦ g t x v) u) =
      InnerProductSpace.toDual ℝ V ((fderiv ℝ (fun v ↦ g t x v) u).adjoint p) by
    ext h; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]] at hg'
  have hsum : HasFDerivAt (fun v ↦ Dynamics.pontryaginHamiltonian g f t x p v)
      (InnerProductSpace.toDual ℝ V
        ((fderiv ℝ (fun v ↦ g t x v) u).adjoint p + gradient (fun v ↦ f t x v) u)) u := by
    rw [map_add, add_comm]; exact hf.hasGradientAt.hasFDerivAt.fun_add hg'
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hsum.hasGradientAt

/-- Coordinate derivative along `EuclideanSpace.single i 1` equals the `i`-th coordinate of the
gradient. -/
theorem deriv_single_eq_gradient_coord {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (i : Fin n) :
    deriv (fun r : ℝ ↦ F (x + r • EuclideanSpace.single i 1)) 0 = gradient F x i := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • EuclideanSpace.single i 1)
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcomp := (by simpa only [zero_smul, add_zero] using hF.hasFDerivAt :
    HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • EuclideanSpace.single i 1)).comp_hasDerivAt 0
      hline
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp.deriv, hF.hasGradientAt.fderiv_apply (y := EuclideanSpace.single i 1),
    real_inner_comm, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]

end HamiltonianGradients

/-! ### Bolza-to-Mayer state augmentation and smooth localization -/

section BolzaToMayer

private abbrev EAug (E : Type*) := WithLp 2 (WithLp 2 (E × ℝ) × ℝ)

private noncomputable def augXCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    EAug E →L[ℝ] E := (WithLp.fstL 2 ℝ E ℝ).comp (WithLp.fstL 2 ℝ (WithLp 2 (E × ℝ)) ℝ)

private noncomputable def augYCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    EAug E →L[ℝ] ℝ := (WithLp.sndL 2 ℝ E ℝ).comp (WithLp.fstL 2 ℝ (WithLp 2 (E × ℝ)) ℝ)

private noncomputable def augTCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    EAug E →L[ℝ] ℝ := WithLp.sndL 2 ℝ (WithLp 2 (E × ℝ)) ℝ

private noncomputable def mkAug {E : Type*} (x : E) (y τ : ℝ) : EAug E :=
  WithLp.toLp 2 (WithLp.toLp 2 (x, y), τ)

private noncomputable def mkAugCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × ℝ) × ℝ →L[ℝ] EAug E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (E × ℝ)) ℝ).symm.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.prodMap (.id ℝ ℝ))

private lemma mkAug_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₁ x₂ : E) (y₁ y₂ τ₁ τ₂ : ℝ) :
    mkAug x₁ y₁ τ₁ + mkAug x₂ y₂ τ₂ = mkAug (x₁ + x₂) (y₁ + y₂) (τ₁ + τ₂) :=
  ((mkAugCLM E).map_add ((x₁, y₁), τ₁) ((x₂, y₂), τ₂)).symm

@[simp] private lemma augXCLM_mkAug {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (y τ : ℝ) : augXCLM E (mkAug x y τ) = x := rfl

@[simp] private lemma augYCLM_mkAug {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (y τ : ℝ) : augYCLM E (mkAug x y τ) = y := rfl

@[simp] private lemma augTCLM_mkAug {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (y τ : ℝ) : augTCLM E (mkAug x y τ) = τ := rfl

private lemma inner_mkAug {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : EAug E) (x : E) (y τ : ℝ) :
    inner ℝ z (mkAug x y τ) = inner ℝ (augXCLM E z) x + augYCLM E z * y + augTCLM E z * τ := by
  simp only [mkAug, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, augXCLM, augYCLM,
    augTCLM, ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    WithLp.fst, WithLp.snd]; ring

private noncomputable def augLift {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → V → E) (f : ℝ → E → V → ℝ) (p : EAug E × V) : EAug E :=
  mkAug (g (augTCLM E p.1) (augXCLM E p.1) p.2) (f (augTCLM E p.1) (augXCLM E p.1) p.2) 1

private noncomputable def augLoc {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : ContDiffBump (0 : EAug E)) (g : ℝ → E → V → E) (f : ℝ → E → V → ℝ)
    (p : EAug E × V) : EAug E := χ p.1 • augLift g f p

private lemma contDiff_augLift {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (augLift g f) := by
  let proj : EAug E × V →L[ℝ] ℝ × E × V := ((augTCLM E).comp (.fst ℝ (EAug E) V)).prod
    (((augXCLM E).comp (.fst ℝ (EAug E) V)).prod (.snd ℝ (EAug E) V))
  exact (mkAugCLM E).contDiff.comp
    (((hg.comp proj.contDiff).prodMk (hf.comp proj.contDiff)).prodMk contDiff_const)

private lemma contDiff_augLoc {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (χ : ContDiffBump (0 : EAug E))
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (augLoc χ g f) := (χ.contDiff.comp contDiff_fst).smul (contDiff_augLift hg hf)

private lemma continuous_fderiv_augLoc {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ContDiffBump (0 : EAug E)) {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) :
    Continuous (fun p : EAug E × V ↦ fderiv ℝ (fun z ↦ augLoc χ g f (z, p.2)) p.1) := by
  have hG := contDiff_augLoc χ hg hf
  have hfd_eq : ∀ p : EAug E × V, fderiv ℝ (fun z ↦ augLoc χ g f (z, p.2)) p.1 =
      (fderiv ℝ (augLoc χ g f) p).comp (.inl ℝ (EAug E) V) := fun p ↦ by
    have hc := (hG.differentiable one_ne_zero p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const _ _) :
        HasFDerivAt (fun z ↦ (z, p.2)) (.inl ℝ (EAug E) V) p.1)
    dsimp only [Function.comp_def] at hc; exact hc.fderiv
  simp_rw [hfd_eq]; exact (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const

private lemma isRegularControlField_augLoc {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (χ : ContDiffBump (0 : EAug E)) {g : ℝ → E → V → E}
    {f : ℝ → E → V → ℝ} (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) (U : Set V) (K : ℝ) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField
      (fun p : EAug E × ↥(U ∩ Metric.closedBall (0 : V) K) ↦ augLoc χ g f (p.1, (p.2 : V)))
      M L := by
  have hS_comp :
      IsCompact (Metric.closedBall (0 : EAug E) χ.rOut ×ˢ Metric.closedBall (0 : V) K) :=
    (isCompact_closedBall (0 : EAug E) χ.rOut).prod (isCompact_closedBall (0 : V) K)
  have hG := contDiff_augLoc χ hg hf; have hD := continuous_fderiv_augLoc χ hg hf
  obtain ⟨M₀, hM₀⟩ := hS_comp.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨L₀, hL₀⟩ := hS_comp.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max M₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _,
    hG.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun u ↦ hG.comp (contDiff_id.prodMk (contDiff_const (c := (u : V)))),
    hD.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)), ?_, ?_⟩
  · intro z u; by_cases hz : z ∈ Metric.closedBall (0 : EAug E) χ.rOut
    · exact (hM₀ (z, (u : V)) ⟨hz, u.2.2⟩).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, not_le] at hz
      simp [augLoc, χ.zero_of_le_dist hz.le]
  · intro z u; by_cases hz : z ∈ Metric.closedBall (0 : EAug E) χ.rOut
    · exact (hL₀ (z, (u : V)) ⟨hz, u.2.2⟩).trans (le_max_left _ _)
    · have hev : (fun w ↦ augLoc χ g f (w, (u : V))) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hw
        simp only [augLoc, χ.zero_of_le_dist hw.le, zero_smul]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _

private lemma hasGradientAt_mayerTerm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {z : EAug E} (hφ : DifferentiableAt ℝ φ (augXCLM E z)) :
    HasGradientAt (fun w : EAug E ↦ -(augYCLM E w + φ (augXCLM E w)))
      (mkAug (-gradient φ (augXCLM E z)) (-1) 0) z := by
  have hsum := ((augYCLM E).hasFDerivAt.fun_add
    (hφ.hasGradientAt.hasFDerivAt.comp z (augXCLM E).hasFDerivAt)).fun_neg
  dsimp only [Function.comp_def] at hsum
  rw [show -(augYCLM E +
      (InnerProductSpace.toDual ℝ E (gradient φ (augXCLM E z))).comp (augXCLM E)) =
      InnerProductSpace.toDual ℝ (EAug E) (mkAug (-gradient φ (augXCLM E z)) (-1) 0) by
    ext h; simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, inner_mkAug, inner_neg_right, real_inner_comm]
    ring] at hsum
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hsum.hasGradientAt

private lemma augY_adjoint_augLift {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} (z q : EAug E) (v : V) :
    augYCLM E ((fderiv ℝ (fun w ↦ augLift g f (w, v)) z).adjoint q) = 0 := by
  rw [show augYCLM E ((fderiv ℝ (fun w ↦ augLift g f (w, v)) z).adjoint q) =
      inner ℝ ((fderiv ℝ (fun w ↦ augLift g f (w, v)) z).adjoint q) (mkAug 0 1 0) by
    rw [inner_mkAug, inner_zero_right, mul_one, mul_zero, zero_add, add_zero],
    ContinuousLinearMap.adjoint_inner_left]
  have hconst : (fun r : ℝ ↦ augLift g f (z + r • mkAug (0 : E) 1 0, v)) =
      fun _ ↦ augLift g f (z, v) := by
    ext r; simp only [augLift, map_add, map_smul, augTCLM_mkAug, smul_eq_mul, mul_zero, add_zero,
      augXCLM_mkAug, smul_zero]
  by_cases hdiff : DifferentiableAt ℝ (fun w ↦ augLift g f (w, v)) z
  · have hline : HasDerivAt (fun r : ℝ ↦ z + r • mkAug (0 : E) 1 0) (mkAug (0 : E) 1 0) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (mkAug (0 : E) 1 0)).const_add z
    have hcomp := (by simpa only [zero_smul, add_zero] using hdiff :
      DifferentiableAt ℝ (fun w ↦ augLift g f (w, v))
        (z + (0 : ℝ) • mkAug (0 : E) 1 0)).hasFDerivAt.comp_hasDerivAt 0 hline
    dsimp only [Function.comp_def] at hcomp; simp only [zero_smul, add_zero] at hcomp
    rw [hcomp.unique (by rw [hconst]; exact hasDerivAt_const 0 _), inner_zero_right]
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply, inner_zero_right]

private lemma augX_adjoint_augLift {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    (hg_diff : ∀ t u, Differentiable ℝ (fun x ↦ g t x u))
    (hf_diff : ∀ t u, Differentiable ℝ (fun x ↦ f t x u))
    (h_diff : ∀ z v, DifferentiableAt ℝ (fun w ↦ augLift g f (w, v)) z) (z q : EAug E) (v : V) :
    augXCLM E ((fderiv ℝ (fun w ↦ augLift g f (w, v)) z).adjoint q) =
      (fderiv ℝ (fun y ↦ g (augTCLM E z) y v) (augXCLM E z)).adjoint (augXCLM E q) +
        (augYCLM E q) • gradient (fun y ↦ f (augTCLM E z) y v) (augXCLM E z) := by
  refine ext_inner_right ℝ fun hx ↦ ?_
  have hleft : inner ℝ (augXCLM E ((fderiv ℝ (fun w ↦ augLift g f (w, v)) z).adjoint q)) hx =
      inner ℝ q ((fderiv ℝ (fun w ↦ augLift g f (w, v)) z) (mkAug hx 0 0)) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_mkAug, mul_zero, mul_zero, add_zero,
      add_zero]
  have hz : HasDerivAt (fun r : ℝ ↦ z + r • mkAug hx 0 0) (mkAug hx 0 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (mkAug hx 0 0)).const_add z
  have hline : HasDerivAt (fun r : ℝ ↦ augLift g f (z + r • mkAug hx 0 0, v))
      ((fderiv ℝ (fun w ↦ augLift g f (w, v)) z) (mkAug hx 0 0)) 0 := by
    have hd0 : DifferentiableAt ℝ (fun w ↦ augLift g f (w, v)) (z + (0 : ℝ) • mkAug hx 0 0) := by
      simpa only [zero_smul, add_zero] using h_diff z v
    simpa only [zero_smul, add_zero, Function.comp_def] using hd0.hasFDerivAt.comp_hasDerivAt 0 hz
  have hderiv_eq : (fderiv ℝ (fun w ↦ augLift g f (w, v)) z) (mkAug hx 0 0) =
      mkAug (fderiv ℝ (fun y ↦ g (augTCLM E z) y v) (augXCLM E z) hx)
        (fderiv ℝ (fun y ↦ f (augTCLM E z) y v) (augXCLM E z) hx) 0 := by
    refine hline.unique ?_
    rw [show (fun r : ℝ ↦ augLift g f (z + r • mkAug hx 0 0, v)) =
        fun r : ℝ ↦ mkAugCLM E ((g (augTCLM E z) (augXCLM E z + r • hx) v,
          f (augTCLM E z) (augXCLM E z + r • hx) v), 1) by
      ext r; simp only [augLift, map_add, map_smul, augTCLM_mkAug, smul_zero, add_zero,
        augXCLM_mkAug]; rfl]
    have hx_line : HasDerivAt (fun r : ℝ ↦ augXCLM E z + r • hx) hx 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const hx).const_add (augXCLM E z)
    have hdg := (by simpa only [zero_smul, add_zero] using
      (hg_diff (augTCLM E z) v (augXCLM E z)).hasFDerivAt :
      HasFDerivAt (fun y ↦ g (augTCLM E z) y v) _ (augXCLM E z + (0 : ℝ) • hx)).comp_hasDerivAt
        0 hx_line
    have hdf := (by simpa only [zero_smul, add_zero] using
      (hf_diff (augTCLM E z) v (augXCLM E z)).hasFDerivAt :
      HasFDerivAt (fun y ↦ f (augTCLM E z) y v) _ (augXCLM E z + (0 : ℝ) • hx)).comp_hasDerivAt
        0 hx_line
    exact (mkAugCLM E).hasFDerivAt.comp_hasDerivAt 0
      ((hdg.prodMk hdf).prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ)))
  rw [hleft, hderiv_eq, inner_mkAug, mul_zero, add_zero, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
    (hf_diff (augTCLM E z) v (augXCLM E z)).hasGradientAt.fderiv_apply (y := hx), real_inner_comm]

private lemma integral_augLift_eq {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {t₀ t : ℝ} {z : ℝ → EAug E}
    {x : ℝ → E} {v : ℝ → V} (hx_eq : ∀ s, augXCLM E (z s) = x s)
    (hτ : ∀ s ∈ uIoc t₀ t, augTCLM E (z s) = s)
    (hlift : IntervalIntegrable (fun s ↦ augLift g f (z s, v s)) volume t₀ t) :
    (∫ s in t₀..t, augLift g f (z s, v s)) =
      mkAug (∫ s in t₀..t, g s (x s) (v s)) (∫ s in t₀..t, f s (x s) (v s)) (t - t₀) := by
  have hx_e : (∫ s in t₀..t, augXCLM E (augLift g f (z s, v s))) =
      ∫ s in t₀..t, g s (x s) (v s) := intervalIntegral.integral_congr_ae
    (ae_of_all _ fun s hs ↦ by simp only [augLift, augXCLM_mkAug, hx_eq, hτ s hs])
  have hy_e : (∫ s in t₀..t, augYCLM E (augLift g f (z s, v s))) =
      ∫ s in t₀..t, f s (x s) (v s) := intervalIntegral.integral_congr_ae
    (ae_of_all _ fun s hs ↦ by simp only [augLift, augYCLM_mkAug, hx_eq, hτ s hs])
  have ht_e : (∫ s in t₀..t, augTCLM E (augLift g f (z s, v s))) = t - t₀ := by simp [augLift]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (E × ℝ)) ℝ).injective; ext1
  · apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective; ext1
    · change augXCLM E (∫ s in t₀..t, augLift g f (z s, v s)) = _
      rw [← (augXCLM E).intervalIntegral_comp_comm hlift, hx_e]; rfl
    · change augYCLM E (∫ s in t₀..t, augLift g f (z s, v s)) = _
      rw [← (augYCLM E).intervalIntegral_comp_comm hlift, hy_e]; rfl
  · change augTCLM E (∫ s in t₀..t, augLift g f (z s, v s)) = _
    rw [← (augTCLM E).intervalIntegral_comp_comm hlift, ht_e]; rfl

private lemma pmp_cutoff_radius {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V} {t₀ t₁ : ℝ} {x₀ : E}
    {x_star : ℝ → E} {u_star : ℝ → V} (ht : t₀ ≤ t₁)
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hopt : ∀ (x : ℝ → E) (u : ℝ → V), IsAdmissibleProcess g f U t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hz_bound : ∀ t ∈ Icc t₀ t₁,
      ‖mkAug (x_star t) (∫ s in t₀..t, f s (x_star s) (u_star s)) t‖ ≤ R₀)
    {K : ℝ} {v₀ : V} (hv₀ : v₀ ∈ U ∩ Metric.closedBall (0 : V) K)
    (hu_ae_K : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖u_star t‖ ≤ K) :
    ∃ lam : ℝ → E, ContinuousOn lam (Icc t₀ t₁) ∧ lam t₁ = gradient φ (x_star t₁) ∧
      (∀ t ∈ Icc t₀ t₁, lam t = gradient φ (x_star t₁) +
        ∫ s in t..t₁, ((fderiv ℝ (fun y ↦ g s y (u_star s)) (x_star s)).adjoint (lam s) +
          gradient (fun y ↦ f s y (u_star s)) (x_star s))) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ U ∩ Metric.closedBall (0 : V) K,
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t)) := by
  classical
  let U_K : Set V := U ∩ Metric.closedBall (0 : V) K
  let χ : ContDiffBump (0 : EAug E) := ⟨R₀ + 1, R₀ + 2, by linarith, by linarith⟩
  obtain ⟨M, L, hf_reg⟩ := isRegularControlField_augLoc χ hg hf U K
  let z₀ : EAug E := mkAug x₀ 0 t₀
  let z_star : ℝ → EAug E := fun t ↦ mkAug (x_star t) (∫ s in t₀..t, f s (x_star s) (u_star s)) t
  rcases isAdmissibleProcess_iff.mp hadm with
    ⟨hx₀, hx_cont, hu_mem, hu_meas, hg_int, hf_int, hx_sol⟩
  have hu_ae_mem : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), u_star t ∈ U_K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_ae_K] with t htm hKt
    exact ⟨hu_mem t htm, by simpa [Metric.mem_closedBall, dist_zero_right] using hKt⟩
  let u_K : ℝ → ↥U_K := fun t ↦ if h : u_star t ∈ U_K then ⟨u_star t, h⟩ else ⟨v₀, hv₀⟩
  have hu_K_ae : (fun t ↦ (u_K t : V)) =ᵐ[volume.restrict (Icc t₀ t₁)] u_star := by
    filter_upwards [hu_ae_mem] with t htm; dsimp only [u_K]; split_ifs; rfl
  have hu_K_meas : AEStronglyMeasurable u_K (volume.restrict (Icc t₀ t₁)) :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp (hu_meas.congr hu_K_ae.symm)
  let u_bar : Dynamics.EkelandControl t₀ t₁ ↥U_K := Dynamics.EkelandControl.mk u_K hu_K_meas
  have hu_bar_ae : (fun t ↦ (u_bar.rep t : V)) =ᵐ[volume.restrict (Icc t₀ t₁)] u_star := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae u_K hu_K_meas, hu_K_ae] with t ht1 ht2
    rw [← ht2]; exact congrArg Subtype.val ht1
  have hy_cont :
      ContinuousOn (fun t ↦ ∫ s in t₀..t, f s (x_star s) (u_star s)) (Icc t₀ t₁) := by
    simpa only [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  have hz_cont : ContinuousOn z_star (Icc t₀ t₁) := (mkAugCLM E).continuous.comp_continuousOn
    ((hx_cont.prodMk hy_cont).prodMk continuousOn_id)
  have hz_sol : ∀ t ∈ Icc t₀ t₁, z_star t = z₀ +
      ∫ s in t₀..t, augLoc χ g f (z_star s, (u_bar.rep s : V)) := fun t ht_m ↦ by
    have hsub : uIcc t₀ t ⊆ uIcc t₀ t₁ := by
      rw [uIcc_of_le ht_m.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_m.2
    have hg_s := hg_int.mono_set hsub; have hf_s := hf_int.mono_set hsub
    have hcongr : (∫ s in t₀..t, augLoc χ g f (z_star s, (u_bar.rep s : V))) =
        ∫ s in t₀..t, augLift g f (z_star s, u_star s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with s hs hs_m
      rw [uIoc_of_le ht_m.1] at hs_m
      have hsI : s ∈ Icc t₀ t₁ := ⟨hs_m.1.le, hs_m.2.trans ht_m.2⟩
      have hχ : χ (z_star s) = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hz_bound s hsI).trans (by linarith))
      change χ (z_star s) • _ = _; rw [hχ, one_smul, hs hsI]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ t :=
      intervalIntegrable_const
    have hlift_i : IntervalIntegrable (fun s ↦ augLift g f (z_star s, u_star s)) volume t₀ t :=
      ⟨(mkAugCLM E).integrable_comp ((hg_s.1.prodMk hf_s.1).prodMk h1.1),
        (mkAugCLM E).integrable_comp ((hg_s.2.prodMk hf_s.2).prodMk h1.2)⟩
    rw [hcongr, integral_augLift_eq (x := x_star) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hlift_i]
    dsimp only [z_star, z₀]; rw [mkAug_add, ← hx_sol t ht_m, zero_add, add_sub_cancel]
  have hz_eq_traj := Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_reg ht hz_cont hz_sol
  let Φ : EAug E → ℝ := fun z ↦ -(augYCLM E z + φ (augXCLM E z))
  have hΦ_grad : HasGradientAt Φ (mkAug (-gradient φ (x_star t₁)) (-1) 0)
      (Dynamics.controlTraj hf_reg ht z₀ u_bar t₁) := by
    rw [← hz_eq_traj (right_mem_Icc.mpr ht)]
    have hm := hasGradientAt_mayerTerm (z := z_star t₁) (φ := φ)
      (by dsimp only [z_star]; rw [augXCLM_mkAug]; exact hφ.differentiable one_ne_zero _)
    dsimp only [z_star] at hm; rw [augXCLM_mkAug] at hm; exact hm
  let C_tr : ℝ := 2 * M * Real.exp (L * (t₁ - t₀)) + 1
  have hM_nn : 0 ≤ M := hf_reg.nonneg_bound; have hC_pos : 0 < C_tr := by positivity
  have h_local_opt : ∀ᶠ u in 𝓝 u_bar,
      Φ (Dynamics.controlTraj hf_reg ht z₀ u_bar t₁) ≤
        Φ (Dynamics.controlTraj hf_reg ht z₀ u t₁) := by
    filter_upwards [Metric.ball_mem_nhds u_bar (inv_pos.mpr (mul_pos two_pos hC_pos))]
      with u hu_ball
    rw [Metric.mem_ball] at hu_ball
    let z_u := Dynamics.controlTraj hf_reg ht z₀ u
    have hz_u_close : ∀ t ∈ Icc t₀ t₁, z_u t ∈ Metric.closedBall (0 : EAug E) χ.rIn :=
        fun t ht_m ↦ by
      have hdist := Dynamics.norm_controlTraj_sub_le hf_reg ht z₀ z₀ u u_bar t ht_m
      rw [sub_self, norm_zero, zero_add] at hdist
      have h1 : ‖z_u t - z_star t‖ ≤ C_tr * dist u u_bar := by
        rw [hz_eq_traj ht_m]; refine hdist.trans ?_
        rw [show 2 * M * dist u u_bar * Real.exp (L * (t₁ - t₀)) =
          (2 * M * Real.exp (L * (t₁ - t₀))) * dist u u_bar by ring]
        exact mul_le_mul_of_nonneg_right (by dsimp [C_tr]; linarith) dist_nonneg
      have h2 : ‖z_u t - z_star t‖ ≤ 1 / 2 := calc
        ‖z_u t - z_star t‖ ≤ C_tr * dist u u_bar := h1
        _ ≤ C_tr * (2 * C_tr)⁻¹ := mul_le_mul_of_nonneg_left hu_ball.le hC_pos.le
        _ = 1 / 2 := by field_simp
      rw [Metric.mem_closedBall, dist_zero_right]; change ‖z_u t‖ ≤ R₀ + 1
      calc ‖z_u t‖ = ‖z_star t + (z_u t - z_star t)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z_star t‖ + ‖z_u t - z_star t‖ := norm_add_le _ _
        _ ≤ R₀ + 1 / 2 := add_le_add (hz_bound t ht_m) h2
        _ ≤ R₀ + 1 := add_le_add_right (by norm_num : (1 / 2 : ℝ) ≤ 1) R₀
    have hz_u_sol : ∀ t ∈ Icc t₀ t₁, z_u t = z₀ +
        ∫ s in t₀..t, augLift g f (z_u s, (u.rep s : V)) := fun t ht_m ↦ by
      dsimp only [z_u]; rw [Dynamics.controlTraj_eq_add_intervalIntegral hf_reg ht z₀ u t ht_m]
      congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs_m ↦ ?_)
      rw [uIoc_of_le ht_m.1] at hs_m
      have hχ := χ.one_of_mem_closedBall (hz_u_close s ⟨hs_m.1.le, hs_m.2.trans ht_m.2⟩)
      change χ (z_u s) • _ = _; rw [hχ, one_smul]
    have hz_u_cont := Dynamics.continuousOn_controlTraj hf_reg ht z₀ u
    have hlift_int : IntegrableOn (fun s ↦ augLift g f (z_u s, (u.rep s : V))) (Icc t₀ t₁) :=
      IntegrableOn.congr_fun ((hf_reg.isCaratheodoryLipschitzOn_control ht
        u.aestronglyMeasurable_rep).integrableOn_comp hz_u_cont)
        (fun s hs ↦ by
          change χ (z_u s) • _ = _; rw [χ.one_of_mem_closedBall (hz_u_close s hs), one_smul])
        measurableSet_Icc
    let x_u : ℝ → E := fun t ↦ augXCLM E (z_u t)
    let y_u : ℝ → ℝ := fun t ↦ augYCLM E (z_u t)
    let v_u : ℝ → V := fun t ↦ (u.rep t : V)
    have hlift_i : ∀ t ∈ Icc t₀ t₁,
        IntervalIntegrable (fun s ↦ augLift g f (z_u s, v_u s)) volume t₀ t := fun t ht_m ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_m.1).mpr
        (hlift_int.mono_set (Icc_subset_Icc_right ht_m.2))
    have hτ_u : ∀ t ∈ Icc t₀ t₁, augTCLM E (z_u t) = t := fun t ht_m ↦ by
      have h_eq := congrArg (augTCLM E) (hz_u_sol t ht_m)
      rw [map_add, ← (augTCLM E).intervalIntegral_comp_comm (hlift_i t ht_m)] at h_eq
      rw [h_eq]; simp [z₀, augLift]
    have h_int_u : ∀ t ∈ Icc t₀ t₁, (∫ s in t₀..t, augLift g f (z_u s, v_u s)) =
        mkAug (∫ s in t₀..t, g s (x_u s) (v_u s))
          (∫ s in t₀..t, f s (x_u s) (v_u s)) (t - t₀) := fun t ht_m ↦
      integral_augLift_eq (fun _ ↦ rfl) (fun s hs ↦ by
        rw [uIoc_of_le ht_m.1] at hs; exact hτ_u s ⟨hs.1.le, hs.2.trans ht_m.2⟩) (hlift_i t ht_m)
    have hg_u_int : IntervalIntegrable (fun s ↦ g s (x_u s) (v_u s)) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (IntegrableOn.congr_fun
        ((augXCLM E).integrable_comp hlift_int) (fun s hs ↦ by
          simp only [augLift, augXCLM_mkAug, x_u, v_u, hτ_u s hs]) measurableSet_Icc)
    have hf_u_int : IntervalIntegrable (fun s ↦ f s (x_u s) (v_u s)) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (IntegrableOn.congr_fun
        ((augYCLM E).integrable_comp hlift_int) (fun s hs ↦ by
          simp only [augLift, augYCLM_mkAug, x_u, v_u, hτ_u s hs]) measurableSet_Icc)
    have hx_u_adm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_u v_u :=
      isAdmissibleProcess_iff.mpr ⟨by dsimp [x_u, z_u]; rw [Dynamics.controlTraj_initial]; rfl,
        (augXCLM E).continuous.comp_continuousOn hz_u_cont, fun t _ ↦ (u.rep t).2.1,
        continuous_subtype_val.comp_aestronglyMeasurable u.aestronglyMeasurable_rep,
        hg_u_int, hf_u_int, fun t ht_m ↦ by
          have hz_t := congrArg (augXCLM E) (hz_u_sol t ht_m)
          rwa [map_add, h_int_u t ht_m, augXCLM_mkAug, augXCLM_mkAug] at hz_t⟩
    have hy_u_t₁ : y_u t₁ = ∫ s in t₀..t₁, f s (x_u s) (v_u s) := by
      have hz_t := congrArg (augYCLM E) (hz_u_sol t₁ (right_mem_Icc.mpr ht))
      rwa [map_add, h_int_u t₁ (right_mem_Icc.mpr ht), augYCLM_mkAug, augYCLM_mkAug, zero_add]
        at hz_t
    have hopt_u := hopt x_u v_u hx_u_adm
    change -((augYCLM E) (Dynamics.controlTraj hf_reg ht z₀ u_bar t₁) +
        φ ((augXCLM E) (Dynamics.controlTraj hf_reg ht z₀ u_bar t₁))) ≤
      -((augYCLM E) (z_u t₁) + φ ((augXCLM E) (z_u t₁)))
    rw [← hz_eq_traj (right_mem_Icc.mpr ht)]
    change -((∫ s in t₀..t₁, f s (x_star s) (u_star s)) + φ (x_star t₁)) ≤ -(y_u t₁ + φ (x_u t₁))
    rw [hy_u_t₁]; simp only [Dynamics.bolzaCost_apply] at hopt_u; linarith
  obtain ⟨p, hp_ac, _, hp_sol, -, hp_max, -⟩ :=
    Dynamics.pontryagin_maximum_principle_freeEndpoint_of_isLocalMin ht hf_reg z₀ u_bar
      hΦ_grad h_local_opt
  have hp_cont : ContinuousOn p (Icc t₀ t₁) := hp_ac.continuousOn.mono (by rw [uIcc_of_le ht])
  have hjac_eq : ∀ s ∈ Icc t₀ t₁, Dynamics.controlJacobian hf_reg ht z₀ u_bar s =
      fderiv ℝ (fun w ↦ augLift g f (w, (u_bar.rep s : V))) (z_star s) := fun s hs ↦ by
    rw [Dynamics.controlJacobian_def, ← hz_eq_traj hs]
    have hball : χ =ᶠ[𝓝 (z_star s)] 1 := χ.eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball, dist_zero_right]; exact (hz_bound s hs).trans_lt (by linarith))
    have heq : (fun w ↦ augLoc χ g f (w, (u_bar.rep s : V))) =ᶠ[𝓝 (z_star s)]
        fun w ↦ augLift g f (w, (u_bar.rep s : V)) := by
      filter_upwards [hball] with w hw; change χ w • _ = _; rw [hw, Pi.one_apply, one_smul]
    exact heq.fderiv_eq
  have hadj_int : IntegrableOn
      (fun s ↦ (Dynamics.controlJacobian hf_reg ht z₀ u_bar s).adjoint (p s)) (Icc t₀ t₁) :=
    IntegrableOn.congr_fun ((ODE.isCaratheodoryLipschitzOn_neg_adjoint ht
      (Dynamics.aestronglyMeasurable_controlJacobian hf_reg ht z₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf_reg ht z₀ u_bar)
      (integrableOn_zero (μ := volume))).integrableOn_comp hp_cont).neg
      (fun s _ ↦ by simp) measurableSet_Icc
  have hp_y_eq : ∀ t ∈ Icc t₀ t₁, augYCLM E (p t) = 1 := fun t ht_m ↦ by
    have hpt := congrArg (augYCLM E) (hp_sol t ht_m)
    have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_m.2).mpr
      (hadj_int.mono_set (Icc_subset_Icc_left ht_m.1))
    rw [map_add, ← (augYCLM E).intervalIntegral_comp_comm hint_t] at hpt
    have hint_y : (∫ s in t..t₁,
        augYCLM E ((Dynamics.controlJacobian hf_reg ht z₀ u_bar s).adjoint (p s))) = 0 := by
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_),
        intervalIntegral.integral_zero]
      rw [uIoc_of_le ht_m.2] at hs
      rw [hjac_eq s ⟨ht_m.1.trans hs.1.le, hs.2⟩, augY_adjoint_augLift]
    rw [hpt, map_neg, augYCLM_mkAug, neg_neg, hint_y, add_zero]
  have hg_dx : ∀ t u, Differentiable ℝ (fun x ↦ g t x u) := fun t u ↦
    (hg.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      one_ne_zero
  have hf_dx : ∀ t u, Differentiable ℝ (fun x ↦ f t x u) := fun t u ↦
    (hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      one_ne_zero
  have h_dl : ∀ z v, DifferentiableAt ℝ (fun w ↦ augLift g f (w, v)) z := fun z v ↦
    ((contDiff_augLift hg hf).comp (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable
      one_ne_zero z
  let lam : ℝ → E := fun t ↦ augXCLM E (p t)
  refine ⟨lam, (augXCLM E).continuous.comp_continuousOn hp_cont, ?_, ?_, ?_⟩
  · simpa only [lam, intervalIntegral.integral_same, add_zero, map_neg, augXCLM_mkAug,
      neg_neg] using congrArg (augXCLM E) (hp_sol t₁ (right_mem_Icc.mpr ht))
  · intro t ht_m
    have hpt := congrArg (augXCLM E) (hp_sol t ht_m)
    have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_m.2).mpr
      (hadj_int.mono_set (Icc_subset_Icc_left ht_m.1))
    rw [map_add, ← (augXCLM E).intervalIntegral_comp_comm hint_t] at hpt
    dsimp only [lam]; rw [hpt, map_neg, augXCLM_mkAug, neg_neg]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with s hs hs_m
    rw [uIoc_of_le ht_m.2] at hs_m
    have hs_Icc : s ∈ Icc t₀ t₁ := ⟨ht_m.1.trans hs_m.1.le, hs_m.2⟩
    rw [hjac_eq s hs_Icc, augX_adjoint_augLift hg_dx hf_dx h_dl, hp_y_eq s hs_Icc,
      one_smul, hs hs_Icc]; rfl
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hp_max, hu_bar_ae] with t ht_m hmax_t
        hu_eq v hv
    have hχ : χ (z_star t) = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hz_bound t ht_m).trans (by linarith))
    have hspec := hmax_t ⟨v, hv⟩; rw [← hz_eq_traj ht_m] at hspec
    simp only [augLoc, hχ, one_smul, augLift, z_star, augTCLM_mkAug, augXCLM_mkAug,
      hu_eq] at hspec
    have hp_dec : p t = mkAug (lam t) 1 (augTCLM E (p t)) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (E × ℝ)) ℝ).injective; ext1
      · apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
        ext1 <;> [rfl; exact hp_y_eq t ht_m]
      · rfl
    rw [hp_dec, inner_mkAug, inner_mkAug, augXCLM_mkAug, augYCLM_mkAug, augTCLM_mkAug] at hspec
    simp only [Dynamics.pontryaginHamiltonian_apply]; linarith

end BolzaToMayer

/-! ### Smooth finite-horizon Pontryagin Maximum Principle (Theorem 2) -/

section SmoothFiniteHorizon

private lemma gradient_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x : E} (hh : DifferentiableAt ℝ h x) :
    gradient (fun y ↦ -h y) x = -gradient h x := by
  have hfd : HasFDerivAt (fun y ↦ -h y) (InnerProductSpace.toDual ℝ E (-gradient h x)) x := by
    rw [map_neg]; exact hh.hasGradientAt.hasFDerivAt.fun_neg
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient

private lemma diff_state {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → E → V → F} (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (t : ℝ) (u : V) : Differentiable ℝ (fun y ↦ g t y u) :=
  (hg.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable one_ne_zero

private lemma diff_control {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → E → V → F} (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (t : ℝ) (x : E) : Differentiable ℝ (fun v ↦ g t x v) :=
  (hg.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero

private lemma differentiableAt_H_state {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) (t : ℝ) (x p : E) (u : V) :
    DifferentiableAt ℝ (fun y ↦ Dynamics.pontryaginHamiltonian g f t y p u) x :=
  (hasGradientAt_pontryaginHamiltonian_state (diff_state hg t u x) (diff_state hf t u x)
    (p := p)).differentiableAt

private lemma differentiableAt_H_control {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) (t : ℝ) (x p : E) (u : V) :
    DifferentiableAt ℝ (fun v ↦ Dynamics.pontryaginHamiltonian g f t x p v) u :=
  (hasGradientAt_pontryaginHamiltonian_control (diff_control hg t x u) (diff_control hf t x u)
    (p := p)).differentiableAt

private lemma continuous_state_fderiv {E V F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → E → V → F}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × E × V ↦ fderiv ℝ (fun y ↦ g p.1 y p.2.2) p.2.1) := by
  let L : E →L[ℝ] ℝ × E × V :=
    (0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] V))
  have hfd : ∀ p : ℝ × E × V, fderiv ℝ (fun y ↦ g p.1 y p.2.2) p.2.1 =
      (fderiv ℝ (fun q : ℝ × E × V ↦ g q.1 q.2.1 q.2.2) p).comp L := fun p ↦ by
    have hc := (hg.differentiable one_ne_zero p).hasFDerivAt.comp p.2.1
      ((hasFDerivAt_const p.1 p.2.1).prodMk
        ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)) :
        HasFDerivAt (fun y : E ↦ (p.1, y, p.2.2)) L p.2.1)
    dsimp only [Function.comp_def] at hc; exact hc.fderiv
  simp_rw [hfd]; exact (hg.continuous_fderiv one_ne_zero).clm_comp continuous_const

private lemma continuous_state_gradient {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → E → V → ℝ} (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × E × V ↦ gradient (fun y ↦ f p.1 y p.2.2) p.2.1) := by
  have hge : ∀ p : ℝ × E × V, gradient (fun y ↦ f p.1 y p.2.2) p.2.1 =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ f p.1 y p.2.2) p.2.1) := fun p ↦ by
    rw [(diff_state hf p.1 p.2.2 p.2.1).hasGradientAt.hasFDerivAt.fderiv,
      LinearIsometryEquiv.symm_apply_apply]
  simp_rw [hge]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (continuous_state_fderiv hf)

private lemma adjoint_integrable_data {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {t₀ t₁ : ℝ} {x_star : ℝ → E} {u_star : ℝ → V}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2))
    (hx_cont : ContinuousOn x_star (Icc t₀ t₁))
    (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc t₀ t₁)))
    (hu_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖u_star t‖ ≤ K) :
    AEStronglyMeasurable (fun s ↦ fderiv ℝ (fun y ↦ g s y (u_star s)) (x_star s))
      (volume.restrict (Icc t₀ t₁)) ∧
    IntegrableOn (fun s ↦ ‖fderiv ℝ (fun y ↦ g s y (u_star s)) (x_star s)‖) (Icc t₀ t₁) ∧
    IntegrableOn (fun s ↦ gradient (fun y ↦ f s y (u_star s)) (x_star s)) (Icc t₀ t₁) := by
  have hp_meas : AEStronglyMeasurable (fun s ↦ (s, x_star s, u_star s))
      (volume.restrict (Icc t₀ t₁)) := (continuousOn_id.aestronglyMeasurable
    measurableSet_Icc).prodMk ((hx_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas)
  have hA_cont := continuous_state_fderiv hg; have hb_cont := continuous_state_gradient hf
  have hA_meas := hA_cont.comp_aestronglyMeasurable hp_meas
  have hb_meas := hb_cont.comp_aestronglyMeasurable hp_meas
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨K_u, hK_u⟩ := hu_bdd
  let S : Set (ℝ × E × V) := Icc t₀ t₁ ×ˢ
    (Metric.closedBall (0 : E) (max M_x 0) ×ˢ Metric.closedBall (0 : V) (max K_u 0))
  have hS_comp : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C_A, hC_A⟩ := hS_comp.exists_bound_of_continuousOn hA_cont.continuousOn
  obtain ⟨C_b, hC_b⟩ := hS_comp.exists_bound_of_continuousOn hb_cont.continuousOn
  have hp_mem : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), (s, x_star s, u_star s) ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hK_u] with s hs hKs
    refine ⟨hs, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact (hM_x s hs).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hKs.trans (le_max_left _ _)
  refine ⟨hA_meas,
    (integrableOn_const (C := max C_A 0) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm
      (hp_mem.mono fun s hs ↦ by rw [norm_norm]; exact (hC_A _ hs).trans (le_max_left _ _)),
    (integrableOn_const (C := max C_b 0) (hs := measure_Icc_lt_top.ne)).mono' hb_meas
      (hp_mem.mono fun s hs ↦ (hC_b _ hs).trans (le_max_left _ _))⟩

private lemma hu_bdd_of_isBounded {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} {x₀ : E} {x_star : ℝ → E} {u_star : ℝ → V}
    (hU_bdd : Bornology.IsBounded U) (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star) :
    ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖u_star t‖ ≤ K := by
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : V); refine ⟨R, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_m
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    hR ((isAdmissibleProcess_iff.mp hadm).2.2.1 t ht_m)

/-- **Pontryagin Maximum Principle (smooth finite-horizon form, Theorem 2).**
Let `(x_star, u_star)` be an admissible process on `[t₀, t₁]` (`t₀ ≤ t₁`) with essentially
bounded control `u_star` maximizing `Dynamics.bolzaCost f φ t₀ t₁` over `U`-valued admissible
processes with `x t₀ = x₀`, where `g, f, φ` are `C¹` and `U` is nonempty. Then there exists an
absolutely continuous costate `lam : ℝ → E` with `lam t₁ = ∇φ(x_star t₁)`, state equation
`ẋ*(t) = ∇_λ H`, costate equation `λ̇(t) = -∇_x H`, and pointwise maximization over `U` a.e. -/
theorem pontryagin_smooth_finite_horizon {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} {x₀ : E} {x_star : ℝ → E} {u_star : ℝ → V} (ht : t₀ ≤ t₁) (hU : U.Nonempty)
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hu_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖u_star t‖ ≤ K)
    (hopt : ∀ (x : ℝ → E) (u : ℝ → V), IsAdmissibleProcess g f U t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star) :
    ∃ lam : ℝ → E, AbsolutelyContinuousOnInterval lam t₀ t₁ ∧ lam t₁ = gradient φ (x_star t₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x_star (gradient (fun p ↦
        Dynamics.pontryaginHamiltonian g f t (x_star t) p (u_star t)) (lam t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt lam (-gradient (fun y ↦
        Dynamics.pontryaginHamiltonian g f t y (lam t) (u_star t)) (x_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ U,
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t)) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hU; obtain ⟨K_u, hK_u⟩ := hu_bdd
  let K₀ : ℝ := max (max K_u 0) ‖v₀‖
  rcases isAdmissibleProcess_iff.mp hadm with ⟨-, hx_cont, -, hu_meas, -, hf_int, -⟩
  have hy_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, f s (x_star s) (u_star s)) (Icc t₀ t₁) := by
    simpa only [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  have hz_cont : ContinuousOn
      (fun t ↦ mkAug (x_star t) (∫ s in t₀..t, f s (x_star s) (u_star s)) t) (Icc t₀ t₁) :=
    (mkAugCLM E).continuous.comp_continuousOn ((hx_cont.prodMk hy_cont).prodMk continuousOn_id)
  obtain ⟨R_z, hR_z⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hz_bound : ∀ t ∈ Icc t₀ t₁,
      ‖mkAug (x_star t) (∫ s in t₀..t, f s (x_star s) (u_star s)) t‖ ≤ max R_z 0 :=
    fun t ht_m ↦ (hR_z t ht_m).trans (le_max_left _ _)
  have hcut : ∀ k : ℕ, ∃ lam : ℝ → E, ContinuousOn lam (Icc t₀ t₁) ∧
      lam t₁ = gradient φ (x_star t₁) ∧
      (∀ t ∈ Icc t₀ t₁, lam t = gradient φ (x_star t₁) +
        ∫ s in t..t₁, ((fderiv ℝ (fun y ↦ g s y (u_star s)) (x_star s)).adjoint (lam s) +
          gradient (fun y ↦ f s y (u_star s)) (x_star s))) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ U ∩ Metric.closedBall (0 : V) (K₀ + k),
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t)) := fun k ↦
    pmp_cutoff_radius ht hg hf hφ hadm hopt (le_max_right R_z 0) hz_bound (v₀ := v₀)
      ⟨hv₀, by rw [Metric.mem_closedBall, dist_zero_right]
               exact (le_max_right _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg k))⟩
      (hK_u.mono fun t hKt ↦ hKt.trans ((le_max_left K_u 0).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg k)))))
  let lam_of : ℕ → ℝ → E := fun k ↦ Classical.choose (hcut k)
  let lam : ℝ → E := lam_of 0
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (fun y ↦ g s y (u_star s)) (x_star s)
  let b : ℝ → E := fun s ↦ gradient (fun y ↦ f s y (u_star s)) (x_star s)
  obtain ⟨hA_meas, hA_norm, hb_int⟩ := adjoint_integrable_data hg hf hx_cont hu_meas ⟨K_u, hK_u⟩
  have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint ht hA_meas hA_norm hb_int
  have hlam_eq : ∀ k : ℕ, ∀ t ∈ Icc t₀ t₁, lam_of k t = lam t := fun k ↦ by
    rcases Classical.choose_spec (hcut k) with ⟨hk_c, hk_e, hk_s, -⟩
    rcases Classical.choose_spec (hcut 0) with ⟨h0_c, h0_e, h0_s, -⟩
    have h_int_k : IntegrableOn (fun s ↦ (A s).adjoint (lam_of k s) + b s) (Icc t₀ t₁) :=
      (hcar.integrableOn_comp hk_c).neg.congr_fun
        (fun s _ ↦ by simp only [Pi.neg_apply]; abel) measurableSet_Icc
    have h_int_0 : IntegrableOn (fun s ↦ (A s).adjoint (lam s) + b s) (Icc t₀ t₁) :=
      (hcar.integrableOn_comp h0_c).neg.congr_fun
        (fun s _ ↦ by simp only [Pi.neg_apply]; abel) measurableSet_Icc
    have hdiff_sol : ∀ t ∈ Icc t₀ t₁, (lam_of k t - lam t) =
        (lam_of k t₁ - lam t₁) + ∫ s in t..t₁, (A s).adjoint (lam_of k s - lam s) :=
        fun t ht_m ↦ by
      have hik := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_m.2).mpr
        (h_int_k.mono_set (Icc_subset_Icc_left ht_m.1))
      have hi0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_m.2).mpr
        (h_int_0.mono_set (Icc_subset_Icc_left ht_m.1))
      dsimp only [lam_of, lam]
      rw [hk_s t ht_m, h0_s t ht_m, hk_e, h0_e, sub_self, zero_add, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hik hi0]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [(A s).adjoint.map_sub]; abel
    exact fun t ht_m ↦ sub_eq_zero.mp (ODE.eqOn_zero_of_backwardAdjoint_terminal_zero ht hA_meas
      hA_norm (hk_c.sub h0_c) hdiff_sol
      (by simp only [Pi.sub_apply]; rw [hk_e, h0_e, sub_self]) t ht_m)
  rcases Classical.choose_spec (hcut 0) with ⟨h0_c, hlam0_end, h0_s, -⟩
  have hRHS_int : IntegrableOn (fun s ↦ -(A s).adjoint (lam s) - b s) (Icc t₀ t₁) :=
    hcar.integrableOn_comp h0_c
  have hlam_sub_eq : ∀ t ∈ Icc t₀ t₁, lam t =
      lam t₁ - ∫ s in t..t₁, (-(A s).adjoint (lam s) - b s) := fun t ht_m ↦ by
    have h_neg : (∫ s in t..t₁, (-(A s).adjoint (lam s) - b s)) =
        -∫ s in t..t₁, ((A s).adjoint (lam s) + b s) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by abel
    dsimp only [lam, lam_of] at hlam0_end ⊢
    rw [h_neg, sub_neg_eq_add, hlam0_end]; exact h0_s t ht_m
  have hac_deriv :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      ht hRHS_int).mpr hlam_sub_eq
  refine ⟨lam, hac_deriv.1, by dsimp only [lam, lam_of]; exact hlam0_end, ?_, ?_, ?_⟩
  · filter_upwards [(hadm.absolutelyContinuous_and_ae_hasDerivAt ht).2] with t hxt
    rwa [gradient_pontryaginHamiltonian_costate]
  · filter_upwards [hac_deriv.2] with t hlt
    have hgrad := (hasGradientAt_pontryaginHamiltonian_state (p := lam t)
      (diff_state hg t (u_star t) (x_star t)) (diff_state hf t (u_star t) (x_star t))).gradient
    refine hlt.congr_deriv ?_; dsimp only [A, b]; rw [hgrad]; abel
  · have h_all : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
        ∀ k : ℕ, ∀ v ∈ U ∩ Metric.closedBall (0 : V) (K₀ + k),
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam_of k t) v ≤
            Dynamics.pontryaginHamiltonian g f t (x_star t) (lam_of k t) (u_star t) :=
      ae_all_iff.mpr fun k ↦ (Classical.choose_spec (hcut k)).2.2.2
    filter_upwards [ae_restrict_mem measurableSet_Icc, h_all] with t ht_m hk_t v hv
    have hK₀ : 0 ≤ K₀ := le_trans (le_max_right K_u 0) (le_max_left _ _)
    obtain ⟨k, hk⟩ := exists_nat_ge ‖v‖
    have hspec := hk_t k v ⟨hv, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
    rwa [hlam_eq k t ht_m] at hspec

/-- Specialization of `pontryagin_smooth_finite_horizon` when `U` is bounded (requiring no
separate essential boundedness hypothesis on `u_star`). -/
theorem pontryagin_smooth_finite_horizon_of_bounded {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} {x₀ : E} {x_star : ℝ → E} {u_star : ℝ → V} (ht : t₀ ≤ t₁) (hU : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U)
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hopt : ∀ (x : ℝ → E) (u : ℝ → V), IsAdmissibleProcess g f U t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star) :
    ∃ lam : ℝ → E, AbsolutelyContinuousOnInterval lam t₀ t₁ ∧ lam t₁ = gradient φ (x_star t₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x_star (gradient (fun p ↦
        Dynamics.pontryaginHamiltonian g f t (x_star t) p (u_star t)) (lam t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt lam (-gradient (fun y ↦
        Dynamics.pontryaginHamiltonian g f t y (lam t) (u_star t)) (x_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ U,
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t)) :=
  pontryagin_smooth_finite_horizon ht hU hg hf hφ hadm (hu_bdd_of_isBounded hU_bdd hadm) hopt

/-- Sign-flip identity connecting minimization and maximization Hamiltonians:
`H_{(g, -f)}(t, x, -λ, u) = -H_{(g, f)}(t, x, λ, u)`. -/
lemma pontryagin_hamiltonian_neg_eq {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℝ → E → V → E) (f : ℝ → E → V → ℝ) (t : ℝ) (x lam : E) (u : V) :
    Dynamics.pontryaginHamiltonian g (fun s y v ↦ -f s y v) t x (-lam) u =
      -Dynamics.pontryaginHamiltonian g f t x lam u := by
  simp only [Dynamics.pontryaginHamiltonian_apply, inner_neg_left]; ring

/-- **Minimization Pontryagin Maximum Principle (smooth finite-horizon form).**
For minimizing `Dynamics.bolzaCost f φ t₀ t₁`, the adjoint `lam` satisfies the identical state,
costate, and terminal equations while `u_star` minimizes `H(t, x*(t), λ(t), ·)` over `U` a.e. -/
theorem pontryagin_smooth_finite_horizon_min {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {φ : E → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} {x₀ : E} {x_star : ℝ → E} {u_star : ℝ → V} (ht : t₀ ≤ t₁) (hU : U.Nonempty)
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hu_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖u_star t‖ ≤ K)
    (hopt : ∀ (x : ℝ → E) (u : ℝ → V), IsAdmissibleProcess g f U t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f φ t₀ t₁ x_star u_star ≤ Dynamics.bolzaCost f φ t₀ t₁ x u) :
    ∃ lam : ℝ → E, AbsolutelyContinuousOnInterval lam t₀ t₁ ∧ lam t₁ = gradient φ (x_star t₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x_star (gradient (fun p ↦
        Dynamics.pontryaginHamiltonian g f t (x_star t) p (u_star t)) (lam t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt lam (-gradient (fun y ↦
        Dynamics.pontryaginHamiltonian g f t y (lam t) (u_star t)) (x_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ U,
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t) ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v) := by
  let f_neg : ℝ → E → V → ℝ := fun s y v ↦ -f s y v
  let φ_neg : E → ℝ := fun y ↦ -φ y
  have hadm_neg : IsAdmissibleProcess g f_neg U t₀ t₁ x₀ x_star u_star := by
    rcases isAdmissibleProcess_iff.mp hadm with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6.neg, h7⟩
  have hopt_neg : ∀ x u, IsAdmissibleProcess g f_neg U t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f_neg φ_neg t₀ t₁ x u ≤
        Dynamics.bolzaCost f_neg φ_neg t₀ t₁ x_star u_star := fun x u hu ↦ by
    rcases isAdmissibleProcess_iff.mp hu with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hle := hopt x u ⟨h1, h2, h3, h4, h5,
      h6.neg.congr_ae (ae_of_all _ fun t ↦ neg_neg (f t (x t) (u t))), h7⟩
    simp only [Dynamics.bolzaCost_apply, f_neg, φ_neg, intervalIntegral.integral_neg] at hle ⊢
    linarith
  obtain ⟨μ, hμ_ac, hμ_end, -, hμ_deriv, hμ_max⟩ :=
    pontryagin_smooth_finite_horizon ht hU hg hf.neg hφ.neg hadm_neg hu_bdd hopt_neg
  let lam : ℝ → E := fun t ↦ -μ t
  refine ⟨lam, hμ_ac.neg, ?_, ?_, ?_, ?_⟩
  · dsimp only [lam]; rw [hμ_end, gradient_neg (hφ.differentiable one_ne_zero _), neg_neg]
  · filter_upwards [(hadm.absolutelyContinuous_and_ae_hasDerivAt ht).2] with t hxt
    rwa [gradient_pontryaginHamiltonian_costate]
  · filter_upwards [hμ_deriv] with t hmt
    have hH_eq : (fun y ↦ Dynamics.pontryaginHamiltonian g f_neg t y (μ t) (u_star t)) =
        fun y ↦ -Dynamics.pontryaginHamiltonian g f t y (lam t) (u_star t) := funext fun y ↦ by
      rw [show μ t = -lam t from (neg_neg (μ t)).symm]
      exact pontryagin_hamiltonian_neg_eq g f t y (lam t) (u_star t)
    have h_dn := hmt.neg
    rwa [hH_eq, gradient_neg (differentiableAt_H_state hg hf t (x_star t) (lam t) (u_star t)),
      neg_neg] at h_dn
  · filter_upwards [hμ_max] with t hmax v hv
    have hspec := hmax v hv
    rw [show μ t = -lam t from (neg_neg (μ t)).symm, pontryagin_hamiltonian_neg_eq,
      pontryagin_hamiltonian_neg_eq] at hspec; linarith

/-- **Componentwise Euclidean form of Theorem 2** (`ch8.tex:597-611`), including coordinatewise
state/adjoint derivatives and interior stationarity `∂H/∂u_k = 0` when `u_star t ∈ interior U`. -/
theorem pontryagin_smooth_finite_horizon_euclidean {n m : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {t₀ t₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t₁) (hU : U.Nonempty)
    (hg : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hu_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖u_star t‖ ≤ K)
    (hopt : ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
      IsAdmissibleProcess g f U t₀ t₁ x₀ x u →
        Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin n), AbsolutelyContinuousOnInterval lam t₀ t₁ ∧
      (∀ i : Fin n, lam t₁ i =
        deriv (fun r : ℝ ↦ φ (x_star t₁ + r • EuclideanSpace.single i 1)) 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ i : Fin n,
        HasDerivAt (fun s ↦ x_star s i) (g t (x_star t) (u_star t) i) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ j : Fin n, HasDerivAt (fun s ↦ lam s j)
        (-deriv (fun r : ℝ ↦ Dynamics.pontryaginHamiltonian g f t
          (x_star t + r • EuclideanSpace.single j 1) (lam t) (u_star t)) 0) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ U,
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), u_star t ∈ interior U → ∀ k : Fin m,
        deriv (fun r : ℝ ↦ Dynamics.pontryaginHamiltonian g f t
          (x_star t) (lam t) (u_star t + r • EuclideanSpace.single k 1)) 0 = 0) := by
  obtain ⟨lam, hl_ac, hl_end, hx_deriv, hl_deriv, hl_max⟩ :=
    pontryagin_smooth_finite_horizon ht hU hg hf hφ hadm hu_bdd hopt
  refine ⟨lam, hl_ac, fun i ↦ ?_, ?_, ?_, hl_max, ?_⟩
  · rw [hl_end, deriv_single_eq_gradient_coord (hφ.differentiable one_ne_zero _) i]
  · filter_upwards [hx_deriv] with t hxt i
    rw [gradient_pontryaginHamiltonian_costate] at hxt
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hxt
    dsimp only [Function.comp_def] at hcomp; simpa only [EuclideanSpace.coe_proj] using hcomp
  · filter_upwards [hl_deriv] with t hlt j
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hlt
    dsimp only [Function.comp_def] at hcomp
    simp only [EuclideanSpace.coe_proj, PiLp.neg_apply] at hcomp
    rwa [deriv_single_eq_gradient_coord (differentiableAt_H_state hg hf t _ _ _) j]
  · filter_upwards [hl_max] with t hmax_t hint k
    have hcont : ContinuousAt (fun r : ℝ ↦ u_star t + r • EuclideanSpace.single k (1 : ℝ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using mem_interior_iff_mem_nhds.mp hint))
    have hmax_r : IsMaxOn (fun r : ℝ ↦ Dynamics.pontryaginHamiltonian g f t
        (x_star t) (lam t) (u_star t + r • EuclideanSpace.single k 1))
        (Icc (-δ / 2) (δ / 2)) 0 := fun r hr ↦ by
      have hrb : r ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hm := hmax_t _ (hδ_ball hrb)
      dsimp only [Set.mem_ofPred_eq]; simpa only [zero_smul, add_zero] using hm
    have hline : HasDerivAt (fun r : ℝ ↦ u_star t + r • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single k (1 : ℝ))).const_add (u_star t)
    have hHu0 : DifferentiableAt ℝ (fun v ↦ Dynamics.pontryaginHamiltonian g f t
        (x_star t) (lam t) v) (u_star t + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using
        differentiableAt_H_control hg hf t (x_star t) (lam t) (u_star t)
    have hder := hHu0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    dsimp only [Function.comp_def] at hder
    have hcomp := complementaryMax_of_hasDerivAt_isMaxOn (a := -δ / 2) (b := δ / 2)
      (by linarith) ⟨by linarith, by linarith⟩ hmax_r hder
    rw [hder.deriv]; exact hcomp.2.1 ⟨by linarith, by linarith⟩

/-- **Componentwise control bounds (`ch8.tex:612-627`).**
For a product box `U = {v | ∀ k, v k ∈ Icc (a k) (b k)}` (`a k ≤ b k`), boundedness of `U` holds
automatically, and whenever `a k < b k`, the optimal control satisfies `ComplementaryMax` and
`SignConditionsMax` in each coordinate `k` with respect to `∂H/∂u_k`. -/
theorem pontryagin_box_control_euclidean {n m : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {a b : Fin m → ℝ} (hab : ∀ k : Fin m, a k ≤ b k)
    {t₀ t₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t₁)
    (hg : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f
      {v : EuclideanSpace ℝ (Fin m) | ∀ k : Fin m, v k ∈ Icc (a k) (b k)} t₀ t₁ x₀ x_star u_star)
    (hopt : ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
      IsAdmissibleProcess g f
        {v : EuclideanSpace ℝ (Fin m) | ∀ k : Fin m, v k ∈ Icc (a k) (b k)} t₀ t₁ x₀ x u →
        Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin n), AbsolutelyContinuousOnInterval lam t₀ t₁ ∧
      (∀ i : Fin n, lam t₁ i =
        deriv (fun r : ℝ ↦ φ (x_star t₁ + r • EuclideanSpace.single i 1)) 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ i : Fin n,
        HasDerivAt (fun s ↦ x_star s i) (g t (x_star t) (u_star t) i) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ j : Fin n, HasDerivAt (fun s ↦ lam s j)
        (-deriv (fun r : ℝ ↦ Dynamics.pontryaginHamiltonian g f t
          (x_star t + r • EuclideanSpace.single j 1) (lam t) (u_star t)) 0) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ k : Fin m, a k < b k →
        let d := deriv (fun r : ℝ ↦ Dynamics.pontryaginHamiltonian g f t
          (x_star t) (lam t) (u_star t + r • EuclideanSpace.single k 1)) 0
        ComplementaryMax (a k) (b k) (u_star t k) d ∧
          SignConditionsMax (a k) (b k) (u_star t k) d) := by
  let U : Set (EuclideanSpace ℝ (Fin m)) := {v | ∀ k : Fin m, v k ∈ Icc (a k) (b k)}
  have hU : U.Nonempty := ⟨WithLp.toLp 2 a, fun k ↦ left_mem_Icc.mpr (hab k)⟩
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))]
    refine ⟨√(∑ k : Fin m, (max |a k| |b k|) ^ 2), fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ sq_le_sq' ?_ ?_)
    · linarith [norm_nonneg (v.ofLp k), abs_nonneg (a k), le_max_left |a k| |b k|]
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hv k).1, neg_le_abs (a k), le_max_left |a k| |b k|],
        by linarith [(hv k).2, le_abs_self (b k), le_max_right |a k| |b k|]⟩
  obtain ⟨lam, hl_ac, hl_end, hx_deriv, hl_deriv, hl_max, -⟩ :=
    pontryagin_smooth_finite_horizon_euclidean ht hU hg hf hφ hadm
      (hu_bdd_of_isBounded hU_bdd hadm) hopt
  refine ⟨lam, hl_ac, hl_end, hx_deriv, hl_deriv, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hl_max] with t ht_m hmax_t k hak
  have hu_mem := (isAdmissibleProcess_iff.mp hadm).2.2.1 t ht_m
  have hmax_k : IsMaxOn (fun r : ℝ ↦ Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t)
      (u_star t + (r - u_star t k) • EuclideanSpace.single k 1))
      (Icc (a k) (b k)) (u_star t k) := fun r hr ↦ by
    have hv_mem : u_star t + (r - u_star t k) • EuclideanSpace.single k 1 ∈ U := fun j ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
        smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; simpa only [↓reduceIte, mul_one, add_sub_cancel] using hr
      · simpa only [hjk, ↓reduceIte, mul_zero, add_zero] using hu_mem j
    have hm := hmax_t _ hv_mem
    dsimp only [Set.mem_ofPred_eq]; simpa only [sub_self, zero_smul, add_zero] using hm
  have hHu := differentiableAt_H_control hg hf t (x_star t) (lam t) (u_star t)
  have hline : HasDerivAt
      (fun r : ℝ ↦ u_star t + (r - u_star t k) • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) (u_star t k) := by
    simpa only [one_smul] using (((hasDerivAt_id' (u_star t k)).sub_const (u_star t k)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add (u_star t)
  have hHu0 : DifferentiableAt ℝ (fun v ↦ Dynamics.pontryaginHamiltonian g f t
      (x_star t) (lam t) v)
      (u_star t + (u_star t k - u_star t k) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa only [sub_self, zero_smul, add_zero] using hHu
  have hder := hHu0.hasFDerivAt.comp_hasDerivAt (u_star t k) hline
  dsimp only [Function.comp_def] at hder
  have hd_eq : fderiv ℝ (fun v ↦ Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v)
      (u_star t + (u_star t k - u_star t k) • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) =
      deriv (fun r : ℝ ↦ Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t)
        (u_star t + r • EuclideanSpace.single k 1)) 0 := by
    rw [sub_self, zero_smul, add_zero,
      hHu.hasGradientAt.fderiv_apply (y := EuclideanSpace.single k 1),
      real_inner_comm, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
      deriv_single_eq_gradient_coord hHu k]
  rw [hd_eq] at hder
  have hcomp := complementaryMax_of_hasDerivAt_isMaxOn hak (hu_mem k) hmax_k hder
  exact ⟨hcomp, (signConditionsMax_iff_complementaryMax hak (hu_mem k)).mpr hcomp⟩

/-- Zero terminal payoff specialization (`φ = 0 → λ(t₁) = 0`, `ch8.tex:636`). -/
theorem pontryagin_smooth_finite_horizon_no_payoff {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {g : ℝ → E → V → E} {f : ℝ → E → V → ℝ} {U : Set V} {t₀ t₁ : ℝ}
    {x₀ : E} {x_star : ℝ → E} {u_star : ℝ → V} (ht : t₀ ≤ t₁) (hU : U.Nonempty)
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × V ↦ f p.1 p.2.1 p.2.2))
    (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hu_bdd : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖u_star t‖ ≤ K)
    (hopt : ∀ (x : ℝ → E) (u : ℝ → V), IsAdmissibleProcess g f U t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f (fun _ ↦ 0) t₀ t₁ x u ≤
        Dynamics.bolzaCost f (fun _ ↦ 0) t₀ t₁ x_star u_star) :
    ∃ lam : ℝ → E, AbsolutelyContinuousOnInterval lam t₀ t₁ ∧ lam t₁ = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x_star (gradient (fun p ↦
        Dynamics.pontryaginHamiltonian g f t (x_star t) p (u_star t)) (lam t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt lam (-gradient (fun y ↦
        Dynamics.pontryaginHamiltonian g f t y (lam t) (u_star t)) (x_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ U,
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t)) := by
  obtain ⟨lam, hl_ac, hl_end, hx_d, hl_d, hl_max⟩ :=
    pontryagin_smooth_finite_horizon ht hU hg hf contDiff_const hadm hu_bdd hopt
  have hg0 : gradient (fun _ : E ↦ (0 : ℝ)) (x_star t₁) = 0 := by
    have hfd : HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (InnerProductSpace.toDual ℝ E (0 : E))
        (x_star t₁) := by rw [map_zero]; exact hasFDerivAt_const (0 : ℝ) (x_star t₁)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
  rw [hg0] at hl_end; exact ⟨lam, hl_ac, hl_end, hx_d, hl_d, hl_max⟩

end SmoothFiniteHorizon

/-! ### Scalar box-constrained Pontryagin Maximum Principle (Theorem 1) -/

section ScalarBoxPMP

/-- **Pontryagin Maximum Principle with box-constrained scalar control (Theorem 1,
`ch8.tex:502-529`).**
On a finite-dimensional real inner product space `E` with scalar control `u(t) ∈ [a, b]`
(`a ≤ b`), no separate boundedness assumption on `u_star` is required. When `a < b`, the optimal
control satisfies `ComplementaryMax` and `SignConditionsMax` with respect to `∂H/∂u` a.e. -/
theorem pontryagin_box_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → ℝ → E} {f : ℝ → E → ℝ → ℝ} {φ : E → ℝ} {a b t₀ t₁ : ℝ}
    (hab : a ≤ b) (ht : t₀ ≤ t₁) {x₀ : E} {x_star : ℝ → E} {u_star : ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × E × ℝ ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × E × ℝ ↦ f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f (Icc a b) t₀ t₁ x₀ x_star u_star)
    (hopt : ∀ (x : ℝ → E) (u : ℝ → ℝ), IsAdmissibleProcess g f (Icc a b) t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star) :
    ∃ lam : ℝ → E, AbsolutelyContinuousOnInterval lam t₀ t₁ ∧ lam t₁ = gradient φ (x_star t₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x_star (gradient (fun p ↦
        Dynamics.pontryaginHamiltonian g f t (x_star t) p (u_star t)) (lam t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt lam (-gradient (fun y ↦
        Dynamics.pontryaginHamiltonian g f t y (lam t) (u_star t)) (x_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ Icc a b,
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t)) ∧
      (a < b → ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
        let d := deriv (fun v : ℝ ↦
          Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v) (u_star t)
        ComplementaryMax a b (u_star t) d ∧ SignConditionsMax a b (u_star t) d) := by
  obtain ⟨lam, hl_ac, hl_end, hx_d, hl_d, hl_max⟩ := pontryagin_smooth_finite_horizon_of_bounded
    ht ⟨a, left_mem_Icc.mpr hab⟩ (Metric.isBounded_Icc a b) hg hf hφ hadm hopt
  refine ⟨lam, hl_ac, hl_end, hx_d, hl_d, hl_max, fun hlt ↦ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hl_max] with t ht_m hmax_t
  have hu_mem := (isAdmissibleProcess_iff.mp hadm).2.2.1 t ht_m
  have hcomp := complementaryMax_of_hasDerivAt_isMaxOn hlt hu_mem hmax_t
    (differentiableAt_H_control hg hf t (x_star t) (lam t) (u_star t)).hasDerivAt
  exact ⟨hcomp, (signConditionsMax_iff_complementaryMax hlt hu_mem).mpr hcomp⟩

/-- **Scalar-state, scalar-control specialization of Theorem 1** (`E = ℝ`, `V = ℝ`,
`ch8.tex:502-529`), written directly with scalar derivatives `deriv` and
`H(t, x, λ, u) = f(t, x, u) + λ * g(t, x, u)`. -/
theorem pontryagin_box_scalar_real {g f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {a b t₀ t₁ : ℝ}
    (hab : a ≤ b) (ht : t₀ ≤ t₁) {x₀ : ℝ} {x_star u_star : ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2))
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ)
    (hadm : IsAdmissibleProcess g f (Icc a b) t₀ t₁ x₀ x_star u_star)
    (hopt : ∀ x u : ℝ → ℝ, IsAdmissibleProcess g f (Icc a b) t₀ t₁ x₀ x u →
      Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star) :
    ∃ lam : ℝ → ℝ, AbsolutelyContinuousOnInterval lam t₀ t₁ ∧ lam t₁ = deriv φ (x_star t₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x_star (deriv (fun p : ℝ ↦
        f t (x_star t) (u_star t) + p * g t (x_star t) (u_star t)) (lam t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt lam (-deriv (fun y : ℝ ↦
        f t y (u_star t) + lam t * g t y (u_star t)) (x_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ v ∈ Icc a b,
        f t (x_star t) v + lam t * g t (x_star t) v ≤
          f t (x_star t) (u_star t) + lam t * g t (x_star t) (u_star t)) ∧
      (a < b → ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
        let d := deriv (fun v : ℝ ↦ f t (x_star t) v + lam t * g t (x_star t) v) (u_star t)
        ComplementaryMax a b (u_star t) d ∧ SignConditionsMax a b (u_star t) d) := by
  obtain ⟨lam, hl_ac, hl_end, hx_d, hl_d, hl_max, hl_box⟩ :=
    pontryagin_box_scalar hab ht hg hf hφ hadm hopt
  simp only [gradient_eq_deriv, RCLike.conj_to_real, pontryaginHamiltonian_real]
    at hl_end hx_d hl_d hl_max hl_box
  exact ⟨lam, hl_ac, hl_end, hx_d, hl_d, hl_max, hl_box⟩

end ScalarBoxPMP


end Papers.arxiv_2604_05882
