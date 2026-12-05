module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient
public import Papers.arxiv_2603_15112.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Gradient Operators and Symmetrized Itoh-Abe Construction

This module formalizes discrete gradient functions on open domains of Euclidean space from
`arXiv:2603.15112v1` (Section 3.4 and Appendix B), bridges full-space discrete gradients to
`NumericalAnalysis.IsDiscreteGradient`, and proves under standard Lean axioms that the mean-value
(MVDG), Gonzalez (GDG), and symmetrized Itoh-Abe (SIADG) operators are symmetric discrete
gradients, together with planar non-uniqueness and the practical SIADG switching tolerance.

## Main declarations

- `Papers.arxiv_2603_15112.IsDiscreteGradientOn`,
  `Papers.arxiv_2603_15112.IsSymmetricDiscreteGradientOn`,
  `Papers.arxiv_2603_15112.isDiscreteGradientOn_univ_iff_isDiscreteGradient`.
- `Papers.arxiv_2603_15112.mvdg`, `Papers.arxiv_2603_15112.isSymmetricDiscreteGradientOn_mvdg`,
  `Papers.arxiv_2603_15112.gdg`, `Papers.arxiv_2603_15112.isSymmetricDiscreteGradientOn_gdg`.
- `Papers.arxiv_2603_15112.vec2`, `Papers.arxiv_2603_15112.siadg`,
  `Papers.arxiv_2603_15112.siadgTolerance`,
  `Papers.arxiv_2603_15112.isSymmetricDiscreteGradientOn_siadg`,
  `Papers.arxiv_2603_15112.exists_nonunique_discreteGradient_dim2`.

## Source correspondence

- `shortened_sections/discrete.tex`: `\label{def:discgrad}`, non-uniqueness remark (line 185),
  symmetric discrete gradient definition (line 216).
- `shortened_appendix/Discrete_gradient_examples.tex`: `\label{app:dgs}`, MVDG, GDG, and
  `\label{eq:siadgswitch}`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_15112

open NumericalAnalysis.SummationByParts
open scoped InnerProductSpace Topology

/-! ### 1. Discrete Gradient Predicates and Bridge to Upstream API -/

/-- Continuous map `dg : P × P → ℝ^m` satisfying `⟨dg(p₁, p₂), p₂ - p₁⟩ = Δg(p₁, p₂)` and
`dg(p, p) = ∇g(p)` on `P`. -/
def IsDiscreteGradientOn {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Prop := ContinuousOn (Function.uncurry dg) (P ×ˢ P) ∧
  (∀ p₁ ∈ P, ∀ p₂ ∈ P, ⟪dg p₁ p₂, p₂ - p₁⟫_ℝ = jump g p₁ p₂) ∧ (∀ p ∈ P, dg p p = gradient g p)

/-- Characterization of `IsDiscreteGradientOn`. -/
@[simp, grind =]
theorem isDiscreteGradientOn_iff {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    IsDiscreteGradientOn P g dg ↔ ContinuousOn (Function.uncurry dg) (P ×ˢ P) ∧
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, ⟪dg p₁ p₂, p₂ - p₁⟫_ℝ = jump g p₁ p₂) ∧
      (∀ p ∈ P, dg p p = gradient g p) := by rfl

/-- Continuity on `P × P` of a discrete gradient. -/
theorem IsDiscreteGradientOn.continuousOn {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (h : IsDiscreteGradientOn P g dg) : ContinuousOn (Function.uncurry dg) (P ×ˢ P) := h.1

/-- Discrete mean-value identity `⟨dg(p₁, p₂), p₂ - p₁⟩ = Δg(p₁, p₂)` on `P`. -/
theorem IsDiscreteGradientOn.mean_value {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (h : IsDiscreteGradientOn P g dg) {p₁ p₂ : EuclideanSpace ℝ (Fin m)}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) : ⟪dg p₁ p₂, p₂ - p₁⟫_ℝ = jump g p₁ p₂ := h.2.1 p₁ hp₁ p₂ hp₂

/-- Diagonal consistency `dg(p, p) = ∇g(p)` on `P`. -/
theorem IsDiscreteGradientOn.consistent {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (h : IsDiscreteGradientOn P g dg) {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ P) :
    dg p p = gradient g p := h.2.2 p hp

/-- Restriction of a discrete gradient to a smaller domain `Q ⊆ P`. -/
theorem IsDiscreteGradientOn.mono {m : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (h : IsDiscreteGradientOn P g dg) (hQP : Q ⊆ P) : IsDiscreteGradientOn Q g dg :=
  ⟨h.1.mono (Set.prod_mono hQP hQP), fun _ h₁ _ h₂ ↦ h.2.1 _ (hQP h₁) _ (hQP h₂),
    fun _ hp ↦ h.2.2 _ (hQP hp)⟩

/-- Discrete gradient of `g` on `P` satisfying symmetry `dg(p₁, p₂) = dg(p₂, p₁)` on `P`. -/
def IsSymmetricDiscreteGradientOn {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Prop := IsDiscreteGradientOn P g dg ∧ IsSymmetricFlux P dg

/-- Characterization of `IsSymmetricDiscreteGradientOn`. -/
@[simp, grind =]
theorem isSymmetricDiscreteGradientOn_iff {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    IsSymmetricDiscreteGradientOn P g dg ↔ IsDiscreteGradientOn P g dg ∧ IsSymmetricFlux P dg := by
  rfl

/-- Coordinate representation of the Euclidean gradient in terms of `partialSpace`. -/
theorem gradient_apply_eq_partialSpace {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) : gradient g p i = partialSpace i g p := by
  rw [partialSpace_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

/-- Full-space equivalence between `IsDiscreteGradientOn Set.univ` and
`NumericalAnalysis.IsDiscreteGradient` via `EuclideanSpace.equiv (Fin m) ℝ`. -/
theorem isDiscreteGradientOn_univ_iff_isDiscreteGradient {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    IsDiscreteGradientOn Set.univ g dg ↔
      NumericalAnalysis.IsDiscreteGradient (g ∘ (EuclideanSpace.equiv (Fin m) ℝ).symm)
        (fun x x' ↦ EuclideanSpace.equiv (Fin m) ℝ
          (dg ((EuclideanSpace.equiv (Fin m) ℝ).symm x)
            ((EuclideanSpace.equiv (Fin m) ℝ).symm x'))) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have hgrad : ∀ x : Fin m → ℝ,
      e (gradient g (e.symm x)) = PaperLib.Dynamics.grad (g ∘ e.symm) x := by
    intro x; ext i
    rw [PaperLib.Dynamics.grad_apply, PaperLib.Dynamics.partialDeriv_apply]
    change gradient g (e.symm x) i = fderiv ℝ (g ∘ e.symm) x (Pi.single i 1)
    rw [gradient_apply_eq_partialSpace, partialSpace_apply]
    by_cases hdiff : DifferentiableAt ℝ g (e.symm x)
    · rw [(hdiff.hasFDerivAt.comp x e.symm.hasFDerivAt).fderiv]; rfl
    · have hnd : ¬DifferentiableAt ℝ (g ∘ e.symm) x := fun hc ↦ hdiff <| by
        have hcomp := (by simpa [e.apply_symm_apply] using hc :
          DifferentiableAt ℝ (g ∘ e.symm) (e (e.symm x))).comp (e.symm x) e.differentiableAt
        rwa [show (g ∘ e.symm) ∘ e = g from funext fun _ ↦ by simp] at hcomp
      rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnd]; simp
  have hi : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪u, v⟫_ℝ = dotProduct (e u) (e v) := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm, e]
  rw [isDiscreteGradientOn_iff, NumericalAnalysis.isDiscreteGradient_iff, Set.univ_prod_univ,
    continuousOn_univ]
  refine ⟨fun ⟨hc, hmv, hd⟩ ↦ ⟨e.continuous.comp (hc.comp (e.symm.continuous.prodMap
    e.symm.continuous)), fun x x' ↦ ?_, fun x ↦ by rw [hd _ trivial, hgrad x]⟩,
    fun ⟨hc, hmv, hd⟩ ↦ ⟨?_, fun p₁ _ p₂ _ ↦ ?_, fun p _ ↦ ?_⟩⟩
  · have h := hmv (e.symm x) trivial (e.symm x') trivial
    rwa [hi, map_sub, e.apply_symm_apply, e.apply_symm_apply, jump_apply] at h
  · rw [show Function.uncurry dg = e.symm ∘ Function.uncurry (fun x x' ↦
      e (dg (e.symm x) (e.symm x'))) ∘ Prod.map e e from funext fun ⟨_, _⟩ ↦ by
      simp [Function.uncurry]]
    exact e.symm.continuous.comp (hc.comp (e.continuous.prodMap e.continuous))
  · have h : dotProduct (e (dg (e.symm (e p₁)) (e.symm (e p₂)))) (e p₂ - e p₁) =
        g (e.symm (e p₂)) - g (e.symm (e p₁)) := hmv (e p₁) (e p₂)
    rw [e.symm_apply_apply p₁, e.symm_apply_apply p₂] at h; rwa [hi, map_sub, jump_apply]
  · have h := congrArg e.symm (hd (e p))
    rwa [← hgrad (e p), e.symm_apply_apply, e.symm_apply_apply] at h

/-! ### 2. Shared Calculus Helpers -/

private lemma continuousOn_gradient_of_contDiffOn {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hP : IsOpen P) (hg : ContDiffOn ℝ 1 g P) :
    ContinuousOn (gradient g) P :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp_continuousOn
    fun _ hp ↦ ((hg.contDiffAt (hP.mem_nhds hp)).continuousAt_fderiv one_ne_zero).continuousWithinAt

private lemma continuousOn_partialSpace_of_contDiffOn {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin m))} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hP : IsOpen P) (hg : ContDiffOn ℝ 1 g P) (i : Fin m) : ContinuousOn (partialSpace i g) P := by
  rw [show partialSpace i g = fun p ↦ gradient g p i from
    funext fun p ↦ (gradient_apply_eq_partialSpace g p i).symm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
    (continuousOn_gradient_of_contDiffOn hP hg)

private lemma continuousOn_param_integral {m : ℕ} {X F : Type*} [MetricSpace X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set X} (hQ : IsOpen Q) {P : Set (EuclideanSpace ℝ (Fin m))} (hP : IsOpen P)
    {φ : X → ℝ → EuclideanSpace ℝ (Fin m)} (hφ : Continuous (Function.uncurry φ))
    (hφ_mem : ∀ q ∈ Q, ∀ s ∈ Set.Icc (0 : ℝ) 1, φ q s ∈ P)
    {H : EuclideanSpace ℝ (Fin m) → F} (hH : ContinuousOn H P) :
    ContinuousOn (fun q ↦ ∫ s in (0 : ℝ)..1, H (φ q s)) Q := by
  intro q₀ hq₀; refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hQ q₀ hq₀
  have hcb : Metric.closedBall q₀ (r / 2) ⊆ Q :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall q₀ (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
      (hH.comp hφ.continuousOn fun x hx ↦ hφ_mem x.1 (hcb hx.1) x.2 hx.2)
  have hI : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Metric.ball_mem_nhds q₀ (half_pos hr)] with q hq
    exact ((hH.comp (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn fun s hs ↦
      hφ_mem q (hcb (Metric.ball_subset_closedBall hq)) s hs).mono hI).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [Metric.ball_mem_nhds q₀ (half_pos hr)] with q hq
    exact Filter.Eventually.of_forall fun s hs ↦
      hM (q, s) ⟨Metric.ball_subset_closedBall hq, hI hs⟩
  · exact Filter.Eventually.of_forall fun s hs ↦
      (hH.continuousAt (hP.mem_nhds (hφ_mem q₀ hq₀ s (hI hs)))).comp (f := fun q ↦ φ q s)
        (hφ.comp (continuous_id.prodMk continuous_const)).continuousAt

/-! ### 3. Mean-Value Discrete Gradient (MVDG) -/

/-- Mean-value discrete gradient (MVDG): `∫ s in 0..1, ∇g(p₁ + s • (p₂ - p₁))`. -/
def mvdg {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∫ s in (0 : ℝ)..1, gradient g (p₁ + s • (p₂ - p₁))

/-- Evaluation formula for `mvdg`. -/
@[simp, grind =]
theorem mvdg_apply {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin m)) :
    mvdg g p₁ p₂ = ∫ s in (0 : ℝ)..1, gradient g (p₁ + s • (p₂ - p₁)) := by rfl

/-- Diagonal consistency of `mvdg`: `mvdg g p p = ∇g(p)`. -/
theorem mvdg_self {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : mvdg g p p = gradient g p := by simp [mvdg_apply]

/-- Symmetry of `mvdg`: `mvdg g p₁ p₂ = mvdg g p₂ p₁`. -/
theorem mvdg_symm {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin m)) : mvdg g p₁ p₂ = mvdg g p₂ p₁ := by
  have hc := intervalIntegral.integral_comp_sub_left
    (f := fun t : ℝ ↦ gradient g (p₁ + t • (p₂ - p₁))) (a := 0) (b := 1) (1 : ℝ)
  have hpt : ∀ s : ℝ, p₁ + (1 - s) • (p₂ - p₁) = p₂ + s • (p₁ - p₂) := fun _ ↦ by module
  simp only [sub_self, sub_zero] at hc; rw [mvdg_apply, mvdg_apply, ← hc]; simp only [hpt]

/-- `mvdg g` is a symmetric two-point flux on every domain `P`. -/
theorem isSymmetricFlux_mvdg {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ) : IsSymmetricFlux P (mvdg g) :=
  fun p₁ _ p₂ _ ↦ mvdg_symm g p₁ p₂

/-- Discrete mean-value property of `mvdg` on an open convex set `P` for `g ∈ C¹(P)`. -/
theorem mvdg_inner_sub {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP_open : IsOpen P) (hP_conv : Convex ℝ P) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiffOn ℝ 1 g P) {p₁ p₂ : EuclideanSpace ℝ (Fin m)}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) : ⟪mvdg g p₁ p₂, p₂ - p₁⟫_ℝ = jump g p₁ p₂ := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, p₁ + s • (p₂ - p₁) ∈ P := fun s hs ↦ by
    rw [show p₁ + s • (p₂ - p₁) = (1 - s) • p₁ + s • p₂ by module]
    exact hP_conv hp₁ hp₂ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hcg : ContinuousOn (fun s : ℝ ↦ gradient g (p₁ + s • (p₂ - p₁))) (Set.Icc 0 1) :=
    (continuousOn_gradient_of_contDiffOn hP_open hg).comp
      (by fun_prop : Continuous fun s : ℝ ↦ p₁ + s • (p₂ - p₁)).continuousOn hseg
  have hL := (innerSL ℝ (p₂ - p₁)).intervalIntegral_comp_comm
    (hcg.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
  have hcongr : (∫ s in (0 : ℝ)..1, (innerSL ℝ (p₂ - p₁)) (gradient g (p₁ + s • (p₂ - p₁)))) =
      ∫ s in (0 : ℝ)..1, ⟪gradient g (p₁ + s • (p₂ - p₁)), p₂ - p₁⟫_ℝ :=
    intervalIntegral.integral_congr fun s _ ↦ real_inner_comm _ (p₂ - p₁)
  rw [mvdg_apply, real_inner_comm]
  change (innerSL ℝ (p₂ - p₁)) (∫ s in (0 : ℝ)..1, gradient g (p₁ + s • (p₂ - p₁))) = jump g p₁ p₂
  rw [← hL, hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ g (p₁ + t • (p₂ - p₁)))
      ⟪gradient g (p₁ + s • (p₂ - p₁)), p₂ - p₁⟫_ℝ s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hline : HasDerivAt (fun t : ℝ ↦ p₁ + t • (p₂ - p₁)) (p₂ - p₁) s := by
      simpa using ((hasDerivAt_id s).smul_const (p₂ - p₁)).const_add p₁
    have hc := ((hg.contDiffAt (hP_open.mem_nhds (hseg s hs))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt s hline
    rwa [← inner_gradient_left] at hc
  simpa [jump_apply] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcg.inner continuousOn_const).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one)

/-- Continuity of `mvdg g` on `P × P` for `g ∈ C¹(P)` on an open convex set `P`. -/
theorem continuousOn_mvdg {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP_open : IsOpen P) (hP_conv : Convex ℝ P) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiffOn ℝ 1 g P) : ContinuousOn (Function.uncurry (mvdg g)) (P ×ˢ P) :=
  continuousOn_param_integral (hP_open.prod hP_open) hP_open
    (φ := fun q s ↦ q.1 + s • (q.2 - q.1)) (by fun_prop)
    (fun q hq s hs ↦ by
      rw [show q.1 + s • (q.2 - q.1) = (1 - s) • q.1 + s • q.2 by module]
      exact hP_conv hq.1 hq.2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
    (continuousOn_gradient_of_contDiffOn hP_open hg)

/-- `mvdg g` is a symmetric discrete gradient on any open convex domain `P` where `g` is `C¹`. -/
theorem isSymmetricDiscreteGradientOn_mvdg {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP_open : IsOpen P) (hP_conv : Convex ℝ P) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiffOn ℝ 1 g P) : IsSymmetricDiscreteGradientOn P g (mvdg g) :=
  ⟨⟨continuousOn_mvdg hP_open hP_conv hg, fun _ h₁ _ h₂ ↦ mvdg_inner_sub hP_open hP_conv hg h₁ h₂,
      fun p _ ↦ mvdg_self g p⟩, isSymmetricFlux_mvdg P g⟩

/-! ### 4. Gonzalez Discrete Gradient (GDG) -/

/-- Gonzalez midpoint discrete gradient (GDG). -/
def gdg {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if p₁ = p₂ then gradient g p₁ else
    let mid := (2⁻¹ : ℝ) • (p₁ + p₂)
    gradient g mid + ((jump g p₁ p₂ - ⟪gradient g mid, p₂ - p₁⟫_ℝ) / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁)

/-- Definitional unfolding lemma for `gdg`. -/
theorem gdg_def {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin m)) :
    gdg g p₁ p₂ = if p₁ = p₂ then gradient g p₁ else let mid := (2⁻¹ : ℝ) • (p₁ + p₂)
      gradient g mid +
        ((jump g p₁ p₂ - ⟪gradient g mid, p₂ - p₁⟫_ℝ) / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁) := by rfl

/-- Diagonal consistency of `gdg`: `gdg g p p = ∇g(p)`. -/
@[simp, grind =]
theorem gdg_self {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : gdg g p p = gradient g p := by simp [gdg_def]

/-- Off-diagonal evaluation formula for `gdg`. -/
theorem gdg_of_ne {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin m)} (hne : p₁ ≠ p₂) :
    gdg g p₁ p₂ = let mid := (2⁻¹ : ℝ) • (p₁ + p₂)
      gradient g mid +
        ((jump g p₁ p₂ - ⟪gradient g mid, p₂ - p₁⟫_ℝ) / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁) := by
  simp [gdg_def, hne]

/-- Symmetry of `gdg`: `gdg g p₁ p₂ = gdg g p₂ p₁`. -/
theorem gdg_symm {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin m)) : gdg g p₁ p₂ = gdg g p₂ p₁ := by
  by_cases h : p₁ = p₂
  · subst h; rfl
  · rw [gdg_of_ne g h, gdg_of_ne g (Ne.symm h)]; dsimp only
    rw [add_comm p₂ p₁, ← neg_sub p₂ p₁, norm_neg, inner_neg_right, jump_apply, jump_apply,
      smul_neg, ← neg_smul]; congr 2; ring

/-- `gdg g` is a symmetric two-point flux on every domain `P`. -/
theorem isSymmetricFlux_gdg {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → ℝ) : IsSymmetricFlux P (gdg g) :=
  fun p₁ _ p₂ _ ↦ gdg_symm g p₁ p₂

/-- Unconditional discrete mean-value identity for `gdg`: `⟨gdg g p₁ p₂, p₂ - p₁⟩ = Δg(p₁, p₂)`. -/
theorem gdg_inner_sub {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin m)) : ⟪gdg g p₁ p₂, p₂ - p₁⟫_ℝ = jump g p₁ p₂ := by
  by_cases h : p₁ = p₂
  · subst h; simp
  · rw [gdg_of_ne g h]; dsimp only
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))))]; ring

/-- Continuity of `gdg g` on `P × P` for `g ∈ C¹(P)` on an open convex set `P`. -/
theorem continuousOn_gdg {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP_open : IsOpen P) (hP_conv : Convex ℝ P) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiffOn ℝ 1 g P) : ContinuousOn (Function.uncurry (gdg g)) (P ×ˢ P) := by
  intro ⟨p₁, p₂⟩ ⟨hp₁, hp₂⟩; refine ContinuousAt.continuousWithinAt ?_
  let midFn : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) := fun q ↦ (2⁻¹ : ℝ) • (q.1 + q.2)
  have hmid : ∀ q ∈ P ×ˢ P, midFn q ∈ P := fun q hq ↦ by
    rw [show midFn q = (2⁻¹ : ℝ) • q.1 + (2⁻¹ : ℝ) • q.2 by dsimp only [midFn]; module]
    exact hP_conv hq.1 hq.2 (by norm_num) (by norm_num) (by norm_num)
  have hgm : ContinuousAt (fun q ↦ gradient g (midFn q)) (p₁, p₂) :=
    ((continuousOn_gradient_of_contDiffOn hP_open hg).continuousAt
      (hP_open.mem_nhds (hmid (p₁, p₂) ⟨hp₁, hp₂⟩))).comp (f := midFn)
      (by fun_prop : Continuous midFn).continuousAt
  by_cases hne : p₁ ≠ p₂
  · have hev : Function.uncurry (gdg g) =ᶠ[𝓝 (p₁, p₂)] fun q ↦ gradient g (midFn q) +
        ((g q.2 - g q.1 - ⟪gradient g (midFn q), q.2 - q.1⟫_ℝ) / ‖q.2 - q.1‖ ^ 2) •
          (q.2 - q.1) := by
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne] with q hq
      simpa only [Function.uncurry, jump_apply] using gdg_of_ne g hq
    refine ContinuousAt.congr ?_ hev.symm
    have hg₁ := (hg.continuousOn.continuousAt (hP_open.mem_nhds hp₁)).comp
      (f := Prod.fst) continuous_fst.continuousAt
    have hg₂ := (hg.continuousOn.continuousAt (hP_open.mem_nhds hp₂)).comp
      (f := Prod.snd) continuous_snd.continuousAt
    have hd : ContinuousAt (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        q.2 - q.1) (p₁, p₂) := continuous_snd.continuousAt.sub continuous_fst.continuousAt
    exact hgm.add ((((hg₂.sub hg₁).sub (hgm.inner hd)).div (hd.norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))))).smul hd)
  · push Not at hne; subst p₂
    let corr : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m) := fun q ↦ if q.1 = q.2 then 0 else
      ((jump g q.1 q.2 - ⟪gradient g (midFn q), q.2 - q.1⟫_ℝ) / ‖q.2 - q.1‖ ^ 2) • (q.2 - q.1)
    rw [show Function.uncurry (gdg g) = fun q ↦ gradient g (midFn q) + corr q from funext fun q ↦ by
      by_cases hq : q.1 = q.2
      · have hmp : midFn q = q.1 := by dsimp only [midFn]; rw [← hq]; module
        simp [Function.uncurry, hq, corr, hmp]
      · simp [Function.uncurry, gdg_def, hq, corr, midFn]]
    refine hgm.add ?_
    have herr : Filter.Tendsto (fun q ↦ ‖mvdg g q.1 q.2 - gradient g (midFn q)‖)
        (𝓝 (p₁, p₁)) (𝓝 0) := by
      have ht : Filter.Tendsto (fun q ↦ ‖mvdg g q.1 q.2 - gradient g (midFn q)‖) (𝓝 (p₁, p₁))
          (𝓝 ‖mvdg g p₁ p₁ - gradient g (midFn (p₁, p₁))‖) :=
        (((continuousOn_mvdg hP_open hP_conv hg).continuousAt
          ((hP_open.prod hP_open).mem_nhds ⟨hp₁, hp₁⟩)).sub hgm).norm.tendsto
      rwa [show midFn (p₁, p₁) = p₁ by dsimp only [midFn]; module, mvdg_self, sub_self, norm_zero]
        at ht
    rw [ContinuousAt, show corr (p₁, p₁) = 0 by simp [corr]]; refine squeeze_zero_norm' ?_ herr
    filter_upwards [(hP_open.prod hP_open).mem_nhds ⟨hp₁, hp₁⟩] with q hq
    by_cases hqeq : q.1 = q.2
    · simp [corr, hqeq]
    · simp only [corr, hqeq, ↓reduceIte]
      rw [(mvdg_inner_sub hP_open hP_conv hg hq.1 hq.2).symm, ← inner_sub_left, norm_smul,
        Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖q.2 - q.1‖)]
      have hv : 0 < ‖q.2 - q.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hqeq))
      calc |⟪mvdg g q.1 q.2 - gradient g (midFn q), q.2 - q.1⟫_ℝ| / ‖q.2 - q.1‖ ^ 2 * ‖q.2 - q.1‖
          ≤ (‖mvdg g q.1 q.2 - gradient g (midFn q)‖ * ‖q.2 - q.1‖) / ‖q.2 - q.1‖ ^ 2 *
              ‖q.2 - q.1‖ := by gcongr; exact abs_real_inner_le_norm _ _
        _ = ‖mvdg g q.1 q.2 - gradient g (midFn q)‖ := by field_simp [hv.ne']

/-- `gdg g` is a symmetric discrete gradient on any open convex domain `P` where `g` is `C¹`. -/
theorem isSymmetricDiscreteGradientOn_gdg {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP_open : IsOpen P) (hP_conv : Convex ℝ P) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiffOn ℝ 1 g P) : IsSymmetricDiscreteGradientOn P g (gdg g) :=
  ⟨⟨continuousOn_gdg hP_open hP_conv hg, fun p₁ _ p₂ _ ↦ gdg_inner_sub g p₁ p₂,
      fun p _ ↦ gdg_self g p⟩, isSymmetricFlux_gdg P g⟩

/-! ### 5. Planar Vectors, Symmetrized Itoh-Abe Discrete Gradient (SIADG), and Tolerance -/

/-- Planar Euclidean vector constructor `(x, y) ↦ WithLp.toLp 2 ![x, y]`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding lemma for `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `vec2 x y`. -/
@[simp, grind =]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp, grind =]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Reconstruction identity `vec2 (p 0) (p 1) = p` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem vec2_eta (p : EuclideanSpace ℝ (Fin 2)) : vec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

/-- Symmetrized Itoh-Abe discrete gradient (SIADG) on `ℝ²`, averaging the two coordinate-increment
paths and switching to exact partial derivatives when coordinates coincide. -/
def siadg (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2
    (if p₁ 0 = p₂ 0 then (1 / 2 : ℝ) *
      (partialSpace 0 g (vec2 (p₁ 0) (p₁ 1)) + partialSpace 0 g (vec2 (p₁ 0) (p₂ 1)))
    else (1 / 2 : ℝ) * ((g (vec2 (p₂ 0) (p₁ 1)) - g (vec2 (p₁ 0) (p₁ 1))) / (p₂ 0 - p₁ 0) +
      (g (vec2 (p₂ 0) (p₂ 1)) - g (vec2 (p₁ 0) (p₂ 1))) / (p₂ 0 - p₁ 0)))
    (if p₁ 1 = p₂ 1 then (1 / 2 : ℝ) *
      (partialSpace 1 g (vec2 (p₁ 0) (p₁ 1)) + partialSpace 1 g (vec2 (p₂ 0) (p₁ 1)))
    else (1 / 2 : ℝ) * ((g (vec2 (p₁ 0) (p₂ 1)) - g (vec2 (p₁ 0) (p₁ 1))) / (p₂ 1 - p₁ 1) +
      (g (vec2 (p₂ 0) (p₂ 1)) - g (vec2 (p₂ 0) (p₁ 1))) / (p₂ 1 - p₁ 1)))

/-- First component evaluation formula for `siadg`. -/
@[simp, grind =]
theorem siadg_zero_apply (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    siadg g p₁ p₂ 0 = if p₁ 0 = p₂ 0 then (1 / 2 : ℝ) *
      (partialSpace 0 g (vec2 (p₁ 0) (p₁ 1)) + partialSpace 0 g (vec2 (p₁ 0) (p₂ 1)))
    else (1 / 2 : ℝ) * ((g (vec2 (p₂ 0) (p₁ 1)) - g (vec2 (p₁ 0) (p₁ 1))) / (p₂ 0 - p₁ 0) +
      (g (vec2 (p₂ 0) (p₂ 1)) - g (vec2 (p₁ 0) (p₂ 1))) / (p₂ 0 - p₁ 0)) := by rfl

/-- Second component evaluation formula for `siadg`. -/
@[simp, grind =]
theorem siadg_one_apply (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    siadg g p₁ p₂ 1 = if p₁ 1 = p₂ 1 then (1 / 2 : ℝ) *
      (partialSpace 1 g (vec2 (p₁ 0) (p₁ 1)) + partialSpace 1 g (vec2 (p₂ 0) (p₁ 1)))
    else (1 / 2 : ℝ) * ((g (vec2 (p₁ 0) (p₂ 1)) - g (vec2 (p₁ 0) (p₁ 1))) / (p₂ 1 - p₁ 1) +
      (g (vec2 (p₂ 0) (p₂ 1)) - g (vec2 (p₂ 0) (p₁ 1))) / (p₂ 1 - p₁ 1)) := by rfl

/-- Practical SIADG switching tolerance `10 ε + √ε max(|x₁|, |x₂|)` for machine precision `ε`. -/
def siadgTolerance (ε x₁ x₂ : ℝ) : ℝ := 10 * ε + Real.sqrt ε * max |x₁| |x₂|

/-- Evaluation formula for `siadgTolerance`. -/
@[simp, grind =]
theorem siadgTolerance_apply (ε x₁ x₂ : ℝ) :
    siadgTolerance ε x₁ x₂ = 10 * ε + Real.sqrt ε * max |x₁| |x₂| := by rfl

/-- Symmetry of `siadgTolerance` in its two coordinate arguments. -/
theorem siadgTolerance_comm (ε x₁ x₂ : ℝ) : siadgTolerance ε x₁ x₂ = siadgTolerance ε x₂ x₁ := by
  simp [siadgTolerance_apply, max_comm]

/-- Positivity of `siadgTolerance` for positive machine precision `ε > 0`. -/
theorem siadgTolerance_pos {ε : ℝ} (hε : 0 < ε) (x₁ x₂ : ℝ) : 0 < siadgTolerance ε x₁ x₂ := by
  rw [siadgTolerance_apply]
  have := mul_nonneg (Real.sqrt_nonneg ε) (le_trans (abs_nonneg x₁) (le_max_left _ |x₂|)); linarith

/-- Symmetry of `siadg`: `siadg g p₁ p₂ = siadg g p₂ p₁`. -/
theorem siadg_symm (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : siadg g p₁ p₂ = siadg g p₂ p₁ := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, siadg_zero_apply]; by_cases h : p₁ 0 = p₂ 0
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, Ne.symm h, ↓reduceIte]
      field_simp [sub_ne_zero.mpr (Ne.symm h), sub_ne_zero.mpr h]; ring
  · simp only [Fin.mk_one, siadg_one_apply]; by_cases h : p₁ 1 = p₂ 1
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, Ne.symm h, ↓reduceIte]
      field_simp [sub_ne_zero.mpr (Ne.symm h), sub_ne_zero.mpr h]; ring

/-- `siadg g` is a symmetric two-point flux on every domain `P`. -/
theorem isSymmetricFlux_siadg (P : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : IsSymmetricFlux P (siadg g) :=
  fun p₁ _ p₂ _ ↦ siadg_symm g p₁ p₂

/-- Diagonal consistency of `siadg`: `siadg g p p = ∇g(p)`. -/
@[simp, grind =]
theorem siadg_self (g : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    siadg g p p = gradient g p := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, siadg_zero_apply, siadg_one_apply, ↓reduceIte, vec2_eta,
      gradient_apply_eq_partialSpace] <;> ring

/-- Unconditional discrete mean-value identity `⟨siadg g p₁ p₂, p₂ - p₁⟩ = Δg(p₁, p₂)` for
`siadg`. -/
theorem siadg_inner_sub (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : ⟪siadg g p₁ p₂, p₂ - p₁⟫_ℝ = jump g p₁ p₂ := by
  have hi : ⟪siadg g p₁ p₂, p₂ - p₁⟫_ℝ =
      siadg g p₁ p₂ 0 * (p₂ 0 - p₁ 0) + siadg g p₁ p₂ 1 * (p₂ 1 - p₁ 1) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have h0 : siadg g p₁ p₂ 0 * (p₂ 0 - p₁ 0) = (1 / 2 : ℝ) *
      ((g (vec2 (p₂ 0) (p₁ 1)) - g (vec2 (p₁ 0) (p₁ 1))) +
        (g (vec2 (p₂ 0) (p₂ 1)) - g (vec2 (p₁ 0) (p₂ 1)))) := by
    rw [siadg_zero_apply]; by_cases h : p₁ 0 = p₂ 0
    · simp [h]
    · simp only [h, ↓reduceIte]; field_simp [sub_ne_zero.mpr (Ne.symm h)]
  have h1 : siadg g p₁ p₂ 1 * (p₂ 1 - p₁ 1) = (1 / 2 : ℝ) *
      ((g (vec2 (p₁ 0) (p₂ 1)) - g (vec2 (p₁ 0) (p₁ 1))) +
        (g (vec2 (p₂ 0) (p₂ 1)) - g (vec2 (p₂ 0) (p₁ 1)))) := by
    rw [siadg_one_apply]; by_cases h : p₁ 1 = p₂ 1
    · simp [h]
    · simp only [h, ↓reduceIte]; field_simp [sub_ne_zero.mpr (Ne.symm h)]
  rw [hi, h0, h1, show jump g p₁ p₂ = g (vec2 (p₂ 0) (p₂ 1)) - g (vec2 (p₁ 0) (p₁ 1)) by
    rw [jump_apply, vec2_eta, vec2_eta]]; ring

private lemma isOpen_rect {I₀ I₁ : Set ℝ} (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₀ ∧ p 1 ∈ I₁} :=
  (hI₀.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (hI₁.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private lemma axis_diff_eq_integral {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsOpen P)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiffOn ℝ 1 g P) (i : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, p + (s * δ) • EuclideanSpace.single i 1 ∈ P) :
    (if δ = 0 then partialSpace i g p else (g (p + δ • EuclideanSpace.single i 1) - g p) / δ) =
      ∫ s in (0 : ℝ)..1, partialSpace i g (p + (s * δ) • EuclideanSpace.single i 1) := by
  by_cases hδ : δ = 0
  · subst hδ; simp
  · simp only [hδ, ↓reduceIte]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun t : ℝ ↦ g (p + (t * δ) • EuclideanSpace.single i 1))
        (partialSpace i g (p + (s * δ) • EuclideanSpace.single i 1) * δ) s := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hline : HasDerivAt (fun t : ℝ ↦ p + (t * δ) • EuclideanSpace.single i 1)
          (δ • EuclideanSpace.single i 1) s := by
        simpa using (((hasDerivAt_id s).mul_const δ).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add p
      have hc := ((hg.contDiffAt (hP.mem_nhds (hseg s hs))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s hline
      rwa [map_smul, smul_eq_mul, ← partialSpace_apply, mul_comm] at hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((((continuousOn_partialSpace_of_contDiffOn hP hg i).comp
        (by fun_prop : Continuous fun s : ℝ ↦ p + (s * δ) • EuclideanSpace.single i 1).continuousOn
        hseg).mul continuousOn_const).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) zero_le_one)
    rw [intervalIntegral.integral_mul_const] at hftc
    simp only [one_mul, zero_mul, zero_smul, add_zero] at hftc
    rw [← hftc, mul_div_cancel_right₀ _ hδ]

private lemma mem_convex_seg {I : Set ℝ} (hI : Convex ℝ I) {a b s : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Set.Icc (0 : ℝ) 1) : a + s * (b - a) ∈ I := by
  rw [show a + s * (b - a) = (1 - s) • a + s • b by simp [smul_eq_mul]; ring]
  exact hI ha hb (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

/-- Integral representation of the first component of `siadg` on an open convex rectangle. -/
theorem siadg_zero_eq_integral {I₀ I₁ : Set ℝ}
    (hI₀_open : IsOpen I₀) (hI₀_conv : Convex ℝ I₀) (hI₁_open : IsOpen I₁)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiffOn ℝ 1 g {p | p 0 ∈ I₀ ∧ p 1 ∈ I₁})
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₀ ∧ p 1 ∈ I₁})
    (hp₂ : p₂ ∈ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₀ ∧ p 1 ∈ I₁}) :
    siadg g p₁ p₂ 0 = (1 / 2 : ℝ) *
      ((∫ s in (0 : ℝ)..1, partialSpace 0 g (vec2 (p₁ 0 + s * (p₂ 0 - p₁ 0)) (p₁ 1))) +
        (∫ s in (0 : ℝ)..1, partialSpace 0 g (vec2 (p₁ 0 + s * (p₂ 0 - p₁ 0)) (p₂ 1)))) := by
  have hstep : ∀ y ∈ I₁, (if p₁ 0 = p₂ 0 then partialSpace 0 g (vec2 (p₁ 0) y)
      else (g (vec2 (p₂ 0) y) - g (vec2 (p₁ 0) y)) / (p₂ 0 - p₁ 0)) =
      ∫ s in (0 : ℝ)..1, partialSpace 0 g (vec2 (p₁ 0 + s * (p₂ 0 - p₁ 0)) y) := fun y hy ↦ by
    have hv : ∀ t : ℝ, vec2 (p₁ 0) y + (t * (p₂ 0 - p₁ 0)) • EuclideanSpace.single (0 : Fin 2) 1 =
        vec2 (p₁ 0 + t * (p₂ 0 - p₁ 0)) y := fun _ ↦ by ext i; fin_cases i <;> simp
    have h1 := axis_diff_eq_integral (isOpen_rect hI₀_open hI₁_open) hg 0
      (vec2 (p₁ 0) y) (p₂ 0 - p₁ 0) fun s hs ↦ by
        rw [hv s]; exact ⟨by simpa using mem_convex_seg hI₀_conv hp₁.1 hp₂.1 hs, by simpa using hy⟩
    simp only [hv, show vec2 (p₁ 0) y + (p₂ 0 - p₁ 0) • EuclideanSpace.single (0 : Fin 2) 1 =
      vec2 (p₂ 0) y by simpa using hv 1, sub_eq_zero, eq_comm (a := p₂ 0)] at h1; exact h1
  rw [siadg_zero_apply, ← hstep (p₁ 1) hp₁.2, ← hstep (p₂ 1) hp₂.2]; split_ifs <;> rfl

/-- Integral representation of the second component of `siadg` on an open convex rectangle. -/
theorem siadg_one_eq_integral {I₀ I₁ : Set ℝ}
    (hI₀_open : IsOpen I₀) (hI₁_open : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiffOn ℝ 1 g {p | p 0 ∈ I₀ ∧ p 1 ∈ I₁})
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₀ ∧ p 1 ∈ I₁})
    (hp₂ : p₂ ∈ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₀ ∧ p 1 ∈ I₁}) :
    siadg g p₁ p₂ 1 = (1 / 2 : ℝ) *
      ((∫ s in (0 : ℝ)..1, partialSpace 1 g (vec2 (p₁ 0) (p₁ 1 + s * (p₂ 1 - p₁ 1)))) +
        (∫ s in (0 : ℝ)..1, partialSpace 1 g (vec2 (p₂ 0) (p₁ 1 + s * (p₂ 1 - p₁ 1))))) := by
  have hstep : ∀ x ∈ I₀, (if p₁ 1 = p₂ 1 then partialSpace 1 g (vec2 x (p₁ 1))
      else (g (vec2 x (p₂ 1)) - g (vec2 x (p₁ 1))) / (p₂ 1 - p₁ 1)) =
      ∫ s in (0 : ℝ)..1, partialSpace 1 g (vec2 x (p₁ 1 + s * (p₂ 1 - p₁ 1))) := fun x hx ↦ by
    have hv : ∀ t : ℝ, vec2 x (p₁ 1) + (t * (p₂ 1 - p₁ 1)) • EuclideanSpace.single (1 : Fin 2) 1 =
        vec2 x (p₁ 1 + t * (p₂ 1 - p₁ 1)) := fun _ ↦ by ext i; fin_cases i <;> simp
    have h1 := axis_diff_eq_integral (isOpen_rect hI₀_open hI₁_open) hg 1
      (vec2 x (p₁ 1)) (p₂ 1 - p₁ 1) fun s hs ↦ by
        rw [hv s]; exact ⟨by simpa using hx, by simpa using mem_convex_seg hI₁_conv hp₁.2 hp₂.2 hs⟩
    simp only [hv, show vec2 x (p₁ 1) + (p₂ 1 - p₁ 1) • EuclideanSpace.single (1 : Fin 2) 1 =
      vec2 x (p₂ 1) by simpa using hv 1, sub_eq_zero, eq_comm (a := p₂ 1)] at h1; exact h1
  rw [siadg_one_apply, ← hstep (p₁ 0) hp₁.1, ← hstep (p₂ 0) hp₂.1]; split_ifs <;> rfl

private lemma continuous_vec2 {X : Type*} [TopologicalSpace X] {f₁ f₂ : X → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) : Continuous (fun x ↦ vec2 (f₁ x) (f₂ x)) := by
  rw [show (fun x ↦ vec2 (f₁ x) (f₂ x)) = fun x ↦ f₁ x • EuclideanSpace.single (0 : Fin 2) 1 +
    f₂ x • EuclideanSpace.single (1 : Fin 2) 1 by ext x i; fin_cases i <;> simp]
  fun_prop

/-- Continuity of `siadg g` on `P × P` for `g ∈ C¹(P)` on an open convex rectangle `P = I₀ × I₁`. -/
theorem continuousOn_siadg {I₀ I₁ : Set ℝ}
    (hI₀_open : IsOpen I₀) (hI₀_conv : Convex ℝ I₀)
    (hI₁_open : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiffOn ℝ 1 g {p | p 0 ∈ I₀ ∧ p 1 ∈ I₁}) :
    ContinuousOn (Function.uncurry (siadg g))
      ({p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₀ ∧ p 1 ∈ I₁} ×ˢ
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₀ ∧ p 1 ∈ I₁}) := by
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ I₀ ∧ p 1 ∈ I₁}
  have hP := isOpen_rect hI₀_open hI₁_open
  have hseg0 : ContinuousOn (fun x : (ℝ × ℝ) × ℝ ↦ ∫ s in (0 : ℝ)..1,
      partialSpace 0 g (vec2 (x.1.1 + s * (x.1.2 - x.1.1)) x.2)) ((I₀ ×ˢ I₀) ×ˢ I₁) :=
    continuousOn_param_integral ((hI₀_open.prod hI₀_open).prod hI₁_open) hP
      (φ := fun x s ↦ vec2 (x.1.1 + s * (x.1.2 - x.1.1)) x.2)
      (continuous_vec2 (by fun_prop) (by fun_prop))
      (fun _ hx _ hs ↦ ⟨by simpa using mem_convex_seg hI₀_conv hx.1.1 hx.1.2 hs,
        by simpa using hx.2⟩) (continuousOn_partialSpace_of_contDiffOn hP hg 0)
  have hseg1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) ↦ ∫ s in (0 : ℝ)..1,
      partialSpace 1 g (vec2 x.1 (x.2.1 + s * (x.2.2 - x.2.1)))) (I₀ ×ˢ (I₁ ×ˢ I₁)) :=
    continuousOn_param_integral (hI₀_open.prod (hI₁_open.prod hI₁_open)) hP
      (φ := fun x s ↦ vec2 x.1 (x.2.1 + s * (x.2.2 - x.2.1)))
      (continuous_vec2 (by fun_prop) (by fun_prop))
      (fun _ hx _ hs ↦ ⟨by simpa using hx.1,
        by simpa using mem_convex_seg hI₁_conv hx.2.1 hx.2.2 hs⟩)
      (continuousOn_partialSpace_of_contDiffOn hP hg 1)
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hc0 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      siadg g q.1 q.2 0) (P ×ˢ P) := ContinuousOn.congr (continuousOn_const.mul
    ((hseg0.comp ((((hp0.comp continuous_fst).prodMk (hp0.comp continuous_snd)).prodMk
        (hp1.comp continuous_fst)).continuousOn (s := P ×ˢ P))
        fun _ hq ↦ ⟨⟨hq.1.1, hq.2.1⟩, hq.1.2⟩).add
      (hseg0.comp ((((hp0.comp continuous_fst).prodMk (hp0.comp continuous_snd)).prodMk
        (hp1.comp continuous_snd)).continuousOn (s := P ×ˢ P))
        fun _ hq ↦ ⟨⟨hq.1.1, hq.2.1⟩, hq.2.2⟩)))
    fun _ hq ↦ siadg_zero_eq_integral hI₀_open hI₀_conv hI₁_open hg hq.1 hq.2
  have hc1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      siadg g q.1 q.2 1) (P ×ˢ P) := ContinuousOn.congr (continuousOn_const.mul
    ((hseg1.comp (((hp0.comp continuous_fst).prodMk
        ((hp1.comp continuous_fst).prodMk (hp1.comp continuous_snd))).continuousOn (s := P ×ˢ P))
        fun _ hq ↦ ⟨hq.1.1, hq.1.2, hq.2.2⟩).add
      (hseg1.comp (((hp0.comp continuous_snd).prodMk
        ((hp1.comp continuous_fst).prodMk (hp1.comp continuous_snd))).continuousOn (s := P ×ˢ P))
        fun _ hq ↦ ⟨hq.2.1, hq.1.2, hq.2.2⟩)))
    fun _ hq ↦ siadg_one_eq_integral hI₀_open hI₁_open hI₁_conv hg hq.1 hq.2
  rw [show Function.uncurry (siadg g) =
      fun q ↦ Function.uncurry vec2 (siadg g q.1 q.2 0, siadg g q.1 q.2 1) from
    funext fun ⟨p₁, p₂⟩ ↦ (vec2_eta (siadg g p₁ p₂)).symm]
  exact (continuous_vec2 continuous_fst continuous_snd).comp_continuousOn (hc0.prodMk hc1)

/-- `siadg g` is a symmetric discrete gradient on any open convex rectangle
`P = {p | p 0 ∈ I₀ ∧ p 1 ∈ I₁}` where `g` is `C¹`. -/
theorem isSymmetricDiscreteGradientOn_siadg {I₀ I₁ : Set ℝ}
    (hI₀_open : IsOpen I₀) (hI₀_conv : Convex ℝ I₀)
    (hI₁_open : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiffOn ℝ 1 g {p | p 0 ∈ I₀ ∧ p 1 ∈ I₁}) :
    IsSymmetricDiscreteGradientOn {p | p 0 ∈ I₀ ∧ p 1 ∈ I₁} g (siadg g) :=
  ⟨⟨continuousOn_siadg hI₀_open hI₀_conv hI₁_open hI₁_conv hg,
      fun p₁ _ p₂ _ ↦ siadg_inner_sub g p₁ p₂, fun p _ ↦ siadg_self g p⟩,
    isSymmetricFlux_siadg _ g⟩

/-! ### 6. Non-Uniqueness of Discrete Gradients in Dimension Two -/

/-- Discrete gradient operators are not unique in dimension two: for `g(x, y) = x² y`, both
`mvdg g` and `siadg g` are symmetric discrete gradients on `ℝ²`, yet `mvdg g ≠ siadg g`. -/
theorem exists_nonunique_discreteGradient_dim2 :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ⊤ g ∧
      IsSymmetricDiscreteGradientOn Set.univ g (mvdg g) ∧
      IsSymmetricDiscreteGradientOn Set.univ g (siadg g) ∧ mvdg g ≠ siadg g := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2 * p 1
  have hg : ContDiff ℝ ⊤ g := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).mul
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hg1 : ContDiffOn ℝ 1 g Set.univ := (hg.of_le le_top).contDiffOn
  have hsiadg_ok : IsSymmetricDiscreteGradientOn Set.univ g (siadg g) := by
    have huniv : ({p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.univ ∧ p 1 ∈ Set.univ}) = Set.univ :=
      by ext p; simp
    rw [← huniv] at hg1 ⊢
    exact isSymmetricDiscreteGradientOn_siadg isOpen_univ convex_univ isOpen_univ convex_univ hg1
  refine ⟨g, hg, isSymmetricDiscreteGradientOn_mvdg isOpen_univ convex_univ hg1, hsiadg_ok,
    fun heq ↦ ?_⟩
  have hcoord : mvdg g (vec2 0 0) (vec2 1 1) 1 = siadg g (vec2 0 0) (vec2 1 1) 1 := by rw [heq]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vec2 0 0 + s • (vec2 1 1 - vec2 0 0)
  have hpartial : ∀ s : ℝ, partialSpace 1 g (γ s) = s ^ 2 := fun s ↦ by
    have hpt : γ s = vec2 s s := by ext i; fin_cases i <;> simp [γ]
    have hf : HasFDerivAt g
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (vec2 s s)) ^ 2 •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (vec2 s s)) •
            (2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (vec2 s s)) ^ (2 - 1)) •
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (vec2 s s) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).pow 2).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    rw [hpt, partialSpace_apply, hf.fderiv]; simp
  have hmvdg_val : mvdg g (vec2 0 0) (vec2 1 1) 1 = (1 / 3 : ℝ) := by
    have hcont : Continuous (fun s : ℝ ↦ gradient g (γ s)) :=
      continuousOn_univ.mp <| (continuousOn_gradient_of_contDiffOn isOpen_univ hg1).comp
        (by fun_prop : Continuous γ).continuousOn (fun _ _ ↦ Set.mem_univ _)
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    have hcongr : (∫ s in (0 : ℝ)..1,
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (gradient g (γ s))) =
        ∫ s in (0 : ℝ)..1, s ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦
        (gradient_apply_eq_partialSpace g (γ s) 1).trans (hpartial s)
    change (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (mvdg g (vec2 0 0) (vec2 1 1)) = (1 / 3 : ℝ)
    rw [mvdg_apply, ← hL, hcongr, integral_pow]; norm_num
  rw [hmvdg_val, show siadg g (vec2 0 0) (vec2 1 1) 1 = (1 / 2 : ℝ) by simp [g, siadg_one_apply]]
    at hcoord
  norm_num at hcoord

end Papers.arxiv_2603_15112
