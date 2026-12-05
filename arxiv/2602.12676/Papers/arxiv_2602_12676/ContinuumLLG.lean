module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_12676.EuclideanCross

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuum Landau--Lifshitz--Gilbert Equations and Harmonic-Map Equivalence

In Lean with standard Lean axioms, this module formalizes the continuum Landau--Lifshitz--Gilbert
(LLG) equations, pointwise magnetization norm conservation, and the equivalence with the
harmonic-map heat-flow formulation from Sections 2--4 of Changjian Xie, *"Semi-implicit Structure
Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.12676v1`,
`draft1_simulation_v1.tex`).

## Main declarations

* `Papers.arxiv_2602_12676.IsContinuousLLGSolution`,
  `Papers.arxiv_2602_12676.inner_deriv_self_eq_zero_of_isContinuousLLGSolution`,
  `Papers.arxiv_2602_12676.norm_eq_of_isContinuousLLGSolution`,
  `Papers.arxiv_2602_12676.inner_deriv_hEff_of_isContinuousLLGSolution`: general LLG equation
  with effective field $h_{\mathrm{eff}}$, orthogonality, norm conservation, and damping power.
* `Papers.arxiv_2602_12676.IsSimplifiedLLGSolution`,
  `Papers.arxiv_2602_12676.IsUndampedLLGSolution`,
  `Papers.arxiv_2602_12676.IsForcedLLGSolution`,
  `Papers.arxiv_2602_12676.norm_eq_of_isSimplifiedLLGSolution`,
  `Papers.arxiv_2602_12676.norm_eq_of_isUndampedLLGSolution`: exchange-only LLG, undamped
  ($\alpha = 0$) specialization, and forced LLG predicate.
* `Papers.arxiv_2602_12676.gradNormSq`,
  `Papers.arxiv_2602_12676.IsHarmonicMapLLGSolution`,
  `Papers.arxiv_2602_12676.inner_self_laplacian_eq_neg_gradNormSq`,
  `Papers.arxiv_2602_12676.isSimplifiedLLGSolution_iff_isHarmonicMapLLGSolution`: pointwise
  identity $\langle u, \Delta u \rangle = -|\nabla u|^2$ and harmonic-map heat-flow equivalence.

## Source correspondence

* General LLG equation `\label{c1-large}` (`draft1_simulation_v1.tex`, Section 2, lines 140--143):
  `Papers.arxiv_2602_12676.IsContinuousLLGSolution`.
* Simplified exchange LLG `\label{eq-5}` and harmonic-map equivalence `\label{eq-model}`
  (Section 2, lines 162--170): `Papers.arxiv_2602_12676.IsSimplifiedLLGSolution`,
  `Papers.arxiv_2602_12676.IsHarmonicMapLLGSolution`,
  `Papers.arxiv_2602_12676.isSimplifiedLLGSolution_iff_isHarmonicMapLLGSolution`.
* Undamped LLG `\label{eq-alpha-0}` (Section 3, lines 176--179) and forced LLG (Section 4,
  line 341): `Papers.arxiv_2602_12676.IsUndampedLLGSolution`,
  `Papers.arxiv_2602_12676.IsForcedLLGSolution`.
-/

public section

open Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2602_12676

section GeneralLLG

/-- General continuum Landau--Lifshitz--Gilbert equation $\partial_t m = -m \times h_{\mathrm{eff}}
- \alpha \, m \times (m \times h_{\mathrm{eff}})$ over spatial domain type `E`. -/
def IsContinuousLLGSolution {E : Type*} (m hEff : ℝ → E → EuclideanSpace ℝ (Fin 3))
    (α : ℝ) : Prop :=
  ∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
    deriv (fun s ↦ m s x) t =
      -euclidCross (m t x) (hEff t x) -
        α • euclidCross (m t x) (euclidCross (m t x) (hEff t x))

/-- Definitional unfolding of `IsContinuousLLGSolution`. -/
theorem isContinuousLLGSolution_def {E : Type*} (m hEff : ℝ → E → EuclideanSpace ℝ (Fin 3))
    (α : ℝ) :
    IsContinuousLLGSolution m hEff α =
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t =
          -euclidCross (m t x) (hEff t x) -
            α • euclidCross (m t x) (euclidCross (m t x) (hEff t x))) := by rfl

/-- Characterization of `IsContinuousLLGSolution`. -/
@[simp, grind =]
theorem isContinuousLLGSolution_iff {E : Type*} (m hEff : ℝ → E → EuclideanSpace ℝ (Fin 3))
    (α : ℝ) :
    IsContinuousLLGSolution m hEff α ↔
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t =
          -euclidCross (m t x) (hEff t x) -
            α • euclidCross (m t x) (euclidCross (m t x) (hEff t x))) := by rfl

/-- Pointwise orthogonality $\langle \partial_t m(t, x), m(t, x) \rangle = 0$ along any solution
of the general continuum LLG equation. -/
theorem inner_deriv_self_eq_zero_of_isContinuousLLGSolution {E : Type*}
    {m hEff : ℝ → E → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hm : IsContinuousLLGSolution m hEff α) (t : ℝ) (x : E) :
    ⟪deriv (fun s ↦ m s x) t, m t x⟫_ℝ = 0 := by
  rw [(hm t x).2, inner_sub_left, inner_neg_left, real_inner_smul_left,
    inner_self_euclidCross_left, inner_self_euclidCross_left]
  ring

/-- Pointwise Euclidean norm conservation $\|m(t, x)\|_2 = \|m(s, x)\|_2$ along any solution of
the general continuum LLG equation. -/
theorem norm_eq_of_isContinuousLLGSolution {E : Type*}
    {m hEff : ℝ → E → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hm : IsContinuousLLGSolution m hEff α) (t s : ℝ) (x : E) :
    ‖m t x‖ = ‖m s x‖ := by
  have hconst : (fun u ↦ ‖m u x‖ ^ 2) t = (fun u ↦ ‖m u x‖ ^ 2) s := by
    refine is_const_of_deriv_eq_zero (fun u ↦ (hm u x).1.norm_sq ℝ) (fun u ↦ ?_) t s
    have hd : HasDerivAt (fun r ↦ ‖m r x‖ ^ 2)
        (⟪m u x, deriv (fun r ↦ m r x) u⟫_ℝ + ⟪deriv (fun r ↦ m r x) u, m u x⟫_ℝ) u := by
      simpa only [real_inner_self_eq_norm_sq] using
        (hm u x).1.hasDerivAt.inner ℝ (hm u x).1.hasDerivAt
    rw [hd.deriv, real_inner_comm (deriv (fun r ↦ m r x) u),
      inner_deriv_self_eq_zero_of_isContinuousLLGSolution hm]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

/-- Damping inner-product identity $\langle \partial_t m, h_{\mathrm{eff}} \rangle =
\alpha \|m \times h_{\mathrm{eff}}\|^2$ along any general continuum LLG solution. -/
theorem inner_deriv_hEff_of_isContinuousLLGSolution {E : Type*}
    {m hEff : ℝ → E → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hm : IsContinuousLLGSolution m hEff α) (t : ℝ) (x : E) :
    ⟪deriv (fun s ↦ m s x) t, hEff t x⟫_ℝ = α * ‖euclidCross (m t x) (hEff t x)‖ ^ 2 := by
  rw [(hm t x).2, inner_sub_left, inner_neg_left, real_inner_smul_left,
    inner_self_euclidCross_right, inner_euclidCross_euclidCross_right]
  ring

end GeneralLLG

section ExchangeAndHarmonicLLG

/-- Simplified exchange-only continuum LLG equation $\partial_t m = -m \times \Delta m -
\alpha \, m \times (m \times \Delta m)$ on $\mathbb{R}^d$. -/
def IsSimplifiedLLGSolution {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) : Prop :=
  IsContinuousLLGSolution m (fun t x ↦ Laplacian.laplacian (m t) x) α

/-- Definitional unfolding of `IsSimplifiedLLGSolution`. -/
theorem isSimplifiedLLGSolution_def {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    IsSimplifiedLLGSolution m α =
      IsContinuousLLGSolution m (fun t x ↦ Laplacian.laplacian (m t) x) α := by rfl

/-- Characterization of `IsSimplifiedLLGSolution`. -/
@[simp, grind =]
theorem isSimplifiedLLGSolution_iff {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    IsSimplifiedLLGSolution m α ↔
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t =
          -euclidCross (m t x) (Laplacian.laplacian (m t) x) -
            α • euclidCross (m t x) (euclidCross (m t x) (Laplacian.laplacian (m t) x))) := by rfl

/-- Continuous undamped exchange LLG equation $\partial_t m = -m \times \Delta m$ ($\alpha = 0$). -/
def IsUndampedLLGSolution {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsSimplifiedLLGSolution m 0

/-- Definitional unfolding of `IsUndampedLLGSolution`. -/
theorem isUndampedLLGSolution_def {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    IsUndampedLLGSolution m = IsSimplifiedLLGSolution m 0 := by rfl

/-- Characterization of `IsUndampedLLGSolution`. -/
@[simp, grind =]
theorem isUndampedLLGSolution_iff {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    IsUndampedLLGSolution m ↔
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t = -euclidCross (m t x) (Laplacian.laplacian (m t) x)) := by
  simp [IsUndampedLLGSolution]

/-- Forced continuum exchange LLG equation $\partial_t m = -m \times \Delta m -
\alpha \, m \times (m \times \Delta m) + f$. -/
def IsForcedLLGSolution {d : ℕ}
    (m f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) : Prop :=
  ∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
    deriv (fun s ↦ m s x) t =
      -euclidCross (m t x) (Laplacian.laplacian (m t) x) -
        α • euclidCross (m t x) (euclidCross (m t x) (Laplacian.laplacian (m t) x)) + f t x

/-- Definitional unfolding of `IsForcedLLGSolution`. -/
theorem isForcedLLGSolution_def {d : ℕ}
    (m f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    IsForcedLLGSolution m f α =
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t =
          -euclidCross (m t x) (Laplacian.laplacian (m t) x) -
            α • euclidCross (m t x) (euclidCross (m t x) (Laplacian.laplacian (m t) x)) +
              f t x) := by rfl

/-- Characterization of `IsForcedLLGSolution`. -/
@[simp, grind =]
theorem isForcedLLGSolution_iff {d : ℕ}
    (m f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    IsForcedLLGSolution m f α ↔
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t =
          -euclidCross (m t x) (Laplacian.laplacian (m t) x) -
            α • euclidCross (m t x) (euclidCross (m t x) (Laplacian.laplacian (m t) x)) +
              f t x) := by rfl

/-- Zero-forcing specialization of `IsForcedLLGSolution` recovers `IsSimplifiedLLGSolution`. -/
theorem isForcedLLGSolution_zero_iff {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    IsForcedLLGSolution m 0 α ↔ IsSimplifiedLLGSolution m α := by simp

/-- Pointwise norm conservation along solutions of the simplified exchange LLG equation. -/
theorem norm_eq_of_isSimplifiedLLGSolution {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hm : IsSimplifiedLLGSolution m α) (t s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖m t x‖ = ‖m s x‖ :=
  norm_eq_of_isContinuousLLGSolution hm t s x

/-- Pointwise norm conservation along solutions of the undamped exchange LLG equation. -/
theorem norm_eq_of_isUndampedLLGSolution {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : IsUndampedLLGSolution m) (t s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖m t x‖ = ‖m s x‖ :=
  norm_eq_of_isContinuousLLGSolution hm t s x

/-- Pointwise squared Frobenius norm $|\nabla u(x)|^2 = \sum_{r=0}^{d-1} \|\partial_r u(x)\|_2^2$
of the spatial Jacobian of $u : \mathbb{R}^d \to \mathbb{R}^3$. -/
noncomputable def gradNormSq {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ r : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single r 1)‖ ^ 2

/-- Definitional unfolding of `gradNormSq`. -/
theorem gradNormSq_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradNormSq u x = ∑ r : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single r 1)‖ ^ 2 := by rfl

/-- Harmonic-map heat-flow formulation $\partial_t m = \alpha \Delta m - m \times \Delta m +
\alpha |\nabla m|^2 m$ of the exchange LLG equation. -/
def IsHarmonicMapLLGSolution {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) : Prop :=
  ∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
    deriv (fun s ↦ m s x) t =
      α • Laplacian.laplacian (m t) x - euclidCross (m t x) (Laplacian.laplacian (m t) x) +
        (α * gradNormSq (m t) x) • m t x

/-- Definitional unfolding of `IsHarmonicMapLLGSolution`. -/
theorem isHarmonicMapLLGSolution_def {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    IsHarmonicMapLLGSolution m α =
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t =
          α • Laplacian.laplacian (m t) x - euclidCross (m t x) (Laplacian.laplacian (m t) x) +
            (α * gradNormSq (m t) x) • m t x) := by rfl

/-- Characterization of `IsHarmonicMapLLGSolution`. -/
@[simp, grind =]
theorem isHarmonicMapLLGSolution_iff {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    IsHarmonicMapLLGSolution m α ↔
      (∀ t x, DifferentiableAt ℝ (fun s ↦ m s x) t ∧
        deriv (fun s ↦ m s x) t =
          α • Laplacian.laplacian (m t) x - euclidCross (m t x) (Laplacian.laplacian (m t) x) +
            (α * gradNormSq (m t) x) • m t x) := by rfl

private lemma laplacian_eq_sum_single_aux {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian u x =
      ∑ r : Fin d,
        iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single r 1] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [EuclideanSpace.basisFun_apply]

private lemma inner_self_iteratedFDeriv_two_eq_neg_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hnorm : ∀ᶠ y in nhds x, ‖u y‖ = 1) (e : E) :
    ⟪u x, iteratedFDeriv ℝ 2 u x ![e, e]⟫_ℝ = -‖fderiv ℝ u x e‖ ^ 2 := by
  have hu1 : ∀ᶠ y in nhds x, ContDiffAt ℝ 1 u y :=
    (hu.of_le (by norm_num)).eventually (by simp)
  have hzero : (fun y ↦ ⟪u y, fderiv ℝ u y e⟫_ℝ) =ᶠ[𝓝 x] 0 := by
    have hnorm_sq : (fun y ↦ ⟪u y, u y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hnorm] with y hy
      rw [real_inner_self_eq_norm_sq, hy, one_pow]
    filter_upwards [hu1, hnorm_sq.eventuallyEq_nhds.mono fun _ hz ↦ hz.fderiv_eq (𝕜 := ℝ)] with
      y hy1 hy0
    have hdy : DifferentiableAt ℝ u y := hy1.differentiableAt one_ne_zero
    have hcalc : fderiv ℝ (fun z ↦ ⟪u z, u z⟫_ℝ) y e = 2 * ⟪u y, fderiv ℝ u y e⟫_ℝ := by
      rw [fderiv_inner_apply ℝ hdy hdy e, real_inner_comm (fderiv ℝ u y e)]
      ring
    have h0' : fderiv ℝ (fun z ↦ ⟪u z, u z⟫_ℝ) y e = 0 := by
      rw [hy0]; simp
    change ⟪u y, fderiv ℝ u y e⟫_ℝ = 0
    linarith
  have hderiv_ev : HasFDerivAt (fun y ↦ fderiv ℝ u y e)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) e).comp
        (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) e).hasFDerivAt.comp x
      (hu.fderiv_right_succ.differentiableAt one_ne_zero).hasFDerivAt
  have hzero_deriv : fderiv ℝ (fun y ↦ ⟪u y, fderiv ℝ u y e⟫_ℝ) x e = 0 := by
    rw [hzero.fderiv_eq (𝕜 := ℝ)]; simp
  rw [fderiv_inner_apply ℝ (hu.differentiableAt two_ne_zero) hderiv_ev.differentiableAt e,
    hderiv_ev.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    real_inner_self_eq_norm_sq] at hzero_deriv
  have h2 : fderiv ℝ (fderiv ℝ u) x e e = iteratedFDeriv ℝ 2 u x ![e, e] := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [h2] at hzero_deriv
  linarith

/-- Pointwise identity $\langle u(x), \Delta u(x) \rangle = -|\nabla u(x)|^2$ for any unit-norm
$C^2$ vector field $u : \mathbb{R}^d \to S^2 \subset \mathbb{R}^3$. -/
theorem inner_self_laplacian_eq_neg_gradNormSq {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hnorm : ∀ᶠ y in nhds x, ‖u y‖ = 1) :
    ⟪u x, Laplacian.laplacian u x⟫_ℝ = -gradNormSq u x := by
  rw [laplacian_eq_sum_single_aux, inner_sum, gradNormSq_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦
    inner_self_iteratedFDeriv_two_eq_neg_norm_sq hu hnorm (EuclideanSpace.single r 1)

/-- Equivalence between the simplified exchange LLG equation `\label{eq-5}` and the harmonic-map
heat-flow formulation `\label{eq-model}` for spatially $C^2$ unit-sphere fields. -/
theorem isSimplifiedLLGSolution_iff_isHarmonicMapLLGSolution {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hm_smooth : ∀ t, ContDiff ℝ 2 (m t)) (hm_norm : ∀ t x, ‖m t x‖ = 1) :
    IsSimplifiedLLGSolution m α ↔ IsHarmonicMapLLGSolution m α := by
  refine forall₂_congr fun t x ↦ and_congr_right fun _ ↦ ?_
  have hself : ⟪m t x, m t x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hm_norm t x, one_pow]
  have hlap : ⟪m t x, Laplacian.laplacian (m t) x⟫_ℝ = -gradNormSq (m t) x :=
    inner_self_laplacian_eq_neg_gradNormSq (hm_smooth t).contDiffAt
      (Filter.Eventually.of_forall (hm_norm t))
  rw [euclidCross_euclidCross, hself, hlap]
  constructor <;> intro h <;> rw [h] <;> module

end ExchangeAndHarmonicLLG

end Papers.arxiv_2602_12676
