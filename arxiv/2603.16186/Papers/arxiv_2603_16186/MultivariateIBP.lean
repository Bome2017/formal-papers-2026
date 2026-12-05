module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Qing He, Wei Cai, "Weak Adversarial
   Neural Pushforward Method for the McKean-Vlasov / Mean-Field Fokker-Planck Equation",
   arXiv:2603.16186, https://arxiv.org/abs/2603.16186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariable Integration by Parts and Gaussian Expectation Identities

This module develops global first-order and second-order integration by parts formulas on
`EuclideanSpace ℝ (Fin n)`, interval integration by parts for time-dependent weak formulations,
and closed-form trigonometric and second-moment expectation identities under isotropic multivariate
Gaussian measures under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_16186.integral_mul_coordDeriv_eq_neg`: global first-order integration by
  parts along a coordinate direction on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2603_16186.integral_mul_sum_coordDeriv_eq_neg`: global divergence integration by
  parts on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2603_16186.integral_mul_sum_secondCoordDeriv_eq`: global second-order Laplacian
  integration by parts on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2603_16186.intervalIntegral_mul_deriv_eq_deriv_mul`: interval integration by
  parts on `Set.uIcc a b`.
* `Papers.arxiv_2603_16186.integral_sin_inner_add_multivariateGaussian`: closed-form Gaussian
  expectation of `sin (⟪w, x⟫_ℝ + b)`.
* `Papers.arxiv_2603_16186.integral_cos_inner_add_multivariateGaussian`: closed-form Gaussian
  expectation of `cos (⟪w, x⟫_ℝ + b)`.
* `Papers.arxiv_2603_16186.integral_inner_mul_cos_inner_add_multivariateGaussian`: closed-form
  Gaussian expectation of `⟪u, x⟫_ℝ * cos (⟪w, x⟫_ℝ + b)`.
* `Papers.arxiv_2603_16186.integral_inner_multivariateGaussian`: Gaussian expectation of the
  linear inner product `⟪u, x⟫_ℝ`.
* `Papers.arxiv_2603_16186.integral_norm_sq_centered_multivariateGaussian`: second moment
  `∫ x, ‖x‖ ^ 2 ∂N(0, v • I) = n * v` of a centered isotropic multivariate Gaussian.

## Source correspondence

* Section 3.2 & Section 4.1 of He and Cai (`arXiv:2603.16186`): spatial integration by parts
  for the weak formulation of the McKean-Vlasov / mean-field Fokker-Planck equation, and
  temporal integration by parts over `[0, T]`.
* Section 3.1, Section 4.5, and Section 5.1 of He and Cai (`arXiv:2603.16186`): closed-form
  expectations of plane-wave test functions and quadratic forms under isotropic multivariate
  Gaussian measures.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2603_16186

/-! ### Global Multivariable Integration by Parts on `EuclideanSpace ℝ (Fin n)` -/

/-- Global first-order integration by parts along coordinate `i` on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_mul_coordDeriv_eq_neg {n : ℕ} (i : Fin n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hg : ∀ x, DifferentiableAt ℝ g x)
    (hfg' : Integrable (fun x => f x * fderiv ℝ g x (EuclideanSpace.single i 1)))
    (hf'g : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) * g x))
    (hfg : Integrable (fun x => f x * g x)) :
    ∫ x, f x * fderiv ℝ g x (EuclideanSpace.single i 1) =
      - ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * g x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e₁ : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
    let e₂ : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    let e : ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) := e₂.trans e₁
    have he₁ : MeasurePreserving e₁ volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
    have he₂ : MeasurePreserving e₂ volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    have he : MeasurePreserving e volume volume := he₁.comp he₂
    have he_apply : ∀ (t : ℝ) (y : Fin m → ℝ),
        e (t, y) = e (0, y) + t • EuclideanSpace.single i (1 : ℝ) := by
      intro t y
      ext k
      revert k
      rw [i.forall_iff_succAbove]
      exact ⟨by simp [e, e₁, e₂], fun j => by simp [e, e₁, e₂, Fin.succAbove_ne]⟩
    have he_deriv : ∀ (y : Fin m → ℝ) (t : ℝ),
        HasDerivAt (fun s => e (s, y)) (EuclideanSpace.single i (1 : ℝ)) t := by
      intro y t
      have h0 : HasDerivAt (fun s : ℝ => e (0, y) + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) t := by
        simpa using
          ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (e (0, y))
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => he_apply s y)
    have hderiv_f : ∀ (y : Fin m → ℝ) (t : ℝ),
        HasDerivAt (fun s => f (e (s, y)))
          (fderiv ℝ f (e (t, y)) (EuclideanSpace.single i 1)) t :=
      fun y t => (hf (e (t, y))).hasFDerivAt.comp_hasDerivAt t (he_deriv y t)
    have hderiv_g : ∀ (y : Fin m → ℝ) (t : ℝ),
        HasDerivAt (fun s => g (e (s, y)))
          (fderiv ℝ g (e (t, y)) (EuclideanSpace.single i 1)) t :=
      fun y t => (hg (e (t, y))).hasFDerivAt.comp_hasDerivAt t (he_deriv y t)
    have hΦ : Integrable
        (fun p : ℝ × (Fin m → ℝ) =>
          f (e p) * fderiv ℝ g (e p) (EuclideanSpace.single i 1)) volume :=
      (he.integrable_comp_emb e.measurableEmbedding).2 hfg'
    have hΨ : Integrable
        (fun p : ℝ × (Fin m → ℝ) =>
          fderiv ℝ f (e p) (EuclideanSpace.single i 1) * g (e p)) volume :=
      (he.integrable_comp_emb e.measurableEmbedding).2 hf'g
    have hProd : Integrable (fun p : ℝ × (Fin m → ℝ) => f (e p) * g (e p)) volume :=
      (he.integrable_comp_emb e.measurableEmbedding).2 hfg
    rw [Measure.volume_eq_prod] at hΦ hΨ hProd
    have hae : ∀ᵐ y : Fin m → ℝ,
        Integrable (fun t => f (e (t, y)) * fderiv ℝ g (e (t, y)) (EuclideanSpace.single i 1)) ∧
        Integrable (fun t => fderiv ℝ f (e (t, y)) (EuclideanSpace.single i 1) * g (e (t, y))) ∧
        Integrable (fun t => f (e (t, y)) * g (e (t, y))) :=
      hΦ.prod_left_ae.and (hΨ.prod_left_ae.and hProd.prod_left_ae)
    have hfiber : ∀ᵐ y : Fin m → ℝ,
        ∫ t, f (e (t, y)) * fderiv ℝ g (e (t, y)) (EuclideanSpace.single i 1) =
          - ∫ t, fderiv ℝ f (e (t, y)) (EuclideanSpace.single i 1) * g (e (t, y)) := by
      filter_upwards [hae] with y ⟨hy1, hy2, hy3⟩
      exact integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun t _ => hderiv_f y t) (fun t _ => hderiv_g y t) hy1 hy2 hy3
    calc
      ∫ x, f x * fderiv ℝ g x (EuclideanSpace.single i 1)
        = ∫ p : ℝ × (Fin m → ℝ),
            f (e p) * fderiv ℝ g (e p) (EuclideanSpace.single i 1) :=
          (he.integral_comp' _).symm
      _ = ∫ y : Fin m → ℝ,
            ∫ t : ℝ, f (e (t, y)) * fderiv ℝ g (e (t, y)) (EuclideanSpace.single i 1) := by
          rw [Measure.volume_eq_prod]
          exact integral_prod_symm _ hΦ
      _ = ∫ y : Fin m → ℝ,
            - ∫ t : ℝ, fderiv ℝ f (e (t, y)) (EuclideanSpace.single i 1) * g (e (t, y)) :=
          integral_congr_ae hfiber
      _ = - ∫ y : Fin m → ℝ,
            ∫ t : ℝ, fderiv ℝ f (e (t, y)) (EuclideanSpace.single i 1) * g (e (t, y)) :=
          integral_neg _
      _ = - ∫ p : ℝ × (Fin m → ℝ),
            fderiv ℝ f (e p) (EuclideanSpace.single i 1) * g (e p) := by
          rw [Measure.volume_eq_prod, ← integral_prod_symm _ hΨ]
      _ = - ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * g x := by
          congr 1
          exact he.integral_comp' (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) * g x)

/-- Global divergence integration by parts on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_mul_sum_coordDeriv_eq_neg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hJ : ∀ x, DifferentiableAt ℝ J x)
    (hfJ' : ∀ i, Integrable
      (fun x => f x * ⟪fderiv ℝ J x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ))
    (hf'J : ∀ i, Integrable
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) * ⟪J x, EuclideanSpace.single i 1⟫_ℝ))
    (hfJ : ∀ i, Integrable (fun x => f x * ⟪J x, EuclideanSpace.single i 1⟫_ℝ)) :
    ∫ x, f x * ∑ i : Fin n, ⟪fderiv ℝ J x (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ =
      - ∫ x, ∑ i : Fin n, fderiv ℝ f x (EuclideanSpace.single i 1) *
        ⟪J x, EuclideanSpace.single i 1⟫_ℝ := by
  have hi : ∀ i : Fin n,
      ∫ x, f x * ⟪fderiv ℝ J x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ =
        - ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * ⟪J x, EuclideanSpace.single i 1⟫_ℝ := by
    intro i
    let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ e_i
    have hJi : ∀ x, HasFDerivAt (fun y => ⟪J y, e_i⟫_ℝ) (L.comp (fderiv ℝ J x)) x := by
      intro x
      have hcomp := L.hasFDerivAt.comp x (hJ x).hasFDerivAt
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp [L, real_inner_comm]
    have hderiv_Ji : ∀ x, fderiv ℝ (fun y => ⟪J y, e_i⟫_ℝ) x e_i =
        ⟪fderiv ℝ J x e_i, e_i⟫_ℝ := by
      intro x
      rw [(hJi x).fderiv]
      simp [L, real_inner_comm]
    have hibp := integral_mul_coordDeriv_eq_neg i hf (fun x => (hJi x).differentiableAt)
      (by simpa [e_i, hderiv_Ji] using hfJ' i) (hf'J i) (hfJ i)
    simpa [e_i, hderiv_Ji] using hibp
  calc
    ∫ x, f x * ∑ i : Fin n, ⟪fderiv ℝ J x (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ
      = ∫ x, ∑ i : Fin n, f x * ⟪fderiv ℝ J x (EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫_ℝ := by
        simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin n, ∫ x, f x * ⟪fderiv ℝ J x (EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫_ℝ :=
        integral_finsetSum Finset.univ fun i _ => hfJ' i
    _ = ∑ i : Fin n,
          (- ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * ⟪J x, EuclideanSpace.single i 1⟫_ℝ) :=
        Finset.sum_congr rfl fun i _ => hi i
    _ = - ∑ i : Fin n,
          ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * ⟪J x, EuclideanSpace.single i 1⟫_ℝ := by
        rw [Finset.sum_neg_distrib]
    _ = - ∫ x, ∑ i : Fin n,
          fderiv ℝ f x (EuclideanSpace.single i 1) * ⟪J x, EuclideanSpace.single i 1⟫_ℝ := by
        rw [← integral_finsetSum Finset.univ fun i _ => hf'J i]

private lemma differentiableAt_fderiv_apply_of_contDiff_two {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (v x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y => fderiv ℝ u y v) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) le_rfl
  exact (h1.clm_apply contDiff_const).differentiable one_ne_zero x

/-- Global second-order Laplacian integration by parts on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_mul_sum_secondCoordDeriv_eq {n : ℕ}
    {f ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hρ : ContDiff ℝ 2 ρ)
    (hf'ρ' : ∀ i, Integrable
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ ρ x (EuclideanSpace.single i 1)))
    (hfρ' : ∀ i, Integrable (fun x => f x * fderiv ℝ ρ x (EuclideanSpace.single i 1)))
    (hρf' : ∀ i, Integrable (fun x => ρ x * fderiv ℝ f x (EuclideanSpace.single i 1)))
    (hfρ'' : ∀ i, Integrable
      (fun x => f x *
        fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)))
    (hρf'' : ∀ i, Integrable
      (fun x => ρ x *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1))) :
    ∫ x, f x * ∑ i : Fin n,
        fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      ∫ x, ρ x * ∑ i : Fin n,
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := hf.differentiable (by norm_num)
  have hρ_diff : ∀ x, DifferentiableAt ℝ ρ x := hρ.differentiable (by norm_num)
  have hi : ∀ i : Fin n,
      ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) =
        ∫ x, ρ x * fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
    intro i
    let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have h1 := integral_mul_coordDeriv_eq_neg i hf_diff
      (differentiableAt_fderiv_apply_of_contDiff_two hρ e_i)
      (hfρ'' i) (hf'ρ' i) (hfρ' i)
    have h2 := integral_mul_coordDeriv_eq_neg i hρ_diff
      (differentiableAt_fderiv_apply_of_contDiff_two hf e_i)
      (hρf'' i)
      (by simpa only [mul_comm] using hf'ρ' i)
      (hρf' i)
    rw [h1, h2]
    congr 2
    ext x
    ring
  calc
    ∫ x, f x * ∑ i : Fin n,
        fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
      = ∫ x, ∑ i : Fin n, f x *
          fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin n, ∫ x, f x *
          fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) :=
        integral_finsetSum Finset.univ fun i _ => hfρ'' i
    _ = ∑ i : Fin n, ∫ x, ρ x *
          fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) :=
        Finset.sum_congr rfl fun i _ => hi i
    _ = ∫ x, ∑ i : Fin n, ρ x *
          fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) :=
        (integral_finsetSum Finset.univ fun i _ => hρf'' i).symm
    _ = ∫ x, ρ x * ∑ i : Fin n,
          fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) := by
        simp_rw [← Finset.mul_sum]

/-! ### Interval Integration by Parts -/

/-- Interval integration by parts on `Set.uIcc a b`. -/
theorem intervalIntegral_mul_deriv_eq_deriv_mul
    {ψ ρ ψ' ρ' : ℝ → ℝ} {a b : ℝ}
    (hψ : ∀ t ∈ Set.uIcc a b, HasDerivAt ψ (ψ' t) t)
    (hρ : ∀ t ∈ Set.uIcc a b, HasDerivAt ρ (ρ' t) t)
    (hψ' : IntervalIntegrable ψ' volume a b)
    (hρ' : IntervalIntegrable ρ' volume a b) :
    ∫ t in a..b, ψ t * ρ' t = ψ b * ρ b - ψ a * ρ a - ∫ t in a..b, ψ' t * ρ t :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ hρ hψ' hρ'

/-! ### Closed-Form Isotropic Multivariate Gaussian Expectation Identities -/

private lemma posSemidef_coe_smul_one (n : ℕ) (v : ℝ≥0) :
    ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul v.coe_nonneg

private lemma dotProduct_coe_smul_one_mulVec {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) (v : ℝ≥0) :
    (w : Fin n → ℝ) ⬝ᵥ Matrix.mulVec ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (w : Fin n → ℝ) =
      (v : ℝ) * ‖w‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma integral_cexp_inner_add_multivariateGaussian {n : ℕ}
    (m w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (v : ℝ≥0) :
    ∫ x, Complex.exp (((⟪w, x⟫_ℝ + b : ℝ) : ℂ) * Complex.I)
        ∂(multivariateGaussian m ((v : ℝ) • 1)) =
      Complex.exp (((⟪w, m⟫_ℝ + b : ℝ) : ℂ) * Complex.I) *
        ↑(Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2)) := by
  have hcf := charFun_multivariateGaussian (μ := m) (posSemidef_coe_smul_one n v) w
  rw [charFun_apply, dotProduct_coe_smul_one_mulVec] at hcf
  have hexpr : (fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (((⟪w, x⟫_ℝ + b : ℝ) : ℂ) * Complex.I)) =
      fun x => Complex.exp ((b : ℂ) * Complex.I) *
        Complex.exp (((⟪x, w⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    ext x
    rw [real_inner_comm w x, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
  have halg : (b : ℂ) * Complex.I + (↑⟪w, m⟫_ℝ * Complex.I - ↑((v : ℝ) * ‖w‖ ^ 2) / 2) =
      (((⟪w, m⟫_ℝ + b : ℝ) : ℂ) * Complex.I) + ↑(-(1 / 2 : ℝ) * v * ‖w‖ ^ 2) := by
    push_cast
    ring
  rw [hexpr, integral_const_mul, hcf, ← Complex.exp_add, halg, Complex.exp_add,
    ← Complex.ofReal_exp]

private lemma integrable_cexp_inner_add_multivariateGaussian {n : ℕ}
    (m w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (v : ℝ≥0) :
    Integrable (fun x => Complex.exp (((⟪w, x⟫_ℝ + b : ℝ) : ℂ) * Complex.I))
      (multivariateGaussian m ((v : ℝ) • 1)) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- Closed-form expectation of `cos (⟪w, x⟫_ℝ + b)` under `N(m, v • I)`. -/
theorem integral_cos_inner_add_multivariateGaussian {n : ℕ}
    (m w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (v : ℝ≥0) :
    ∫ x, Real.cos (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1)) =
      Real.cos (⟪w, m⟫_ℝ + b) * Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2) := by
  have hre := congrArg RCLike.re (integral_cexp_inner_add_multivariateGaussian m w b v)
  rw [← integral_re (integrable_cexp_inner_add_multivariateGaussian m w b v)] at hre
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact hre

/-- Closed-form expectation of `sin (⟪w, x⟫_ℝ + b)` under `N(m, v • I)`. -/
theorem integral_sin_inner_add_multivariateGaussian {n : ℕ}
    (m w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (v : ℝ≥0) :
    ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1)) =
      Real.sin (⟪w, m⟫_ℝ + b) * Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2) := by
  have him := congrArg RCLike.im (integral_cexp_inner_add_multivariateGaussian m w b v)
  rw [← integral_im (integrable_cexp_inner_add_multivariateGaussian m w b v)] at him
  simp only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
  exact him

private lemma multivariateGaussian_coe_smul_one_eq_map {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) (v : ℝ≥0) :
    multivariateGaussian m ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map
        (fun z => m + √(v : ℝ) • WithLp.toLp 2 z) := by
  have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one m (√(v : ℝ))
  simp only [multivariateGaussian_zero_one, smul_zero, add_zero, Real.sq_sqrt v.coe_nonneg] at h1
  rw [← h1, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma integral_sub_coord_mul_cos_inner_add_multivariateGaussian {n : ℕ}
    (i : Fin n) (m w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (v : ℝ≥0) :
    ∫ x, (x i - m i) * Real.cos (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1)) =
      -(v : ℝ) * w i * Real.sin (⟪w, m⟫_ℝ + b) * Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    let γ : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let γ' : Measure (Fin k → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let e₂ : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm
    have he₂ : MeasurePreserving e₂ ((gaussianReal 0 1).prod γ') γ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) i).symm
    let s : ℝ := √(v : ℝ)
    let Φ : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) :=
      fun p => m + s • WithLp.toLp 2 (e₂ p)
    have hΦ_coord : ∀ t z', (Φ (t, z')) i - m i = s * t := by
      intro t z'
      simp [Φ, e₂]
    let a : (Fin k → ℝ) → ℝ :=
      fun z' => ⟪w, m⟫_ℝ + b + s * ∑ j : Fin k, w (i.succAbove j) * z' j
    have hΦ_inner : ∀ t z', ⟪w, Φ (t, z')⟫_ℝ + b = a z' + (s * w i) * t := by
      intro t z'
      have hdot : ⟪w, WithLp.toLp 2 (e₂ (t, z'))⟫_ℝ =
          w i * t + ∑ j : Fin k, w (i.succAbove j) * z' j := by
        rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ i]
        simp [e₂, mul_comm]
      rw [inner_add_right, real_inner_smul_right, hdot]
      simp only [a]
      ring
    have hint_prod : Integrable
        (fun p : ℝ × (Fin k → ℝ) =>
          ((Φ p) i - m i) * Real.cos (⟪w, Φ p⟫_ℝ + b))
        ((gaussianReal 0 1).prod γ') := by
      have habs : Integrable (fun p : ℝ × (Fin k → ℝ) => s * |p.1|)
          ((gaussianReal 0 1).prod γ') :=
        ((measurePreserving_fst (μ := gaussianReal 0 1) (ν := γ')).integrable_comp
          (by fun_prop)).2 (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
          |>.const_mul s
      refine habs.mono' (by fun_prop) (Filter.Eventually.of_forall fun ⟨t, z'⟩ => ?_)
      rw [hΦ_coord t z', Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa [s] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    have hint_sin : Integrable
        (fun p : ℝ × (Fin k → ℝ) => Real.sin (⟪w, Φ p⟫_ℝ + b))
        ((gaussianReal 0 1).prod γ') := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun p => ?_)
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _
    have hsin_eq : ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1)) =
        ∫ z' : Fin k → ℝ, ∫ t : ℝ, Real.sin (a z' + (s * w i) * t) ∂(gaussianReal 0 1) ∂γ' := by
      calc
        ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1))
          = ∫ z : Fin (k + 1) → ℝ, Real.sin (⟪w, m + s • WithLp.toLp 2 z⟫_ℝ + b) ∂γ := by
            rw [multivariateGaussian_coe_smul_one_eq_map m v,
              integral_map (by fun_prop) (by fun_prop)]
        _ = ∫ p : ℝ × (Fin k → ℝ), Real.sin (⟪w, Φ p⟫_ℝ + b) ∂((gaussianReal 0 1).prod γ') :=
            (he₂.integral_comp' _).symm
        _ = ∫ z' : Fin k → ℝ, ∫ t : ℝ, Real.sin (⟪w, Φ (t, z')⟫_ℝ + b) ∂(gaussianReal 0 1) ∂γ' :=
            integral_prod_symm _ hint_sin
        _ = ∫ z' : Fin k → ℝ, ∫ t : ℝ, Real.sin (a z' + (s * w i) * t) ∂(gaussianReal 0 1) ∂γ' := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
            refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            dsimp only
            rw [hΦ_inner t z']
    calc
      ∫ x, (x i - m i) * Real.cos (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1))
        = ∫ z : Fin (k + 1) → ℝ,
            ((m + s • WithLp.toLp 2 z) i - m i) *
              Real.cos (⟪w, m + s • WithLp.toLp 2 z⟫_ℝ + b) ∂γ := by
          rw [multivariateGaussian_coe_smul_one_eq_map m v,
            integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ p : ℝ × (Fin k → ℝ),
            ((Φ p) i - m i) * Real.cos (⟪w, Φ p⟫_ℝ + b)
            ∂((gaussianReal 0 1).prod γ') :=
          (he₂.integral_comp' _).symm
      _ = ∫ z' : Fin k → ℝ,
            ∫ t : ℝ, ((Φ (t, z')) i - m i) * Real.cos (⟪w, Φ (t, z')⟫_ℝ + b)
            ∂(gaussianReal 0 1) ∂γ' :=
          integral_prod_symm _ hint_prod
      _ = ∫ z' : Fin k → ℝ,
            (-(v : ℝ) * w i) * ∫ t : ℝ, Real.sin (a z' + (s * w i) * t)
            ∂(gaussianReal 0 1) ∂γ' := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
          have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal
            (f := Real.cos) (A := 1) (B := 1) Real.contDiff_cos
            Real.abs_cos_le_one (fun x => by simpa using Real.abs_sin_le_one x)
            (a z') (s * w i)
          simp only [Real.deriv_cos, integral_neg] at hibp
          calc
            ∫ t : ℝ, ((Φ (t, z')) i - m i) * Real.cos (⟪w, Φ (t, z')⟫_ℝ + b)
                ∂(gaussianReal 0 1)
              = s * ∫ t : ℝ, t * Real.cos (a z' + (s * w i) * t) ∂(gaussianReal 0 1) := by
                rw [← integral_const_mul]
                refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
                dsimp only
                rw [hΦ_coord t z', hΦ_inner t z']
                ring
            _ = s * ((s * w i) * -∫ t : ℝ, Real.sin (a z' + (s * w i) * t)
                ∂(gaussianReal 0 1)) := by rw [hibp]
            _ = (-(v : ℝ) * w i) * ∫ t : ℝ, Real.sin (a z' + (s * w i) * t)
                ∂(gaussianReal 0 1) := by
                have hss : s * s = (v : ℝ) := Real.mul_self_sqrt v.coe_nonneg
                calc
                  s * ((s * w i) * -∫ t : ℝ, Real.sin (a z' + (s * w i) * t)
                      ∂(gaussianReal 0 1))
                    = -((s * s) * w i) * ∫ t : ℝ, Real.sin (a z' + (s * w i) * t)
                        ∂(gaussianReal 0 1) := by ring
                  _ = (-(v : ℝ) * w i) * ∫ t : ℝ, Real.sin (a z' + (s * w i) * t)
                        ∂(gaussianReal 0 1) := by rw [hss]; ring
      _ = (-(v : ℝ) * w i) *
            ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1)) := by
          rw [integral_const_mul, ← hsin_eq]
      _ = -(v : ℝ) * w i * Real.sin (⟪w, m⟫_ℝ + b) * Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2) := by
          rw [integral_sin_inner_add_multivariateGaussian]
          ring

/-- Closed-form expectation of `⟪u, x⟫_ℝ * cos (⟪w, x⟫_ℝ + b)` under `N(m, v • I)`. -/
theorem integral_inner_mul_cos_inner_add_multivariateGaussian {n : ℕ}
    (m u w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (v : ℝ≥0) :
    ∫ x, ⟪u, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) ∂(multivariateGaussian m ((v : ℝ) • 1)) =
      (⟪u, m⟫_ℝ * Real.cos (⟪w, m⟫_ℝ + b) -
        (v : ℝ) * ⟪u, w⟫_ℝ * Real.sin (⟪w, m⟫_ℝ + b)) *
        Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2) := by
  set μ := multivariateGaussian m ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hint_coord : ∀ i : Fin n,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        u i * ((x i - m i) * Real.cos (⟪w, x⟫_ℝ + b))) μ := by
    intro i
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin n) => |x i - m i|) μ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id).sub
        (integrable_const (m i))).abs
    refine (hi.const_mul |u i|).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _)
  have hint_const : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪u, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b)) μ := by
    refine (integrable_const |⟪u, m⟫_ℝ|).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hdecomp : (fun x : EuclideanSpace ℝ (Fin n) => ⟪u, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b)) =
      fun x => (∑ i : Fin n, u i * ((x i - m i) * Real.cos (⟪w, x⟫_ℝ + b))) +
        ⟪u, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) := by
    ext x
    have hlin : ⟪u, x⟫_ℝ = (∑ i : Fin n, u i * (x i - m i)) + ⟪u, m⟫_ℝ := by
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        mul_comm _ (u.ofLp _), mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hlin, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsub := fun i : Fin n =>
    integral_sub_coord_mul_cos_inner_add_multivariateGaussian i m w b v
  have hcos := integral_cos_inner_add_multivariateGaussian m w b v
  calc
    ∫ x, ⟪u, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) ∂μ
      = ∫ x, (∑ i : Fin n, u i * ((x i - m i) * Real.cos (⟪w, x⟫_ℝ + b))) +
          ⟪u, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) ∂μ := by rw [hdecomp]
    _ = (∫ x, ∑ i : Fin n, u i * ((x i - m i) * Real.cos (⟪w, x⟫_ℝ + b)) ∂μ) +
          ∫ x, ⟪u, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) ∂μ :=
        integral_add (integrable_finsetSum Finset.univ fun i _ => hint_coord i) hint_const
    _ = (∑ i : Fin n, u i *
          ∫ x, (x i - m i) * Real.cos (⟪w, x⟫_ℝ + b) ∂μ) +
          ⟪u, m⟫_ℝ * ∫ x, Real.cos (⟪w, x⟫_ℝ + b) ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ => hint_coord i, integral_const_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => integral_const_mul (u i) _
    _ = (∑ i : Fin n, u i *
          (-(v : ℝ) * w i * Real.sin (⟪w, m⟫_ℝ + b) * Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2))) +
          ⟪u, m⟫_ℝ * (Real.cos (⟪w, m⟫_ℝ + b) * Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2)) := by
        dsimp only [μ]
        simp_rw [hsub, hcos]
    _ = (⟪u, m⟫_ℝ * Real.cos (⟪w, m⟫_ℝ + b) -
          (v : ℝ) * ⟪u, w⟫_ℝ * Real.sin (⟪w, m⟫_ℝ + b)) *
          Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2) := by
        have hsum : (∑ i : Fin n, u i *
            (-(v : ℝ) * w i * Real.sin (⟪w, m⟫_ℝ + b) *
              Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2))) =
            ⟪u, w⟫_ℝ * (-(v : ℝ) * Real.sin (⟪w, m⟫_ℝ + b) *
              Real.exp (-(1 / 2 : ℝ) * v * ‖w‖ ^ 2)) := by
          have huw : ⟪u, w⟫_ℝ = ∑ i : Fin n, u i * w i := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
          rw [huw, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsum]
        ring

/-- Gaussian expectation of the linear inner product `⟪u, x⟫_ℝ` under `N(m, v • I)`. -/
theorem integral_inner_multivariateGaussian {n : ℕ}
    (m u : EuclideanSpace ℝ (Fin n)) (v : ℝ≥0) :
    ∫ x, ⟪u, x⟫_ℝ ∂(multivariateGaussian m ((v : ℝ) • 1)) = ⟪u, m⟫_ℝ := by
  have h := (innerSL ℝ u).integral_comp_id_comm
    (IsGaussian.integrable_id
      (μ := multivariateGaussian m ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))))
  simpa [integral_id_multivariateGaussian] using h

/-- Second moment `∫ x, ‖x‖ ^ 2 ∂N(0, v • I) = n * v` of a centered isotropic Gaussian. -/
theorem integral_norm_sq_centered_multivariateGaussian (n : ℕ) (v : ℝ≥0) :
    ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((v : ℝ) • 1)) =
      (n : ℝ) * (v : ℝ) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    μ IsGaussian.memLp_two_id 0
  have hcov : TauCeti.covMatrix μ = (v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_coe_smul_one n v)
  simp only [μ, sub_zero, integral_id_multivariateGaussian, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at h
  rw [h, hcov, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

end Papers.arxiv_2603_16186
