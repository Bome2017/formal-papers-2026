module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Reich, "A McKean-Pontrygin
   maximum principle for entropic-regularized optimal transport", arXiv:2603.30019,
   https://arxiv.org/abs/2603.30019v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30019.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational Derivations and Energy Conservation for the McKean--Pontryagin Formulation

This module formalizes the variational derivations, Euler--Lagrange equations, boundary
conditions, divergence integration-by-parts identities, and conservation of the Hamiltonian and
energy functional in Section 2 of Sebastian Reich, *"A McKean--Pontrygin maximum principle for
entropic-regularized optimal transport"* (`arXiv:2603.30019`, lines 90--173).

## Main declarations

- `actionFunctional_eq_hamiltonian`: action--Hamiltonian representation (equation (9)).
- `hasDerivAt_hamiltonian_P`, `hamiltonian_stationary_P_iff`: directional derivative and
  stationarity of `hamiltonian` with respect to `P`, yielding `Xdot = U + β(X)` (equation (10a)).
- `hasDerivAt_hamiltonian_beta`, `hamiltonian_stationary_beta_iff`: directional derivative and
  stationarity with respect to `β`, yielding `P = ∇_x ψ(X)` (equation (11a)).
- `hasDerivAt_hamiltonian_U`, `hamiltonian_stationary_U_iff`: directional derivative and
  stationarity with respect to `U`, yielding `P = R⁻¹ U` and `U = R P` (equation (11c)).
- `hasDerivAt_hamiltonian_X`, `eulerLagrange_P_of_action_stationary`,
  `naturalBC_of_action_stationary`: directional derivative with respect to `X`, Euler--Lagrange
  equation `-Pdot = ∇_x (Σ : D_x² ψ(X)) - D_x² ψ(X) β(X)` (equation (10b)), and natural boundary
  conditions `P_0 = ∇_x ψ_0(X_0)` and `P_T = ∇_x ψ_T(X_T)` (equation (14)).
- `spatialDiv_relabelingFlux`, `spatialDiv_naturalRelabeling_eq_zero`,
  `integral_frobenius_hessian_eq_div`, `integral_inner_grad_eq_div`: divergence identities and
  integration-by-parts formulas (equations (11b), (12)--(13), and (15)).
- `hamiltonian_eq_energyFunctional`, `deriv_hamiltonian_eq_zero`, `energyFunctional_const`:
  coincidence of the Hamiltonian and energy functional on the constraint manifold and conservation
  of energy along trajectories (equation (16)).
-/

public section

namespace Papers.arxiv_2603_30019

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped InnerProductSpace Gradient Interval

section MatrixAndCalculusHelpers

variable {d : ℕ}

theorem matVec_add (A : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    matVec A (u + v) = matVec A u + matVec A v := by
  ext i
  simp only [matVec_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem matVec_sub (A : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    matVec A (u - v) = matVec A u - matVec A v := by
  ext i
  simp only [matVec_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem matVec_smul (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    matVec A (c • u) = c • matVec A u := by
  ext i
  simp only [matVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem inner_matVec_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (matVec A v) = inner ℝ (matVec A u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A j i = A i j := by
    have := congr_fun (congr_fun hA j) i
    simpa [Matrix.transpose_apply] using this.symm
  rw [hij]
  ring

theorem matVec_mul (A B : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    matVec (A * B) u = matVec A (matVec B u) := by
  ext i
  simp only [matVec_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem eq_matVec_inv_iff {R : Matrix (Fin d) (Fin d) ℝ} (hR : IsUnit R.det)
    (p u : EuclideanSpace ℝ (Fin d)) :
    p = matVec R⁻¹ u ↔ u = matVec R p := by
  constructor
  · rintro rfl
    rw [← matVec_mul, Matrix.mul_nonsing_inv R hR, matVec_one]
  · rintro rfl
    rw [← matVec_mul, Matrix.nonsing_inv_mul R hR, matVec_one]

theorem weightedNormSq_add_smul {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    weightedNormSq R (u + ε • v) =
      weightedNormSq R u + 2 * ε * inner ℝ (matVec R⁻¹ u) v +
        ε ^ 2 * weightedNormSq R v := by
  rw [weightedNormSq_eq_inner, weightedNormSq_eq_inner, weightedNormSq_eq_inner,
    matVec_add, matVec_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have hsym : inner ℝ v (matVec R⁻¹ u) = inner ℝ (matVec R⁻¹ u) v := real_inner_comm _ _
  have hsym2 : inner ℝ u (matVec R⁻¹ v) = inner ℝ (matVec R⁻¹ u) v :=
    inner_matVec_symm hR.inv u v
  rw [hsym, hsym2]
  ring

theorem hasDerivAt_comp_add_smul {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x)
    (δx : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun ε : ℝ ↦ g (x + ε • δx)) (inner ℝ (spatialGrad g x) δx) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • δx) δx 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δx).const_add x
  have h0 : x + (0 : ℝ) • δx = x := by simp
  have hg' : HasFDerivAt g (fderiv ℝ g (x + (0 : ℝ) • δx)) (x + (0 : ℝ) • δx) := by
    rw [h0]
    exact hg.hasFDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ g (x + ε • δx)) (fderiv ℝ g x δx) 0 := by
    have := hg'.comp_hasDerivAt (0 : ℝ) hline
    rwa [h0] at this
  refine hcomp.congr_deriv ?_
  have hδ : δx = ∑ i : Fin d, δx i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    fderiv ℝ g x δx =
        fderiv ℝ g x (∑ i : Fin d, δx i • EuclideanSpace.single i (1 : ℝ)) := by rw [← hδ]
    _ = ∑ i : Fin d, δx i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
        simp [map_sum, map_smul, smul_eq_mul]
    _ = inner ℝ (spatialGrad g x) δx := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spatialGrad_apply]

theorem differentiableAt_frobeniusInner_spatialHessian
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 3 ψ x) (S : Matrix (Fin d) (Fin d) ℝ) :
    DifferentiableAt ℝ (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x := by
  have hDf : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) x :=
    (hDf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fun y ↦ frobeniusInner S (spatialHessian ψ y)) =
      fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
        S i j * fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
    ext y
    simp only [frobeniusInner_apply, spatialHessian_apply]
  rw [heq]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  have h1 : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j (1 : ℝ))) x :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
      hD2.hasFDerivAt).differentiableAt
  have h2 : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      h1.hasFDerivAt).differentiableAt
  exact (differentiableAt_const (S i j)).mul h2

theorem hasDerivAt_frobeniusInner_spatialHessian
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 3 ψ x) (S : Matrix (Fin d) (Fin d) ℝ)
    (δx : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun ε : ℝ ↦ frobeniusInner S (spatialHessian ψ (x + ε • δx)))
      (inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x) δx) 0 :=
  hasDerivAt_comp_add_smul (differentiableAt_frobeniusInner_spatialHessian hψ S) δx

theorem deriv_frobeniusInner_spatialHessian
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 3 ψ x) (S : Matrix (Fin d) (Fin d) ℝ)
    (δx : EuclideanSpace ℝ (Fin d)) :
    deriv (fun ε : ℝ ↦ frobeniusInner S (spatialHessian ψ (x + ε • δx))) 0 =
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) x) δx :=
  (hasDerivAt_frobeniusInner_spatialHessian hψ S δx).deriv

theorem hasDerivAt_inner_spatialGrad
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 2 ψ x) (v δx : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun ε : ℝ ↦ inner ℝ v (spatialGrad ψ (x + ε • δx)))
      (inner ℝ (matVec (spatialHessian ψ x) v) δx) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • δx) δx 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δx).const_add x
  have hgrad : HasFDerivAt (spatialGrad ψ) (TauCeti.hessianOperator ψ x) x := by
    rw [spatialGrad_def]
    exact hψ.hasFDerivAt_gradient
  have h0 : x + (0 : ℝ) • δx = x := by simp
  have hgrad' : HasFDerivAt (spatialGrad ψ) (TauCeti.hessianOperator ψ (x + (0 : ℝ) • δx))
      (x + (0 : ℝ) • δx) := by
    rw [h0]
    exact hgrad
  have hcomp : HasDerivAt (fun ε : ℝ ↦ spatialGrad ψ (x + ε • δx))
      (TauCeti.hessianOperator ψ x δx) 0 := by
    have := hgrad'.comp_hasDerivAt (0 : ℝ) hline
    rwa [h0] at this
  have hinner : HasDerivAt (fun ε : ℝ ↦ inner ℝ v (spatialGrad ψ (x + ε • δx)))
      (inner ℝ v (TauCeti.hessianOperator ψ x δx)) 0 := by
    have := (hasDerivAt_const (0 : ℝ) v).inner ℝ hcomp
    simpa using this
  refine hinner.congr_deriv ?_
  have hadj : ContinuousLinearMap.adjoint (TauCeti.hessianOperator ψ x) =
      TauCeti.hessianOperator ψ x := hψ.isSelfAdjoint_hessianOperator.adjoint_eq
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← matVec_spatialHessian_eq_hessianOperator]

theorem deriv_inner_spatialGrad
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 2 ψ x) (v δx : EuclideanSpace ℝ (Fin d)) :
    deriv (fun ε : ℝ ↦ inner ℝ v (spatialGrad ψ (x + ε • δx))) 0 =
      inner ℝ (matVec (spatialHessian ψ x) v) δx :=
  (hasDerivAt_inner_spatialGrad hψ v δx).deriv

theorem ae_eq_zero_of_integral_norm_sq_eq_zero
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun a ↦ inner ℝ (E a) (E a)) ρ₀)
    (hzero : ∫ a, inner ℝ (E a) (E a) ∂ρ₀ = 0) :
    ∀ᵐ a ∂ρ₀, E a = 0 := by
  have hnonneg : 0 ≤ᶠ[ae ρ₀] fun a ↦ inner ℝ (E a) (E a) :=
    Eventually.of_forall fun a ↦ real_inner_self_nonneg
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
  filter_upwards [hae] with a ha
  exact inner_self_eq_zero.mp ha

theorem eq_zero_of_integral_norm_sq_eq_zero
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [ρ₀.IsOpenPosMeasure]
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcont : Continuous E)
    (hint : Integrable (fun a ↦ inner ℝ (E a) (E a)) ρ₀)
    (hzero : ∫ a, inner ℝ (E a) (E a) ∂ρ₀ = 0) :
    ∀ a, E a = 0 := by
  have hae := ae_eq_zero_of_integral_norm_sq_eq_zero hint hzero
  intro a
  by_contra hne
  have hpos : 0 < inner ℝ (E a) (E a) := real_inner_self_pos.mpr hne
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | 0 < inner ℝ (E x) (E x)} :=
    isOpen_lt continuous_const (hcont.inner hcont)
  have hmeas_ne : ρ₀ {x : EuclideanSpace ℝ (Fin d) | 0 < inner ℝ (E x) (E x)} ≠ 0 :=
    hopen.measure_ne_zero ρ₀ ⟨a, hpos⟩
  have hsub : {x : EuclideanSpace ℝ (Fin d) | 0 < inner ℝ (E x) (E x)} ⊆
      {x : EuclideanSpace ℝ (Fin d) | E x ≠ 0} := fun x hx h0 ↦ by
    simp [h0] at hx
  have hzero_set : ρ₀ {x : EuclideanSpace ℝ (Fin d) | E x ≠ 0} = 0 := ae_iff.mp hae
  exact hmeas_ne (measure_mono_null hsub hzero_set)

end MatrixAndCalculusHelpers

section ActionHamiltonian

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]

/-- Equation (9): representation of the McKean--Pontryagin action functional in terms of the
Hamiltonian `ℋ(X_t, P_t, U_t, β_t, ψ_t)` and endpoint potential terms. -/
theorem actionFunctional_eq_hamiltonian
    (T : ℝ) (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ π₀ πT : Measure (EuclideanSpace ℝ (Fin d)))
    (X Xdot P U : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hint_kin : ∀ t ∈ Set.uIcc 0 T, Integrable (fun a ↦ inner ℝ (P t a) (Xdot t a)) ρ₀)
    (hint_ham : ∀ t ∈ Set.uIcc 0 T, Integrable (fun a ↦
      inner ℝ (P t a) (U t a) + frobeniusInner S (spatialHessian (ψ t) (X t a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U t a) +
        inner ℝ (β t (X t a)) (P t a - spatialGrad (ψ t) (X t a))) ρ₀) :
    actionFunctional T R S ρ₀ π₀ πT X Xdot P U β ψ =
      (∫ t in (0 : ℝ)..T,
        ((∫ a, inner ℝ (P t a) (Xdot t a) ∂ρ₀) -
          hamiltonian R S ρ₀ (X t) (P t) (U t) (β t) (ψ t))) -
        ∫ a, ψ T (X T a) ∂ρ₀ + ∫ x, ψ T x ∂πT +
        ∫ a, ψ 0 (X 0 a) ∂ρ₀ - ∫ x, ψ 0 x ∂π₀ := by
  rw [actionFunctional_def]
  congr 4
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [hamiltonian_def, ← integral_sub (hint_kin t ht) (hint_ham t ht)]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [inner_sub_right, real_inner_comm (β t (X t a))]
  ring

end ActionHamiltonian

section GateauxAndEulerLagrange

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]

/-- Directional derivative of `hamiltonian` with respect to the co-state `P`. -/
theorem hasDerivAt_hamiltonian_P
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P δP U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint₁ : Integrable (fun a ↦ inner ℝ (δP a) (U a + β (X a))) ρ₀) :
    HasDerivAt (fun ε : ℝ ↦ hamiltonian R S ρ₀ X (fun a ↦ P a + ε • δP a) U β ψ)
      (∫ a, inner ℝ (δP a) (U a + β (X a)) ∂ρ₀) 0 := by
  have hexp : ∀ ε : ℝ,
      hamiltonian R S ρ₀ X (fun a ↦ P a + ε • δP a) U β ψ =
        hamiltonian R S ρ₀ X P U β ψ + ε * ∫ a, inner ℝ (δP a) (U a + β (X a)) ∂ρ₀ := by
    intro ε
    rw [hamiltonian_def, hamiltonian_def, ← integral_const_mul,
      ← integral_add hint₀ (hint₁.const_mul ε)]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [sub_eq_add_neg (P a + ε • δP a), inner_add_left, inner_smul_left, inner_add_right,
      inner_add_right, inner_smul_right, inner_add_right, inner_sub_right,
      real_inner_comm (β (X a)) (δP a)]
    simp only [inner_neg_right, conj_trivial]
    ring
  simp_rw [hexp]
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ a, inner ℝ (δP a) (U a + β (X a)) ∂ρ₀)).const_add
    (hamiltonian R S ρ₀ X P U β ψ)
  exact (h.congr_deriv (one_mul _)).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ by dsimp only [id_eq])

/-- Stationarity of the action integrand with respect to `P` is equivalent to `Xdot = U + β(X)`
(equation (10a)). -/
theorem hamiltonian_stationary_P_iff
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [ρ₀.IsOpenPosMeasure]
    (X Xdot P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcont : Continuous (fun a ↦ Xdot a - (U a + β (X a))))
    (hint_kin : Integrable (fun a ↦ inner ℝ (P a) (Xdot a)) ρ₀)
    (hint_ham : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint_sq : Integrable (fun a ↦
      inner ℝ (Xdot a - (U a + β (X a))) (Xdot a - (U a + β (X a)))) ρ₀)
    (hint_ub : Integrable (fun a ↦
      inner ℝ (Xdot a - (U a + β (X a))) (U a + β (X a))) ρ₀) :
    (∀ a, Xdot a = U a + β (X a)) ↔
      (∀ δP : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Integrable (fun a ↦ inner ℝ (δP a) (Xdot a)) ρ₀ →
        Integrable (fun a ↦ inner ℝ (δP a) (U a + β (X a))) ρ₀ →
        deriv (fun ε : ℝ ↦ (∫ a, inner ℝ (P a + ε • δP a) (Xdot a) ∂ρ₀) -
          hamiltonian R S ρ₀ X (fun a ↦ P a + ε • δP a) U β ψ) 0 = 0) := by
  have hderiv : ∀ δP : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Integrable (fun a ↦ inner ℝ (δP a) (Xdot a)) ρ₀ →
      Integrable (fun a ↦ inner ℝ (δP a) (U a + β (X a))) ρ₀ →
      HasDerivAt (fun ε : ℝ ↦ (∫ a, inner ℝ (P a + ε • δP a) (Xdot a) ∂ρ₀) -
        hamiltonian R S ρ₀ X (fun a ↦ P a + ε • δP a) U β ψ)
        (∫ a, inner ℝ (δP a) (Xdot a - (U a + β (X a))) ∂ρ₀) 0 := by
    intro δP h1 h2
    have hkin : ∀ ε : ℝ,
        (∫ a, inner ℝ (P a + ε • δP a) (Xdot a) ∂ρ₀) =
          (∫ a, inner ℝ (P a) (Xdot a) ∂ρ₀) + ε * ∫ a, inner ℝ (δP a) (Xdot a) ∂ρ₀ := by
      intro ε
      rw [← integral_const_mul, ← integral_add hint_kin (h1.const_mul ε)]
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      dsimp only
      rw [inner_add_left, inner_smul_left]
      simp only [conj_trivial]
    have hd1 : HasDerivAt (fun ε : ℝ ↦ ∫ a, inner ℝ (P a + ε • δP a) (Xdot a) ∂ρ₀)
        (∫ a, inner ℝ (δP a) (Xdot a) ∂ρ₀) 0 := by
      simp_rw [hkin]
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const
        (∫ a, inner ℝ (δP a) (Xdot a) ∂ρ₀)).const_add
        (∫ a, inner ℝ (P a) (Xdot a) ∂ρ₀)
      exact (h.congr_deriv (one_mul _)).congr_of_eventuallyEq
        (Eventually.of_forall fun ε ↦ by dsimp only [id_eq])
    have hd2 := hasDerivAt_hamiltonian_P R S ρ₀ X P δP U β ψ hint_ham h2
    refine (hd1.sub hd2).congr_deriv ?_
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [inner_sub_right]
  constructor
  · intro heq δP h1 h2
    rw [(hderiv δP h1 h2).deriv]
    simp [heq]
  · intro hstat
    let E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun a ↦ Xdot a - (U a + β (X a))
    have hE_kin : Integrable (fun a ↦ inner ℝ (E a) (Xdot a)) ρ₀ := by
      have heq : (fun a ↦ inner ℝ (E a) (Xdot a)) =
          fun a ↦ inner ℝ (E a) (E a) + inner ℝ (E a) (U a + β (X a)) := by
        ext a
        have : Xdot a = E a + (U a + β (X a)) := by simp [E]
        rw [this, inner_add_right]
      rw [heq]
      exact hint_sq.add hint_ub
    have h0 := hstat E hE_kin hint_ub
    rw [(hderiv E hE_kin hint_ub).deriv] at h0
    have hall := eq_zero_of_integral_norm_sq_eq_zero hcont hint_sq h0
    intro a
    exact sub_eq_zero.mp (hall a)

/-- Directional derivative of `hamiltonian` with respect to the relabeling velocity `β`. -/
theorem hasDerivAt_hamiltonian_beta
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β δβ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint₁ : Integrable (fun a ↦ inner ℝ (δβ (X a)) (P a - spatialGrad ψ (X a))) ρ₀) :
    HasDerivAt (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P U (fun x ↦ β x + ε • δβ x) ψ)
      (∫ a, inner ℝ (δβ (X a)) (P a - spatialGrad ψ (X a)) ∂ρ₀) 0 := by
  have hexp : ∀ ε : ℝ,
      hamiltonian R S ρ₀ X P U (fun x ↦ β x + ε • δβ x) ψ =
        hamiltonian R S ρ₀ X P U β ψ +
          ε * ∫ a, inner ℝ (δβ (X a)) (P a - spatialGrad ψ (X a)) ∂ρ₀ := by
    intro ε
    rw [hamiltonian_def, hamiltonian_def, ← integral_const_mul,
      ← integral_add hint₀ (hint₁.const_mul ε)]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    ring
  simp_rw [hexp]
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ a, inner ℝ (δβ (X a)) (P a - spatialGrad ψ (X a)) ∂ρ₀)).const_add
    (hamiltonian R S ρ₀ X P U β ψ)
  exact (h.congr_deriv (one_mul _)).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ by dsimp only [id_eq])

/-- Stationarity of `hamiltonian` with respect to `β` is equivalent to `P = ∇_x ψ(X)`
(equation (11a)). -/
theorem hamiltonian_stationary_beta_iff
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [ρ₀.IsOpenPosMeasure]
    (X Xinv P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hXinv : ∀ a, Xinv (X a) = a)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcont : Continuous (fun a ↦ P a - spatialGrad ψ (X a)))
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint_sq : Integrable (fun a ↦
      inner ℝ (P a - spatialGrad ψ (X a)) (P a - spatialGrad ψ (X a))) ρ₀) :
    (∀ a, P a = spatialGrad ψ (X a)) ↔
      (∀ δβ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Integrable (fun a ↦ inner ℝ (δβ (X a)) (P a - spatialGrad ψ (X a))) ρ₀ →
        deriv (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P U (fun x ↦ β x + ε • δβ x) ψ) 0 = 0) := by
  constructor
  · intro heq δβ h1
    rw [(hasDerivAt_hamiltonian_beta R S ρ₀ X P U β δβ ψ hint₀ h1).deriv]
    simp [heq]
  · intro hstat
    let δβ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ P (Xinv x) - spatialGrad ψ x
    have hδβ : ∀ a, δβ (X a) = P a - spatialGrad ψ (X a) := fun a ↦ by simp [δβ, hXinv a]
    have h1 : Integrable (fun a ↦ inner ℝ (δβ (X a)) (P a - spatialGrad ψ (X a))) ρ₀ := by
      simpa [hδβ] using hint_sq
    have h0 := hstat δβ h1
    rw [(hasDerivAt_hamiltonian_beta R S ρ₀ X P U β δβ ψ hint₀ h1).deriv] at h0
    simp only [hδβ] at h0
    have hall := eq_zero_of_integral_norm_sq_eq_zero hcont hint_sq h0
    intro a
    exact sub_eq_zero.mp (hall a)

/-- Directional derivative of `hamiltonian` with respect to the control `U`. -/
theorem hasDerivAt_hamiltonian_U
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U δU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint₁ : Integrable (fun a ↦ inner ℝ (P a - matVec R⁻¹ (U a)) (δU a)) ρ₀)
    (hint₂ : Integrable (fun a ↦ (1 / 2 : ℝ) * weightedNormSq R (δU a)) ρ₀) :
    HasDerivAt (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P (fun a ↦ U a + ε • δU a) β ψ)
      (∫ a, inner ℝ (P a - matVec R⁻¹ (U a)) (δU a) ∂ρ₀) 0 := by
  have hexp : ∀ ε : ℝ,
      hamiltonian R S ρ₀ X P (fun a ↦ U a + ε • δU a) β ψ =
        hamiltonian R S ρ₀ X P U β ψ +
          ε * (∫ a, inner ℝ (P a - matVec R⁻¹ (U a)) (δU a) ∂ρ₀) -
          ε ^ 2 * (∫ a, (1 / 2 : ℝ) * weightedNormSq R (δU a) ∂ρ₀) := by
    intro ε
    rw [hamiltonian_def, hamiltonian_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hint₀ (hint₁.const_mul ε), ← integral_sub _ (hint₂.const_mul (ε ^ 2))]
    · refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      dsimp only
      rw [inner_add_right, inner_smul_right, weightedNormSq_add_smul hR, inner_sub_left]
      ring
    · exact hint₀.add (hint₁.const_mul ε)
  simp_rw [hexp]
  have hd1 : HasDerivAt (fun ε : ℝ ↦
      hamiltonian R S ρ₀ X P U β ψ + ε * ∫ a, inner ℝ (P a - matVec R⁻¹ (U a)) (δU a) ∂ρ₀)
      (∫ a, inner ℝ (P a - matVec R⁻¹ (U a)) (δU a) ∂ρ₀) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ a, inner ℝ (P a - matVec R⁻¹ (U a)) (δU a) ∂ρ₀)).const_add
      (hamiltonian R S ρ₀ X P U β ψ)
    exact (h.congr_deriv (one_mul _)).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ by dsimp only [id_eq])
  have hd2 : HasDerivAt (fun ε : ℝ ↦
      ε ^ 2 * ∫ a, (1 / 2 : ℝ) * weightedNormSq R (δU a) ∂ρ₀) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (∫ a, (1 / 2 : ℝ) * weightedNormSq R (δU a) ∂ρ₀))
  exact (hd1.sub hd2).congr_deriv (sub_zero _)

/-- Stationarity of `hamiltonian` with respect to `U` is equivalent to `P = R⁻¹ U`
(equation (11c)). -/
theorem hamiltonian_stationary_U_iff
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [ρ₀.IsOpenPosMeasure]
    (X P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcont : Continuous (fun a ↦ P a - matVec R⁻¹ (U a)))
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint_sq : Integrable (fun a ↦
      inner ℝ (P a - matVec R⁻¹ (U a)) (P a - matVec R⁻¹ (U a))) ρ₀)
    (hint_wn : Integrable (fun a ↦
      (1 / 2 : ℝ) * weightedNormSq R (P a - matVec R⁻¹ (U a))) ρ₀) :
    (∀ a, P a = matVec R⁻¹ (U a)) ↔
      (∀ δU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Integrable (fun a ↦ inner ℝ (P a - matVec R⁻¹ (U a)) (δU a)) ρ₀ →
        Integrable (fun a ↦ (1 / 2 : ℝ) * weightedNormSq R (δU a)) ρ₀ →
        deriv (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P (fun a ↦ U a + ε • δU a) β ψ) 0 = 0) := by
  constructor
  · intro heq δU h1 h2
    rw [(hasDerivAt_hamiltonian_U hR S ρ₀ X P U δU β ψ hint₀ h1 h2).deriv]
    simp [heq]
  · intro hstat
    let δU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun a ↦ P a - matVec R⁻¹ (U a)
    have h0 := hstat δU hint_sq hint_wn
    rw [(hasDerivAt_hamiltonian_U hR S ρ₀ X P U δU β ψ hint₀ hint_sq hint_wn).deriv] at h0
    have hall := eq_zero_of_integral_norm_sq_eq_zero hcont hint_sq h0
    intro a
    exact sub_eq_zero.mp (hall a)

/-- When `R` is positive definite, `P = R⁻¹ U` is equivalent to the optimal control law
`U = R P` (equation (11c)). -/
theorem hamiltonian_stationary_U_posDef_iff
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [ρ₀.IsOpenPosMeasure]
    (X P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcont : Continuous (fun a ↦ P a - matVec R⁻¹ (U a)))
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint_sq : Integrable (fun a ↦
      inner ℝ (P a - matVec R⁻¹ (U a)) (P a - matVec R⁻¹ (U a))) ρ₀)
    (hint_wn : Integrable (fun a ↦
      (1 / 2 : ℝ) * weightedNormSq R (P a - matVec R⁻¹ (U a))) ρ₀) :
    (∀ a, U a = matVec R (P a)) ↔
      (∀ δU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Integrable (fun a ↦ inner ℝ (P a - matVec R⁻¹ (U a)) (δU a)) ρ₀ →
        Integrable (fun a ↦ (1 / 2 : ℝ) * weightedNormSq R (δU a)) ρ₀ →
        deriv (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P (fun a ↦ U a + ε • δU a) β ψ) 0 = 0) := by
  have hsymm : R.IsSymm := hR.isHermitian.isSymm
  rw [← hamiltonian_stationary_U_iff hsymm S ρ₀ X P U β ψ hcont hint₀ hint_sq hint_wn]
  refine forall_congr' fun a ↦ ?_
  exact (eq_matVec_inv_iff (IsUnit.mk0 R.det hR.det_pos.ne') (P a) (U a)).symm

omit [MeasurableSpace (EuclideanSpace ℝ (Fin d))] in
/-- Pointwise directional derivative of the state-dependent part of the Hamiltonian integrand. -/
theorem hasDerivAt_hamiltonianIntegrand_X
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hβ : Differentiable ℝ β)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (x p δx : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    HasDerivAt (fun s : ℝ ↦
      frobeniusInner S (spatialHessian ψ (x + s • δx)) +
        inner ℝ (β (x + s • δx)) (p - spatialGrad ψ (x + s • δx)))
      (inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) (x + ε • δx) -
          matVec (spatialHessian ψ (x + ε • δx)) (β (x + ε • δx))) δx +
        inner ℝ (fderiv ℝ β (x + ε • δx) δx) (p - spatialGrad ψ (x + ε • δx))) ε := by
  let xε : EuclideanSpace ℝ (Fin d) := x + ε • δx
  have hshift : ∀ h : ℝ, x + (ε + h) • δx = xε + h • δx := fun h ↦ by
    simp only [xε, add_smul, add_assoc]
  rw [hasDerivAt_iff_tendsto_slope]
  have hline : HasDerivAt (fun h : ℝ ↦ xε + h • δx) δx 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δx).const_add xε
  have h0 : xε + (0 : ℝ) • δx = xε := by simp
  have hβ' : HasFDerivAt β (fderiv ℝ β (xε + (0 : ℝ) • δx)) (xε + (0 : ℝ) • δx) := by
    rw [h0]
    exact (hβ xε).hasFDerivAt
  have hd_β : HasDerivAt (fun h : ℝ ↦ β (xε + h • δx)) (fderiv ℝ β xε δx) 0 := by
    have := hβ'.comp_hasDerivAt (0 : ℝ) hline
    rwa [h0] at this
  have hg_fderiv : HasFDerivAt (spatialGrad ψ) (TauCeti.hessianOperator ψ xε) xε := by
    rw [spatialGrad_def]
    exact ((hψ.of_le (by norm_num)).contDiffAt).hasFDerivAt_gradient
  have hg_fderiv' : HasFDerivAt (spatialGrad ψ) (TauCeti.hessianOperator ψ (xε + (0 : ℝ) • δx))
      (xε + (0 : ℝ) • δx) := by
    rw [h0]
    exact hg_fderiv
  have hd_g : HasDerivAt (fun h : ℝ ↦ spatialGrad ψ (xε + h • δx))
      (TauCeti.hessianOperator ψ xε δx) 0 := by
    have := hg_fderiv'.comp_hasDerivAt (0 : ℝ) hline
    rwa [h0] at this
  have hd_prod : HasDerivAt (fun h : ℝ ↦
      inner ℝ (β (xε + h • δx)) (p - spatialGrad ψ (xε + h • δx)))
      (inner ℝ (fderiv ℝ β xε δx) (p - spatialGrad ψ xε) -
        inner ℝ (β xε) (TauCeti.hessianOperator ψ xε δx)) 0 := by
    have hp := hd_β.inner ℝ ((hasDerivAt_const (0 : ℝ) p).sub hd_g)
    refine hp.congr_deriv ?_
    simp only [Pi.sub_apply, add_zero, zero_smul, zero_sub, inner_neg_right]
    ring
  have hd_prod' : HasDerivAt (fun h : ℝ ↦
      inner ℝ (β (xε + h • δx)) (p - spatialGrad ψ (xε + h • δx)))
      (inner ℝ (fderiv ℝ β xε δx) (p - spatialGrad ψ xε) -
        inner ℝ (matVec (spatialHessian ψ xε) (β xε)) δx) 0 := by
    refine hd_prod.congr_deriv ?_
    have hadj : ContinuousLinearMap.adjoint (TauCeti.hessianOperator ψ xε) =
        TauCeti.hessianOperator ψ xε :=
      ((hψ.of_le (by norm_num)).contDiffAt).isSelfAdjoint_hessianOperator.adjoint_eq
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← matVec_spatialHessian_eq_hessianOperator]
  have hd_sum :=
    ((hasDerivAt_frobeniusInner_spatialHessian (hψ.contDiffAt (x := xε)) S δx).add
      hd_prod').tendsto_slope_zero
  have hmap : Tendsto (fun t : ℝ ↦ t - ε) (𝓝[≠] ε) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_sub_right ε).tendsto ε).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mpr ht
  have hcomp := hd_sum.comp hmap
  have hlim :
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) xε) δx +
        (inner ℝ (fderiv ℝ β xε δx) (p - spatialGrad ψ xε) -
          inner ℝ (matVec (spatialHessian ψ xε) (β xε)) δx) =
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) (x + ε • δx) -
          matVec (spatialHessian ψ (x + ε • δx)) (β (x + ε • δx))) δx +
        inner ℝ (fderiv ℝ β (x + ε • δx) δx) (p - spatialGrad ψ (x + ε • δx)) := by
    dsimp only [xε]
    rw [inner_sub_left]
    ring
  rw [← hlim]
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [Function.comp_apply, slope_def_field, Pi.add_apply, zero_add, zero_smul, add_zero,
    smul_eq_mul]
  have hte : ε + (t - ε) = t := add_sub_cancel ε t
  rw [← hshift (t - ε), hte]
  dsimp only [xε]
  ring

/-- Directional derivative of `hamiltonian` with respect to the state `X`. -/
theorem hasDerivAt_hamiltonian_X
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X δX P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiff ℝ 3 ψ) (hβ : Differentiable ℝ β)
    {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a + ε • δX a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a + ε • δX a)) (P a - spatialGrad ψ (X a + ε • δX a))) ρ₀)
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hmeas' : AEStronglyMeasurable (fun a ↦
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) (X a) -
          matVec (spatialHessian ψ (X a)) (β (X a))) (δX a) +
        inner ℝ (fderiv ℝ β (X a) (δX a)) (P a - spatialGrad ψ (X a))) ρ₀)
    {bound : EuclideanSpace ℝ (Fin d) → ℝ} (hbound_int : Integrable bound ρ₀)
    (hbound : ∀ᵐ a ∂ρ₀, ∀ ε ∈ Metric.ball (0 : ℝ) r,
      ‖inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) (X a + ε • δX a) -
          matVec (spatialHessian ψ (X a + ε • δX a)) (β (X a + ε • δX a))) (δX a) +
        inner ℝ (fderiv ℝ β (X a + ε • δX a) (δX a))
          (P a - spatialGrad ψ (X a + ε • δX a))‖ ≤ bound a) :
    HasDerivAt (fun ε : ℝ ↦ hamiltonian R S ρ₀ (fun a ↦ X a + ε • δX a) P U β ψ)
      (∫ a, (inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) (X a) -
          matVec (spatialHessian ψ (X a)) (β (X a))) (δX a) +
        inner ℝ (fderiv ℝ β (X a) (δX a)) (P a - spatialGrad ψ (X a))) ∂ρ₀) 0 := by
  simp_rw [hamiltonian_def]
  have hdiff : ∀ᵐ a ∂ρ₀, ∀ ε ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun s : ℝ ↦
        inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a + s • δX a)) -
          (1 / 2 : ℝ) * weightedNormSq R (U a) +
          inner ℝ (β (X a + s • δX a)) (P a - spatialGrad ψ (X a + s • δX a)))
        (inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) (X a + ε • δX a) -
            matVec (spatialHessian ψ (X a + ε • δX a)) (β (X a + ε • δX a))) (δX a) +
          inner ℝ (fderiv ℝ β (X a + ε • δX a) (δX a))
            (P a - spatialGrad ψ (X a + ε • δX a))) ε := by
    refine Eventually.of_forall fun a ε _ ↦ ?_
    have hd := hasDerivAt_hamiltonianIntegrand_X hψ hβ S (X a) (P a) (δX a) ε
    have hconst := ((hasDerivAt_const ε (inner ℝ (P a) (U a))).add hd).sub_const
      ((1 / 2 : ℝ) * weightedNormSq R (U a))
    refine (hconst.congr_deriv (zero_add _)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hint₀' : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a + (0 : ℝ) • δX a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a + (0 : ℝ) • δX a)) (P a - spatialGrad ψ (X a + (0 : ℝ) • δX a))) ρ₀ := by
    simpa using hint₀
  have hmeas'' : AEStronglyMeasurable (fun a ↦
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian ψ y)) (X a + (0 : ℝ) • δX a) -
          matVec (spatialHessian ψ (X a + (0 : ℝ) • δX a)) (β (X a + (0 : ℝ) • δX a))) (δX a) +
        inner ℝ (fderiv ℝ β (X a + (0 : ℝ) • δX a) (δX a))
          (P a - spatialGrad ψ (X a + (0 : ℝ) • δX a))) ρ₀ := by
    simpa using hmeas'
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hr) hmeas hint₀' hmeas'' hbound
    hbound_int hdiff
  simpa using hres.2

/-- Integration-by-parts decomposition of the first variation of the action with respect to
the trajectory `X` (yielding equations (10b) and (14)). -/
theorem actionFunctional_variation_X_eq
    {T : ℝ} (hT : 0 ≤ T) (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ρ₀]
    (X P Pdot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (δX δXdot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hP_diff : ∀ t ∈ Set.Icc 0 T, ∀ a, HasDerivAt (fun s ↦ P s a) (Pdot t a) t)
    (hδX_diff : ∀ t ∈ Set.Icc 0 T, ∀ a, HasDerivAt (fun s ↦ δX s a) (δXdot t a) t)
    (hint_ibp : ∀ a, IntervalIntegrable
      (fun t ↦ inner ℝ (Pdot t a) (δX t a) + inner ℝ (P t a) (δXdot t a)) volume 0 T)
    (hint_Pdot_t : ∀ a, IntervalIntegrable (fun t ↦ inner ℝ (Pdot t a) (δX t a)) volume 0 T)
    (hint_kin_a : ∀ t ∈ Set.Icc 0 T, Integrable (fun a ↦ inner ℝ (P t a) (δXdot t a)) ρ₀)
    (hint_ham_a : ∀ t ∈ Set.Icc 0 T, Integrable (fun a ↦
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
        matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a)) ρ₀)
    (hint_Pdot_a : ∀ t ∈ Set.Icc 0 T, Integrable (fun a ↦ inner ℝ (Pdot t a) (δX t a)) ρ₀)
    (hint_el_a : ∀ t ∈ Set.Icc 0 T, Integrable (fun a ↦
      inner ℝ (-Pdot t a -
        (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))) (δX t a)) ρ₀)
    (hint_ham_t : IntervalIntegrable (fun t ↦ ∫ a,
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
        matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a) ∂ρ₀) volume 0 T)
    (hint_bcT : Integrable (fun a ↦ inner ℝ (P T a - spatialGrad (ψ T) (X T a)) (δX T a)) ρ₀)
    (hint_bcT_g : Integrable (fun a ↦ inner ℝ (spatialGrad (ψ T) (X T a)) (δX T a)) ρ₀)
    (hint_bc0 : Integrable (fun a ↦ inner ℝ (P 0 a - spatialGrad (ψ 0) (X 0 a)) (δX 0 a)) ρ₀)
    (hint_bc0_g : Integrable (fun a ↦ inner ℝ (spatialGrad (ψ 0) (X 0 a)) (δX 0 a)) ρ₀)
    (hfubini_kin : Integrable (Function.uncurry fun t a ↦ inner ℝ (P t a) (δXdot t a))
      ((volume.restrict (Set.Ioc 0 T)).prod ρ₀))
    (hfubini_Pdot : Integrable (Function.uncurry fun t a ↦ inner ℝ (Pdot t a) (δX t a))
      ((volume.restrict (Set.Ioc 0 T)).prod ρ₀)) :
    (∫ t in (0 : ℝ)..T,
      ((∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀) -
        ∫ a, inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a) ∂ρ₀)) -
      (∫ a, inner ℝ (spatialGrad (ψ T) (X T a)) (δX T a) ∂ρ₀) +
      (∫ a, inner ℝ (spatialGrad (ψ 0) (X 0 a)) (δX 0 a) ∂ρ₀) =
    (∫ t in (0 : ℝ)..T,
      ∫ a, inner ℝ (-Pdot t a -
        (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))) (δX t a) ∂ρ₀) +
      (∫ a, inner ℝ (P T a - spatialGrad (ψ T) (X T a)) (δX T a) ∂ρ₀) -
      (∫ a, inner ℝ (P 0 a - spatialGrad (ψ 0) (X 0 a)) (δX 0 a) ∂ρ₀) := by
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hibp_a : ∀ a,
      (∫ t in (0 : ℝ)..T, inner ℝ (P t a) (δXdot t a)) =
        inner ℝ (P T a) (δX T a) - inner ℝ (P 0 a) (δX 0 a) -
          ∫ t in (0 : ℝ)..T, inner ℝ (Pdot t a) (δX t a) := by
    intro a
    have hibp_int : IntervalIntegrable
        (fun t ↦ inner ℝ (P t a) (δXdot t a) + inner ℝ (Pdot t a) (δX t a)) volume 0 T := by
      simpa [add_comm] using hint_ibp a
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hP_diff t (huIcc ▸ ht) a).inner ℝ (hδX_diff t (huIcc ▸ ht) a))
      hibp_int
    have hkin_t : IntervalIntegrable (fun t ↦ inner ℝ (P t a) (δXdot t a)) volume 0 T := by
      simpa using (hint_ibp a).sub (hint_Pdot_t a)
    rw [intervalIntegral.integral_add hkin_t (hint_Pdot_t a)] at hftc
    linarith
  have hswap1 : (∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀) =
      ∫ a, (∫ t in (0 : ℝ)..T, inner ℝ (P t a) (δXdot t a)) ∂ρ₀ := by
    have h1 : (∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀) =
        ∫ t in Set.Ioc 0 T, ∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀ :=
      intervalIntegral.integral_of_le hT
    have h2 : (∫ a, (∫ t in (0 : ℝ)..T, inner ℝ (P t a) (δXdot t a)) ∂ρ₀) =
        ∫ a, (∫ t in Set.Ioc 0 T, inner ℝ (P t a) (δXdot t a)) ∂ρ₀ := by
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      exact intervalIntegral.integral_of_le hT
    rw [h1, h2, integral_integral_swap hfubini_kin]
  have hswap2 : (∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀) =
      ∫ a, (∫ t in (0 : ℝ)..T, inner ℝ (Pdot t a) (δX t a)) ∂ρ₀ := by
    have h1 : (∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀) =
        ∫ t in Set.Ioc 0 T, ∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀ :=
      intervalIntegral.integral_of_le hT
    have h2 : (∫ a, (∫ t in (0 : ℝ)..T, inner ℝ (Pdot t a) (δX t a)) ∂ρ₀) =
        ∫ a, (∫ t in Set.Ioc 0 T, inner ℝ (Pdot t a) (δX t a)) ∂ρ₀ := by
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      exact intervalIntegral.integral_of_le hT
    rw [h1, h2, integral_integral_swap hfubini_Pdot]
  have hint_P_T : Integrable (fun a ↦ inner ℝ (P T a) (δX T a)) ρ₀ := by
    convert hint_bcT.add hint_bcT_g using 1
    ext a
    simp [inner_sub_left]
  have hint_P_0 : Integrable (fun a ↦ inner ℝ (P 0 a) (δX 0 a)) ρ₀ := by
    convert hint_bc0.add hint_bc0_g using 1
    ext a
    simp [inner_sub_left]
  have hint_t_Pdot : Integrable (fun a ↦ ∫ t in (0 : ℝ)..T, inner ℝ (Pdot t a) (δX t a)) ρ₀ := by
    have hfun : (fun a ↦ ∫ t in (0 : ℝ)..T, inner ℝ (Pdot t a) (δX t a)) =
        fun a ↦ ∫ t in Set.Ioc 0 T, inner ℝ (Pdot t a) (δX t a) := by
      ext a
      exact intervalIntegral.integral_of_le hT
    rw [hfun]
    exact Integrable.integral_prod_right hfubini_Pdot
  have hkin_total : (∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀) =
      (∫ a, inner ℝ (P T a) (δX T a) ∂ρ₀) - (∫ a, inner ℝ (P 0 a) (δX 0 a) ∂ρ₀) -
        ∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀ := by
    rw [hswap1, hswap2]
    simp_rw [hibp_a]
    have hsub1 : Integrable (fun a ↦ inner ℝ (P T a) (δX T a) - inner ℝ (P 0 a) (δX 0 a)) ρ₀ :=
      hint_P_T.sub hint_P_0
    rw [integral_sub hsub1 hint_t_Pdot, integral_sub hint_P_T hint_P_0]
  have htime_combine :
      (-(∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀) -
        ∫ t in (0 : ℝ)..T, ∫ a,
          inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a) ∂ρ₀) =
      ∫ t in (0 : ℝ)..T, ∫ a,
        inner ℝ (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))) (δX t a) ∂ρ₀ := by
    have hi1 : IntervalIntegrable (fun t ↦ ∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact Integrable.integral_prod_left hfubini_Pdot
    have hi1_neg : IntervalIntegrable (fun t ↦ -∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀)
        volume 0 T := hi1.neg
    have hneg : -(∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀) =
        ∫ t in (0 : ℝ)..T, -∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀ :=
      (intervalIntegral.integral_neg).symm
    rw [hneg, ← intervalIntegral.integral_sub hi1_neg hint_ham_t]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc 0 T := huIcc ▸ ht
    have hint_neg_a : (∫ a, -inner ℝ (Pdot t a) (δX t a) ∂ρ₀) =
        -∫ a, inner ℝ (Pdot t a) (δX t a) ∂ρ₀ := integral_neg _
    have hrhs_add :
        (∫ a, inner ℝ (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))) (δX t a) ∂ρ₀) =
        (∫ a, (inner ℝ (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))) (δX t a) +
          inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a)) ∂ρ₀) -
        ∫ a, inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a) ∂ρ₀ := by
      rw [integral_add (hint_el_a t ht') (hint_ham_a t ht'), add_sub_cancel_right]
    rw [← hint_neg_a, hrhs_add, ← integral_sub _ (hint_ham_a t ht'),
      ← integral_sub _ (hint_ham_a t ht')]
    · refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      simp only [inner_sub_left, inner_neg_left]
      ring
    · exact (hint_el_a t ht').add (hint_ham_a t ht')
    · exact (hint_Pdot_a t ht').neg
  have hbcT_split : (∫ a, inner ℝ (P T a - spatialGrad (ψ T) (X T a)) (δX T a) ∂ρ₀) =
      (∫ a, inner ℝ (P T a) (δX T a) ∂ρ₀) -
        ∫ a, inner ℝ (spatialGrad (ψ T) (X T a)) (δX T a) ∂ρ₀ := by
    rw [← integral_sub hint_P_T hint_bcT_g]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [inner_sub_left]
  have hbc0_split : (∫ a, inner ℝ (P 0 a - spatialGrad (ψ 0) (X 0 a)) (δX 0 a) ∂ρ₀) =
      (∫ a, inner ℝ (P 0 a) (δX 0 a) ∂ρ₀) -
        ∫ a, inner ℝ (spatialGrad (ψ 0) (X 0 a)) (δX 0 a) ∂ρ₀ := by
    rw [← integral_sub hint_P_0 hint_bc0_g]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [inner_sub_left]
  have hlhs_split : (∫ t in (0 : ℝ)..T,
      ((∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀) -
        ∫ a, inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a) ∂ρ₀)) =
      (∫ t in (0 : ℝ)..T, ∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀) -
        ∫ t in (0 : ℝ)..T, ∫ a,
          inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a) ∂ρ₀ := by
    have hkin_t_int : IntervalIntegrable (fun t ↦ ∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀)
        volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact Integrable.integral_prod_left hfubini_kin
    have hcongr : ∀ t ∈ Set.uIcc 0 T,
        ((∫ a, inner ℝ (P t a) (δXdot t a) ∂ρ₀) -
          ∫ a, inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a) ∂ρ₀) =
        ∫ a, (inner ℝ (P t a) (δXdot t a) -
          inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (δX t a)) ∂ρ₀ :=
      fun t ht ↦ (integral_sub (hint_kin_a t (huIcc ▸ ht)) (hint_ham_a t (huIcc ▸ ht))).symm
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_congr fun t ht ↦ (hcongr t ht).symm,
      intervalIntegral.integral_sub hkin_t_int hint_ham_t]
  linarith [hlhs_split, hkin_total, htime_combine, hbcT_split, hbc0_split]

/-- Interior Euler--Lagrange equation for the co-state `P_t` (equation (10b)): if the integrated
Euler--Lagrange pairing vanishes against `δX(t, a) = t(T - t) R_EL(t, a)` for a continuous
residual `R_EL`, then `-Pdot t a = ∇_x (Σ : D_x² ψ_t(X_t(a))) - D_x² ψ_t(X_t(a)) β_t(X_t(a))`
everywhere on `[0, T] × ℝ^d`. -/
theorem eulerLagrange_P_of_action_stationary
    {T : ℝ} (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [ρ₀.IsOpenPosMeasure]
    (X Pdot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcont : Continuous (Function.uncurry fun t a ↦
      -Pdot t a -
        (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))))
    (hint_a : ∀ t ∈ Set.Icc 0 T, Integrable (fun a ↦
      (t * (T - t)) * inner ℝ
        (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))))
        (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))))) ρ₀)
    (hint_t : IntervalIntegrable (fun t ↦ ∫ a,
      (t * (T - t)) * inner ℝ
        (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))))
        (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))) ∂ρ₀) volume 0 T)
    (hstat : ∫ t in (0 : ℝ)..T, ∫ a,
      inner ℝ
        (-Pdot t a -
          (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
            matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))))
        ((t * (T - t)) •
          (-Pdot t a -
            (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
              matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))))) ∂ρ₀ = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ a,
      -Pdot t a =
        spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)) := by
  let R : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t a ↦
    -Pdot t a -
      (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
        matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))
  let g : ℝ → ℝ := fun t ↦ ∫ a, (t * (T - t)) * inner ℝ (R t a) (R t a) ∂ρ₀
  have hg_eq : ∫ t in (0 : ℝ)..T, g t = 0 := by
    have hcongr : ∀ t ∈ Set.uIcc 0 T,
        (∫ a, inner ℝ (R t a) ((t * (T - t)) • R t a) ∂ρ₀) = g t := by
      intro t _
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      dsimp only [g]
      rw [inner_smul_right]
    rw [← intervalIntegral.integral_congr hcongr]
    exact hstat
  have hg_nonneg : ∀ t ∈ Set.Ioc 0 T, 0 ≤ g t := by
    intro t ht
    refine integral_nonneg fun a ↦ ?_
    exact mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) real_inner_self_nonneg
  rw [intervalIntegral.integral_of_le hT.le] at hg_eq
  have hae_t : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), g t = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc hg_nonneg)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint_t)).mp hg_eq
  have hR_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ a, R t a = 0 := by
    intro t₀ ht₀ a₀
    by_contra hne
    have hpos0 : 0 < (t₀ * (T - t₀)) * inner ℝ (R t₀ a₀) (R t₀ a₀) :=
      mul_pos (mul_pos ht₀.1 (sub_pos.mpr ht₀.2)) (real_inner_self_pos.mpr hne)
    let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ (p.1 * (T - p.1)) * inner ℝ (R p.1 p.2) (R p.1 p.2)
    have hF_cont : Continuous F := by
      have hp1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 * (T - p.1)) :=
        continuous_fst.mul (continuous_const.sub continuous_fst)
      have hR_prod : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ R p.1 p.2) := hcont
      exact hp1.mul (hR_prod.inner hR_prod)
    have hev_nhds : ∀ᶠ p in 𝓝 (t₀, a₀), (0 : ℝ) < F p :=
      (continuousAt_const (y := (0 : ℝ))).eventually_lt hF_cont.continuousAt hpos0
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_nhds
    obtain ⟨P_t, hPt_nhds, P_a, hPa_nhds, hFP⟩ := hev_nhds
    have hPt_inter : {t : ℝ | P_t t} ∩ Set.Ioo (0 : ℝ) T ∈ 𝓝 t₀ :=
      Filter.inter_mem hPt_nhds (isOpen_Ioo.mem_nhds ht₀)
    obtain ⟨rt, hrt_pos, hrt_sub⟩ := Metric.mem_nhds_iff.mp hPt_inter
    obtain ⟨ra, hra_pos, hra_sub⟩ := Metric.mem_nhds_iff.mp hPa_nhds
    have hball_Ioc : Metric.ball t₀ rt ⊆ Set.Ioc (0 : ℝ) T :=
      fun t ht ↦ Set.Ioo_subset_Ioc_self (hrt_sub ht).2
    have hgt_pos : ∀ t ∈ Metric.ball t₀ rt, 0 < g t := by
      intro t ht
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) T := (hrt_sub ht).2
      have hnonneg_a : 0 ≤ fun a ↦ (t * (T - t)) * inner ℝ (R t a) (R t a) := fun a ↦
        mul_nonneg (mul_nonneg ht_Ioo.1.le (sub_nonneg.mpr ht_Ioo.2.le)) real_inner_self_nonneg
      rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg_a)
        (hint_a t (Set.Ioo_subset_Icc_self ht_Ioo))]
      have hsupp_sub : Metric.ball a₀ ra ⊆
          Function.support (fun a ↦ (t * (T - t)) * inner ℝ (R t a) (R t a)) := by
        intro a ha
        exact Function.mem_support.mpr (hFP (hrt_sub ht).1 (hra_sub ha)).ne'
      exact lt_of_lt_of_le (Metric.measure_ball_pos ρ₀ a₀ hra_pos) (measure_mono hsupp_sub)
    have hmeas_ball : 0 < (volume.restrict (Set.Ioc 0 T)) (Metric.ball t₀ rt) := by
      rw [Measure.restrict_apply' measurableSet_Ioc, Set.inter_eq_left.mpr hball_Ioc]
      exact Metric.measure_ball_pos volume t₀ hrt_pos
    have hex_zero : ∃ t ∈ Metric.ball t₀ rt, g t = 0 := by
      have hnot_ae : ¬ (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), t ∉ Metric.ball t₀ rt) := by
        intro h_ae
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h_ae
        have hzero : volume (Metric.ball t₀ rt ∩ Set.Ioc 0 T) = 0 := by
          simpa [Metric.ball] using h_ae
        rw [Measure.restrict_apply' measurableSet_Ioc] at hmeas_ball
        exact hmeas_ball.ne' hzero
      by_contra hall
      push Not at hall
      apply hnot_ae
      filter_upwards [hae_t] with t hgt ht_mem
      exact hall t ht_mem hgt
    obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ := hex_zero
    linarith [hgt_pos t₁ ht₁_mem]
  intro t ht a
  have hcont_a : Continuous (fun s : ℝ ↦ R s a) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed {s : ℝ | R s a = 0} := isClosed_eq hcont_a continuous_const
  have hsub_cl : Set.Icc (0 : ℝ) T ⊆ closure (Set.Ioo (0 : ℝ) T) := by
    rw [closure_Ioo hT.ne]
  have hmem : t ∈ {s : ℝ | R s a = 0} :=
    hclosed.closure_subset_iff.mpr (fun s hs ↦ hR_Ioo s hs a) (hsub_cl ht)
  exact sub_eq_zero.mp hmem

/-- Natural endpoint boundary conditions for the co-state `P_0 = ∇_x ψ_0(X_0)` and
`P_T = ∇_x ψ_T(X_T)` (equation (14)): when the endpoint boundary variation vanishes against
arbitrary continuous admissible perturbations `δX_0, δX_T`, the co-state coincides with the
spatial gradient of the boundary potentials `ψ_0, ψ_T`. -/
theorem naturalBC_of_action_stationary
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [ρ₀.IsOpenPosMeasure]
    (X₀ XT P₀ PT : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ₀ ψT : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcont0 : Continuous (fun a ↦ P₀ a - spatialGrad ψ₀ (X₀ a)))
    (hcontT : Continuous (fun a ↦ PT a - spatialGrad ψT (XT a)))
    (hint0 : Integrable (fun a ↦
      inner ℝ (P₀ a - spatialGrad ψ₀ (X₀ a)) (P₀ a - spatialGrad ψ₀ (X₀ a))) ρ₀)
    (hintT : Integrable (fun a ↦
      inner ℝ (PT a - spatialGrad ψT (XT a)) (PT a - spatialGrad ψT (XT a))) ρ₀)
    (hbc : ∀ δX₀ δXT : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Integrable (fun a ↦ inner ℝ (P₀ a - spatialGrad ψ₀ (X₀ a)) (δX₀ a)) ρ₀ →
      Integrable (fun a ↦ inner ℝ (PT a - spatialGrad ψT (XT a)) (δXT a)) ρ₀ →
      (∫ a, inner ℝ (PT a - spatialGrad ψT (XT a)) (δXT a) ∂ρ₀) -
        (∫ a, inner ℝ (P₀ a - spatialGrad ψ₀ (X₀ a)) (δX₀ a) ∂ρ₀) = 0) :
    (∀ a, P₀ a = spatialGrad ψ₀ (X₀ a)) ∧ (∀ a, PT a = spatialGrad ψT (XT a)) := by
  have hint_zero : Integrable
      (fun a : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (P₀ a - spatialGrad ψ₀ (X₀ a)) (0 : _)) ρ₀ := by
    simp
  have hint_zeroT : Integrable
      (fun a : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (PT a - spatialGrad ψT (XT a)) (0 : _)) ρ₀ := by
    simp
  have hT_zero : ∫ a, inner ℝ (PT a - spatialGrad ψT (XT a)) (PT a - spatialGrad ψT (XT a)) ∂ρ₀ =
      0 := by
    have h1 := hbc 0 (fun a ↦ PT a - spatialGrad ψT (XT a)) hint_zero hintT
    simpa using h1
  have h0_zero : ∫ a, inner ℝ (P₀ a - spatialGrad ψ₀ (X₀ a)) (P₀ a - spatialGrad ψ₀ (X₀ a)) ∂ρ₀ =
      0 := by
    have h1 := hbc (fun a ↦ P₀ a - spatialGrad ψ₀ (X₀ a)) 0 hint0 hint_zeroT
    simpa using h1
  refine ⟨fun a ↦ sub_eq_zero.mp (eq_zero_of_integral_norm_sq_eq_zero hcont0 hint0 h0_zero a),
    fun a ↦ sub_eq_zero.mp (eq_zero_of_integral_norm_sq_eq_zero hcontT hintT hT_zero a)⟩

end GateauxAndEulerLagrange

end Papers.arxiv_2603_30019
