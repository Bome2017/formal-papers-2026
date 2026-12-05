module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30487.KoopmanSpectral
public import PaperLib.Analysis.ODE.HyperbolicLinear

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Path-Integral Koopman Eigenfunctions and Characteristics-Inspired Basis

Section IV (lines 1363–1563) of Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman Filter"*
(`arXiv:2606.30487v1`).

## Main declarations

* `pair𝕜`, `pair𝕜_def`, `pair𝕜_apply`, `pair𝕜_real`, `IsLeftEigenvector`,
  `isLeftEigenvector_iff_pair𝕜`, `IsLinearPartPDE`, `isKoopmanGenEigenfunctionOn_linearSplit_iff`,
  `exp_neg_smul_pair𝕜_sub`, `eq_methodOfCharacteristics_of_isLinearPartPDE`
  (Subsection IV-A, Eqs. (69)–(71)).
* `isHurwitzStable_matCLM_sub_smul`, `exists_exp_abscissa_decay_matCLM`,
  `variation_of_constants_matCLM`, `exists_exp_decay_of_asymptoticallyStable`,
  `tendsto_exp_neg_mul_pair𝕜_Fn_zero`, `integrableOn_Ioi_pathIntegral_integrand`, `pathIntegralPhi`,
  `theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn`,
  `theorem4_pathIntegralPhi_isKoopmanGenEigenfunctionOn`, `charpoly_neg_root_iff`,
  `theorem4_antistable_isKoopmanEigenfunctionOn`
  (Theorem 7 `\label{theorem_pi}`, Eqs. (72)–(78), and Remark 8).
* `theorem5_saddle_pos_re`, `theorem5_saddle_pos_re_integral_Ioi`, `theorem5_saddle_neg_re`,
  `theorem5_saddle_neg_re_integral_Ioi`, `complex_eigenfunction_re_im`,
  `complex_genEigenfunction_re_im`, `pathIntegralPhi_re_im`
  (Assumption 7 `\label{assumption_saddle}`, Eq. (79); Theorem 9, Eqs. (80)–(82); Remark 10).
* `charBasisFn`, `charBasisFn_isBigO_sq`, `galerkinExpansion`, `galerkinLinearPDEResidual`,
  `galerkinLinearPDEResidual_eq_sum_add`, `isLinearPartPDE_galerkinExpansion_iff`,
  `galerkinExpansion_charBasisFn_isBigO_sq` (Subsection IV-B `\label{section_basisPI}`,
  Eqs. (83)–(85)).

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section IV
(lines 1363–1563): Subsection IV-A (`\label{section_pathintegral}`, Eqs. (69)–(82), Theorem 7
`\label{theorem_pi}`, Remark 8, Assumption 7 `\label{assumption_saddle}`, Theorem 9, and Remark 10)
and Subsection IV-B (`\label{section_basisPI}`, Eqs. (83)–(85)).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_30487

section PathIntegralEigenfunctions

private lemma ofReal_eq_algebraMap {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    (r : 𝕜) = algebraMap ℝ 𝕜 r :=
  (congrFun (RCLike.algebraMap_eq_ofReal (K := 𝕜)) r).symm

private lemma norm_exp_smul_rclike {𝕜 : Type*} [RCLike 𝕜] (t : ℝ) (lam : 𝕜) :
    ‖NormedSpace.exp (t • lam)‖ = Real.exp (t * RCLike.re lam) := by
  have hre (z : 𝕜) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
    have hm := NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜) (2 * RCLike.re z)
    rw [RCLike.algebraMap_eq_ofReal] at hm
    have hsq : ((‖NormedSpace.exp z‖ ^ 2 : ℝ) : 𝕜) = ((Real.exp (RCLike.re z) ^ 2 : ℝ) : 𝕜) := by
      push_cast; calc (‖NormedSpace.exp z‖ : 𝕜) ^ 2
          = NormedSpace.exp z * starRingEnd 𝕜 (NormedSpace.exp z) := (RCLike.mul_conj _).symm
        _ = NormedSpace.exp (z + starRingEnd 𝕜 z) := by
            rw [NormedSpace.map_exp (starRingEnd 𝕜) RCLike.continuous_conj z,
              ← NormedSpace.exp_add_of_commute (Commute.all _ _)]
        _ = ((NormedSpace.exp (2 * RCLike.re z) : ℝ) : 𝕜) := by
            rw [RCLike.add_conj, show 2 * (RCLike.re z : 𝕜) = ((2 * RCLike.re z : ℝ) : 𝕜) from by
              push_cast; rfl, ← hm]
        _ = (Real.exp (RCLike.re z) : 𝕜) ^ 2 := by
            rw [← Real.exp_eq_exp_ℝ, two_mul, Real.exp_add, ← sq]; push_cast; rfl
    nlinarith [RCLike.ofReal_injective hsq, norm_nonneg (NormedSpace.exp z),
      Real.exp_pos (RCLike.re z)]
  rw [hre, RCLike.smul_re]

private lemma hasDerivAt_exp_neg_smul_rclike {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) (τ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • lam))
      (NormedSpace.exp ((-τ) • lam) * (-lam)) τ := by
  simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const (-lam) τ

private lemma continuous_flow_eval {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hs : IsFlowOn f Ω s)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : Continuous (fun τ ↦ s τ x) :=
  continuous_iff_continuousAt.2 fun τ ↦ (hs.hasDerivAt τ hx).continuousAt

private lemma continuous_Fn_flow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) (hFn : ContinuousOn Fn Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : Continuous (fun τ ↦ Fn (s τ x)) :=
  hFn.comp_continuous (continuous_flow_eval hs hx) fun τ ↦ hs.mem τ hx

private lemma integrableOn_exp_mul_Ioi_of_neg {a c : ℝ} (ha : a < 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ioi c) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ (((Real.hasDerivAt_exp (a * t)).comp t
      ((hasDerivAt_id t).const_mul a)).const_mul a⁻¹).congr_deriv (by field_simp [ha.ne]))
    (fun _ _ ↦ (Real.exp_pos _).le)
    (by simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).const_mul a⁻¹)

private lemma isFlowOn_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) :
    IsFlowOn (fun y ↦ matCLM (-A) y + (-Fn y)) Ω (fun t y ↦ s (-t) y) :=
  isFlowOn_iff.2 ⟨fun t _ hx ↦ hs.mem (-t) hx, fun _ hx ↦ by simp [hs.map_zero hx],
    fun t₁ t₂ _ hx ↦ by simp only [neg_add_rev]; rw [add_comm (-t₂) (-t₁)]; exact hs.map_add _ _ hx,
    fun t _ hx ↦ ((hs.hasDerivAt (-t) hx).scomp t (hasDerivAt_neg t)).congr_deriv
      (by simp [matCLM_neg])⟩

/-! ### Linear–Nonlinear Split, Left Eigenvectors, and Method of Characteristics -/

section LinearSplitAndCharacteristics

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Continuous real-linear pairing `x ↦ ∑ i, w i * (x.ofLp i : 𝕜)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pair𝕜 (w : Fin n → 𝕜) : EuclideanSpace ℝ (Fin n) →L[ℝ] 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : Fin n, w i * (x.ofLp i : 𝕜)
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, ofReal_eq_algebraMap, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, ofReal_eq_algebraMap, map_mul, RingHom.id_apply,
          Algebra.smul_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }

/-- Definitional unfolding of `pair𝕜` as a function. -/
theorem pair𝕜_def (w : Fin n → 𝕜) :
    ⇑(pair𝕜 w) = fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, w i * (x.ofLp i : 𝕜) := rfl

@[simp, grind =]
theorem pair𝕜_apply (w : Fin n → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    pair𝕜 w x = ∑ i : Fin n, w i * (x.ofLp i : 𝕜) := rfl

/-- Over `ℝ`, `pair𝕜 w x` coincides with the Euclidean dot product `w ⬝ᵥ x.ofLp`. -/
theorem pair𝕜_real (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pair𝕜 w x = w ⬝ᵥ x.ofLp := rfl

private lemma pair𝕜_matCLM (w : Fin n → 𝕜) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pair𝕜 w (matCLM A x) = pair𝕜 (Matrix.vecMul w (A.map (algebraMap ℝ 𝕜))) x := by
  simp only [pair𝕜_apply, matCLM_ofLp, Matrix.mulVec, Matrix.vecMul, dotProduct,
    ofReal_eq_algebraMap, Matrix.map_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left eigenvector predicate `wᵀ A = λ wᵀ` over `[RCLike 𝕜]`. -/
def IsLeftEigenvector (w : Fin n → 𝕜) (A : Matrix (Fin n) (Fin n) ℝ) (lam : 𝕜) : Prop :=
  Matrix.vecMul w (A.map (algebraMap ℝ 𝕜)) = lam • w

@[simp, grind =]
theorem isLeftEigenvector_iff {w : Fin n → 𝕜} {A : Matrix (Fin n) (Fin n) ℝ} {lam : 𝕜} :
    IsLeftEigenvector w A lam ↔ Matrix.vecMul w (A.map (algebraMap ℝ 𝕜)) = lam • w := Iff.rfl

/-- `w` is a left eigenvector of `A` with eigenvalue `lam` iff `wᵀ(A x) = λ wᵀ x` for all `x`. -/
theorem isLeftEigenvector_iff_pair𝕜 {w : Fin n → 𝕜} {A : Matrix (Fin n) (Fin n) ℝ} {lam : 𝕜} :
    IsLeftEigenvector w A lam ↔
      ∀ x : EuclideanSpace ℝ (Fin n), pair𝕜 w (matCLM A x) = lam * pair𝕜 w x := by
  refine ⟨fun hw x ↦ ?_, fun h ↦ ?_⟩
  · rw [pair𝕜_matCLM, isLeftEigenvector_iff.mp hw]
    simp only [pair𝕜_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [isLeftEigenvector_iff]; funext j
    have hj := h (EuclideanSpace.single j 1); rw [pair𝕜_matCLM] at hj
    simpa [pair𝕜_apply, EuclideanSpace.single, PiLp.ofLp_single, ofReal_eq_algebraMap,
      smul_eq_mul] using hj

/-- Linear PDE (`\label{linearPDE}`, Eq. (70)):
`D h_λ(x)(A x + F_n(x)) - λ h_λ(x) + w_λᵀ F_n(x) = 0` on `Ω`. -/
def IsLinearPartPDE (A : Matrix (Fin n) (Fin n) ℝ)
    (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : Fin n → 𝕜) (lam : 𝕜) (hlam : EuclideanSpace ℝ (Fin n) → 𝕜) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ hlam x ∧
    fderiv ℝ hlam x (matCLM A x + Fn x) - lam * hlam x + pair𝕜 w (Fn x) = 0

@[simp, grind =]
theorem isLinearPartPDE_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : Fin n → 𝕜} {lam : 𝕜} {hlam : EuclideanSpace ℝ (Fin n) → 𝕜} :
    IsLinearPartPDE A Fn Ω w lam hlam ↔ ∀ x ∈ Ω, DifferentiableAt ℝ hlam x ∧
      fderiv ℝ hlam x (matCLM A x + Fn x) - lam * hlam x + pair𝕜 w (Fn x) = 0 := Iff.rfl

private lemma isLinearPartPDE_neg {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : Fin n → 𝕜} {lam : 𝕜} {hlam : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hpde : IsLinearPartPDE A Fn Ω w lam hlam) :
    IsLinearPartPDE (-A) (-Fn) Ω w (-lam) hlam := fun x hx ↦ by
  obtain ⟨hd, heq⟩ := hpde x hx
  refine ⟨hd, ?_⟩
  simp only [matCLM_neg, neg_apply, Pi.neg_apply, ← neg_add, map_neg, neg_mul]
  linear_combination -heq

section SplitPDE

variable {A : Matrix (Fin n) (Fin n) ℝ} {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {w : Fin n → 𝕜} {lam : 𝕜}

/-- Under `wᵀ A = λ wᵀ`, `ϕ(x) = wᵀ x + h_λ(x)` is a Koopman generator eigenfunction on `Ω` iff
`h_λ` solves `IsLinearPartPDE A Fn Ω w lam hlam`. -/
theorem isKoopmanGenEigenfunctionOn_linearSplit_iff {hlam : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hw : IsLeftEigenvector w A lam) :
    IsKoopmanGenEigenfunctionOn (fun x ↦ matCLM A x + Fn x) Ω lam
        (fun x ↦ pair𝕜 w x + hlam x) ↔ IsLinearPartPDE A Fn Ω w lam hlam := by
  rw [isKoopmanGenEigenfunctionOn_iff, isLinearPartPDE_iff]; refine forall₂_congr fun x _ ↦ ?_
  have hw_d := (pair𝕜 w).differentiableAt (x := x)
  have hd_iff : DifferentiableAt ℝ (fun y ↦ pair𝕜 w y + hlam y) x ↔ DifferentiableAt ℝ hlam x :=
    ⟨fun h ↦ (show (fun y ↦ (pair𝕜 w y + hlam y) - pair𝕜 w y) = hlam from
      funext fun y ↦ by ring) ▸ h.fun_sub hw_d, fun h ↦ hw_d.fun_add h⟩
  have hfd (hh : DifferentiableAt ℝ hlam x) :
      fderiv ℝ (fun y ↦ pair𝕜 w y + hlam y) x = pair𝕜 w + fderiv ℝ hlam x := by
    simpa [(pair𝕜 w).fderiv] using (hw_d.hasFDerivAt.fun_add hh.hasFDerivAt).fderiv
  refine ⟨fun ⟨hd, hgen⟩ ↦ ?_, fun ⟨hd, hpde⟩ ↦ ?_⟩
  · have hh := hd_iff.mp hd
    rw [koopmanGen_apply, hfd hh, add_apply, map_add, isLeftEigenvector_iff_pair𝕜.mp hw x] at hgen
    exact ⟨hh, by linear_combination hgen⟩
  · refine ⟨hd_iff.mpr hd, ?_⟩
    rw [koopmanGen_apply, hfd hd, add_apply, map_add, isLeftEigenvector_iff_pair𝕜.mp hw x]
    linear_combination hpde

/-- Integrating `d/dτ [exp(-τ λ) wᵀ s_τ(x)] = exp(-τ λ) wᵀ F_n(s_τ(x))` on `[0, t]`. -/
theorem exp_neg_smul_pair𝕜_sub (hs : IsFlowOn (fun x ↦ matCLM A x + Fn x) Ω s)
    (hw : IsLeftEigenvector w A lam) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (t : ℝ)
    (hint : IntervalIntegrable
      (fun τ ↦ NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x))) volume 0 t) :
    NormedSpace.exp ((-t) • lam) * pair𝕜 w (s t x) - pair𝕜 w x =
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x)) := by
  have hg : ∀ τ : ℝ, HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • lam) * pair𝕜 w (s r x))
      (NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x))) τ := fun τ ↦ by
    refine ((hasDerivAt_exp_neg_smul_rclike lam τ).mul
      ((pair𝕜 w).hasFDerivAt.comp_hasDerivAt τ (hs.hasDerivAt τ hx))).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [map_add, isLeftEigenvector_iff_pair𝕜.mp hw (s τ x)]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hg τ) hint]; simp [hs.map_zero hx]

/-- Finite-horizon method-of-characteristics identity (`\label{methodofcharacteristicsformula}`,
Eq. (71)). -/
theorem eq_methodOfCharacteristics_of_isLinearPartPDE
    (hs : IsFlowOn (fun x ↦ matCLM A x + Fn x) Ω s) {hlam : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hpde : IsLinearPartPDE A Fn Ω w lam hlam) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (t : ℝ)
    (hint : IntervalIntegrable
      (fun τ ↦ NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x))) volume 0 t) :
    hlam x = NormedSpace.exp ((-t) • lam) * hlam (s t x) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x)) := by
  let g : ℝ → 𝕜 := fun τ ↦ NormedSpace.exp ((-τ) • lam) * hlam (s τ x)
  have hg : ∀ τ : ℝ, HasDerivAt g (-(NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x)))) τ :=
    fun τ ↦ by
      obtain ⟨hd_h, hpde_τ⟩ := hpde (s τ x) (hs.mem τ hx)
      refine ((hasDerivAt_exp_neg_smul_rclike lam τ).mul
        (hd_h.hasFDerivAt.comp_hasDerivAt τ (hs.hasDerivAt τ hx))).congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [show fderiv ℝ hlam (s τ x) (matCLM A (s τ x) + Fn (s τ x)) =
        lam * hlam (s τ x) - pair𝕜 w (Fn (s τ x)) by linear_combination hpde_τ]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hg τ) hint.neg
  rw [intervalIntegral.integral_neg, show g 0 = hlam x by simp [g, hs.map_zero hx],
    show g t = NormedSpace.exp ((-t) • lam) * hlam (s t x) from rfl] at hftc
  linear_combination hftc

end SplitPDE

end LinearSplitAndCharacteristics

/-! ### Shifted Hurwitz Stability, Variation of Constants, and Grönwall Decay -/

section StabilityAndGronwall

variable {n : ℕ}

/-- If every complex root of `A.charpoly` has `Re z ≤ α_max < μ₀`, `matCLM A - μ₀ I` is Hurwitz. -/
theorem isHurwitzStable_matCLM_sub_smul (A : Matrix (Fin n) (Fin n) ℝ) {α_max μ₀ : ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max) (hμ₀ : α_max < μ₀) :
    (matCLM A - μ₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]; intro z hz
  have hmat : matCLM A = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A := by
    ext x i; simp [matCLM_apply, Matrix.mulVec, dotProduct]
  change ((matCLM A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) -
    μ₀ • 1).charpoly.aeval z = 0 at hz
  rw [LinearMap.charpoly_sub_smul, hmat, Matrix.charpoly_toEuclideanCLM, Polynomial.aeval_comp,
    map_add, Polynomial.aeval_X, Polynomial.aeval_C, RCLike.algebraMap_eq_ofReal] at hz
  have hre := hroots (z + (μ₀ : ℂ)) (by simpa using hz)
  rw [Complex.add_re, Complex.ofReal_re] at hre; linarith

/-- Spectral-abscissa operator exponential bound `‖exp (t • matCLM A)‖ ≤ K₀ * exp (μ₀ * t)`. -/
theorem exists_exp_abscissa_decay_matCLM (A : Matrix (Fin n) (Fin n) ℝ) {α_max μ₀ : ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max) (hμ₀ : α_max < μ₀) :
    ∃ K₀ > 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • matCLM A)‖ ≤ K₀ * Real.exp (μ₀ * t) := by
  let B := matCLM A - μ₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ := (isHurwitzStable_matCLM_sub_smul A hroots hμ₀).exists_exp_decay
  refine ⟨K₀, hK₀, fun t ht ↦ ?_⟩
  let +nondep : NormedAlgebra ℚ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := .restrictScalars ℚ ℝ _
  have hsplit : t • matCLM A =
      t • B + (t * μ₀) • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    simp only [B, smul_sub, smul_smul, ← ContinuousLinearMap.one_def]; abel
  have hexp_s : NormedSpace.exp ((t * μ₀) •
        (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
      Real.exp (μ₀ * t) • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      ← Real.exp_eq_exp_ℝ, mul_comm, Algebra.algebraMap_eq_smul_one]
  rw [hsplit, NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _), hexp_s,
    mul_smul_comm, mul_one, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hdecay t ht).trans (mul_le_of_le_one_right hK₀.le
    (Real.exp_le_one_iff.2 (by nlinarith)))) (Real.exp_pos _).le

/-- Duhamel / variation-of-constants formula for `x'(τ) = matCLM A (x τ) + g τ`. -/
theorem variation_of_constants_matCLM (A : Matrix (Fin n) (Fin n) ℝ)
    {g x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ∀ τ : ℝ, HasDerivAt x (matCLM A (x τ) + g τ) τ)
    (hg : Continuous g) (T₀ t : ℝ) :
    x t = NormedSpace.exp ((t - T₀) • matCLM A) (x T₀) +
      ∫ τ in T₀..t, NormedSpace.exp ((t - τ) • matCLM A) (g τ) := by
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ NormedSpace.exp ((t - τ) • matCLM A) (x τ)
  have hderiv : ∀ τ : ℝ, HasDerivAt u (NormedSpace.exp ((t - τ) • matCLM A) (g τ)) τ := fun τ ↦ by
    have hd_exp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • matCLM A))
        (-(NormedSpace.exp ((t - τ) • matCLM A) * matCLM A)) τ := by
      simpa [Function.comp_def, zero_sub] using (hasDerivAt_exp_smul_const (matCLM A) (t - τ)).scomp
        τ ((hasDerivAt_const τ t).sub (hasDerivAt_id τ))
    refine (hd_exp.clm_apply (hx τ)).congr_deriv ?_
    simp only [neg_apply, map_add, mul_apply_eq_comp]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    (((differentiable_exp_smul_const ℝ (matCLM A)).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply hg |>.intervalIntegrable T₀ t)
  rw [show u t = x t by simp [u], show u T₀ = NormedSpace.exp ((t - T₀) • matCLM A) (x T₀) from rfl]
    at hftc
  rw [hftc]; abel

/-- Grönwall exponential decay near an asymptotically stable equilibrium without `C¹`
Hartman-Grobman: `‖s t x‖ ≤ C * exp (μ₁ * t)` for sufficiently large `t ≥ T₀` (`α_max < μ₁`). -/
theorem exists_exp_decay_of_asymptoticallyStable {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) (hx : x ∈ Ω) {α_max μ₁ l δ K : ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max) (hαμ : α_max < μ₁)
    (hlim : Tendsto (fun t ↦ s t x) atTop (𝓝 0)) (hFn_cont : Continuous (fun t ↦ Fn (s t x)))
    (hl : 2 ≤ l) (hδ : 0 < δ) (hK : 0 ≤ K) (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ l) :
    ∃ T₀ ≥ 0, ∃ C > 0, ∀ t ≥ T₀, ‖s t x‖ ≤ C * Real.exp (μ₁ * t) := by
  let μ₀ := (α_max + μ₁) / 2; let ε := μ₁ - μ₀
  have hε : 0 < ε := by dsimp only [ε, μ₀]; linarith
  obtain ⟨K₀, hK₀, hmat_exp⟩ := exists_exp_abscissa_decay_matCLM A hroots (μ₀ := μ₀)
    (by dsimp only [μ₀]; linarith)
  let δ₁ := min δ (min 1 (ε / (K₀ * (K + 1))))
  have hδ₁ : 0 < δ₁ := lt_min hδ (lt_min one_pos (div_pos hε (by positivity)))
  obtain ⟨T_raw, hT_raw⟩ := (Metric.tendsto_atTop.mp hlim) δ₁ hδ₁
  set T₀ := max 0 T_raw
  have hs_small : ∀ τ ≥ T₀, ‖s τ x‖ ≤ δ₁ := fun τ hτ ↦ by
    simpa [dist_zero_right] using (hT_raw τ ((le_max_right 0 T_raw).trans hτ)).le
  have hFn_tail : ∀ τ ≥ T₀, ‖Fn (s τ x)‖ ≤ K * δ₁ ^ (l - 1) * ‖s τ x‖ := fun τ hτ ↦ by
    have hnorm := hs_small τ hτ; have hF := hFn_bound (s τ x) (hnorm.trans (min_le_left _ _))
    rcases eq_or_lt_of_le (norm_nonneg (s τ x)) with hz | hz
    · rw [← hz, Real.zero_rpow (by linarith)] at hF; simpa [← hz] using hF
    · rw [show l = (l - 1) + 1 by ring, Real.rpow_add_one hz.ne'] at hF
      exact (hF.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hz.le hnorm (by linarith)) hz.le) hK)).trans_eq (by ring)
  let Kg := K₀ * K * δ₁ ^ (l - 1)
  have hKg_le : Kg ≤ ε := by
    have hpow1 : δ₁ ^ (l - 1) ≤ δ₁ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hδ₁ ((min_le_right _ _).trans (min_le_left _ _))
        (by linarith : 1 ≤ l - 1)
    calc Kg ≤ K₀ * (K + 1) * δ₁ := by dsimp only [Kg]; gcongr; linarith
      _ ≤ K₀ * (K + 1) * (ε / (K₀ * (K + 1))) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = ε := by field_simp [show K₀ * (K + 1) ≠ 0 by positivity]
  let c := K₀ * Real.exp (-μ₀ * T₀) * ‖s T₀ x‖
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-μ₀ * t) * ‖s t x‖
  have hgr_ineq : ∀ t ≥ T₀, φ t ≤ c + Kg * ∫ τ in T₀..t, φ τ := fun t ht ↦ by
    have hvoc := variation_of_constants_matCLM A (g := fun τ ↦ Fn (s τ x))
      (x := fun τ ↦ s τ x) (fun τ ↦ hs.hasDerivAt τ hx) hFn_cont T₀ t
    have hint_mono : ∫ τ in T₀..t, ‖NormedSpace.exp ((t - τ) • matCLM A) (Fn (s τ x))‖ ≤
        ∫ τ in T₀..t, Kg * Real.exp (μ₀ * (t - τ)) * ‖s τ x‖ :=
      intervalIntegral.integral_mono_on ht ((((differentiable_exp_smul_const ℝ
        (matCLM A)).continuous.comp (continuous_const.sub continuous_id)).clm_apply
          hFn_cont).norm.intervalIntegrable T₀ t) (((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul
              (continuous_flow_eval hs hx).norm).intervalIntegrable T₀ t) fun τ hτ ↦
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hmat_exp (t - τ)
          (sub_nonneg.2 hτ.2)) (hFn_tail τ hτ.1) (norm_nonneg _) (by positivity))).trans_eq
            (by dsimp only [Kg]; ring)
    have hmul := mul_le_mul_of_nonneg_left ((hvoc ▸ norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hmat_exp (t - T₀) (sub_nonneg.2 ht)) (norm_nonneg _)))
      ((intervalIntegral.norm_integral_le_integral_norm ht).trans hint_mono)))
      (Real.exp_pos (-μ₀ * t)).le
    have h1 : Real.exp (-μ₀ * t) * (K₀ * Real.exp (μ₀ * (t - T₀)) * ‖s T₀ x‖) = c := by
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc K₀, ← Real.exp_add,
        show μ₀ * (t - T₀) + -μ₀ * t = -μ₀ * T₀ by ring]
    have h2 : Real.exp (-μ₀ * t) * (∫ τ in T₀..t, Kg * Real.exp (μ₀ * (t - τ)) * ‖s τ x‖) =
        Kg * ∫ τ in T₀..t, φ τ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [← mul_assoc, mul_left_comm (Real.exp (-μ₀ * t)) Kg, mul_assoc Kg, ← Real.exp_add,
          show -μ₀ * t + μ₀ * (t - τ) = -μ₀ * τ by ring]
    rw [mul_add, h1, h2] at hmul; exact hmul
  refine ⟨T₀, le_max_left _ _, (c + 1) * Real.exp (-ε * T₀), by positivity, fun t ht ↦ ?_⟩
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_flow_eval hs hx).norm).continuousOn (by positivity)
    (fun τ hτ ↦ hgr_ineq τ hτ.1) t ⟨ht, le_rfl⟩
  have hφ_le := hgr.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hKg_le (sub_nonneg.2 ht))) (Real.exp_pos _).le (by positivity))
  calc ‖s t x‖ = φ t * Real.exp (μ₀ * t) := by
        dsimp only [φ]
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
          show -μ₀ * t + μ₀ * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (c + 1) * Real.exp (ε * (t - T₀)) * Real.exp (μ₀ * t) :=
        mul_le_mul_of_nonneg_right hφ_le (Real.exp_pos _).le
    _ = (c + 1) * Real.exp (-ε * T₀) * Real.exp (μ₁ * t) := by
        rw [mul_assoc (c + 1), ← Real.exp_add, mul_assoc (c + 1), ← Real.exp_add]
        congr 2; dsimp only [ε]; ring

end StabilityAndGronwall

/-! ### Path-Integral Representation (Theorem 7 `\label{theorem_pi}` and Remark 8) -/

section Theorem4

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
  {A : Matrix (Fin n) (Fin n) ℝ} {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private lemma continuous_pathIntegral_integrand (w : Fin n → 𝕜) (lam : 𝕜)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : Continuous u) :
    Continuous fun t : ℝ ↦ NormedSpace.exp ((-t) • lam) * pair𝕜 w (u t) :=
  (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).mul
    ((pair𝕜 w).continuous.comp hu)

private lemma exists_tail_bound_pathIntegral {x : EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) (hx : x ∈ Ω) (w : Fin n → 𝕜) {lam : 𝕜}
    {α_max l δ K : ℝ} (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max)
    (hα_neg : α_max < 0) (hlim : Tendsto (fun t ↦ s t x) atTop (𝓝 0))
    (hFn_cont : Continuous (fun t ↦ Fn (s t x))) (hl : 2 ≤ l) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ l) (hspread : -(RCLike.re lam) + l * α_max < 0) :
    ∃ (T₁ M₀ rate : ℝ), 0 ≤ T₁ ∧ 0 ≤ M₀ ∧ rate < 0 ∧ ∀ t ≥ T₁,
      ‖NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))‖ ≤ M₀ * Real.exp (rate * t) := by
  let μ₁ := (α_max + min 0 (RCLike.re lam / l)) / 2; have hl_pos : 0 < l := by linarith
  have hα_lt_min : α_max < min 0 (RCLike.re lam / l) :=
    lt_min hα_neg ((lt_div_iff₀ hl_pos).2 (by linarith))
  have hrate : -(RCLike.re lam) + l * μ₁ < 0 := by
    have hlt : μ₁ < min 0 (RCLike.re lam / l) := by dsimp only [μ₁]; linarith
    have hdiv : μ₁ * l < RCLike.re lam :=
      (lt_div_iff₀ hl_pos).1 (hlt.trans_le (min_le_right _ _))
    linarith
  obtain ⟨T₀, hT₀, C, hC, hdecay⟩ := exists_exp_decay_of_asymptoticallyStable hs hx hroots
    (μ₁ := μ₁) (by dsimp only [μ₁]; linarith) hlim hFn_cont hl hδ hK hFn_bound
  obtain ⟨T_δ, hT_δ⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
  refine ⟨max T₀ T_δ, ‖pair𝕜 w‖ * K * C ^ l, -(RCLike.re lam) + l * μ₁,
    le_max_of_le_left hT₀, by positivity, hrate, fun t ht ↦ ?_⟩
  have htδ : ‖s t x‖ ≤ δ := by
    simpa [dist_zero_right] using (hT_δ t ((le_max_right T₀ T_δ).trans ht)).le
  have hrpow : ‖s t x‖ ^ l ≤ C ^ l * Real.exp ((l * μ₁) * t) :=
    (Real.rpow_le_rpow (norm_nonneg _) (hdecay t ((le_max_left T₀ T_δ).trans ht))
      hl_pos.le).trans_eq (by rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf)
  calc ‖NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))‖
      = ‖NormedSpace.exp ((-t) • lam)‖ * ‖pair𝕜 w (Fn (s t x))‖ := norm_mul _ _
    _ ≤ Real.exp (-t * RCLike.re lam) * (‖pair𝕜 w‖ * (K * (C ^ l * Real.exp ((l * μ₁) * t)))) := by
        rw [norm_exp_smul_rclike]; gcongr
        exact ((pair𝕜 w).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hFn_bound (s t x) htδ).trans (by gcongr)) (norm_nonneg _))
    _ = ‖pair𝕜 w‖ * K * C ^ l * (Real.exp (-t * RCLike.re lam) * Real.exp ((l * μ₁) * t)) := by
        ring
    _ = ‖pair𝕜 w‖ * K * C ^ l * Real.exp ((-(RCLike.re lam) + l * μ₁) * t) := by
        rw [← Real.exp_add]; ring_nf

/-- Exponential tail convergence (`\label{assumeconvergence}`, Eq. (75)):
`exp(-λ t) wᵀ F_n(s_t(x)) → 0` as `t → ∞`. -/
theorem tendsto_exp_neg_mul_pair𝕜_Fn_zero {x : EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) (hx : x ∈ Ω) (w : Fin n → 𝕜) {lam : 𝕜}
    {α_max l δ K : ℝ} (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max)
    (hα_neg : α_max < 0) (hlim : Tendsto (fun t ↦ s t x) atTop (𝓝 0))
    (hFn_cont : Continuous (fun t ↦ Fn (s t x))) (hl : 2 ≤ l) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ l) (hspread : -(RCLike.re lam) + l * α_max < 0) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))) atTop (𝓝 0) := by
  obtain ⟨T₁, M₀, rate, _, _, hrate, hbound⟩ := exists_tail_bound_pathIntegral hs hx w
    hroots hα_neg hlim hFn_cont hl hδ hK hFn_bound hspread
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hrate)).const_mul M₀)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_ge_atTop T₁ |>.mono hbound)

/-- Integrability of `t ↦ exp(-λ t) wᵀ F_n(s_t(x))` on `(0, ∞)` under `-(Re λ) + l α_max < 0`. -/
theorem integrableOn_Ioi_pathIntegral_integrand {x : EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) (hx : x ∈ Ω) (w : Fin n → 𝕜) {lam : 𝕜}
    {α_max l δ K : ℝ} (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max)
    (hα_neg : α_max < 0) (hlim : Tendsto (fun t ↦ s t x) atTop (𝓝 0))
    (hFn_cont : Continuous (fun t ↦ Fn (s t x))) (hl : 2 ≤ l) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ l) (hspread : -(RCLike.re lam) + l * α_max < 0) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))) (Ioi 0) := by
  obtain ⟨T₁, M₀, rate, _, _, hrate, hbound⟩ := exists_tail_bound_pathIntegral hs hx w
    hroots hα_neg hlim hFn_cont hl hδ hK hFn_bound hspread
  have hf_cont := continuous_pathIntegral_integrand w lam hFn_cont
  have hint2 : IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x)))
      (Ioi T₁) := ((integrableOn_exp_mul_Ioi_of_neg hrate).const_mul M₀).mono'
    hf_cont.aestronglyMeasurable.restrict
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hbound t ht.le)
  exact ((hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hint2).mono_set
    fun t ht ↦ (le_or_gt t T₁).imp (fun h ↦ ⟨ht, h⟩) id

/-- Infinite-horizon path-integral Koopman eigenfunction formula (`\label{formulaeigenfunction}`,
Eq. (74)). -/
noncomputable def pathIntegralPhi (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : Fin n → 𝕜) (lam : 𝕜) (x : EuclideanSpace ℝ (Fin n)) : 𝕜 :=
  pair𝕜 w x + ∫ t in Ioi (0 : ℝ), NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))

@[simp, grind =]
theorem pathIntegralPhi_apply (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (w : Fin n → 𝕜) (lam : 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) :
    pathIntegralPhi Fn s w lam x = pair𝕜 w x +
      ∫ t in Ioi (0 : ℝ), NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x)) := rfl

private lemma integral_Ioi_shift_sub_interval {g : ℝ → 𝕜} {t : ℝ}
    (hg_cont : Continuous g) (hg0 : IntegrableOn g (Ioi 0)) :
    ∫ τ in Ioi (0 : ℝ), g (τ + t) = (∫ u in Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..t, g u := by
  have hshift : ∫ τ in Ioi (0 : ℝ), g (τ + t) = ∫ u in Ioi t, g u := by
    rw [show Ioi (0 : ℝ) = (fun τ : ℝ ↦ τ + t) ⁻¹' Ioi t by ext τ; simp]
    exact (measurePreserving_add_right volume t).setIntegral_preimage_emb
      (measurableEmbedding_addRight t) g (Ioi t)
  rw [hshift]; rcases le_total 0 t with ht | ht
  · linear_combination
      intervalIntegral.integral_interval_add_Ioi hg0 (hg0.mono_set (Ioi_subset_Ioi ht))
  · have hIoc : IntegrableOn g (Ioc t 0) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIoit : IntegrableOn g (Ioi t) :=
      (hIoc.union hg0).mono_set fun u hu ↦ (le_or_gt u 0).imp (fun h ↦ ⟨hu, h⟩) id
    have hadd := intervalIntegral.integral_interval_add_Ioi hIoit hg0
    rw [intervalIntegral.integral_symm 0 t] at hadd; linear_combination -hadd

/-- **Theorem 7:** Under asymptotic stability on `Ω` and
`-(Re λ) + l α_max < 0`, `pathIntegralPhi Fn s w lam` is a Koopman eigenfunction on `Ω`. -/
theorem theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) {w : Fin n → 𝕜} {lam : 𝕜}
    (hw : IsLeftEigenvector w A lam) {α_max l δ K : ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max) (hα_neg : α_max < 0)
    (hstab : ∀ x ∈ Ω, Tendsto (fun t ↦ s t x) atTop (𝓝 0)) (hFn_cont : ContinuousOn Fn Ω)
    (hl : 2 ≤ l) (hδ : 0 < δ) (hK : 0 ≤ K) (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ l)
    (hspread : -(RCLike.re lam) + l * α_max < 0) :
    IsKoopmanEigenfunctionOn s Ω lam (pathIntegralPhi Fn s w lam) := by
  rw [isKoopmanEigenfunctionOn_iff]; intro t x hx
  let g : ℝ → 𝕜 := fun u ↦ NormedSpace.exp ((-u) • lam) * pair𝕜 w (Fn (s u x))
  have hg_cont := continuous_pathIntegral_integrand w lam (continuous_Fn_flow hs hFn_cont hx)
  have hg0 := integrableOn_Ioi_pathIntegral_integrand hs hx w hroots hα_neg (hstab x hx)
    (continuous_Fn_flow hs hFn_cont hx) hl hδ hK hFn_bound hspread
  have hshift_eq : (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ (s t x)))) =
      fun τ ↦ NormedSpace.exp (t • lam) * g (τ + t) := funext fun τ ↦ by
    dsimp only [g]; rw [← hs.map_add τ t hx, ← mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.all _ _), ← add_smul]; congr 2; ring_nf
  have hchar := exp_neg_smul_pair𝕜_sub hs hw hx t (hg_cont.intervalIntegrable 0 t)
  have hIoi_t : ∫ τ in Ioi (0 : ℝ), NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ (s t x))) =
      NormedSpace.exp (t • lam) * ((∫ u in Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..t, g u) := by
    rw [hshift_eq, integral_const_mul, integral_Ioi_shift_sub_interval hg_cont hg0]
  have hcancel : NormedSpace.exp (t • lam) * NormedSpace.exp ((-t) • lam) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), ← add_smul, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero]
  rw [pathIntegralPhi_apply, pathIntegralPhi_apply, hIoi_t, ← hchar,
    ← show NormedSpace.exp (t • lam) = NormedSpace.exp (lam * (t : 𝕜)) from by
      rw [Algebra.smul_def, RCLike.algebraMap_eq_ofReal, mul_comm]]
  linear_combination -(pair𝕜 w (s t x) * hcancel)

/-- Differentiable `pathIntegralPhi` is a generator eigenfunction solving `IsLinearPartPDE`. -/
theorem theorem4_pathIntegralPhi_isKoopmanGenEigenfunctionOn
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) {w : Fin n → 𝕜} {lam : 𝕜}
    (hw : IsLeftEigenvector w A lam) {α_max l δ K : ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ α_max) (hα_neg : α_max < 0)
    (hstab : ∀ x ∈ Ω, Tendsto (fun t ↦ s t x) atTop (𝓝 0)) (hFn_cont : ContinuousOn Fn Ω)
    (hl : 2 ≤ l) (hδ : 0 < δ) (hK : 0 ≤ K) (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ l)
    (hspread : -(RCLike.re lam) + l * α_max < 0)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ (pathIntegralPhi Fn s w lam) x) :
    IsKoopmanGenEigenfunctionOn (fun x ↦ matCLM A x + Fn x) Ω lam (pathIntegralPhi Fn s w lam) ∧
      IsLinearPartPDE A Fn Ω w lam
        (fun x ↦ ∫ t in Ioi (0 : ℝ), NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))) :=
  have hgen := (theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn hs hw hroots hα_neg hstab
    hFn_cont hl hδ hK hFn_bound hspread).isKoopmanGenEigenfunctionOn hs hdiff
  ⟨hgen, (isKoopmanGenEigenfunctionOn_linearSplit_iff hw).mp hgen⟩

/-- Spectral root correspondence under negation: `z` is a root of `(-A).charpoly` iff `-z` of
`A.charpoly`. -/
theorem charpoly_neg_root_iff (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    Polynomial.aeval z (-A).charpoly = 0 ↔ Polynomial.aeval (-z) A.charpoly = 0 := by
  have hmap (M : Matrix (Fin n) (Fin n) ℝ) (v : ℂ) :
      Polynomial.aeval v M.charpoly = (Matrix.scalar (Fin n) v - M.map (algebraMap ℝ ℂ)).det := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  rw [hmap (-A) z, hmap A (-z), show Matrix.scalar (Fin n) z - (-A).map (algebraMap ℝ ℂ) =
    -(Matrix.scalar (Fin n) (-z) - A.map (algebraMap ℝ ℂ)) from by
      rw [map_neg (Matrix.scalar (Fin n)), Matrix.map_neg _ (map_neg _)]; abel,
    Matrix.det_neg, mul_eq_zero]
  simp [pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)]

/-- **Anti-stable remark (line 1473):** time reversal gives a backward path-integral
eigenfunction on `Ω` when `-A` is Hurwitz stable and backward orbits tend to `0`. -/
theorem theorem4_antistable_isKoopmanEigenfunctionOn
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) {w : Fin n → 𝕜} {lam : 𝕜}
    (hw : IsLeftEigenvector w A lam) {α_max l δ K : ℝ}
    (hroots_neg : ∀ z : ℂ, Polynomial.aeval z (-A).charpoly = 0 → z.re ≤ α_max)
    (hα_neg : α_max < 0) (hstab_neg : ∀ x ∈ Ω, Tendsto (fun t ↦ s t x) atBot (𝓝 0))
    (hFn_cont : ContinuousOn Fn Ω) (hl : 2 ≤ l) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ l) (hspread : RCLike.re lam + l * α_max < 0) :
    IsKoopmanEigenfunctionOn s Ω lam (fun x ↦ pair𝕜 w x -
      ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • lam) * pair𝕜 w (Fn (s (-t) x))) := by
  have hw_rev : IsLeftEigenvector w (-A) (-lam) := by
    rw [isLeftEigenvector_iff] at hw ⊢
    rw [Matrix.map_neg _ (map_neg _), Matrix.vecMul_neg, hw, neg_smul]
  have heig_rev := theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn (isFlowOn_neg hs) hw_rev
    hroots_neg hα_neg (fun x hx ↦ (hstab_neg x hx).comp tendsto_neg_atTop_atBot)
    hFn_cont.neg hl hδ hK (fun z hz ↦ by rw [norm_neg]; exact hFn_bound z hz)
    (by simpa [map_neg, neg_neg] using hspread)
  have hphi_eq : pathIntegralPhi (fun y ↦ -Fn y) (fun t x ↦ s (-t) x) w (-lam) = fun x ↦ pair𝕜 w x -
      ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • lam) * pair𝕜 w (Fn (s (-t) x)) := funext fun x ↦ by
    rw [pathIntegralPhi_apply]; simp_rw [show ∀ t : ℝ, NormedSpace.exp ((-t) • (-lam)) *
      pair𝕜 w (-Fn (s (-t) x)) = -(NormedSpace.exp (t • lam) * pair𝕜 w (Fn (s (-t) x))) from
      fun t ↦ by simp [map_neg, mul_neg], integral_neg, sub_eq_add_neg]
  rw [hphi_eq, isKoopmanEigenfunctionOn_iff] at heig_rev; rw [isKoopmanEigenfunctionOn_iff]
  intro t x hx; simpa [neg_neg, neg_mul, mul_neg] using heig_rev (-t) x hx

end Theorem4

/-! ### Saddle Equilibria (Theorem 9) and Complex Real/Imaginary Splitting (Remark 10) -/

section Theorem5AndComplex

section Saddle

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
  {A : Matrix (Fin n) (Fin n) ℝ} {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {w : Fin n → 𝕜} {lam : 𝕜} {hlam : EuclideanSpace ℝ (Fin n) → 𝕜} {M : ℝ}

private lemma tendsto_saddle_rem (hbdd : ∀ y ∈ Ω, ‖hlam y‖ ≤ M)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : ∀ T, u T ∈ Ω) (hlam_pos : 0 < RCLike.re lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun T : ℝ ↦ pair𝕜 w x + (hlam x - NormedSpace.exp ((-1 * T) • lam) * hlam (u T)))
      atTop (𝓝 (pair𝕜 w x + hlam x)) := by
  have hrem_exp : Tendsto (fun T : ℝ ↦ Real.exp (-RCLike.re lam * T) * M) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))).mul_const M
  have hrem : Tendsto (fun T : ℝ ↦ NormedSpace.exp ((-1 * T) • lam) * hlam (u T)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hrem_exp (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun T ↦ by
        rw [norm_mul, norm_exp_smul_rclike, show (-1 * T) * RCLike.re lam = -RCLike.re lam * T by
          ring]
        exact mul_le_mul_of_nonneg_left (hbdd (u T) (hu T)) (Real.exp_pos _).le)
  simpa only [sub_zero] using (tendsto_const_nhds.sub hrem).const_add (pair𝕜 w x)

/-- **Theorem 9 (`0 < Re λ`, Eq. (80) `\label{saddle_eigenfunctionformula}`):** If `h_λ` solves
`IsLinearPartPDE` and is bounded on `Ω`, then
`wᵀ x + ∫₀^T exp(-λ τ) wᵀ F_n(s_τ(x)) dτ → wᵀ x + h_λ(x)` as `T → ∞`. -/
theorem theorem5_saddle_pos_re (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s)
    (hpde : IsLinearPartPDE A Fn Ω w lam hlam) (hFn_cont : ContinuousOn Fn Ω)
    (hbdd : ∀ y ∈ Ω, ‖hlam y‖ ≤ M) (hlam_pos : 0 < RCLike.re lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    Tendsto (fun T : ℝ ↦ pair𝕜 w x +
      ∫ τ in (0 : ℝ)..T, NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x)))
      atTop (𝓝 (pair𝕜 w x + hlam x)) := by
  rw [show (fun T : ℝ ↦ pair𝕜 w x +
      ∫ τ in (0 : ℝ)..T, NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x))) =
      fun T : ℝ ↦ pair𝕜 w x + (hlam x - NormedSpace.exp ((-1 * T) • lam) * hlam (s T x)) from
    funext fun T ↦ by
      simp only [neg_one_mul]
      have hchar := eq_methodOfCharacteristics_of_isLinearPartPDE hs hpde hx T
        ((continuous_pathIntegral_integrand w lam
          (continuous_Fn_flow hs hFn_cont hx)).intervalIntegrable 0 T)
      linear_combination -hchar]
  exact tendsto_saddle_rem hbdd (fun T ↦ hs.mem T hx) hlam_pos x

/-- Improper `Ioi 0` integral form of `theorem5_saddle_pos_re` when integrable on `(0, ∞)`. -/
theorem theorem5_saddle_pos_re_integral_Ioi (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s)
    (hpde : IsLinearPartPDE A Fn Ω w lam hlam) (hbdd : ∀ y ∈ Ω, ‖hlam y‖ ≤ M)
    (hlam_pos : 0 < RCLike.re lam) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hint : IntegrableOn
      (fun τ ↦ NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x))) (Ioi 0)) :
    pair𝕜 w x + hlam x = pair𝕜 w x +
      ∫ τ in Ioi (0 : ℝ), NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x)) := by
  have hev : (fun T : ℝ ↦ pair𝕜 w x +
      ∫ τ in (0 : ℝ)..T, NormedSpace.exp ((-τ) • lam) * pair𝕜 w (Fn (s τ x))) =ᶠ[atTop]
      fun T : ℝ ↦ pair𝕜 w x + (hlam x - NormedSpace.exp ((-1 * T) • lam) * hlam (s T x)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; simp only [neg_one_mul]
    have hchar := eq_methodOfCharacteristics_of_isLinearPartPDE hs hpde hx T
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hint.mono_set Ioc_subset_Ioi_self))
    linear_combination -hchar
  exact tendsto_nhds_unique
    ((tendsto_saddle_rem hbdd (fun T ↦ hs.mem T hx) hlam_pos x).congr' hev.symm)
    ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_add (pair𝕜 w x))

/-- **Theorem 9 (`Re λ < 0`, Eq. (81) `\label{saddle_eigenfunctionformula2}`):** If `h_λ` solves
`IsLinearPartPDE` and is bounded on `Ω`, then
`wᵀ x - ∫₀^Θ exp(λ θ) wᵀ F_n(s_{-θ}(x)) dθ → wᵀ x + h_λ(x)` as `Θ → ∞`. -/
theorem theorem5_saddle_neg_re (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s)
    (hpde : IsLinearPartPDE A Fn Ω w lam hlam) (hFn_cont : ContinuousOn Fn Ω)
    (hbdd : ∀ y ∈ Ω, ‖hlam y‖ ≤ M) (hlam_neg : RCLike.re lam < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    Tendsto (fun Θ : ℝ ↦ pair𝕜 w x -
      ∫ θ in (0 : ℝ)..Θ, NormedSpace.exp (θ • lam) * pair𝕜 w (Fn (s (-θ) x)))
      atTop (𝓝 (pair𝕜 w x + hlam x)) := by
  have hpos := theorem5_saddle_pos_re (isFlowOn_neg hs) (isLinearPartPDE_neg hpde)
    hFn_cont.neg hbdd (by rw [map_neg]; linarith) hx
  rwa [show (fun Θ : ℝ ↦ pair𝕜 w x + ∫ θ in (0 : ℝ)..Θ,
        NormedSpace.exp ((-θ) • (-lam)) * pair𝕜 w (-Fn (s (-θ) x))) =
      fun Θ : ℝ ↦ pair𝕜 w x -
        ∫ θ in (0 : ℝ)..Θ, NormedSpace.exp (θ • lam) * pair𝕜 w (Fn (s (-θ) x)) from
    funext fun Θ ↦ by simp_rw [show ∀ θ : ℝ, NormedSpace.exp ((-θ) • (-lam)) *
      pair𝕜 w (-Fn (s (-θ) x)) = -(NormedSpace.exp (θ • lam) * pair𝕜 w (Fn (s (-θ) x))) from
      fun θ ↦ by simp [map_neg, mul_neg], intervalIntegral.integral_neg, sub_eq_add_neg]] at hpos

/-- Improper `Ioi 0` integral form of `theorem5_saddle_neg_re` when integrable on `(0, ∞)`. -/
theorem theorem5_saddle_neg_re_integral_Ioi (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s)
    (hpde : IsLinearPartPDE A Fn Ω w lam hlam) (hbdd : ∀ y ∈ Ω, ‖hlam y‖ ≤ M)
    (hlam_neg : RCLike.re lam < 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hint : IntegrableOn
      (fun θ ↦ NormedSpace.exp (θ • lam) * pair𝕜 w (Fn (s (-θ) x))) (Ioi 0)) :
    pair𝕜 w x + hlam x = pair𝕜 w x -
      ∫ θ in Ioi (0 : ℝ), NormedSpace.exp (θ • lam) * pair𝕜 w (Fn (s (-θ) x)) := by
  have hi : (fun θ : ℝ ↦ NormedSpace.exp ((-θ) • (-lam)) * pair𝕜 w (-Fn (s (-θ) x))) =
      fun θ : ℝ ↦ -(NormedSpace.exp (θ • lam) * pair𝕜 w (Fn (s (-θ) x))) := funext fun θ ↦ by
    simp [map_neg, mul_neg]
  have hpos := theorem5_saddle_pos_re_integral_Ioi (isFlowOn_neg hs) (isLinearPartPDE_neg hpde)
    hbdd (by rw [map_neg]; linarith) hx (by rw [hi]; exact hint.neg)
  rwa [hi, integral_neg, ← sub_eq_add_neg] at hpos

end Saddle

section ComplexSplit

variable {n : ℕ}

/-- **Complex-eigenvalue remark (line 1516, flow form):** real and imaginary parts satisfy the
coupled damped oscillatory evolution. -/
theorem complex_eigenfunction_re_im {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℂ} {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : IsKoopmanEigenfunctionOn s Ω lam ϕ) (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (ϕ (s t x)).re = Real.exp (lam.re * t) *
        (Real.cos (lam.im * t) * (ϕ x).re - Real.sin (lam.im * t) * (ϕ x).im) ∧
      (ϕ (s t x)).im = Real.exp (lam.re * t) *
        (Real.sin (lam.im * t) * (ϕ x).re + Real.cos (lam.im * t) * (ϕ x).im) := by
  have heig := (isKoopmanEigenfunctionOn_complex_iff.mp hϕ) t x hx
  have hsplit : lam * (t : ℂ) = ((lam.re * t : ℝ) : ℂ) + ((lam.im * t : ℝ) : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  have hre : (Complex.exp (lam * (t : ℂ))).re = Real.exp (lam.re * t) * Real.cos (lam.im * t) := by
    rw [hsplit, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  have him : (Complex.exp (lam * (t : ℂ))).im = Real.exp (lam.re * t) * Real.sin (lam.im * t) := by
    rw [hsplit, Complex.exp_add, Complex.mul_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  exact ⟨by rw [heig, Complex.mul_re, hre, him]; ring,
    by rw [heig, Complex.mul_im, hre, him]; ring⟩

/-- **Complex-eigenvalue remark (line 1516, generator form):** real and imaginary parts satisfy
the coupled `2 × 2` real generator system. -/
theorem complex_genEigenfunction_re_im {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℂ} {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : IsKoopmanGenEigenfunctionOn f Ω lam ϕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fun y ↦ (ϕ y).re) x ∧ DifferentiableAt ℝ (fun y ↦ (ϕ y).im) x ∧
      koopmanGen f (fun y ↦ (ϕ y).re) x = lam.re * (ϕ x).re - lam.im * (ϕ x).im ∧
      koopmanGen f (fun y ↦ (ϕ y).im) x = lam.im * (ϕ x).re + lam.re * (ϕ x).im := by
  obtain ⟨hd, hgen⟩ := (isKoopmanGenEigenfunctionOn_iff.mp hϕ) x hx
  have hre : HasFDerivAt (fun y ↦ (ϕ y).re) (Complex.reCLM.comp (fderiv ℝ ϕ x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt
  have him : HasFDerivAt (fun y ↦ (ϕ y).im) (Complex.imCLM.comp (fderiv ℝ ϕ x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt
  rw [koopmanGen_apply] at hgen
  refine ⟨hre.differentiableAt, him.differentiableAt, ?_, ?_⟩
  · rw [koopmanGen_apply, hre.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hgen,
      Complex.mul_re]
  · rw [koopmanGen_apply, him.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, hgen,
      Complex.mul_im]; ring

/-- Real and imaginary part decomposition of `pathIntegralPhi` over `ℂ`. -/
theorem pathIntegralPhi_re_im {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w : Fin n → ℂ} {lam : ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hint : IntegrableOn
      (fun t : ℝ ↦ NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))) (Ioi 0)) :
    (pathIntegralPhi Fn s w lam x).re = (pair𝕜 w x).re +
        ∫ t in Ioi (0 : ℝ), (NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))).re ∧
      (pathIntegralPhi Fn s w lam x).im = (pair𝕜 w x).im +
        ∫ t in Ioi (0 : ℝ), (NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))).im := by
  rw [pathIntegralPhi_apply, Complex.add_re, Complex.add_im]
  have hre := (Complex.reCLM.integral_comp_comm hint).symm
  have him := (Complex.imCLM.integral_comp_comm hint).symm
  simp only [Complex.reCLM_apply] at hre; simp only [Complex.imCLM_apply] at him
  exact ⟨by rw [hre], by rw [him]⟩

end ComplexSplit

end Theorem5AndComplex

/-! ### Subsection IV-B: Characteristics-Inspired Basis and Galerkin Linear PDE Residual -/

section CharacteristicsBasis

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Finite-horizon characteristics-inspired basis function (`\label{stepsintegration}`, Eq. (84)):
`ψ_k^λ(x) = ∫₀^Δ exp(-λ t) wᵀ F_n(s_t(x)) dt`. -/
noncomputable def charBasisFn (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : Fin n → 𝕜) (lam : 𝕜) (Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 𝕜 :=
  ∫ t in (0 : ℝ)..Δ, NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))

@[simp, grind =]
theorem charBasisFn_apply (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : Fin n → 𝕜) (lam : 𝕜) (Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    charBasisFn Fn s w lam Δ x =
      ∫ t in (0 : ℝ)..Δ, NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x)) := rfl

private lemma flow_gronwall_on_Icc {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s) (hx : x ∈ Ω) (hFn_cont : ContinuousOn Fn Ω)
    {T L δ : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ t ∈ Icc 0 T, ‖s t x‖ ≤ δ → ‖matCLM A (s t x) + Fn (s t x)‖ ≤ L * ‖s t x‖)
    (hball : ∀ t ∈ Icc 0 T, ‖s t x‖ ≤ δ) : ∀ t ∈ Icc 0 T, ‖s t x‖ ≤ ‖x‖ * Real.exp (L * t) := by
  have hc : Continuous fun τ ↦ matCLM A (s τ x) + Fn (s τ x) :=
    ((matCLM A).continuous.comp (continuous_flow_eval hs hx)).add
      (continuous_Fn_flow hs hFn_cont hx)
  intro t ht
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral
    (continuous_flow_eval hs hx).norm.continuousOn hL (fun u hu ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hs.hasDerivAt τ hx) (hc.intervalIntegrable 0 u)
      rw [hs.map_zero hx] at hftc
      have hsu : s u x = x + ∫ τ in (0 : ℝ)..u, matCLM A (s τ x) + Fn (s τ x) := by rw [hftc]; abel
      calc ‖s u x‖ ≤ ‖x‖ + ‖∫ τ in (0 : ℝ)..u, matCLM A (s τ x) + Fn (s τ x)‖ :=
            hsu ▸ norm_add_le _ _
        _ ≤ ‖x‖ + ∫ τ in (0 : ℝ)..u, L * ‖s τ x‖ := by
            gcongr; exact (intervalIntegral.norm_integral_le_integral_norm hu.1).trans
              (intervalIntegral.integral_mono_on hu.1 (hc.norm.intervalIntegrable 0 u)
                ((continuous_const.mul (continuous_flow_eval hs hx).norm).intervalIntegrable 0 u)
                fun τ hτ ↦ hstep τ ⟨hτ.1, hτ.2.trans hu.2⟩ (hball τ ⟨hτ.1, hτ.2.trans hu.2⟩))
        _ = ‖x‖ + L * ∫ τ in (0 : ℝ)..u, ‖s τ x‖ := by
            rw [intervalIntegral.integral_const_mul]) t ht

/-- **Quadratic vanishing near the origin (Subsection IV-B):** `ψ_k^λ(x) = O(‖x‖²)` as `x → 0`. -/
theorem charBasisFn_isBigO_sq {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s)
    (hΩ : Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n))) (hFn_cont : ContinuousOn Fn Ω)
    (w : Fin n → 𝕜) (lam : 𝕜) {Δ δ K : ℝ} (hΔ : 0 ≤ Δ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ K * ‖z‖ ^ 2) :
    charBasisFn Fn s w lam Δ =O[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun x ↦ ‖x‖ ^ 2 := by
  let L := ‖matCLM A‖ + K * δ; have hL : 0 ≤ L := by positivity
  let r₁ := (δ / 2) * Real.exp (-(L * Δ))
  let C := Δ * Real.exp (|RCLike.re lam| * Δ) * ‖pair𝕜 w‖ * K * Real.exp (2 * L * Δ)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds 0 (by positivity : 0 < r₁), hΩ] with x hx_ball hx
  have hx_lt : ‖x‖ < δ * Real.exp (-(L * Δ)) :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball : ‖x‖ ≤ r₁).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))
  have hstep : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ δ → ‖matCLM A z + Fn z‖ ≤ L * ‖z‖ :=
    fun z hz ↦ ((norm_add_le _ _).trans (add_le_add ((matCLM A).le_opNorm z)
      (hFn_bound z hz))).trans (by dsimp only [L]; rw [add_mul, sq, mul_assoc]; gcongr)
  have hstay : ∀ t ∈ Icc 0 Δ, ‖s t x‖ ≤ δ := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 Δ | δ ≤ ‖s t x‖}
    have hSbdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_le continuous_const (continuous_flow_eval hs hx).norm))
      fun _ ht ↦ ht.1
    obtain ⟨t, ht_m, hg⟩ := hnot; set t₀ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_comp.sInf_mem ⟨t, ht_m, hg.le⟩
    by_cases h0 : t₀ = 0
    · have hle : δ ≤ ‖x‖ := by simpa [h0, hs.map_zero hx] using ht₀_mem.2
      linarith [hx_lt.trans_le
        (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.2 (by nlinarith)))]
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm h0)
      have hball_t₀ : ∀ τ ∈ Icc 0 t₀, ‖s τ x‖ ≤ δ := fun τ hτ ↦ by
        rcases eq_or_lt_of_le hτ.2 with rfl | hlt
        · refine le_of_tendsto ((continuous_flow_eval hs hx).norm.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio t₀))) ?_
          filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with u hu
          exact le_of_not_gt fun hgt ↦ absurd (csInf_le hSbdd
            ⟨⟨hu.1.le, hu.2.le.trans ht₀_mem.1.2⟩, hgt.le⟩) (not_le_of_gt hu.2)
        · exact le_of_not_gt fun hgt ↦ absurd (csInf_le hSbdd
            ⟨⟨hτ.1, hτ.2.trans ht₀_mem.1.2⟩, hgt.le⟩) (not_le_of_gt hlt)
      have hlt_δ := (flow_gronwall_on_Icc hs hx hFn_cont hL (fun _ _ hz ↦ hstep _ hz)
        hball_t₀ t₀ ⟨ht₀_mem.1.1, le_rfl⟩).trans_lt (by
          have h1 := mul_lt_mul_of_pos_right hx_lt (Real.exp_pos (L * Δ))
          have h2 := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht₀_mem.1.2 hL)) (norm_nonneg x)
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
          exact h2.trans_lt h1)
      linarith [ht₀_mem.2]
  have hgr := flow_gronwall_on_Icc hs hx hFn_cont hL (fun _ _ hz ↦ hstep _ hz) hstay
  have hint_bnd : ∀ t ∈ Icc 0 Δ, ‖NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))‖ ≤
      Real.exp (|RCLike.re lam| * Δ) * ‖pair𝕜 w‖ * K * Real.exp (2 * L * Δ) * ‖x‖ ^ 2 :=
    fun t ht ↦ by
      have hst : ‖s t x‖ ≤ ‖x‖ * Real.exp (L * Δ) := (hgr t ht).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL))
          (norm_nonneg _))
      have hexp_lam : Real.exp (-t * RCLike.re lam) ≤ Real.exp (|RCLike.re lam| * Δ) :=
        Real.exp_le_exp.2
          (by nlinarith [abs_nonneg (RCLike.re lam), neg_le_abs (RCLike.re lam), ht.1, ht.2])
      calc ‖NormedSpace.exp ((-t) • lam) * pair𝕜 w (Fn (s t x))‖
          = ‖NormedSpace.exp ((-t) • lam)‖ * ‖pair𝕜 w (Fn (s t x))‖ := norm_mul _ _
        _ ≤ Real.exp (-t * RCLike.re lam) * (‖pair𝕜 w‖ * (K * ‖s t x‖ ^ 2)) := by
            rw [norm_exp_smul_rclike]; gcongr
            exact ((pair𝕜 w).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hFn_bound (s t x) (hstay t ht)) (norm_nonneg _))
        _ ≤ Real.exp (|RCLike.re lam| * Δ) * (‖pair𝕜 w‖ * (K * (‖x‖ * Real.exp (L * Δ)) ^ 2)) :=
            by gcongr
        _ = Real.exp (|RCLike.re lam| * Δ) * ‖pair𝕜 w‖ * K * Real.exp (2 * L * Δ) * ‖x‖ ^ 2 := by
            rw [mul_pow, show Real.exp (L * Δ) ^ 2 = Real.exp (2 * L * Δ) from by
              rw [sq, ← Real.exp_add]; ring_nf]; ring
  rw [charBasisFn_apply]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ hint_bnd t
    (by rw [uIoc_of_le hΔ] at ht; exact Ioc_subset_Icc_self ht)).trans_eq
    (by rw [sub_zero, abs_of_nonneg hΔ, Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [C]; ring)

/-- Finite Galerkin basis expansion `∑ k, a k * ψ k x` (Eq. (85)). -/
def galerkinExpansion {K : ℕ} (a : Fin K → 𝕜) (ψ : Fin K → EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) : 𝕜 := ∑ k : Fin K, a k * ψ k x

@[simp, grind =]
theorem galerkinExpansion_apply {K : ℕ} (a : Fin K → 𝕜)
    (ψ : Fin K → EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    galerkinExpansion a ψ x = ∑ k : Fin K, a k * ψ k x := rfl

/-- Residual of substituting the Galerkin ansatz `∑ k, a k * ψ k` into the linear PDE (Eq. (70)). -/
noncomputable def galerkinLinearPDEResidual {K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (w : Fin n → 𝕜) (lam : 𝕜)
    (a : Fin K → 𝕜) (ψ : Fin K → EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    𝕜 :=
  fderiv ℝ (galerkinExpansion a ψ) x (matCLM A x + Fn x) -
    lam * galerkinExpansion a ψ x + pair𝕜 w (Fn x)

@[simp, grind =]
theorem galerkinLinearPDEResidual_apply {K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (w : Fin n → 𝕜) (lam : 𝕜)
    (a : Fin K → 𝕜) (ψ : Fin K → EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    galerkinLinearPDEResidual A Fn w lam a ψ x =
      fderiv ℝ (galerkinExpansion a ψ) x (matCLM A x + Fn x) -
        lam * galerkinExpansion a ψ x + pair𝕜 w (Fn x) := rfl

/-- Affine linearity of the Galerkin PDE residual in `a_k`. -/
theorem galerkinLinearPDEResidual_eq_sum_add {K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (w : Fin n → 𝕜) (lam : 𝕜)
    (a : Fin K → 𝕜) (ψ : Fin K → EuclideanSpace ℝ (Fin n) → 𝕜) {x : EuclideanSpace ℝ (Fin n)}
    (hψ : ∀ k : Fin K, DifferentiableAt ℝ (ψ k) x) :
    galerkinLinearPDEResidual A Fn w lam a ψ x =
      (∑ k : Fin K, a k * (fderiv ℝ (ψ k) x (matCLM A x + Fn x) - lam * ψ k x)) +
        pair𝕜 w (Fn x) := by
  have hhas : HasFDerivAt (galerkinExpansion a ψ) (∑ k : Fin K, a k • fderiv ℝ (ψ k) x) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (hψ k).hasFDerivAt.const_mul (a k)
  rw [galerkinLinearPDEResidual_apply, hhas.fderiv, sum_apply, galerkinExpansion_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_apply, smul_eq_mul]; ring

/-- Differentiable `galerkinExpansion` solves `IsLinearPartPDE` iff the residual vanishes. -/
theorem isLinearPartPDE_galerkinExpansion_iff {K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : Fin n → 𝕜} {lam : 𝕜}
    (a : Fin K → 𝕜) (ψ : Fin K → EuclideanSpace ℝ (Fin n) → 𝕜) :
    IsLinearPartPDE A Fn Ω w lam (galerkinExpansion a ψ) ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ (galerkinExpansion a ψ) x ∧
        galerkinLinearPDEResidual A Fn w lam a ψ x = 0 := by
  simp only [isLinearPartPDE_iff, galerkinLinearPDEResidual_apply]

/-- Finite linear combinations of `charBasisFn` satisfy `= O(‖x‖²)` at the origin. -/
theorem galerkinExpansion_charBasisFn_isBigO_sq {K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn (fun y ↦ matCLM A y + Fn y) Ω s)
    (hΩ : Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n))) (hFn_cont : ContinuousOn Fn Ω)
    (w : Fin n → 𝕜) (lam : 𝕜) (a : Fin K → 𝕜) {Δ : Fin K → ℝ} {δ Cfn : ℝ}
    (hΔ : ∀ k, 0 ≤ Δ k) (hδ : 0 < δ) (hCfn : 0 ≤ Cfn)
    (hFn_bound : ∀ z, ‖z‖ ≤ δ → ‖Fn z‖ ≤ Cfn * ‖z‖ ^ 2) :
    galerkinExpansion a (fun k ↦ charBasisFn Fn s w lam (Δ k))
        =O[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun x ↦ ‖x‖ ^ 2 := by
  rw [show galerkinExpansion a (fun k ↦ charBasisFn Fn s w lam (Δ k)) =
      ∑ k : Fin K, fun x ↦ a k * charBasisFn Fn s w lam (Δ k) x from
    funext fun x ↦ by simp [galerkinExpansion_apply]]
  exact Asymptotics.IsBigO.sum fun k _ ↦
    (charBasisFn_isBigO_sq hs hΩ hFn_cont w lam (hΔ k) hδ hCfn hFn_bound).const_mul_left (a k)

end CharacteristicsBasis

end PathIntegralEigenfunctions

end Papers.arxiv_2606_30487
