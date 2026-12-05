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

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2606_30487.LiftedKMDBounds

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Value-Function and State-Estimate Approximation Error Bounds (Theorem 3, Remarks 4 & 5)

Formalization of Section III Part 2 (Assumption 4, Theorem 3 `\label{theorem2}`, and Remark 4,
lines 902–995) together with Remark 5 (line 1076) of Umesh Vaidya, *"Discovering the
Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`):

* Corrected value-function error bound `valueErrorBound` carrying the missing projection-error
  factor $\delta_h$ and Hamiltonian perturbation estimate `abs_hjHamiltonian_sub_proj_le`;
* Repaired **Theorem 3** (`\label{theorem2}`, Eqs. (51)–(52)) for value functions
  (`theorem2_value_error_bound`) via Koopman-coordinate Crandall–Lions viscosity comparison on
  $V_\Phi \pm c(t)$ (under `IsKoopmanComparableOn Φ`, accommodating constant-bias output
  residuals), strong-convexity stability `norm_sub_le_of_isStronglyConvexAtMin_of_abs_sub_le`, and
  state-estimate error bound `theorem2_estimate_error_bound`;
* **Remark 4** (line 992): curvature characterization
  `isStronglyConvexAtMin_of_hessian_minEigenvalue` via the minimum eigenvalue of the canonical
  spatial Hessian matrix `TauCeti.PDE.hessianMatrix`;
* **Remark 5** (line 1076): lifted approximation-error sandwich `remark5_lifted_approx_sandwich`
  combining the Theorem 6 lifted sub- and supersolutions with
  `valueErrorBound` when Assumption 5 ($h = \bar{C}\bar{\Phi}$) fails;
* Concrete disproofs `erratum_theorem2_missing_delta_h` (omitted $\delta_h$ factor in Eq. (51)
  / line 922, also verifying `IsKoopmanComparableOn Φ` for constant-bias residuals) and
  `erratum_theorem2_linear_vs_quadratic_convexity` (missing quadratic exponent in Assumption 4,
  Eq. (50), lines 913–914).

## Main declarations

* `valueErrorBound`, `valueErrorBound_zero`, `valueErrorBound_nonneg`,
  `hasDerivWithinAt_valueErrorBound`: corrected value-error envelope and its time derivative.
* `abs_hjHamiltonian_sub_proj_le`: Hamiltonian perturbation bound under output projection error.
* `theorem2_value_error_bound`: repaired Theorem 3 (`\label{theorem2}`, Eq. (51)) value-function
  error bound via Koopman-coordinate Crandall–Lions viscosity comparison.
* `IsStronglyConvexAtMin`, `norm_sub_le_of_isStronglyConvexAtMin_of_abs_sub_le`,
  `theorem2_estimate_error_bound`: quadratic strong convexity at a minimizer and Theorem 3
  (`Eq. (52)`) state-estimate error bound.
* `inner_hessianMatrix_eq`, `isStronglyConvexAtMin_of_sndFDeriv_lower`,
  `isStronglyConvexAtMin_of_hessian_minEigenvalue`: Remark 4 (line 992) linking $\gamma$ to the
  minimum eigenvalue of `TauCeti.PDE.hessianMatrix`.
* `remark5_lifted_approx_sandwich`: Remark 5 (line 1076) lifted value-function approximation
  sandwich when Assumption 5 fails.
* `erratum_theorem2_missing_delta_h`, `erratum_theorem2_linear_vs_quadratic_convexity`:
  errata counterexamples for Theorem 3 (`Eq. (51)`) and Assumption 4 (`Eq. (50)`).

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section III Part 2
(lines 902–995: Assumption 4 `\label{assumption_approximation}`, Theorem 3 `\label{theorem2}`,
and Remark 4) and Section III-B Remark 5 (lines 1076–1077).

## Formalization Notes

* Line 922 (Theorem 3 `\label{theorem2}`, Eq. (51)): omits the leading factor $\delta_h$ on the
  right-hand side, printing $\lambda_{\max}(Q^{-1}) \int_0^t (\delta_h/2 + \delta(\tau))\,d\tau$
  instead of $\lambda_{\max}(Q^{-1})\,\delta_h \int_0^t (\delta_h/2 + \delta(\tau))\,d\tau$
  (disproved in `erratum_theorem2_missing_delta_h`).
* Lines 913–914 (Assumption 4, Eq. (50)): omits the square on the norm $\|\hat x(t) - x\|^2$ and
  $\|\hat x_\Phi(t) - x\|^2$ (disproved in `erratum_theorem2_linear_vs_quadratic_convexity`),
  alongside minor notational typos $\hat{\mathcal{V}}$ for $\mathcal{V}_\Phi$ (line 914) and
  $\mathcal{V}_\Phi(\hat x(t), t)$ for $\mathcal{V}_\Phi(\hat x_\Phi(t), t)$ (line 981).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section ValueErrorAndPerturbation

private lemma maxEigenvalue_nonneg_of_posSemidef_all {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : 0 ≤ maxEigenvalue A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : IsEmpty {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} :=
      ⟨fun ⟨v, hv⟩ ↦ by simp [dotProduct] at hv⟩
    rw [maxEigenvalue_def, Matrix.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty, neg_zero]
  · have : NeZero d := ⟨hd.ne'⟩
    exact maxEigenvalue_nonneg_of_posSemidef hA

/-- Corrected value-function error bound from Theorem 3 (`\label{theorem2}`, Eq. (51), line 922
with the restored $\delta_h$ factor):
`maxEigenvalue Q⁻¹ * delta_h * ∫ τ in 0..t, (delta_h / 2 + delta τ)`. -/
noncomputable def valueErrorBound {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (delta_h : ℝ) (delta : ℝ → ℝ) (t : ℝ) : ℝ :=
  maxEigenvalue Q⁻¹ * delta_h * ∫ τ in (0 : ℝ)..t, (delta_h / 2 + delta τ)

/-- Definitional unfolding of `valueErrorBound`. -/
theorem valueErrorBound_def {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (delta_h : ℝ) (delta : ℝ → ℝ) (t : ℝ) :
    valueErrorBound Q delta_h delta t =
      maxEigenvalue Q⁻¹ * delta_h * ∫ τ in (0 : ℝ)..t, (delta_h / 2 + delta τ) := rfl

/-- Evaluation lemma for `valueErrorBound`. -/
@[simp, grind =]
theorem valueErrorBound_apply {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (delta_h : ℝ) (delta : ℝ → ℝ) (t : ℝ) :
    valueErrorBound Q delta_h delta t =
      maxEigenvalue Q⁻¹ * delta_h * ∫ τ in (0 : ℝ)..t, (delta_h / 2 + delta τ) := rfl

/-- At `t = 0`, `valueErrorBound` vanishes. -/
theorem valueErrorBound_zero {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (delta_h : ℝ) (delta : ℝ → ℝ) :
    valueErrorBound Q delta_h delta 0 = 0 := by
  simp

/-- Nonnegativity of `valueErrorBound` for positive-definite `Q`, `0 ≤ delta_h`, `0 ≤ t`, and
nonnegative `delta` on `[0, t]`. -/
theorem valueErrorBound_nonneg {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) {delta_h : ℝ} (hdelta_h : 0 ≤ delta_h)
    {delta : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hdelta_nn : ∀ τ ∈ Icc 0 t, 0 ≤ delta τ) :
    0 ≤ valueErrorBound Q delta_h delta t := by
  rw [valueErrorBound_def]
  have hmax : 0 ≤ maxEigenvalue Q⁻¹ := maxEigenvalue_nonneg_of_posSemidef_all hQ.inv.posSemidef
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, (delta_h / 2 + delta τ) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ by
      have hdt := hdelta_nn τ hτ
      linarith
  exact mul_nonneg (mul_nonneg hmax hdelta_h) hint

/-- Time derivative of `valueErrorBound` within `[0, T]` when `delta` is continuous on `[0, T]`. -/
theorem hasDerivWithinAt_valueErrorBound {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (delta_h : ℝ) {delta : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hdelta_cont : ContinuousOn delta (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (valueErrorBound Q delta_h delta)
      (maxEigenvalue Q⁻¹ * delta_h * (delta_h / 2 + delta t)) (Icc 0 T) t := by
  have hg_cont : ContinuousOn (fun τ ↦ delta_h / 2 + delta τ) (Icc 0 T) :=
    continuousOn_const.fun_add hdelta_cont
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hint : IntervalIntegrable (fun τ ↦ delta_h / 2 + delta τ) volume 0 T :=
    hg_cont.intervalIntegrable_of_Icc hT
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc 0 T)
    (hint.mono_set hsub)
    (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hg_cont t ht)
  exact hftc.const_mul (maxEigenvalue Q⁻¹ * delta_h)

/-- **Hamiltonian perturbation bound (proof of Theorem 3 `\label{theorem2}`, lines 948–961)**:
`|H(x, ξ, t) - H_Φ(x, ξ, t)| ≤ maxEigenvalue Q⁻¹ * delta_h * (delta_h / 2 + delta_t)` whenever
`Q.PosDef`, `‖h x - C Φ(x)‖ ≤ delta_h`, and `‖y t - h x‖ ≤ delta_t` (for any lifting dimension
`d`, covering both Theorem 3 and Remark 5). -/
theorem abs_hjHamiltonian_sub_proj_le {n d p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {C : Matrix (Fin p) (Fin d) ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {x ξ : EuclideanSpace ℝ (Fin n)} {t delta_h delta_t : ℝ}
    (hproj : ‖h x - matCLM C (Φ x)‖ ≤ delta_h)
    (hobs : ‖y t - h x‖ ≤ delta_t) :
    |hjHamiltonian f h M Q y x ξ t -
        hjHamiltonian f (fun z ↦ matCLM C (Φ z)) M Q y x ξ t| ≤
      maxEigenvalue Q⁻¹ * delta_h * (delta_h / 2 + delta_t) := by
  let e : EuclideanSpace ℝ (Fin p) := y t - h x
  let r : EuclideanSpace ℝ (Fin p) := h x - matCLM C (Φ x)
  have hQinv_symm : Q⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.inv.isHermitian
  have hQinv_adj : (matCLM Q⁻¹).adjoint = matCLM Q⁻¹ := by
    rw [matCLM_adjoint, hQinv_symm.eq]
  have hre : ⟪r, matCLM Q⁻¹ e⟫_ℝ = ⟪e, matCLM Q⁻¹ r⟫_ℝ := by
    rw [← hQinv_adj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hQinv_adj]
  have hy_split : y t - matCLM C (Φ x) = e + r := by
    dsimp only [e, r]
    abel
  have hdiff_eq : hjHamiltonian f h M Q y x ξ t -
      hjHamiltonian f (fun z ↦ matCLM C (Φ z)) M Q y x ξ t =
      ⟪e, matCLM Q⁻¹ r⟫_ℝ + (1 / 2 : ℝ) * ⟪r, matCLM Q⁻¹ r⟫_ℝ := by
    rw [hjHamiltonian_def, hjHamiltonian_def, hy_split]
    simp only [map_add, inner_add_left, inner_add_right, hre]
    ring
  have hmax_nn : 0 ≤ maxEigenvalue Q⁻¹ := maxEigenvalue_nonneg_of_posSemidef_all hQ.inv.posSemidef
  have hdt_nn : 0 ≤ delta_t := (norm_nonneg e).trans hobs
  have hdh_nn : 0 ≤ delta_h := (norm_nonneg r).trans hproj
  have hb1 : |⟪e, matCLM Q⁻¹ r⟫_ℝ| ≤ maxEigenvalue Q⁻¹ * delta_t * delta_h := by
    calc |⟪e, matCLM Q⁻¹ r⟫_ℝ|
        ≤ maxEigenvalue Q⁻¹ * ‖e‖ * ‖r‖ :=
            abs_inner_matCLM_le_maxEigenvalue hQ.inv.posSemidef e r
      _ ≤ maxEigenvalue Q⁻¹ * delta_t * delta_h := by gcongr
  have hb2 : |⟪r, matCLM Q⁻¹ r⟫_ℝ| ≤ maxEigenvalue Q⁻¹ * delta_h * delta_h := by
    calc |⟪r, matCLM Q⁻¹ r⟫_ℝ|
        ≤ maxEigenvalue Q⁻¹ * ‖r‖ * ‖r‖ :=
            abs_inner_matCLM_le_maxEigenvalue hQ.inv.posSemidef r r
      _ ≤ maxEigenvalue Q⁻¹ * delta_h * delta_h := by gcongr
  rw [hdiff_eq]
  calc |⟪e, matCLM Q⁻¹ r⟫_ℝ + (1 / 2 : ℝ) * ⟪r, matCLM Q⁻¹ r⟫_ℝ|
      ≤ |⟪e, matCLM Q⁻¹ r⟫_ℝ| + |(1 / 2 : ℝ) * ⟪r, matCLM Q⁻¹ r⟫_ℝ| := abs_add_le _ _
    _ = |⟪e, matCLM Q⁻¹ r⟫_ℝ| + (1 / 2 : ℝ) * |⟪r, matCLM Q⁻¹ r⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ maxEigenvalue Q⁻¹ * delta_t * delta_h +
          (1 / 2 : ℝ) * (maxEigenvalue Q⁻¹ * delta_h * delta_h) := by linarith [hb1, hb2]
    _ = maxEigenvalue Q⁻¹ * delta_h * (delta_h / 2 + delta_t) := by ring

end ValueErrorAndPerturbation

section RepairedTheorem2

/-- **Repaired Theorem 3 (`\label{theorem2}`, value-function error bound, Eq. (51), line 922)**:
for any viscosity solution `V` of the true `h`-Hamilton–Jacobi PDE on `ℝⁿ × [0, T]` agreeing with
`V_Φ = quadValueFunction Φ P s r` at `t = 0` and mutually Koopman-comparable with `V_Φ`
(`IsKoopmanComparableOn Φ`, which automatically covers any uniformly bounded residual such as a
constant output bias whenever `‖Φ(x)‖ → ∞`),
`|V x t - V_Φ x t| ≤ valueErrorBound Q delta_h delta t` for all `x` and `t ∈ [0, T]`. -/
theorem theorem2_value_error_bound {n p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Lam R : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    {delta_h : ℝ} {delta : ℝ → ℝ}
    (hR : R.PosDef) (hQ : Q.PosDef)
    (heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ)
    (hΦ_cont : Continuous Φ)
    (hΦ_unit : ∀ x : EuclideanSpace ℝ (Fin n), IsUnit (jacobianMatrix Φ x))
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T))
    (hdelta_h_nn : 0 ≤ delta_h)
    (hdelta_cont : ContinuousOn delta (Icc 0 T))
    (hdelta_nn : ∀ t ∈ Icc 0 T, 0 ≤ delta t)
    (hproj : ∀ x, ‖h x - matCLM C (Φ x)‖ ≤ delta_h)
    (hobs : ∀ t ∈ Icc 0 T, ∀ x, ‖y t - h x‖ ≤ delta t)
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hV : IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T V)
    (hV0 : ∀ x, V x 0 = quadValueFunction Φ P s r x 0)
    (hcomp1 : IsKoopmanComparableOn Φ V (quadValueFunction Φ P s r) T)
    (hcomp2 : IsKoopmanComparableOn Φ (quadValueFunction Φ P s r) V T) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc 0 T,
      |V x t - quadValueFunction Φ P s r x t| ≤ valueErrorBound Q delta_h delta t := by
  let VΦ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := quadValueFunction Φ P s r
  let Htrue := hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y
  let Hproj := hjHamiltonian f (fun z ↦ matCLM C (Φ z)) (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y
  let c : ℝ → ℝ := valueErrorBound Q delta_h delta
  let c' : ℝ → ℝ := fun t ↦ maxEigenvalue Q⁻¹ * delta_h * (delta_h / 2 + delta t)
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hVΦ_cl : IsClassicalHJSol Hproj T VΦ :=
    quadValueFunction_isClassicalHJSol (fun _ _ ↦ rfl) heig hΦ_cont hΦ_unit hR_symm hR.isUnit
      (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian) hQ.isUnit hP_symm hsys
  have hc_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt c (c' t) (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_valueErrorBound Q delta_h hT hdelta_cont ht
  have hc_cont : ContinuousOn c (Icc 0 T) := fun t ht ↦ (hc_deriv t ht).continuousWithinAt
  have hc_cont_prod : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ c q.2)
      (Set.univ ×ˢ Icc 0 T) :=
    hc_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
  have hc_nn : ∀ t ∈ Icc 0 T, 0 ≤ c t := fun t ht ↦
    valueErrorBound_nonneg hQ hdelta_h_nn ht.1 fun τ hτ ↦
      hdelta_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩
  let Vup : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ VΦ x t + c t
  let Vlo : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ VΦ x t - c t
  have hVup_sup : IsClassicalHJSupersol Htrue T Vup := by
    refine ⟨hVΦ_cl.1.add hc_cont_prod, fun x t ht ↦ ?_⟩
    have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    obtain ⟨vt, gx, hvdt, hvdx, hpde⟩ := hVΦ_cl.2 x t ht
    have hgrad : HasGradientAt (fun z ↦ Vup z t) gx x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [add_zero] using hvdx.hasFDerivAt.fun_add (hasFDerivAt_const (c t) x)
    have hpert : |Htrue x gx t - Hproj x gx t| ≤ c' t :=
      abs_hjHamiltonian_sub_proj_le hQ (hproj x) (hobs t ht_Icc x)
    have hlow := (abs_le.mp hpert).1
    refine ⟨vt + c' t, gx, hvdt.fun_add (hc_deriv t ht_Icc), hgrad, ?_⟩
    linarith
  have hVlo_sub : IsClassicalHJSubsol Htrue T Vlo := by
    refine ⟨hVΦ_cl.1.sub hc_cont_prod, fun x t ht ↦ ?_⟩
    have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    obtain ⟨vt, gx, hvdt, hvdx, hpde⟩ := hVΦ_cl.2 x t ht
    have hgrad : HasGradientAt (fun z ↦ Vlo z t) gx x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [sub_zero] using hvdx.hasFDerivAt.fun_sub (hasFDerivAt_const (c t) x)
    have hpert : |Htrue x gx t - Hproj x gx t| ≤ c' t :=
      abs_hjHamiltonian_sub_proj_le hQ (hproj x) (hobs t ht_Icc x)
    have hhigh := (abs_le.mp hpert).2
    refine ⟨vt - c' t, gx, hvdt.fun_sub (hc_deriv t ht_Icc), hgrad, ?_⟩
    linarith
  have hcomp_up : IsKoopmanComparableOn Φ V Vup T :=
    hcomp1.mono fun x t ht ↦ by dsimp only [Vup]; linarith [hc_nn t ht]
  have hcomp_lo : IsKoopmanComparableOn Φ Vlo V T :=
    hcomp2.mono fun x t ht ↦ by dsimp only [Vlo]; linarith [hc_nn t ht]
  have h0_up : ∀ x, V x 0 ≤ Vup x 0 := fun x ↦ by
    dsimp only [Vup, c, VΦ]
    rw [hV0 x, valueErrorBound_zero, add_zero]
  have h0_lo : ∀ x, Vlo x 0 ≤ V x 0 := fun x ↦ by
    dsimp only [Vlo, c, VΦ]
    rw [hV0 x, valueErrorBound_zero, sub_zero]
  have hM_psd : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).PosSemidef := fun x ↦
    (posDef_koopmanMetricR1 hR (hΦ_unit x)).inv.posSemidef
  have hM_symm : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).IsSymm := fun x ↦
    Matrix.isHermitian_iff_isSymm.mp (hM_psd x).isHermitian
  have hM_pull : ∀ x (w : EuclideanSpace ℝ (Fin n)),
      ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ ≤
        ‖matCLM R‖ * ‖w‖ ^ 2 := fun x w ↦ by
    have heq : ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ =
        ⟪w, matCLM R w⟫_ℝ := by
      calc _ = ⟪w, matCLM (jacobianMatrix Φ x) (matCLM (koopmanMetricR1 R Φ x)⁻¹
            (matCLM (jacobianMatrix Φ x)ᵀ w))⟫_ℝ := by
              rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
        _ = ⟪w, matCLM (jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ *
            (jacobianMatrix Φ x)ᵀ) w⟫_ℝ := by simp only [matCLM_mul, ContinuousLinearMap.comp_apply]
        _ = ⟪w, matCLM R w⟫_ℝ := by
              rw [jacobian_mul_koopmanMetricR1_inv_mul_transpose hR.isUnit (hΦ_unit x)]
    rw [heq]
    calc ⟪w, matCLM R w⟫_ℝ
        ≤ |⟪w, matCLM R w⟫_ℝ| := le_abs_self _
      _ ≤ ‖w‖ * ‖matCLM R w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖matCLM R‖ * ‖w‖) := by gcongr; exact (matCLM R).le_opNorm _
      _ = ‖matCLM R‖ * ‖w‖ ^ 2 := by ring
  have heig' : ∀ x, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x) :=
    fun x ↦ (isKoopmanPrincipalEigOn_iff.mp heig) x (mem_univ x)
  obtain ⟨cP, cS, hcP, hcS, hgradUp⟩ := exists_grad_linear_growth_quadValueFunction_add hT
    r c (fun x ↦ (heig' x).1) hsys.1.continuousOn
    (fun t ht ↦ (hsys.2.1 t ht).continuousWithinAt) hP_symm
  obtain ⟨cP', cS', hcP', hcS', hgradLo⟩ := exists_grad_linear_growth_quadValueFunction_add hT
    r (fun t ↦ -c t) (fun x ↦ (heig' x).1) hsys.1.continuousOn
    (fun t ht ↦ (hsys.2.1 t ht).continuousWithinAt) hP_symm
  have hle_up := comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth hV.1 hVup_sup h0_up
    hM_symm hM_psd heig' hΦ_cont (norm_nonneg _) hcP hcS hM_pull hgradUp hcomp_up
  have hle_lo := comparison_classicalSubsol_viscositySupersol_of_koopmanGrowth hVlo_sub hV.2 h0_lo
    hM_symm hM_psd heig' hΦ_cont (norm_nonneg _) hcP' hcS' hM_pull
    (fun x t ht gx hgx ↦ hgradLo x t ht gx (by simpa only [Vlo, sub_eq_add_neg] using hgx))
    hcomp_lo
  intro x t ht
  exact abs_sub_le_iff.mpr ⟨by linarith [hle_up x t ht], by linarith [hle_lo x t ht]⟩

/-- **Quadratic strong convexity at a minimizer (repaired Assumption 4, Eq. (50), lines 911–915
& 979)**: `0 < gamma` and `∀ x, g x ≥ g xHat + (gamma / 2) * ‖xHat - x‖ ^ 2`. -/
def IsStronglyConvexAtMin {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (gamma : ℝ) : Prop :=
  0 < gamma ∧ ∀ x : EuclideanSpace ℝ (Fin n), g x ≥ g xHat + (gamma / 2) * ‖xHat - x‖ ^ 2

/-- Definitional unfolding of `IsStronglyConvexAtMin`. -/
theorem isStronglyConvexAtMin_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (gamma : ℝ) :
    IsStronglyConvexAtMin g xHat gamma =
      (0 < gamma ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        g x ≥ g xHat + (gamma / 2) * ‖xHat - x‖ ^ 2) := rfl

/-- Characterization of `IsStronglyConvexAtMin`. -/
@[simp, grind =]
theorem isStronglyConvexAtMin_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} {gamma : ℝ} :
    IsStronglyConvexAtMin g xHat gamma ↔
      0 < gamma ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        g x ≥ g xHat + (gamma / 2) * ‖xHat - x‖ ^ 2 := Iff.rfl

private lemma norm_sub_le_two_sqrt_div_of_strong {n : ℕ}
    {U W : EuclideanSpace ℝ (Fin n) → ℝ}
    {xU xW : EuclideanSpace ℝ (Fin n)} {c gamma : ℝ}
    (hdiff : ∀ x, |U x - W x| ≤ c) (hc : 0 ≤ c)
    (hminW : IsMinOn W Set.univ xW)
    (hscU : IsStronglyConvexAtMin U xU gamma) :
    ‖xU - xW‖ ≤ 2 * Real.sqrt (c / gamma) := by
  have h1 : U xW ≤ W xW + c := by linarith [(abs_sub_le_iff.mp (hdiff xW)).1]
  have h2 : W xW ≤ W xU := isMinOn_univ_iff.mp hminW xU
  have h3 : W xU ≤ U xU + c := by linarith [(abs_sub_le_iff.mp (hdiff xU)).2]
  have hsc := hscU.2 xW
  have hquad : (gamma / 2) * ‖xU - xW‖ ^ 2 ≤ 2 * c := by linarith
  have hgamma_pos : 0 < gamma := hscU.1
  have hsq : ‖xU - xW‖ ^ 2 ≤ 4 * (c / gamma) := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ 2 / gamma)
    have hgamma_ne : gamma ≠ 0 := hgamma_pos.ne'
    calc ‖xU - xW‖ ^ 2
        = (2 / gamma) * ((gamma / 2) * ‖xU - xW‖ ^ 2) := by field_simp
      _ ≤ (2 / gamma) * (2 * c) := hmul
      _ = 4 * (c / gamma) := by ring
  have hc_div : 0 ≤ c / gamma := div_nonneg hc hgamma_pos.le
  have h2sqrt : (2 * Real.sqrt (c / gamma)) ^ 2 = 4 * (c / gamma) := by
    rw [mul_pow, Real.sq_sqrt hc_div]
    norm_num
  have hsq' : ‖xU - xW‖ ^ 2 ≤ (2 * Real.sqrt (c / gamma)) ^ 2 := hsq.trans_eq h2sqrt.symm
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'

/-- **Theorem 3 (`\label{theorem2}`, minimizer stability lemma, lines 967–988)**:
if `|V x - VPhi x| ≤ c` everywhere and both `V`, `VPhi` are strongly convex around their global
minimizers `xHat`, `xHatPhi` with parameters `gamma`, `gammaPhi`, then
`‖xHat - xHatPhi‖ ≤ 2 * Real.sqrt (c / min gamma gammaPhi)`. -/
theorem norm_sub_le_of_isStronglyConvexAtMin_of_abs_sub_le {n : ℕ}
    {V VPhi : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat xHatPhi : EuclideanSpace ℝ (Fin n)} {c gamma gammaPhi : ℝ}
    (hdiff : ∀ x, |V x - VPhi x| ≤ c) (hc : 0 ≤ c)
    (hminV : IsMinOn V Set.univ xHat) (hminVPhi : IsMinOn VPhi Set.univ xHatPhi)
    (hscV : IsStronglyConvexAtMin V xHat gamma)
    (hscVPhi : IsStronglyConvexAtMin VPhi xHatPhi gammaPhi) :
    ‖xHat - xHatPhi‖ ≤ 2 * Real.sqrt (c / min gamma gammaPhi) := by
  by_cases hle : gamma ≤ gammaPhi
  · rw [min_eq_left hle]
    exact norm_sub_le_two_sqrt_div_of_strong hdiff hc hminVPhi hscV
  · have hge : gammaPhi ≤ gamma := (not_le.mp hle).le
    rw [min_eq_right hge, norm_sub_rev]
    have hdiff' : ∀ x, |VPhi x - V x| ≤ c := fun x ↦ by
      rw [abs_sub_comm]
      exact hdiff x
    exact norm_sub_le_two_sqrt_div_of_strong hdiff' hc hminV hscVPhi

/-- **Repaired Theorem 3 (`\label{theorem2}`, maximum-likelihood estimate error bound, Eq. (52),
line 926)**: combines `theorem2_value_error_bound` and
`norm_sub_le_of_isStronglyConvexAtMin_of_abs_sub_le` across `t ∈ [0, T]`. -/
theorem theorem2_estimate_error_bound {n p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Lam R : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    {delta_h : ℝ} {delta : ℝ → ℝ}
    (hR : R.PosDef) (hQ : Q.PosDef)
    (heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ)
    (hΦ_cont : Continuous Φ)
    (hΦ_unit : ∀ x : EuclideanSpace ℝ (Fin n), IsUnit (jacobianMatrix Φ x))
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T))
    (hdelta_h_nn : 0 ≤ delta_h)
    (hdelta_cont : ContinuousOn delta (Icc 0 T))
    (hdelta_nn : ∀ t ∈ Icc 0 T, 0 ≤ delta t)
    (hproj : ∀ x, ‖h x - matCLM C (Φ x)‖ ≤ delta_h)
    (hobs : ∀ t ∈ Icc 0 T, ∀ x, ‖y t - h x‖ ≤ delta t)
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hV : IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T V)
    (hV0 : ∀ x, V x 0 = quadValueFunction Φ P s r x 0)
    (hcomp1 : IsKoopmanComparableOn Φ V (quadValueFunction Φ P s r) T)
    (hcomp2 : IsKoopmanComparableOn Φ (quadValueFunction Φ P s r) V T)
    {xHat xHatPhi : ℝ → EuclideanSpace ℝ (Fin n)} {gamma gammaPhi : ℝ}
    (hxHat_min : ∀ t ∈ Icc 0 T, IsMinOn (fun x ↦ V x t) Set.univ (xHat t))
    (hxHatPhi_min : ∀ t ∈ Icc 0 T,
      IsMinOn (fun x ↦ quadValueFunction Φ P s r x t) Set.univ (xHatPhi t))
    (hV_sc : ∀ t ∈ Icc 0 T, IsStronglyConvexAtMin (fun x ↦ V x t) (xHat t) gamma)
    (hVPhi_sc : ∀ t ∈ Icc 0 T,
      IsStronglyConvexAtMin (fun x ↦ quadValueFunction Φ P s r x t) (xHatPhi t) gammaPhi) :
    ∀ t ∈ Icc 0 T,
      ‖xHat t - xHatPhi t‖ ≤
        2 * Real.sqrt (valueErrorBound Q delta_h delta t / min gamma gammaPhi) :=
  fun t ht ↦
    norm_sub_le_of_isStronglyConvexAtMin_of_abs_sub_le
      (fun x ↦ theorem2_value_error_bound hT hR hQ heig hΦ_cont hΦ_unit hP_symm hsys
        hdelta_h_nn hdelta_cont hdelta_nn hproj hobs hV hV0 hcomp1 hcomp2 x t ht)
      (valueErrorBound_nonneg hQ hdelta_h_nn ht.1 fun τ hτ ↦
        hdelta_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩)
      (hxHat_min t ht) (hxHatPhi_min t ht) (hV_sc t ht) (hVPhi_sc t ht)

/-- Bilinear identification `⟪u, matCLM (TauCeti.PDE.hessianMatrix g x) v⟫_ℝ = D^2 g(x)(u, v)`. -/
theorem inner_hessianMatrix_eq {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, matCLM (TauCeti.PDE.hessianMatrix g x) v⟫_ℝ = fderiv ℝ (fderiv ℝ g) x u v := by
  have hu : u = ∑ i : Fin n, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have h1 : fderiv ℝ (fderiv ℝ g) x u v =
      ∑ i : Fin n, u.ofLp i * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) v := by
    conv_lhs => rw [hu, map_sum]
    rw [sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [h1, inner_matCLM_right]
  simp only [dotProduct, Matrix.mulVec, TauCeti.PDE.hessianMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second-order Fréchet lower bound implies `IsStronglyConvexAtMin` along line segments from a
critical point. -/
theorem isStronglyConvexAtMin_of_sndFDeriv_lower {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xHat : EuclideanSpace ℝ (Fin n)} {gamma : ℝ}
    (hg : ContDiff ℝ 2 g) (hgrad : ∇ g xHat = 0) (hgamma : 0 < gamma)
    (hhess : ∀ z v, gamma * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) z v v) :
    IsStronglyConvexAtMin g xHat gamma := by
  refine ⟨hgamma, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := x - xHat
  let γline : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ xHat + τ • v
  let φ : ℝ → ℝ := fun τ ↦ g (γline τ)
  let φ₁ : ℝ → ℝ := fun τ ↦ fderiv ℝ g (γline τ) v
  let k : ℝ := gamma * ‖v‖ ^ 2
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hfg_diff : Differentiable ℝ (fderiv ℝ g) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable (by decide)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γline v τ := fun τ ↦
    ((hasDerivAt_const τ xHat).fun_add ((hasDerivAt_id τ).smul_const v)).congr_deriv (by simp)
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (φ₁ τ) τ := fun τ ↦
    (hg_diff (γline τ)).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
  have hφ₁_deriv : ∀ τ : ℝ, HasDerivAt φ₁ (fderiv ℝ (fderiv ℝ g) (γline τ) v v) τ := fun τ ↦ by
    have hdf : HasDerivAt (fun s ↦ fderiv ℝ g (γline s))
        (fderiv ℝ (fderiv ℝ g) (γline τ) v) τ :=
      (hfg_diff (γline τ)).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt τ hdf
  have hφ₁_zero : φ₁ 0 = 0 := by
    have h0 : γline 0 = xHat := by simp [γline]
    have hg0 : ⟪∇ g xHat, v⟫_ℝ = fderiv ℝ g xHat v := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    dsimp only [φ₁]
    rw [h0, ← hg0, hgrad, inner_zero_left]
  let ψ₁ : ℝ → ℝ := fun τ ↦ φ₁ τ - k * τ
  have hψ₁_all : ∀ τ : ℝ, HasDerivAt ψ₁ (fderiv ℝ (fderiv ℝ g) (γline τ) v v - k) τ := fun τ ↦
    ((hφ₁_deriv τ).fun_sub ((hasDerivAt_id τ).const_mul k)).congr_deriv (by simp)
  have hψ₁_deriv : ∀ τ ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ₁ (fderiv ℝ (fderiv ℝ g) (γline τ) v v - k) (interior (Icc 0 1)) τ :=
    fun τ _ ↦ (hψ₁_all τ).hasDerivWithinAt
  have hψ₁_cont : ContinuousOn ψ₁ (Icc 0 1) :=
    fun τ _ ↦ (hψ₁_all τ).continuousAt.continuousWithinAt
  have hψ₁_mono : MonotoneOn ψ₁ (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hψ₁_cont hψ₁_deriv fun τ _ ↦
      sub_nonneg.mpr (hhess (γline τ) v)
  have hφ₁_lower : ∀ τ ∈ Icc (0 : ℝ) 1, k * τ ≤ φ₁ τ := fun τ hτ ↦ by
    have h0le := hψ₁_mono (left_mem_Icc.mpr zero_le_one) hτ hτ.1
    dsimp only [ψ₁] at h0le
    rw [hφ₁_zero, mul_zero, sub_zero] at h0le
    linarith
  let ψ : ℝ → ℝ := fun τ ↦ φ τ - (k / 2) * τ ^ 2
  have hψ_all : ∀ τ : ℝ, HasDerivAt ψ (φ₁ τ - k * τ) τ := fun τ ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ (k / 2) * s ^ 2) (k * τ) τ := by
      have h1 := (hasDerivAt_pow 2 τ).const_mul (k / 2)
      refine h1.congr_deriv ?_
      ring
    exact (hφ_deriv τ).fun_sub hsq
  have hψ_deriv : ∀ τ ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ (φ₁ τ - k * τ) (interior (Icc 0 1)) τ :=
    fun τ _ ↦ (hψ_all τ).hasDerivWithinAt
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    fun τ _ ↦ (hψ_all τ).continuousAt.continuousWithinAt
  have hψ_mono : MonotoneOn ψ (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hψ_cont hψ_deriv fun τ hτ ↦
      sub_nonneg.mpr (hφ₁_lower τ (interior_subset hτ))
  have h01 := hψ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = g xHat := by simp [φ, γline]
  have hφ1 : φ 1 = g x := by simp [φ, γline, v]
  dsimp only [ψ] at h01
  rw [hφ0, hφ1, zero_pow two_ne_zero, mul_zero, sub_zero, one_pow, mul_one] at h01
  rw [norm_sub_rev xHat x]
  dsimp only [k, v] at h01
  linarith

/-- **Remark 4 (line 992)**: if `g : EuclideanSpace ℝ (Fin n) → ℝ` is `C²` with `∇ g xHat = 0`
and the minimum eigenvalue of its canonical Hessian `TauCeti.PDE.hessianMatrix g z` is bounded
below by `gamma > 0` everywhere, then `IsStronglyConvexAtMin g xHat gamma`. -/
theorem isStronglyConvexAtMin_of_hessian_minEigenvalue {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xHat : EuclideanSpace ℝ (Fin n)} {gamma : ℝ}
    (hg : ContDiff ℝ 2 g) (hgrad : ∇ g xHat = 0) (hgamma : 0 < gamma)
    (heig : ∀ z, gamma ≤ Matrix.minEigenvalue (TauCeti.PDE.hessianMatrix g z)) :
    IsStronglyConvexAtMin g xHat gamma := by
  refine isStronglyConvexAtMin_of_sndFDeriv_lower hg hgrad hgamma fun z v ↦ ?_
  rw [← inner_hessianMatrix_eq g z v v]
  calc gamma * ‖v‖ ^ 2
      ≤ Matrix.minEigenvalue (TauCeti.PDE.hessianMatrix g z) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (heig z) (sq_nonneg ‖v‖)
    _ ≤ ⟪v, matCLM (TauCeti.PDE.hessianMatrix g z) v⟫_ℝ :=
          minEigenvalue_mul_norm_sq_le_inner (TauCeti.PDE.hessianMatrix g z) v

/-- **Remark 5 (line 1076, lifted approximation-error sandwich when Assumption 5 fails)**:
when `h` does not lie exactly in `span(ΦBar)` but satisfies `‖h x - CBar ΦBar(x)‖ ≤ delta_hBar`
and `‖y t - h x‖ ≤ delta t`, shifting the lifted Theorem 6
sub- and supersolutions `V⁺, V⁻` by `∓ valueErrorBound Q delta_hBar delta t` produces a classical HJ
subsolution `V⁺ - c` and classical HJ supersolution `V⁻ + c` of the true `h`-HJ PDE, sandwiching
every `IsKoopmanComparableOn ΦBar` viscosity solution `V` pointwise on `ℝⁿ × [0, T]`. -/
theorem remark5_lifted_approx_sandwich {n N p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {LamBar RBarMinus RBarPlus : Matrix (Fin N) (Fin N) ℝ}
    {CBar : Matrix (Fin p) (Fin N) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {PPlus PMinus : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {sPlus sMinus : ℝ → EuclideanSpace ℝ (Fin N)}
    {rPlus rMinus : ℝ → ℝ}
    {delta_hBar : ℝ} {delta : ℝ → ℝ}
    (hΦ_unit : ∀ x, IsUnit (jacobianMatrix Φ x))
    (hΦBar_eig : ∀ x, DifferentiableAt ℝ ΦBar x ∧ fderiv ℝ ΦBar x (f x) = matCLM LamBar (ΦBar x))
    (hΦBar_cont : Continuous ΦBar)
    (hRMinus_symm : RBarMinus.IsSymm) (hRPlus_symm : RBarPlus.IsSymm)
    (hLoewner : ∀ x, loewnerLE RBarMinus (liftedMetricRBar R Φ ΦBar x) ∧
      loewnerLE (liftedMetricRBar R Φ ΦBar x) RBarPlus)
    (hPPlus_symm : ∀ t ∈ Icc 0 T, (PPlus t).IsSymm)
    (hsysPlus : IsKBKRiccatiSystemOn LamBar RBarPlus Q CBar y PPlus sPlus rPlus (Icc 0 T))
    (hPMinus_symm : ∀ t ∈ Icc 0 T, (PMinus t).IsSymm)
    (hsysMinus : IsKBKRiccatiSystemOn LamBar RBarMinus Q CBar y PMinus sMinus rMinus (Icc 0 T))
    (hdelta_hBar_nn : 0 ≤ delta_hBar)
    (hdelta_cont : ContinuousOn delta (Icc 0 T))
    (hdelta_nn : ∀ t ∈ Icc 0 T, 0 ≤ delta t)
    (hproj : ∀ x, ‖h x - matCLM CBar (ΦBar x)‖ ≤ delta_hBar)
    (hobs : ∀ t ∈ Icc 0 T, ∀ x, ‖y t - h x‖ ≤ delta t) :
    let Htrue := hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y
    let c := valueErrorBound Q delta_hBar delta
    IsClassicalHJSubsol Htrue T (fun x t ↦ quadValueFunction ΦBar PPlus sPlus rPlus x t - c t) ∧
    IsClassicalHJSupersol Htrue T
      (fun x t ↦ quadValueFunction ΦBar PMinus sMinus rMinus x t + c t) ∧
    (∀ V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      IsViscosityHJSol Htrue T V →
      (∀ x, quadValueFunction ΦBar PPlus sPlus rPlus x 0 ≤ V x 0) →
      (∀ x, V x 0 ≤ quadValueFunction ΦBar PMinus sMinus rMinus x 0) →
      IsKoopmanComparableOn ΦBar (quadValueFunction ΦBar PPlus sPlus rPlus) V T →
      IsKoopmanComparableOn ΦBar V (quadValueFunction ΦBar PMinus sMinus rMinus) T →
      ∀ x, ∀ t ∈ Icc 0 T,
        quadValueFunction ΦBar PPlus sPlus rPlus x t - c t ≤ V x t ∧
          V x t ≤ quadValueFunction ΦBar PMinus sMinus rMinus x t + c t) := by
  intro Htrue c
  let Hproj := hjHamiltonian f (fun z ↦ matCLM CBar (ΦBar z))
    (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y
  let c' : ℝ → ℝ := fun t ↦ maxEigenvalue Q⁻¹ * delta_hBar * (delta_hBar / 2 + delta t)
  obtain ⟨hSub_proj, hSup_proj, _⟩ := theorem3_lifted_sandwich_general hT hR hQ hΦ_unit hΦBar_eig
    hΦBar_cont (fun _ ↦ rfl) hRMinus_symm hRPlus_symm hLoewner hPPlus_symm hsysPlus hPMinus_symm
    hsysMinus
  have hc_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt c (c' t) (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_valueErrorBound Q delta_hBar hT hdelta_cont ht
  have hc_cont : ContinuousOn c (Icc 0 T) := fun t ht ↦ (hc_deriv t ht).continuousWithinAt
  have hc_cont_prod : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ c q.2)
      (Set.univ ×ˢ Icc 0 T) :=
    hc_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
  have hc_nn : ∀ t ∈ Icc 0 T, 0 ≤ c t := fun t ht ↦
    valueErrorBound_nonneg hQ hdelta_hBar_nn ht.1 fun τ hτ ↦
      hdelta_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩
  let Vlo : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ quadValueFunction ΦBar PPlus sPlus rPlus x t - c t
  let Vup : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ quadValueFunction ΦBar PMinus sMinus rMinus x t + c t
  have hSub_true : IsClassicalHJSubsol Htrue T Vlo := by
    refine ⟨hSub_proj.1.sub hc_cont_prod, fun x t ht ↦ ?_⟩
    have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    obtain ⟨vt, gx, hvdt, hvdx, hpde⟩ := hSub_proj.2 x t ht
    have hgrad : HasGradientAt (fun z ↦ Vlo z t) gx x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [sub_zero] using hvdx.hasFDerivAt.fun_sub (hasFDerivAt_const (c t) x)
    have hpert : |Htrue x gx t - Hproj x gx t| ≤ c' t :=
      abs_hjHamiltonian_sub_proj_le hQ (hproj x) (hobs t ht_Icc x)
    have hhigh := (abs_le.mp hpert).2
    refine ⟨vt - c' t, gx, hvdt.fun_sub (hc_deriv t ht_Icc), hgrad, ?_⟩
    linarith
  have hSup_true : IsClassicalHJSupersol Htrue T Vup := by
    refine ⟨hSup_proj.1.add hc_cont_prod, fun x t ht ↦ ?_⟩
    have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    obtain ⟨vt, gx, hvdt, hvdx, hpde⟩ := hSup_proj.2 x t ht
    have hgrad : HasGradientAt (fun z ↦ Vup z t) gx x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [add_zero] using hvdx.hasFDerivAt.fun_add (hasFDerivAt_const (c t) x)
    have hpert : |Htrue x gx t - Hproj x gx t| ≤ c' t :=
      abs_hjHamiltonian_sub_proj_le hQ (hproj x) (hobs t ht_Icc x)
    have hlow := (abs_le.mp hpert).1
    refine ⟨vt + c' t, gx, hvdt.fun_add (hc_deriv t ht_Icc), hgrad, ?_⟩
    linarith
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hM_psd : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).PosSemidef := fun x ↦
    (posDef_koopmanMetricR1 hR (hΦ_unit x)).inv.posSemidef
  have hM_symm : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).IsSymm := fun x ↦
    Matrix.isHermitian_iff_isSymm.mp (hM_psd x).isHermitian
  have hM_pull : ∀ x (w : EuclideanSpace ℝ (Fin N)),
      ⟪matCLM (jacobianMatrix ΦBar x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix ΦBar x)ᵀ w)⟫_ℝ ≤
        ‖matCLM RBarPlus‖ * ‖w‖ ^ 2 := fun x w ↦ by
    have heq : ⟪matCLM (jacobianMatrix ΦBar x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix ΦBar x)ᵀ w)⟫_ℝ =
        ⟪w, matCLM (liftedMetricRBar R Φ ΦBar x) w⟫_ℝ := by
      rw [liftedMetricRBar_def, matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
        ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
    have hRbar_symm := isSymm_liftedMetricRBar hR_symm hR.isUnit ΦBar (hΦ_unit x)
    have hle := (loewnerLE_iff_inner hRbar_symm hRPlus_symm).mp (hLoewner x).2 w
    rw [heq]
    calc ⟪w, matCLM (liftedMetricRBar R Φ ΦBar x) w⟫_ℝ
        ≤ ⟪w, matCLM RBarPlus w⟫_ℝ := hle
      _ ≤ |⟪w, matCLM RBarPlus w⟫_ℝ| := le_abs_self _
      _ ≤ ‖w‖ * ‖matCLM RBarPlus w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖matCLM RBarPlus‖ * ‖w‖) := by gcongr; exact (matCLM RBarPlus).le_opNorm _
      _ = ‖matCLM RBarPlus‖ * ‖w‖ ^ 2 := by ring
  obtain ⟨cPP, cSP, hcPP, hcSP, hgradLo⟩ := exists_grad_linear_growth_quadValueFunction_add hT
    rPlus (fun t ↦ -c t) (fun x ↦ (hΦBar_eig x).1) hsysPlus.1.continuousOn
    (fun t ht ↦ (hsysPlus.2.1 t ht).continuousWithinAt) hPPlus_symm
  obtain ⟨cPM, cSM, hcPM, hcSM, hgradUp⟩ := exists_grad_linear_growth_quadValueFunction_add hT
    rMinus c (fun x ↦ (hΦBar_eig x).1) hsysMinus.1.continuousOn
    (fun t ht ↦ (hsysMinus.2.1 t ht).continuousWithinAt) hPMinus_symm
  refine ⟨hSub_true, hSup_true, fun V hV h0P h0M hcompP hcompM x t ht ↦ ?_⟩
  have h0_lo : ∀ z, Vlo z 0 ≤ V z 0 := fun z ↦ by
    dsimp only [Vlo, c]; rw [valueErrorBound_zero, sub_zero]; exact h0P z
  have h0_up : ∀ z, V z 0 ≤ Vup z 0 := fun z ↦ by
    dsimp only [Vup, c]; rw [valueErrorBound_zero, add_zero]; exact h0M z
  have hcomp_lo : IsKoopmanComparableOn ΦBar Vlo V T :=
    hcompP.mono fun z τ hτ ↦ by dsimp only [Vlo]; linarith [hc_nn τ hτ]
  have hcomp_up : IsKoopmanComparableOn ΦBar V Vup T :=
    hcompM.mono fun z τ hτ ↦ by dsimp only [Vup]; linarith [hc_nn τ hτ]
  exact ⟨comparison_classicalSubsol_viscositySupersol_of_koopmanGrowth hSub_true hV.2 h0_lo
      hM_symm hM_psd hΦBar_eig hΦBar_cont (norm_nonneg _) hcPP hcSP hM_pull
      (fun z τ hτ gx hgx ↦ hgradLo z τ hτ gx (by simpa only [Vlo, sub_eq_add_neg] using hgx))
      hcomp_lo x t ht,
    comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth hV.1 hSup_true h0_up
      hM_symm hM_psd hΦBar_eig hΦBar_cont (norm_nonneg _) hcPM hcSM hM_pull
      hgradUp hcomp_up x t ht⟩

end RepairedTheorem2

section Theorem2Errata

/-- **Erratum 3 disproof (Theorem 3 `\label{theorem2}`, Eq. (51), line 922)**: the paper prints
`|V - V_Φ| ≤ λ_max(Q⁻¹) ∫₀ᵗ (δ_h/2 + δ(τ)) dτ`, omitting the factor `δ_h`.
For `n = p = 1`, `f(x) = -x`, `Φ(x) = x`, `Λ = -1`, `R = 1`, `Q = 1`, `h(x) = 4`, `C = 0`,
`y(t) = 4`, `V(x, t) = ‖x‖²`, and `V_Φ(x, t) = ‖x‖² + 8t`, both `V` and `V_Φ` are exact
classical and viscosity solutions on `[0, 1]` sharing initial value `V(x, 0) = V_Φ(x, 0)`,
mutually Koopman-comparable (`IsKoopmanComparableOn Φ`, even though `V_Φ - V = 8t` is a constant
bias not vanishing at infinity), with `‖h(x) - C Φ(x)‖ ≤ 4` and `‖y(t) - h(x)‖ ≤ 0`, yet
`|V(0, 1) - V_Φ(0, 1)| = 8 > 2` (whereas the repaired `valueErrorBound Q 4 0 1 = 8` is sharp). -/
theorem erratum_theorem2_missing_delta_h :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let Lam : Matrix (Fin 1) (Fin 1) ℝ := -1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (4 : ℝ))
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let y : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (4 : ℝ))
    let V : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x _ ↦ ‖x‖ ^ 2
    let VPhi : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ ‖x‖ ^ 2 + 8 * t
    IsKoopmanPrincipalEigOn f Set.univ Lam Φ ∧
      IsClassicalHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V ∧
      IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V ∧
      IsClassicalHJSol
        (hjHamiltonian f (fun z ↦ matCLM C (Φ z)) (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y)
        1 VPhi ∧
      IsViscosityHJSol
        (hjHamiltonian f (fun z ↦ matCLM C (Φ z)) (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y)
        1 VPhi ∧
      (∀ x, V x 0 = VPhi x 0) ∧
      IsKoopmanComparableOn Φ V VPhi 1 ∧
      IsKoopmanComparableOn Φ VPhi V 1 ∧
      (∀ x, ‖h x - matCLM C (Φ x)‖ ≤ 4) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖y t - h x‖ ≤ 0) ∧
      |V 0 1 - VPhi 0 1| = 8 ∧
      maxEigenvalue Q⁻¹ * ∫ _ in (0 : ℝ)..1, ((4 : ℝ) / 2 + 0) = 2 ∧
      maxEigenvalue Q⁻¹ * ∫ _ in (0 : ℝ)..1, ((4 : ℝ) / 2 + 0) < |V 0 1 - VPhi 0 1| := by
  intro f Φ Lam R Q h C y V VPhi
  have heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ := by
    intro x _
    refine ⟨differentiableAt_id, ?_⟩
    rw [fderiv_fun_id, ContinuousLinearMap.id_apply, matCLM_neg, matCLM_one, neg_apply,
      ContinuousLinearMap.id_apply]
  have hJ : ∀ x, jacobianMatrix Φ x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    apply matCLM_injective
    rw [matCLM_jacobianMatrix, fderiv_fun_id, matCLM_one]
  have hR1_inv : ∀ x, (koopmanMetricR1 R Φ x)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    rw [koopmanMetricR1_inv isUnit_one (by rw [hJ x]; exact isUnit_one), hJ x,
      Matrix.transpose_one, inv_one, Matrix.mul_one, Matrix.mul_one]
  have hP2_symm : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
    ext i j
    fin_cases i; fin_cases j
    simp
  have hgrad_sq : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := fun x ↦ by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * ⟪z, matCLM ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z⟫_ℝ := by
      ext z
      rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    simpa only [hfun, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply] using
      hasGradientAt_half_quadratic hP2_symm x
  have hcont_norm_sq : Continuous fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ‖q.1‖ ^ 2 :=
    (continuous_norm.comp continuous_fst).pow 2
  have hV_cl :
      IsClassicalHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V := by
    refine ⟨hcont_norm_sq.continuousOn, fun x t _ ↦ ?_⟩
    refine ⟨0, (2 : ℝ) • x, hasDerivWithinAt_const t (Icc 0 1) (‖x‖ ^ 2), hgrad_sq x, ?_⟩
    rw [hjHamiltonian_def, hR1_inv x]
    dsimp only [f, h, y, Q]
    simp only [inv_one, matCLM_one, ContinuousLinearMap.id_apply, sub_self, map_zero,
      inner_zero_right, mul_zero, sub_zero, inner_smul_left, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hV_visc :
      IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V :=
    ⟨hV_cl.subsol.isViscosityHJSubsol, hV_cl.supersol.isViscosityHJSupersol⟩
  have hnorm_y : ∀ t, ‖y t‖ ^ 2 = (16 : ℝ) := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [y, dotProduct, Fin.sum_univ_one]
    norm_num
  have hVPhi_cl : IsClassicalHJSol
      (hjHamiltonian f (fun z ↦ matCLM C (Φ z)) (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y)
      1 VPhi := by
    have hcont_VPhi :
        Continuous fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ‖q.1‖ ^ 2 + 8 * q.2 :=
      hcont_norm_sq.add (continuous_const.mul continuous_snd)
    refine ⟨hcont_VPhi.continuousOn, fun x t _ ↦ ?_⟩
    have hdt : HasDerivWithinAt (VPhi x) 8 (Icc 0 1) t :=
      ((hasDerivWithinAt_const t (Icc 0 1) (‖x‖ ^ 2)).fun_add
        ((hasDerivWithinAt_id t (Icc 0 1)).const_mul (8 : ℝ))).congr_deriv (by simp)
    have hdx : HasGradientAt (fun z ↦ VPhi z t) ((2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [VPhi, add_zero] using
        (hgrad_sq x).hasFDerivAt.fun_add (hasFDerivAt_const (8 * t) x)
    refine ⟨8, (2 : ℝ) • x, hdt, hdx, ?_⟩
    rw [hjHamiltonian_def, hR1_inv x]
    dsimp only [f, C, Q]
    simp only [matCLM_zero, zero_apply, sub_zero, inv_one, matCLM_one,
      ContinuousLinearMap.id_apply, inner_smul_left, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm_y t]
    ring
  have hVPhi_visc : IsViscosityHJSol
      (hjHamiltonian f (fun z ↦ matCLM C (Φ z)) (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y)
      1 VPhi :=
    ⟨hVPhi_cl.subsol.isViscosityHJSubsol, hVPhi_cl.supersol.isViscosityHJSupersol⟩
  have h0 : ∀ x, V x 0 = VPhi x 0 := fun x ↦ by simp [V, VPhi]
  have hΦ_proper : ∀ M : ℝ, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin 1), R ≤ ‖x‖ → M ≤ ‖Φ x‖ :=
    fun M ↦ ⟨max M 1, by positivity, fun x hx ↦ (le_max_left M 1).trans hx⟩
  have hcomp1 : IsKoopmanComparableOn Φ V VPhi 1 :=
    isKoopmanComparableOn_of_bddAbove_proper (C := 0)
      (fun x t ht ↦ by dsimp only [V, VPhi]; linarith [ht.1]) hΦ_proper
  have hcomp2 : IsKoopmanComparableOn Φ VPhi V 1 :=
    isKoopmanComparableOn_of_bddAbove_proper (C := 8)
      (fun x t ht ↦ by dsimp only [V, VPhi]; linarith [ht.2]) hΦ_proper
  have hproj : ∀ x, ‖h x - matCLM C (Φ x)‖ ≤ 4 := fun x ↦ by
    have hsq : ‖h x - matCLM C (Φ x)‖ ^ 2 = (4 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [h, C, matCLM_zero, zero_apply, sub_zero, dotProduct, Fin.sum_univ_one]
      norm_num
    nlinarith [norm_nonneg (h x - matCLM C (Φ x))]
  have hobs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖y t - h x‖ ≤ 0 := fun t _ x ↦ by
    simp [y, h]
  have hval_diff : |V 0 1 - VPhi 0 1| = 8 := by
    simp only [V, VPhi, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_one, zero_add, zero_sub, abs_neg]
    norm_num
  have hpaper : maxEigenvalue Q⁻¹ * ∫ _ in (0 : ℝ)..1, ((4 : ℝ) / 2 + 0) = 2 := by
    simp only [Q, inv_one, maxEigenvalue_one, one_mul, add_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    norm_num
  refine ⟨heig, hV_cl, hV_visc, hVPhi_cl, hVPhi_visc, h0, hcomp1, hcomp2, hproj, hobs, hval_diff,
    hpaper, ?_⟩
  rw [hval_diff, hpaper]
  norm_num

/-- **Erratum 4 disproof (Assumption 4, Eq. (50), lines 913–914)**: Assumption 4 omits the square
on the norm, writing `g x ≥ g x₀ + (γ / 2) * ‖x₀ - x‖` for all `x`. In every positive dimension
`[NeZero n]`, no function `g` differentiable at `x₀` with `fderiv ℝ g x₀ = 0` can satisfy this
linear lower bound for any `γ > 0`. -/
theorem erratum_theorem2_linear_vs_quadratic_convexity {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hg : DifferentiableAt ℝ g x₀) (hfd : fderiv ℝ g x₀ = 0) (hγ : 0 < γ) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin n), g x ≥ g x₀ + (γ / 2) * ‖x₀ - x‖ := by
  intro hlin
  have hb : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 x₀, ‖g x - g x₀‖ ≤ (γ / 4) * ‖x - x₀‖ := by
    have h1 := hasFDerivAt_iff_isLittleO.mp hg.hasFDerivAt
    rw [hfd] at h1
    filter_upwards [h1.bound (by positivity : (0 : ℝ) < γ / 4)] with x hx
    rw [zero_apply, sub_zero] at hx
    exact hx
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hsmul : Tendsto (fun t : ℝ ↦ t • e) (𝓝 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t • e) (𝓝 0) (𝓝 ((0 : ℝ) • e)) :=
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).smul_const e
    rwa [zero_smul] at ht0
  have htend : Tendsto (fun t : ℝ ↦ x₀ + t • e) (𝓝[>] 0) (𝓝 x₀) := by
    have hadd : Tendsto (fun t : ℝ ↦ x₀ + t • e) (𝓝 0) (𝓝 (x₀ + 0)) :=
      tendsto_const_nhds.add hsmul
    rw [add_zero] at hadd
    exact hadd.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖g (x₀ + t • e) - g x₀‖ ≤ (γ / 4) * ‖(x₀ + t • e) - x₀‖ ∧ 0 < t :=
    (htend.eventually hb).and self_mem_nhdsWithin
  obtain ⟨t, hup, ht_pos⟩ := hev.exists
  have hlow := hlin (x₀ + t • e)
  have hnorm_te : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
  have hnorm_add : ‖(x₀ + t • e) - x₀‖ = t := by
    have heq : (x₀ + t • e) - x₀ = t • e := by abel
    rw [heq, hnorm_te]
  have hnorm_sub : ‖x₀ - (x₀ + t • e)‖ = t := by
    have heq : x₀ - (x₀ + t • e) = -(t • e) := by abel
    rw [heq, norm_neg, hnorm_te]
  rw [hnorm_add] at hup
  rw [hnorm_sub] at hlow
  have hle : g (x₀ + t • e) - g x₀ ≤ (γ / 4) * t := (abs_le.mp hup).2
  nlinarith

end Theorem2Errata

end Papers.arxiv_2606_30487
