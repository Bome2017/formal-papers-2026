module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Boundary Value Correction for the Boundary Element Method", arXiv:2609.31555,
   https://arxiv.org/abs/2609.31555. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31555.Stability
public import Papers.arxiv_2609_31555.GeometryTaylor
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Well-Posedness, Best Approximation, Convergence Rates, and Reduced Formulation

Main stability-to-convergence results for Erik Burman, Peter Hansbo, and Mats G. Larson,
*Boundary Value Correction for the Boundary Element Method* (`arXiv:2609.31555`):

1. **Galerkin orthogonality and discrete consistency** (Section 4.3, Lemma `lem:galortho`):
   `correctedCalderonForm_exact_sub_dirichletLoad`, `galerkin_orthogonality`, and
   `abs_remainder_pairing_le`.
2. **Discrete well-posedness and Céa best-approximation bound** (Section 4.4,
   Propositions `prop:exist_uniqueness` and `prop:best_approximation`):
   `existsUnique_discreteCorrectedSolution` and `best_approximation_error_bound`.
3. **Surface approximation, main a priori error theorem, and $P_k/P_{k-1}$ rates**
   (Section 4.5, Theorem `thm:main` and Corollary `corr:rates`):
   `surface_approximation_error_le`, `main_discrete_wellPosedness_and_error`,
   `convergence_rate_k1`, `convergence_rate_k2`, and `convergence_rate_k3`.
4. **Reduced formulation eliminating the hypersingular operator** (Section 5, `rem:reduced`):
   `reducedForm_of_eliminated_system`, `reducedForm_continuous`, `reducedForm_coercive`,
   `existsUnique_discreteReducedSolution`, `reducedForm_consistency`,
   `reduced_dirichlet_postprocessing_error_le`.
5. **Intended-domain non-vacuity witness**: `exists_nondegenerate_corrected_bem_witness`.

## Main declarations

* `Papers.arxiv_2609_31555.galerkin_orthogonality`
* `Papers.arxiv_2609_31555.abs_remainder_pairing_le`
* `Papers.arxiv_2609_31555.existsUnique_discreteCorrectedSolution`
* `Papers.arxiv_2609_31555.best_approximation_error_bound`
* `Papers.arxiv_2609_31555.surface_approximation_error_le`
* `Papers.arxiv_2609_31555.main_discrete_wellPosedness_and_error`
* `Papers.arxiv_2609_31555.convergence_rate_k1`,
  `Papers.arxiv_2609_31555.convergence_rate_k2`,
  `Papers.arxiv_2609_31555.convergence_rate_k3`
* `Papers.arxiv_2609_31555.reducedForm_of_eliminated_system`,
  `Papers.arxiv_2609_31555.reducedForm_continuous`,
  `Papers.arxiv_2609_31555.reducedForm_coercive`,
  `Papers.arxiv_2609_31555.existsUnique_discreteReducedSolution`,
  `Papers.arxiv_2609_31555.reducedForm_consistency`,
  `Papers.arxiv_2609_31555.reduced_dirichlet_postprocessing_error_le`
* `Papers.arxiv_2609_31555.exists_nondegenerate_corrected_bem_witness`

## Source correspondence

* `analysis_v5.tex`
* `remark_reduced.tex` (,
  –)

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2609_31555

section ConvergenceAnalysis

variable {Γh : Type*} [MeasurableSpace Γh] {μΓh : Measure Γh}
  {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedSpace ℝ HminusHalf]
  [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]

/-! ### 1. Bilinearity Helpers and Galerkin Orthogonality (Lemma `lem:galortho`) -/

private lemma correctedCalderonForm_sub_left
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p₁ p₂ q : Lp ℝ 2 μΓh × Hhalf) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ (p₁ - p₂) q =
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p₁ q -
        correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p₂ q := by
  simp only [correctedCalderonForm_def, BoundaryElement.skewCalderonForm_def,
    dirichletPenaltyForm_def, Prod.fst_sub, Prod.snd_sub, map_sub, sub_apply,
    inner_add_left, inner_sub_left]
  ring

private lemma correctedCalderonForm_add_left
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p₁ p₂ q : Lp ℝ 2 μΓh × Hhalf) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ (p₁ + p₂) q =
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p₁ q +
        correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p₂ q := by
  simp only [correctedCalderonForm_def, BoundaryElement.skewCalderonForm_def,
    dirichletPenaltyForm_def, Prod.fst_add, Prod.snd_add, map_add, add_apply,
    inner_add_left]
  ring

private lemma correctedCalderonForm_smul_left
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (c : ℝ) (p q : Lp ℝ 2 μΓh × Hhalf) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ (c • p) q =
      c * correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q := by
  simp only [correctedCalderonForm_def, BoundaryElement.skewCalderonForm_def,
    dirichletPenaltyForm_def, Prod.smul_fst, Prod.smul_snd, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, conj_trivial]
  ring

private lemma correctedCalderonForm_add_right
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q₁ q₂ : Lp ℝ 2 μΓh × Hhalf) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p (q₁ + q₂) =
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q₁ +
        correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q₂ := by
  simp only [correctedCalderonForm_def, BoundaryElement.skewCalderonForm_def,
    dirichletPenaltyForm_def, Prod.fst_add, Prod.snd_add, map_add, add_apply,
    inner_add_left, inner_add_right]
  ring

private lemma correctedCalderonForm_smul_right
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (c : ℝ) (p q : Lp ℝ 2 μΓh × Hhalf) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p (c • q) =
      c * correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q := by
  simp only [correctedCalderonForm_def, BoundaryElement.skewCalderonForm_def,
    dirichletPenaltyForm_def, Prod.smul_fst, Prod.smul_snd, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inner_smul_right]
  ring

private lemma correctedErrorNorm_add_le
    {ρ : Γh → ℝ} (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_int1 : ∀ f : Lp ℝ 2 μΓh, Integrable (fun x ↦ ρ x * (f x) ^ 2) μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (p q : Lp ℝ 2 μΓh × Hhalf) :
    correctedErrorNorm ιMinus ιHalf γ ρ (p + q) ≤
      correctedErrorNorm ιMinus ιHalf γ ρ p + correctedErrorNorm ιMinus ιHalf γ ρ q := by
  simp only [correctedErrorNorm_def, Prod.fst_add, Prod.snd_add, map_add]
  have h1 := norm_add_le (ιMinus p.1) (ιMinus q.1)
  have h2 := norm_add_le p.2 q.2
  have h3 := mul_le_mul_of_nonneg_left (norm_add_le (ιHalf p.2) (ιHalf q.2)) (Real.sqrt_nonneg γ)
  have h4 : weightedL2Norm μΓh ρ (p.1 + q.1) ≤
      weightedL2Norm μΓh ρ p.1 + weightedL2Norm μΓh ρ q.1 := by
    have hnn_sum : 0 ≤ weightedL2Norm μΓh ρ p.1 + weightedL2Norm μΓh ρ q.1 :=
      add_nonneg (weightedL2Norm_nonneg _ _ _) (weightedL2Norm_nonneg _ _ _)
    rw [← sq_le_sq₀ (weightedL2Norm_nonneg _ _ _) hnn_sum,
      weightedL2Norm_sq_eq hρ_nonneg (p.1 + q.1)]
    have hint_m : Integrable (fun x ↦ ρ x * (p.1 x * q.1 x)) μΓh := by
      refine (((hρ_int1 p.1).add (hρ_int1 q.1)).div_const 2).mono' ?_ ?_
      · exact ((hρ_int1 (p.1 + q.1)).sub ((hρ_int1 p.1).add (hρ_int1 q.1))).div_const 2
          |>.aestronglyMeasurable.congr (by
            filter_upwards [Lp.coeFn_add p.1 q.1] with x hx
            simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
            rw [hx]; ring)
      · filter_upwards [hρ_nonneg] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, abs_mul, Pi.add_apply]
        have : 2 * (|p.1 x| * |q.1 x|) ≤ (p.1 x) ^ 2 + (q.1 x) ^ 2 := by
          have := sq_nonneg (|p.1 x| - |q.1 x|)
          linarith [sq_abs (p.1 x), sq_abs (q.1 x)]
        nlinarith
    have hcs_int : (∫ x, ρ x * (p.1 x * q.1 x) ∂μΓh) ≤
        weightedL2Norm μΓh ρ p.1 * weightedL2Norm μΓh ρ q.1 := by
      by_cases hp0 : weightedL2Norm μΓh ρ p.1 = 0
      · rw [hp0, zero_mul]
        have hp_int0 : (∫ x, ρ x * (p.1 x) ^ 2 ∂μΓh) = 0 := by
          rw [← weightedL2Norm_sq_eq hρ_nonneg p.1, hp0]; ring
        have hae0 : ∀ᵐ x ∂μΓh, ρ x * (p.1 x) ^ 2 = 0 := by
          rw [integral_eq_zero_iff_of_nonneg_ae] at hp_int0
          · exact hp_int0
          · filter_upwards [hρ_nonneg] with x hx; exact mul_nonneg hx (sq_nonneg _)
          · exact hρ_int1 p.1
        have hae_prod : ∀ᵐ x ∂μΓh, ρ x * (p.1 x * q.1 x) = 0 := by
          filter_upwards [hae0] with x hpx
          rcases mul_eq_zero.mp hpx with hρ0 | hp20
          · simp [hρ0]
          · simp [sq_eq_zero_iff.mp hp20]
        rw [integral_eq_zero_of_ae hae_prod]
      · by_cases hq0 : weightedL2Norm μΓh ρ q.1 = 0
        · rw [hq0, mul_zero]
          have hq_int0 : (∫ x, ρ x * (q.1 x) ^ 2 ∂μΓh) = 0 := by
            rw [← weightedL2Norm_sq_eq hρ_nonneg q.1, hq0]; ring
          have hae0 : ∀ᵐ x ∂μΓh, ρ x * (q.1 x) ^ 2 = 0 := by
            rw [integral_eq_zero_iff_of_nonneg_ae] at hq_int0
            · exact hq_int0
            · filter_upwards [hρ_nonneg] with x hx; exact mul_nonneg hx (sq_nonneg _)
            · exact hρ_int1 q.1
          have hae_prod : ∀ᵐ x ∂μΓh, ρ x * (p.1 x * q.1 x) = 0 := by
            filter_upwards [hae0] with x hqx
            rcases mul_eq_zero.mp hqx with hρ0 | hq20
            · simp [hρ0]
            · simp [sq_eq_zero_iff.mp hq20]
          rw [integral_eq_zero_of_ae hae_prod]
        · set a := weightedL2Norm μΓh ρ p.1
          set b := weightedL2Norm μΓh ρ q.1
          have ha : 0 < a := lt_of_le_of_ne (weightedL2Norm_nonneg _ _ _) (Ne.symm hp0)
          have hb : 0 < b := lt_of_le_of_ne (weightedL2Norm_nonneg _ _ _) (Ne.symm hq0)
          have hscaled : ∀ᵐ x ∂μΓh, 2 * (ρ x * (p.1 x * q.1 x)) ≤
              (b / a) * (ρ x * (p.1 x) ^ 2) + (a / b) * (ρ x * (q.1 x) ^ 2) := by
            filter_upwards [hρ_nonneg] with x hx
            have hsq : 0 ≤ ρ x * (Real.sqrt (b / a) * p.1 x - Real.sqrt (a / b) * q.1 x) ^ 2 :=
              mul_nonneg hx (sq_nonneg _)
            have hsr1 : Real.sqrt (b / a) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
            have hsr2 : Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
            have hdiv1 : (b / a) * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
            have hsr12 : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
              rw [← Real.sqrt_mul (div_nonneg hb.le ha.le), hdiv1, Real.sqrt_one]
            have hid : ρ x * (Real.sqrt (b / a) * p.1 x - Real.sqrt (a / b) * q.1 x) ^ 2 =
                Real.sqrt (b / a) ^ 2 * (ρ x * (p.1 x) ^ 2) +
                Real.sqrt (a / b) ^ 2 * (ρ x * (q.1 x) ^ 2) -
                2 * (Real.sqrt (b / a) * Real.sqrt (a / b)) * (ρ x * (p.1 x * q.1 x)) := by ring
            rw [hid, hsr1, hsr2, hsr12] at hsq
            linarith
          have hint_le := integral_mono_ae (hint_m.const_mul 2)
            (((hρ_int1 p.1).const_mul (b / a)).add ((hρ_int1 q.1).const_mul (a / b))) hscaled
          simp only [Pi.add_apply] at hint_le
          rw [integral_const_mul, integral_add ((hρ_int1 p.1).const_mul _)
            ((hρ_int1 q.1).const_mul _), integral_const_mul, integral_const_mul,
            ← weightedL2Norm_sq_eq hρ_nonneg p.1, ← weightedL2Norm_sq_eq hρ_nonneg q.1] at hint_le
          have hrhs_eq : (b / a) * a ^ 2 + (a / b) * b ^ 2 = 2 * (a * b) := by
            field_simp [ha.ne', hb.ne']; ring
          linarith
    have hexp : (∫ x, ρ x * ((p.1 + q.1) x) ^ 2 ∂μΓh) =
        (∫ x, ρ x * (p.1 x) ^ 2 ∂μΓh) + 2 * (∫ x, ρ x * (p.1 x * q.1 x) ∂μΓh) +
        (∫ x, ρ x * (q.1 x) ^ 2 ∂μΓh) := by
      have hae_eq : (fun x ↦ ρ x * ((p.1 + q.1) x) ^ 2) =ᵐ[μΓh]
          (fun x ↦ ρ x * (p.1 x) ^ 2 + 2 * (ρ x * (p.1 x * q.1 x)) + ρ x * (q.1 x) ^ 2) := by
        filter_upwards [Lp.coeFn_add p.1 q.1] with x hx
        simp only [Pi.add_apply] at hx
        rw [hx]; ring
      rw [integral_congr_ae hae_eq]
      have h12 : (∫ x, ρ x * (p.1 x) ^ 2 + 2 * (ρ x * (p.1 x * q.1 x)) + ρ x * (q.1 x) ^ 2 ∂μΓh) =
          (∫ x, ρ x * (p.1 x) ^ 2 + 2 * (ρ x * (p.1 x * q.1 x)) ∂μΓh) +
            (∫ x, ρ x * (q.1 x) ^ 2 ∂μΓh) :=
        integral_add ((hρ_int1 p.1).add (hint_m.const_mul 2)) (hρ_int1 q.1)
      have h1' : (∫ x, ρ x * (p.1 x) ^ 2 + 2 * (ρ x * (p.1 x * q.1 x)) ∂μΓh) =
          (∫ x, ρ x * (p.1 x) ^ 2 ∂μΓh) + 2 * (∫ x, ρ x * (p.1 x * q.1 x) ∂μΓh) := by
        rw [integral_add (hρ_int1 p.1) (hint_m.const_mul 2), integral_const_mul]
      rw [h12, h1']
    rw [hexp, ← weightedL2Norm_sq_eq hρ_nonneg p.1, ← weightedL2Norm_sq_eq hρ_nonneg q.1]
    nlinarith
  linarith

/-- **Exact consistency residual identity** (`\eqref{eq:variant-residual-one}`): for exact Cauchy
traces $x = (\lambda^\Gamma, u^\Gamma)$ satisfying the Calderón relations and
$g_h = u^\Gamma + \rho\lambda^\Gamma + r_h$,
$\mathcal{A}_h(x, (\mu, v)) - \mathcal{L}_D(\mu, v) =
-\langle r_h, \gamma v + \mu \rangle_{\Gamma_h}$. -/
theorem correctedCalderonForm_exact_sub_dirichletLoad
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (hpivot : ∀ (lam : Lp ℝ 2 μΓh) (v : Hhalf), ⟪lam, ιHalf v⟫_ℝ = duality (ιMinus lam) v)
    {lamΓ : Lp ℝ 2 μΓh} {uΓ : Hhalf} {gh rh : Lp ℝ 2 μΓh}
    (hCald1 : ∀ mu : HminusHalf,
      duality mu uΓ = (1 / 2 : ℝ) * duality mu uΓ - duality mu (K uΓ) +
        duality mu (V (ιMinus lamΓ)))
    (hCald2 : ∀ v : Hhalf,
      duality (ιMinus lamΓ) v = (1 / 2 : ℝ) * duality (ιMinus lamΓ) v +
        duality (K' (ιMinus lamΓ)) v + duality (D uΓ) v)
    (hTaylor : gh = ιHalf uΓ + mulρ lamΓ + rh)
    (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ (lamΓ, uΓ) (mu, v) -
      dirichletLoad ιHalf γ gh (mu, v) = -⟪rh, γ • ιHalf v + mu⟫_ℝ := by
  rw [correctedCalderonForm_def,
    BoundaryElement.skewCalderonForm_eq_half_pairing duality V K K' D hCald1 hCald2
      (ιMinus mu) v,
    dirichletPenaltyForm_apply, dirichletLoad_apply, hTaylor, ← hpivot mu uΓ, ← hpivot lamΓ v,
    real_inner_comm (ιHalf uΓ) mu, inner_add_left, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_right, inner_smul_right, inner_add_left, inner_add_left]
  ring

/-- **Lemma `lem:galortho` (`\eqref{eq:galortho}`)**: Galerkin orthogonality with Taylor
remainder forcing: for any discrete solution $x_h \in \mathcal{V}_h$,
$\mathcal{A}_h(x - x_h, (\mu_h, v_h)) = -\langle r_h, \gamma v_h + \mu_h \rangle_{\Gamma_h}$
for all $(\mu_h, v_h) \in \mathcal{V}_h$. -/
theorem galerkin_orthogonality
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (hpivot : ∀ (lam : Lp ℝ 2 μΓh) (v : Hhalf), ⟪lam, ιHalf v⟫_ℝ = duality (ιMinus lam) v)
    {lamΓ : Lp ℝ 2 μΓh} {uΓ : Hhalf} {gh rh : Lp ℝ 2 μΓh}
    (hCald1 : ∀ mu : HminusHalf,
      duality mu uΓ = (1 / 2 : ℝ) * duality mu uΓ - duality mu (K uΓ) +
        duality mu (V (ιMinus lamΓ)))
    (hCald2 : ∀ v : Hhalf,
      duality (ιMinus lamΓ) v = (1 / 2 : ℝ) * duality (ιMinus lamΓ) v +
        duality (K' (ιMinus lamΓ)) v + duality (D uΓ) v)
    (hTaylor : gh = ιHalf uΓ + mulρ lamΓ + rh)
    {Vh : Submodule ℝ (Lp ℝ 2 μΓh × Hhalf)}
    {xh : Lp ℝ 2 μΓh × Hhalf}
    (hxh : IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ mulρ gh Vh xh)
    {zh : Lp ℝ 2 μΓh × Hhalf} (hzh : zh ∈ Vh) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ ((lamΓ, uΓ) - xh) zh =
      -⟪rh, γ • ιHalf zh.2 + zh.1⟫_ℝ := by
  rw [isDiscreteCorrectedSolution_def] at hxh
  rw [correctedCalderonForm_sub_left, hxh.2 zh hzh]
  exact correctedCalderonForm_exact_sub_dirichletLoad duality V K K' D ιMinus ιHalf γ mulρ
    hpivot hCald1 hCald2 hTaylor zh.1 zh.2

/-- **Discrete residual dual bound (`\eqref{eq:cs_block}`–`\eqref{eq:discrete-residual-bound}`)**:
combining Cauchy--Schwarz in $L^2(\Gamma_h)$ with the discrete flux inverse estimate
$\|\gamma^{-1/2}\mu_h\|_{L^2(\Gamma_h)} \le
C_{\mathrm{inv}} \|\iota_{-1/2}\mu_h\|_{H^{-1/2}(\Gamma_h)}$,
$|\langle r_h, \gamma v_h + \mu_h \rangle_{\Gamma_h}| \le
\max(1, C_{\mathrm{inv}})\,\gamma^{1/2}\|r_h\|_{L^2(\Gamma_h)}
\lvert\!\lvert\!\lvert (\mu_h, v_h) \rvert\!\rvert\!\rvert_{\mathcal{B}}$. -/
theorem abs_remainder_pairing_le
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    {γ C_inv : ℝ} (hγ : 0 < γ)
    (ρ : Γh → ℝ)
    {muh : Lp ℝ 2 μΓh}
    (hinv : Real.sqrt γ⁻¹ * ‖muh‖ ≤ C_inv * ‖ιMinus muh‖)
    (rh : Lp ℝ 2 μΓh) (vh : Hhalf) :
    |⟪rh, γ • ιHalf vh + muh⟫_ℝ| ≤
      max 1 C_inv * (Real.sqrt γ * ‖rh‖) *
        correctedErrorNorm ιMinus ιHalf γ ρ (muh, vh) := by
  have hcs1 : |⟪rh, γ • ιHalf vh + muh⟫_ℝ| ≤ ‖rh‖ * ‖γ • ιHalf vh + muh‖ :=
    abs_real_inner_le_norm rh (γ • ιHalf vh + muh)
  have htri : ‖γ • ιHalf vh + muh‖ ≤ γ * ‖ιHalf vh‖ + ‖muh‖ := by
    calc ‖γ • ιHalf vh + muh‖
      _ ≤ ‖γ • ιHalf vh‖ + ‖muh‖ := norm_add_le _ _
      _ = γ * ‖ιHalf vh‖ + ‖muh‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ.le]
  have hsplit : ‖rh‖ * (γ * ‖ιHalf vh‖ + ‖muh‖) =
      (Real.sqrt γ * ‖rh‖) * (Real.sqrt γ * ‖ιHalf vh‖ + Real.sqrt γ⁻¹ * ‖muh‖) := by
    have h1 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
    have h2 : Real.sqrt γ * Real.sqrt γ⁻¹ = 1 := by
      rw [← Real.sqrt_mul hγ.le, mul_inv_cancel₀ hγ.ne', Real.sqrt_one]
    calc ‖rh‖ * (γ * ‖ιHalf vh‖ + ‖muh‖)
      _ = ‖rh‖ * ((Real.sqrt γ * Real.sqrt γ) * ‖ιHalf vh‖ +
            (Real.sqrt γ * Real.sqrt γ⁻¹) * ‖muh‖) := by rw [h1, h2, one_mul]
      _ = (Real.sqrt γ * ‖rh‖) * (Real.sqrt γ * ‖ιHalf vh‖ + Real.sqrt γ⁻¹ * ‖muh‖) := by ring
  have hnorm_sum : Real.sqrt γ * ‖ιHalf vh‖ + Real.sqrt γ⁻¹ * ‖muh‖ ≤
      max 1 C_inv * correctedErrorNorm ιMinus ιHalf γ ρ (muh, vh) := by
    have h1_le : (1 : ℝ) ≤ max 1 C_inv := le_max_left 1 C_inv
    have hC_le : C_inv ≤ max 1 C_inv := le_max_right 1 C_inv
    have hM_nn : 0 ≤ max 1 C_inv := zero_le_one.trans h1_le
    rw [correctedErrorNorm_apply]
    have hnn_M : 0 ≤ ‖ιMinus muh‖ := norm_nonneg _
    have hnn_H : 0 ≤ ‖vh‖ := norm_nonneg _
    have hnn_w : 0 ≤ weightedL2Norm μΓh ρ muh := weightedL2Norm_nonneg _ _ _
    have hnn_g : 0 ≤ Real.sqrt γ * ‖ιHalf vh‖ := mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg _)
    nlinarith
  calc |⟪rh, γ • ιHalf vh + muh⟫_ℝ|
    _ ≤ ‖rh‖ * ‖γ • ιHalf vh + muh‖ := hcs1
    _ ≤ ‖rh‖ * (γ * ‖ιHalf vh‖ + ‖muh‖) :=
        mul_le_mul_of_nonneg_left htri (norm_nonneg rh)
    _ = (Real.sqrt γ * ‖rh‖) * (Real.sqrt γ * ‖ιHalf vh‖ + Real.sqrt γ⁻¹ * ‖muh‖) := hsplit
    _ ≤ (Real.sqrt γ * ‖rh‖) *
          (max 1 C_inv * correctedErrorNorm ιMinus ιHalf γ ρ (muh, vh)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg rh))
    _ = max 1 C_inv * (Real.sqrt γ * ‖rh‖) *
          correctedErrorNorm ιMinus ιHalf γ ρ (muh, vh) := by ring

/-! ### 2. Discrete Well-Posedness and Best Approximation
(`prop:exist_uniqueness`, `prop:best_approximation`) -/

/-- **Proposition `prop:exist_uniqueness`**: on any finite-dimensional discrete subspace
$\mathcal{V}_h \subset L^2(\Gamma_h) \times H^{1/2}(\Gamma_h)$, uniform coercivity of
$\mathcal{A}_h$ guarantees a unique discrete solution $x_h \in \mathcal{V}_h$ to
$\mathcal{A}_h(x_h, z_h) = \mathcal{L}_D(z_h)$ for every $g_h \in L^2(\Gamma_h)$. -/
theorem existsUnique_discreteCorrectedSolution
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (hιM_inj : Function.Injective ιMinus)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (ρ : Γh → ℝ)
    (Vh : Submodule ℝ (Lp ℝ 2 μΓh × Hhalf)) [FiniteDimensional ℝ Vh]
    {α_B : ℝ} (hα : 0 < α_B)
    (hcoerc : ∀ zh ∈ Vh, α_B * correctedErrorNorm ιMinus ιHalf γ ρ zh ^ 2 ≤
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ zh zh)
    (gh : Lp ℝ 2 μΓh) :
    ∃! xh : Lp ℝ 2 μΓh × Hhalf,
      IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ mulρ gh Vh xh := by
  let A_op : Vh →ₗ[ℝ] Module.Dual ℝ Vh :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ u.1 v.1
          map_add' := fun v₁ v₂ ↦
            correctedCalderonForm_add_right duality V K K' D ιMinus ιHalf γ mulρ u.1 v₁.1 v₂.1
          map_smul' := fun c v ↦ by
            simpa only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul] using
              correctedCalderonForm_smul_right duality V K K' D ιMinus ιHalf γ mulρ c u.1 v.1 }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        exact correctedCalderonForm_add_left duality V K K' D ιMinus ιHalf γ mulρ u₁.1 u₂.1 v.1
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          SetLike.val_smul, smul_eq_mul]
        exact correctedCalderonForm_smul_left duality V K K' D ιMinus ιHalf γ mulρ c u.1 v.1 }
  let L_rhs : Module.Dual ℝ Vh :=
    { toFun := fun v ↦ dirichletLoad ιHalf γ gh v.1
      map_add' := fun v₁ v₂ ↦ by
        simp only [dirichletLoad_def, Submodule.coe_add, Prod.snd_add, Prod.fst_add, map_add,
          smul_add, inner_add_right]
        ring
      map_smul' := fun c v ↦ by
        simp only [dirichletLoad_def, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst, map_smul,
          smul_comm γ c, ← smul_add, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hinj : Function.Injective A_op := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h0 : A_op u u = 0 := by rw [hu]; rfl
    have hlb : α_B * correctedErrorNorm ιMinus ιHalf γ ρ u.1 ^ 2 ≤ 0 := by
      have hc := hcoerc u.1 u.2
      change α_B * correctedErrorNorm ιMinus ιHalf γ ρ u.1 ^ 2 ≤ A_op u u at hc
      linarith
    have hsq0 : correctedErrorNorm ιMinus ιHalf γ ρ u.1 ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hlb hα
    have hn0 : correctedErrorNorm ιMinus ιHalf γ ρ u.1 = 0 :=
      le_antisymm (by nlinarith [correctedErrorNorm_nonneg ιMinus ιHalf γ ρ u.1])
        (correctedErrorNorm_nonneg ιMinus ιHalf γ ρ u.1)
    exact Subtype.ext ((correctedErrorNorm_eq_zero_iff ιHalf hιM_inj γ ρ u.1).mp hn0)
  have hbij : Function.Bijective A_op :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm)).mp hinj⟩
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := hbij.existsUnique L_rhs
  refine ⟨u₀.1, ?_, ?_⟩
  · dsimp only
    rw [isDiscreteCorrectedSolution_def]
    exact ⟨u₀.2, fun zh hzh ↦ congrFun (congrArg DFunLike.coe hu₀) ⟨zh, hzh⟩⟩
  · intro xh hxh
    rw [isDiscreteCorrectedSolution_def] at hxh
    have hEq : A_op ⟨xh, hxh.1⟩ = L_rhs := by
      ext ⟨zh, hzh⟩
      exact hxh.2 zh hzh
    exact congrArg Subtype.val (hu₀_uniq ⟨xh, hxh.1⟩ hEq)

/-- **Proposition `prop:best_approximation` (`\eqref{eq:best}`)**: Céa-type quasi-optimality plus
Taylor remainder bound:
$\lvert\!\lvert\!\lvert x - x_h \rvert\!\rvert\!\rvert_{\mathcal{B}} \le
(1 + M / \alpha_{\mathcal{B}}) \inf_{y_h \in \mathcal{V}_h}
\lvert\!\lvert\!\lvert x - y_h \rvert\!\rvert\!\rvert_{\mathcal{B}} +
\frac{C_{\mathrm{res}}}{\alpha_{\mathcal{B}}} \gamma^{1/2} \|r_h\|_{L^2(\Gamma_h)}$. -/
theorem best_approximation_error_bound
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    {ρ : Γh → ℝ} (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_int1 : ∀ f : Lp ℝ 2 μΓh, Integrable (fun x ↦ ρ x * (f x) ^ 2) μΓh)
    {M α_B C_res : ℝ} (hM : 0 ≤ M) (hα : 0 < α_B) (hC_res : 0 ≤ C_res)
    (hcont : ∀ p q : Lp ℝ 2 μΓh × Hhalf,
      |correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q| ≤
        M * correctedErrorNorm ιMinus ιHalf γ ρ p * correctedErrorNorm ιMinus ιHalf γ ρ q)
    {Vh : Submodule ℝ (Lp ℝ 2 μΓh × Hhalf)}
    (hcoerc : ∀ zh ∈ Vh, α_B * correctedErrorNorm ιMinus ιHalf γ ρ zh ^ 2 ≤
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ zh zh)
    {x xh : Lp ℝ 2 μΓh × Hhalf} (hxh_mem : xh ∈ Vh) {rh : Lp ℝ 2 μΓh}
    (hgal : ∀ zh ∈ Vh,
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ (x - xh) zh =
        -⟪rh, γ • ιHalf zh.2 + zh.1⟫_ℝ)
    (hres : ∀ zh ∈ Vh,
      |⟪rh, γ • ιHalf zh.2 + zh.1⟫_ℝ| ≤
        C_res * (Real.sqrt γ * ‖rh‖) * correctedErrorNorm ιMinus ιHalf γ ρ zh) :
    correctedErrorNorm ιMinus ιHalf γ ρ (x - xh) ≤
      (1 + M / α_B) *
        sInf ((fun yh ↦ correctedErrorNorm ιMinus ιHalf γ ρ (x - yh)) '' (Vh : Set _)) +
      (C_res / α_B) * (Real.sqrt γ * ‖rh‖) := by
  have hpointwise : ∀ yh ∈ Vh,
      correctedErrorNorm ιMinus ιHalf γ ρ (x - xh) ≤
        (1 + M / α_B) * correctedErrorNorm ιMinus ιHalf γ ρ (x - yh) +
        (C_res / α_B) * (Real.sqrt γ * ‖rh‖) := by
    intro yh hyh
    set η : Lp ℝ 2 μΓh × Hhalf := x - yh
    set θ : Lp ℝ 2 μΓh × Hhalf := yh - xh
    have hθ_mem : θ ∈ Vh := Vh.sub_mem hyh hxh_mem
    have hx_split : x - xh = η + θ := by dsimp [η, θ]; abel
    have hθ_norm_le : correctedErrorNorm ιMinus ιHalf γ ρ θ ≤
        (M / α_B) * correctedErrorNorm ιMinus ιHalf γ ρ η +
        (C_res / α_B) * (Real.sqrt γ * ‖rh‖) := by
      rcases eq_or_lt_of_le (correctedErrorNorm_nonneg ιMinus ιHalf γ ρ θ) with hθ0 | hθ_pos
      · rw [← hθ0]
        exact add_nonneg
          (mul_nonneg (div_nonneg hM hα.le) (correctedErrorNorm_nonneg _ _ _ _ η))
          (mul_nonneg (div_nonneg hC_res hα.le)
            (mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg rh)))
      · have hbilin : correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ θ θ =
            -⟪rh, γ • ιHalf θ.2 + θ.1⟫_ℝ -
              correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ η θ := by
          have h1 := hgal θ hθ_mem
          rw [hx_split, correctedCalderonForm_add_left] at h1
          linarith
        have hupper : correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ θ θ ≤
            (C_res * (Real.sqrt γ * ‖rh‖) + M * correctedErrorNorm ιMinus ιHalf γ ρ η) *
              correctedErrorNorm ιMinus ιHalf γ ρ θ := by
          rw [hbilin]
          have h1 : -⟪rh, γ • ιHalf θ.2 + θ.1⟫_ℝ ≤ |⟪rh, γ • ιHalf θ.2 + θ.1⟫_ℝ| :=
            neg_le_abs _
          have h2 : -correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ η θ ≤
              |correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ η θ| :=
            neg_le_abs _
          linarith [hres θ hθ_mem, hcont η θ]
        have hcoer_θ : α_B * correctedErrorNorm ιMinus ιHalf γ ρ θ ^ 2 ≤
            (C_res * (Real.sqrt γ * ‖rh‖) + M * correctedErrorNorm ιMinus ιHalf γ ρ η) *
              correctedErrorNorm ιMinus ιHalf γ ρ θ :=
          (hcoerc θ hθ_mem).trans hupper
        have hrew : α_B * correctedErrorNorm ιMinus ιHalf γ ρ θ ^ 2 =
            (α_B * correctedErrorNorm ιMinus ιHalf γ ρ θ) *
              correctedErrorNorm ιMinus ιHalf γ ρ θ := by ring
        rw [hrew] at hcoer_θ
        have hdiv := le_of_mul_le_mul_right hcoer_θ hθ_pos
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hα]
        linarith
    have htri := correctedErrorNorm_add_le hρ_nonneg hρ_int1 ιMinus ιHalf γ η θ
    rw [← hx_split] at htri
    linarith
  have h1M : 0 < 1 + M / α_B := by positivity
  rw [← sub_le_iff_le_add, ← div_le_iff₀' h1M]
  refine le_csInf ⟨correctedErrorNorm ιMinus ιHalf γ ρ (x - 0), ⟨0, Vh.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨yh, hyh, rfl⟩
  rw [div_le_iff₀' h1M, sub_le_iff_le_add]
  exact hpointwise yh hyh

/-! ### 3. Surface Approximation (`\eqref{eq:approx}`), Main Theorem (`thm:main`),
and Rates (`corr:rates`) -/

/-- **Surface approximation estimate (`\eqref{eq:approx}`)**: combining $H^{1/2}$ interpolation,
Dirichlet nodal interpolation (`\eqref{eq:dirichlet-interpolation}`), and flux $L^2$ projection
(`\eqref{eq:flux-projection}`–`\eqref{eq:negative-projection}`),
$\inf_{y_h \in \mathcal{V}_h}
\lvert\!\lvert\!\lvert (\mu, v) - y_h \rvert\!\rvert\!\rvert_{\mathcal{B}}
\le C_{\mathrm{app}}\,h^{k+1/2}\,(|v|_{H^{k+1}(\mathcal{T}_h)} + |\mu|_{H^k(\mathcal{T}_h)})$. -/
theorem surface_approximation_error_le
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    {ρ : Γh → ℝ} (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    {δ h γ k C_I C_int C_Pi C_neg c_γ_max C_ρ seminorm_v seminorm_μ : ℝ}
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hh : 0 < h) (hδ : 0 ≤ δ)
    (hγ_ub : γ ≤ c_γ_max * h⁻¹) (hδ_ub : δ ≤ C_ρ * h)
    (hc_γ_max : 0 ≤ c_γ_max) (hC_ρ : 0 ≤ C_ρ)
    (hC_I : 0 ≤ C_I) (hC_int : 0 ≤ C_int) (hC_Pi : 0 ≤ C_Pi) (hC_neg : 0 ≤ C_neg)
    (hsv : 0 ≤ seminorm_v) (hsμ : 0 ≤ seminorm_μ)
    (Vh : Submodule ℝ (Lp ℝ 2 μΓh × Hhalf))
    (mu : Lp ℝ 2 μΓh) (v : Hhalf)
    {muh : Lp ℝ 2 μΓh} {vh : Hhalf} (hyh : (muh, vh) ∈ Vh)
    (hInterp_L2 : ‖ιHalf (v - vh)‖ ≤ C_I * h ^ (k + 1) * seminorm_v)
    (hInterp_half : ‖v - vh‖ ≤ C_int * C_I * h ^ (k + 1 / 2 : ℝ) * seminorm_v)
    (hProj_L2 : ‖mu - muh‖ ≤ C_Pi * h ^ k * seminorm_μ)
    (hProj_neg : ‖ιMinus (mu - muh)‖ ≤ C_neg * Real.sqrt h * ‖mu - muh‖) :
    sInf ((fun zh ↦ correctedErrorNorm ιMinus ιHalf γ ρ ((mu, v) - zh)) ''
      (Vh : Set _)) ≤
      (C_int * C_I + Real.sqrt c_γ_max * C_I + (C_neg + Real.sqrt C_ρ) * C_Pi) *
        h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) := by
  have hinf_le :
      sInf ((fun zh ↦ correctedErrorNorm ιMinus ιHalf γ ρ ((mu, v) - zh)) ''
        (Vh : Set _)) ≤
      correctedErrorNorm ιMinus ιHalf γ ρ (mu - muh, v - vh) :=
    csInf_le ⟨0, by rintro _ ⟨zh, _, rfl⟩; exact correctedErrorNorm_nonneg _ _ _ _ _⟩
      ⟨(muh, vh), hyh, rfl⟩
  have hh_half_sq : Real.sqrt h * h ^ k = h ^ (k + 1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]
    ring_nf
  have h1 : ‖ιMinus (mu - muh)‖ ≤ C_neg * C_Pi * h ^ (k + 1 / 2 : ℝ) * seminorm_μ := by
    calc ‖ιMinus (mu - muh)‖
      _ ≤ C_neg * Real.sqrt h * ‖mu - muh‖ := hProj_neg
      _ ≤ C_neg * Real.sqrt h * (C_Pi * h ^ k * seminorm_μ) :=
          mul_le_mul_of_nonneg_left hProj_L2 (mul_nonneg hC_neg (Real.sqrt_nonneg h))
      _ = C_neg * C_Pi * (Real.sqrt h * h ^ k) * seminorm_μ := by ring
      _ = C_neg * C_Pi * h ^ (k + 1 / 2 : ℝ) * seminorm_μ := by rw [hh_half_sq]
  have hγ_sqrt : Real.sqrt γ ≤ Real.sqrt c_γ_max * (Real.sqrt h)⁻¹ := by
    calc Real.sqrt γ
      _ ≤ Real.sqrt (c_γ_max * h⁻¹) := Real.sqrt_le_sqrt hγ_ub
      _ = Real.sqrt c_γ_max * Real.sqrt h⁻¹ := Real.sqrt_mul hc_γ_max h⁻¹
      _ = Real.sqrt c_γ_max * (Real.sqrt h)⁻¹ := by rw [Real.sqrt_inv]
  have hh_ratio : (Real.sqrt h)⁻¹ * h ^ (k + 1) = h ^ (k + 1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
    ring_nf
  have h3 : Real.sqrt γ * ‖ιHalf (v - vh)‖ ≤
      Real.sqrt c_γ_max * C_I * h ^ (k + 1 / 2 : ℝ) * seminorm_v := by
    calc Real.sqrt γ * ‖ιHalf (v - vh)‖
      _ ≤ (Real.sqrt c_γ_max * (Real.sqrt h)⁻¹) * (C_I * h ^ (k + 1) * seminorm_v) :=
          mul_le_mul hγ_sqrt hInterp_L2 (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      _ = Real.sqrt c_γ_max * C_I * ((Real.sqrt h)⁻¹ * h ^ (k + 1)) * seminorm_v := by ring
      _ = Real.sqrt c_γ_max * C_I * h ^ (k + 1 / 2 : ℝ) * seminorm_v := by rw [hh_ratio]
  have hδ_sqrt : Real.sqrt δ ≤ Real.sqrt C_ρ * Real.sqrt h := by
    calc Real.sqrt δ
      _ ≤ Real.sqrt (C_ρ * h) := Real.sqrt_le_sqrt hδ_ub
      _ = Real.sqrt C_ρ * Real.sqrt h := Real.sqrt_mul hC_ρ h
  have h4 : weightedL2Norm μΓh ρ (mu - muh) ≤
      Real.sqrt C_ρ * C_Pi * h ^ (k + 1 / 2 : ℝ) * seminorm_μ := by
    calc weightedL2Norm μΓh ρ (mu - muh)
      _ ≤ Real.sqrt δ * ‖mu - muh‖ :=
          (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ (mu - muh)).1
      _ ≤ (Real.sqrt C_ρ * Real.sqrt h) * (C_Pi * h ^ k * seminorm_μ) :=
          mul_le_mul hδ_sqrt hProj_L2 (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt C_ρ * C_Pi * (Real.sqrt h * h ^ k) * seminorm_μ := by ring
      _ = Real.sqrt C_ρ * C_Pi * h ^ (k + 1 / 2 : ℝ) * seminorm_μ := by rw [hh_half_sq]
  have htot : correctedErrorNorm ιMinus ιHalf γ ρ (mu - muh, v - vh) ≤
      (C_int * C_I + Real.sqrt c_γ_max * C_I + (C_neg + Real.sqrt C_ρ) * C_Pi) *
        h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) := by
    rw [correctedErrorNorm_apply]
    have hp_nn : 0 ≤ h ^ (k + 1 / 2 : ℝ) := Real.rpow_nonneg hh.le _
    have hv_nn : 0 ≤ (C_int * C_I + Real.sqrt c_γ_max * C_I) * h ^ (k + 1 / 2 : ℝ) :=
      mul_nonneg (by positivity) hp_nn
    have hμ_nn : 0 ≤ ((C_neg + Real.sqrt C_ρ) * C_Pi) * h ^ (k + 1 / 2 : ℝ) :=
      mul_nonneg (by positivity) hp_nn
    nlinarith
  exact hinf_le.trans htot

/-- **Theorem `thm:main` (Discrete well-posedness and a priori error, `\eqref{eq:surface-error}`,
`\eqref{eq:main_error}`, `\eqref{eq:optimized_rate}`)**:
Under the standing assumptions with $\gamma\delta_h \le c_0 < 4$:
1. There exists a unique discrete solution $x_h = (\lambda_h, u_h) \in \mathcal{V}_h$.
2. With $\mathcal{M}_k(u; \Gamma_h) = |u^\Gamma|_{H^{k+1}(\mathcal{T}_h)} +
   |\lambda^\Gamma|_{H^k(\mathcal{T}_h)}$,
   $\lvert\!\lvert\!\lvert x - x_h \rvert\!\rvert\!\rvert_{\mathcal{B}} \le
   C_{\mathrm{err}}\,\big(h^{k+1/2}\mathcal{M}_k(u; \Gamma_h) +
   \gamma^{1/2}\delta_h^2\|u\|_{H^3(\Omega)}\big)$.
3. Under the uniform trace bound
   $\mathcal{M}_k(u; \Gamma_h) \le C_{\mathrm{tr}}\|u\|_{H^{k+3/2}(\Omega)}$,
   $\lvert\!\lvert\!\lvert x - x_h \rvert\!\rvert\!\rvert_{\mathcal{B}} \le
   C_{\mathrm{err}}\,\big(h^{k+1/2}\|u\|_{H^{k+3/2}(\Omega)} +
   \gamma^{1/2}\delta_h^2\|u\|_{H^3(\Omega)}\big)$.
4. Under the design condition $\delta_h \le c_\rho h^{(k+1)/2}$,
   $\lvert\!\lvert\!\lvert x - x_h \rvert\!\rvert\!\rvert_{\mathcal{B}} \le
   C_{\mathrm{err}}\,h^{k+1/2}\,\big(\|u\|_{H^{k+3/2}(\Omega)} + \|u\|_{H^3(\Omega)}\big)$. -/
theorem main_discrete_wellPosedness_and_error
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (hιM_inj : Function.Injective ιMinus)
    {γ δ h k : ℝ} {ρ : Γh → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hρ_int1 : ∀ f : Lp ℝ 2 μΓh, Integrable (fun x ↦ ρ x * (f x) ^ 2) μΓh)
    (hh : 0 < h) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    {M α_B C_res C_app C_rem C_tr c_γ_max c_ρ normH3 normHk32 seminorm_v seminorm_μ : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α_B) (hC_res : 0 ≤ C_res) (hC_app : 0 ≤ C_app)
    (hC_rem : 0 ≤ C_rem) (hc_γ_max : 0 ≤ c_γ_max)
    (hnormH3 : 0 ≤ normH3) (hnormHk32 : 0 ≤ normHk32)
    (hsv_nn : 0 ≤ seminorm_v) (hsμ_nn : 0 ≤ seminorm_μ)
    (hcont : ∀ p q : Lp ℝ 2 μΓh × Hhalf,
      |correctedCalderonForm duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) p q| ≤
        M * correctedErrorNorm ιMinus ιHalf γ ρ p * correctedErrorNorm ιMinus ιHalf γ ρ q)
    (Vh : Submodule ℝ (Lp ℝ 2 μΓh × Hhalf)) [FiniteDimensional ℝ Vh]
    (hcoerc : ∀ zh ∈ Vh, α_B * correctedErrorNorm ιMinus ιHalf γ ρ zh ^ 2 ≤
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) zh zh)
    {lamΓ : Lp ℝ 2 μΓh} {uΓ : Hhalf} {gh rh : Lp ℝ 2 μΓh}
    (hres_eq : ∀ zh ∈ Vh,
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) (lamΓ, uΓ) zh - dirichletLoad ιHalf γ gh zh =
        -⟪rh, γ • ιHalf zh.2 + zh.1⟫_ℝ)
    (hres : ∀ zh ∈ Vh,
      |⟪rh, γ • ιHalf zh.2 + zh.1⟫_ℝ| ≤
        C_res * (Real.sqrt γ * ‖rh‖) * correctedErrorNorm ιMinus ιHalf γ ρ zh)
    (happrox : sInf ((fun zh ↦ correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - zh)) ''
      (Vh : Set _)) ≤ C_app * h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ))
    (hrem_H3 : Real.sqrt γ * ‖rh‖ ≤ C_rem * Real.sqrt γ * δ ^ 2 * normH3) :
    (∃! xh : Lp ℝ 2 μΓh × Hhalf,
      IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) gh Vh xh) ∧
    (∀ xh : Lp ℝ 2 μΓh × Hhalf,
      IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) gh Vh xh →
      correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - xh) ≤
        max ((1 + M / α_B) * C_app) ((C_res / α_B) * C_rem) *
          (h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) +
            Real.sqrt γ * δ ^ 2 * normH3)) ∧
    (∀ xh : Lp ℝ 2 μΓh × Hhalf,
      IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) gh Vh xh →
      seminorm_v + seminorm_μ ≤ C_tr * normHk32 →
      correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - xh) ≤
        max ((1 + M / α_B) * C_app * C_tr) ((C_res / α_B) * C_rem) *
          (h ^ (k + 1 / 2 : ℝ) * normHk32 + Real.sqrt γ * δ ^ 2 * normH3)) ∧
    (∀ xh : Lp ℝ 2 μΓh × Hhalf,
      IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) gh Vh xh →
      seminorm_v + seminorm_μ ≤ C_tr * normHk32 →
      γ ≤ c_γ_max * h⁻¹ →
      δ ≤ c_ρ * h ^ ((k + 1 : ℝ) / 2) →
      correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - xh) ≤
        max ((1 + M / α_B) * C_app * C_tr)
          ((C_res / α_B) * C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2)) *
          h ^ (k + 1 / 2 : ℝ) * (normHk32 + normH3)) := by
  have hexist := existsUnique_discreteCorrectedSolution duality V K K' D ιMinus ιHalf hιM_inj
    γ (weightMulLp hρ_meas hρ_bdd) ρ Vh hα hcoerc gh
  have hsol_gal : ∀ xh, IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ
      (weightMulLp hρ_meas hρ_bdd) gh Vh xh →
      ∀ zh ∈ Vh, correctedCalderonForm duality V K K' D ιMinus ιHalf γ
        (weightMulLp hρ_meas hρ_bdd) ((lamΓ, uΓ) - xh) zh =
        -⟪rh, γ • ιHalf zh.2 + zh.1⟫_ℝ := by
    intro xh hxh zh hzh
    rw [isDiscreteCorrectedSolution_def] at hxh
    rw [correctedCalderonForm_sub_left, hxh.2 zh hzh]
    exact hres_eq zh hzh
  have hsurf : ∀ xh, IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ
      (weightMulLp hρ_meas hρ_bdd) gh Vh xh →
      correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - xh) ≤
        max ((1 + M / α_B) * C_app) ((C_res / α_B) * C_rem) *
          (h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) +
            Real.sqrt γ * δ ^ 2 * normH3) := by
    intro xh hxh
    have hsg := hsol_gal xh hxh
    rw [isDiscreteCorrectedSolution_def] at hxh
    have hbest := best_approximation_error_bound duality V K K' D ιMinus ιHalf γ
      (weightMulLp hρ_meas hρ_bdd) hρ_nonneg hρ_int1 hM hα hC_res hcont hcoerc
      hxh.1 hsg hres
    have hA_le : (1 + M / α_B) * C_app ≤ max ((1 + M / α_B) * C_app) ((C_res / α_B) * C_rem) :=
      le_max_left _ _
    have hB_le : (C_res / α_B) * C_rem ≤ max ((1 + M / α_B) * C_app) ((C_res / α_B) * C_rem) :=
      le_max_right _ _
    have h1M_nn : 0 ≤ 1 + M / α_B := by positivity
    have hCr_nn : 0 ≤ C_res / α_B := div_nonneg hC_res hα.le
    have hp_nn : 0 ≤ h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) :=
      mul_nonneg (Real.rpow_nonneg hh.le _) (add_nonneg hsv_nn hsμ_nn)
    have hq_nn : 0 ≤ Real.sqrt γ * δ ^ 2 * normH3 := by positivity
    calc correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - xh)
      _ ≤ (1 + M / α_B) *
            sInf ((fun zh ↦ correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - zh)) ''
              (Vh : Set _)) +
          (C_res / α_B) * (Real.sqrt γ * ‖rh‖) := hbest
      _ ≤ (1 + M / α_B) * (C_app * h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ)) +
          (C_res / α_B) * (C_rem * Real.sqrt γ * δ ^ 2 * normH3) :=
          add_le_add (mul_le_mul_of_nonneg_left happrox h1M_nn)
            (mul_le_mul_of_nonneg_left hrem_H3 hCr_nn)
      _ = ((1 + M / α_B) * C_app) * (h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ)) +
          ((C_res / α_B) * C_rem) * (Real.sqrt γ * δ ^ 2 * normH3) := by ring
      _ ≤ max ((1 + M / α_B) * C_app) ((C_res / α_B) * C_rem) *
            (h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ)) +
          max ((1 + M / α_B) * C_app) ((C_res / α_B) * C_rem) *
            (Real.sqrt γ * δ ^ 2 * normH3) :=
          add_le_add (mul_le_mul_of_nonneg_right hA_le hp_nn)
            (mul_le_mul_of_nonneg_right hB_le hq_nn)
      _ = max ((1 + M / α_B) * C_app) ((C_res / α_B) * C_rem) *
            (h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) +
              Real.sqrt γ * δ ^ 2 * normH3) := by ring
  refine ⟨hexist, hsurf, ?_, ?_⟩
  · intro xh hxh htrace
    have hsg := hsol_gal xh hxh
    rw [isDiscreteCorrectedSolution_def] at hxh
    have hbest := best_approximation_error_bound duality V K K' D ιMinus ιHalf γ
      (weightMulLp hρ_meas hρ_bdd) hρ_nonneg hρ_int1 hM hα hC_res hcont hcoerc
      hxh.1 hsg hres
    have h1M_nn : 0 ≤ 1 + M / α_B := by positivity
    have hCr_nn : 0 ≤ C_res / α_B := div_nonneg hC_res hα.le
    have hp_nn : 0 ≤ h ^ (k + 1 / 2 : ℝ) * normHk32 :=
      mul_nonneg (Real.rpow_nonneg hh.le _) hnormHk32
    have hq_nn : 0 ≤ Real.sqrt γ * δ ^ 2 * normH3 := by positivity
    have hA_le : (1 + M / α_B) * C_app * C_tr ≤
        max ((1 + M / α_B) * C_app * C_tr) ((C_res / α_B) * C_rem) := le_max_left _ _
    have hB_le : (C_res / α_B) * C_rem ≤
        max ((1 + M / α_B) * C_app * C_tr) ((C_res / α_B) * C_rem) := le_max_right _ _
    have htr_app : C_app * h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) ≤
        C_app * C_tr * (h ^ (k + 1 / 2 : ℝ) * normHk32) := by
      calc C_app * h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ)
        _ ≤ C_app * h ^ (k + 1 / 2 : ℝ) * (C_tr * normHk32) :=
            mul_le_mul_of_nonneg_left htrace (mul_nonneg hC_app (Real.rpow_nonneg hh.le _))
        _ = C_app * C_tr * (h ^ (k + 1 / 2 : ℝ) * normHk32) := by ring
    calc correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - xh)
      _ ≤ (1 + M / α_B) *
            sInf ((fun zh ↦ correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - zh)) ''
              (Vh : Set _)) +
          (C_res / α_B) * (Real.sqrt γ * ‖rh‖) := hbest
      _ ≤ (1 + M / α_B) * (C_app * C_tr * (h ^ (k + 1 / 2 : ℝ) * normHk32)) +
          (C_res / α_B) * (C_rem * Real.sqrt γ * δ ^ 2 * normH3) :=
          add_le_add (mul_le_mul_of_nonneg_left (happrox.trans htr_app) h1M_nn)
            (mul_le_mul_of_nonneg_left hrem_H3 hCr_nn)
      _ = ((1 + M / α_B) * C_app * C_tr) * (h ^ (k + 1 / 2 : ℝ) * normHk32) +
          ((C_res / α_B) * C_rem) * (Real.sqrt γ * δ ^ 2 * normH3) := by ring
      _ ≤ max ((1 + M / α_B) * C_app * C_tr) ((C_res / α_B) * C_rem) *
            (h ^ (k + 1 / 2 : ℝ) * normHk32) +
          max ((1 + M / α_B) * C_app * C_tr) ((C_res / α_B) * C_rem) *
            (Real.sqrt γ * δ ^ 2 * normH3) :=
          add_le_add (mul_le_mul_of_nonneg_right hA_le hp_nn)
            (mul_le_mul_of_nonneg_right hB_le hq_nn)
      _ = max ((1 + M / α_B) * C_app * C_tr) ((C_res / α_B) * C_rem) *
            (h ^ (k + 1 / 2 : ℝ) * normHk32 + Real.sqrt γ * δ ^ 2 * normH3) := by ring
  · intro xh hxh htrace hγ_ub hδ_design
    have hsg := hsol_gal xh hxh
    rw [isDiscreteCorrectedSolution_def] at hxh
    have hbest := best_approximation_error_bound duality V K K' D ιMinus ιHalf γ
      (weightMulLp hρ_meas hρ_bdd) hρ_nonneg hρ_int1 hM hα hC_res hcont hcoerc
      hxh.1 hsg hres
    have h1M_nn : 0 ≤ 1 + M / α_B := by positivity
    have hCr_nn : 0 ≤ C_res / α_B := div_nonneg hC_res hα.le
    have hγ_sqrt : Real.sqrt γ ≤ Real.sqrt c_γ_max * h ^ (-(1 / 2 : ℝ)) := by
      calc Real.sqrt γ
        _ ≤ Real.sqrt (c_γ_max * h⁻¹) := Real.sqrt_le_sqrt hγ_ub
        _ = Real.sqrt c_γ_max * Real.sqrt h⁻¹ := Real.sqrt_mul hc_γ_max h⁻¹
        _ = Real.sqrt c_γ_max * h ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_inv, Real.sqrt_eq_rpow h, ← Real.rpow_neg hh.le]
    have hδ_sq : δ ^ 2 ≤ c_ρ ^ 2 * h ^ (k + 1) := by
      calc δ ^ 2
        _ ≤ (c_ρ * h ^ ((k + 1 : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ hδ hδ_design 2
        _ = c_ρ ^ 2 * (h ^ ((k + 1 : ℝ) / 2)) ^ 2 := mul_pow _ _ _
        _ = c_ρ ^ 2 * h ^ (k + 1) := by
            rw [← Real.rpow_natCast (h ^ ((k + 1 : ℝ) / 2)) 2, ← Real.rpow_mul hh.le]
            ring_nf
    have hpow_comb : h ^ (-(1 / 2 : ℝ)) * h ^ (k + 1) = h ^ (k + 1 / 2 : ℝ) := by
      rw [← Real.rpow_add hh]; ring_nf
    have hgeom : Real.sqrt γ * δ ^ 2 ≤ Real.sqrt c_γ_max * c_ρ ^ 2 * h ^ (k + 1 / 2 : ℝ) := by
      calc Real.sqrt γ * δ ^ 2
        _ ≤ (Real.sqrt c_γ_max * h ^ (-(1 / 2 : ℝ))) * (c_ρ ^ 2 * h ^ (k + 1)) :=
            mul_le_mul hγ_sqrt hδ_sq (sq_nonneg δ) (by positivity)
        _ = Real.sqrt c_γ_max * c_ρ ^ 2 * (h ^ (-(1 / 2 : ℝ)) * h ^ (k + 1)) := by ring
        _ = Real.sqrt c_γ_max * c_ρ ^ 2 * h ^ (k + 1 / 2 : ℝ) := by rw [hpow_comb]
    have htr_app : C_app * h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ) ≤
        C_app * C_tr * (h ^ (k + 1 / 2 : ℝ) * normHk32) := by
      calc C_app * h ^ (k + 1 / 2 : ℝ) * (seminorm_v + seminorm_μ)
        _ ≤ C_app * h ^ (k + 1 / 2 : ℝ) * (C_tr * normHk32) :=
            mul_le_mul_of_nonneg_left htrace (mul_nonneg hC_app (Real.rpow_nonneg hh.le _))
        _ = C_app * C_tr * (h ^ (k + 1 / 2 : ℝ) * normHk32) := by ring
    have hrem_opt : C_rem * Real.sqrt γ * δ ^ 2 * normH3 ≤
        C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2) * (h ^ (k + 1 / 2 : ℝ) * normH3) := by
      calc C_rem * Real.sqrt γ * δ ^ 2 * normH3
        _ = C_rem * (Real.sqrt γ * δ ^ 2) * normH3 := by ring
        _ ≤ C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2 * h ^ (k + 1 / 2 : ℝ)) * normH3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgeom hC_rem) hnormH3
        _ = C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2) * (h ^ (k + 1 / 2 : ℝ) * normH3) := by ring
    set K_opt := max ((1 + M / α_B) * C_app * C_tr)
      ((C_res / α_B) * C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2))
    have hA_le : (1 + M / α_B) * C_app * C_tr ≤ K_opt := le_max_left _ _
    have hB_le : (C_res / α_B) * C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2) ≤ K_opt := le_max_right _ _
    calc correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - xh)
      _ ≤ (1 + M / α_B) *
            sInf ((fun zh ↦ correctedErrorNorm ιMinus ιHalf γ ρ ((lamΓ, uΓ) - zh)) ''
              (Vh : Set _)) +
          (C_res / α_B) * (Real.sqrt γ * ‖rh‖) := hbest
      _ ≤ (1 + M / α_B) * (C_app * C_tr * (h ^ (k + 1 / 2 : ℝ) * normHk32)) +
          (C_res / α_B) * (C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2) *
            (h ^ (k + 1 / 2 : ℝ) * normH3)) :=
          add_le_add (mul_le_mul_of_nonneg_left (happrox.trans htr_app) h1M_nn)
            (mul_le_mul_of_nonneg_left (hrem_H3.trans hrem_opt) hCr_nn)
      _ = ((1 + M / α_B) * C_app * C_tr) * (h ^ (k + 1 / 2 : ℝ) * normHk32) +
          ((C_res / α_B) * C_rem * (Real.sqrt c_γ_max * c_ρ ^ 2)) *
            (h ^ (k + 1 / 2 : ℝ) * normH3) := by ring
      _ ≤ K_opt * (h ^ (k + 1 / 2 : ℝ) * normHk32) +
          K_opt * (h ^ (k + 1 / 2 : ℝ) * normH3) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hA_le (mul_nonneg (Real.rpow_nonneg hh.le _) hnormHk32))
            (mul_le_mul_of_nonneg_right hB_le (mul_nonneg (Real.rpow_nonneg hh.le _) hnormH3))
      _ = K_opt * h ^ (k + 1 / 2 : ℝ) * (normHk32 + normH3) := by ring

/-- **Corollary `corr:rates` ($P_1/P_0$ rate, `\eqref{eq:rate_k1}`)**: for $k = 1$ and
$\delta_h \le c_\rho h$,
$\lvert\!\lvert\!\lvert (\lambda^\Gamma - \lambda_h, u^\Gamma - u_h)
\rvert\!\rvert\!\rvert_{\mathcal{B}} \le C h^{3/2} \|u\|_{H^3(\Omega)}$. -/
theorem convergence_rate_k1
    {err h C normH3 : ℝ}
    (herr : err ≤ C * h ^ ((1 : ℝ) + 1 / 2) * (normH3 + normH3)) :
    err ≤ (2 * C) * h ^ (3 / 2 : ℝ) * normH3 := by
  have hpow : h ^ ((1 : ℝ) + 1 / 2) = h ^ (3 / 2 : ℝ) := by norm_num
  rw [hpow] at herr
  linarith [show C * h ^ (3 / 2 : ℝ) * (normH3 + normH3) =
    (2 * C) * h ^ (3 / 2 : ℝ) * normH3 by ring]

/-- **Corollary `corr:rates` ($P_2/P_1$ rate, `\eqref{eq:rate_k2}`)**: for $k = 2$,
$\delta_h \le c_\rho h^{3/2}$, and $\|u\|_{H^3(\Omega)} \le \|u\|_{H^{7/2}(\Omega)}$,
$\lvert\!\lvert\!\lvert (\lambda^\Gamma - \lambda_h, u^\Gamma - u_h)
\rvert\!\rvert\!\rvert_{\mathcal{B}} \le C h^{5/2} \|u\|_{H^{7/2}(\Omega)}$. -/
theorem convergence_rate_k2
    {err h C normH3 normH72 : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hnorm : normH3 ≤ normH72)
    (herr : err ≤ C * h ^ ((2 : ℝ) + 1 / 2) * (normH72 + normH3)) :
    err ≤ (2 * C) * h ^ (5 / 2 : ℝ) * normH72 := by
  have hpow : h ^ ((2 : ℝ) + 1 / 2) = h ^ (5 / 2 : ℝ) := by norm_num
  rw [hpow] at herr
  have hp_nn : 0 ≤ C * h ^ (5 / 2 : ℝ) := mul_nonneg hC (Real.rpow_nonneg hh.le _)
  calc err
    _ ≤ C * h ^ (5 / 2 : ℝ) * (normH72 + normH3) := herr
    _ ≤ C * h ^ (5 / 2 : ℝ) * (normH72 + normH72) :=
        mul_le_mul_of_nonneg_left (by linarith) hp_nn
    _ = (2 * C) * h ^ (5 / 2 : ℝ) * normH72 := by ring

/-- **Corollary `corr:rates` ($P_3/P_2$ rate, `\eqref{eq:rate_k3}`)**: for $k = 3$,
$\delta_h \le c_\rho h^2$, and $\|u\|_{H^3(\Omega)} \le \|u\|_{H^{9/2}(\Omega)}$,
$\lvert\!\lvert\!\lvert (\lambda^\Gamma - \lambda_h, u^\Gamma - u_h)
\rvert\!\rvert\!\rvert_{\mathcal{B}} \le C h^{7/2} \|u\|_{H^{9/2}(\Omega)}$. -/
theorem convergence_rate_k3
    {err h C normH3 normH92 : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hnorm : normH3 ≤ normH92)
    (herr : err ≤ C * h ^ ((3 : ℝ) + 1 / 2) * (normH92 + normH3)) :
    err ≤ (2 * C) * h ^ (7 / 2 : ℝ) * normH92 := by
  have hpow : h ^ ((3 : ℝ) + 1 / 2) = h ^ (7 / 2 : ℝ) := by norm_num
  rw [hpow] at herr
  have hp_nn : 0 ≤ C * h ^ (7 / 2 : ℝ) := mul_nonneg hC (Real.rpow_nonneg hh.le _)
  calc err
    _ ≤ C * h ^ (7 / 2 : ℝ) * (normH92 + normH3) := herr
    _ ≤ C * h ^ (7 / 2 : ℝ) * (normH92 + normH92) :=
        mul_le_mul_of_nonneg_left (by linarith) hp_nn
    _ = (2 * C) * h ^ (7 / 2 : ℝ) * normH92 := by ring

/-! ### 4. Reduced Formulation Eliminating the Hypersingular Operator (Section 5, `rem:reduced`) -/

/-- **Reduced formulation elimination identity (`\eqref{eq:red-row}`–`\eqref{eq:red-method}`)**:
substituting $w = g_h - \rho\lambda$ into the $\mu$-row
$\langle V\lambda, \mu \rangle + \langle (\tfrac{1}{2}I - K)w, \mu \rangle +
\langle \rho\lambda, \mu \rangle = \langle g_h, \mu \rangle$
yields $a_\rho(\lambda, \mu) = \ell_\rho(\mu)$. -/
theorem reducedForm_of_eliminated_system
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (gh lam mu : Lp ℝ 2 μΓh) :
    duality (ιMinus mu) (V (ιMinus lam)) +
      ⟪(1 / 2 : ℝ) • (gh - mulρ lam) - KL2 (gh - mulρ lam), mu⟫_ℝ +
      ⟪mulρ lam, mu⟫_ℝ - ⟪gh, mu⟫_ℝ =
    reducedForm duality V KL2 ιMinus mulρ lam mu - reducedLoad KL2 gh mu := by
  rw [reducedForm_def, reducedLoad_def]
  simp only [map_sub, smul_sub, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- **Continuity of the reduced form (`\eqref{eq:red-cont}`)**: under quasi-uniformity
$0 \le \rho(x) \le \delta \le C_q \rho(x)$ a.e. on $\Gamma_h$ and $L^2$-boundedness of $K$,
$|a_\rho(\lambda, \mu)| \le C\,\lvert\!\lvert\!\lvert \lambda \rvert\!\rvert\!\rvert_\rho
\lvert\!\lvert\!\lvert \mu \rvert\!\rvert\!\rvert_\rho$. -/
theorem reducedForm_continuous
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    {ρ : Γh → ℝ} {δ C_pair C_V C_K C_q : ℝ}
    (hC_pair : 0 ≤ C_pair) (hC_V : 0 ≤ C_V) (hC_K : 0 ≤ C_K) (hC_q : 0 ≤ C_q)
    (hpair : ∀ (lam : HminusHalf) (v : Hhalf), |duality lam v| ≤ C_pair * ‖lam‖ * ‖v‖)
    (hV : ∀ lam : HminusHalf, ‖V lam‖ ≤ C_V * ‖lam‖)
    (hKL2 : ∀ w : Lp ℝ 2 μΓh, ‖KL2 w‖ ≤ C_K * ‖w‖)
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hδ : 0 ≤ δ) (hquasi : δ ≤ C_q)
    (hμ_lb : ∀ mu : Lp ℝ 2 μΓh, ‖mu‖ ≤ Real.sqrt C_q * weightedL2Norm μΓh ρ mu)
    (lam mu : Lp ℝ 2 μΓh) :
    |reducedForm duality V KL2 ιMinus (weightMulLp hρ_meas hρ_bdd) lam mu| ≤
      max (C_pair * C_V) ((1 / 2 + C_K) * C_q) *
        reducedFluxNorm ιMinus ρ lam * reducedFluxNorm ιMinus ρ mu := by
  rw [reducedForm_def]
  have hV_term : |duality (ιMinus mu) (V (ιMinus lam))| ≤
      C_pair * C_V * ‖ιMinus lam‖ * ‖ιMinus mu‖ := by
    calc |duality (ιMinus mu) (V (ιMinus lam))|
      _ ≤ C_pair * ‖ιMinus mu‖ * ‖V (ιMinus lam)‖ := hpair (ιMinus mu) (V (ιMinus lam))
      _ ≤ C_pair * ‖ιMinus mu‖ * (C_V * ‖ιMinus lam‖) :=
          mul_le_mul_of_nonneg_left (hV (ιMinus lam)) (mul_nonneg hC_pair (norm_nonneg _))
      _ = C_pair * C_V * ‖ιMinus lam‖ * ‖ιMinus mu‖ := by ring
  set mulρ := weightMulLp hρ_meas hρ_bdd
  have hK_term : |⟪(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam), mu⟫_ℝ| ≤
      (1 / 2 + C_K) * C_q * weightedL2Norm μΓh ρ lam * weightedL2Norm μΓh ρ mu := by
    have hcs := abs_real_inner_le_norm ((1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam)) mu
    have hnorm1 : ‖(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam)‖ ≤ (1 / 2 + C_K) * ‖mulρ lam‖ := by
      calc ‖(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam)‖
        _ ≤ ‖(1 / 2 : ℝ) • mulρ lam‖ + ‖KL2 (mulρ lam)‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖mulρ lam‖ + C_K * ‖mulρ lam‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact add_le_add_right (hKL2 (mulρ lam)) _
        _ = (1 / 2 + C_K) * ‖mulρ lam‖ := by ring
    have hmul_ub := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ lam).2
    have hδ_le_Cq : Real.sqrt δ ≤ Real.sqrt C_q := Real.sqrt_le_sqrt hquasi
    have hmul_Cq : ‖mulρ lam‖ ≤ Real.sqrt C_q * weightedL2Norm μΓh ρ lam :=
      hmul_ub.trans (mul_le_mul_of_nonneg_right hδ_le_Cq (weightedL2Norm_nonneg _ _ _))
    have hnorm2 : ‖(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam)‖ ≤
        (1 / 2 + C_K) * (Real.sqrt C_q * weightedL2Norm μΓh ρ lam) :=
      hnorm1.trans (mul_le_mul_of_nonneg_left hmul_Cq (by positivity))
    calc |⟪(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam), mu⟫_ℝ|
      _ ≤ ‖(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam)‖ * ‖mu‖ := hcs
      _ ≤ ((1 / 2 + C_K) * (Real.sqrt C_q * weightedL2Norm μΓh ρ lam)) *
            (Real.sqrt C_q * weightedL2Norm μΓh ρ mu) :=
          mul_le_mul hnorm2 (hμ_lb mu) (norm_nonneg mu)
            (mul_nonneg (by positivity)
              (mul_nonneg (Real.sqrt_nonneg _) (weightedL2Norm_nonneg _ _ _)))
      _ = (1 / 2 + C_K) * (Real.sqrt C_q * Real.sqrt C_q) *
            weightedL2Norm μΓh ρ lam * weightedL2Norm μΓh ρ mu := by ring
      _ = (1 / 2 + C_K) * C_q * weightedL2Norm μΓh ρ lam * weightedL2Norm μΓh ρ mu := by
          rw [Real.mul_self_sqrt hC_q]
  set M_red := max (C_pair * C_V) ((1 / 2 + C_K) * C_q)
  have hM1 : C_pair * C_V ≤ M_red := le_max_left _ _
  have hM2 : (1 / 2 + C_K) * C_q ≤ M_red := le_max_right _ _
  have hM_nn : 0 ≤ M_red := (mul_nonneg hC_pair hC_V).trans hM1
  have habs := abs_add_le (duality (ιMinus mu) (V (ιMinus lam)))
    ⟪(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam), mu⟫_ℝ
  have hnn1 : 0 ≤ ‖ιMinus lam‖ * ‖ιMinus mu‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn2 : 0 ≤ weightedL2Norm μΓh ρ lam * weightedL2Norm μΓh ρ mu :=
    mul_nonneg (weightedL2Norm_nonneg _ _ _) (weightedL2Norm_nonneg _ _ _)
  have hcross1 : 0 ≤ M_red * (‖ιMinus lam‖ * weightedL2Norm μΓh ρ mu) :=
    mul_nonneg hM_nn (mul_nonneg (norm_nonneg _) (weightedL2Norm_nonneg _ _ _))
  have hcross2 : 0 ≤ M_red * (weightedL2Norm μΓh ρ lam * ‖ιMinus mu‖) :=
    mul_nonneg hM_nn (mul_nonneg (weightedL2Norm_nonneg _ _ _) (norm_nonneg _))
  rw [reducedFluxNorm_def, reducedFluxNorm_def]
  have hexp : M_red * (‖ιMinus lam‖ + weightedL2Norm μΓh ρ lam) *
      (‖ιMinus mu‖ + weightedL2Norm μΓh ρ mu) =
      M_red * (‖ιMinus lam‖ * ‖ιMinus mu‖) +
      M_red * (weightedL2Norm μΓh ρ lam * weightedL2Norm μΓh ρ mu) +
      M_red * (‖ιMinus lam‖ * weightedL2Norm μΓh ρ mu) +
      M_red * (weightedL2Norm μΓh ρ lam * ‖ιMinus mu‖) := by ring
  nlinarith

/-- **Coercivity of the reduced form (`\eqref{eq:red-coerc}`)**: when $\gamma\delta_h \le c_0$ with
$C_K C_{\mathrm{inv}}^2 c_0 < c_V$, $a_\rho(\mu_h, \mu_h) \ge
\tfrac{1}{2}\min(c_V - C_K C_{\mathrm{inv}}^2 c_0, \tfrac{1}{2})
\lvert\!\lvert\!\lvert \mu_h \rvert\!\rvert\!\rvert_\rho^2$. -/
theorem reducedForm_coercive
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    {ρ : Γh → ℝ} {γ δ c_0 c_V C_K C_inv : ℝ}
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hγδ : γ * δ ≤ c_0)
    (hC_K : 0 ≤ C_K) (hsmall : C_K * C_inv ^ 2 * c_0 < c_V)
    (hV_coerc : ∀ lam : HminusHalf, c_V * ‖lam‖ ^ 2 ≤ duality lam (V lam))
    (hKL2 : ∀ w : Lp ℝ 2 μΓh, ‖KL2 w‖ ≤ C_K * ‖w‖)
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    {muh : Lp ℝ 2 μΓh}
    (hinv : Real.sqrt γ⁻¹ * ‖muh‖ ≤ C_inv * ‖ιMinus muh‖) :
    ((1 / 2 : ℝ) * min (c_V - C_K * C_inv ^ 2 * c_0) (1 / 2)) *
      reducedFluxNorm ιMinus ρ muh ^ 2 ≤
        reducedForm duality V KL2 ιMinus (weightMulLp hρ_meas hρ_bdd) muh muh := by
  set mulρ := weightMulLp hρ_meas hρ_bdd
  rw [reducedForm_def, inner_add_left, inner_smul_left, conj_trivial,
    inner_weightMulLp_left hρ_meas hρ_bdd]
  have hint_sq : (∫ x, ρ x * muh x * muh x ∂μΓh) = weightedL2Norm μΓh ρ muh ^ 2 := by
    rw [weightedL2Norm_sq_eq hρ_nonneg muh]
    refine integral_congr_ae ?_
    filter_upwards with x
    ring
  rw [hint_sq]
  have hK_abs : |⟪KL2 (mulρ muh), muh⟫_ℝ| ≤ C_K * C_inv ^ 2 * c_0 * ‖ιMinus muh‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (KL2 (mulρ muh)) muh
    have hmul_ub := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ muh).1
    have hmul_sq : ‖mulρ muh‖ ≤ δ * ‖muh‖ := by
      have h2 := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ muh).2
      calc ‖mulρ muh‖
        _ ≤ Real.sqrt δ * weightedL2Norm μΓh ρ muh := h2
        _ ≤ Real.sqrt δ * (Real.sqrt δ * ‖muh‖) :=
            mul_le_mul_of_nonneg_left hmul_ub (Real.sqrt_nonneg δ)
        _ = (Real.sqrt δ * Real.sqrt δ) * ‖muh‖ := by ring
        _ = δ * ‖muh‖ := by rw [Real.mul_self_sqrt hδ]
    have hmu_sq : ‖muh‖ ^ 2 ≤ γ * C_inv ^ 2 * ‖ιMinus muh‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hinv 2
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hγ.le), mul_pow] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hγ.le
      have hcancel : γ * (γ⁻¹ * ‖muh‖ ^ 2) = ‖muh‖ ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
      linarith
    calc |⟪KL2 (mulρ muh), muh⟫_ℝ|
      _ ≤ ‖KL2 (mulρ muh)‖ * ‖muh‖ := hcs
      _ ≤ (C_K * (δ * ‖muh‖)) * ‖muh‖ :=
          mul_le_mul_of_nonneg_right
            ((hKL2 (mulρ muh)).trans (mul_le_mul_of_nonneg_left hmul_sq hC_K)) (norm_nonneg muh)
      _ = C_K * δ * ‖muh‖ ^ 2 := by ring
      _ ≤ C_K * δ * (γ * C_inv ^ 2 * ‖ιMinus muh‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmu_sq (mul_nonneg hC_K hδ)
      _ = C_K * C_inv ^ 2 * (γ * δ) * ‖ιMinus muh‖ ^ 2 := by ring
      _ ≤ C_K * C_inv ^ 2 * c_0 * ‖ιMinus muh‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hγδ (mul_nonneg hC_K (sq_nonneg C_inv))) (sq_nonneg _)
  have hK_lb : -(C_K * C_inv ^ 2 * c_0 * ‖ιMinus muh‖ ^ 2) ≤ ⟪KL2 (mulρ muh), muh⟫_ℝ :=
    (neg_le_neg hK_abs).trans (neg_abs_le _)
  set m := min (c_V - C_K * C_inv ^ 2 * c_0) (1 / 2 : ℝ)
  have hm_pos : 0 < m := lt_min (by linarith) (by positivity)
  have h1 : m * ‖ιMinus muh‖ ^ 2 ≤ (c_V - C_K * C_inv ^ 2 * c_0) * ‖ιMinus muh‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : m * weightedL2Norm μΓh ρ muh ^ 2 ≤ (1 / 2 : ℝ) * weightedL2Norm μΓh ρ muh ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hsq_sum : reducedFluxNorm ιMinus ρ muh ^ 2 ≤
      2 * (‖ιMinus muh‖ ^ 2 + weightedL2Norm μΓh ρ muh ^ 2) := by
    rw [reducedFluxNorm_def]
    nlinarith [sq_nonneg (‖ιMinus muh‖ - weightedL2Norm μΓh ρ muh)]
  have hV := hV_coerc (ιMinus muh)
  have hmul_m := mul_le_mul_of_nonneg_left hsq_sum (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * m)
  linarith

/-- **Discrete well-posedness of the reduced formulation**: on any finite-dimensional discrete
flux space $\Lambda_{k-1} \subset L^2(\Gamma_h)$, coercivity of $a_\rho$ guarantees a unique
discrete solution $\lambda_h \in \Lambda_{k-1}$. -/
theorem existsUnique_discreteReducedSolution
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (hιM_inj : Function.Injective ιMinus)
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (ρ : Γh → ℝ)
    (Λh : Submodule ℝ (Lp ℝ 2 μΓh)) [FiniteDimensional ℝ Λh]
    {α_red : ℝ} (hα : 0 < α_red)
    (hcoerc : ∀ muh ∈ Λh, α_red * reducedFluxNorm ιMinus ρ muh ^ 2 ≤
      reducedForm duality V KL2 ιMinus mulρ muh muh)
    (gh : Lp ℝ 2 μΓh) :
    ∃! lamh : Lp ℝ 2 μΓh,
      IsDiscreteReducedSolution duality V KL2 ιMinus mulρ gh Λh lamh := by
  let a_op : Λh →ₗ[ℝ] Module.Dual ℝ Λh :=
    { toFun := fun u ↦
        { toFun := fun v ↦ reducedForm duality V KL2 ιMinus mulρ u.1 v.1
          map_add' := fun v₁ v₂ ↦ by
            simp only [reducedForm_def, Submodule.coe_add, map_add, add_apply,
              inner_add_right]
            ring
          map_smul' := fun c v ↦ by
            simp only [reducedForm_def, SetLike.val_smul, map_smul, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul, inner_smul_right, RingHom.id_apply]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, reducedForm_def,
          Submodule.coe_add, map_add, smul_add, inner_add_left]
        ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          reducedForm_def, SetLike.val_smul, map_smul, inner_add_left,
          inner_smul_left, conj_trivial, smul_eq_mul]
        ring }
  let l_rhs : Module.Dual ℝ Λh :=
    { toFun := fun v ↦ reducedLoad KL2 gh v.1
      map_add' := fun v₁ v₂ ↦ by
        simp only [reducedLoad_def, Submodule.coe_add, inner_add_right]
      map_smul' := fun c v ↦ by
        simp only [reducedLoad_def, SetLike.val_smul, inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  have hinj : Function.Injective a_op := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h0 : a_op u u = 0 := by rw [hu]; rfl
    have hlb : α_red * reducedFluxNorm ιMinus ρ u.1 ^ 2 ≤ 0 := by
      have hc := hcoerc u.1 u.2
      change α_red * reducedFluxNorm ιMinus ρ u.1 ^ 2 ≤ a_op u u at hc
      linarith
    have hsq0 : reducedFluxNorm ιMinus ρ u.1 ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlb hα
    have hn0 : reducedFluxNorm ιMinus ρ u.1 = 0 :=
      le_antisymm (by nlinarith [reducedFluxNorm_nonneg ιMinus ρ u.1])
        (reducedFluxNorm_nonneg ιMinus ρ u.1)
    rw [reducedFluxNorm_def] at hn0
    have hι0 : ‖ιMinus u.1‖ = 0 := by
      linarith [norm_nonneg (ιMinus u.1), weightedL2Norm_nonneg μΓh ρ u.1]
    exact Subtype.ext (hιM_inj ((norm_eq_zero.mp hι0).trans (map_zero ιMinus).symm))
  have hbij : Function.Bijective a_op :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm)).mp hinj⟩
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := hbij.existsUnique l_rhs
  refine ⟨u₀.1, ?_, ?_⟩
  · dsimp only
    rw [isDiscreteReducedSolution_def]
    exact ⟨u₀.2, fun muh hmuh ↦ congrFun (congrArg DFunLike.coe hu₀) ⟨muh, hmuh⟩⟩
  · intro lamh hlamh
    rw [isDiscreteReducedSolution_def] at hlamh
    have hEq : a_op ⟨lamh, hlamh.1⟩ = l_rhs := by
      ext ⟨muh, hmuh⟩
      exact hlamh.2 muh hmuh
    exact congrArg Subtype.val (hu₀_uniq ⟨lamh, hlamh.1⟩ hEq)

/-- **Consistency of the reduced form (`\eqref{eq:red-consist}`)**:
$a_\rho(\lambda^\Gamma, \mu) =
\ell_\rho(\mu) - \langle (\tfrac{1}{2}I + K)r_h, \mu \rangle_{\Gamma_h}$
whenever $g_h = u^\Gamma + \rho\lambda^\Gamma + r_h$ and the first Calderón identity holds. -/
theorem reducedForm_consistency
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K_op : Hhalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (hpivot : ∀ (lam : Lp ℝ 2 μΓh) (v : Hhalf), ⟪lam, ιHalf v⟫_ℝ = duality (ιMinus lam) v)
    (hKL2_compat : ∀ (w : Hhalf) (mu : Lp ℝ 2 μΓh),
      ⟪KL2 (ιHalf w), mu⟫_ℝ = duality (ιMinus mu) (K_op w))
    {lamΓ : Lp ℝ 2 μΓh} {uΓ : Hhalf} {gh rh : Lp ℝ 2 μΓh}
    (hCald1 : ∀ mu : HminusHalf,
      duality mu uΓ = (1 / 2 : ℝ) * duality mu uΓ - duality mu (K_op uΓ) +
        duality mu (V (ιMinus lamΓ)))
    (hTaylor : gh = ιHalf uΓ + mulρ lamΓ + rh)
    (mu : Lp ℝ 2 μΓh) :
    reducedForm duality V KL2 ιMinus mulρ lamΓ mu =
      reducedLoad KL2 gh mu - ⟪(1 / 2 : ℝ) • rh + KL2 rh, mu⟫_ℝ := by
  rw [reducedForm_def, reducedLoad_def, hTaylor]
  simp only [map_add, smul_add, inner_add_left, inner_smul_left, conj_trivial]
  have h1 := hCald1 (ιMinus mu)
  have h2 := hKL2_compat uΓ mu
  have h3 : ⟪ιHalf uΓ, mu⟫_ℝ = duality (ιMinus mu) uΓ :=
    (real_inner_comm mu (ιHalf uΓ)).trans (hpivot mu uΓ)
  linarith

/-- **Post-processed Dirichlet trace bound (`\eqref{eq:red-post}`)**: for
$u_h = g_h - \rho\lambda_h$ and $g_h = u^\Gamma + \rho\lambda^\Gamma + r_h$,
$\|u^\Gamma - u_h\|_{L^2(\Gamma_h)} \le
\delta_h \|\lambda^\Gamma - \lambda_h\|_{L^2(\Gamma_h)} + \|r_h\|_{L^2(\Gamma_h)}$. -/
theorem reduced_dirichlet_postprocessing_error_le
    {ρ : Γh → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    {uΓ_L2 lamΓ lamh gh rh : Lp ℝ 2 μΓh}
    (hTaylor : gh = uΓ_L2 + weightMulLp hρ_meas hρ_bdd lamΓ + rh) :
    ‖uΓ_L2 - reducedDirichletRecovery (weightMulLp hρ_meas hρ_bdd) gh lamh‖ ≤
      δ * ‖lamΓ - lamh‖ + ‖rh‖ := by
  set mulρ := weightMulLp hρ_meas hρ_bdd
  have hdiff : uΓ_L2 - reducedDirichletRecovery mulρ gh lamh =
      -(mulρ (lamΓ - lamh) + rh) := by
    rw [reducedDirichletRecovery_def, hTaylor, map_sub]
    abel
  have hmul_le : ‖mulρ (lamΓ - lamh)‖ ≤ δ * ‖lamΓ - lamh‖ := by
    have h1 := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ (lamΓ - lamh)).1
    have h2 := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ (lamΓ - lamh)).2
    calc ‖mulρ (lamΓ - lamh)‖
      _ ≤ Real.sqrt δ * weightedL2Norm μΓh ρ (lamΓ - lamh) := h2
      _ ≤ Real.sqrt δ * (Real.sqrt δ * ‖lamΓ - lamh‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg δ)
      _ = (Real.sqrt δ * Real.sqrt δ) * ‖lamΓ - lamh‖ := by ring
      _ = δ * ‖lamΓ - lamh‖ := by rw [Real.mul_self_sqrt hδ]
  rw [hdiff, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add_left hmul_le _)

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

/-- **Non-vacuity witness**: on a 3D boundary measure space `EuclideanSpace ℝ (Fin 3)` with
nontrivial trace spaces ($\mathbb{R}$), offset $\delta = 1/4$, mesh size $h = 1/2$, penalty
$\gamma = 2$ ($\gamma\delta = 1/2 < 4$), and operators $V = I$, $D = 0$ (whose kernel on
$H^{1/2}_0$ is trivial), $K = 0$, $K' = 0$, the coercivity constant
`α_B = correctedCoercivityConst ...` is strictly positive and all hypotheses of
`correctedCalderonForm_coercive` and `existsUnique_discreteCorrectedSolution` hold
simultaneously on a nontrivial finite-dimensional discrete subspace $\mathcal{V}_h$. -/
theorem exists_nondegenerate_corrected_bem_witness :
    let μ0 : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac 0
    ∃ (α_B : ℝ)
      (ιMinus : Lp ℝ 2 μ0 →L[ℝ] ℝ)
      (ιHalf : ℝ →L[ℝ] Lp ℝ 2 μ0)
      (mulρ : Lp ℝ 2 μ0 →ₗ[ℝ] Lp ℝ 2 μ0)
      (Vh : Submodule ℝ (Lp ℝ 2 μ0 × ℝ)),
      0 < α_B ∧
      FiniteDimensional ℝ Vh ∧
      (∃ z ∈ Vh, z ≠ 0) ∧
      (∀ (mu : Lp ℝ 2 μ0) (v : ℝ),
        α_B * correctedErrorNorm ιMinus ιHalf 2 (fun _ ↦ (1 / 4 : ℝ)) (mu, v) ^ 2 ≤
          correctedCalderonForm (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.id ℝ ℝ) 0 0 0 ιMinus ιHalf 2 mulρ (mu, v) (mu, v)) ∧
      (∀ gh : Lp ℝ 2 μ0,
        ∃! xh : Lp ℝ 2 μ0 × ℝ,
          IsDiscreteCorrectedSolution (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.id ℝ ℝ) 0 0 0 ιMinus ιHalf 2 mulρ gh Vh xh) := by
  intro μ0
  let oneL2 : Lp ℝ 2 μ0 := MemLp.toLp (fun _ ↦ (1 : ℝ)) (memLp_const (1 : ℝ))
  let ιMinus : Lp ℝ 2 μ0 →L[ℝ] ℝ := innerSL ℝ oneL2
  let ιHalf : ℝ →L[ℝ] Lp ℝ 2 μ0 := ContinuousLinearMap.toSpanSingleton ℝ oneL2
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hρ_meas : AEStronglyMeasurable ρ μ0 := aestronglyMeasurable_const
  have hρ_nonneg : ∀ᵐ x ∂μ0, 0 ≤ ρ x := ae_of_all μ0 (fun _ ↦ by norm_num)
  have hρ_le : ∀ᵐ x ∂μ0, ρ x ≤ (1 / 4 : ℝ) := ae_of_all μ0 (fun _ ↦ le_rfl)
  have hρ_bdd : ∀ᵐ x ∂μ0, ‖ρ x‖ ≤ (1 / 4 : ℝ) :=
    ae_of_all μ0 (fun _ ↦ by simp [ρ])
  let mulρ := weightMulLp hρ_meas hρ_bdd
  let Vh : Submodule ℝ (Lp ℝ 2 μ0 × ℝ) := Submodule.span ℝ {(oneL2, (1 : ℝ))}
  let α_B := correctedCoercivityConst 1 1 1 1 1 1 (1 / 2)
  have hα_pos : 0 < α_B :=
    correctedCoercivityConst_pos zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one (by positivity) (by norm_num)
  have hone : ιHalf (1 : ℝ) = oneL2 := by
    simp [ιHalf, ContinuousLinearMap.toSpanSingleton_apply]
  have hone_ae : (oneL2 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ0] fun _ ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hinner_one : ⟪oneL2, oneL2⟫_ℝ = 1 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((oneL2 : EuclideanSpace ℝ (Fin 3) → ℝ) x)
        ((oneL2 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) =ᵐ[μ0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hone_ae] with x hx
      simp [hx]
    rw [integral_congr_ae hae, integral_dirac]
  have hιM_inj : Function.Injective ιMinus := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : ⟪oneL2, f⟫_ℝ = 0 := by
      simpa [ιMinus, innerSL_apply_apply] using hf
    have hf0 : (f : EuclideanSpace ℝ (Fin 3) → ℝ) 0 = 0 := by
      rw [L2.inner_def] at h0
      have hae : (fun x ↦ inner ℝ ((oneL2 : EuclideanSpace ℝ (Fin 3) → ℝ) x)
          ((f : EuclideanSpace ℝ (Fin 3) → ℝ) x)) =ᵐ[μ0]
          fun x ↦ (f : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        filter_upwards [hone_ae] with x hx
        simp [hx]
      rw [integral_congr_ae hae, integral_dirac] at h0
      exact h0
    refine Lp.ext_iff.mpr ?_
    have hae0 : (f : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ0] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simp [μ0, hf0]
    filter_upwards [hae0, Lp.coeFn_zero ℝ 2 μ0] with y hy hy0
    exact hy.trans hy0.symm
  have hcoerc_all : ∀ (mu : Lp ℝ 2 μ0) (v : ℝ),
      α_B * correctedErrorNorm ιMinus ιHalf 2 ρ (mu, v) ^ 2 ≤
        correctedCalderonForm (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.id ℝ ℝ) 0 0 0 ιMinus ιHalf 2 mulρ (mu, v) (mu, v) := by
    intro mu v
    exact correctedCalderonForm_coercive
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 0 0 ιMinus ιHalf
      (1 : ℝ) oneL2 (c_V := 1) (c_2D := 1) (C_one := 1) (area_min := 1)
      (c_gamma_minus := 1) (h_0 := 1) (c_0 := 1 / 2)
      (fun _ _ ↦ by simp)
      zero_lt_one
      (fun lam ↦ by simp [sq])
      hone
      (by linarith)
      zero_lt_one
      (by simp)
      (fun _ _ ↦ by simp)
      (by simp)
      zero_lt_one
      (fun w hw ↦ by
        have hw0 : w = 0 := by
          have h1 : ⟪oneL2, w • oneL2⟫_ℝ = 0 := by
            simpa [ιHalf, ContinuousLinearMap.toSpanSingleton_apply] using hw
          rw [inner_smul_right, hinner_one, mul_one] at h1
          exact h1
        simp [hw0])
      hρ_meas hρ_nonneg hρ_le hρ_bdd
      zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by positivity) (by norm_num) (by norm_num) mu v
  refine ⟨α_B, ιMinus, ιHalf, mulρ, Vh, hα_pos, inferInstance,
    ⟨(oneL2, (1 : ℝ)), Submodule.subset_span (Set.mem_singleton _), by simp⟩,
    hcoerc_all, fun gh ↦ ?_⟩
  exact existsUnique_discreteCorrectedSolution
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 0 0 ιMinus ιHalf
    hιM_inj 2 mulρ ρ Vh hα_pos (fun zh _ ↦ hcoerc_all zh.1 zh.2) gh

end ConvergenceAnalysis

end Papers.arxiv_2609_31555
