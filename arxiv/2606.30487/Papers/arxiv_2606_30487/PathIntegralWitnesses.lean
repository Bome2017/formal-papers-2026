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

public import Papers.arxiv_2606_30487.AnalyticalExamples

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Joint Intended-Domain Non-Vacuity Witnesses for Section IV Main Theorems

Constructive `n = 2` nonlinear joint-satisfiability witnesses demonstrating that the full
hypothesis bundles of Theorem 7 and Theorem 9 are simultaneously inhabited on genuine nonlinear
dynamical systems:

* `witness_theorem4_pathIntegral_fin2`: 2D asymptotically stable nonlinear system (`ex1Drift` at
  `ρ = -0.05, μ = -0.08`) satisfying the spectral spread condition invoking
  `theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn`.
* `witness_theorem5_saddle_fin2`: 2D hyperbolic saddle (`A = diag(1, -3)`) with smooth bounded
  rational PDE solutions and global flows invoking `theorem5_saddle_pos_re`,
  `theorem5_saddle_pos_re_integral_Ioi`, `theorem5_saddle_neg_re`, and
  `theorem5_saddle_neg_re_integral_Ioi`.

## Source correspondence

Validates joint satisfiability of Theorem 7 and Theorem 9 from
`NonlinearEstimation.tex` (`arXiv:2606.30487v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section PathWitnessHelpers

private noncomputable def pCoordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma pCoordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pCoordCLM n i x = x.ofLp i := rfl

private lemma pHasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) (pCoordCLM n i) x :=
  (pCoordCLM n i).hasFDerivAt

private lemma pNorm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two]
  ring

private lemma pIntegrableOn_exp_Ioi_of_neg {a c : ℝ} (ha : a < 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ioi c) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ (((Real.hasDerivAt_exp (a * t)).comp t
      ((hasDerivAt_id t).const_mul a)).const_mul a⁻¹).congr_deriv (by field_simp [ha.ne]))
    (fun _ _ ↦ (Real.exp_pos _).le)
    (by simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).const_mul a⁻¹)

private lemma pTendsto_exp_neg_mul {a c : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (a * t) * c) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, zero_mul] using
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).mul_const c

private lemma pRatU_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)) (2 * t / (1 + t ^ 2) ^ 2) t := by
  have hp : 1 + t ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_pow 2 t).div ((hasDerivAt_pow 2 t).const_add 1) hp).congr_deriv ?_
  simp only [Nat.cast_ofNat]; field_simp; ring

private lemma pAbs_ratU_le_one (t : ℝ) : |t ^ 2 / (1 + t ^ 2)| ≤ 1 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le), div_le_one hp]
  linarith [sq_nonneg t]

end PathWitnessHelpers

/-! ### Theorem 7 Non-Vacuity Witness (`n = 2`, Path-Integral) -/

/-- Joint intended-domain non-vacuity witness for
`theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn` on the 2D asymptotically stable nonlinear
system `ex1Drift (-0.05) (-0.08) 1` satisfying the spectral spread condition
`-(-0.08) + 2 (-0.05) = -0.02 < 0`. -/
theorem witness_theorem4_pathIntegral_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-0.05, -0.08]
    let c₀ : ℝ := ((-0.05 : ℝ) ^ 2 - (-0.08 : ℝ)) * 1
    let Fn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![0, -c₀ * x.ofLp 0 ^ 2]
    let s := ex1Flow (-0.05) (-0.08) 1
    let w : Fin 2 → ℝ := ![0, 1]
    IsFlowOn (fun y ↦ matCLM A y + Fn y) Set.univ s ∧
      IsLeftEigenvector w A (-0.08) ∧
      IsKoopmanEigenfunctionOn s Set.univ (-0.08) (pathIntegralPhi Fn s w (-0.08)) := by
  intro A c₀ Fn s w
  have hf_eq : (fun y ↦ matCLM A y + Fn y) = ex1Drift (-0.05) (-0.08) 1 := by
    ext y i; fin_cases i <;>
      simp [A, Fn, c₀, matCLM_ofLp, Matrix.mulVec_diagonal, sub_eq_add_neg]
    ring
  have hflow : IsFlowOn (fun y ↦ matCLM A y + Fn y) Set.univ s := by
    rw [hf_eq, ← isFlowOf_def]; exact ex1_isFlowOf (by norm_num)
  have hw : IsLeftEigenvector w A (-0.08) := by
    rw [isLeftEigenvector_iff]; ext i; fin_cases i <;> simp [w, A, Matrix.vecMul_diagonal]
  have hroots : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ -0.05 := by
    intro z hz
    dsimp only [A] at hz
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two, map_mul, mul_eq_zero] at hz
    rcases hz with hz0 | hz1
    · simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hz0
      rw [hz0]; norm_num
    · simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hz1
      rw [hz1]; norm_num
  have hstab : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun t ↦ s t x) atTop (𝓝 0) := fun x _ ↦ by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-0.05 * t) * x.ofLp 0) atTop (𝓝 0) :=
      pTendsto_exp_neg_mul (by norm_num)
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-0.08 * t) * x.ofLp 1 +
        ex1CorrectedCoeff (-0.05) (-0.08) 1 *
          (Real.exp (2 * -0.05 * t) - Real.exp (-0.08 * t)) * x.ofLp 0 ^ 2) atTop (𝓝 0) := by
      have ha : Tendsto (fun t : ℝ ↦ Real.exp (-0.08 * t) * x.ofLp 1) atTop (𝓝 0) :=
        pTendsto_exp_neg_mul (by norm_num)
      have hb : Tendsto (fun t : ℝ ↦
          ex1CorrectedCoeff (-0.05) (-0.08) 1 * x.ofLp 0 ^ 2 * Real.exp (-0.1 * t)) atTop (𝓝 0) :=
        by simpa only [mul_comm] using
          pTendsto_exp_neg_mul (a := -0.1) (c := ex1CorrectedCoeff (-0.05) (-0.08) 1 * x.ofLp 0 ^ 2)
            (by norm_num)
      have hc : Tendsto (fun t : ℝ ↦
          ex1CorrectedCoeff (-0.05) (-0.08) 1 * x.ofLp 0 ^ 2 * Real.exp (-0.08 * t)) atTop (𝓝 0) :=
        by simpa only [mul_comm] using
          pTendsto_exp_neg_mul (a := -0.08)
            (c := ex1CorrectedCoeff (-0.05) (-0.08) 1 * x.ofLp 0 ^ 2) (by norm_num)
      simpa only [add_zero, sub_zero, show ∀ t : ℝ,
        Real.exp (-0.08 * t) * x.ofLp 1 +
          ex1CorrectedCoeff (-0.05) (-0.08) 1 * (Real.exp (2 * -0.05 * t) - Real.exp (-0.08 * t)) *
            x.ofLp 0 ^ 2 =
        Real.exp (-0.08 * t) * x.ofLp 1 +
          (ex1CorrectedCoeff (-0.05) (-0.08) 1 * x.ofLp 0 ^ 2 * Real.exp (-0.1 * t) -
            ex1CorrectedCoeff (-0.05) (-0.08) 1 * x.ofLp 0 ^ 2 * Real.exp (-0.08 * t)) from
        fun t ↦ by rw [show 2 * (-0.05 : ℝ) * t = -0.1 * t by ring]; ring]
        using ha.add (hb.sub hc)
    have hpi : Tendsto (fun t i ↦ (s t x).ofLp i) atTop (𝓝 (0 : Fin 2 → ℝ)) :=
      tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1]
    have ht :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto 0).comp hpi
    rw [map_zero] at ht
    exact ht.congr (fun t ↦ by ext i; rfl)
  have hFn_cont : ContinuousOn Fn Set.univ := by
    have hpi : Continuous fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ (Fn y).ofLp i := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact continuous_const
      · exact continuous_const.mul ((pCoordCLM 2 0).continuous.pow 2)
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpi
      ).continuousOn.congr (fun y _ ↦ by ext i; rfl)
  have hFn_bound : ∀ z, ‖z‖ ≤ 1 → ‖Fn z‖ ≤ 1 * ‖z‖ ^ (2 : ℝ) := fun z _ ↦ by
    have hsq : ‖Fn z‖ ^ 2 ≤ (1 * ‖z‖ ^ 2) ^ 2 := by
      rw [pNorm_sq_fin2]
      have hz0 : |z.ofLp 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
      have hc0 : |c₀| ≤ 1 := by simp [c₀]; norm_num
      simp only [Fn, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, neg_mul, neg_sq, mul_pow, one_mul]
      have h1 : c₀ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc0]
      have h2 : z.ofLp 0 ^ 4 ≤ ‖z‖ ^ 4 := by
        have hle := abs_le.mp hz0
        have : z.ofLp 0 ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' hle.1 hle.2
        nlinarith [sq_nonneg (z.ofLp 0), sq_nonneg ‖z‖]
      nlinarith [sq_nonneg (z.ofLp 0 ^ 2)]
    simpa [Real.rpow_natCast] using le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact ⟨hflow, hw, theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn hflow hw hroots
    (by norm_num) hstab hFn_cont (by norm_num) (by norm_num) (by norm_num) hFn_bound
    (by norm_num)⟩

/-! ### Theorem 9 Non-Vacuity Witness (`n = 2`, Saddle) -/

/-- Joint intended-domain non-vacuity witness for all four saddle path-integral conclusions
(`theorem5_saddle_pos_re`, `theorem5_saddle_pos_re_integral_Ioi`, `theorem5_saddle_neg_re`,
and `theorem5_saddle_neg_re_integral_Ioi`) on `A = diag(1, -3)` with explicit smooth bounded
solutions `h_+`, `h_-` and global nonlinear flows. -/
theorem witness_theorem5_saddle_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -3]
    let ratU : ℝ → ℝ := fun u ↦ u ^ 2 / (1 + u ^ 2)
    let Fn₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x.ofLp 1 ^ 2 * (7 + x.ofLp 1 ^ 2) / (1 + x.ofLp 1 ^ 2) ^ 2, 0]
    let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ratU (x.ofLp 1)
    let s₁ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦ WithLp.toLp 2
      ![Real.exp t * (x.ofLp 0 + ratU (x.ofLp 1)) - ratU (Real.exp (-3 * t) * x.ofLp 1),
        Real.exp (-3 * t) * x.ofLp 1]
    let Fn₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![0, -(x.ofLp 0 ^ 2 * (5 + 3 * x.ofLp 0 ^ 2) / (1 + x.ofLp 0 ^ 2) ^ 2)]
    let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ratU (x.ofLp 0)
    let s₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦ WithLp.toLp 2
      ![Real.exp t * x.ofLp 0,
        Real.exp (-3 * t) * (x.ofLp 1 + ratU (x.ofLp 0)) - ratU (Real.exp t * x.ofLp 0)]
    IsFlowOn (fun y ↦ matCLM A y + Fn₁ y) Set.univ s₁ ∧
      IsLinearPartPDE A Fn₁ Set.univ (![1, 0] : Fin 2 → ℝ) 1 h₁ ∧
      IsFlowOn (fun y ↦ matCLM A y + Fn₂ y) Set.univ s₂ ∧
      IsLinearPartPDE A Fn₂ Set.univ (![0, 1] : Fin 2 → ℝ) (-3) h₂ ∧
      (∀ x, Tendsto (fun T : ℝ ↦ pair𝕜 (![1, 0] : Fin 2 → ℝ) x +
            ∫ τ in (0 : ℝ)..T, NormedSpace.exp ((-τ) • (1 : ℝ)) *
              pair𝕜 (![1, 0] : Fin 2 → ℝ) (Fn₁ (s₁ τ x))) atTop (𝓝 (pair𝕜 ![1, 0] x + h₁ x)) ∧
          pair𝕜 (![1, 0] : Fin 2 → ℝ) x + h₁ x = pair𝕜 (![1, 0] : Fin 2 → ℝ) x +
            ∫ τ in Ioi (0 : ℝ), NormedSpace.exp ((-τ) • (1 : ℝ)) *
              pair𝕜 (![1, 0] : Fin 2 → ℝ) (Fn₁ (s₁ τ x))) ∧
        (∀ x, Tendsto (fun Θ : ℝ ↦ pair𝕜 (![0, 1] : Fin 2 → ℝ) x -
              ∫ θ in (0 : ℝ)..Θ, NormedSpace.exp (θ • (-3 : ℝ)) *
                pair𝕜 (![0, 1] : Fin 2 → ℝ) (Fn₂ (s₂ (-θ) x)))
            atTop (𝓝 (pair𝕜 ![0, 1] x + h₂ x)) ∧
          pair𝕜 (![0, 1] : Fin 2 → ℝ) x + h₂ x = pair𝕜 (![0, 1] : Fin 2 → ℝ) x -
            ∫ θ in Ioi (0 : ℝ), NormedSpace.exp (θ • (-3 : ℝ)) *
              pair𝕜 (![0, 1] : Fin 2 → ℝ) (Fn₂ (s₂ (-θ) x))) := by
  intro A ratU Fn₁ h₁ s₁ Fn₂ h₂ s₂
  have hs₁ : IsFlowOn (fun y ↦ matCLM A y + Fn₁ y) Set.univ s₁ := by
    rw [← isFlowOf_def, isFlowOf_iff]
    refine ⟨fun x ↦ ?_, fun t₁ t₂ x ↦ ?_, fun t x ↦ ?_⟩
    · ext i; fin_cases i <;> simp [s₁]
    · ext i; fin_cases i
      · change Real.exp (t₁ + t₂) * (x.ofLp 0 + ratU (x.ofLp 1)) -
            ratU (Real.exp (-3 * (t₁ + t₂)) * x.ofLp 1) =
          Real.exp t₁ * (Real.exp t₂ * (x.ofLp 0 + ratU (x.ofLp 1)) -
            ratU (Real.exp (-3 * t₂) * x.ofLp 1) + ratU (Real.exp (-3 * t₂) * x.ofLp 1)) -
            ratU (Real.exp (-3 * t₁) * (Real.exp (-3 * t₂) * x.ofLp 1))
        rw [Real.exp_add, show -3 * (t₁ + t₂) = -3 * t₁ + -3 * t₂ by ring, Real.exp_add]; ring
      · change Real.exp (-3 * (t₁ + t₂)) * x.ofLp 1 =
          Real.exp (-3 * t₁) * (Real.exp (-3 * t₂) * x.ofLp 1)
        rw [show -3 * (t₁ + t₂) = -3 * t₁ + -3 * t₂ by ring, Real.exp_add]; ring
    · let g : Fin 2 → ℝ → ℝ := ![fun τ ↦ (s₁ τ x).ofLp 0, fun τ ↦ (s₁ τ x).ofLp 1]
      have hcomp : (fun τ ↦ s₁ τ x) =
          ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘
            (fun τ i ↦ g i τ) := by
        ext τ i; fin_cases i <;> rfl
      have hg1 : HasDerivAt (g 1) (-3 * (s₁ t x).ofLp 1) t := by
        refine (((Real.hasDerivAt_exp (-3 * t)).comp t
          ((hasDerivAt_id t).const_mul (-3))).mul_const (x.ofLp 1)).congr_deriv ?_
        dsimp only [Function.comp_def, id_eq]; change _ = -3 * (Real.exp (-3 * t) * x.ofLp 1); ring
      have hg0 : HasDerivAt (g 0)
          ((s₁ t x).ofLp 0 + (s₁ t x).ofLp 1 ^ 2 * (7 + (s₁ t x).ofLp 1 ^ 2) /
            (1 + (s₁ t x).ofLp 1 ^ 2) ^ 2) t := by
        have hd1 := ((Real.hasDerivAt_exp t).comp t (hasDerivAt_id t)).mul_const
          (x.ofLp 0 + ratU (x.ofLp 1))
        have hd2 := (pRatU_hasDerivAt (Real.exp (-3 * t) * x.ofLp 1)).comp t hg1
        refine (hd1.sub hd2).congr_deriv ?_
        dsimp only [Function.comp_def, id_eq]
        set u := Real.exp (-3 * t) * x.ofLp 1
        have hp : 1 + u ^ 2 ≠ 0 := by positivity
        change Real.exp t * 1 * (x.ofLp 0 + ratU (x.ofLp 1)) -
            2 * u / (1 + u ^ 2) ^ 2 * (-3 * u) =
          (Real.exp t * (x.ofLp 0 + ratU (x.ofLp 1)) - ratU u) +
            u ^ 2 * (7 + u ^ 2) / (1 + u ^ 2) ^ 2
        dsimp only [ratU]; field_simp; ring
      have hpi : HasDerivAt (fun τ i ↦ g i τ) ![((s₁ t x).ofLp 0 +
          (s₁ t x).ofLp 1 ^ 2 * (7 + (s₁ t x).ofLp 1 ^ 2) / (1 + (s₁ t x).ofLp 1 ^ 2) ^ 2),
          -3 * (s₁ t x).ofLp 1] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i <;> [exact hg0; exact hg1]
      have hfin := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
        ).hasFDerivAt.comp_hasDerivAt t hpi
      rw [← hcomp] at hfin
      refine hfin.congr_deriv ?_
      ext i; fin_cases i <;> simp [A, Fn₁, matCLM_ofLp, Matrix.mulVec_diagonal, s₁]
  have hpde₁ : IsLinearPartPDE A Fn₁ Set.univ (![1, 0] : Fin 2 → ℝ) (1 : ℝ) h₁ := fun x _ ↦ by
    have hd0 := (pRatU_hasDerivAt (x.ofLp 1)).comp_hasFDerivAt x (pHasFDerivAt_coord 1 x)
    have hd : HasFDerivAt h₁ ((2 * x.ofLp 1 / (1 + x.ofLp 1 ^ 2) ^ 2) • pCoordCLM 2 1) x := by
      refine hd0.congr_fderiv ?_
      ext v; simp [pCoordCLM_apply]
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, pCoordCLM_apply, PiLp.add_apply, matCLM_ofLp,
      Matrix.cons_val_one, Matrix.cons_val_zero, Fn₁, pair𝕜_real, dotProduct, Fin.sum_univ_two,
      mul_zero, add_zero, one_mul, h₁]
    dsimp only [A]
    rw [Matrix.mulVec_diagonal]
    dsimp only [ratU]
    have hp : 1 + x.ofLp 1 ^ 2 ≠ 0 := by positivity
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp; ring
  have hFn₁_cont : ContinuousOn Fn₁ Set.univ := by
    have hpi : Continuous fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ (Fn₁ y).ofLp i := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact (((pCoordCLM 2 1).continuous.pow 2).mul (continuous_const.add
          ((pCoordCLM 2 1).continuous.pow 2))).div ((continuous_const.add
          ((pCoordCLM 2 1).continuous.pow 2)).pow 2) fun y ↦ by positivity
      · exact continuous_const
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpi
      ).continuousOn.congr (fun y _ ↦ by ext i; rfl)
  have hint₁ : ∀ x, IntegrableOn
      (fun τ ↦ NormedSpace.exp ((-τ) • (1 : ℝ)) * pair𝕜 (![1, 0] : Fin 2 → ℝ) (Fn₁ (s₁ τ x)))
      (Ioi 0) := fun x ↦ by
    have heq : (fun τ : ℝ ↦
        NormedSpace.exp ((-τ) • (1 : ℝ)) * pair𝕜 (![1, 0] : Fin 2 → ℝ) (Fn₁ (s₁ τ x))) =
        fun τ ↦ Real.exp (-τ) * ((Real.exp (-3 * τ) * x.ofLp 1) ^ 2 *
          (7 + (Real.exp (-3 * τ) * x.ofLp 1) ^ 2) /
          (1 + (Real.exp (-3 * τ) * x.ofLp 1) ^ 2) ^ 2) := funext fun τ ↦ by
      rw [smul_eq_mul, mul_one, ← Real.exp_eq_exp_ℝ]
      simp [Fin.sum_univ_two, Fn₁, s₁]
    have hcont : Continuous (fun τ : ℝ ↦
        NormedSpace.exp ((-τ) • (1 : ℝ)) * pair𝕜 (![1, 0] : Fin 2 → ℝ) (Fn₁ (s₁ τ x))) := by
      rw [heq]
      have hu : Continuous fun τ : ℝ ↦ Real.exp (-3 * τ) * x.ofLp 1 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
      exact (Real.continuous_exp.comp continuous_neg).mul
        (((hu.pow 2).mul (continuous_const.add (hu.pow 2))).div
          ((continuous_const.add (hu.pow 2)).pow 2) fun τ ↦ by positivity)
    refine ((pIntegrableOn_exp_Ioi_of_neg (a := -1) (c := 0) (by norm_num)).const_mul 8).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    rw [congrFun heq τ, Real.norm_eq_abs, abs_mul]
    set u := Real.exp (-3 * τ) * x.ofLp 1
    have hbd : |u ^ 2 * (7 + u ^ 2) / (1 + u ^ 2) ^ 2| ≤ 8 := by
      have hp : 0 < (1 + u ^ 2) ^ 2 := by positivity
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hp.le),
        div_le_iff₀ hp]
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2 - 1)]
    have hexp : |Real.exp (-τ)| = Real.exp (-τ) := abs_of_pos (Real.exp_pos _)
    rw [hexp, neg_one_mul]
    nlinarith [Real.exp_pos (-τ)]
  have hs₂ : IsFlowOn (fun y ↦ matCLM A y + Fn₂ y) Set.univ s₂ := by
    rw [← isFlowOf_def, isFlowOf_iff]
    refine ⟨fun x ↦ ?_, fun t₁ t₂ x ↦ ?_, fun t x ↦ ?_⟩
    · ext i; fin_cases i <;> simp [s₂]
    · ext i; fin_cases i
      · change Real.exp (t₁ + t₂) * x.ofLp 0 = Real.exp t₁ * (Real.exp t₂ * x.ofLp 0)
        rw [Real.exp_add]; ring
      · change Real.exp (-3 * (t₁ + t₂)) * (x.ofLp 1 + ratU (x.ofLp 0)) -
            ratU (Real.exp (t₁ + t₂) * x.ofLp 0) =
          Real.exp (-3 * t₁) * (Real.exp (-3 * t₂) * (x.ofLp 1 + ratU (x.ofLp 0)) -
            ratU (Real.exp t₂ * x.ofLp 0) + ratU (Real.exp t₂ * x.ofLp 0)) -
            ratU (Real.exp t₁ * (Real.exp t₂ * x.ofLp 0))
        rw [Real.exp_add, show -3 * (t₁ + t₂) = -3 * t₁ + -3 * t₂ by ring, Real.exp_add]; ring
    · let g : Fin 2 → ℝ → ℝ := ![fun τ ↦ (s₂ τ x).ofLp 0, fun τ ↦ (s₂ τ x).ofLp 1]
      have hcomp : (fun τ ↦ s₂ τ x) =
          ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘
            (fun τ i ↦ g i τ) := by
        ext τ i; fin_cases i <;> rfl
      have hg0 : HasDerivAt (g 0) ((s₂ t x).ofLp 0) t := by
        refine (((Real.hasDerivAt_exp t).comp t (hasDerivAt_id t)).mul_const (x.ofLp 0)).congr_deriv
          ?_
        dsimp only [Function.comp_def, id_eq]; change _ = Real.exp t * x.ofLp 0; ring
      have hg1 : HasDerivAt (g 1)
          (-3 * (s₂ t x).ofLp 1 - (s₂ t x).ofLp 0 ^ 2 * (5 + 3 * (s₂ t x).ofLp 0 ^ 2) /
            (1 + (s₂ t x).ofLp 0 ^ 2) ^ 2) t := by
        have hd1 := ((Real.hasDerivAt_exp (-3 * t)).comp t
          ((hasDerivAt_id t).const_mul (-3))).mul_const (x.ofLp 1 + ratU (x.ofLp 0))
        have hd2 := (pRatU_hasDerivAt (Real.exp t * x.ofLp 0)).comp t hg0
        refine (hd1.sub hd2).congr_deriv ?_
        dsimp only [Function.comp_def, id_eq]
        set u := Real.exp t * x.ofLp 0
        have hp : 1 + u ^ 2 ≠ 0 := by positivity
        change Real.exp (-3 * t) * (-3 * 1) * (x.ofLp 1 + ratU (x.ofLp 0)) -
            2 * u / (1 + u ^ 2) ^ 2 * u =
          -3 * (Real.exp (-3 * t) * (x.ofLp 1 + ratU (x.ofLp 0)) - ratU u) -
            u ^ 2 * (5 + 3 * u ^ 2) / (1 + u ^ 2) ^ 2
        dsimp only [ratU]; field_simp; ring
      have hpi : HasDerivAt (fun τ i ↦ g i τ) ![(s₂ t x).ofLp 0,
          -3 * (s₂ t x).ofLp 1 - (s₂ t x).ofLp 0 ^ 2 * (5 + 3 * (s₂ t x).ofLp 0 ^ 2) /
            (1 + (s₂ t x).ofLp 0 ^ 2) ^ 2] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i <;> [exact hg0; exact hg1]
      have hfin := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
        ).hasFDerivAt.comp_hasDerivAt t hpi
      rw [← hcomp] at hfin
      refine hfin.congr_deriv ?_
      ext i; fin_cases i <;>
        simp [A, Fn₂, matCLM_ofLp, Matrix.mulVec_diagonal, s₂, sub_eq_add_neg]
  have hpde₂ : IsLinearPartPDE A Fn₂ Set.univ (![0, 1] : Fin 2 → ℝ) (-3 : ℝ) h₂ := fun x _ ↦ by
    have hd0 := (pRatU_hasDerivAt (x.ofLp 0)).comp_hasFDerivAt x (pHasFDerivAt_coord 0 x)
    have hd : HasFDerivAt h₂ ((2 * x.ofLp 0 / (1 + x.ofLp 0 ^ 2) ^ 2) • pCoordCLM 2 0) x := by
      refine hd0.congr_fderiv ?_
      ext v; simp [pCoordCLM_apply]
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, pCoordCLM_apply, PiLp.add_apply, matCLM_ofLp,
      Matrix.cons_val_one, Matrix.cons_val_zero, Fn₂, pair𝕜_real, dotProduct, Fin.sum_univ_two,
      zero_mul, zero_add, one_mul, h₂]
    dsimp only [A]
    rw [Matrix.mulVec_diagonal]
    dsimp only [ratU]
    have hp : 1 + x.ofLp 0 ^ 2 ≠ 0 := by positivity
    simp only [Matrix.cons_val_zero]
    field_simp; ring
  have hFn₂_cont : ContinuousOn Fn₂ Set.univ := by
    have hpi : Continuous fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ (Fn₂ y).ofLp i := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact continuous_const
      · exact ((((pCoordCLM 2 0).continuous.pow 2).mul
          ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (5 : ℝ)).add
          ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (3 : ℝ)).mul
            ((pCoordCLM 2 0).continuous.pow 2)))).div
          (((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)).add
            ((pCoordCLM 2 0).continuous.pow 2)).pow 2)
          fun y ↦ ne_of_gt (by simp only [Pi.pow_apply, Pi.add_apply]; positivity)).neg
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpi
      ).continuousOn.congr (fun y _ ↦ by ext i; rfl)
  have hint₂ : ∀ x, IntegrableOn
      (fun θ ↦ NormedSpace.exp (θ • (-3 : ℝ)) * pair𝕜 (![0, 1] : Fin 2 → ℝ) (Fn₂ (s₂ (-θ) x)))
      (Ioi 0) := fun x ↦ by
    have heq : (fun θ : ℝ ↦
        NormedSpace.exp (θ • (-3 : ℝ)) * pair𝕜 (![0, 1] : Fin 2 → ℝ) (Fn₂ (s₂ (-θ) x))) =
        fun θ ↦ Real.exp (-3 * θ) * (-(Real.exp (-θ) * x.ofLp 0) ^ 2 *
          (5 + 3 * (Real.exp (-θ) * x.ofLp 0) ^ 2) /
          (1 + (Real.exp (-θ) * x.ofLp 0) ^ 2) ^ 2) := funext fun θ ↦ by
      rw [smul_eq_mul, mul_comm θ (-3), ← Real.exp_eq_exp_ℝ]
      simp [Fin.sum_univ_two, Fn₂, s₂]; ring
    have hcont : Continuous (fun θ : ℝ ↦
        NormedSpace.exp (θ • (-3 : ℝ)) * pair𝕜 (![0, 1] : Fin 2 → ℝ) (Fn₂ (s₂ (-θ) x))) := by
      rw [heq]
      have hu : Continuous fun θ : ℝ ↦ Real.exp (-θ) * x.ofLp 0 :=
        (Real.continuous_exp.comp continuous_neg).mul continuous_const
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((((hu.pow 2).neg).mul (continuous_const.add
          (continuous_const.mul (hu.pow 2)))).div
          ((continuous_const.add (hu.pow 2)).pow 2) fun θ ↦ by positivity)
    refine ((pIntegrableOn_exp_Ioi_of_neg (a := -3) (c := 0) (by norm_num)).const_mul 8).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ _
    rw [congrFun heq θ, Real.norm_eq_abs, abs_mul]
    set u := Real.exp (-θ) * x.ofLp 0
    have hbd : |-(u ^ 2) * (5 + 3 * u ^ 2) / (1 + u ^ 2) ^ 2| ≤ 8 := by
      have hp : 0 < (1 + u ^ 2) ^ 2 := by positivity
      rw [neg_mul, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hp.le),
        div_le_iff₀ hp]
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2 - 1)]
    have hexp : |Real.exp (-3 * θ)| = Real.exp (-3 * θ) := abs_of_pos (Real.exp_pos _)
    rw [hexp]
    nlinarith [Real.exp_pos (-3 * θ)]
  refine ⟨hs₁, hpde₁, hs₂, hpde₂, fun x ↦ ⟨theorem5_saddle_pos_re hs₁ hpde₁ hFn₁_cont
      (fun y _ ↦ by simpa [h₁, Real.norm_eq_abs] using pAbs_ratU_le_one (y.ofLp 1))
      (by norm_num) (mem_univ x),
    theorem5_saddle_pos_re_integral_Ioi hs₁ hpde₁
      (fun y _ ↦ by simpa [h₁, Real.norm_eq_abs] using pAbs_ratU_le_one (y.ofLp 1))
      (by norm_num) (mem_univ x) (hint₁ x)⟩,
    fun x ↦ ⟨theorem5_saddle_neg_re hs₂ hpde₂ hFn₂_cont
      (fun y _ ↦ by simpa [h₂, Real.norm_eq_abs] using pAbs_ratU_le_one (y.ofLp 0))
      (by norm_num) (mem_univ x),
    theorem5_saddle_neg_re_integral_Ioi hs₂ hpde₂
      (fun y _ ↦ by simpa [h₂, Real.norm_eq_abs] using pAbs_ratU_le_one (y.ofLp 0))
      (by norm_num) (mem_univ x) (hint₂ x)⟩⟩

end Papers.arxiv_2606_30487
