module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.ViscosityHomogenization

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Viscosity Inf-Sup Variational Formula and Irreversible Witness for the Tilted HJB Operator

Formalization of the viscosity inf-sup variational formula (`\label{prop:var-mu}`,
`\label{eq:lambda-var-inf-sup}`) and a non-vacuous periodic irreversible witness for Proposition 5
of *Contact Large Deviations of Stochastic Vector Bundles* (`arXiv:2609.19679v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Viscosity inf-sup variational formula (`PerC1` and `BoundedC1`)**:
  `sInf_sSup_tiltedHJBOperator_eq_of_viscosity`.
- **Non-vacuous periodic irreversible witness**: `periodicIrreversibleWitness_prop5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace Viscosity TauCeti.PDE
open scoped ENNReal NNReal Matrix

private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι
private abbrev e₁ {ι : Type*} [DecidableEq ι] (i : ι) : Euc ι := EuclideanSpace.single i 1
private abbrev toCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Euc ι →L[ℝ] Euc ι := Matrix.toEuclideanCLM (𝕜 := ℝ) M
private abbrev SubSol {ι : Type*} [Fintype ι] :=
  IsFirstOrderViscositySubsolutionOn (E := Euc ι) Set.univ
private abbrev SupSol {ι : Type*} [Fintype ι] :=
  IsFirstOrderViscositySupersolutionOn (E := Euc ι) Set.univ
private abbrev ergF {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Euc ι → ℝ) (v : Euc ι → Euc ι)
    (A : Euc ι → Matrix ι ι ℝ) (μ : ℝ) : Euc ι × ℝ × Euc ι → ℝ :=
  fun q ↦ quadHamiltonian f v A q.1 q.2.2 - μ

/-! ### Viscosity inf-sup variational formula on `PerC1` and `BoundedC1` -/

section VariationalFormula

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mu_le_of_boundedC1_bound {f : Euc ι → ℝ} {v : Euc ι → Euc ι}
    {A : Euc ι → Matrix ι ι ℝ} {c₀ μ S : ℝ} (hc₀ : 0 < c₀) (hf_cont : Continuous f)
    (hf_per : IsUnitPeriodic f) (hv_cont : Continuous v) (hv_per : IsUnitPeriodic v)
    (hA_cont : Continuous fun y ↦ toCLM (A y)) (hA_per : IsUnitPeriodic A)
    (hA_coerc : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) {W_q : Euc ι → ℝ}
    (hWq_per : IsUnitPeriodic W_q) (hWq_sup : SupSol (ergF f v A μ) W_q) {W : Euc ι → ℝ}
    (hW : W ∈ BoundedC1 ι) (hS : ∀ y, quadHamiltonian f v A y (gradient W y) ≤ S) : μ ≤ S := by
  obtain ⟨hW_c1, C_W, hCW⟩ := mem_BoundedC1_iff.mp hW
  have hWq_cont : Continuous W_q := continuousOn_univ.mp hWq_sup.continuousOn
  obtain ⟨C_q, hCq0, hCq⟩ := isUnitPeriodic_bounded_abs hWq_cont hWq_per
  obtain ⟨M_f, _, hMf⟩ := isUnitPeriodic_bounded_abs hf_cont hf_per
  obtain ⟨M_v, _, hMv⟩ := isUnitPeriodic_bounded_norm hv_cont hv_per
  obtain ⟨M_A, _, hMA⟩ :=
    isUnitPeriodic_bounded_norm hA_cont
      (isUnitPeriodic_iff.mpr fun y i ↦ congrArg toCLM (isUnitPeriodic_iff.mp hA_per y i))
  have hCW0 : 0 ≤ C_W := (abs_nonneg (W 0)).trans (hCW 0)
  let K : ℝ := √(max 0 (4 * (S + M_f + M_v ^ 2 / c₀) / c₀))
  have hK : ∀ y, ‖gradient W y‖ ≤ K :=
    fun y ↦ norm_le_of_quadHamiltonian_le hc₀ hMf hMv hA_coerc (hS y)
  let D : ℝ := 2 * √(2 * (C_W + C_q))
  have hstep : ∀ ε : ℝ, 0 < ε →
      μ ≤ S + (M_v + M_A * K) * (D * √ε) + (1 / 2 : ℝ) * M_A * (D * √ε) ^ 2 := fun ε hε ↦ by
    let ψ : Euc ι → ℝ := fun y ↦ W y - W_q y - ε * ‖y‖ ^ 2
    let R : ℝ := √((2 * (C_W + C_q) + 1) / ε)
    obtain ⟨y_ε, _, hy_max⟩ := (isCompact_closedBall (0 : Euc ι) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
      ((hW_c1.continuous.sub hWq_cont).sub
        (continuous_const.mul (continuous_norm.pow 2))).continuousOn
    have hψ_global : ∀ y, ψ y ≤ ψ y_ε := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : Euc ι) R
      · exact hy_max hy
      · have hsq := sq_lt_of_sqrt_lt (by positivity)
          (by simpa [Metric.mem_closedBall, not_le] using hy : R < ‖y‖)
        have : 2 * (C_W + C_q) + 1 < ε * ‖y‖ ^ 2 := by
          have := mul_lt_mul_of_pos_left hsq hε; rwa [mul_div_cancel₀ _ hε.ne'] at this
        refine (show ψ y ≤ ψ 0 by
          have := abs_le.mp (hCW y); have := abs_le.mp (hCq y)
          have := abs_le.mp (hCW 0); have := abs_le.mp (hCq 0)
          simp only [ψ, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]; linarith).trans
          (hy_max (Metric.mem_closedBall_self (Real.sqrt_nonneg _)))
    have hnb : ‖-(2 * ε) • y_ε‖ ≤ D * √ε := by
      have h0 := hψ_global 0
      simp only [ψ, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h0
      have := abs_le.mp (hCW y_ε); have := abs_le.mp (hCq y_ε)
      have := abs_le.mp (hCW 0); have := abs_le.mp (hCq 0)
      have : ‖-(2 * ε) • y_ε‖ ^ 2 ≤ (D * √ε) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
          show (D * √ε) ^ 2 = 4 * (2 * (C_W + C_q)) * ε by
            simp only [D, mul_pow]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hε.le]; ring]
        nlinarith
      nlinarith [norm_nonneg (-(2 * ε) • y_ε), show 0 ≤ D * √ε by dsimp only [D]; positivity]
    let φ : Euc ι → ℝ := fun y ↦ W y - ε * ‖y‖ ^ 2 - ψ y_ε
    have hgrad : gradient φ y_ε = gradient W y_ε + -(2 * ε) • y_ε := by
      have hfd : HasFDerivAt φ (fderiv ℝ W y_ε + innerSL ℝ (-(2 * ε) • y_ε)) y_ε := by
        convert (((hW_c1.differentiable one_ne_zero y_ε).hasFDerivAt.sub
          ((by simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : Euc ι) y_ε :
            HasFDerivAt (fun y : Euc ι ↦ ‖y‖ ^ 2) (2 • innerSL ℝ y_ε) y_ε).const_mul ε)).sub_const
          (ψ y_ε)) using 1; ext v; simp; ring
      rw [gradient, hfd.fderiv, map_add, toDual_symm_innerSL, ← gradient]
    have hsup := (isFirstOrderViscositySupersolutionOn_iff.mp hWq_sup).2 φ y_ε
      ((hW_c1.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ))).sub contDiff_const).contDiffAt
      (touchesFromBelowOn_iff.mpr ⟨mem_univ _, by simp [φ, ψ], Eventually.of_forall fun y ↦ by
        have hy := hψ_global y; simp only [φ, ψ] at hy ⊢; linarith⟩)
    rw [hgrad] at hsup
    have := quadHamiltonian_momentum_diff_le (f := f) hMv hMA y_ε (gradient W y_ε) (-(2 * ε) • y_ε)
    have hMA0 : 0 ≤ M_A := (norm_nonneg _).trans (hMA 0)
    have hMv0 : 0 ≤ M_v := (norm_nonneg _).trans (hMv 0)
    have hK0 : 0 ≤ K := Real.sqrt_nonneg _
    have hD0 : 0 ≤ D * √ε := by dsimp only [D]; positivity
    have := mul_le_mul (show M_v + M_A * ‖gradient W y_ε‖ ≤ M_v + M_A * K by nlinarith [hK y_ε])
      hnb (norm_nonneg _) (by positivity)
    have := sq_le_sq' (by linarith [norm_nonneg (-(2 * ε) • y_ε)]) hnb
    nlinarith [hS y_ε]
  have hsq : Tendsto (fun n : ℕ ↦ √(1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Real.sqrt_zero] at h
  have hlim : Tendsto (fun n : ℕ ↦ S + (M_v + M_A * K) * (D * √(1 / (n + 1 : ℝ))) +
      (1 / 2 : ℝ) * M_A * (D * √(1 / (n + 1 : ℝ))) ^ 2) atTop (𝓝 S) := by
    simpa using ((tendsto_const_nhds (x :=
      S)).add ((hsq.const_mul D).const_mul (M_v + M_A * K))).add
      (((hsq.const_mul D).pow 2).const_mul ((1 / 2 : ℝ) * M_A))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hstep (1 / (n + 1 : ℝ)) (by positivity))

private lemma quadHamiltonian_gradient_le_of_differentiableAt {f : Euc ι → ℝ} {v : Euc ι → Euc ι}
    {A : Euc ι → Matrix ι ι ℝ} {μ : ℝ} (hf_cont : Continuous f) (hv_cont : Continuous v)
    (hA_cont : Continuous fun y ↦ toCLM (A y)) {W_q : Euc ι → ℝ}
    (hWq_sub : SubSol (ergF f v A μ) W_q) {x₀ : Euc ι} (hdiff : DifferentiableAt ℝ W_q x₀) :
    quadHamiltonian f v A x₀ (gradient W_q x₀) ≤ μ := by
  have hWq_cont : Continuous W_q := continuousOn_univ.mp hWq_sub.continuousOn
  set p := gradient W_q x₀
  have hfd_p : HasFDerivAt W_q (innerSL ℝ p) x₀ := by
    convert hdiff.hasFDerivAt using 1
    ext u; simp only [p, gradient, innerSL_apply_apply, toDual_symm_apply]
  have hstep : ∀ η : ℝ, 0 < η → ∃ (y_δ e_δ : Euc ι), ‖y_δ - x₀‖ ≤ 2 * η ∧ ‖e_δ‖ ≤ η ∧
      quadHamiltonian f v A y_δ (p + e_δ) ≤ μ := fun η hη ↦ by
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hfd_p.isLittleO) (half_pos hη))
    set r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
    set δ : ℝ := min (r / 8) η; have hδ : 0 < δ := lt_min (by positivity) hη
    let φ : Euc ι → ℝ := fun y ↦ ⟪p, y - x₀⟫_ℝ + η * √(‖y - x₀‖ ^ 2 + δ ^ 2)
    have hφ_c1 : ContDiff ℝ 1 φ :=
      ((innerSL ℝ p).contDiff.comp (contDiff_id.sub contDiff_const)).add
        (contDiff_const.mul (contDiff_sqrt_norm_sq_add x₀ hδ))
    obtain ⟨y_δ, hy_mem, hy_max⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
      ⟨x₀, Metric.mem_closedBall_self hr.le⟩ (hWq_cont.sub hφ_c1.continuous).continuousOn
    have hdiff_b : |W_q y_δ - W_q x₀ - ⟪p, y_δ - x₀⟫_ℝ| ≤ (η / 2) * ‖y_δ - x₀‖ := by
      simpa [Real.norm_eq_abs] using hball (lt_of_le_of_lt hy_mem (half_lt_self hr₀))
    have hsq_ge : ‖y_δ - x₀‖ ≤ √(‖y_δ - x₀‖ ^ 2 + δ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have hgx₀ : W_q x₀ - φ x₀ ≤ W_q y_δ - φ y_δ := hy_max (Metric.mem_closedBall_self hr.le)
    have hnorm_yδ : ‖y_δ - x₀‖ ≤ 2 * δ := by
      rw [show φ x₀ = η * δ by simp [φ, Real.sqrt_sq hδ.le]] at hgx₀; dsimp only [φ] at hgx₀
      nlinarith [(abs_le.mp hdiff_b).2, mul_le_mul_of_nonneg_left hsq_ge hη.le]
    have hy_ball : y_δ ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [min_le_left (r / 8) η]
    let ψ : Euc ι → ℝ := fun y ↦ φ y + (W_q y_δ - φ y_δ)
    let e_δ : Euc ι := (η * (√(‖y_δ - x₀‖ ^ 2 + δ ^ 2))⁻¹) • (y_δ - x₀)
    have hgrad : gradient ψ y_δ = p + e_δ := by
      have hfd1 : HasFDerivAt (fun y ↦ ⟪p, y - x₀⟫_ℝ) (innerSL ℝ p) y_δ := by
        change HasFDerivAt ((innerSL ℝ p) ∘ fun y ↦ y - x₀) (innerSL ℝ p) y_δ
        simpa using (innerSL ℝ p).hasFDerivAt.comp y_δ ((hasFDerivAt_id y_δ).sub_const x₀)
      have hfd2 : HasFDerivAt (fun y ↦ η * √(‖y - x₀‖ ^ 2 + δ ^ 2)) (innerSL ℝ e_δ) y_δ := by
        convert (hasFDerivAt_sqrt_norm_sq_add x₀ y_δ hδ).const_mul η using 1
        ext u; simp [e_δ, mul_assoc]
      have hfd : HasFDerivAt ψ (innerSL ℝ (p + e_δ)) y_δ := by
        convert (hfd1.add hfd2).add_const (W_q y_δ - φ y_δ) using 1; ext u; simp
      rw [gradient, hfd.fderiv, toDual_symm_innerSL]
    have hsub_val := (isFirstOrderViscositySubsolutionOn_iff.mp hWq_sub).2 ψ y_δ
      (hφ_c1.add contDiff_const).contDiffAt (by
        rw [touchesFromAboveOn_iff, nhdsWithin_univ]; refine ⟨mem_univ _, by simp [ψ], ?_⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with y hy
        have hmy : W_q y - φ y ≤ W_q y_δ - φ y_δ := hy_max (Metric.ball_subset_closedBall hy)
        dsimp only [ψ]; linarith)
    rw [hgrad] at hsub_val
    have he_norm : ‖e_δ‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsqp : 0 < √(‖y_δ - x₀‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      exact (show η * (√(‖y_δ - x₀‖ ^ 2 + δ ^ 2))⁻¹ * ‖y_δ - x₀‖ =
        η * (‖y_δ - x₀‖ / √(‖y_δ - x₀‖ ^ 2 + δ ^ 2)) by ring).trans_le
        ((mul_le_mul_of_nonneg_left ((div_le_one hsqp).mpr hsq_ge) hη.le).trans_eq (mul_one η))
    exact ⟨y_δ, e_δ, hnorm_yδ.trans (by linarith [min_le_right (r / 8) η]), he_norm, by linarith⟩
  choose ys es hys hes hle using fun n : ℕ ↦ hstep (1 / (n + 1 : ℝ)) (by positivity)
  have hys_lim : Tendsto ys atTop (𝓝 x₀) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hys
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)))
  have hes_lim : Tendsto es atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hes tendsto_one_div_add_atTop_nhds_zero_nat)
  have hH_cont : Continuous fun q : Euc ι × ℝ × Euc ι ↦ quadHamiltonian f v A q.1 q.2.2 :=
    (continuous_quadHamiltonian_triple hf_cont hv_cont hA_cont 0).congr fun q ↦ by simp
  have hlim : Tendsto (fun n ↦ quadHamiltonian f v A (ys n) (p + es n)) atTop
      (𝓝 (quadHamiltonian f v A x₀ p)) := by
    have hpe : Tendsto (fun n ↦ p + es n) atTop (𝓝 p) := by
      simpa using tendsto_const_nhds.add hes_lim
    exact (hH_cont.tendsto (x₀, 0,
      p)).comp (hys_lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hpe))
  exact le_of_tendsto hlim (Eventually.of_forall hle)

private lemma exists_perC1_quadHamiltonian_le {f : Euc ι → ℝ} {v : Euc ι → Euc ι}
    {A : Euc ι → Matrix ι ι ℝ} {C_f C_v C_A L : ℝ≥0} {c₀ μ : ℝ} (hc₀ : 0 < c₀)
    (hf_lip : LipschitzWith C_f f) (hv_lip : LipschitzWith C_v v)
    (hA_lip : LipschitzWith C_A fun y ↦ toCLM (A y)) (hA_symm : ∀ y, (A y).IsSymm)
    (hA_coerc : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) {W_q : Euc ι → ℝ}
    (hWq_per : IsUnitPeriodic W_q) (hWq_lip : LipschitzWith L W_q)
    (hWq_sub : SubSol (ergF f v A μ) W_q) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ PerC1 ι, ∀ y, quadHamiltonian f v A y (gradient W y) ≤ μ + η := by
  let C_lip : ℝ := (C_f : ℝ) + (C_v : ℝ) * (L : ℝ) + (1 / 2 : ℝ) * (C_A : ℝ) * (L : ℝ) ^ 2
  have hClip0 : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
  let ε : ℝ := η / (C_lip + 1); have hε : 0 < ε := by positivity
  let φ_ε : ContDiffBump (0 : Euc ι) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let κ : Euc ι → ℝ := φ_ε.normed volume
  have hκ_nn : ∀ z, 0 ≤ κ z := φ_ε.nonneg_normed
  have hκ_cont : Continuous κ := (φ_ε.contDiff_normed (n := (1 : ℕ∞))).continuous
  let W_ε : Euc ι → ℝ := convolution κ W_q (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hWε_c1 : ContDiff ℝ 1 W_ε :=
    (φ_ε.hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ_ε.contDiff_normed (n := (1 : ℕ∞))) hWq_lip.continuous.locallyIntegrable
  have hWε_per : IsUnitPeriodic W_ε := isUnitPeriodic_iff.mpr fun y i ↦ by
    simp only [W_ε, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; congr 1; ext z
    rw [show y + e₁ i - z = (y - z) + e₁ i by abel, isUnitPeriodic_iff.mp hWq_per (y - z) i]
  have hae_diff : ∀ᵐ x ∂(volume : Measure (Euc ι)), DifferentiableAt ℝ W_q x :=
    hWq_lip.ae_differentiableAt
  have hgrad_meas : Measurable (gradient W_q) :=
    ((toDual ℝ (Euc ι)).symm.continuous.measurable).comp (measurable_fderiv ℝ W_q)
  have hgrad_norm : ∀ x, ‖gradient W_q x‖ ≤ L := fun x ↦ by
    rw [show ‖gradient W_q x‖ = ‖fderiv ℝ W_q x‖ from (toDual ℝ (Euc ι)).symm.norm_map _]
    exact norm_fderiv_le_of_lipschitz ℝ hWq_lip
  obtain ⟨C_q, _, hCq⟩ := isUnitPeriodic_bounded_abs hWq_lip.continuous hWq_per
  have hint_g : ∀ y, Integrable (fun z ↦ κ z • gradient W_q (y - z)) volume := fun y ↦
    ((φ_ε.integrable_normed).mul_const (L : ℝ)).mono'
      ((hκ_cont.measurable.smul
        (hgrad_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hκ_nn z)]
        exact mul_le_mul_of_nonneg_left (hgrad_norm (y - z)) (hκ_nn z))
  have hWε_grad : ∀ y, gradient W_ε y = ∫ z, κ z • gradient W_q (y - z) := fun y ↦ by
    have hae_y := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hae_diff
    apply ext_inner_right ℝ; intro u
    have hdir_lhs := tendsto_dir_slope (hWε_c1.differentiable one_ne_zero y).hasFDerivAt u
    rw [show fderiv ℝ W_ε y u = ⟪gradient W_ε y, u⟫_ℝ by simp [gradient, toDual_symm_apply]]
      at hdir_lhs
    have hWq_int : ∀ x : Euc ι, Integrable (fun z ↦ κ z * W_q (x - z)) volume := fun x ↦
      ((φ_ε.integrable_normed).mul_const C_q).mono'
        ((hκ_cont.mul (hWq_lip.continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hκ_nn z), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hCq _) (hκ_nn z))
    have hdir_eq : ∀ n : ℕ, (W_ε (y + (1 / (n + 1 : ℝ)) • u) - W_ε y) / (1 / (n + 1 : ℝ)) =
        ∫ z, κ z * ((W_q (y - z + (1 / (n + 1 : ℝ)) • u) - W_q (y - z)) /
          (1 / (n + 1 : ℝ))) := fun n ↦ by
      simp only [W_ε, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub (hWq_int _) (hWq_int _), ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
      rw [show y + (1 / (n + 1 : ℝ)) • u - z = y - z + (1 / (n + 1 : ℝ)) • u by abel]; ring
    have hdir_rhs : Tendsto (fun n : ℕ ↦ ∫ z, κ z * ((W_q (y - z + (1 / (n + 1 : ℝ)) • u) -
        W_q (y - z)) / (1 / (n + 1 : ℝ)))) atTop (𝓝 (∫ z, κ z * ⟪gradient W_q (y - z), u⟫_ℝ)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ κ z * ((L : ℝ) * ‖u‖))
        (fun n ↦ (by have := hWq_lip.continuous; fun_prop : Continuous fun z ↦ κ z *
          ((W_q (y - z + (1 / (n + 1 : ℝ)) • u) - W_q (y - z)) /
            (1 / (n + 1 : ℝ)))).aestronglyMeasurable)
        ((φ_ε.integrable_normed).mul_const ((L : ℝ) * ‖u‖))
        (fun n ↦ Eventually.of_forall fun z ↦ ?_) ?_
      · have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        rw [norm_mul, Real.norm_of_nonneg (hκ_nn z), Real.norm_eq_abs, abs_div, abs_of_pos hpos]
        refine mul_le_mul_of_nonneg_left ?_ (hκ_nn z)
        have hd := hWq_lip.dist_le_mul (y - z + (1 / (n + 1 : ℝ)) • u) (y - z)
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hpos.le] at hd; rw [div_le_iff₀ hpos]; linarith
      · filter_upwards [hae_y] with z hz
        have hs := (tendsto_dir_slope hz.hasFDerivAt u).const_mul (κ z)
        rwa [show fderiv ℝ W_q (y - z) u = ⟪gradient W_q (y - z), u⟫_ℝ by
          simp [gradient, toDual_symm_apply]] at hs
    rw [funext hdir_eq] at hdir_lhs
    rw [tendsto_nhds_unique hdir_lhs hdir_rhs, real_inner_comm, ← integral_inner (hint_g y) u]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [real_inner_smul_right, real_inner_comm])
  refine ⟨W_ε, mem_PerC1_iff.mpr ⟨hWε_c1, hWε_per⟩, fun y ↦ ?_⟩
  have hae_y := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hae_diff
  let g : Euc ι → Euc ι := fun z ↦ gradient W_q (y - z)
  let gbar : Euc ι := gradient W_ε y
  let T : Euc ι →L[ℝ] Euc ι := toCLM (A y)
  have hg_meas : Measurable g := hgrad_meas.comp (measurable_const.sub measurable_id)
  have hT_eq : ∀ p, (A y).toEuclideanLin p = T p := fun p ↦ (Matrix.toEuclideanCLM_apply _ _).symm
  have hsym : ∀ a b : Euc ι, ⟪a, T b⟫_ℝ = ⟪b, T a⟫_ℝ := fun a b ↦ by
    have hH : (A y).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA_symm y
    have h1 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) a b
    simpa only [hT_eq, real_inner_comm] using h1.symm
  have hint_v : Integrable (fun z ↦ ⟪v y, κ z • g z⟫_ℝ) volume :=
    (innerSL ℝ (v y)).integrable_comp (hint_g y)
  have hint_cross : Integrable (fun z ↦ ⟪T gbar, κ z • g z⟫_ℝ) volume :=
    (innerSL ℝ (T gbar)).integrable_comp (hint_g y)
  have hint_q : Integrable (fun z ↦ κ z * ⟪g z, T (g z)⟫_ℝ) volume :=
    ((φ_ε.integrable_normed).mul_const (‖T‖ * (L : ℝ) ^ 2)).mono'
      ((hκ_cont.measurable.mul (continuous_inner.measurable.comp
        (hg_meas.prodMk (T.continuous.measurable.comp hg_meas)))).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hκ_nn z), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (hκ_nn z)
        have hp : ‖g z‖ ≤ L := hgrad_norm (y - z)
        exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (T.le_opNorm _)
          (norm_nonneg _)).trans ((mul_le_mul hp (mul_le_mul_of_nonneg_left hp (norm_nonneg T))
            (by positivity) (NNReal.coe_nonneg L)).trans_eq (by ring))))
  have hquad_jensen : ⟪gbar, T gbar⟫_ℝ ≤ ∫ z, κ z * ⟪g z, T (g z)⟫_ℝ := by
    have hnn : 0 ≤ ∫ z, κ z * ⟪g z - gbar, T (g z - gbar)⟫_ℝ := integral_nonneg fun z ↦
      mul_nonneg (hκ_nn z) ((mul_nonneg hc₀.le (sq_nonneg _)).trans
        (by rw [← hT_eq]; exact hA_coerc y (g z - gbar)))
    have hexp : (fun z ↦ κ z * ⟪g z - gbar, T (g z - gbar)⟫_ℝ) =
        fun z ↦ (κ z * ⟪g z, T (g z)⟫_ℝ - 2 * ⟪T gbar, κ z • g z⟫_ℝ) +
          κ z * ⟪gbar, T gbar⟫_ℝ := by
      ext z
      simp only [map_sub, inner_sub_left, inner_sub_right, real_inner_smul_right,
        real_inner_comm (g z) (T gbar), hsym (g z) gbar]
      ring
    have hsub_int : Integrable (fun z ↦ κ z * ⟪g z, T (g z)⟫_ℝ - 2 * ⟪T gbar, κ z • g z⟫_ℝ)
        volume := hint_q.sub (hint_cross.const_mul 2)
    have hbar_int : Integrable (fun z ↦ κ z * ⟪gbar, T gbar⟫_ℝ) volume :=
      φ_ε.integrable_normed.mul_const _
    rw [hexp, integral_add hsub_int hbar_int,
      integral_sub hint_q (hint_cross.const_mul 2), integral_const_mul,
      integral_inner (hint_g y) (T gbar), ← hWε_grad y,
      show gradient W_ε y = gbar from rfl, real_inner_comm gbar (T gbar),
      integral_mul_const, φ_ε.integral_normed, one_mul] at hnn
    linarith
  have hHg_eq : (fun z ↦ κ z * quadHamiltonian f v A y (g z)) =
      fun z ↦ (κ z * f y + ⟪v y, κ z • g z⟫_ℝ) + (1 / 2 : ℝ) * (κ z * ⟪g z, T (g z)⟫_ℝ) := by
    ext z; simp only [quadHamiltonian_apply, hT_eq, real_inner_smul_right]; ring
  have hfv_int : Integrable (fun z ↦ κ z * f y + ⟪v y, κ z • g z⟫_ℝ) volume :=
    (φ_ε.integrable_normed.mul_const _).add hint_v
  have hq2_int : Integrable (fun z ↦ (1 / 2 : ℝ) * (κ z * ⟪g z, T (g z)⟫_ℝ)) volume :=
    hint_q.const_mul _
  have hint_Hg : Integrable (fun z ↦ κ z * quadHamiltonian f v A y (g z)) volume := by
    rw [hHg_eq]; exact hfv_int.add hq2_int
  have hjensen : quadHamiltonian f v A y gbar ≤ ∫ z, κ z * quadHamiltonian f v A y (g z) := by
    rw [hHg_eq, integral_add hfv_int hq2_int,
      integral_add (φ_ε.integrable_normed.mul_const _) hint_v, integral_mul_const,
      φ_ε.integral_normed, one_mul, integral_inner (hint_g y) (v y), ← hWε_grad y,
      integral_const_mul, quadHamiltonian_apply, hT_eq]
    linarith
  have hle_int : ∫ z, κ z * quadHamiltonian f v A y (g z) ≤ μ + C_lip * ε := by
    rw [show μ + C_lip * ε = ∫ z, κ z * (μ + C_lip * ε) by
      rw [integral_mul_const, φ_ε.integral_normed, one_mul]]
    refine integral_mono_ae hint_Hg ((φ_ε.integrable_normed).mul_const _) ?_
    filter_upwards [hae_y] with z hz
    by_cases hκ0 : κ z = 0
    · simp [hκ0]
    · have hz_norm : ‖z‖ ≤ ε := by
        have hball : z ∈ Metric.ball (0 : Euc ι) ε := (φ_ε.support_normed_eq (μ := volume)) ▸ hκ0
        simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hball).le
      have hsub_pt := quadHamiltonian_gradient_le_of_differentiableAt
        hf_lip.continuous hv_lip.continuous hA_lip.continuous hWq_sub hz
      have hdx := quadHamiltonian_sub_le hf_lip hv_lip hA_lip (y - z) y (g z)
      rw [sub_sub_cancel] at hdx
      have hp : ‖g z‖ ≤ L := hgrad_norm (y - z)
      have := sq_le_sq' (by linarith [norm_nonneg (g z)]) hp
      have hC_le : (C_f : ℝ) + (C_v : ℝ) * ‖g z‖ + (1 / 2 : ℝ) * (C_A : ℝ) * ‖g z‖ ^ 2 ≤ C_lip := by
        dsimp only [C_lip]; nlinarith [NNReal.coe_nonneg C_v, NNReal.coe_nonneg C_A]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hdx.trans (mul_le_mul hC_le hz_norm (norm_nonneg _) hClip0)]) (hκ_nn z)
  have : C_lip * ε ≤ η := by
    dsimp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- **Viscosity inf-sup variational formula** (`\label{prop:var-mu}`,
`\label{eq:lambda-var-inf-sup}`): without assuming existence of a classical `C¹` eigenfunction,
for the unique ergodic viscosity eigenvalue `μ` of `ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ`,
`μ` equals the inf-sup of `tiltedHJBOperator` over both `PerC1 ι` (in `ℝ`) and over all
non-periodic bounded `C¹` test functions `BoundedC1 ι` (in `EReal`, and in `ℝ` over functions
with bounded-above HJB image). -/
theorem sInf_sSup_tiltedHJBOperator_eq_of_viscosity
    {γ₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ)
    (hv_c2 : ContDiff ℝ 2 v) (hv_per : IsUnitPeriodic v)
    (hA_c1 : ContDiff ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)))
    (hA_per : IsUnitPeriodic A) (hA_symm : ∀ y, (A y).IsSymm)
    (hA_coerc : ∃ c₀ > 0, ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ)
    (q μ : ℝ) {W_q : EuclideanSpace ℝ ι → ℝ} (hWq_per : IsUnitPeriodic W_q)
    (hWq_sol : Viscosity.IsFirstOrderViscositySolutionOn Set.univ
      (ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ) W_q) :
    sInf ((fun W ↦ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) '' PerC1 ι) = μ ∧
    (⨅ W ∈ BoundedC1 ι, ⨆ y, (tiltedHJBOperator γ₀ ρ₀ ρ v A q W y : EReal)) = (μ : EReal) ∧
    sInf ((fun W ↦ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) ''
      {W ∈ BoundedC1 ι | BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))}) = μ := by
  obtain ⟨c₀, hc₀, hcoerc⟩ := hA_coerc
  obtain ⟨heq_pot, hf_c1, hf_per, ⟨C_f, hf_lip⟩, ⟨C_v, hv_lip⟩, ⟨C_A, hA_lip⟩⟩ :=
    statTiltedPotential_quad_regularity hρ₀ hρ_c2 hρ_pos hρ_per hv_c2 hv_per hA_c1 hA_per q
  set f_q : Euc ι → ℝ := fun y ↦ statZeroOrderPotential γ₀ ρ₀ ρ y + q * entropyProdRate ρ v A y
  set op := tiltedHJBOperator γ₀ ρ₀ ρ v A q
  have hop_eq : ∀ W y, op W y = quadHamiltonian f_q v A y (gradient W y) :=
    fun W y ↦ by dsimp only [op]; rw [tiltedHJBOperator_apply, heq_pot]
  rw [show ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ = ergF f_q v A μ from funext fun ⟨y, s, p⟩ ↦ by
    rw [ergodicTiltedHJBF_apply, heq_pot]] at hWq_sol
  obtain ⟨hWq_sub, hWq_sup⟩ := isFirstOrderViscositySolutionOn_iff.mp hWq_sol
  obtain ⟨C_q, _, hCq⟩ :=
    isUnitPeriodic_bounded_abs (continuousOn_univ.mp hWq_sub.continuousOn) hWq_per
  obtain ⟨M_f, _, hMf⟩ := isUnitPeriodic_bounded_abs hf_c1.continuous hf_per
  obtain ⟨M_v, _, hMv⟩ := isUnitPeriodic_bounded_norm hv_lip.continuous hv_per
  have hWq_lip :=
    lipschitzWith_of_viscosity_subsolution_coercive hc₀ hMf hMv hcoerc ⟨C_q, hCq⟩ hWq_sub
  have hlo : ∀ W ∈ BoundedC1 ι, ∀ S : ℝ, (∀ y, op W y ≤ S) → μ ≤ S := fun W hW S hS ↦
    mu_le_of_boundedC1_bound hc₀ hf_c1.continuous hf_per hv_lip.continuous hv_per
      hA_c1.continuous hA_per hcoerc hWq_per hWq_sup hW (fun y ↦ by rw [← hop_eq]; exact hS y)
  have hhi : ∀ η : ℝ, 0 < η → ∃ W ∈ PerC1 ι, ∀ y, op W y ≤ μ + η := fun η hη ↦ by
    obtain ⟨W, hW_mem, hW_le⟩ := exists_perC1_quadHamiltonian_le hc₀
      hf_lip hv_lip hA_lip hA_symm hcoerc hWq_per hWq_lip hWq_sub hη
    exact ⟨W, hW_mem, fun y ↦ by rw [hop_eq]; exact hW_le y⟩
  have hPer_sub : PerC1 ι ⊆ {W ∈ BoundedC1 ι | BddAbove (Set.range (op W))} := fun W hW ↦ by
    obtain ⟨hW_c1, hW_per⟩ := mem_PerC1_iff.mp hW
    obtain ⟨C, _, hC⟩ := isUnitPeriodic_bounded_abs hW_c1.continuous hW_per
    refine ⟨mem_BoundedC1_iff.mpr ⟨hW_c1, C, hC⟩, ?_⟩
    have hgrad_per : IsUnitPeriodic (gradient W) := isUnitPeriodic_iff.mpr fun y i ↦ by
      rw [gradient, gradient, ← fderiv_comp_add_right (𝕜 := ℝ) (e₁ i) (f := W) (x := y),
        show (fun z ↦ W (z + e₁ i)) = W from funext fun z ↦ isUnitPeriodic_iff.mp hW_per z i]
    have hcont : Continuous (op W) := by
      rw [show op W = fun y ↦ f_q y + ⟪v y, gradient W y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪gradient W y, toCLM (A y) (gradient W y)⟫_ℝ from
        funext fun y ↦ by rw [hop_eq, quadHamiltonian_apply, toCLM, Matrix.toEuclideanCLM_apply]]
      have hgw := hW_c1.continuous_gradient one_ne_zero
      exact (hf_c1.continuous.add (hv_lip.continuous.inner hgw)).add
        (continuous_const.mul (hgw.inner (hA_c1.continuous.clm_apply hgw)))
    exact (periodic_exists_isMaxOn_isMinOn hcont (isUnitPeriodic_iff.mpr fun y i ↦ by
      simp only [hop_eq, quadHamiltonian_apply, isUnitPeriodic_iff.mp hf_per y i,
        isUnitPeriodic_iff.mp hv_per y i, isUnitPeriodic_iff.mp hA_per y i,
        isUnitPeriodic_iff.mp hgrad_per y i])).2.2.1
  have hPer_ne : (PerC1 ι).Nonempty :=
    ⟨fun _ ↦ 0, mem_PerC1_iff.mpr ⟨contDiff_const, isUnitPeriodic_iff.mpr fun _ _ ↦ rfl⟩⟩
  have hreal_eq : ∀ S : Set (Euc ι → ℝ), PerC1 ι ⊆ S →
      S ⊆ {W ∈ BoundedC1 ι | BddAbove (Set.range (op W))} →
      sInf ((fun W ↦ sSup (Set.range (op W))) '' S) = μ := fun S hS1 hS2 ↦ by
    have hbd : ∀ r ∈ (fun W ↦ sSup (Set.range (op W))) '' S, μ ≤ r := by
      rintro _ ⟨W, hW, rfl⟩; exact hlo W (hS2 hW).1 _ fun y ↦ le_csSup (hS2 hW).2 ⟨y, rfl⟩
    refine le_antisymm ?_ (le_csInf ((hPer_ne.mono hS1).image _) hbd)
    by_contra hgt; push Not at hgt
    let η : ℝ := (sInf ((fun W ↦ sSup (Set.range (op W))) '' S) - μ) / 2
    obtain ⟨W, hW_per, hW_le⟩ := hhi η (by dsimp only [η]; linarith)
    have hsup_le : sSup (Set.range (op W)) ≤ μ + η :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hW_le y)
    have := csInf_le ⟨μ, hbd⟩ ⟨W, hS1 hW_per, rfl⟩
    dsimp only [η] at hsup_le; linarith
  refine ⟨hreal_eq (PerC1 ι) Subset.rfl hPer_sub, ?_, hreal_eq _ hPer_sub Subset.rfl⟩
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_) (le_iInf₂ fun W hW ↦ ?_)
  · obtain ⟨W, hW_per, hW_le⟩ := hhi (r - μ) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr))
    exact (iInf₂_le W (hPer_sub hW_per).1).trans
      (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (by linarith [hW_le y]))
  · cases hS : (⨆ y, (op W y : EReal)) using EReal.rec with
    | bot =>
      exact absurd (hS ▸ le_iSup (fun y ↦ (op W y : EReal)) 0) (not_le.mpr (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe S =>
      exact EReal.coe_le_coe_iff.mpr
        (hlo W hW S fun y ↦ EReal.coe_le_coe_iff.mp (hS ▸ le_iSup (fun y ↦ (op W y : EReal)) y))

end VariationalFormula

/-! ### Non-vacuous periodic irreversible witness on `EuclideanSpace ℝ (Fin 2)` -/

section IrreversibleWitness

/-- **Non-vacuous periodic irreversible witness for Proposition 5**: on
`EuclideanSpace ℝ (Fin 2)` with `ρ(y) = 2 + cos(2π y₀)`, `v = 0`, `A = I`, `γ₀ = ρ₀ = 1`,
the system satisfies every standing assumption of `existsUnique_discounted_tiltedHJB_viscosity`,
`exists_ergodic_tiltedHJB_viscosity_and_vanishing_discount`, and
`sInf_sSup_tiltedHJBOperator_eq_of_viscosity`, is genuinely non-constant and irreversible
(`A(y*) g(y*) ≠ 0` and `e(y*) ≠ 0` at `y* = (1/4, 0)`), and instantiates all three theorems for
every tilting parameter `q : ℝ`. -/
theorem periodicIrreversibleWitness_prop5 (q : ℝ) :
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 2 + Real.cos (2 * Real.pi * y 0)
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let yStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ)
    (A yStar).toEuclideanLin (logDensityGrad ρ yStar) ≠ 0 ∧
    entropyProdRate ρ v A yStar ≠ 0 ∧
    (∃ (L : ℝ≥0) (M : ℝ), 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∃! W : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsUnitPeriodic W ∧
      Viscosity.IsFirstOrderViscositySolutionOn Set.univ (discountedTiltedHJBF 1 1 ρ v A q δ) W ∧
      LipschitzWith L W ∧ ∀ y, |δ * W y| ≤ M) ∧
    (∃ (μ : ℝ) (W_q : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ≥0),
      IsUnitPeriodic W_q ∧ LipschitzWith L W_q ∧
      Viscosity.IsFirstOrderViscositySolutionOn Set.univ (ergodicTiltedHJBF 1 1 ρ v A q μ) W_q ∧
      sInf ((fun W ↦ sSup (Set.range (tiltedHJBOperator 1 1 ρ v A q W))) ''
        PerC1 (Fin 2)) = μ ∧
      (⨅ W ∈ BoundedC1 (Fin 2), ⨆ y, (tiltedHJBOperator 1 1 ρ v A q W y : EReal)) = (μ : EReal) ∧
      ∀ (W_δ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ δ : ℝ, 0 < δ → IsUnitPeriodic (W_δ δ) ∧
          Viscosity.IsFirstOrderViscositySolutionOn Set.univ
            (discountedTiltedHJBF 1 1 ρ v A q δ) (W_δ δ)) →
        ∀ y, Tendsto (fun δ : ℝ ↦ -(δ * W_δ δ y)) (𝓝[>] 0) (𝓝 μ)) := by
  intro ρ v A yStar
  have hρ_c2 : ContDiff ℝ 2 ρ := contDiff_const.add (Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) (0 : Fin 2)).contDiff))
  have hρ_pos : ∀ y, 0 < ρ y := fun y ↦ by linarith [Real.neg_one_le_cos (2 * Real.pi * y 0)]
  have hρ_per : IsUnitPeriodic ρ := isUnitPeriodic_iff.mpr fun y i ↦ by
    dsimp only [ρ]
    by_cases hi : i = 0
    · subst hi; rw [show 2 * Real.pi * (y + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 =
        2 * Real.pi * y 0 + 2 * Real.pi by simp; ring, Real.cos_add_two_pi]
    · have hi1 : i = 1 := by omega
      subst hi1; rw [show (y + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = y 0 by simp]
  have hv_per : IsUnitPeriodic v := isUnitPeriodic_iff.mpr fun _ _ ↦ rfl
  have hA_per : IsUnitPeriodic A := isUnitPeriodic_iff.mpr fun _ _ ↦ rfl
  have hA_coerc : ∃ c₀ > 0, ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ :=
    ⟨1, zero_lt_one, fun _ p ↦ by simp [A]⟩
  have hyStar0 : yStar 0 = 1 / 4 := by simp [yStar]
  have hρ_yStar : ρ yStar = 2 := by
    simp only [ρ, hyStar0, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, add_zero]
  have hg_yStar : logDensityGrad ρ yStar = (-Real.pi) • EuclideanSpace.single (0 : Fin 2) 1 := by
    have hfd_ρ : HasFDerivAt ρ
        ((-2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) yStar := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := yStar)).const_mul
        (2 * Real.pi)
      refine (((Real.hasDerivAt_cos (2 * Real.pi * yStar 0)).comp_hasFDerivAt yStar h1).const_add
        2).congr_fderiv ?_
      ext u; simp only [smul_apply, smul_eq_mul, hyStar0,
        show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    have hfd_log : HasFDerivAt (fun z ↦ Real.log (ρ z))
        (innerSL ℝ ((-Real.pi) • EuclideanSpace.single (0 : Fin 2) 1)) yStar := by
      refine (hfd_ρ.log (by rw [hρ_yStar]; norm_num)).congr_fderiv ?_
      ext u; simp [hρ_yStar, EuclideanSpace.inner_single_left, EuclideanSpace.proj]; ring
    rw [logDensityGrad_apply, gradient, hfd_log.fderiv, toDual_symm_innerSL]
  have hAg_ne : (A yStar).toEuclideanLin (logDensityGrad ρ yStar) ≠ 0 := by
    rw [hg_yStar]; intro h
    have h0 := congrArg (fun x : Euc (Fin 2) ↦ x 0) h; simp [A] at h0
  have he_ne : entropyProdRate ρ v A yStar ≠ 0 := by
    have hdiv0 : spatialDivergence v yStar = 0 := by
      simp [spatialDivergence_def, v,
        show (fun _ : Euc (Fin 2) ↦ (0 : Euc (Fin 2))) = Function.const _ 0 from rfl]
    rw [entropyProdRate_def, hdiv0, neg_zero, sub_zero, hg_yStar,
      show (1 / 2 : ℝ) * ⟪(-Real.pi) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        (A yStar).toEuclideanLin ((-Real.pi) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫_ℝ =
        (1 / 2 : ℝ) * Real.pi ^ 2 by simp [A, norm_smul, Real.norm_of_nonneg Real.pi_pos.le]]
    exact ne_of_gt (by positivity)
  have hdisc := existsUnique_discounted_tiltedHJB_viscosity (γ₀ := 1) (v := v) zero_lt_one hρ_c2
    hρ_pos hρ_per contDiff_const hv_per contDiff_const hA_per hA_coerc q
  obtain ⟨μ, W_q, L, hWq_per, hWq_lip, hWq_sol, _, _, hvanish⟩ :=
    exists_ergodic_tiltedHJB_viscosity_and_vanishing_discount (γ₀ := 1) (v := v) zero_lt_one hρ_c2
      hρ_pos hρ_per contDiff_const hv_per contDiff_const hA_per hA_coerc q
  obtain ⟨hvar1, hvar2, _⟩ := sInf_sSup_tiltedHJBOperator_eq_of_viscosity (γ₀ := 1) (v := v)
    zero_lt_one hρ_c2 hρ_pos hρ_per contDiff_const hv_per contDiff_const hA_per
    (fun _ ↦ Matrix.isSymm_one) hA_coerc q μ hWq_per hWq_sol
  exact ⟨hAg_ne, he_ne, hdisc, ⟨μ, W_q, L, hWq_per, hWq_lip, hWq_sol, hvar1, hvar2, hvanish⟩⟩

end IrreversibleWitness

end Papers.arxiv_2609_19679
