module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.MainTheorem
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Feature and Product-Truncation Corollaries (`cor:Gaussian` and `rem:generalityLee24`)

Formalization of the Gaussian covariate specialization (`cor:Gaussian`, `main.tex` L885--912) and
the covariate-conditioned product-truncation remark (`rem:generalityLee24`, `main.tex` L913--924)
for *Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`),
proved under standard Lean axioms:

1. **Gaussian covariates (`cor:Gaussian`, `main.tex` L885--912)**:
   - `isSubGaussianFeature_multivariateGaussian_sqrt` and
     `isSubGaussianFeature_multivariateGaussian`: if $\Sigma \succeq 0$ and
     $\|\Sigma\|_{\mathrm{op}} \le \lambda$, then $\mathcal{N}(\mu, \Sigma)$ is
     $\sigma$-sub-Gaussian for $\sigma = \max(1, 2\sqrt{\lambda}) \le 2(1 + \lambda)$.
   - `gaussian_parameter_estimation`: specialization of `main_parameter_estimation` to
     $\mathcal{D} = \mathcal{N}(\mu, \Sigma)$ yielding sample complexity
     $\mathrm{poly}(d, R, k, 1/\zeta, \log(1/\delta))^{\mathrm{poly}}$ in
     $(\lambda, \beta, 1/\rho, 1/\alpha)$ and work at most $10^{15} N^7$.
2. **Product truncation (`rem:generalityLee24`, `main.tex` L913--924)**:
   - `isSubGaussianFeature_cond_multivariateGaussian`: conditioning a multivariate Gaussian on a
     covariate event $S_X^\star$ of mass $\mathcal{N}(S_X^\star; \mu, \Sigma) \ge \alpha_X > 0$
     preserves sub-Gaussianity with parameter $4 (1 + \lambda) \sqrt{\log(2/\alpha_X) / \log 2}$.
   - `productTruncation_parameter_estimation`: parameter estimation under product truncation
     $S_X^\star \times S_Y^\star$ when covariates follow $\mathcal{N}(\mu, \Sigma)$ conditioned on
     $S_X^\star$ and responses are truncated to a union of $k$ intervals $S_Y^\star$.

## Main declarations

- `Papers.«arxiv-2602.12534».isSubGaussianFeature_multivariateGaussian_sqrt`
- `Papers.«arxiv-2602.12534».isSubGaussianFeature_multivariateGaussian`
- `Papers.«arxiv-2602.12534».gaussian_parameter_estimation`
- `Papers.«arxiv-2602.12534».isSubGaussianFeature_cond_multivariateGaussian`
- `Papers.«arxiv-2602.12534».productTruncation_parameter_estimation`

## Source correspondence

- `cor:Gaussian` (`main.tex` L885--912): `isSubGaussianFeature_multivariateGaussian`,
  `gaussian_parameter_estimation`.
- `rem:generalityLee24` (`main.tex` L913--924): `isSubGaussianFeature_cond_multivariateGaussian`,
  `productTruncation_parameter_estimation`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section GaussianFeatures

private lemma memOrliczPsi_two_dirac_zero :
    MemOrliczPsi 2 (id : ℝ → ℝ) (Measure.dirac 0) ∧
      psiOrliczNorm 2 (id : ℝ → ℝ) (Measure.dirac 0) ≤ 1 := by
  refine psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two zero_lt_one
    aestronglyMeasurable_id ?_
  rw [lintegral_dirac]
  simp

private lemma isSubGaussianFeature_multivariateGaussian_core {d : ℕ}
    (μ : Euc d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : ‖S‖ ≤ lam)
    (v : Euc d) (hv : ‖v‖ = 1) :
    MemOrliczPsi 2 (fun x ↦ ⟪x - ∫ x', x' ∂(multivariateGaussian μ S), v⟫_ℝ)
        (multivariateGaussian μ S) ∧
      psiOrliczNorm 2 (fun x ↦ ⟪x - ∫ x', x' ∂(multivariateGaussian μ S), v⟫_ℝ)
        (multivariateGaussian μ S) ≤ max 1 (2 * Real.sqrt lam) := by
  let D : Measure (Euc d) := multivariateGaussian μ S
  rw [integral_id_multivariateGaussian]
  let L : StrongDual ℝ (Euc d) := innerSL ℝ v
  have hint_id : Integrable id D := (IsGaussian.memLp_two_id (μ := D)).integrable one_le_two
  have hmean_L : D[L] = ⟪v, μ⟫_ℝ := by
    rw [L.integral_comp_id_comm hint_id, integral_id_multivariateGaussian]
    rfl
  have hvar_L : Var[L; D] = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫_ℝ := by
    have hfun : (L : Euc d → ℝ) = fun x ↦ ⟪v, x⟫_ℝ := funext fun _ ↦ rfl
    rw [hfun, ← covarianceBilin_self IsGaussian.memLp_two_id v,
      covarianceBilin_multivariateGaussian hS v v, ← Matrix.inner_toEuclideanCLM S v v]
  have hvar_le : Var[L; D] ≤ lam := by
    rw [hvar_L]
    calc ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫_ℝ
        ≤ |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫_ℝ| := le_abs_self _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖S‖ := by rw [hv, Matrix.l2_opNorm_toEuclideanCLM, mul_one, one_mul]
      _ ≤ lam := hlam
  set v0 : ℝ≥0 := (Var[L; D]).toNNReal
  have hv0_eq : (v0 : ℝ) = Var[L; D] := Real.coe_toNNReal _ (variance_nonneg _ _)
  have hv0_le : (v0 : ℝ) ≤ lam := hv0_eq.symm ▸ hvar_le
  have hmap_L : D.map L = gaussianReal ⟪v, μ⟫_ℝ v0 := by
    have hG := IsGaussian.map_eq_gaussianReal (μ := D) L
    rwa [hmean_L] at hG
  have hcomp_eq : (fun x : Euc d ↦ ⟪x - μ, v⟫_ℝ) = (fun r : ℝ ↦ r + (-⟪v, μ⟫_ℝ)) ∘ L := by
    ext x
    change ⟪x - μ, v⟫_ℝ = ⟪v, x⟫_ℝ + (-⟪v, μ⟫_ℝ)
    rw [real_inner_comm, inner_sub_right, sub_eq_add_neg]
  have hm_sub : Measurable (fun x : Euc d ↦ ⟪x - μ, v⟫_ℝ) :=
    ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have hmap_sub : D.map (fun x : Euc d ↦ ⟪x - μ, v⟫_ℝ) = gaussianReal 0 v0 := by
    have hm_add : Measurable (fun r : ℝ ↦ r + (-⟪v, μ⟫_ℝ)) :=
      ((continuous_id : Continuous (fun r : ℝ ↦ r)).add continuous_const).measurable
    rw [hcomp_eq, ← Measure.map_map hm_add L.continuous.measurable,
      hmap_L, gaussianReal_map_add_const, add_neg_cancel]
  have hlaw_sub : HasLaw (fun x : Euc d ↦ ⟪x - μ, v⟫_ℝ) (gaussianReal 0 v0) D :=
    ⟨hm_sub.aemeasurable, hmap_sub⟩
  obtain ⟨hm_tr, hn_tr⟩ := psiOrliczNorm_comp_eq_of_hasLaw hlaw_sub 2 (g := id) measurable_id
  rcases eq_or_ne v0 0 with hv0_zero | hv0_pos
  · rw [hv0_zero, gaussianReal_zero_var] at hm_tr hn_tr
    obtain ⟨hm0, hn0⟩ := memOrliczPsi_two_dirac_zero
    exact ⟨hm_tr.mpr hm0, hn_tr.le.trans (hn0.trans (le_max_left _ _))⟩
  · have hv0_r_pos : (0 : ℝ) < (v0 : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0_pos)
    set s : ℝ := Real.sqrt (v0 : ℝ)
    have hmap_scale : (gaussianReal 0 1).map (fun z : ℝ ↦ s * z) = gaussianReal 0 v0 := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp [s, Real.sq_sqrt hv0_r_pos.le]
    have hlaw_scale : HasLaw (fun z : ℝ ↦ s * z) (gaussianReal 0 v0) (gaussianReal 0 1) :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, hmap_scale⟩
    obtain ⟨hm_sc, hn_sc⟩ := psiOrliczNorm_comp_eq_of_hasLaw hlaw_scale 2 (g := id) measurable_id
    obtain ⟨hm_std, hn_std⟩ := psiOrliczNorm_two_stdGaussian_le
    have hm_mul : MemOrliczPsi 2 (fun z : ℝ ↦ s * z) (gaussianReal 0 1) := by
      simpa [id_eq] using hm_std.const_mul zero_lt_two s
    have hle_mul : psiOrliczNorm 2 (fun z : ℝ ↦ s * z) (gaussianReal 0 1) ≤
        max 1 (2 * Real.sqrt lam) := by
      rw [show (fun z : ℝ ↦ s * z) = fun z ↦ s * id z from rfl, psiOrliczNorm_const_mul zero_lt_two]
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_le : |s| ≤ Real.sqrt lam := by
        rw [abs_of_nonneg hs_nn]
        exact Real.sqrt_le_sqrt hv0_le
      have h83_le : Real.sqrt (8 / 3) ≤ 2 := by
        calc Real.sqrt (8 / 3) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq zero_le_two
      have hprod : |s| * psiOrliczNorm 2 id (gaussianReal 0 1) ≤ 2 * Real.sqrt lam := by
        calc |s| * psiOrliczNorm 2 id (gaussianReal 0 1)
            ≤ Real.sqrt lam * 2 :=
              mul_le_mul hs_le (hn_std.trans h83_le) (psiOrliczNorm_nonneg _ _ _)
                (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt lam := mul_comm _ _
      exact hprod.trans (le_max_right _ _)
    exact ⟨hm_tr.mpr (hm_sc.mp hm_mul), (hn_tr.trans hn_sc.symm).le.trans hle_mul⟩

/-- **Sub-Gaussianity of Multivariate Gaussian Features (`cor:Gaussian`)**:
If $\Sigma \succeq 0$ and $\|\Sigma\|_{\mathrm{op}} \le \lambda$, then $\mathcal{N}(\mu, \Sigma)$
satisfies `IsSubGaussianFeature` with sharp parameter $\sigma = \max(1, 2\sqrt{\lambda})$. -/
theorem isSubGaussianFeature_multivariateGaussian_sqrt {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : ‖S‖ ≤ lam) :
    IsSubGaussianFeature (multivariateGaussian μ S) (max 1 (2 * Real.sqrt lam)) :=
  ⟨le_max_left _ _, (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)).integrable one_le_two,
    fun v hv ↦ isSubGaussianFeature_multivariateGaussian_core μ hS hlam v hv⟩

/-- **Linear-in-$\lambda$ Sub-Gaussianity of Multivariate Gaussian Features (`cor:Gaussian`)**:
If $\Sigma \succeq 0$ and $\|\Sigma\|_{\mathrm{op}} \le \lambda$, then $\mathcal{N}(\mu, \Sigma)$
satisfies `IsSubGaussianFeature` with $\sigma = 2 (1 + \lambda)$. -/
theorem isSubGaussianFeature_multivariateGaussian {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : ‖S‖ ≤ lam) :
    IsSubGaussianFeature (multivariateGaussian μ S) (2 * (1 + lam)) := by
  have hlam0 : 0 ≤ lam := (norm_nonneg S).trans hlam
  have hsqrt_le : Real.sqrt lam ≤ 1 + lam :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h1 : 1 ≤ 2 * (1 + lam) := by linarith
  have h2 : max 1 (2 * Real.sqrt lam) ≤ 2 * (1 + lam) := max_le h1 (by linarith)
  obtain ⟨_, hint, hunit⟩ := isSubGaussianFeature_multivariateGaussian_sqrt μ hS hlam
  exact ⟨h1, hint, fun v hv ↦ ⟨(hunit v hv).1, (hunit v hv).2.trans h2⟩⟩

/-- **Gaussian Features Specialization (`cor:Gaussian`, `main.tex` L885--912)**: When covariates
follow $\mathcal{D} = \mathcal{N}(\mu, \Sigma)$ with $\Sigma \succeq 0$, $\|\mu\|_2 \le \beta$, and
$\|\Sigma\|_{\mathrm{op}} \le \lambda$, Algorithm 1 (`algMain` with $\sigma = 2(1 + \lambda)$)
achieves sample complexity
$\mathrm{poly}(d, R, k, 1/\zeta, \log(1/\delta))^{\mathrm{poly}(\lambda, \beta, 1/\rho, 1/\alpha)}$,
total realized work $\le 10^{15} N^7$, and estimation error $\le \zeta$ with probability at least
$1 - \delta$. -/
theorem gaussian_parameter_estimation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {SStar : Set ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {α β lam R ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hS_int : IsUnionOfIntervals k SStar)
    (hmass : HasSurvivalMass (multivariateGaussian μ S) wStar SStar α)
    (hcons : HasIdentifiableObsSecondMoment (multivariateGaussian μ S) wStar SStar ρ)
    (hβ : ‖μ‖ ≤ β) (hlam : ‖S‖ ≤ lam) (hR : ‖wStar‖ ≤ R)
    (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {xy : Fin (mainSampleSize d k α β R (2 * (1 + lam)) ρ ζ δ) → Ω →
      EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i)
      (truncatedModelMeasure (multivariateGaussian μ S) wStar SStar) P)
    {ξ : Fin (mainSetSampleSize d k α β R (2 * (1 + lam)) ρ ζ δ) → Ω → ℝ}
    (hξ_m : ∀ i, Measurable (ξ i))
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    {u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β R (2 * (1 + lam)) ρ ζ) →
      Ω → Set.Ioo (0 : ℝ) 1}
    (hu_m : ∀ k_run t, Measurable (u k_run t))
    (hu_indep : iIndepFun (fun (p : Fin (mainBoosterReps δ) ×
      Fin (mainHorizon d α β R (2 * (1 + lam)) ρ ζ)) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P)
    (h_indep_xy_ξ : IndepFun (fun ω i ↦ xy i ω) (fun ω i ↦ ξ i ω) P)
    (h_indep_xyξ_u : IndepFun (fun ω ↦ (fun i ↦ xy i ω, fun i ↦ ξ i ω))
      (fun ω (p : Fin (mainBoosterReps δ) ×
        Fin (mainHorizon d α β R (2 * (1 + lam)) ρ ζ)) ↦ u p.1 p.2 ω) P) :
    let σ := 2 * (1 + lam)
    let N := mainSampleSize d k α β R σ ρ ζ δ
    let B := ((d : ℝ) + 1) * (1 + R) * ((k : ℝ) + 1) * (1 / ζ + 1) * (2 + Real.log (1 / δ))
    let P_exp := 6 * 10 ^ 11 * ((σ + β) * (1 / ρ + 1) * (1 / α)) ^ 12
    (N : ℝ) ≤ B ^ P_exp ∧
      1 - δ ≤ P.real {ω |
        ‖algMain α β R σ ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω) (fun k_run t ↦ u k_run t ω) -
          wStar‖ ≤ ζ ∧
        algMainWork α β R σ ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω) (fun k_run t ↦ u k_run t ω) ≤
          10 ^ 15 * (N : ℝ) ^ 7} := by
  have hsg := isSubGaussianFeature_multivariateGaussian μ hS hlam
  have hμ_int : ‖∫ x, x ∂(multivariateGaussian μ S)‖ ≤ β := by
    rw [integral_id_multivariateGaussian]; exact hβ
  exact main_parameter_estimation hk hS_int hmass hsg hcons hμ_int hR hζ hδ0 hδ1
    hxy_m hxy_indep hxy_law hξ_m hξ_indep hξ_law hu_m hu_indep hu_law h_indep_xy_ξ h_indep_xyξ_u

end GaussianFeatures

section ProductTruncationRemark

/-- **Covariate-Conditioned Multivariate Gaussian Sub-Gaussianity (`rem:generalityLee24`)**:
conditioning $\mathcal{N}(\mu, \Sigma)$ ($\Sigma \succeq 0$, $\|\Sigma\|_{\mathrm{op}} \le \lambda$)
on any measurable covariate event $S_X^\star \subseteq \mathbb{R}^d$ of mass at least
$\alpha_X > 0$ yields a probability measure satisfying `IsSubGaussianFeature` with parameter
$4 (1 + \lambda) \sqrt{\log(2 / \alpha_X) / \log 2}$. -/
theorem isSubGaussianFeature_cond_multivariateGaussian {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : ‖S‖ ≤ lam)
    {S_X : Set (EuclideanSpace ℝ (Fin d))} (hSX_m : MeasurableSet S_X) {α_X : ℝ}
    (hαX_pos : 0 < α_X) (hαX_le : α_X ≤ (multivariateGaussian μ S).real S_X) :
    let D_X := (multivariateGaussian μ S)[|S_X]
    let σ_X := 4 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)
    IsProbabilityMeasure D_X ∧ IsSubGaussianFeature D_X σ_X := by
  intro D_X σ_X
  let D0 := multivariateGaussian μ S
  have hD0SX_pos : 0 < D0.real S_X := hαX_pos.trans_le hαX_le
  have hD0SX_ne0 : D0 S_X ≠ 0 := by
    intro h0
    have : D0.real S_X = 0 := by simp [Measure.real, h0]
    linarith
  have hprob : IsProbabilityMeasure D_X := by
    refine ⟨?_⟩
    rw [show D_X = D0[|S_X] from rfl, ProbabilityTheory.cond_apply hSX_m]
    simp [ENNReal.inv_mul_cancel hD0SX_ne0 (measure_ne_top D0 S_X)]
  have hαX_le1 : α_X ≤ 1 := hαX_le.trans measureReal_le_one
  have hlog_ge1 : 1 ≤ Real.log (2 / α_X) / Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine (one_le_div hlog2_pos).mpr ?_
    exact Real.log_le_log zero_lt_two ((le_div_iff₀ hαX_pos).mpr (by linarith))
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (2 / α_X) / Real.log 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hlog_ge1)
  have hlam0 : 0 ≤ lam := (norm_nonneg S).trans hlam
  have hσ0_sg := isSubGaussianFeature_multivariateGaussian μ hS hlam
  have hσ_ge1 : 1 ≤ σ_X := by
    dsimp [σ_X]
    have : 1 ≤ 4 * (1 + lam) := by linarith
    exact one_le_mul_of_one_le_of_one_le this hsqrt_ge1
  have h_unit_cent : ∀ v : Euc d, ‖v‖ = 1 →
      MemOrliczPsi 2 (fun x ↦ ⟪v, x - μ⟫_ℝ) D_X ∧
        psiOrliczNorm 2 (fun x ↦ ⟪v, x - μ⟫_ℝ) D_X ≤
          2 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2) := fun v hv ↦ by
    let σ0 := 2 * (1 + lam)
    have hσ0_pos : 0 < σ0 := by dsimp [σ0]; linarith
    let σ0NN : ℝ≥0 := ⟨σ0, hσ0_pos.le⟩
    have hmeas_v : Measurable (fun x : Euc d ↦ ⟪v, x - μ⟫_ℝ) :=
      (innerSL ℝ v).continuous.measurable.comp (measurable_id.sub measurable_const)
    obtain ⟨hmem_D0, hle_D0⟩ := hσ0_sg.2.2 v hv
    rw [integral_id_multivariateGaussian] at hmem_D0 hle_D0
    have hlint_D0 := (eOrliczPsiNorm_le_coe_iff_lintegral_exp_le_two zero_lt_two
      hmeas_v.aestronglyMeasurable hσ0_pos).mp (show eOrliczPsiNorm 2 (fun x ↦ ⟪v, x - μ⟫_ℝ)
        D0 ≤ (σ0NN : ℝ≥0∞) by
        rw [show (fun x ↦ ⟪v, x - μ⟫_ℝ) = fun x ↦ ⟪x - μ, v⟫_ℝ from funext fun _ ↦
          real_inner_comm _ _, ← ENNReal.ofReal_toReal hmem_D0, ← psiOrliczNorm_def,
          ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hle_D0)
    have hD0SX_eq : (D0 S_X)⁻¹ = ENNReal.ofReal ((D0.real S_X)⁻¹) := by
      rw [Measure.real, ENNReal.ofReal_inv_of_pos (by
        rw [← Measure.real_def]; exact hD0SX_pos), ENNReal.ofReal_toReal (measure_ne_top D0 S_X)]
    have hlint_DX :
        ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪v, x - μ⟫_ℝ| / σ0) ^ (2 : ℝ))) ∂D_X ≤
          ENNReal.ofReal (2 / α_X) := by
      have hcond_eq : D_X = (D0 S_X)⁻¹ • D0.restrict S_X := rfl
      rw [hcond_eq, lintegral_smul_measure, smul_eq_mul, hD0SX_eq]
      have hres : ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪v, x - μ⟫_ℝ| / σ0) ^ (2 : ℝ)))
          ∂(D0.restrict S_X) ≤ 2 := by
        calc ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪v, x - μ⟫_ℝ| / σ0) ^ (2 : ℝ)))
              ∂(D0.restrict S_X)
            ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪v, x - μ⟫_ℝ| / σ0) ^ (2 : ℝ))) ∂D0 :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ ≤ 2 := by simpa only [Real.rpow_two, show (σ0NN : ℝ) = σ0 from rfl] using hlint_D0
      calc ENNReal.ofReal (D0.real S_X)⁻¹ * _
          ≤ ENNReal.ofReal (α_X⁻¹) * 2 :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (inv_anti₀ hαX_pos hαX_le)) hres zero_le zero_le
        _ = ENNReal.ofReal (2 / α_X) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hαX_pos.le), inv_mul_eq_div]
    exact (psiOrliczNorm_le_of_lintegral_exp_le zero_lt_two hσ0_pos
      ((le_div_iff₀ hαX_pos).mpr (by linarith)) hmeas_v.aestronglyMeasurable hlint_DX).imp id
      fun h ↦ h.trans_eq (by rw [← Real.sqrt_eq_rpow])
  have hint_id : Integrable id D_X := by
    have h0 := hσ0_sg.2.1
    rw [show D_X = (D0 S_X)⁻¹ • D0.restrict S_X from rfl]
    exact h0.restrict.smul_measure (ENNReal.inv_ne_top.mpr hD0SX_ne0)
  refine ⟨hprob, hσ_ge1, hint_id, fun v hv ↦ ?_⟩
  obtain ⟨hmem_c, hle_c⟩ := h_unit_cent v hv
  have hmeas_c : AEStronglyMeasurable (fun x : Euc d ↦ ⟪v, x - μ⟫_ℝ) D_X :=
    ((innerSL ℝ v).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  obtain ⟨hmem_cent, hle_cent⟩ :=
    psiOrliczNorm_centered_le (μ := D_X) (by norm_num : (1 : ℝ) ≤ 2) hmeas_c hmem_c
  have hint_DX_comm : ∫ x, ⟪v, x - μ⟫_ℝ ∂D_X = ⟪v, (∫ x, x ∂D_X) - μ⟫_ℝ := by
    have h1 := (innerSL ℝ v).integral_comp_comm
      (Integrable.sub (f := fun x : Euc d ↦ x) hint_id (integrable_const μ))
    have h2 : ∫ x : Euc d, (x - μ) ∂D_X = (∫ x, x ∂D_X) - μ := by
      rw [integral_sub (f := fun x : Euc d ↦ x) hint_id (integrable_const μ),
        integral_const, probReal_univ, one_smul]
    simpa only [Function.comp_def, Pi.sub_apply, innerSL_apply_apply, h2] using h1
  have hfun_eq : (fun x : Euc d ↦ ⟪x - ∫ x', x' ∂D_X, v⟫_ℝ) =
      fun x ↦ ⟪v, x - μ⟫_ℝ - ∫ x', ⟪v, x' - μ⟫_ℝ ∂D_X := by
    ext x
    rw [hint_DX_comm, real_inner_comm, ← inner_sub_right]
    congr 1
    abel
  rw [hfun_eq]
  refine ⟨hmem_cent, hle_cent.trans ?_⟩
  calc 2 * psiOrliczNorm 2 (fun x ↦ ⟪v, x - μ⟫_ℝ) D_X
      ≤ 2 * (2 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hle_c zero_le_two
    _ = σ_X := by dsimp [σ_X]; ring

/-- **Product Truncation Specialization (`rem:generalityLee24`, `main.tex` L913--924)**:
Under joint product truncation $S_X^\star \times S_Y^\star$ with Gaussian prior
$\mathcal{N}(\mu, \Sigma)$ ($\Sigma \succeq 0$, $\|\Sigma\|_{\mathrm{op}} \le \lambda$) conditioned
on $S_X^\star$ ($\mathcal{N}(S_X^\star; \mu, \Sigma) \ge \alpha_X > 0$), setting
$\mathcal{D}_X = \mathcal{N}(\mu, \Sigma)[\cdot \mid S_X^\star]$ and $S^\star = S_Y^\star$
reduces to `main_parameter_estimation` with $\sigma_X = 4(1 + \lambda)\sqrt{\log(2/\alpha_X)/
\log 2}$. -/
theorem productTruncation_parameter_estimation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {S_X : Set (EuclideanSpace ℝ (Fin d))} (hSX_m : MeasurableSet S_X) {S_Y : Set ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {α_X α β_X lam R ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hSY_int : IsUnionOfIntervals k S_Y)
    (hlam : ‖S‖ ≤ lam) (hαX_pos : 0 < α_X)
    (hαX_le : α_X ≤ (multivariateGaussian μ S).real S_X)
    (hmass : HasSurvivalMass ((multivariateGaussian μ S)[|S_X]) wStar S_Y α)
    (hcons : HasIdentifiableObsSecondMoment ((multivariateGaussian μ S)[|S_X]) wStar S_Y ρ)
    (hβX : ‖∫ x, x ∂((multivariateGaussian μ S)[|S_X])‖ ≤ β_X) (hR : ‖wStar‖ ≤ R)
    (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {xy : Fin (mainSampleSize d k α β_X R
        (4 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)) ρ ζ δ) → Ω →
      EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i)
      (truncatedModelMeasure ((multivariateGaussian μ S)[|S_X]) wStar S_Y) P)
    {ξ : Fin (mainSetSampleSize d k α β_X R
        (4 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)) ρ ζ δ) → Ω → ℝ}
    (hξ_m : ∀ i, Measurable (ξ i))
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    {u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β_X R
        (4 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)) ρ ζ) →
      Ω → Set.Ioo (0 : ℝ) 1}
    (hu_m : ∀ k_run t, Measurable (u k_run t))
    (hu_indep : iIndepFun (fun (p : Fin (mainBoosterReps δ) ×
      Fin (mainHorizon d α β_X R
        (4 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)) ρ ζ)) ω ↦
      u p.1 p.2 ω) P)
    (hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P)
    (h_indep_xy_ξ : IndepFun (fun ω i ↦ xy i ω) (fun ω i ↦ ξ i ω) P)
    (h_indep_xyξ_u : IndepFun (fun ω ↦ (fun i ↦ xy i ω, fun i ↦ ξ i ω))
      (fun ω (p : Fin (mainBoosterReps δ) × Fin (mainHorizon d α β_X R
        (4 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)) ρ ζ)) ↦
        u p.1 p.2 ω) P) :
    let σ_X := 4 * (1 + lam) * Real.sqrt (Real.log (2 / α_X) / Real.log 2)
    let N := mainSampleSize d k α β_X R σ_X ρ ζ δ
    let B := ((d : ℝ) + 1) * (1 + R) * ((k : ℝ) + 1) * (1 / ζ + 1) * (2 + Real.log (1 / δ))
    let P_exp := 6 * 10 ^ 11 * ((σ_X + β_X) * (1 / ρ + 1) * (1 / α)) ^ 12
    (N : ℝ) ≤ B ^ P_exp ∧
      1 - δ ≤ P.real {ω |
        ‖algMain α β_X R σ_X ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω)
          (fun k_run t ↦ u k_run t ω) - wStar‖ ≤ ζ ∧
        algMainWork α β_X R σ_X ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω)
          (fun k_run t ↦ u k_run t ω) ≤ 10 ^ 15 * (N : ℝ) ^ 7} := by
  obtain ⟨hprob, hsg⟩ :=
    isSubGaussianFeature_cond_multivariateGaussian μ hS hlam hSX_m hαX_pos hαX_le
  exact main_parameter_estimation hk hSY_int hmass hsg hcons hβX hR hζ hδ0 hδ1
    hxy_m hxy_indep hxy_law hξ_m hξ_indep hξ_law hu_m hu_indep hu_law h_indep_xy_ξ h_indep_xyξ_u

end ProductTruncationRemark

end Papers.arxiv_2602_12534

end
