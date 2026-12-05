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

public import PaperLib.NumericalAnalysis.BoundaryElement.BoundarySobolev
public import Papers.arxiv_2609_31555.Defs

/-!
# Stability, Continuity, and Coercivity of the Corrected Calderón Form

Formalization of the stability, continuity, coercivity, and penalty-variant analysis for Erik
Burman, Peter Hansbo, and Mats G. Larson, *Boundary Value Correction for the Boundary Element
Method* (`arXiv:2609.31555`):

1. **Weighted $L^2(\Gamma_h)$ and mixed penalty bounds** (Section 4.2, Appendix A.2):
   `inner_weightMulLp_right`, `weightedL2Norm_mul_le`, `abs_inner_weightMulLp_le`, and
   `abs_weighted_mixed_pairing_le`.
2. **Continuity of $\mathcal{A}_h$** (Appendix A.2): `correctedCalderonForm_continuous`.
3. **Diagonal energy identities, hypersingular constant-mode stabilization, and coercivity**
   (Section 4.2, Appendix A.2): `dirichletPenaltyForm_self`, `correctedCalderonForm_self_ge`,
   `hypersingular_add_l2_coercive`, and `correctedCalderonForm_coercive`.
4. **Shifted boundary identity, alternative penalty variant, and half-penalty diagnostic**
   (Section 6.7, Appendix A.4): `shifted_boundary_identity`,
   `altCorrectedCalderonForm_sub_correctedCalderonForm`, `altDirichletLoad_sub_dirichletLoad`,
   `exactResidualTwo_sub_exactResidualOne`, `altCorrectedCalderonForm_self`,
   `altCorrectedCalderonForm_continuous`, `altCorrectedCalderonForm_coercive`,
   `abs_exactResidual_diff_le`, `halfPenaltyForm_residual_eq`, and
   `abs_halfPenaltyForm_residual_le`.

## Main declarations

* Weighted $L^2$ and mixed bounds: `inner_weightMulLp_right`, `weightedL2Norm_mul_le`,
  `abs_inner_weightMulLp_le`, `abs_weighted_mixed_pairing_le`
* Continuity & coercivity of $\mathcal{A}_h$: `correctedCalderonForm_continuous`,
  `dirichletPenaltyForm_self`, `correctedCalderonForm_self_ge`, `hypersingularCoercivityConst`,
  `hypersingular_add_l2_coercive`, `correctedCoercivityConst`, `correctedCalderonForm_coercive`
* Shifted boundary & penalty variants: `shifted_boundary_identity`,
  `altCorrectedCalderonForm_sub_correctedCalderonForm`, `altDirichletLoad_sub_dirichletLoad`,
  `exactResidualTwo_sub_exactResidualOne`, `altCorrectedCalderonForm_self`,
  `altCorrectedCalderonForm_continuous`, `altCorrectedCoercivityConst`,
  `altCorrectedCalderonForm_coercive`, `abs_exactResidual_diff_le`,
  `halfPenaltyForm_residual_eq`, `abs_halfPenaltyForm_residual_le`

## Source correspondence

* `analysis_v5.tex` (,
  –)
* `technical_results_v5.tex`
* `numerical_experiments_v7.tex`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2609_31555

/-! ### 1. Weighted $L^2(\Gamma_h)$ and Mixed Penalty Bounds -/

section WeightedL2Bounds

variable {Γh : Type*} [MeasurableSpace Γh] {μΓh : Measure Γh}
  {Hhalf : Type*} [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]
  {ρ : Γh → ℝ} {δ : ℝ}

private lemma integrable_sq_of_lp (f : Lp ℝ 2 μΓh) : Integrable (fun x ↦ (f x) ^ 2) μΓh :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private lemma norm_lp_sq_eq_integral (f : Lp ℝ 2 μΓh) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μΓh := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private lemma integrable_weight_mul_sq (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (f : Lp ℝ 2 μΓh) :
    Integrable (fun x ↦ ρ x * (f x) ^ 2) μΓh := by
  refine ((integrable_sq_of_lp f).const_mul (max δ 0)).mono'
    (hρ_meas.mul ((Lp.aestronglyMeasurable f).pow 2)) ?_
  filter_upwards [hρ_nonneg, hρ_le] with x h0 hle
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left δ 0)) (sq_nonneg _)

private lemma memLp_sqrt_weight_mul (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (f : Lp ℝ 2 μΓh) :
    MemLp (fun x ↦ Real.sqrt (ρ x) * f x) 2 μΓh := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (ρ x) * f x) μΓh :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      hρ_meas.aemeasurable).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (integrable_weight_mul_sq hρ_meas hρ_nonneg hρ_le f).congr ?_
  filter_upwards [hρ_nonneg] with x h0; rw [mul_pow, Real.sq_sqrt h0]

private noncomputable def sqrtWeightMulLp (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (f : Lp ℝ 2 μΓh) : Lp ℝ 2 μΓh :=
  (memLp_sqrt_weight_mul hρ_meas hρ_nonneg hρ_le f).toLp (fun x ↦ Real.sqrt (ρ x) * f x)

private lemma inner_sqrtWeightMulLp (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ) (f g : Lp ℝ 2 μΓh) :
    ⟪sqrtWeightMulLp hρ_meas hρ_nonneg hρ_le f,
      sqrtWeightMulLp hρ_meas hρ_nonneg hρ_le g⟫_ℝ = ⟪weightMulLp hρ_meas hρ_bdd f, g⟫_ℝ := by
  dsimp [sqrtWeightMulLp]
  rw [L2.inner_def, inner_weightMulLp_left]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_sqrt_weight_mul hρ_meas hρ_nonneg hρ_le f).coeFn_toLp,
    (memLp_sqrt_weight_mul hρ_meas hρ_nonneg hρ_le g).coeFn_toLp, hρ_nonneg] with x hf hg h0
  rw [hf, hg]; simp only [RCLike.inner_apply, conj_trivial]
  calc Real.sqrt (ρ x) * g x * (Real.sqrt (ρ x) * f x)
    _ = (Real.sqrt (ρ x) * Real.sqrt (ρ x)) * f x * g x := by ring
    _ = ρ x * f x * g x := by rw [Real.mul_self_sqrt h0]

private lemma norm_sqrtWeightMulLp_eq (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ) (f : Lp ℝ 2 μΓh) :
    ‖sqrtWeightMulLp hρ_meas hρ_nonneg hρ_le f‖ = weightedL2Norm μΓh ρ f := by
  have hsq : ‖sqrtWeightMulLp hρ_meas hρ_nonneg hρ_le f‖ ^ 2 = weightedL2Norm μΓh ρ f ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sqrtWeightMulLp hρ_meas hρ_nonneg hρ_le hρ_bdd f f,
      inner_weightMulLp_left, weightedL2Norm_sq_eq hρ_nonneg f]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  nlinarith [norm_nonneg (sqrtWeightMulLp hρ_meas hρ_nonneg hρ_le f),
    weightedL2Norm_nonneg μΓh ρ f]

/-- Symmetry of `weightMulLp` in the $L^2(\Gamma_h)$ inner product. -/
theorem inner_weightMulLp_right (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ) (f g : Lp ℝ 2 μΓh) :
    ⟪f, weightMulLp hρ_meas hρ_bdd g⟫_ℝ = ⟪weightMulLp hρ_meas hρ_bdd f, g⟫_ℝ := by
  rw [real_inner_comm, inner_weightMulLp_left, inner_weightMulLp_left]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Weighted $L^2(\Gamma_h)$ norm and operator bounds when $0 \le \rho(x) \le \delta$ a.e. -/
theorem weightedL2Norm_mul_le (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ) (hδ : 0 ≤ δ) (f : Lp ℝ 2 μΓh) :
    weightedL2Norm μΓh ρ f ≤ Real.sqrt δ * ‖f‖ ∧
      ‖weightMulLp hρ_meas hρ_bdd f‖ ≤ Real.sqrt δ * weightedL2Norm μΓh ρ f := by
  have hint_w := integrable_weight_mul_sq hρ_meas hρ_nonneg hρ_le f
  constructor
  · have hsq : weightedL2Norm μΓh ρ f ^ 2 ≤ (Real.sqrt δ * ‖f‖) ^ 2 := by
      rw [weightedL2Norm_sq_eq hρ_nonneg f, mul_pow, Real.sq_sqrt hδ, norm_lp_sq_eq_integral f,
        ← integral_const_mul]
      refine integral_mono_ae hint_w ((integrable_sq_of_lp f).const_mul δ) ?_
      filter_upwards [hρ_le] with x hx; exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    nlinarith [weightedL2Norm_nonneg μΓh ρ f, mul_nonneg (Real.sqrt_nonneg δ) (norm_nonneg f)]
  · have hsq : ‖weightMulLp hρ_meas hρ_bdd f‖ ^ 2 ≤
        (Real.sqrt δ * weightedL2Norm μΓh ρ f) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_weightMulLp_left, mul_pow, Real.sq_sqrt hδ,
        weightedL2Norm_sq_eq hρ_nonneg f, ← integral_const_mul]
      have hpw : ∀ᵐ x ∂μΓh,
          ρ x * f x * (weightMulLp hρ_meas hρ_bdd f x) ≤ δ * (ρ x * (f x) ^ 2) := by
        filter_upwards [coeFn_weightMulLp hρ_meas hρ_bdd f, hρ_nonneg, hρ_le] with x hx h0 hle
        rw [hx]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle h0) (sq_nonneg (f x))
        linarith [show ρ x * f x * (ρ x * f x) = ρ x * ρ x * (f x) ^ 2 by ring,
          show δ * (ρ x * (f x) ^ 2) = δ * ρ x * (f x) ^ 2 by ring]
      refine integral_mono_ae ((hint_w.const_mul δ).mono'
        ((hρ_meas.mul (Lp.aestronglyMeasurable f)).mul (Lp.aestronglyMeasurable _)) ?_)
        (hint_w.const_mul δ) hpw
      filter_upwards [coeFn_weightMulLp hρ_meas hρ_bdd f, hρ_nonneg, hpw] with x hx h0 hle
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hx]; nlinarith [sq_nonneg (f x)])]; exact hle
    nlinarith [norm_nonneg (weightMulLp hρ_meas hρ_bdd f),
      mul_nonneg (Real.sqrt_nonneg δ) (weightedL2Norm_nonneg μΓh ρ f)]

/-- Weighted Cauchy--Schwarz inequality
$|\langle \rho\lambda, \mu \rangle_{\Gamma_h}| \le
\|\rho^{1/2}\lambda\|_{\Gamma_h} \|\rho^{1/2}\mu\|_{\Gamma_h}$. -/
theorem abs_inner_weightMulLp_le (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ) (lam mu : Lp ℝ 2 μΓh) :
    |⟪weightMulLp hρ_meas hρ_bdd lam, mu⟫_ℝ| ≤
      weightedL2Norm μΓh ρ lam * weightedL2Norm μΓh ρ mu := by
  rw [← inner_sqrtWeightMulLp hρ_meas hρ_nonneg hρ_le hρ_bdd lam mu,
    ← norm_sqrtWeightMulLp_eq hρ_meas hρ_nonneg hρ_le hρ_bdd lam,
    ← norm_sqrtWeightMulLp_eq hρ_meas hρ_nonneg hρ_le hρ_bdd mu]
  exact abs_real_inner_le_norm _ _

/-- Mixed penalty Cauchy--Schwarz bound:
$|\langle \gamma\rho\lambda, v \rangle_{\Gamma_h}| \le
\sqrt{\gamma\delta}\,\|\rho^{1/2}\lambda\|_{\Gamma_h}\,\|\gamma^{1/2}v\|_{\Gamma_h}$. -/
theorem abs_weighted_mixed_pairing_le (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh) {γ : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (lam : Lp ℝ 2 μΓh) (v : Hhalf) :
    |γ * ⟪weightMulLp hρ_meas hρ_bdd lam, ιHalf v⟫_ℝ| ≤
      Real.sqrt (γ * δ) * weightedL2Norm μΓh ρ lam * (Real.sqrt γ * ‖ιHalf v‖) := by
  rw [abs_mul, abs_of_nonneg hγ, Real.sqrt_mul hγ δ]
  have h1 := abs_inner_weightMulLp_le hρ_meas hρ_nonneg hρ_le hρ_bdd lam (ιHalf v)
  have h2 := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ (ιHalf v)).1
  calc γ * |⟪weightMulLp hρ_meas hρ_bdd lam, ιHalf v⟫_ℝ|
    _ ≤ γ * (weightedL2Norm μΓh ρ lam * (Real.sqrt δ * ‖ιHalf v‖)) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 (weightedL2Norm_nonneg μΓh ρ lam))) hγ
    _ = (Real.sqrt γ * Real.sqrt γ) *
          (weightedL2Norm μΓh ρ lam * (Real.sqrt δ * ‖ιHalf v‖)) := by rw [Real.mul_self_sqrt hγ]
    _ = Real.sqrt γ * Real.sqrt δ * weightedL2Norm μΓh ρ lam * (Real.sqrt γ * ‖ιHalf v‖) := by ring

end WeightedL2Bounds

/-! ### 2. Continuity, Coercivity, and Variant Stability -/

section StabilityAnalysis

variable {Γh : Type*} [MeasurableSpace Γh] {μΓh : Measure Γh}
  {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedSpace ℝ HminusHalf]
  [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]
  (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
  (V : HminusHalf →L[ℝ] Hhalf)
  (K : Hhalf →L[ℝ] Hhalf)
  (K' : HminusHalf →L[ℝ] HminusHalf)
  (D : Hhalf →L[ℝ] HminusHalf)
  (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
  (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
  {ρ : Γh → ℝ} {γ δ c_0 : ℝ}

private lemma abs_add6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_add_le (a + b + c + d + e) f, abs_add_le (a + b + c + d) e,
    abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

/-- Uniform continuity of the corrected Calderón--penalty bilinear form $\mathcal{A}_h$ in
`correctedErrorNorm` with a constant independent of $h$ and $\gamma$. -/
theorem correctedCalderonForm_continuous
    {C_pair C_V C_K C_K' C_D : ℝ} (hC_pair : 0 ≤ C_pair) (hC_V : 0 ≤ C_V)
    (hpair : ∀ (lam : HminusHalf) (v : Hhalf), |duality lam v| ≤ C_pair * ‖lam‖ * ‖v‖)
    (hpivot : ∀ (lam : Lp ℝ 2 μΓh) (v : Hhalf), ⟪lam, ιHalf v⟫_ℝ = duality (ιMinus lam) v)
    (hV : ∀ lam : HminusHalf, ‖V lam‖ ≤ C_V * ‖lam‖)
    (hK : ∀ w : Hhalf, ‖K w‖ ≤ C_K * ‖w‖)
    (hK' : ∀ lam : HminusHalf, ‖K' lam‖ ≤ C_K' * ‖lam‖)
    (hD : ∀ w : Hhalf, ‖D w‖ ≤ C_D * ‖w‖)
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : γ * δ ≤ c_0) (p q : Lp ℝ 2 μΓh × Hhalf) :
    |correctedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) p q| ≤
      (C_pair * (max C_V (max C_K (max C_K' C_D)) + 1) + Real.sqrt c_0 + 2) *
        correctedErrorNorm ιMinus ιHalf γ ρ p * correctedErrorNorm ιMinus ιHalf γ ρ q := by
  set Np : ℝ := correctedErrorNorm ιMinus ιHalf γ ρ p
  set Nq : ℝ := correctedErrorNorm ιMinus ιHalf γ ρ q
  set M_op : ℝ := max C_V (max C_K (max C_K' C_D))
  have hNp : 0 ≤ Np := correctedErrorNorm_nonneg ιMinus ιHalf γ ρ p
  have hNq : 0 ≤ Nq := correctedErrorNorm_nonneg ιMinus ιHalf γ ρ q
  have hp1 := norm_ιMinus_fst_le_correctedErrorNorm ιMinus ιHalf γ ρ p
  have hp2 := norm_snd_le_correctedErrorNorm ιMinus ιHalf γ ρ p
  have hp3 := sqrt_gamma_mul_norm_ιHalf_snd_le_correctedErrorNorm ιMinus ιHalf γ ρ p
  have hp4 := weightedL2Norm_fst_le_correctedErrorNorm ιMinus ιHalf γ ρ p
  have hq1 := norm_ιMinus_fst_le_correctedErrorNorm ιMinus ιHalf γ ρ q
  have hq2 := norm_snd_le_correctedErrorNorm ιMinus ιHalf γ ρ q
  have hq3 := sqrt_gamma_mul_norm_ιHalf_snd_le_correctedErrorNorm ιMinus ιHalf γ ρ q
  have hq4 := weightedL2Norm_fst_le_correctedErrorNorm ιMinus ιHalf γ ρ q
  have htr_p : BoundaryElement.traceProductNorm (ιMinus p.1, p.2) ≤ Np := by
    rw [BoundaryElement.traceProductNorm_apply]; dsimp [Np]; rw [correctedErrorNorm_apply]
    linarith [mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf p.2)),
      weightedL2Norm_nonneg μΓh ρ p.1]
  have htr_q : BoundaryElement.traceProductNorm (ιMinus q.1, q.2) ≤ Nq := by
    rw [BoundaryElement.traceProductNorm_apply]; dsimp [Nq]; rw [correctedErrorNorm_apply]
    linarith [mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf q.2)),
      weightedL2Norm_nonneg μΓh ρ q.1]
  have hskew : |BoundaryElement.skewCalderonForm duality V K K' D
      (ιMinus p.1, p.2) (ιMinus q.1, q.2)| ≤ C_pair * M_op * Np * Nq := by
    have hcm : 0 ≤ C_pair * M_op := mul_nonneg hC_pair (hC_V.trans (le_max_left _ _))
    linarith [BoundaryElement.abs_skewCalderonForm_le duality V K K' D
        hC_pair hpair hV hK hK' hD (ιMinus p.1, p.2) (ιMinus q.1, q.2),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr_p hcm)
        (BoundaryElement.traceProductNorm_nonneg (ιMinus q.1, q.2)),
      mul_le_mul_of_nonneg_left htr_q (mul_nonneg hcm hNp)]
  have hpair1 : |-(1 / 2 : ℝ) * ⟪p.1, ιHalf q.2⟫_ℝ| ≤ (1 / 2 : ℝ) * C_pair * Np * Nq := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), hpivot]
    linarith [mul_le_mul_of_nonneg_left (hpair (ιMinus p.1) q.2) (by positivity : (0 : ℝ) ≤ 1 / 2),
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 hC_pair) hq2 (norm_nonneg _)
        (mul_nonneg hC_pair hNp)]
  have hpair2 : |(1 / 2 : ℝ) * ⟪ιHalf p.2, q.1⟫_ℝ| ≤ (1 / 2 : ℝ) * C_pair * Np * Nq := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), real_inner_comm, hpivot]
    linarith [mul_le_mul_of_nonneg_left (hpair (ιMinus q.1) p.2) (by positivity : (0 : ℝ) ≤ 1 / 2),
      mul_le_mul (mul_le_mul_of_nonneg_left hq1 hC_pair) hp2 (norm_nonneg _)
        (mul_nonneg hC_pair hNq)]
  have hgamma_term : |γ * ⟪ιHalf p.2, ιHalf q.2⟫_ℝ| ≤ Np * Nq := by
    rw [abs_mul, abs_of_nonneg hγ]
    calc γ * |⟪ιHalf p.2, ιHalf q.2⟫_ℝ|
      _ ≤ γ * (‖ιHalf p.2‖ * ‖ιHalf q.2‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hγ
      _ = (Real.sqrt γ * ‖ιHalf p.2‖) * (Real.sqrt γ * ‖ιHalf q.2‖) := by
          conv_lhs => rw [← Real.mul_self_sqrt hγ]
          ring
      _ ≤ Np * Nq := mul_le_mul hp3 hq3 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hNp
  have hmixed_term : |γ * ⟪weightMulLp hρ_meas hρ_bdd p.1, ιHalf q.2⟫_ℝ| ≤
      Real.sqrt c_0 * Np * Nq := by
    linarith [abs_weighted_mixed_pairing_le ιHalf hρ_meas hρ_nonneg hρ_le hρ_bdd hγ hδ p.1 q.2,
      mul_le_mul (Real.sqrt_le_sqrt hγδ)
        (mul_le_mul hp4 hq3 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hNp)
        (mul_nonneg (weightedL2Norm_nonneg μΓh ρ p.1)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) (Real.sqrt_nonneg _)]
  have hrho_term : |⟪weightMulLp hρ_meas hρ_bdd p.1, q.1⟫_ℝ| ≤ Np * Nq :=
    (abs_inner_weightMulLp_le hρ_meas hρ_nonneg hρ_le hρ_bdd p.1 q.1).trans
      (mul_le_mul hp4 hq4 (weightedL2Norm_nonneg μΓh ρ q.1) hNp)
  rw [correctedCalderonForm_def, dirichletPenaltyForm_def, inner_add_left, mul_add,
    show ∀ x y z u v w : ℝ, x + (y + z + (u + v) + w) = x + y + z + u + v + w by intros; ring]
  have htri := abs_add6_le
    (BoundaryElement.skewCalderonForm duality V K K' D (ιMinus p.1, p.2) (ιMinus q.1, q.2))
    (-(1 / 2 : ℝ) * ⟪p.1, ιHalf q.2⟫_ℝ) ((1 / 2 : ℝ) * ⟪ιHalf p.2, q.1⟫_ℝ)
    (γ * ⟪ιHalf p.2, ιHalf q.2⟫_ℝ) (γ * ⟪weightMulLp hρ_meas hρ_bdd p.1, ιHalf q.2⟫_ℝ)
    ⟪weightMulLp hρ_meas hρ_bdd p.1, q.1⟫_ℝ
  linarith [show C_pair * M_op * Np * Nq + (1 / 2 : ℝ) * C_pair * Np * Nq +
      (1 / 2 : ℝ) * C_pair * Np * Nq + Np * Nq + Real.sqrt c_0 * Np * Nq + Np * Nq =
      (C_pair * (M_op + 1) + Real.sqrt c_0 + 2) * Np * Nq by ring]

/-- Diagonal energy identity for the Dirichlet penalty form $\mathcal{B}_D$. -/
theorem dirichletPenaltyForm_self (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hγ : 0 ≤ γ) (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    dirichletPenaltyForm ιHalf γ (weightMulLp hρ_meas hρ_bdd) (mu, v) (mu, v) =
      (Real.sqrt γ * ‖ιHalf v‖) ^ 2 + weightedL2Norm μΓh ρ mu ^ 2 +
        γ * ⟪weightMulLp hρ_meas hρ_bdd mu, ιHalf v⟫_ℝ := by
  rw [dirichletPenaltyForm_apply, real_inner_comm (ιHalf v) mu, inner_add_left, mul_add]
  have h1 : γ * ⟪ιHalf v, ιHalf v⟫_ℝ = (Real.sqrt γ * ‖ιHalf v‖) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt hγ]
  have h2 : ⟪weightMulLp hρ_meas hρ_bdd mu, mu⟫_ℝ = weightedL2Norm μΓh ρ mu ^ 2 := by
    rw [inner_weightMulLp_left, weightedL2Norm_sq_eq hρ_nonneg mu]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [h1, h2]; ring

/-- Pre-coercivity diagonal lower bound for $\mathcal{A}_h$ when $\gamma\delta \le c_0 < 4$. -/
theorem correctedCalderonForm_self_ge
    (hAdj : ∀ (lam : HminusHalf) (v : Hhalf), duality (K' lam) v = duality lam (K v))
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : γ * δ ≤ c_0) (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    duality (ιMinus mu) (V (ιMinus mu)) + duality (D v) v +
      (1 - Real.sqrt c_0 / 2) *
        ((Real.sqrt γ * ‖ιHalf v‖) ^ 2 + weightedL2Norm μΓh ρ mu ^ 2) ≤
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd)
        (mu, v) (mu, v) := by
  rw [correctedCalderonForm_def,
    BoundaryElement.skewCalderonForm_self duality V K K' D hAdj (ιMinus mu) v,
    dirichletPenaltyForm_self ιHalf hρ_meas hρ_nonneg hρ_bdd hγ mu v]
  set a : ℝ := Real.sqrt γ * ‖ιHalf v‖; set b : ℝ := weightedL2Norm μΓh ρ mu
  have hm := abs_weighted_mixed_pairing_le ιHalf hρ_meas hρ_nonneg hρ_le hρ_bdd hγ hδ mu v
  have hneg : -(γ * ⟪weightMulLp hρ_meas hρ_bdd mu, ιHalf v⟫_ℝ) ≤
      |γ * ⟪weightMulLp hρ_meas hρ_bdd mu, ιHalf v⟫_ℝ| := neg_le_abs _
  have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hγδ)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf v)))
      (weightedL2Norm_nonneg μΓh ρ mu))
  linarith [mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg c_0)]

private lemma hypersingular_zeroMean_split (oneHalf : Hhalf) (oneL2 : Lp ℝ 2 μΓh)
    (hone : ιHalf oneHalf = oneL2) (harea : 0 < ⟪oneL2, oneL2⟫_ℝ)
    (hDsymm : ∀ w v : Hhalf, duality (D w) v = duality (D v) w)
    (hDone : D oneHalf = 0) (v : Hhalf) :
    ∃ v₀ : Hhalf, ⟪oneL2, ιHalf v₀⟫_ℝ = 0 ∧ duality (D v) v = duality (D v₀) v₀ ∧
      v = v₀ + (⟪oneL2, ιHalf v⟫_ℝ / ⟪oneL2, oneL2⟫_ℝ) • oneHalf := by
  let mean : Hhalf →ₗ[ℝ] ℝ := (innerSL ℝ oneL2).toLinearMap.comp ιHalf.toLinearMap
  have hmean_one : mean oneHalf = ⟪oneL2, oneL2⟫_ℝ := by simp [mean, hone]
  refine ⟨BoundaryElement.zeroMeanProjection mean oneHalf v,
    BoundaryElement.mean_zeroMeanProjection_eq_zero mean (hmean_one ▸ ne_of_gt harea) v, ?_, ?_⟩
  · have hD_one_r : ∀ w : Hhalf, duality (D w) oneHalf = 0 := fun w ↦ by
      rw [hDsymm w oneHalf, hDone, map_zero, zero_apply]
    conv_lhs => rw [BoundaryElement.eq_zeroMeanProjection_add_smul mean oneHalf v]
    simp only [map_add, map_smul, hDone, smul_zero, add_zero, smul_eq_mul, hD_one_r, mul_zero]
  · rw [← hmean_one]; exact BoundaryElement.eq_zeroMeanProjection_add_smul mean oneHalf v

private lemma duality_D_nonneg (oneHalf : Hhalf) (oneL2 : Lp ℝ 2 μΓh) {area_min c_2D : ℝ}
    (hone : ιHalf oneHalf = oneL2) (harea_min : area_min ≤ ⟪oneL2, oneL2⟫_ℝ)
    (harea_pos : 0 < area_min) (hDsymm : ∀ w v : Hhalf, duality (D w) v = duality (D v) w)
    (hDone : D oneHalf = 0) (hc_2D : 0 < c_2D)
    (hD_coerc : ∀ w : Hhalf, ⟪oneL2, ιHalf w⟫_ℝ = 0 → c_2D * ‖w‖ ^ 2 ≤ duality (D w) w)
    (v : Hhalf) : 0 ≤ duality (D v) v := by
  obtain ⟨v₀, hv₀, hDv, _⟩ := hypersingular_zeroMean_split duality D ιHalf oneHalf oneL2
    hone (harea_pos.trans_le harea_min) hDsymm hDone v
  rw [hDv]; exact (mul_nonneg hc_2D.le (sq_nonneg _)).trans (hD_coerc v₀ hv₀)

/-- Explicit $h$-independent coercivity constant for $\langle Dv, v \rangle + \|v\|_{L^2}^2$. -/
noncomputable def hypersingularCoercivityConst (c_2D C_one area_min : ℝ) : ℝ :=
  min 1 (1 / (c_2D * C_one ^ 2 / area_min + 1)) * (c_2D / 2)

/-- Positivity of `hypersingularCoercivityConst`. -/
theorem hypersingularCoercivityConst_pos {c_2D C_one area_min : ℝ}
    (hc_2D : 0 < c_2D) (harea_pos : 0 < area_min) :
    0 < hypersingularCoercivityConst c_2D C_one area_min := by
  rw [hypersingularCoercivityConst]; positivity

/-- Hypersingular constant-mode stabilization via `BoundaryElement.zeroMeanProjection`. -/
theorem hypersingular_add_l2_coercive
    (oneHalf : Hhalf) (oneL2 : Lp ℝ 2 μΓh) {area_min C_one c_2D : ℝ}
    (hone : ιHalf oneHalf = oneL2) (harea_min : area_min ≤ ⟪oneL2, oneL2⟫_ℝ)
    (harea_pos : 0 < area_min) (hC_one : ‖oneHalf‖ ≤ C_one)
    (hDsymm : ∀ w v : Hhalf, duality (D w) v = duality (D v) w)
    (hDone : D oneHalf = 0) (hc_2D : 0 < c_2D)
    (hD_coerc : ∀ w : Hhalf, ⟪oneL2, ιHalf w⟫_ℝ = 0 → c_2D * ‖w‖ ^ 2 ≤ duality (D w) w)
    (v : Hhalf) :
    hypersingularCoercivityConst c_2D C_one area_min * ‖v‖ ^ 2 ≤
      duality (D v) v + ‖ιHalf v‖ ^ 2 := by
  set area : ℝ := ⟪oneL2, oneL2⟫_ℝ
  have harea : 0 < area := harea_pos.trans_le harea_min
  obtain ⟨v₀, hv₀_mean, hDv_eq, hv_decomp⟩ := hypersingular_zeroMean_split
    duality D ιHalf oneHalf oneL2 hone harea hDsymm hDone v
  have hD_nonneg := duality_D_nonneg duality D ιHalf oneHalf oneL2
    hone harea_min harea_pos hDsymm hDone hc_2D hD_coerc v
  have hmean_sq : (⟪oneL2, ιHalf v⟫_ℝ / area) ^ 2 ≤ ‖ιHalf v‖ ^ 2 / area_min := by
    have hcs : |⟪oneL2, ιHalf v⟫_ℝ| ≤ ‖oneL2‖ * ‖ιHalf v‖ := abs_real_inner_le_norm _ _
    have hsq1 : ⟪oneL2, ιHalf v⟫_ℝ ^ 2 ≤ area * ‖ιHalf v‖ ^ 2 := by
      have h1 : ⟪oneL2, ιHalf v⟫_ℝ ^ 2 ≤ (‖oneL2‖ * ‖ιHalf v‖) ^ 2 := by
        nlinarith [abs_nonneg ⟪oneL2, ιHalf v⟫_ℝ, sq_abs ⟪oneL2, ιHalf v⟫_ℝ,
          mul_nonneg (norm_nonneg oneL2) (norm_nonneg (ιHalf v))]
      rw [mul_pow, ← real_inner_self_eq_norm_sq] at h1; exact h1
    have hdiv1 : (⟪oneL2, ιHalf v⟫_ℝ / area) ^ 2 ≤ ‖ιHalf v‖ ^ 2 / area := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos harea) harea]
      nlinarith [sq_nonneg ‖ιHalf v‖]
    exact hdiv1.trans (div_le_div_of_nonneg_left (sq_nonneg _) harea_pos harea_min)
  have hv_norm_sq : ‖v‖ ^ 2 ≤ 2 * ‖v₀‖ ^ 2 + (2 * C_one ^ 2 / area_min) * ‖ιHalf v‖ ^ 2 := by
    have htri : ‖v‖ ≤ ‖v₀‖ + |⟪oneL2, ιHalf v⟫_ℝ / area| * ‖oneHalf‖ := by
      calc ‖v‖ = ‖v₀ + (⟪oneL2, ιHalf v⟫_ℝ / area) • oneHalf‖ := congrArg norm hv_decomp
        _ ≤ ‖v₀‖ + ‖(⟪oneL2, ιHalf v⟫_ℝ / area) • oneHalf‖ := norm_add_le _ _
        _ = ‖v₀‖ + |⟪oneL2, ιHalf v⟫_ℝ / area| * ‖oneHalf‖ := by rw [norm_smul, Real.norm_eq_abs]
    have ha := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hb : (‖v₀‖ + |⟪oneL2, ιHalf v⟫_ℝ / area| * ‖oneHalf‖) ^ 2 ≤
        2 * ‖v₀‖ ^ 2 + 2 * (⟪oneL2, ιHalf v⟫_ℝ / area) ^ 2 * ‖oneHalf‖ ^ 2 := by
      have hsq : |⟪oneL2, ιHalf v⟫_ℝ / area| ^ 2 = (⟪oneL2, ιHalf v⟫_ℝ / area) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (‖v₀‖ - |⟪oneL2, ιHalf v⟫_ℝ / area| * ‖oneHalf‖)]
    have hprod : 2 * (⟪oneL2, ιHalf v⟫_ℝ / area) ^ 2 * ‖oneHalf‖ ^ 2 ≤
        (2 * C_one ^ 2 / area_min) * ‖ιHalf v‖ ^ 2 := by
      calc 2 * (⟪oneL2, ιHalf v⟫_ℝ / area) ^ 2 * ‖oneHalf‖ ^ 2
        _ ≤ 2 * (‖ιHalf v‖ ^ 2 / area_min) * C_one ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmean_sq (by positivity))
              (pow_le_pow_left₀ (norm_nonneg _) hC_one 2) (sq_nonneg _)
              (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) harea_pos.le))
        _ = (2 * C_one ^ 2 / area_min) * ‖ιHalf v‖ ^ 2 := by ring
    linarith
  set C_L2 : ℝ := c_2D * C_one ^ 2 / area_min
  have hC_L2 : 0 ≤ C_L2 := by positivity
  have hgard : (c_2D / 2) * ‖v‖ ^ 2 ≤ duality (D v) v + C_L2 * ‖ιHalf v‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv_norm_sq (half_pos hc_2D).le
    have h2 : c_2D * ‖v₀‖ ^ 2 ≤ duality (D v) v := hDv_eq ▸ hD_coerc v₀ hv₀_mean
    linarith [show (c_2D / 2) * (2 * ‖v₀‖ ^ 2 + (2 * C_one ^ 2 / area_min) * ‖ιHalf v‖ ^ 2) =
      c_2D * ‖v₀‖ ^ 2 + C_L2 * ‖ιHalf v‖ ^ 2 by dsimp [C_L2]; ring]
  set θ : ℝ := min 1 (1 / (C_L2 + 1))
  have hθ_pos : 0 < θ := lt_min one_pos (by positivity)
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hθC : θ * C_L2 ≤ 1 := by
    have h1 : θ * (C_L2 + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < C_L2 + 1)).mp (min_le_right _ _)
    nlinarith
  rw [hypersingularCoercivityConst]; change θ * (c_2D / 2) * ‖v‖ ^ 2 ≤ _
  linarith [mul_le_mul_of_nonneg_left hgard hθ_pos.le,
    show θ * duality (D v) v ≤ duality (D v) v by nlinarith,
    show (θ * C_L2) * ‖ιHalf v‖ ^ 2 ≤ ‖ιHalf v‖ ^ 2 by nlinarith [sq_nonneg ‖ιHalf v‖]]

private lemma coercivity_of_energy_split (ρ : Γh → ℝ)
    {c_V c_D c_gamma_minus h_0 γ β_a β_b pen : ℝ}
    (hc_V : 0 < c_V) (hc_D : 0 < c_D) (hc_gamma : 0 < c_gamma_minus) (hh0 : 0 < h_0)
    (hγ_lb : c_gamma_minus / h_0 ≤ γ) (hβ_a : 0 < β_a) (hβ_b : 0 < β_b)
    (mu : Lp ℝ 2 μΓh) (v : Hhalf)
    (hV_mu : c_V * ‖ιMinus mu‖ ^ 2 ≤ duality (ιMinus mu) (V (ιMinus mu)))
    (hD_v : c_D * ‖v‖ ^ 2 ≤ duality (D v) v + ‖ιHalf v‖ ^ 2)
    (hD_nn : 0 ≤ duality (D v) v)
    (hpen : β_a * (Real.sqrt γ * ‖ιHalf v‖) ^ 2 + β_b * weightedL2Norm μΓh ρ mu ^ 2 ≤ pen) :
    (min c_V (min (min 1 (β_a * (c_gamma_minus / h_0) / 2) * c_D) (min (β_a / 2) β_b)) / 4) *
      correctedErrorNorm ιMinus ιHalf γ ρ (mu, v) ^ 2 ≤
        duality (ιMinus mu) (V (ιMinus mu)) + duality (D v) v + pen := by
  have hγ_pos : 0 < γ := (div_pos hc_gamma hh0).trans_le hγ_lb
  set γ_min := c_gamma_minus / h_0; have hγ_min : 0 < γ_min := div_pos hc_gamma hh0
  set a := Real.sqrt γ * ‖ιHalf v‖; set b := weightedL2Norm μΓh ρ mu
  have ha_sq : a ^ 2 = γ * ‖ιHalf v‖ ^ 2 := by dsimp [a]; rw [mul_pow, Real.sq_sqrt hγ_pos.le]
  have hγ_split : (β_a / 2) * γ_min * ‖ιHalf v‖ ^ 2 ≤ (β_a / 2) * a ^ 2 := by
    rw [ha_sq]
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hγ_lb (sq_nonneg ‖ιHalf v‖)) (half_pos hβ_a).le]
  set η := min 1 (β_a * γ_min / 2)
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le2 : η ≤ (β_a / 2) * γ_min := by
    have := min_le_right (1 : ℝ) (β_a * γ_min / 2); linarith
  have hv_ctrl : (η * c_D) * ‖v‖ ^ 2 ≤ duality (D v) v + (β_a / 2) * a ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hD_v hη_pos.le,
      show η * duality (D v) v ≤ duality (D v) v by nlinarith,
      mul_le_mul_of_nonneg_right hη_le2 (sq_nonneg ‖ιHalf v‖)]
  set m := min c_V (min (η * c_D) (min (β_a / 2) β_b))
  have hm_pos : 0 < m := lt_min hc_V (lt_min (mul_pos hη_pos hc_D) (lt_min (half_pos hβ_a) hβ_b))
  have hm1 : m * ‖ιMinus mu‖ ^ 2 ≤ duality (ιMinus mu) (V (ιMinus mu)) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hV_mu
  have hm2 : m * ‖v‖ ^ 2 ≤ duality (D v) v + (β_a / 2) * a ^ 2 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (sq_nonneg _)).trans hv_ctrl
  have hm3 : m * a ^ 2 ≤ (β_a / 2) * a ^ 2 := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (sq_nonneg _)
  have hm4 : m * b ^ 2 ≤ β_b * b ^ 2 := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg _)
  have h4sq : correctedErrorNorm ιMinus ιHalf γ ρ (mu, v) ^ 2 ≤
      4 * (‖ιMinus mu‖ ^ 2 + ‖v‖ ^ 2 + a ^ 2 + b ^ 2) := by
    rw [correctedErrorNorm_apply]; set x1 := ‖ιMinus mu‖; set x2 := ‖v‖
    nlinarith [sq_nonneg (x1 - x2), sq_nonneg (a - b), sq_nonneg ((x1 + x2) - (a + b))]
  linarith [show β_a * a ^ 2 = (β_a / 2) * a ^ 2 + (β_a / 2) * a ^ 2 by ring,
    mul_le_mul_of_nonneg_left h4sq (div_pos hm_pos (by norm_num : (0 : ℝ) < 4)).le]

private lemma sqrt_lt_two_of_lt_four {c : ℝ} (hc0 : 0 ≤ c) (hlt : c < 4) : Real.sqrt c < 2 :=
  (Real.sqrt_lt_sqrt hc0 hlt).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

/-- Explicit $h$-independent coercivity constant $\alpha_{\mathcal{B}} > 0$ for $\mathcal{A}_h$. -/
noncomputable def correctedCoercivityConst
    (c_V c_2D C_one area_min c_gamma_minus h_0 c_0 : ℝ) : ℝ :=
  let β := 1 - Real.sqrt c_0 / 2
  let c_D := hypersingularCoercivityConst c_2D C_one area_min
  min c_V (min (min 1 (β * (c_gamma_minus / h_0) / 2) * c_D) (min (β / 2) β)) / 4

/-- Positivity of `correctedCoercivityConst` when $c_0 < 4$. -/
theorem correctedCoercivityConst_pos
    {c_V c_2D C_one area_min c_gamma_minus h_0 c_0 : ℝ}
    (hc_V : 0 < c_V) (hc_2D : 0 < c_2D) (harea_pos : 0 < area_min)
    (hc_gamma : 0 < c_gamma_minus) (hh0 : 0 < h_0)
    (hc_0 : 0 ≤ c_0) (hc_0_lt : c_0 < 4) :
    0 < correctedCoercivityConst c_V c_2D C_one area_min c_gamma_minus h_0 c_0 := by
  have hβ : 0 < 1 - Real.sqrt c_0 / 2 := by linarith [sqrt_lt_two_of_lt_four hc_0 hc_0_lt]
  have hc_D := hypersingularCoercivityConst_pos (C_one := C_one) hc_2D harea_pos
  rw [correctedCoercivityConst]
  have hη : 0 < min 1 ((1 - Real.sqrt c_0 / 2) * (c_gamma_minus / h_0) / 2) :=
    lt_min one_pos (by positivity)
  positivity

/-- Full coercivity of $\mathcal{A}_h$ in `correctedErrorNorm` when $\gamma\delta \le c_0 < 4$. -/
theorem correctedCalderonForm_coercive
    (oneHalf : Hhalf) (oneL2 : Lp ℝ 2 μΓh)
    {c_V c_2D C_one area_min c_gamma_minus h_0 : ℝ}
    (hAdj : ∀ (lam : HminusHalf) (v : Hhalf), duality (K' lam) v = duality lam (K v))
    (hc_V : 0 < c_V) (hV_coerc : ∀ lam : HminusHalf, c_V * ‖lam‖ ^ 2 ≤ duality lam (V lam))
    (hone : ιHalf oneHalf = oneL2) (harea_min : area_min ≤ ⟪oneL2, oneL2⟫_ℝ)
    (harea_pos : 0 < area_min) (hC_one : ‖oneHalf‖ ≤ C_one)
    (hDsymm : ∀ w v : Hhalf, duality (D w) v = duality (D v) w)
    (hDone : D oneHalf = 0) (hc_2D : 0 < c_2D)
    (hD_coerc : ∀ w : Hhalf, ⟪oneL2, ιHalf w⟫_ℝ = 0 → c_2D * ‖w‖ ^ 2 ≤ duality (D w) w)
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hc_gamma : 0 < c_gamma_minus) (hh0 : 0 < h_0) (hgamma_lb : c_gamma_minus / h_0 ≤ γ)
    (hδ : 0 ≤ δ) (hc_0 : 0 ≤ c_0) (hc_0_lt : c_0 < 4) (hγδ : γ * δ ≤ c_0)
    (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    correctedCoercivityConst c_V c_2D C_one area_min c_gamma_minus h_0 c_0 *
      correctedErrorNorm ιMinus ιHalf γ ρ (mu, v) ^ 2 ≤
        correctedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd)
          (mu, v) (mu, v) := by
  have hγ_pos : 0 < γ := (div_pos hc_gamma hh0).trans_le hgamma_lb
  have hβ : 0 < 1 - Real.sqrt c_0 / 2 := by linarith [sqrt_lt_two_of_lt_four hc_0 hc_0_lt]
  have hpre := correctedCalderonForm_self_ge duality V K K' D ιMinus ιHalf hAdj
    hρ_meas hρ_nonneg hρ_le hρ_bdd hγ_pos.le hδ hγδ mu v
  have hcore := coercivity_of_energy_split duality V D ιMinus ιHalf ρ
    (pen := (1 - Real.sqrt c_0 / 2) *
      ((Real.sqrt γ * ‖ιHalf v‖) ^ 2 + weightedL2Norm μΓh ρ mu ^ 2))
    hc_V (hypersingularCoercivityConst_pos (C_one := C_one) hc_2D harea_pos) hc_gamma hh0
    hgamma_lb hβ hβ mu v (hV_coerc (ιMinus mu))
    (hypersingular_add_l2_coercive duality D ιHalf oneHalf oneL2
      hone harea_min harea_pos hC_one hDsymm hDone hc_2D hD_coerc v)
    (duality_D_nonneg duality D ιHalf oneHalf oneL2
      hone harea_min harea_pos hDsymm hDone hc_2D hD_coerc v) (le_of_eq (by ring))
  rw [correctedCoercivityConst]; linarith

/-- Shifted boundary identity for exact Cauchy data $(\lambda^\Gamma, u^\Gamma)$ with
$g_h = u \circ p$. -/
theorem shifted_boundary_identity
    {lamΓ : Lp ℝ 2 μΓh} {uΓ : Hhalf}
    (hCald1 : ∀ m : HminusHalf,
      duality m uΓ = (1 / 2 : ℝ) * duality m uΓ - duality m (K uΓ) + duality m (V (ιMinus lamΓ)))
    (hCald2 : ∀ w : Hhalf,
      duality (ιMinus lamΓ) w =
        (1 / 2 : ℝ) * duality (ιMinus lamΓ) w + duality (K' (ιMinus lamΓ)) w + duality (D uΓ) w)
    (hpivot : ∀ (lam : Lp ℝ 2 μΓh) (w : Hhalf), ⟪lam, ιHalf w⟫_ℝ = duality (ιMinus lam) w)
    {gh up : Lp ℝ 2 μΓh} (hgh : gh = up) (γ : ℝ) (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    BoundaryElement.skewCalderonForm duality V K K' D (ιMinus lamΓ, uΓ) (ιMinus mu, v) -
      (1 / 2 : ℝ) * ⟪lamΓ, ιHalf v⟫_ℝ - (1 / 2 : ℝ) * ⟪ιHalf uΓ, mu⟫_ℝ =
        ⟪gh - up, γ • ιHalf v + mu⟫_ℝ := by
  rw [BoundaryElement.skewCalderonForm_eq_half_pairing duality V K K' D hCald1 hCald2
    (ιMinus mu) v, ← hpivot mu uΓ, ← hpivot lamΓ v, real_inner_comm (ιHalf uΓ) mu,
    hgh, sub_self, inner_zero_left]
  ring

/-- Difference between the alternative and primary corrected Calderón forms. -/
theorem altCorrectedCalderonForm_sub_correctedCalderonForm
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (p q : Lp ℝ 2 μΓh × Hhalf) :
    altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q -
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q =
        γ * ⟪ιHalf p.2 + mulρ p.1, mulρ q.1⟫_ℝ := by
  rw [altCorrectedCalderonForm_def, correctedCalderonForm_def,
    altDirichletPenaltyForm_def, dirichletPenaltyForm_def, inner_add_right, mul_add]; ring

/-- Difference between the alternative and primary Dirichlet load functionals. -/
theorem altDirichletLoad_sub_dirichletLoad
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh) (q : Lp ℝ 2 μΓh × Hhalf) :
    altDirichletLoad ιHalf γ mulρ gh q - dirichletLoad ιHalf γ gh q = γ * ⟪gh, mulρ q.1⟫_ℝ := by
  rw [altDirichletLoad_def, dirichletLoad_def, smul_add, add_right_comm,
    inner_add_right, inner_smul_right]; ring

/-- Difference between the exact-solution residuals of the alternative and primary variants. -/
theorem exactResidualTwo_sub_exactResidualOne
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (x z : Lp ℝ 2 μΓh × Hhalf) :
    exactResidualTwo duality V K K' D ιMinus ιHalf γ mulρ gh x z -
      exactResidualOne duality V K K' D ιMinus ιHalf γ mulρ gh x z =
        γ * ⟪ιHalf x.2 + mulρ x.1 - gh, mulρ z.1⟫_ℝ := by
  rw [exactResidualTwo_def, exactResidualOne_def, inner_sub_left]
  linarith [altCorrectedCalderonForm_sub_correctedCalderonForm
    duality V K K' D ιMinus ιHalf γ mulρ x z,
    altDirichletLoad_sub_dirichletLoad ιHalf γ mulρ gh z]

/-- Diagonal energy identity for the alternative corrected Calderón form $\mathcal{A}_h^{(2)}$. -/
theorem altCorrectedCalderonForm_self
    (hAdj : ∀ (lam : HminusHalf) (v : Hhalf), duality (K' lam) v = duality lam (K v))
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ) (hγ : 0 ≤ γ) (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd)
      (mu, v) (mu, v) =
        duality (ιMinus mu) (V (ιMinus mu)) + duality (D v) v +
          (Real.sqrt γ * ‖ιHalf v + weightMulLp hρ_meas hρ_bdd mu‖) ^ 2 +
          weightedL2Norm μΓh ρ mu ^ 2 := by
  rw [altCorrectedCalderonForm_def,
    BoundaryElement.skewCalderonForm_self duality V K K' D hAdj (ιMinus mu) v,
    altDirichletPenaltyForm_def, real_inner_comm (ιHalf v) mu]
  have h1 : γ * ⟪ιHalf v + weightMulLp hρ_meas hρ_bdd mu,
      ιHalf v + weightMulLp hρ_meas hρ_bdd mu⟫_ℝ =
      (Real.sqrt γ * ‖ιHalf v + weightMulLp hρ_meas hρ_bdd mu‖) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt hγ]
  have h2 : ⟪weightMulLp hρ_meas hρ_bdd mu, mu⟫_ℝ = weightedL2Norm μΓh ρ mu ^ 2 := by
    rw [inner_weightMulLp_left, weightedL2Norm_sq_eq hρ_nonneg mu]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [h1, h2]; ring

/-- Uniform continuity of $\mathcal{A}_h^{(2)}$ for any finite bound $\gamma\delta \le c_0$. -/
theorem altCorrectedCalderonForm_continuous
    {C_pair C_V C_K C_K' C_D : ℝ} (hC_pair : 0 ≤ C_pair) (hC_V : 0 ≤ C_V)
    (hpair : ∀ (lam : HminusHalf) (v : Hhalf), |duality lam v| ≤ C_pair * ‖lam‖ * ‖v‖)
    (hpivot : ∀ (lam : Lp ℝ 2 μΓh) (v : Hhalf), ⟪lam, ιHalf v⟫_ℝ = duality (ιMinus lam) v)
    (hV : ∀ lam : HminusHalf, ‖V lam‖ ≤ C_V * ‖lam‖)
    (hK : ∀ w : Hhalf, ‖K w‖ ≤ C_K * ‖w‖)
    (hK' : ∀ lam : HminusHalf, ‖K' lam‖ ≤ C_K' * ‖lam‖)
    (hD : ∀ w : Hhalf, ‖D w‖ ≤ C_D * ‖w‖)
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : γ * δ ≤ c_0) (p q : Lp ℝ 2 μΓh × Hhalf) :
    |altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) p q| ≤
      (C_pair * (max C_V (max C_K (max C_K' C_D)) + 1) + 2 * Real.sqrt c_0 + c_0 + 2) *
        correctedErrorNorm ιMinus ιHalf γ ρ p * correctedErrorNorm ιMinus ιHalf γ ρ q := by
  set Np : ℝ := correctedErrorNorm ιMinus ιHalf γ ρ p
  set Nq : ℝ := correctedErrorNorm ιMinus ιHalf γ ρ q
  have hNp : 0 ≤ Np := correctedErrorNorm_nonneg ιMinus ιHalf γ ρ p
  have hNq : 0 ≤ Nq := correctedErrorNorm_nonneg ιMinus ιHalf γ ρ q
  have hp3 := sqrt_gamma_mul_norm_ιHalf_snd_le_correctedErrorNorm ιMinus ιHalf γ ρ p
  have hp4 := weightedL2Norm_fst_le_correctedErrorNorm ιMinus ιHalf γ ρ p
  have hq4 := weightedL2Norm_fst_le_correctedErrorNorm ιMinus ιHalf γ ρ q
  have h1 := correctedCalderonForm_continuous duality V K K' D ιMinus ιHalf hC_pair hC_V
    hpair hpivot hV hK hK' hD hρ_meas hρ_nonneg hρ_le hρ_bdd hγ hδ hγδ p q
  have hmix : |γ * ⟪weightMulLp hρ_meas hρ_bdd q.1, ιHalf p.2⟫_ℝ| ≤ Real.sqrt c_0 * Np * Nq := by
    linarith [abs_weighted_mixed_pairing_le ιHalf hρ_meas hρ_nonneg hρ_le hρ_bdd hγ hδ q.1 p.2,
      mul_le_mul (Real.sqrt_le_sqrt hγδ)
        (mul_le_mul hq4 hp3 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hNq)
        (mul_nonneg (weightedL2Norm_nonneg μΓh ρ q.1)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) (Real.sqrt_nonneg _)]
  have hrr : |γ * ⟪weightMulLp hρ_meas hρ_bdd p.1, weightMulLp hρ_meas hρ_bdd q.1⟫_ℝ| ≤
      c_0 * Np * Nq := by
    rw [abs_mul, abs_of_nonneg hγ]
    calc γ * |⟪weightMulLp hρ_meas hρ_bdd p.1, weightMulLp hρ_meas hρ_bdd q.1⟫_ℝ|
      _ ≤ γ * ((Real.sqrt δ * weightedL2Norm μΓh ρ p.1) *
            (Real.sqrt δ * weightedL2Norm μΓh ρ q.1)) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ p.1).2
              (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ q.1).2 (norm_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (weightedL2Norm_nonneg μΓh ρ p.1)))) hγ
      _ = (γ * (Real.sqrt δ * Real.sqrt δ)) *
            (weightedL2Norm μΓh ρ p.1 * weightedL2Norm μΓh ρ q.1) := by ring
      _ = (γ * δ) * (weightedL2Norm μΓh ρ p.1 * weightedL2Norm μΓh ρ q.1) := by
          rw [Real.mul_self_sqrt hδ]
      _ ≤ c_0 * Np * Nq := by
          have := mul_le_mul hγδ (mul_le_mul hp4 hq4 (weightedL2Norm_nonneg μΓh ρ q.1) hNp)
            (mul_nonneg (weightedL2Norm_nonneg μΓh ρ p.1) (weightedL2Norm_nonneg μΓh ρ q.1))
            ((mul_nonneg hγ hδ).trans hγδ)
          linarith [show c_0 * (Np * Nq) = c_0 * Np * Nq by ring]
  have hextra : |γ * ⟪ιHalf p.2 + weightMulLp hρ_meas hρ_bdd p.1,
      weightMulLp hρ_meas hρ_bdd q.1⟫_ℝ| ≤ (Real.sqrt c_0 + c_0) * Np * Nq := by
    rw [inner_add_left, mul_add, real_inner_comm (weightMulLp hρ_meas hρ_bdd q.1) (ιHalf p.2)]
    linarith [abs_add_le (γ * ⟪weightMulLp hρ_meas hρ_bdd q.1, ιHalf p.2⟫_ℝ)
      (γ * ⟪weightMulLp hρ_meas hρ_bdd p.1, weightMulLp hρ_meas hρ_bdd q.1⟫_ℝ)]
  have hsplit : altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ
      (weightMulLp hρ_meas hρ_bdd) p q =
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) p q +
        γ * ⟪ιHalf p.2 + weightMulLp hρ_meas hρ_bdd p.1, weightMulLp hρ_meas hρ_bdd q.1⟫_ℝ := by
    linarith [altCorrectedCalderonForm_sub_correctedCalderonForm
      duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) p q]
  rw [hsplit]
  have ha := abs_add_le
    (correctedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) p q)
    (γ * ⟪ιHalf p.2 + weightMulLp hρ_meas hρ_bdd p.1, weightMulLp hρ_meas hρ_bdd q.1⟫_ℝ)
  linarith [show (C_pair * (max C_V (max C_K (max C_K' C_D)) + 1) + Real.sqrt c_0 + 2) * Np * Nq +
      (Real.sqrt c_0 + c_0) * Np * Nq =
    (C_pair * (max C_V (max C_K (max C_K' C_D)) + 1) + 2 * Real.sqrt c_0 + c_0 + 2) * Np * Nq by
    ring]

/-- Explicit $h$-independent coercivity constant for $\mathcal{A}_h^{(2)}$ (any $c_0 \ge 0$). -/
noncomputable def altCorrectedCoercivityConst
    (c_V c_2D C_one area_min c_gamma_minus h_0 c_0 : ℝ) : ℝ :=
  let κ := 1 / (4 * (c_0 + 1))
  let c_D := hypersingularCoercivityConst c_2D C_one area_min
  min c_V (min (min 1 (κ * (c_gamma_minus / h_0) / 2) * c_D) (min (κ / 2) (1 / 2))) / 4

/-- Positivity of `altCorrectedCoercivityConst` for any $c_0 \ge 0$. -/
theorem altCorrectedCoercivityConst_pos
    {c_V c_2D C_one area_min c_gamma_minus h_0 c_0 : ℝ}
    (hc_V : 0 < c_V) (hc_2D : 0 < c_2D) (harea_pos : 0 < area_min)
    (hc_gamma : 0 < c_gamma_minus) (hh0 : 0 < h_0) (hc_0 : 0 ≤ c_0) :
    0 < altCorrectedCoercivityConst c_V c_2D C_one area_min c_gamma_minus h_0 c_0 := by
  have hc_D := hypersingularCoercivityConst_pos (C_one := C_one) hc_2D harea_pos
  rw [altCorrectedCoercivityConst]
  have hκ : 0 < 1 / (4 * (c_0 + 1)) := by positivity
  have hη : 0 < min 1 ((1 / (4 * (c_0 + 1))) * (c_gamma_minus / h_0) / 2) :=
    lt_min one_pos (by positivity)
  positivity

/-- Coercivity of $\mathcal{A}_h^{(2)}$ for any finite bound $\gamma\delta \le c_0$. -/
theorem altCorrectedCalderonForm_coercive
    (oneHalf : Hhalf) (oneL2 : Lp ℝ 2 μΓh)
    {c_V c_2D C_one area_min c_gamma_minus h_0 : ℝ}
    (hAdj : ∀ (lam : HminusHalf) (v : Hhalf), duality (K' lam) v = duality lam (K v))
    (hc_V : 0 < c_V) (hV_coerc : ∀ lam : HminusHalf, c_V * ‖lam‖ ^ 2 ≤ duality lam (V lam))
    (hone : ιHalf oneHalf = oneL2) (harea_min : area_min ≤ ⟪oneL2, oneL2⟫_ℝ)
    (harea_pos : 0 < area_min) (hC_one : ‖oneHalf‖ ≤ C_one)
    (hDsymm : ∀ w v : Hhalf, duality (D w) v = duality (D v) w)
    (hDone : D oneHalf = 0) (hc_2D : 0 < c_2D)
    (hD_coerc : ∀ w : Hhalf, ⟪oneL2, ιHalf w⟫_ℝ = 0 → c_2D * ‖w‖ ^ 2 ≤ duality (D w) w)
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hc_gamma : 0 < c_gamma_minus) (hh0 : 0 < h_0) (hgamma_lb : c_gamma_minus / h_0 ≤ γ)
    (hδ : 0 ≤ δ) (hc_0 : 0 ≤ c_0) (hγδ : γ * δ ≤ c_0)
    (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    altCorrectedCoercivityConst c_V c_2D C_one area_min c_gamma_minus h_0 c_0 *
      correctedErrorNorm ιMinus ιHalf γ ρ (mu, v) ^ 2 ≤
        altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd)
          (mu, v) (mu, v) := by
  have hγ_pos : 0 < γ := (div_pos hc_gamma hh0).trans_le hgamma_lb
  have henergy := altCorrectedCalderonForm_self duality V K K' D ιMinus ιHalf hAdj
    hρ_meas hρ_nonneg hρ_bdd hγ_pos.le mu v
  set mulρ := weightMulLp hρ_meas hρ_bdd
  set a := Real.sqrt γ * ‖ιHalf v‖; set b := weightedL2Norm μΓh ρ mu
  set u := Real.sqrt γ * ‖ιHalf v + mulρ mu‖
  have hnorm_v : ‖ιHalf v‖ ≤ ‖ιHalf v + mulρ mu‖ + Real.sqrt δ * b := by
    have htri : ‖ιHalf v‖ ≤ ‖ιHalf v + mulρ mu‖ + ‖mulρ mu‖ := by
      calc ‖ιHalf v‖ = ‖(ιHalf v + mulρ mu) - mulρ mu‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖ιHalf v + mulρ mu‖ + ‖mulρ mu‖ := norm_sub_le _ _
    linarith [(weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ mu).2]
  have ha_le : a ≤ u + Real.sqrt c_0 * b := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_v (Real.sqrt_nonneg γ)
    have h2 : Real.sqrt γ * (Real.sqrt δ * b) ≤ Real.sqrt c_0 * b := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_mul hγ_pos.le δ).symm ▸ Real.sqrt_le_sqrt hγδ)
        (weightedL2Norm_nonneg μΓh ρ mu)
    dsimp [a, u]; linarith
  have ha_sq_ub : a ^ 2 ≤ 2 * u ^ 2 + 2 * c_0 * b ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha_le 2
    have h2 : (u + Real.sqrt c_0 * b) ^ 2 ≤ 2 * u ^ 2 + 2 * c_0 * b ^ 2 := by
      have hsq : (Real.sqrt c_0 * b) ^ 2 = c_0 * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_0]
      nlinarith [sq_nonneg (u - Real.sqrt c_0 * b)]
    linarith
  set κ := 1 / (4 * (c_0 + 1)); have hκ_pos : 0 < κ := by positivity
  have hκ_a : κ * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 ≤ u ^ 2 + b ^ 2 := by
    have h1 : κ * 2 ≤ 1 := by
      dsimp [κ]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    have h2 : κ * (2 * c_0) ≤ 1 / 2 := by
      dsimp [κ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hm := mul_le_mul_of_nonneg_left ha_sq_ub hκ_pos.le
    nlinarith [sq_nonneg u, sq_nonneg b]
  have hcore := coercivity_of_energy_split duality V D ιMinus ιHalf ρ (pen := u ^ 2 + b ^ 2)
    hc_V (hypersingularCoercivityConst_pos (C_one := C_one) hc_2D harea_pos) hc_gamma hh0
    hgamma_lb hκ_pos (by positivity) mu v (hV_coerc (ιMinus mu))
    (hypersingular_add_l2_coercive duality D ιHalf oneHalf oneL2
      hone harea_min harea_pos hC_one hDsymm hDone hc_2D hD_coerc v)
    (duality_D_nonneg duality D ιHalf oneHalf oneL2
      hone harea_min harea_pos hDsymm hDone hc_2D hD_coerc v) hκ_a
  rw [altCorrectedCoercivityConst]; linarith

/-- Residual comparison bound between the primary and alternative penalty variants. -/
theorem abs_exactResidual_diff_le
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : γ * δ ≤ c_0)
    (gh rhL2 : Lp ℝ 2 μΓh) (x z : Lp ℝ 2 μΓh × Hhalf)
    (hrem : gh - (ιHalf x.2 + weightMulLp hρ_meas hρ_bdd x.1) = rhL2) :
    |exactResidualOne duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) gh x z -
      exactResidualTwo duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) gh x z| ≤
        Real.sqrt c_0 * (Real.sqrt γ * ‖rhL2‖) * correctedErrorNorm ιMinus ιHalf γ ρ z := by
  have hsub_eq :
      exactResidualOne duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) gh x z -
        exactResidualTwo duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) gh x z =
      γ * ⟪weightMulLp hρ_meas hρ_bdd z.1, rhL2⟫_ℝ := by
    have h1 : -(ιHalf x.2 + weightMulLp hρ_meas hρ_bdd x.1 - gh) = rhL2 := by rw [← hrem]; abel
    rw [← neg_sub, exactResidualTwo_sub_exactResidualOne
      duality V K K' D ιMinus ιHalf γ (weightMulLp hρ_meas hρ_bdd) gh x z,
      ← mul_neg, ← inner_neg_left, h1, real_inner_comm rhL2 _]
  rw [hsub_eq, abs_mul, abs_of_nonneg hγ]
  have hcs := abs_inner_weightMulLp_le hρ_meas hρ_nonneg hρ_le hρ_bdd z.1 rhL2
  have hw := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ rhL2).1
  have hz := weightedL2Norm_fst_le_correctedErrorNorm ιMinus ιHalf γ ρ z
  calc γ * |⟪weightMulLp hρ_meas hρ_bdd z.1, rhL2⟫_ℝ|
    _ ≤ γ * (weightedL2Norm μΓh ρ z.1 * (Real.sqrt δ * ‖rhL2‖)) :=
        mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul_of_nonneg_left hw (weightedL2Norm_nonneg μΓh ρ z.1))) hγ
    _ = Real.sqrt (γ * δ) * (Real.sqrt γ * ‖rhL2‖) * weightedL2Norm μΓh ρ z.1 := by
        rw [Real.sqrt_mul hγ δ]; conv_lhs => rw [← Real.mul_self_sqrt hγ]
        ring
    _ ≤ Real.sqrt c_0 * (Real.sqrt γ * ‖rhL2‖) * correctedErrorNorm ιMinus ιHalf γ ρ z :=
        mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hγδ)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hz
          (weightedL2Norm_nonneg μΓh ρ z.1)
          (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- Exact-solution residual identity for the inconsistent half-coefficient penalty form. -/
theorem halfPenaltyForm_residual_eq
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (x z : Lp ℝ 2 μΓh × Hhalf) :
    BoundaryElement.skewCalderonForm duality V K K' D (ιMinus x.1, x.2) (ιMinus z.1, z.2) +
      halfPenaltyForm ιHalf γ mulρ x z - dirichletLoad ιHalf γ gh z =
        exactResidualOne duality V K K' D ιMinus ιHalf γ mulρ gh x z -
          (1 / 2 : ℝ) * γ * ⟪mulρ x.1, ιHalf z.2⟫_ℝ := by
  rw [halfPenaltyForm_def, exactResidualOne_def, correctedCalderonForm_def]; ring

/-- Upper bound on the half-penalty consistency defect
$\big|-\tfrac{1}{2}\langle \gamma\rho\lambda^\Gamma, v \rangle_{\Gamma_h}\big|$. -/
theorem abs_halfPenaltyForm_residual_le
    (hρ_meas : AEStronglyMeasurable ρ μΓh) (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ) (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (lamΓ : Lp ℝ 2 μΓh) (v : Hhalf) :
    |-(1 / 2 : ℝ) * γ * ⟪weightMulLp hρ_meas hρ_bdd lamΓ, ιHalf v⟫_ℝ| ≤
      (1 / 2 : ℝ) * Real.sqrt γ * δ * ‖lamΓ‖ * (Real.sqrt γ * ‖ιHalf v‖) := by
  rw [show -(1 / 2 : ℝ) * γ * ⟪weightMulLp hρ_meas hρ_bdd lamΓ, ιHalf v⟫_ℝ =
      -(1 / 2 : ℝ) * (γ * ⟪weightMulLp hρ_meas hρ_bdd lamΓ, ιHalf v⟫_ℝ) by ring,
    abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hm := abs_weighted_mixed_pairing_le ιHalf hρ_meas hρ_nonneg hρ_le hρ_bdd hγ hδ lamΓ v
  have hw := (weightedL2Norm_mul_le hρ_meas hρ_nonneg hρ_le hρ_bdd hδ lamΓ).1
  calc (1 / 2 : ℝ) * |γ * ⟪weightMulLp hρ_meas hρ_bdd lamΓ, ιHalf v⟫_ℝ|
    _ ≤ (1 / 2 : ℝ) *
          (Real.sqrt (γ * δ) * (Real.sqrt δ * ‖lamΓ‖) * (Real.sqrt γ * ‖ιHalf v‖)) := by
        have hpos : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (γ * δ) * (Real.sqrt γ * ‖ιHalf v‖) := by
          positivity
        linarith [mul_le_mul_of_nonneg_left hw hpos]
    _ = (1 / 2 : ℝ) * Real.sqrt γ * (Real.sqrt δ * Real.sqrt δ) * ‖lamΓ‖ *
          (Real.sqrt γ * ‖ιHalf v‖) := by rw [Real.sqrt_mul hγ δ]; ring
    _ = (1 / 2 : ℝ) * Real.sqrt γ * δ * ‖lamΓ‖ * (Real.sqrt γ * ‖ιHalf v‖) := by
        rw [Real.mul_self_sqrt hδ]

end StabilityAnalysis

end Papers.arxiv_2609_31555
