module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Papers.arxiv_2602_19510.RecursionAndIFT
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Oracles, Second-Moment Bounds, and Measure Primitives

Second-moment bounds for unbiased bounded-variance gradient oracles (`Fact D.2`), trajectory tube
radii, i.i.d. round sample laws, Hessian approximator measurability, and Fubini/Cauchy-Schwarz
integration primitives for `arXiv:2602.19510v1`.

## Main declarations
* `Papers.arxiv_2602_19510.integrable_norm_gradEst_sq`, `integral_norm_gradEst_sq_eq`,
  `integral_norm_gradEst_sq_le` — **Fact D.2**.
* `Papers.arxiv_2602_19510.stocTubeRadius`, `IsIIDRoundSeq`,
  `stronglyMeasurable_isotropicHessianApprox`, `stronglyMeasurable_exactOptHessian`.
-/

public section
namespace Papers.arxiv_2602_19510

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Gradient BigOperators InnerProductSpace Topology Ring NNReal ENNReal

section SecondMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {Z : Type*} [MeasurableSpace Z]

private lemma oracle_int {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) : Integrable (g θ) ν :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.1 θ
private lemma oracle_mean {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) : ∫ ζ, g θ ζ ∂ν = ∇ f θ :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.1 θ
private lemma oracle_var_int {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) :
    Integrable (fun ζ ↦ ‖g θ ζ - ∇ f θ‖ ^ 2) ν :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.2.1 θ
private lemma oracle_var_le {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) :
    ∫ ζ, ‖g θ ζ - ∇ f θ‖ ^ 2 ∂ν ≤ σ ^ 2 :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.2.2 θ

private lemma integrable_and_eq_norm_gradEst_sq {ν : Measure Z} [IsProbabilityMeasure ν] {σ : ℝ}
    {f : E → ℝ} {gradEst : E → Z → E} (horacle : IsUnbiasedBoundedVarOracle ν σ f gradEst)
    (θ : E) : Integrable (fun ζ ↦ ‖gradEst θ ζ‖ ^ 2) ν ∧
      ∫ ζ, ‖gradEst θ ζ‖ ^ 2 ∂ν = ∫ ζ, ‖gradEst θ ζ - ∇ f θ‖ ^ 2 ∂ν + ‖∇ f θ‖ ^ 2 := by
  have hdiff : Integrable (fun ζ ↦ gradEst θ ζ - ∇ f θ) ν :=
    (oracle_int horacle θ).sub (integrable_const (∇ f θ))
  have hcross_int : Integrable (fun ζ ↦ 2 * ⟪gradEst θ ζ - ∇ f θ, ∇ f θ⟫_ℝ) ν :=
    (((innerSL ℝ (∇ f θ)).integrable_comp hdiff).const_mul 2).congr (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [innerSL_apply_apply, real_inner_comm])
  have hcross0 : ∫ ζ, 2 * ⟪gradEst θ ζ - ∇ f θ, ∇ f θ⟫_ℝ ∂ν = 0 := by
    rw [integral_const_mul, show (fun ζ ↦ ⟪gradEst θ ζ - ∇ f θ, ∇ f θ⟫_ℝ) =
      fun ζ ↦ innerSL ℝ (∇ f θ) (gradEst θ ζ - ∇ f θ) by
        ext; rw [innerSL_apply_apply, real_inner_comm],
      (innerSL ℝ (∇ f θ)).integral_comp_comm hdiff, integral_sub (oracle_int horacle θ)
        (integrable_const _), oracle_mean horacle θ, integral_const, probReal_univ, one_smul,
      sub_self, map_zero, mul_zero]
  have hexp : ∀ ζ, ‖gradEst θ ζ‖ ^ 2 =
      (‖gradEst θ ζ - ∇ f θ‖ ^ 2 + 2 * ⟪gradEst θ ζ - ∇ f θ, ∇ f θ⟫_ℝ) + ‖∇ f θ‖ ^ 2 := fun ζ ↦ by
    have h := norm_add_sq_real (gradEst θ ζ - ∇ f θ) (∇ f θ); rw [sub_add_cancel] at h; linarith
  have hsum1 : Integrable (fun ζ ↦ ‖gradEst θ ζ - ∇ f θ‖ ^ 2 +
      2 * ⟪gradEst θ ζ - ∇ f θ, ∇ f θ⟫_ℝ) ν :=
    (oracle_var_int horacle θ).add hcross_int
  refine ⟨(hsum1.add (integrable_const (‖∇ f θ‖ ^ 2))).congr
    (Eventually.of_forall fun ζ ↦ by simp only [Pi.add_apply]; exact (hexp ζ).symm), ?_⟩
  simp_rw [hexp]
  rw [integral_add hsum1 (integrable_const _), integral_add (oracle_var_int horacle θ) hcross_int,
    hcross0, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Under `IsUnbiasedBoundedVarOracle ν σ f gradEst`, `ζ ↦ ‖gradEst θ ζ‖ ^ 2` is
`ν`-integrable. -/
theorem integrable_norm_gradEst_sq {ν : Measure Z} [IsProbabilityMeasure ν] {σ : ℝ} {f : E → ℝ}
    {gradEst : E → Z → E} (horacle : IsUnbiasedBoundedVarOracle ν σ f gradEst) (θ : E) :
    Integrable (fun ζ ↦ ‖gradEst θ ζ‖ ^ 2) ν := (integrable_and_eq_norm_gradEst_sq horacle θ).1

/-- Orthogonal second-moment decomposition for an unbiased bounded-variance gradient oracle. -/
theorem integral_norm_gradEst_sq_eq {ν : Measure Z} [IsProbabilityMeasure ν] {σ : ℝ} {f : E → ℝ}
    {gradEst : E → Z → E} (horacle : IsUnbiasedBoundedVarOracle ν σ f gradEst) (θ : E) :
    ∫ ζ, ‖gradEst θ ζ‖ ^ 2 ∂ν = ∫ ζ, ‖gradEst θ ζ - ∇ f θ‖ ^ 2 ∂ν + ‖∇ f θ‖ ^ 2 :=
  (integrable_and_eq_norm_gradEst_sq horacle θ).2

/-- **Fact D.2**: if $\|\nabla f(\theta)\| \le G$, then
$\mathbb{E}_\zeta[\|\widetilde{\nabla} f(\theta, \zeta)\|^2] \le G^2 + \sigma^2 =
(\sqrt{G^2 + \sigma^2})^2$. -/
theorem integral_norm_gradEst_sq_le {ν : Measure Z} [IsProbabilityMeasure ν] {σ G : ℝ} {f : E → ℝ}
    {gradEst : E → Z → E} (horacle : IsUnbiasedBoundedVarOracle ν σ f gradEst) {θ : E}
    (hG : ‖∇ f θ‖ ≤ G) : ∫ ζ, ‖gradEst θ ζ‖ ^ 2 ∂ν ≤ G ^ 2 + σ ^ 2 ∧
      G ^ 2 + σ ^ 2 = (Real.sqrt (G ^ 2 + σ ^ 2)) ^ 2 :=
  ⟨by rw [integral_norm_gradEst_sq_eq horacle θ]
      linarith [oracle_var_le horacle θ, pow_le_pow_left₀ (norm_nonneg (∇ f θ)) hG 2],
   (Real.sq_sqrt (by positivity)).symm⟩
end SecondMoment

/-- Sample-path trajectory tube radius
$R_{\mathrm{tube}} = 3 \max(\|\theta_0 - \theta^*(w_0)\|, (2L/\mu + 1) D + 2\sigma/\mu)$. -/
noncomputable def stocTubeRadius {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    (ℓ : Fin m → E → ℝ) (μ L D σ : ℝ) (θ₀ : E) : ℝ :=
  3 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D + 2 * σ / μ)

/-- Definitional unfolding of `stocTubeRadius`. -/
lemma stocTubeRadius_def {E : Type*} [NormedAddCommGroup E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (μ L D σ : ℝ) (θ₀ : E) : stocTubeRadius ℓ μ L D σ θ₀ =
      3 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D + 2 * σ / μ) := by rfl

/-- Sequence `ξ` of i.i.d. round draws with marginal law `roundMeasure ν T`. -/
def IsIIDRoundSeq {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] (ν : Measure Z) (T : ℕ)
    (P : Measure Ω) (ξ : ℕ → Ω → (Fin T → Z) × Z) : Prop :=
  ProbabilityTheory.iIndepFun ξ P ∧ (∀ k : ℕ, Measurable (ξ k)) ∧
    ∀ k : ℕ, Measure.map (ξ k) P = roundMeasure ν T

/-- Definitional unfolding of `IsIIDRoundSeq`. -/
lemma isIIDRoundSeq_def {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] (ν : Measure Z)
    (T : ℕ) (P : Measure Ω) (ξ : ℕ → Ω → (Fin T → Z) × Z) :
    IsIIDRoundSeq ν T P ξ = (ProbabilityTheory.iIndepFun ξ P ∧ (∀ k : ℕ, Measurable (ξ k)) ∧
      ∀ k : ℕ, Measure.map (ξ k) P = roundMeasure ν T) := by rfl

/-- Equivalence characterization of `IsIIDRoundSeq`. -/
@[simp] lemma isIIDRoundSeq_iff {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {ν : Measure Z} {T : ℕ} {P : Measure Ω} {ξ : ℕ → Ω → (Fin T → Z) × Z} :
    IsIIDRoundSeq ν T P ξ ↔ ProbabilityTheory.iIndepFun ξ P ∧ (∀ k : ℕ, Measurable (ξ k)) ∧
      ∀ k : ℕ, Measure.map (ξ k) P = roundMeasure ν T := Iff.rfl

/-- `isotropicHessianApprox γ` is jointly strongly measurable when `γ` is measurable. -/
theorem stronglyMeasurable_isotropicHessianApprox {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {m : ℕ}
    {γ : (Fin m → ℝ) → ℝ} (hγ : Measurable γ) :
    StronglyMeasurable
      (fun p : simplexSet m × E ↦ isotropicHessianApprox (E := E) γ p.1.1 p.2) := by
  simp only [isotropicHessianApprox_apply]; exact Measurable.stronglyMeasurable (by fun_prop)

/-- Under `HasDomainCurvature μ L ℓ`, `exactOptHessian ℓ` is jointly strongly measurable. -/
theorem stronglyMeasurable_exactOptHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {m : ℕ} {μ L : ℝ} {ℓ : Fin m → E → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ) :
    StronglyMeasurable (fun p : simplexSet m × E ↦ exactOptHessian ℓ p.1.1 p.2) := by
  have hθ : Continuous (fun p : simplexSet m × E ↦ thetaStar ℓ p.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp fun w hw ↦
      (differentiableAt_thetaStar hcurv hw).continuousAt.continuousWithinAt).comp continuous_fst
  have hdom := (hasDomainCurvature_iff.mp hcurv).2.2
  have heq : (fun p : simplexSet m × E ↦ exactOptHessian ℓ p.1.1 p.2) =
      fun p ↦ ∑ i : Fin m, p.1.1 i • fderiv ℝ (∇ (ℓ i)) (thetaStar ℓ p.1.1) p.2 := by
    ext p; rw [exactOptHessian_def, fderiv_gradient_trainLoss hcurv p.1.1, sum_apply]
    simp only [smul_apply]
  have hterm : ∀ i : Fin m, Continuous
      (fun p : simplexSet m × E ↦ p.1.1 i • fderiv ℝ (∇ (ℓ i)) (thetaStar ℓ p.1.1) p.2) := fun i ↦
    ((continuous_apply i).comp ((by fun_prop : Continuous (Subtype.val : simplexSet m → _)).comp
      continuous_fst)).smul ((((hdom i).1.gradient_right (by norm_num)).continuous_fderiv
        one_ne_zero |>.comp hθ) |>.clm_apply continuous_snd)
  rw [heq]; exact Continuous.stronglyMeasurable (by fun_prop)

/-- Subtype projection `simplexSet m → Fin m → ℝ` is measurable. -/
lemma measurable_simplex_val {m : ℕ} :
    Measurable (Subtype.val : simplexSet m → Fin m → ℝ) := by fun_prop

/-- A function with an `M`-Lipschitz gradient has continuous gradient. -/
lemma continuous_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℝ} {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad M f g) :
    Continuous g :=
  (lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
    simpa only [Real.coe_toNNReal M h.1] using h.2.2 x y : LipschitzWith (Real.toNNReal M) g)
    |>.continuous

/-- On a nontrivial space under `HasDomainCurvature μ L ℓ`, `η ≤ μ / L ^ 2` ensures
`0 ≤ 1 - η * μ` and `η ≤ 1 / L`. -/
lemma one_sub_mul_mu_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m : ℕ} {μ L : ℝ} {ℓ : Fin m → E → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) : 0 ≤ 1 - η * μ ∧ η ≤ 1 / L := by
  obtain ⟨_, hL, _⟩ := hasDomainCurvature_iff.mp hcurv; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpos := (ContinuousLinearMap.le_def.mp ((smul_one_le_exactOptHessian hcurv hw).trans
    (exactOptHessian_le_smul_one hcurv hw))).inner_nonneg_left v
  rw [← sub_smul, smul_apply, one_apply_eq_self, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hpos
  have hμL : μ ≤ L :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hpos (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have hηL : η ≤ 1 / L := hη.trans (by rw [div_le_div_iff₀ (sq_pos_of_pos hL) hL]; nlinarith)
  exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hμL hη0).trans
    (by simpa only [one_div_mul_cancel hL.ne'] using mul_le_mul_of_nonneg_right hηL hL.le)), hηL⟩

/-- Square root of `A ^ 2 + B ^ 2` upper bound `√x ≤ A + B` for `0 ≤ A`, `0 ≤ B`. -/
lemma sqrt_le_add_of_le_sq_add_sq {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : x ≤ A ^ 2 + B ^ 2) : Real.sqrt x ≤ A + B :=
  (Real.sqrt_le_sqrt (h.trans (by nlinarith [mul_nonneg hA hB]))).trans
    (Real.sqrt_sq (add_nonneg hA hB)).le

/-- Jensen inequality for a probability simplex weight vector `w ∈ simplexSet m`. -/
lemma simplex_sq_sum_le {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplexSet m) (a : Fin m → ℝ) :
    (∑ j : Fin m, w j * a j) ^ 2 ≤ ∑ j : Fin m, w j * (a j) ^ 2 := by
  obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw; set c := ∑ j : Fin m, w j * a j
  have hnn : 0 ≤ ∑ j : Fin m, w j * (a j - c) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (sq_nonneg _)
  have hexp : ∑ j : Fin m, w j * (a j - c) ^ 2 = (∑ j : Fin m, w j * (a j) ^ 2) -
      2 * c * (∑ j : Fin m, w j * a j) + c ^ 2 * (∑ j : Fin m, w j) := by
    simp_rw [show ∀ j, w j * (a j - c) ^ 2 = w j * (a j) ^ 2 - 2 * c * (w j * a j) + c ^ 2 * w j
      from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hw_sum] at hnn; dsimp only [c] at hnn ⊢; nlinarith

/-- `ℓ_1` distance between any two vectors on `simplexSet m` is at most `2`. -/
lemma simplex_l1_sub_le_two {m : ℕ} {w w' : Fin m → ℝ} (hw : w ∈ simplexSet m)
    (hw' : w' ∈ simplexSet m) : ∑ j : Fin m, |w j - w' j| ≤ 2 := by
  obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
  obtain ⟨hw'_nn, hw'_sum⟩ := mem_simplexSet_iff.mp hw'
  exact (Finset.sum_le_sum fun j _ ↦ (abs_sub (w j) (w' j)).trans_eq
    (by rw [abs_of_nonneg (hw_nn j), abs_of_nonneg (hw'_nn j)])).trans_eq
    (by rw [Finset.sum_add_distrib, hw_sum, hw'_sum]; norm_num)

/-- Exponential bound `(1 - x) ^ n ≤ exp(-n * x)` when `0 ≤ 1 - x`. -/
lemma pow_one_sub_le_exp_neg {x : ℝ} (hx : 0 ≤ 1 - x) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) :=
  (pow_le_pow_left₀ hx (by linarith only [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x))
    n).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)

/-- Under `log 9 / (μ * T) ≤ η`, `(1 - η * μ / 2) ^ T ≤ 1 / 3`. -/
lemma pow_one_sub_half_le_third {μ η : ℝ} {T : ℕ} (hμ : 0 < μ) (hT : 0 < T)
    (hq0 : 0 ≤ 1 - η * μ / 2) (hη_low : Real.log 9 / (μ * (T : ℝ)) ≤ η) :
    (1 - η * μ / 2) ^ T ≤ 1 / 3 := by
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hmul := (div_le_iff₀ (mul_pos hμ (Nat.cast_pos.mpr hT))).mp hη_low
  exact (pow_one_sub_le_exp_neg hq0 T).trans ((Real.exp_le_exp.mpr
    (by rw [one_div, Real.log_inv]; linarith only [hlog9, hmul])).trans_eq
      (Real.exp_log (by norm_num)))

/-- Cauchy-Schwarz inequality for Bochner integrals on a measure space. -/
lemma cs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ₀) (hgm : AEStronglyMeasurable g μ₀)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ₀) (hg2 : Integrable (fun x ↦ g x ^ 2) μ₀) :
    Integrable (fun x ↦ f x * g x) μ₀ ∧
      ∫ x, f x * g x ∂μ₀ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ₀) * Real.sqrt (∫ x, g x ^ 2 ∂μ₀) := by
  have hprod : Integrable (fun x ↦ f x * g x) μ₀ :=
    ((hf2.add hg2).div_const 2).mono' (hfm.mul hgm) (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
      nlinarith [sq_nonneg (f x - g x)])
  refine ⟨hprod, ?_⟩
  rcases (integral_nonneg fun x ↦ sq_nonneg (f x)).eq_or_lt with hfa0 | hfa
  · have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp hfa0.symm
    rw [integral_eq_zero_of_ae (hae.mono fun _ hx ↦ by simp [sq_eq_zero_iff.mp hx])]; positivity
  rcases (integral_nonneg fun x ↦ sq_nonneg (g x)).eq_or_lt with hgb0 | hgb
  · have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg2).mp hgb0.symm
    rw [integral_eq_zero_of_ae (hae.mono fun _ hx ↦ by simp [sq_eq_zero_iff.mp hx])]; positivity
  set A := Real.sqrt (∫ x, f x ^ 2 ∂μ₀); set B := Real.sqrt (∫ x, g x ^ 2 ∂μ₀)
  have hAB : 0 < A * B := mul_pos (Real.sqrt_pos.mpr hfa) (Real.sqrt_pos.mpr hgb)
  have hint := integral_mono (hprod.const_mul (2 * (A * B)))
    ((hf2.const_mul (B ^ 2)).add (hg2.const_mul (A ^ 2)))
    (fun x ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (B * f x - A * g x)])
  rw [integral_const_mul, integral_add' (hf2.const_mul _) (hg2.const_mul _), integral_const_mul,
    integral_const_mul, ← Real.sq_sqrt hfa.le, ← Real.sq_sqrt hgb.le] at hint
  nlinarith

/-- Jensen $L^1 \le L^2$ bound for nonnegative functions on a probability space. -/
lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    [IsProbabilityMeasure μ₀] {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : AEStronglyMeasurable f μ₀)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ₀) :
    Integrable f μ₀ ∧ ∫ x, f x ∂μ₀ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ₀) := by
  simpa only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] using
    cs_integral_mul_le hf0 (fun _ ↦ zero_le_one) hfm aestronglyMeasurable_const hf2
      (integrable_const _)

/-- Joint map of independent random variables `(X, Y)` is `MeasurePreserving` onto the product
measure. -/
lemma measurePreserving_prod_of_indepFun {Ω₀ α β : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace α] [MeasurableSpace β] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {νβ : Measure β} {X : Ω₀ → α} {Y : Ω₀ → β} (hXY : X ⟂ᵢ[μ₀] Y)
    (hX : Measurable X) (hY : Measurable Y) (hmapY : Measure.map Y μ₀ = νβ) :
    MeasurePreserving (fun ω ↦ (X ω, Y ω)) μ₀ ((Measure.map X μ₀).prod νβ) where
  measurable := hX.prodMk hY
  map_eq := by rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hmapY]

/-- Almost-everywhere property propagation through independent variables `(X, Y)`. -/
lemma ae_of_indepFun {Ω₀ α β : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    [MeasurableSpace β] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {νβ : Measure β}
    [IsProbabilityMeasure νβ] {X : Ω₀ → α} {Y : Ω₀ → β} (hXY : X ⟂ᵢ[μ₀] Y) (hX : Measurable X)
    (hY : Measurable Y) (hmapY : Measure.map Y μ₀ = νβ) {Q : α × β → Prop}
    (hQ : MeasurableSet {p : α × β | Q p}) (hae : ∀ x : α, ∀ᵐ y ∂νβ, Q (x, y)) :
    ∀ᵐ ω ∂μ₀, Q (X ω, Y ω) := by
  have hmp := measurePreserving_prod_of_indepFun hXY hX hY hmapY
  have : IsProbabilityMeasure (Measure.map X μ₀) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact hmp.quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hQ).mpr (Eventually.of_forall hae))

/-- Disintegration of `∫ Φ (X ω, Y ω) ∂μ₀` into `∫ ∫ Φ (X ω, y) ∂νβ ∂μ₀` when `X ⟂ᵢ Y`. -/
lemma integral_of_indepFun {Ω₀ α β F : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {νβ : Measure β} [IsProbabilityMeasure νβ]
    {X : Ω₀ → α} {Y : Ω₀ → β} (hXY : X ⟂ᵢ[μ₀] Y) (hX : Measurable X) (hY : Measurable Y)
    (hmapY : Measure.map Y μ₀ = νβ) {Φ : α × β → F} (hΦ_meas : StronglyMeasurable Φ)
    (hΦ_y : ∀ x : α, Integrable (fun y ↦ Φ (x, y)) νβ) {M : α → ℝ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ M (X ω)) μ₀) (hΦ_le : ∀ x : α, ∫ y, ‖Φ (x, y)‖ ∂νβ ≤ M x) :
    Integrable (fun ω ↦ Φ (X ω, Y ω)) μ₀ ∧
      ∫ ω, Φ (X ω, Y ω) ∂μ₀ = ∫ ω, (∫ y, Φ (X ω, y) ∂νβ) ∂μ₀ := by
  have hmp := measurePreserving_prod_of_indepFun hXY hX hY hmapY
  have : IsProbabilityMeasure (Measure.map X μ₀) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hM_map := (integrable_map_measure hM_meas.aestronglyMeasurable hX.aemeasurable).mpr hM_int
  have hΦ_prod : Integrable Φ ((Measure.map X μ₀).prod νβ) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
    exact ⟨Eventually.of_forall hΦ_y,
      hM_map.mono' (hΦ_meas.norm.integral_prod_right').aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hΦ_le x)⟩
  exact ⟨hmp.integrable_comp_of_integrable hΦ_prod, by
    rw [← integral_map_of_stronglyMeasurable hmp.measurable hΦ_meas, hmp.map_eq,
      integral_prod Φ hΦ_prod, integral_map_of_stronglyMeasurable hX hΦ_meas.integral_prod_right']⟩

/-- First-coordinate marginal integral over `roundMeasure ν T`. -/
lemma integral_fst_roundMeasure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {T : ℕ} {f : (Fin T → Z) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin T ↦ ν)) :
    ∫ s, f s.1 ∂(roundMeasure ν T) = ∫ ζ, f ζ ∂(Measure.pi fun _ : Fin T ↦ ν) := by
  rw [roundMeasure_def, integral_prod (fun s : (Fin T → Z) × Z ↦ f s.1)
    ((measurePreserving_fst (μ := Measure.pi fun _ : Fin T ↦ ν)
      (ν := ν)).integrable_comp_of_integrable hf)]
  simp [integral_const]

end Papers.arxiv_2602_19510
