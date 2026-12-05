module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07239.Defs
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Papers.arxiv_2605_07239.SubgaussianChaining
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Anchored Uniform Convergence for Smooth Strongly Convex Objectives

Finite-box compactness, empirical-difference sub-Gaussian MGF bounds, quadratic-linear Gaussian
witnesses, and tight anchored uniform convergence sample complexity bounds over $X_R^{(\infty)}$
for $\mu$-strongly convex, $L$-smooth stochastic objectives.

## Main declarations

- `Papers.arxiv_2605_07239.finite_linftyIntBall`: finiteness of the bounded integer box
  $X_R^{(\infty)}$ for $R \ne \infty$.
- `Papers.arxiv_2605_07239.hasSubgaussianMGF_empiricalDiff`: sub-Gaussian increment MGF bound
  for $G(\mathbf{x}; S) = (F_D(\mathbf{x}) - F_D(\mathbf{x}_0)) -
  (F_S(\mathbf{x}) - F_S(\mathbf{x}_0))$.
- `Papers.arxiv_2605_07239.quad_linear_isStronglyConvexSmooth`,
  `Papers.arxiv_2605_07239.quad_offset_mem_scDistributionClass`,
  `Papers.arxiv_2605_07239.quad_linear_mem_scDistributionClass`: $\mu$-strong convexity,
  $L$-smoothness, and $\sigma$-sub-Gaussian increment membership for isotropic Gaussian linear
  tilt objectives $\varphi_0(\mathbf{x}) - \langle z, \mathbf{x} \rangle$.
- `Papers.arxiv_2605_07239.sc_anchoredUC_upper`,
  `Papers.arxiv_2605_07239.sc_anchoredUC_lower`,
  `Papers.arxiv_2605_07239.thm_sc_anchored_uc`: tight anchored uniform convergence sample
  complexity $\Theta((\sigma^2 \lfloor R \rfloor^2 d / \varepsilon^2)(d + \log(1/\delta)))$ over
  $X_R^{(\infty)}$.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Theorem 5.4 (`\label{thm:sc-anchored-uc}`, `L562-573`, `L1416-1496`):
  `sc_anchoredUC_upper`, `sc_anchoredUC_lower`, `thm_sc_anchored_uc`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_07239

/-! ### 1. Finite Integer Box and Empirical Process Increments -/

/-- The bounded integer box $X_R^{(\infty)}$ is finite whenever $R < \infty$. -/
lemma finite_linftyIntBall {d : ℕ} {R : ℝ≥0∞} (hRtop : R ≠ ⊤) :
    (linftyIntBall d R).Finite := by
  let B : Finset ℤ := Finset.Icc (-(⌊R.toReal⌋₊ : ℤ)) (⌊R.toReal⌋₊ : ℤ)
  refine ((Set.Finite.pi' fun _ ↦ B.finite_toSet).image
    fun z : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ)).subset fun x hx ↦ ?_
  rw [mem_linftyIntBall_iff] at hx; choose z hz using hx.2
  refine ⟨z, fun i ↦ ?_, by ext i; exact (hz i).symm⟩
  have hnat : ((z i).natAbs : ℝ) ≤ R.toReal := by
    have habs : |((z i : ℤ) : ℝ)| ≤ R.toReal := by
      simpa [hz i] using (ENNReal.ofReal_le_iff_le_toReal hRtop).mp (hx.1 i)
    rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hle : |z i| ≤ (⌊R.toReal⌋₊ : ℤ) := by
    have h1 := Int.ofNat_le.mpr (Nat.le_floor hnat); rwa [Int.natCast_natAbs] at h1
  simpa [B] using abs_le.mp hle

/-- Sub-Gaussian MGF bound for increments of the anchored empirical process
$G(\mathbf{x}; S) = (F_D(\mathbf{x}) - F_D(\mathbf{x}_0)) -
(F_S(\mathbf{x}) - F_S(\mathbf{x}_0))$. -/
lemma hasSubgaussianMGF_empiricalDiff {d m : ℕ} {Z : Type*} [MeasurableSpace Z]
    (hm : 0 < m) {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {σ : ℝ}
    {D : Measure Z} [IsProbabilityMeasure D]
    (hmeas : ∀ x, Measurable (f x)) (hinc : HasSubgaussianIncrement X f σ D)
    {x₀ x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) (lam : ℝ) :
    let P : Measure (Fin m → Z) := Measure.pi fun _ : Fin m ↦ D
    let G : EuclideanSpace ℝ (Fin d) → (Fin m → Z) → ℝ := fun u S ↦
      (populationLoss f D u - populationLoss f D x₀) -
        (empiricalLoss f S u - empiricalLoss f S x₀)
    Integrable (fun S ↦ Real.exp (lam * (G x S - G y S))) P ∧
      ∫ S, Real.exp (lam * (G x S - G y S)) ∂P ≤
        Real.exp (lam ^ 2 * (σ / √(m : ℝ)) ^ 2 * ‖x - y‖ ^ 2 / 2) := by
  intro P G
  let g : Z → ℝ := fun z ↦ f x z - f y z - populationLoss f D x + populationLoss f D y
  have hg_meas : Measurable g :=
    (((hmeas x).sub (hmeas y)).sub measurable_const).add measurable_const
  let c₀ : ℝ≥0 := Real.toNNReal (σ ^ 2 * ‖x - y‖ ^ 2)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (iIndepFun_pi (μ := fun _ : Fin m ↦ D) fun _ ↦ hg_meas.aemeasurable) (s := Finset.univ)
    fun i _ ↦ HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      (by rw [(measurePreserving_eval (fun _ : Fin m ↦ D) i).map_eq]
          exact (hasSubgaussianIncrement_iff.mp hinc) x hx y hy)
  let α : ℝ := -((m : ℝ)⁻¹)
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let cG : ℝ≥0 := Real.toNNReal ((σ / √(m : ℝ)) ^ 2 * ‖x - y‖ ^ 2)
  have hc_eq : NNReal.mk (α ^ 2) (sq_nonneg α) * ∑ _i : Fin m, c₀ = cG := by
    ext; push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, α, c₀, cG]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      neg_sq, inv_pow, div_pow, Real.sq_sqrt hm_r.le]
    field_simp [hm_r.ne']
  have hG_subg : HasSubgaussianMGF (fun S ↦ G x S - G y S) cG P := by
    refine (hc_eq ▸ hsum.const_mul α).congr (ae_of_all P fun S ↦ ?_)
    dsimp only [α, g, G]
    simp only [empiricalLoss_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_r.ne']; ring
  exact ⟨hG_subg.integrable_exp_mul lam, (hG_subg.mgf_le lam).trans_eq
    (congrArg Real.exp (by rw [Real.coe_toNNReal _ (by positivity)]; ring))⟩

/-! ### 2. Gaussian Lower-Bound Constants and Quadratic-Linear Tilted Families -/

private lemma exists_gaussian_lower_constants :
    ∃ η₀ η₁ : ℝ, 0 < η₀ ∧ 0 < η₁ ∧
      (gaussianReal 0 1).real (Ioo (-η₀) η₀) ≤ 1 / 8 ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
        δ ≤ (gaussianReal 0 1).real (Ioi (η₁ * √(Real.log (1 / δ)))) := by
  refine ⟨1 / 10, 1 / 10, by norm_num, by norm_num, ?_, ?_⟩
  · have hsqrt2pi : (2 : ℝ) < √(2 * Real.pi) :=
      Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
    have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 / 2 := fun x ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg x) two_pos.le))
      have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) two_pos]
        linarith
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]
    have hmono : ∫ x in Ioo (-(1 / 10 : ℝ)) (1 / 10), gaussianPDFReal 0 1 x ≤
        ∫ _ in Ioo (-(1 / 10 : ℝ)) (1 / 10), (1 / 2 : ℝ) :=
      setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
        fun x _ ↦ hpdf_le x
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul] at hmono
    rw [Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun y _ ↦
        gaussianPDFReal_nonneg 0 1 y)]
    linarith
  · intro δ hδ0 hδ1
    let L : ℝ := Real.log (1 / δ)
    have hL_pos : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hδ0).mpr (by linarith)))
    let y : ℝ := (1 / 10 : ℝ) * √L
    have hmills := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ y
    rw [ProbabilityTheory.gaussianQ_eq_measureReal_Ioi] at hmills
    refine le_trans ?_ hmills.le
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsqrt2pi : √(2 * Real.pi) ≤ 13 / 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_d2]
    have hinv_ge : (5 / 13 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith
    have hexp_sq : Real.exp (-(y ^ 2 / 2)) = Real.exp (-L / 200) := by
      congr 1; dsimp [y]; rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
    have hden_le : √(y ^ 2 + 4) + y ≤ 5 / 2 * Real.exp (y ^ 2) := by
      have hrad_tight : √(y ^ 2 + 4) ≤ 2 + y ^ 2 / 4 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (y ^ 2)]
      have hpoly : 2 + y + y ^ 2 / 4 ≤ 5 / 2 * (y ^ 2 + 1) := by
        nlinarith [sq_nonneg (3 / 2 * y - 1 / 3)]
      linarith [Real.add_one_le_exp (y ^ 2)]
    have hinv_exp : (Real.exp (y ^ 2))⁻¹ = Real.exp (-L / 100) := by
      rw [← Real.exp_neg]; congr 1; dsimp [y]; rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
    have hq_lb : (4 / 13 : ℝ) * Real.exp (-3 * L / 200) ≤
        2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) / (√(y ^ 2 + 4) + y) := by
      have hnum : (10 / 13 : ℝ) * Real.exp (-L / 200) ≤
          2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) := by
        rw [hexp_sq]; nlinarith [Real.exp_pos (-L / 200)]
      refine le_trans ?_ (div_le_div₀ (by positivity) hnum (by positivity) hden_le)
      rw [div_eq_mul_inv _ (5 / 2 * Real.exp (y ^ 2)), mul_inv, hinv_exp]
      exact le_of_eq <| by
        rw [show (10 / 13 : ℝ) * Real.exp (-L / 200) * ((5 / 2 : ℝ)⁻¹ * Real.exp (-L / 100)) =
            (4 / 13 : ℝ) * (Real.exp (-L / 200) * Real.exp (-L / 100)) by ring, ← Real.exp_add]
        congr 2; ring
    refine le_trans ?_ hq_lb
    have hexp_13_4 : (13 / 4 : ℝ) ≤ Real.exp (197 * L / 200) := by
      have hexp_4 : (4 : ℝ) ≤ Real.exp L := by
        dsimp [L]; rw [Real.exp_log (one_div_pos.mpr hδ0)]
        exact (le_div_iff₀ hδ0).mpr (by linarith)
      have h4_ge : (13 / 4 : ℝ) ≤ (4 : ℝ) ^ (24 / 25 : ℝ) := by
        have h25 : (13 / 4 : ℝ) ^ (25 : ℝ) ≤ ((4 : ℝ) ^ (24 / 25 : ℝ)) ^ (25 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (24 / 25 : ℝ) * 25 = 24 by norm_num]
          exact_mod_cast (by norm_num : (13 / 4 : ℝ) ^ (25 : ℕ) ≤ (4 : ℝ) ^ (24 : ℕ))
        by_contra! hlt
        linarith [Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hlt
          (by norm_num : (0 : ℝ) < 25)]
      have hr : Real.exp (197 * L / 200) = (Real.exp L) ^ (197 / 200 : ℝ) := by
        rw [← Real.exp_mul, mul_comm L]; congr 1; ring
      exact h4_ge.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans
        ((Real.rpow_le_rpow (by norm_num) hexp_4 (by norm_num)).trans_eq hr.symm))
    have hmul := mul_le_mul_of_nonneg_right hexp_13_4 (Real.exp_pos (-L)).le
    rw [← Real.exp_add, show 197 * L / 200 + -L = -3 * L / 200 by ring] at hmul
    rw [show δ = Real.exp (-L) by
      dsimp [L]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]]
    linarith

/-- The quadratic objective $x \mapsto \frac{\mu}{2} \|x\|_2^2 - \langle z, x \rangle$ is
$\mu$-strongly convex and $L$-smooth whenever $\mu \le L$. -/
lemma quad_linear_isStronglyConvexSmooth {d : ℕ} {μ L : ℝ} (hμL : μ ≤ L)
    (z : EuclideanSpace ℝ (Fin d)) :
    IsStronglyConvexSmooth μ L (fun x ↦ μ / 2 * ‖x‖ ^ 2 - ⟪z, x⟫) := by
  rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]
  have hnorm_conv :=
    TauCeti.convexOn_norm_rpow (E := EuclideanSpace ℝ (Fin d)) (q := 2) one_le_two
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · simp only [smul_eq_mul]
    rw [inner_add_right, inner_smul_right, inner_smul_right]; linarith
  · simp only [smul_eq_mul]
    have hconv_n := hnorm_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul, Real.rpow_two] at hconv_n
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith [sub_nonneg.mpr hμL]

/-- For any deterministic base function $\varphi_0$, mean $\theta$, and scale $\sigma$, the
tilted loss $f(\mathbf{x}; z) = \varphi_0(\mathbf{x}) - \langle z, \mathbf{x} \rangle$ under
$D = \mathcal{N}(\theta, \sigma^2 I_d)$ belongs to `scDistributionClass X f σ`. -/
lemma quad_offset_mem_scDistributionClass {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x z ↦ φ₀ x - ⟪z, x⟫
    let D : Measure (EuclideanSpace ℝ (Fin d)) :=
      multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    D ∈ scDistributionClass X f σ := by
  intro f D
  let S_cov : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_psd : S_cov.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hD_prob : IsProbabilityMeasure D := inferInstance
  have hD_id : ProbabilityTheory.HasGaussianLaw id D :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id
  rw [mem_scDistributionClass_iff]
  refine ⟨hD_prob, fun x ↦ ?_, ?_⟩
  · have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ φ₀ x - ⟪z, x⟫) =
        fun z ↦ φ₀ x - (innerSL ℝ x) z := by ext z; simp [real_inner_comm]
    change Integrable (fun z ↦ φ₀ x - ⟪z, x⟫) D; rw [heq]
    exact (integrable_const _).sub (hD_id.map (innerSL ℝ x)).integrable
  · rw [hasSubgaussianIncrement_iff]
    intro x _ y _
    have hpop (w : EuclideanSpace ℝ (Fin d)) : populationLoss f D w = φ₀ w - ⟪θ, w⟫ := by
      have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, w⟫) = fun z ↦ (innerSL ℝ w) z := by
        ext z; simp [real_inner_comm]
      have hlin : ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, w⟫ ∂D = ⟪θ, w⟫ := by
        rw [heq, (innerSL ℝ w).integral_comp_id_comm hD_id.integrable,
          integral_id_multivariateGaussian]
        simp [real_inner_comm]
      rw [populationLoss_apply, show f w = fun z ↦ φ₀ w - ⟪z, w⟫ from rfl,
        integral_sub (integrable_const _) (heq ▸ (hD_id.map (innerSL ℝ w)).integrable),
        integral_const, probReal_univ, one_smul, hlin]
    have hdiff_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦
        f x z - f y z - populationLoss f D x + populationLoss f D y) =
        fun z ↦ ⟪y - x, z⟫ - ⟪y - x, θ⟫ := by
      ext z; rw [hpop x, hpop y]; dsimp [f]
      rw [inner_sub_left, inner_sub_left, real_inner_comm z x, real_inner_comm z y,
        real_inner_comm θ x, real_inner_comm θ y]; ring
    rw [hdiff_eq]
    let Lmap : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (y - x)
    have hG_law : ProbabilityTheory.HasGaussianLaw Lmap D := hD_id.map Lmap
    have hL_mean : D[Lmap] = ⟪y - x, θ⟫ := by
      rw [Lmap.integral_comp_id_comm hD_id.integrable, integral_id_multivariateGaussian]; rfl
    have hL_var : Var[Lmap; D] = σ ^ 2 * ‖x - y‖ ^ 2 := by
      have hcb := covarianceBilin_multivariateGaussian (μ := θ) hS_psd (y - x) (y - x)
      rw [covarianceBilin_self hD_id.memLp_two, show (fun u ↦ ⟪y - x, u⟫) = Lmap from rfl] at hcb
      rw [hcb]
      simp only [S_cov, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      rw [show (y - x).ofLp ⬝ᵥ (y - x).ofLp = (y - x).ofLp ⬝ᵥ star (y - x).ofLp from rfl,
        ← EuclideanSpace.inner_toLp_toLp, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq,
        norm_sub_rev]
    have hL_law : HasLaw Lmap (gaussianReal D[Lmap] (Real.toNNReal (σ ^ 2 * ‖x - y‖ ^ 2))) D :=
      ⟨hG_law.aemeasurable, by rw [← hL_var]; exact hG_law.map_eq_gaussianReal⟩
    have hsub_law := ProbabilityTheory.gaussianReal_sub_const hL_law D[Lmap]
    rw [sub_self] at hsub_law
    rw [show (fun z ↦ ⟪y - x, z⟫ - ⟪y - x, θ⟫) = fun z ↦ Lmap z - D[Lmap] from by
      ext z; rw [hL_mean]; rfl]
    exact hsub_law.hasSubgaussianMGF_gaussianReal_zero

/-- The centered isotropic Gaussian linear tilt family belongs to `scDistributionClass` over
$X_R^{(\infty)}$. -/
lemma quad_linear_mem_scDistributionClass {d : ℕ} {R : ℝ≥0∞} {μ σ : ℝ} :
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x z ↦ μ / 2 * ‖x‖ ^ 2 - ⟪z, x⟫
    let S_cov : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
    let D₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 S_cov
    D₀ ∈ scDistributionClass (linftyIntBall d R) f σ :=
  quad_offset_mem_scDistributionClass (linftyIntBall d R) (fun x ↦ μ / 2 * ‖x‖ ^ 2) 0 σ

/-! ### 3. Theorem 5.4: Anchored Uniform Convergence Upper and Lower Bounds -/

/-- **Theorem 5.4 (Upper bound)**: For $d \ge 1$,
$1 \le R < \infty$, $0 < \mu \le L$, $\sigma > 0$, $\varepsilon > 0$, and $\delta \in (0, 1)$,
anchored uniform convergence over $X_R^{(\infty)}$ holds at sample size
$m \le \lceil C (\sigma^2 \lfloor R \rfloor^2 d / \varepsilon^2)(d + \log(1/\delta))\rceil$. -/
theorem sc_anchoredUC_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 1 ≤ d → ∀ {R : ℝ≥0∞}, 1 ≤ R → R ≠ ⊤ →
      ∀ {μ L σ : ℝ}, 0 < μ → μ ≤ L → 0 < σ →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
        (∀ x, Measurable (f x)) → (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
        anchoredUCSampleComplexity (linftyIntBall d R) f ε δ
          (scDistributionClass (linftyIntBall d R) f σ) ≤
          Nat.ceil (C * (σ ^ 2 * ((⌊R.toReal⌋₊ : ℝ) ^ 2) * (d : ℝ) / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := subgaussian_euclidean_ball_sup_le
  refine ⟨9 * C₁ ^ 2, by positivity, ?_⟩
  intro d hd R hR1 hRtop μ L σ _hμ _hμL hσ Z _ f hmeas _hf ε δ hε hδ0 hδ1
  let rBox : ℝ := (⌊R.toReal⌋₊ : ℝ)
  have hrBox_ge1 : 1 ≤ rBox := Nat.one_le_cast.mpr <|
    Nat.le_floor (by simpa using ENNReal.toReal_mono hRtop hR1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let m : ℕ := Nat.ceil (9 * C₁ ^ 2 * (σ ^ 2 * rBox ^ 2 * (d : ℝ) / ε ^ 2) *
    ((d : ℝ) + Real.log (1 / δ)))
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  refine anchoredUCSampleComplexity_le_of_isUCSampleSize (isUCSampleSize_iff.mpr ⟨hm_pos, ?_⟩)
  intro D hD
  rw [mem_scDistributionClass_iff] at hD
  obtain ⟨hD_prob, hint, hinc⟩ := hD
  have _ : IsProbabilityMeasure D := hD_prob
  let P : Measure (Fin m → Z) := Measure.pi fun _ : Fin m ↦ D
  let X := linftyIntBall d R
  have hX_fin : X.Finite := finite_linftyIntBall hRtop
  have hX_comp : IsCompact X := hX_fin.isCompact
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := zero_mem_linftyIntBall d R
  have hX_ball : X ⊆ Metric.closedBall 0 (rBox * √(d : ℝ)) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]; rw [mem_linftyIntBall_iff] at hx
    have hcoord (i : Fin d) : |x i| ≤ rBox := by
      obtain ⟨zi, hzi⟩ := hx.2 i
      have habs : |x i| ≤ R.toReal := (ENNReal.ofReal_le_iff_le_toReal hRtop).mp (hx.1 i)
      have hz_abs : |((zi : ℤ) : ℝ)| ≤ R.toReal := by simpa [hzi] using habs
      have hnat : ((zi.natAbs : ℕ) : ℝ) ≤ R.toReal := by
        rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hw : |x i| = (zi.natAbs : ℝ) := by
        rw [hzi, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact hw ▸ Nat.cast_le.mpr (Nat.le_floor hnat)
    have hsq : ‖x‖ ^ 2 ≤ (rBox * √(d : ℝ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, rBox ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; nlinarith [hcoord i, abs_nonneg (x i)]
        _ = rBox ^ 2 * d := by simp [mul_comm]
    exact Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (by positivity))
  let G : X → (Fin m → Z) → ℝ := fun x S ↦
    populationLoss (anchoredLoss f) D x.1 - empiricalLoss (anchoredLoss f) S x.1
  let H : X → (Fin m → Z) → ℝ := fun x S ↦ -G x S
  have hG_meas (x : X) : Measurable (G x) := by
    have hm_emp : Measurable (fun S : Fin m → Z ↦ empiricalLoss (anchoredLoss f) S x.1) := by
      simp only [empiricalLoss_apply, anchoredLoss_apply]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hmeas x.1).sub (hmeas 0)).comp (measurable_pi_apply i))
    exact measurable_const.sub hm_emp
  have _ : Finite X := hX_fin.to_subtype
  have hG0 (S : Fin m → Z) : G ⟨0, h0_mem⟩ S = 0 := by simp [G]
  have hG_eq (x : X) (S : Fin m → Z) : G x S =
      (populationLoss f D x.1 - populationLoss f D 0) -
        (empiricalLoss f S x.1 - empiricalLoss f S 0) := by
    dsimp [G]
    rw [populationLoss_anchoredLoss_eq (hint x.1) (hint 0), empiricalLoss_anchoredLoss_eq]
  have hG_mgf : ∀ x y : X, ∀ lam : ℝ,
      Integrable (fun S ↦ Real.exp (lam * (G x S - G y S))) P ∧
      ∫ S, Real.exp (lam * (G x S - G y S)) ∂P ≤
        Real.exp (lam ^ 2 * (σ / √(m : ℝ)) ^ 2 * ‖x.1 - y.1‖ ^ 2 / 2) := fun x y lam ↦ by
    simpa [hG_eq] using hasSubgaussianMGF_empiricalDiff hm_pos hmeas hinc x.2 y.2 lam
  have hH_mgf : ∀ x y : X, ∀ lam : ℝ,
      Integrable (fun S ↦ Real.exp (lam * (H x S - H y S))) P ∧
      ∫ S, Real.exp (lam * (H x S - H y S)) ∂P ≤
        Real.exp (lam ^ 2 * (σ / √(m : ℝ)) ^ 2 * ‖x.1 - y.1‖ ^ 2 / 2) := fun x y lam ↦ by
    have hsym : (fun S ↦ Real.exp (lam * (H x S - H y S))) =
        fun S ↦ Real.exp ((-lam) * (G x S - G y S)) := by ext S; congr 1; dsimp [H]; ring
    rw [hsym]; simpa [neg_sq] using hG_mgf x y (-lam)
  let t : ℝ := Real.log (2 / δ)
  have ht : 0 < t := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have ha_pos : 0 < σ / √(m : ℝ) := div_pos hσ (Real.sqrt_pos.mpr hm_r)
  have htail_G := hC₁ P (by positivity) ha_pos hX_comp h0_mem hX_ball hG_meas
    (isSeparableProcess_of_finite G P) hG0 hG_mgf ht
  have htail_H := hC₁ P (by positivity) ha_pos hX_comp h0_mem hX_ball (fun x ↦ (hG_meas x).neg)
    (isSeparableProcess_of_finite H P) (fun S ↦ by simp [hG0 S]) hH_mgf ht
  let Bnd : ℝ := C₁ * (σ / √(m : ℝ)) * (rBox * √(d : ℝ)) * (√(d : ℝ) + √t)
  have hmeas_G : MeasurableSet {S : Fin m → Z | ∀ x : X, G x S ≤ Bnd} := by
    rw [show {S : Fin m → Z | ∀ x : X, G x S ≤ Bnd} = ⋂ x : X, {S | G x S ≤ Bnd} by ext; simp]
    exact MeasurableSet.iInter fun x ↦ measurableSet_le (hG_meas x) measurable_const
  have hmeas_H : MeasurableSet {S : Fin m → Z | ∀ x : X, H x S ≤ Bnd} := by
    rw [show {S : Fin m → Z | ∀ x : X, H x S ≤ Bnd} = ⋂ x : X, {S | H x S ≤ Bnd} by ext; simp]
    exact MeasurableSet.iInter fun x ↦ measurableSet_le (hG_meas x).neg measurable_const
  have hexp_t : Real.exp (-t) = δ / 2 := by
    dsimp [t]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hG_bad : P.real {S : Fin m → Z | ∀ x : X, G x S ≤ Bnd}ᶜ ≤ δ / 2 := by
    rw [probReal_compl_eq_one_sub hmeas_G, ← hexp_t]; linarith
  have hH_bad : P.real {S : Fin m → Z | ∀ x : X, H x S ≤ Bnd}ᶜ ≤ δ / 2 := by
    rw [probReal_compl_eq_one_sub hmeas_H, ← hexp_t]
    change 1 - P.real {ω : Fin m → Z | ∀ x : X, (-G x) ω ≤ Bnd} ≤ Real.exp (-t)
    linarith
  have hBnd_le : Bnd ≤ ε := by
    have ht_le : Real.log (2 / δ) ≤ 2 * ((d : ℝ) + Real.log (1 / δ)) := by
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp zero_lt_two).mpr
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
      rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring,
        Real.log_mul two_ne_zero (one_div_pos.mpr hδ0).ne']
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hrt_le : √(d : ℝ) + √t ≤ 3 * √((d : ℝ) + Real.log (1 / δ)) := by
      have h1 : √(d : ℝ) ≤ √((d : ℝ) + Real.log (1 / δ)) := Real.sqrt_le_sqrt (by linarith)
      have h2 : √t ≤ 2 * √((d : ℝ) + Real.log (1 / δ)) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; linarith
      linarith
    have hBnd_sq : Bnd ^ 2 ≤ ε ^ 2 := by
      have hm_ge : 9 * C₁ ^ 2 * (σ ^ 2 * rBox ^ 2 * (d : ℝ) / ε ^ 2) *
          ((d : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ) := Nat.le_ceil _
      have hm_mul := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg ε)
      have hlhs : Bnd ≤
          3 * C₁ * σ * rBox * √(d : ℝ) * √((d : ℝ) + Real.log (1 / δ)) / √(m : ℝ) := by
        dsimp [Bnd]
        calc C₁ * (σ / √(m : ℝ)) * (rBox * √(d : ℝ)) * (√(d : ℝ) + √t)
            ≤ C₁ * (σ / √(m : ℝ)) * (rBox * √(d : ℝ)) * (3 * √((d : ℝ) + Real.log (1 / δ))) := by
              gcongr
          _ = 3 * C₁ * σ * rBox * √(d : ℝ) * √((d : ℝ) + Real.log (1 / δ)) / √(m : ℝ) := by ring
      have hsq2 :
          (3 * C₁ * σ * rBox * √(d : ℝ) * √((d : ℝ) + Real.log (1 / δ)) / √(m : ℝ)) ^ 2 =
          9 * C₁ ^ 2 * (σ ^ 2 * rBox ^ 2 * (d : ℝ)) * ((d : ℝ) + Real.log (1 / δ)) / (m : ℝ) := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (by positivity), Real.sq_sqrt hm_r.le]
        ring
      have hsq1' := (pow_le_pow_left₀ (by positivity) hlhs 2).trans_eq hsq2
      rw [le_div_iff₀ hm_r] at hsq1'
      have hmul' : 9 * C₁ ^ 2 * (σ ^ 2 * rBox ^ 2 * (d : ℝ)) * ((d : ℝ) + Real.log (1 / δ)) ≤
          (m : ℝ) * ε ^ 2 := by
        linarith [show 9 * C₁ ^ 2 * (σ ^ 2 * rBox ^ 2 * (d : ℝ) / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ)) * ε ^ 2 =
            9 * C₁ ^ 2 * (σ ^ 2 * rBox ^ 2 * (d : ℝ)) * ((d : ℝ) + Real.log (1 / δ)) by
          field_simp [hε.ne']]
      nlinarith [mul_le_mul_of_nonneg_right (hsq1'.trans hmul') (inv_nonneg.mpr hm_r.le),
        mul_inv_cancel₀ hm_r.ne']
    nlinarith [sq_nonneg (ε - Bnd), hε]
  have hinter_sub : ({S : Fin m → Z | ∀ x : X, G x S ≤ Bnd} ∩
      {S : Fin m → Z | ∀ x : X, H x S ≤ Bnd}) ⊆
      {S : Fin m → Z | ∀ x ∈ X, |populationLoss (anchoredLoss f) D x -
        empiricalLoss (anchoredLoss f) S x| ≤ ε} := by
    rintro S ⟨hGS, hHS⟩ x hx
    exact (abs_le.mpr ⟨by linarith [hHS ⟨x, hx⟩], by linarith [hGS ⟨x, hx⟩]⟩).trans hBnd_le
  have hcomp : P.real ({S : Fin m → Z | ∀ x : X, G x S ≤ Bnd} ∩
      {S : Fin m → Z | ∀ x : X, H x S ≤ Bnd})ᶜ ≤ δ := by
    rw [show ({S : Fin m → Z | ∀ x : X, G x S ≤ Bnd} ∩
        {S : Fin m → Z | ∀ x : X, H x S ≤ Bnd})ᶜ =
        {S : Fin m → Z | ∀ x : X, G x S ≤ Bnd}ᶜ ∪ {S : Fin m → Z | ∀ x : X, H x S ≤ Bnd}ᶜ by
      ext; simp]
    exact (measureReal_union_le _ _).trans (by linarith)
  rw [probReal_compl_eq_one_sub (hmeas_G.inter hmeas_H)] at hcomp
  exact (by linarith : 1 - δ ≤ _).trans (measureReal_mono hinter_sub)

/-- **Theorem 5.4 (Lower bound)**: There is an absolute constant
$c > 0$ such that for every $d \ge 1$ and $1 \le R < \infty$, there exists a $\mu$-strongly
convex, $L$-smooth loss map $f$ on $\mathbb{R}^d \times \mathbb{R}^d$ for which every valid
anchored uniform convergence sample size over $X_R^{(\infty)}$ and
$\mathfrak{D}_{\mu,L,\sigma}^{\mathrm{sc}}$ satisfies
$m_{X_R^{(\infty)}}^{\mathrm{a-UC}}(\varepsilon, \delta; \mathfrak{D}) \ge
c (\sigma^2 \lfloor R \rfloor^2 d / \varepsilon^2)(d + \log(1/\delta))$ for $\varepsilon > 0$
and $0 < \delta \le 1/4$. -/
theorem sc_anchoredUC_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℕ}, 1 ≤ d → ∀ {R : ℝ≥0∞}, 1 ≤ R → R ≠ ⊤ →
      ∀ {μ L σ : ℝ}, 0 < μ → μ ≤ L → 0 < σ →
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x, Measurable (f x)) ∧ (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) ∧
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 / 4 →
          ENNReal.ofReal (c * (σ ^ 2 * ((⌊R.toReal⌋₊ : ℝ) ^ 2) * (d : ℝ) / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ))) ≤
            (anchoredUCSampleComplexity (linftyIntBall d R) f ε δ
              (scDistributionClass (linftyIntBall d R) f σ) : ℝ≥0∞) := by
  obtain ⟨η₀, η₁, hη₀_pos, hη₁_pos, hη₀_tail, hη₁_tail⟩ := exists_gaussian_lower_constants
  let c₀ : ℝ := min (η₀ ^ 2 / 4) (η₁ ^ 2)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro d hd R hR1 hRtop μ L σ _hμ hμL hσ
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x z ↦ μ / 2 * ‖x‖ ^ 2 - ⟪z, x⟫
  have hf_meas (x : EuclideanSpace ℝ (Fin d)) : Measurable (f x) :=
    measurable_const.sub (Continuous.inner continuous_id continuous_const).measurable
  refine ⟨f, hf_meas, quad_linear_isStronglyConvexSmooth hμL, ?_⟩
  intro ε δ hε hδ0 hδ1
  rw [ofReal_le_anchoredUCSampleComplexity_iff]
  intro m hm_uc
  rw [isUCSampleSize_iff] at hm_uc
  obtain ⟨hm_pos, hm_prob⟩ := hm_uc
  let S_cov : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_psd : S_cov.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let D₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 S_cov
  have hD₀_prob : IsProbabilityMeasure D₀ := inferInstance
  have hD₀_id : ProbabilityTheory.HasGaussianLaw id D₀ :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id
  have hm_good := hm_prob D₀ (quad_linear_mem_scDistributionClass (R := R) (μ := μ) (σ := σ))
  let P : Measure (Fin m → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin m ↦ D₀
  let rBox : ℝ := (⌊R.toReal⌋₊ : ℝ)
  have hrBox_ge1 : 1 ≤ rBox := Nat.one_le_cast.mpr <|
    Nat.le_floor (by simpa using ENNReal.toReal_mono hRtop hR1)
  let Zbar : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun S ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, S i
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hf0 (z : EuclideanSpace ℝ (Fin d)) : f 0 z = 0 := by simp [f]
  have hpop_bar (x : EuclideanSpace ℝ (Fin d)) :
      populationLoss (anchoredLoss f) D₀ x = μ / 2 * ‖x‖ ^ 2 := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, x⟫) = fun z ↦ (innerSL ℝ x) z := by
      ext z; simp [real_inner_comm]
    have hint_in : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, x⟫) D₀ := by
      rw [heq]; exact (hD₀_id.map (innerSL ℝ x)).integrable
    have hlin : ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, x⟫ ∂D₀ = 0 := by
      rw [heq, (innerSL ℝ x).integral_comp_id_comm hD₀_id.integrable,
        integral_id_multivariateGaussian, map_zero]
    simp only [populationLoss_apply, anchoredLoss_apply, f, hf0, sub_zero]
    rw [integral_sub (integrable_const _) hint_in, integral_const, probReal_univ, one_smul, hlin,
      sub_zero]
  have hdev_eq (S : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
      populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x =
        ⟪Zbar S, x⟫ := by
    rw [hpop_bar x]
    simp only [empiricalLoss_apply, anchoredLoss_apply, f, hf0, sub_zero, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hm_r.ne', ← sum_inner, Zbar, real_inner_smul_left]; ring
  have hsup_eq (S : Fin m → EuclideanSpace ℝ (Fin d)) :
      (∀ x ∈ linftyIntBall d R,
        |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε) →
      rBox * ∑ j : Fin d, |Zbar S j| ≤ ε := by
    intro hS
    let xS : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ if 0 ≤ Zbar S j then rBox else -rBox
    have hxS_mem : xS ∈ linftyIntBall d R := by
      rw [mem_linftyIntBall_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have habs : |xS j| = rBox := by
          simp only [xS]; split_ifs <;> simp [abs_of_nonneg (zero_le_one.trans hrBox_ge1)]
        rw [habs]
        exact (ENNReal.ofReal_le_iff_le_toReal hRtop).mpr (Nat.floor_le ENNReal.toReal_nonneg)
      · simp only [xS]; split_ifs
        · exact ⟨(⌊R.toReal⌋₊ : ℤ), by simp [rBox]⟩
        · exact ⟨-(⌊R.toReal⌋₊ : ℤ), by simp [rBox]⟩
    have hval := hS xS hxS_mem
    rw [hdev_eq S xS, PiLp.inner_apply] at hval
    have hsum_eq : ∑ j : Fin d, inner ℝ (Zbar S j) (xS j) = rBox * ∑ j : Fin d, |Zbar S j| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, xS]
      split_ifs with hpos
      · simp [abs_of_nonneg hpos]
      · simp [abs_of_neg (not_le.mp hpos)]
    rw [hsum_eq, abs_of_nonneg (by positivity)] at hval; exact hval
  let X_coord : Fin d → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun j S ↦ (√(m : ℝ) / σ) * Zbar S j
  have hX_meas (j : Fin d) : Measurable (X_coord j) := by
    refine measurable_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp ?_)
    exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_smul (m : ℝ)⁻¹
  have hX_gauss : ProbabilityTheory.HasGaussianLaw (fun S j ↦ X_coord j S) P := by
    let Tmap : (Fin m → EuclideanSpace ℝ (Fin d)) →L[ℝ] (Fin d → ℝ) :=
      { toLinearMap :=
          { toFun := fun S j ↦ (√(m : ℝ) / σ) * Zbar S j
            map_add' := fun S₁ S₂ ↦ by
              ext j; simp [Zbar, Finset.sum_add_distrib, smul_add, mul_add]
            map_smul' := fun c S ↦ by
              ext j; simp only [Zbar, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
                ← Finset.smul_sum, RingHom.id_apply]; ring }
        cont := continuous_pi fun j ↦ continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
            (continuous_const_smul _ |>.comp
              (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i))) }
    have hPi_law : ProbabilityTheory.HasGaussianLaw
        (fun S : Fin m → EuclideanSpace ℝ (Fin d) ↦ S) P :=
      ProbabilityTheory.iIndepFun.hasGaussianLaw
        (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, by
          rw [(measurePreserving_eval (fun _ : Fin m ↦ D₀) i).map_eq]; infer_instance⟩)
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    exact hPi_law.map Tmap
  have hfun (l : Fin d) :
      X_coord l = fun S ↦ (√(m : ℝ) / σ * (m : ℝ)⁻¹) * ∑ i : Fin m, S i l := by
    ext S; simp [X_coord, Zbar, Finset.sum_apply, mul_assoc]
  have hmp (i : Fin m) := measurePreserving_eval (fun _ : Fin m ↦ D₀) i
  have hmem2 (l : Fin d) (i : Fin m) :
      MemLp (fun S : Fin m → EuclideanSpace ℝ (Fin d) ↦ S i l) 2 P :=
    (hD₀_id.map (EuclideanSpace.proj l)).memLp_two.comp_measurePreserving (hmp i)
  have hX_coord_law (j : Fin d) : HasLaw (X_coord j) (gaussianReal 0 1) P := by
    have hm_coord_mean : P[X_coord j] = 0 := by
      have hint_i_val (i : Fin m) : ∫ S : Fin m → EuclideanSpace ℝ (Fin d), S i j ∂P = 0 := by
        have hcomp := MeasureTheory.integral_map (μ := P) (measurable_pi_apply i).aemeasurable
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).aestronglyMeasurable
        rw [(hmp i).map_eq, TauCeti.Probability.integral_eval_multivariateGaussian] at hcomp
        simpa using hcomp.symm
      rw [hfun, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ (hmem2 j i).integrable one_le_two]
      simp [hint_i_val]
    have hX_ind : iIndepFun (fun i (S : Fin m → EuclideanSpace ℝ (Fin d)) ↦ S i j) P :=
      (iIndepFun_pi (μ := fun _ : Fin m ↦ D₀) fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ z ↦ z j) fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable
    have hX_var_i (i : Fin m) :
        Var[fun S : Fin m → EuclideanSpace ℝ (Fin d) ↦ S i j; P] = σ ^ 2 := by
      have hv := (hmp i).variance_fun_comp (f := fun z : EuclideanSpace ℝ (Fin d) ↦ z j)
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.aemeasurable
      change Var[fun S : Fin m → EuclideanSpace ℝ (Fin d) ↦ S i j; P] = _ at hv
      rw [hv, variance_eval_multivariateGaussian hS_psd]; simp [S_cov]
    have hX_var : Var[X_coord j; P] = 1 := by
      have hsum_eq : (fun S : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin m, S i j) =
          ∑ i : Fin m, fun S ↦ S i j := by ext S; simp
      rw [hfun, variance_const_mul, hsum_eq, IndepFun.variance_sum (fun i _ ↦ hmem2 j i)
        (fun i _ k _ hik ↦ hX_ind.indepFun hik)]
      simp_rw [hX_var_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow, div_pow, Real.sq_sqrt hm_r.le]
      field_simp [hm_r.ne', hσ.ne']
    have hmap := (hX_gauss.eval j).map_eq_gaussianReal
    rw [hm_coord_mean, hX_var, Real.toNNReal_one] at hmap
    exact ⟨(hX_meas j).aemeasurable, hmap⟩
  have hX_indep : iIndepFun X_coord P := by
    refine hX_gauss.iIndepFun_of_covariance_eq_zero fun j k hjk ↦ ?_
    rw [hfun j, hfun k, covariance_const_mul_left, covariance_const_mul_right]
    have hcov_sum :
        cov[fun S ↦ ∑ i : Fin m, S i j, fun S ↦ ∑ i' : Fin m, S i' k; P] = 0 := by
      have hi_ind := iIndepFun_pi (μ := fun _ : Fin m ↦ D₀) fun _ ↦ measurable_id.aemeasurable
      rw [covariance_fun_sum_fun_sum (hmem2 j) (hmem2 k)]
      refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
      by_cases hi12 : i₁ = i₂
      · subst hi12
        have heq : cov[fun S : Fin m → EuclideanSpace ℝ (Fin d) ↦ S i₁ j,
            fun S ↦ S i₁ k; P] = cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z j,
              fun z ↦ z k; D₀] := by
          have := covariance_map_fun (μ := P) (Z := Function.eval i₁)
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).aestronglyMeasurable
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable
            (measurable_pi_apply i₁).aemeasurable
          rw [(hmp i₁).map_eq] at this; exact this.symm
        rw [heq, covariance_eval_multivariateGaussian hS_psd]
        simp [S_cov, Matrix.one_apply_ne hjk]
      · exact (hi_ind.indepFun hi12 |>.comp
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable).covariance_eq_zero
          (hmem2 j i₁) (hmem2 k i₂)
    rw [hcov_sum, mul_zero, mul_zero]
  have hnorm1 (S : Fin m → EuclideanSpace ℝ (Fin d)) :
      rBox * ∑ j : Fin d, |Zbar S j| = (σ * rBox / √(m : ℝ)) * ∑ j : Fin d, |X_coord j S| := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [X_coord]; rw [abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.mpr hm_r) hσ)]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr hm_r).ne']
  have h_not_good (B : ℝ) (hB : 0 ≤ B) (hm_lt_B : (m : ℝ) < (σ * rBox * B / ε) ^ 2)
      {S : Fin m → EuclideanSpace ℝ (Fin d)} (hl1 : B < ∑ j : Fin d, |X_coord j S|) :
      ¬ ∀ x ∈ linftyIntBall d R,
        |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε := by
    intro hS
    have hsq_lt : ε ^ 2 < (σ * rBox * B / √(m : ℝ)) ^ 2 := by
      have hm_mul := mul_lt_mul_of_pos_right hm_lt_B (sq_pos_of_pos hε)
      rw [div_pow, mul_pow] at hm_mul ⊢; rw [Real.sq_sqrt hm_r.le, lt_div_iff₀ hm_r]
      linarith [show (σ * rBox) ^ 2 * B ^ 2 / ε ^ 2 * ε ^ 2 = (σ * rBox) ^ 2 * B ^ 2 by
        field_simp [hε.ne']]
    have hrt : ε < (σ * rBox / √(m : ℝ)) * B := by
      have h1 : ε < (σ * rBox * B) / √(m : ℝ) := by
        by_contra! hle
        exact absurd (pow_le_pow_left₀ (by positivity) hle 2) (not_le.mpr hsq_lt)
      exact h1.trans_eq (by ring)
    have heps_lt : ε < rBox * ∑ j : Fin d, |Zbar S j| := by
      rw [hnorm1 S]; exact hrt.trans (mul_lt_mul_of_pos_left hl1 (by positivity))
    exact not_le.mpr heps_lt (hsup_eq S hS)
  have hm_dim : η₀ ^ 2 / 4 * (σ ^ 2 * rBox ^ 2 * (d : ℝ) ^ 2 / ε ^ 2) ≤ (m : ℝ) := by
    by_contra! hm_lt
    let smallCount : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun S ↦ ∑ j : Fin d, if |X_coord j S| < η₀ then (1 : ℝ) else 0
    have hsm_meas : Measurable smallCount := Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_lt (continuous_abs.measurable.comp (hX_meas j)) measurable_const)
      measurable_const measurable_const
    have hsm_int : Integrable smallCount P :=
      Integrable.of_bound hsm_meas.aestronglyMeasurable d <| ae_of_all P fun S ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
        exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
          split_ifs <;> norm_num).trans_eq (by simp)
    have hsm_exp : ∫ S, smallCount S ∂P ≤ (d : ℝ) / 8 := by
      have hterm (j : Fin d) : ∫ S, (if |X_coord j S| < η₀ then (1 : ℝ) else 0) ∂P ≤ 1 / 8 := by
        have hind : (fun S ↦ if |X_coord j S| < η₀ then (1 : ℝ) else 0) =
            (X_coord j ⁻¹' Ioo (-η₀) η₀).indicator 1 := by ext S; simp [Set.indicator, abs_lt]
        rw [hind, integral_indicator_one ((hX_meas j) measurableSet_Ioo), Measure.real_def,
          ← Measure.map_apply (hX_meas j) measurableSet_Ioo, (hX_coord_law j).map_eq,
          ← Measure.real_def]
        exact hη₀_tail
      have hint_t (j : Fin d) :
          Integrable (fun S ↦ if |X_coord j S| < η₀ then (1 : ℝ) else 0) P :=
        Integrable.of_bound (Measurable.ite
          (measurableSet_lt (continuous_abs.measurable.comp (hX_meas j)) measurable_const)
          measurable_const measurable_const).aestronglyMeasurable 1
          (ae_of_all P fun _ ↦ by split_ifs <;> norm_num)
      change ∫ S, (∑ j : Fin d, if |X_coord j S| < η₀ then (1 : ℝ) else 0) ∂P ≤ (d : ℝ) / 8
      rw [integral_finsetSum _ fun j _ ↦ hint_t j]
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp [div_eq_mul_inv])
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hbad_small : P.real {S | (d : ℝ) / 2 ≤ smallCount S} ≤ 1 / 4 := by
      have h1 := (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hsm_int ((d : ℝ) / 2)).trans
        hsm_exp
      nlinarith
    have hgood_sub : {S : Fin m → EuclideanSpace ℝ (Fin d) | ∀ x ∈ linftyIntBall d R,
        |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε} ⊆
        {S | (d : ℝ) / 2 ≤ smallCount S} := by
      intro S hS; by_contra hsm_lt
      have hsm_lt' : smallCount S < (d : ℝ) / 2 := not_le.mp hsm_lt
      have htot : smallCount S + ∑ j : Fin d, (if η₀ ≤ |X_coord j S| then (1 : ℝ) else 0) =
          (d : ℝ) := by
        dsimp only [smallCount]
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin d, ((if |X_coord j S| < η₀ then (1 : ℝ) else 0) +
              if η₀ ≤ |X_coord j S| then (1 : ℝ) else 0)
            = ∑ _j : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
                by_cases h : |X_coord j S| < η₀
                · simp [h, not_le.mpr h]
                · simp [h, le_of_not_gt h]
          _ = (d : ℝ) := by simp
      have hbig : (d : ℝ) / 2 < ∑ j : Fin d, if η₀ ≤ |X_coord j S| then (1 : ℝ) else 0 := by
        linarith
      have hl1 : η₀ * ((d : ℝ) / 2) < ∑ j : Fin d, |X_coord j S| := by
        have h1 : ∑ j : Fin d, (if η₀ ≤ |X_coord j S| then η₀ else 0) ≤
            ∑ j : Fin d, |X_coord j S| :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs with h <;> [exact h; exact abs_nonneg _]
        have h2 : ∑ j : Fin d, (if η₀ ≤ |X_coord j S| then η₀ else 0) =
            η₀ * ∑ j : Fin d, if η₀ ≤ |X_coord j S| then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        nlinarith [mul_lt_mul_of_pos_left hbig hη₀_pos]
      exact h_not_good (η₀ * ((d : ℝ) / 2)) (by positivity) (by convert hm_lt using 1; ring)
        hl1 hS
    linarith [hm_good.trans ((measureReal_mono hgood_sub).trans hbad_small)]
  have hm_conf :
      η₁ ^ 2 * (σ ^ 2 * rBox ^ 2 * (d : ℝ) * Real.log (1 / δ) / ε ^ 2) ≤ (m : ℝ) := by
    by_contra! hm_lt
    let Ysum : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun S ↦ (√(d : ℝ))⁻¹ * ∑ j : Fin d, X_coord j S
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hY_meas : Measurable Ysum :=
      measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hX_meas j)
    have hY_law : HasLaw Ysum (gaussianReal 0 1) P := by
      have hY_gauss : ProbabilityTheory.HasGaussianLaw Ysum P := by
        convert (ProbabilityTheory.iIndepFun.hasGaussianLaw_sum
          (fun j ↦ (hX_coord_law j).hasGaussianLaw) hX_indep).smul (√(d : ℝ))⁻¹ using 1
        ext S; simp [Ysum]
      have hY_mean : P[Ysum] = 0 := by
        have hj0 (j : Fin d) : ∫ S, X_coord j S ∂P = 0 := by
          rw [(hX_coord_law j).integral_eq, integral_id_gaussianReal]
        rw [show Ysum = fun S ↦ (√(d : ℝ))⁻¹ * ∑ j : Fin d, X_coord j S from rfl,
          integral_const_mul,
          integral_finsetSum _ fun j _ ↦ (hX_coord_law j).hasGaussianLaw.integrable]
        simp [hj0]
      have hY_var : Var[Ysum; P] = 1 := by
        have hv_j (j : Fin d) : Var[X_coord j; P] = 1 := by
          have := ((hX_coord_law j).measurePreserving (hX_meas j)).variance_fun_comp
            (f := id) measurable_id.aemeasurable
          change Var[X_coord j; P] = _ at this
          rw [this]; exact variance_id_gaussianReal
        rw [show Ysum = (√(d : ℝ))⁻¹ • ∑ j : Fin d, X_coord j by ext S; simp [Ysum],
          variance_smul,
          IndepFun.variance_sum (fun j _ ↦ (hX_coord_law j).hasGaussianLaw.memLp_two)
            (fun j _ k _ hjk ↦ hX_indep.indepFun hjk)]
        simp_rw [hv_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, inv_pow, Real.sq_sqrt hd_pos.le]
        exact inv_mul_cancel₀ hd_pos.ne'
      have hmap := hY_gauss.map_eq_gaussianReal
      rw [hY_mean, hY_var, Real.toNNReal_one] at hmap
      exact ⟨hY_meas.aemeasurable, hmap⟩
    let thresh : ℝ := η₁ * √(Real.log (1 / δ))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have htail_g {W : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} (hWm : Measurable W)
        (hWl : HasLaw W (gaussianReal 0 1) P) : δ ≤ P.real {S | thresh < W S} := by
      rw [show {S | thresh < W S} = W ⁻¹' Ioi thresh from rfl, Measure.real_def,
        ← Measure.map_apply hWm measurableSet_Ioi, hWl.map_eq, ← Measure.real_def]
      exact hη₁_tail hδ0 hδ1
    have hneg_law : HasLaw (-Ysum) (gaussianReal 0 1) P := by
      simpa using ProbabilityTheory.gaussianReal_neg hY_law
    have hdisj : Disjoint {S | thresh < Ysum S} {S | thresh < -Ysum S} :=
      disjoint_left.mpr fun S (h1 : thresh < Ysum S) (h2 : thresh < -Ysum S) ↦ by
        linarith [mul_nonneg hη₁_pos.le (Real.sqrt_nonneg (Real.log (1 / δ)))]
    have hbad_prob : 2 * δ ≤ P.real {S | thresh < |Ysum S|} := by
      have hsub : {S | thresh < Ysum S} ∪ {S | thresh < -Ysum S} ⊆ {S | thresh < |Ysum S|} := by
        rintro S (h | h)
        · exact lt_of_lt_of_le (by simpa using h) (le_abs_self _)
        · exact lt_of_lt_of_le (by simpa using h) (neg_le_abs _)
      have hun := measureReal_union (μ := P) hdisj (hY_meas.neg measurableSet_Ioi)
      have hp := htail_g hY_meas hY_law
      have hn := htail_g hY_meas.neg hneg_law
      change δ ≤ P.real {S | thresh < -Ysum S} at hn
      exact (by linarith : 2 * δ ≤ _).trans (hun.symm.trans_le (measureReal_mono hsub))
    have hbad_sub : {S | thresh < |Ysum S|} ⊆ {S : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ x ∈ linftyIntBall d R,
          |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε}ᶜ := by
      intro S hS hgood
      have hl1 : √(d : ℝ) * thresh < ∑ j : Fin d, |X_coord j S| := by
        have h1 := mul_lt_mul_of_pos_left hS (Real.sqrt_pos.mpr hd_pos)
        have h2 : √(d : ℝ) * |Ysum S| = |∑ j : Fin d, X_coord j S| := by
          dsimp [Ysum]
          rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hd_pos)), ← mul_assoc,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]
        exact h1.trans_le (h2.symm ▸ Finset.abs_sum_le_sum_abs _ _)
      have hm_lt_B : (m : ℝ) < (σ * rBox * (√(d : ℝ) * thresh) / ε) ^ 2 := by
        refine lt_of_lt_of_eq hm_lt ?_; dsimp [thresh]
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le,
          Real.sq_sqrt hlog_nn]; ring
      exact h_not_good (√(d : ℝ) * thresh) (by positivity) hm_lt_B hl1 hgood
    have hgood_meas : MeasurableSet {S : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ x ∈ linftyIntBall d R,
          |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε} := by
      rw [show {S : Fin m → EuclideanSpace ℝ (Fin d) | ∀ x ∈ linftyIntBall d R,
          |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε} =
          ⋂ x ∈ linftyIntBall d R, {S |
            |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε} by
        ext; simp]
      refine MeasurableSet.biInter (finite_linftyIntBall hRtop).countable fun x _ ↦
        measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub ?_)) measurable_const
      simp only [empiricalLoss_apply, anchoredLoss_apply]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hf_meas x).sub (hf_meas 0)).comp (measurable_pi_apply i))
    have hcompl_le : 2 * δ ≤ 1 - P.real {S : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ x ∈ linftyIntBall d R,
          |populationLoss (anchoredLoss f) D₀ x - empiricalLoss (anchoredLoss f) S x| ≤ ε} := by
      rw [← probReal_compl_eq_one_sub hgood_meas]
      exact hbad_prob.trans (measureReal_mono hbad_sub)
    linarith
  have hm_dim' : c₀ * (σ ^ 2 * rBox ^ 2 * (d : ℝ) ^ 2 / ε ^ 2) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hm_dim
  have hm_conf' : c₀ * (σ ^ 2 * rBox ^ 2 * (d : ℝ) * Real.log (1 / δ) / ε ^ 2) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by
      have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
      positivity)).trans hm_conf
  have havg : (c₀ / 2) * (σ ^ 2 * rBox ^ 2 * (d : ℝ) / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) =
      (c₀ * (σ ^ 2 * rBox ^ 2 * (d : ℝ) ^ 2 / ε ^ 2) +
        c₀ * (σ ^ 2 * rBox ^ 2 * (d : ℝ) * Real.log (1 / δ) / ε ^ 2)) / 2 := by ring
  rw [havg]; linarith

/-- **Theorem 5.4**: Tight anchored uniform convergence sample
complexity $\Theta((\sigma^2 \lfloor R \rfloor^2 d / \varepsilon^2)(d + \log(1/\delta)))$ over
$X_R^{(\infty)}$ ($d \ge 1$, $1 \le R < \infty$, $0 < \mu \le L$, $\sigma > 0$). -/
theorem thm_sc_anchored_uc :
    (∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 1 ≤ d → ∀ {R : ℝ≥0∞}, 1 ≤ R → R ≠ ⊤ →
      ∀ {μ L σ : ℝ}, 0 < μ → μ ≤ L → 0 < σ →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
        (∀ x, Measurable (f x)) → (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
        anchoredUCSampleComplexity (linftyIntBall d R) f ε δ
          (scDistributionClass (linftyIntBall d R) f σ) ≤
          Nat.ceil (C * (σ ^ 2 * ((⌊R.toReal⌋₊ : ℝ) ^ 2) * (d : ℝ) / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ)))) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {d : ℕ}, 1 ≤ d → ∀ {R : ℝ≥0∞}, 1 ≤ R → R ≠ ⊤ →
      ∀ {μ L σ : ℝ}, 0 < μ → μ ≤ L → 0 < σ →
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x, Measurable (f x)) ∧ (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) ∧
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 / 4 →
          ENNReal.ofReal (c * (σ ^ 2 * ((⌊R.toReal⌋₊ : ℝ) ^ 2) * (d : ℝ) / ε ^ 2) *
            ((d : ℝ) + Real.log (1 / δ))) ≤
            (anchoredUCSampleComplexity (linftyIntBall d R) f ε δ
              (scDistributionClass (linftyIntBall d R) f σ) : ℝ≥0∞)) :=
  ⟨sc_anchoredUC_upper, sc_anchoredUC_lower⟩

end Papers.arxiv_2605_07239
