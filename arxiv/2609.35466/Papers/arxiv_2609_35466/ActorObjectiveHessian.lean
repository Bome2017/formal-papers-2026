module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.ActorGradient

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Second-Order Differentiability and Hessian Integral Formula for the Actor Objective

Second-order Fréchet regularity (`ContDiff ℝ 2`) and exact Hessian integral representation for
reverse-KL Gibbs-target actor objectives $w \mapsto J(\mu, w, \mathrm{gibbsKernel}(g))$, together
with the Theorem 2 strong-convexity and smoothness constants (`actorStrongConvexConst`,
`actorSmoothConst`) for *An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `actorSmoothConst` ($L = 2 + R_{\widehat{Q}}/\tau$) and `actorStrongConvexConst`
  ($\kappa = (1 - \gamma)(2 - R_{\widehat{Q}}/\tau)c_{\Sigma,\mathrm{R}}\lambda_P$), with
  `actorStrongConvexConst_pos` and `actorStrongConvexConst_le_actorSmoothConst`.
* `contDiff_actorObjective_gibbsKernel_and_sndFDeriv`: `ContDiff ℝ 2` and exact Hessian quadratic
  form under `stdGaussian` reparameterization (`main_arxiv.tex` Eq. (1164)–(1190)).
* `abs_sndFDeriv_comp_vecTanh_le_of_bdd`: uniform pullback Hessian norm bound under
  `HasBoundedCriticCurvature`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 8 (`\label{thm:strong_convexity_L_smoothness_objective}`, Eq. (436)–(446)).
  * Appendix D (Eq. (1164)–(1190)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Strong convexity and smoothness constants -/

/-- Smoothness constant $L := 2 + \frac{R_{\widehat{Q}}}{\tau}$ from Theorem 2. -/
def actorSmoothConst {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℝ :=
  2 + criticCurvatureSup QHat / mdp.tau

theorem actorSmoothConst_def {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    actorSmoothConst mdp QHat = 2 + criticCurvatureSup QHat / mdp.tau := by rfl

theorem actorSmoothConst_pos {S : Type*} [MeasurableSpace S] [Nonempty S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat) :
    0 < actorSmoothConst mdp QHat := by
  rw [actorSmoothConst_def]
  have h1 : 0 ≤ criticCurvatureSup QHat / mdp.tau :=
    div_nonneg (criticCurvatureSup_nonneg hbdd) mdp.tau_pos.le
  linarith

/-- Strong convexity constant
$\kappa := (1 - \gamma)\left(2 - \frac{R_{\widehat{Q}}}{\tau}\right) c_{\Sigma, \mathrm{R}}
\lambda_P$ from Theorem 2. -/
def actorStrongConvexConst {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R : ℝ) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℝ :=
  (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) *
    gaussianSquashConst σ R * featureMinEigenvalue x ρ

theorem actorStrongConvexConst_def {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R : ℝ) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    actorStrongConvexConst mdp x ρ σ R QHat =
      (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) *
        gaussianSquashConst σ R * featureMinEigenvalue x ρ := by rfl

theorem actorStrongConvexConst_pos {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (ρ : Measure S)
    (σ : Fin M → ℝ) (R : ℝ) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (hpos : HasPosFeatureEigenvalue x ρ) :
    0 < actorStrongConvexConst mdp x ρ σ R QHat := by
  have hγ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have htau_curv : 0 < 2 - criticCurvatureSup QHat / mdp.tau := by
    have hlt : criticCurvatureSup QHat / mdp.tau < 2 := by
      rw [div_lt_iff₀ mdp.tau_pos]
      linarith
    linarith
  have hc : 0 < gaussianSquashConst σ R := gaussianSquashConst_pos σ R
  have hlam : 0 < featureMinEigenvalue x ρ := hasPosFeatureEigenvalue_iff.mp hpos
  rw [actorStrongConvexConst_def]
  exact mul_pos (mul_pos (mul_pos hγ htau_curv) hc) hlam

private lemma gaussianSquashConst_le_one {M : ℕ} [NeZero M] (σ : Fin M → ℝ) (R : ℝ) :
    gaussianSquashConst σ R ≤ 1 := by
  have hcdf_eq : 2 * cdf (gaussianReal 0 1) 1 - 1 =
      (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) := by
    have h1 : (gaussianReal 0 1).real (Iic (1 : ℝ)) = cdf (gaussianReal 0 1) 1 :=
      (cdf_eq_real (gaussianReal 0 1) 1).symm
    have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hneg1 : (gaussianReal 0 1).real (Iio (-1 : ℝ)) = 1 - cdf (gaussianReal 0 1) 1 := by
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
        ext x; simp [lt_neg]
      have hmap : (gaussianReal 0 1) (Ioi (1 : ℝ)) = (gaussianReal 0 1) (Iio (-1 : ℝ)) := by
        conv_lhs => rw [← hsym]
        rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
      have hdisj : Disjoint (Iic (1 : ℝ)) (Ioi (1 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
      have hadd := measureReal_union hdisj measurableSet_Ioi (μ := gaussianReal 0 1)
      rw [Iic_union_Ioi, probReal_univ] at hadd
      rw [measureReal_def, ← hmap, ← measureReal_def, ← h1]
      linarith
    have hsplit : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 = Iic (1 : ℝ) := by
      ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]; constructor
      · rintro (h | ⟨_, h⟩) <;> linarith
      · intro h; by_cases hx : x < -1 <;> [exact Or.inl hx; exact Or.inr ⟨not_lt.mp hx, h⟩]
    have hdisj : Disjoint (Iio (-1 : ℝ)) (Icc (-1 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [mem_Iio.mp hx1, (mem_Icc.mp hx2).1]
    have hadd := measureReal_union hdisj measurableSet_Icc (μ := gaussianReal 0 1)
    rw [hsplit, h1, hneg1] at hadd
    linarith
  have hcdf_le : 2 * cdf (gaussianReal 0 1) 1 - 1 ≤ 1 := by
    rw [hcdf_eq]
    calc (gaussianReal 0 1).real (Icc (-1 : ℝ) 1)
        ≤ (gaussianReal 0 1).real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hcdf_nn : 0 ≤ 2 * cdf (gaussianReal 0 1) 1 - 1 := by
    rw [hcdf_eq]; exact measureReal_nonneg
  rw [gaussianSquashConst_eq_inf']
  have hinf_le : (Finset.univ.inf' Finset.univ_nonempty
      fun i : Fin M ↦ 1 - Real.tanh (R + σ i) ^ 2) ≤ 1 := by
    have hi := Finset.inf'_le (fun i : Fin M ↦ 1 - Real.tanh (R + σ i) ^ 2)
      (Finset.mem_univ (0 : Fin M))
    exact hi.trans (by linarith [sq_nonneg (Real.tanh (R + σ 0))])
  calc _ ≤ 1 * 1 := mul_le_mul hinf_le hcdf_le hcdf_nn zero_le_one
    _ = 1 := one_mul 1

private lemma featureMinEigenvalue_le_one {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    (ρ : Measure S) [IsProbabilityMeasure ρ] :
    featureMinEigenvalue x ρ ≤ 1 := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hmeas : Measurable fun s : S ↦ ‖actorMean x v s‖ ^ 2 :=
    ((continuous_pow 2).comp continuous_norm).measurable.comp
      (measurable_actorMean (isBoundedFeatureMap_iff.mp hx).1 v)
  have hint : Integrable (fun s : S ↦ ‖actorMean x v s‖ ^ 2) ρ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : ‖actorMean x v s‖ ≤ 1 := (norm_actorMean_le hx v s).trans hv.le
    nlinarith [norm_nonneg (actorMean x v s)]
  calc featureMinEigenvalue x ρ
      = featureMinEigenvalue x ρ * ‖v‖ ^ 2 := by rw [hv, one_pow, mul_one]
    _ ≤ ⟪v, Matrix.toEuclideanLin (featureCovMatrix x ρ) v⟫ := by
        rw [featureMinEigenvalue_def]
        exact symmMinEigenvalue_mul_norm_sq_le_inner _ _ v
    _ = ∫ s, ‖actorMean x v s‖ ^ 2 ∂ρ := inner_featureCovMatrix_eq_integral hx ρ v
    _ ≤ ∫ _ : S, (1 : ℝ) ∂ρ := by
        refine integral_mono hint (integrable_const 1) fun s ↦ ?_
        have hn : ‖actorMean x v s‖ ≤ 1 := (norm_actorMean_le hx v s).trans hv.le
        nlinarith [norm_nonneg (actorMean x v s)]
    _ = 1 := by simp

theorem actorStrongConvexConst_le_actorSmoothConst {S : Type*} [MeasurableSpace S] {M d : ℕ}
    [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (σ : Fin M → ℝ) (R : ℝ) {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat)
    (hcurv : criticCurvatureSup QHat / 2 < mdp.tau) :
    actorStrongConvexConst mdp x ρ σ R QHat ≤ actorSmoothConst mdp QHat := by
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure ρ
  have hγ0 : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
  have hγ1 : 1 - mdp.discount ≤ 1 := by linarith [mdp.discount_pos]
  have h2m0 : 0 ≤ 2 - criticCurvatureSup QHat / mdp.tau := by
    have hlt : criticCurvatureSup QHat / mdp.tau < 2 := (div_lt_iff₀ mdp.tau_pos).mpr (by linarith)
    linarith
  have h2m_le : 2 - criticCurvatureSup QHat / mdp.tau ≤ actorSmoothConst mdp QHat := by
    have hcurv_nn : 0 ≤ criticCurvatureSup QHat / mdp.tau :=
      div_nonneg (criticCurvatureSup_nonneg hbdd) mdp.tau_pos.le
    rw [actorSmoothConst_def]; linarith
  have hc0 : 0 ≤ gaussianSquashConst σ R := (gaussianSquashConst_pos σ R).le
  have hL_nn : 0 ≤ actorSmoothConst mdp QHat := (actorSmoothConst_pos mdp hbdd).le
  have hp1_nn : 0 ≤ (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) :=
    mul_nonneg hγ0 h2m0
  have hp2_nn : 0 ≤ (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) *
      gaussianSquashConst σ R := mul_nonneg hp1_nn hc0
  by_cases hM : M = 0
  · subst hM
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
    have hv : ‖v‖ = 1 := by simp [v]
    have hlam0 : featureMinEigenvalue x ρ ≤ 0 := by
      calc featureMinEigenvalue x ρ
          = featureMinEigenvalue x ρ * ‖v‖ ^ 2 := by rw [hv, one_pow, mul_one]
        _ ≤ ⟪v, Matrix.toEuclideanLin (featureCovMatrix x ρ) v⟫ := by
            rw [featureMinEigenvalue_def]
            exact symmMinEigenvalue_mul_norm_sq_le_inner _ _ v
        _ = ∫ s, ‖actorMean x v s‖ ^ 2 ∂ρ := inner_featureCovMatrix_eq_integral hx ρ v
        _ = 0 := by
            have hzero : ∀ s, ‖actorMean x v s‖ ^ 2 = 0 := fun s ↦ by
              have h0 : actorMean x v s = 0 := PiLp.ext fun i ↦ Fin.elim0 i
              rw [h0, norm_zero, sq, mul_zero]
            simp_rw [hzero]
            simp
    rw [actorStrongConvexConst_def]
    exact (mul_nonpos_of_nonneg_of_nonpos hp2_nn hlam0).trans hL_nn
  · have : NeZero M := ⟨hM⟩
    have hc1 : gaussianSquashConst σ R ≤ 1 := gaussianSquashConst_le_one σ R
    have hlam1 : featureMinEigenvalue x ρ ≤ 1 := featureMinEigenvalue_le_one hx ρ
    have hp1 : (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) ≤
        actorSmoothConst mdp QHat := by
      calc (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau)
          ≤ 1 * (2 - criticCurvatureSup QHat / mdp.tau) :=
            mul_le_mul_of_nonneg_right hγ1 h2m0
        _ = 2 - criticCurvatureSup QHat / mdp.tau := one_mul _
        _ ≤ actorSmoothConst mdp QHat := h2m_le
    have hp2 : (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) *
        gaussianSquashConst σ R ≤ actorSmoothConst mdp QHat := by
      calc _ ≤ actorSmoothConst mdp QHat * 1 := mul_le_mul hp1 hc1 hc0 hL_nn
        _ = actorSmoothConst mdp QHat := mul_one _
    rw [actorStrongConvexConst_def]
    by_cases hlam0 : 0 ≤ featureMinEigenvalue x ρ
    · calc _ ≤ actorSmoothConst mdp QHat * 1 := mul_le_mul hp2 hlam1 hlam0 hL_nn
        _ = actorSmoothConst mdp QHat := mul_one _
    · have hneg : (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) *
          gaussianSquashConst σ R * featureMinEigenvalue x ρ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp2_nn (le_of_not_ge hlam0)
      exact hneg.trans hL_nn

/-! ### Polarization, derivative measurability, and Hessian integration bridges -/

theorem fderiv_apply_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : ContDiff ℝ 2 g) (v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x
  have hclm : HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ w) (fderiv ℝ g y))
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hclm.fderiv

private lemma opNorm_le_of_symm_quad_abs_le {M : ℕ}
    {B : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ}
    (hsym : ∀ a b, B a b = B b a) {L : ℝ} (hL : 0 ≤ L)
    (hquad : ∀ y : EuclideanSpace ℝ (Fin M), |B y y| ≤ L * ‖y‖ ^ 2) :
    ‖B‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg u)) fun v ↦ ?_
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u' := (‖u‖⁻¹) • u
  set v' := (‖v‖⁻¹) • v
  have hu' : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
  have hv' : ‖v'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  have hpol : 4 * B u' v' = B (u' + v') (u' + v') - B (u' - v') (u' - v') := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym v' u']
    ring
  have hpar : ‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 4 := by
    rw [parallelogram_law_with_norm ℝ u' v', hu', hv']
    norm_num
  have habs_uv' : |B u' v'| ≤ L := by
    have h4 : 4 * |B u' v'| ≤ 4 * L := by
      calc 4 * |B u' v'| = |4 * B u' v'| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |B (u' + v') (u' + v') - B (u' - v') (u' - v')| := by rw [hpol]
        _ ≤ |B (u' + v') (u' + v')| + |B (u' - v') (u' - v')| := abs_sub _ _
        _ ≤ L * ‖u' + v'‖ ^ 2 + L * ‖u' - v'‖ ^ 2 := add_le_add (hquad _) (hquad _)
        _ = L * (‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2) := by ring
        _ = 4 * L := by rw [hpar]; ring
    linarith
  have hscale : B u v = (‖u‖ * ‖v‖) * B u' v' := by
    simp only [u', v', map_smul, smul_apply, smul_eq_mul]
    field_simp [hun.ne', hvn.ne']
  rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_pos (mul_pos hun hvn)]
  calc ‖u‖ * ‖v‖ * |B u' v'| ≤ ‖u‖ * ‖v‖ * L := by gcongr
    _ = L * ‖u‖ * ‖v‖ := by ring

private lemma norm_fderiv_le_of_bound_and_hessian_bound {M : ℕ}
    {ψ : EuclideanSpace ℝ (Fin M) → ℝ} (hψ : ContDiff ℝ 2 ψ) {K B : ℝ}
    (hK : ∀ u, |ψ u| ≤ K) (hB : 0 ≤ B)
    (hH : ∀ u, ‖fderiv ℝ (fderiv ℝ ψ) u‖ ≤ B) (u : EuclideanSpace ℝ (Fin M)) :
    ‖fderiv ℝ ψ u‖ ≤ 2 * K + B := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) le_rfl
  have hdiff : Differentiable ℝ (fderiv ℝ ψ) := h1.differentiable one_ne_zero
  have h0diff : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    simp [hv0]
  have h1_ball : ∀ v₀ : EuclideanSpace ℝ (Fin M), ‖v₀‖ = 1 → |fderiv ℝ ψ u v₀| ≤ 2 * K + B := by
    intro v₀ hv₀
    have hftc₀ : ψ (u + v₀) - ψ u = ∫ t in (0 : ℝ)..1, fderiv ℝ ψ (u + t • v₀) v₀ := by
      let η₀ : ℝ → ℝ := fun t ↦ ψ (u + t • v₀)
      have hη₀_deriv : ∀ t : ℝ, HasDerivAt η₀ (fderiv ℝ ψ (u + t • v₀) v₀) t := by
        intro t
        have hl : HasDerivAt (fun r : ℝ ↦ u + r • v₀) v₀ t := by
          have h1 := ((hasDerivAt_id t).smul_const v₀).const_add u
          simpa using h1
        exact (h0diff (u + t • v₀)).hasFDerivAt.comp_hasDerivAt t hl
      have hη₀_cont : Continuous fun t : ℝ ↦ fderiv ℝ ψ (u + t • v₀) v₀ :=
        (ContinuousLinearMap.apply ℝ ℝ v₀).continuous.comp
          ((h1.continuous).comp (continuous_const.add (continuous_id.smul continuous_const)))
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hη₀_deriv t) (hη₀_cont.intervalIntegrable 0 1)
      simpa [η₀] using h.symm
    have hη₀_cont : Continuous fun t : ℝ ↦ fderiv ℝ ψ (u + t • v₀) v₀ :=
      (ContinuousLinearMap.apply ℝ ℝ v₀).continuous.comp
        ((h1.continuous).comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hint_sub₀ : ∫ t in (0 : ℝ)..1, (fderiv ℝ ψ (u + t • v₀) v₀ - fderiv ℝ ψ u v₀) =
        (ψ (u + v₀) - ψ u) - fderiv ℝ ψ u v₀ := by
      rw [intervalIntegral.integral_sub (hη₀_cont.intervalIntegrable 0 1)
        intervalIntegrable_const, ← hftc₀]
      simp
    have hbd₀ : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (u + t • v₀) v₀ - fderiv ℝ ψ u v₀‖ ≤ B := by
      intro t ht
      have hlip : ‖fderiv ℝ ψ (u + t • v₀) - fderiv ℝ ψ u‖ ≤ B * ‖(u + t • v₀) - u‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
          (fun w _ ↦ hdiff w) (fun w _ ↦ hH w) convex_univ (mem_univ u) (mem_univ (u + t • v₀))
      have hnorm : ‖(u + t • v₀) - u‖ ≤ 1 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv₀, mul_one]
        exact ht.2
      calc ‖fderiv ℝ ψ (u + t • v₀) v₀ - fderiv ℝ ψ u v₀‖
          = ‖(fderiv ℝ ψ (u + t • v₀) - fderiv ℝ ψ u) v₀‖ := by rw [sub_apply]
        _ ≤ ‖fderiv ℝ ψ (u + t • v₀) - fderiv ℝ ψ u‖ * ‖v₀‖ := ContinuousLinearMap.le_opNorm _ v₀
        _ ≤ B * 1 * 1 := by
            have h1 : ‖fderiv ℝ ψ (u + t • v₀) - fderiv ℝ ψ u‖ ≤ B * 1 :=
              hlip.trans (mul_le_mul_of_nonneg_left hnorm hB)
            rw [hv₀]
            exact mul_le_mul_of_nonneg_right h1 zero_le_one
        _ = B := by ring
    have hint_norm : |∫ t in (0 : ℝ)..1, (fderiv ℝ ψ (u + t • v₀) v₀ - fderiv ℝ ψ u v₀)| ≤ B := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := B) (f := fun t ↦ fderiv ℝ ψ (u + t • v₀) v₀ - fderiv ℝ ψ u v₀) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        exact hbd₀ t (Ioc_subset_Icc_self ht)
      simpa [Real.norm_eq_abs, abs_of_nonneg zero_le_one] using h
    have hdiff_bd : |ψ (u + v₀) - ψ u| ≤ 2 * K := by
      calc |ψ (u + v₀) - ψ u| ≤ |ψ (u + v₀)| + |ψ u| := abs_sub _ _
        _ ≤ K + K := add_le_add (hK _) (hK _)
        _ = 2 * K := by ring
    have hsub_eq : fderiv ℝ ψ u v₀ =
        (ψ (u + v₀) - ψ u) -
          ∫ t in (0 : ℝ)..1, (fderiv ℝ ψ (u + t • v₀) v₀ - fderiv ℝ ψ u v₀) := by
      linarith
    rw [hsub_eq]
    exact (abs_sub _ _).trans (add_le_add hdiff_bd hint_norm)
  have hvn : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  set v₀ := (‖v‖⁻¹) • v
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  have hsc : fderiv ℝ ψ u v = ‖v‖ * fderiv ℝ ψ u v₀ := by
    simp only [v₀, map_smul, smul_eq_mul]
    field_simp [hvn.ne']
  rw [Real.norm_eq_abs, hsc, abs_mul, abs_of_pos hvn, mul_comm]
  exact mul_le_mul_of_nonneg_right (h1_ball v₀ hv₀) hvn.le

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_fderiv_of_measurable {S : Type*} [MeasurableSpace S] {d : ℕ}
    {f : S → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ w', Measurable fun s ↦ f s w')
    {D : S → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hD : ∀ s, HasFDerivAt (f s) (D s) w) :
    Measurable D := by
  have hdecomp : ∀ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      L = ∑ j : Fin d, (L (EuclideanSpace.single j (1 : ℝ))) •
        (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    intro L
    ext v
    have hv : v = ∑ j : Fin d, (v.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcoord : ∀ j : Fin d, Measurable fun s ↦ D s (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    let e := EuclideanSpace.single j (1 : ℝ)
    let seq : ℕ → S → ℝ := fun k s ↦
      (k + 1 : ℝ) * (f s (w + ((k + 1 : ℝ)⁻¹) • e) - f s w)
    have hseq_meas : ∀ k, Measurable (seq k) := fun k ↦
      measurable_const.mul ((hf_meas _).sub (hf_meas w))
    have htend : ∀ s, Tendsto (fun k ↦ seq k s) atTop (𝓝 (D s e)) := by
      intro s
      have hline : HasDerivAt (fun t : ℝ ↦ f s (w + t • e)) (D s e) 0 := by
        have hl : HasDerivAt (fun t : ℝ ↦ w + t • e) e 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w
          simpa using h1
        have hD0 : HasFDerivAt (f s) (D s) (w + (0 : ℝ) • e) := by simpa using hD s
        exact hD0.comp_hasDerivAt 0 hl
      have hsl := hline.tendsto_slope_zero
      have hk_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)⟩
      have hcomp := hsl.comp hk_tend
      refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
      simp [seq]
    exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr htend)
  have heq : D = fun s ↦ ∑ j : Fin d, (D s (EuclideanSpace.single j (1 : ℝ))) •
      (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    ext s v
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) (hdecomp (D s))
    simpa [sum_apply, smul_apply] using h1
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hcoord j).smul measurable_const

private lemma measurable_sndFDeriv_of_measurable {S : Type*} [MeasurableSpace S] {d : ℕ}
    {g : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hg_meas : ∀ w', Measurable fun s ↦ g s w')
    {H : S → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {w : EuclideanSpace ℝ (Fin d)}
    (hH : ∀ s, HasFDerivAt (g s) (H s) w) :
    Measurable H := by
  have hdecomp : ∀ B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      B = ∑ i : Fin d, ∑ j : Fin d,
        (B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) •
          ((PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i :
              EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
            (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j :
              EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := by
    intro B
    ext v₁ v₂
    have hv₁ : v₁ = ∑ i : Fin d, (v₁.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hv₂ : v₂ = ∑ j : Fin d, (v₂.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv₁, hv₂]
    simp only [map_sum, map_smul, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcoord : ∀ i j : Fin d,
      Measurable fun s ↦
        H s (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    let f' : S → EuclideanSpace ℝ (Fin d) → ℝ := fun s w' ↦ g s w' ej
    have hf'_meas : ∀ w', Measurable fun s ↦ f' s w' := fun w' ↦
      (ContinuousLinearMap.apply ℝ ℝ ej).continuous.measurable.comp (hg_meas w')
    let seq : ℕ → S → ℝ := fun k s ↦
      (k + 1 : ℝ) * (f' s (w + ((k + 1 : ℝ)⁻¹) • ei) - f' s w)
    have hseq_meas : ∀ k, Measurable (seq k) := fun k ↦
      measurable_const.mul ((hf'_meas _).sub (hf'_meas w))
    have htend : ∀ s, Tendsto (fun k ↦ seq k s) atTop (𝓝 (H s ei ej)) := by
      intro s
      have hline : HasDerivAt (fun t : ℝ ↦ f' s (w + t • ei)) (H s ei ej) 0 := by
        have hl : HasDerivAt (fun t : ℝ ↦ w + t • ei) ei 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add w
          simpa using h1
        have hH0 : HasFDerivAt (g s) (H s) (w + (0 : ℝ) • ei) := by simpa using hH s
        have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp
          (w + (0 : ℝ) • ei) hH0).comp_hasDerivAt 0 hl
        exact hcomp
      have hsl := hline.tendsto_slope_zero
      have hk_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)⟩
      have hcomp := hsl.comp hk_tend
      refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
      simp [seq]
    exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr htend)
  have heq : H = fun s ↦ ∑ i : Fin d, ∑ j : Fin d,
      (H s (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) •
        ((PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
          (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := by
    ext s v₁ v₂
    exact congrArg (fun B : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ B v₁ v₂) (hdecomp (H s))
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (hcoord i j).smul measurable_const

/-- Second-order differentiability (`ContDiff ℝ 2`), exact Hessian quadratic form identity
(`main_arxiv.tex` Eq. (1164)–(1190)), and `AEStronglyMeasurable` statewise Hessian integrand for
any $C^2$ bounded potential $g$ with uniformly bounded pullback Hessian. -/
theorem contDiff_actorObjective_gibbsKernel_and_sndFDeriv {S : Type*} [MeasurableSpace S]
    {M d : ℕ} {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (hgC2 : ∀ s : S, ContDiff ℝ 2 fun u : EuclideanSpace ℝ (Fin M) ↦ g (s, vecTanh u))
    {Bg : ℝ} (hBg : 0 ≤ Bg)
    (hBg_quad : ∀ (s : S) (u y : EuclideanSpace ℝ (Fin M)),
      |fderiv ℝ (fderiv ℝ (fun u' ↦ g (s, vecTanh u'))) u y y| ≤ Bg * ‖y‖ ^ 2) :
    ContDiff ℝ 2 (fun w ↦
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel g)) ∧
      (∀ (w v : EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fderiv ℝ (fun w' ↦
          actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g))) w v v =
          ∫ s, ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
              2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
            u (actorMean x v s) (actorMean x v s)
            ∂(actorGaussianKernel x (isBoundedFeatureMap_iff.mp hx).1 σ w s) ∂μ) ∧
      (∀ (w v : EuclideanSpace ℝ (Fin d)),
        AEStronglyMeasurable (fun s ↦ ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
              2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
            u (actorMean x v s) (actorMean x v s)
            ∂(actorGaussianKernel x (isBoundedFeatureMap_iff.mp hx).1 σ w s)) μ) := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let logCoshSum : EuclideanSpace ℝ (Fin M) → ℝ :=
    fun u ↦ 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
  have hlog_C2 : ContDiff ℝ 2 logCoshSum := contDiff_two_sum_log_cosh M
  let φ : S → EuclideanSpace ℝ (Fin M) → ℝ := fun s u ↦ logCoshSum u + g (s, vecTanh u)
  have hφ_C2 : ∀ s, ContDiff ℝ 2 (φ s) := fun s ↦ hlog_C2.add (hgC2 s)
  have hlog_d1 : ∀ u, ‖fderiv ℝ logCoshSum u‖ ≤ 2 * √(M : ℝ) := by
    intro u
    have hfd : HasFDerivAt logCoshSum
        ((2 : ℝ) • ∑ i : Fin M, (Real.tanh (u.ofLp i)) •
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
            EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u := by
      have hterm : ∀ i : Fin M,
          HasFDerivAt (fun w : EuclideanSpace ℝ (Fin M) ↦ Real.log (Real.cosh (w.ofLp i)))
            ((Real.tanh (u.ofLp i)) •
              (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
                EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u := by
        intro i
        have heq : (fun w : EuclideanSpace ℝ (Fin M) ↦ Real.log (Real.cosh (w.ofLp i))) =
            (fun r : ℝ ↦ Real.log (Real.cosh r)) ∘
              (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
                EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) := by ext w; simp
        rw [heq]
        exact (Real.hasDerivAt_log_cosh (u.ofLp i)).comp_hasFDerivAt u
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
            EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt
      exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul 2
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let tVec : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun i : Fin M ↦ Real.tanh (u.ofLp i)
    have ht_norm : ‖tVec‖ ≤ √(M : ℝ) := by
      have hsq : ‖tVec‖ ^ 2 ≤ (M : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin M, (tVec.ofLp i) ^ 2
            ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have h1 := (Real.abs_tanh_lt_one (u.ofLp i)).le
              simpa [tVec, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (M : ℝ) := by simp
      calc ‖tVec‖ = √(‖tVec‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(M : ℝ) := Real.sqrt_le_sqrt hsq
    have hev : ((2 : ℝ) • ∑ i : Fin M, (Real.tanh (u.ofLp i)) •
        (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
          EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) v = 2 * ⟪tVec, v⟫ := by
      simp [tVec, PiLp.inner_apply, smul_eq_mul, mul_comm, Finset.mul_sum]
    rw [hev, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    calc 2 * |⟪tVec, v⟫| ≤ 2 * (‖tVec‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
      _ ≤ 2 * (√(M : ℝ) * ‖v‖) := by gcongr
      _ = 2 * √(M : ℝ) * ‖v‖ := by ring
  have hlog_d2 : ∀ u, ‖fderiv ℝ (fderiv ℝ logCoshSum) u‖ ≤ 2 := by
    intro u
    refine opNorm_le_of_symm_quad_abs_le
      (fun a b ↦ ((hlog_C2.contDiffAt (x := u)).isSymmSndFDerivAt (by simp)).eq a b) zero_le_two
      fun y ↦ ?_
    rw [← fderiv_apply_eq_fderiv_fderiv hlog_C2 y y, sndFDeriv_two_sum_log_cosh u y y]
    have hnn : 0 ≤ 2 * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i := by
      refine mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ ?_)
      have hsub : 0 ≤ 1 - Real.tanh (u.ofLp i) ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
      calc 0 ≤ (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := mul_nonneg hsub (sq_nonneg _)
        _ = (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i := by ring
    rw [abs_of_nonneg hnn]
    calc 2 * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i
        ≤ 2 * ∑ i : Fin M, (y.ofLp i) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
          have hle1 : 1 - Real.tanh (u.ofLp i) ^ 2 ≤ 1 := by
            linarith [sq_nonneg (Real.tanh (u.ofLp i))]
          calc (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i
              = (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by ring
            _ ≤ 1 * (y.ofLp i) ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
            _ = (y.ofLp i) ^ 2 := one_mul _
      _ = 2 * ‖y‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have hg_d2 : ∀ s u, ‖fderiv ℝ (fderiv ℝ (fun u' ↦ g (s, vecTanh u'))) u‖ ≤ Bg := fun s u ↦
    opNorm_le_of_symm_quad_abs_le
      (fun a b ↦ (((hgC2 s).contDiffAt (x := u)).isSymmSndFDerivAt (by simp)).eq a b) hBg
      (hBg_quad s u)
  have hg_d1 : ∀ s u, ‖fderiv ℝ (fun u' ↦ g (s, vecTanh u')) u‖ ≤ 2 * ‖g‖ + Bg := fun s u ↦
    norm_fderiv_le_of_bound_and_hessian_bound (hgC2 s)
      (fun u' ↦ g.norm_coe_le_norm (s, vecTanh u')) hBg (hg_d2 s) u
  set C₁ : ℝ := 2 * √(M : ℝ) + (2 * ‖g‖ + Bg)
  set C₂ : ℝ := 2 + Bg
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hφ_d1 : ∀ s u, ‖fderiv ℝ (φ s) u‖ ≤ C₁ := by
    intro s u
    have hfd : fderiv ℝ (φ s) u = fderiv ℝ logCoshSum u +
        fderiv ℝ (fun u' ↦ g (s, vecTanh u')) u :=
      ((hlog_C2.differentiable two_ne_zero u).hasFDerivAt.add
        ((hgC2 s).differentiable two_ne_zero u).hasFDerivAt).fderiv
    rw [hfd]
    exact (norm_add_le _ _).trans (add_le_add (hlog_d1 u) (hg_d1 s u))
  have hφ_d2 : ∀ s u, ‖fderiv ℝ (fderiv ℝ (φ s)) u‖ ≤ C₂ := by
    intro s u
    have heq : fderiv ℝ (φ s) = fun u' ↦
        fderiv ℝ logCoshSum u' + fderiv ℝ (fun u'' ↦ g (s, vecTanh u'')) u' := by
      funext u'
      exact ((hlog_C2.differentiable two_ne_zero u').hasFDerivAt.add
        ((hgC2 s).differentiable two_ne_zero u').hasFDerivAt).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (φ s)) u =
        fderiv ℝ (fderiv ℝ logCoshSum) u +
          fderiv ℝ (fderiv ℝ (fun u'' ↦ g (s, vecTanh u''))) u := by
      rw [heq]
      have hd1 : DifferentiableAt ℝ (fderiv ℝ logCoshSum) u :=
        ((hlog_C2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) u
      have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun u'' ↦ g (s, vecTanh u''))) u :=
        (((hgC2 s).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) u
      exact (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
    rw [hfd2]
    exact (norm_add_le _ _).trans (add_le_add (hlog_d2 u) (hg_d2 s u))
  let A_op : S → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun s ↦ (Matrix.toEuclideanLin (x s)ᵀ).toContinuousLinearMap
  have hA_norm : ∀ s, ‖A_op s‖ ≤ 1 := (isBoundedFeatureMap_iff.mp hx).2
  let Dσ : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal σ)
  let Φ_val : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) → ℝ :=
    fun s w z ↦ φ s (A_op s w + Dσ z)
  let D₁Φ : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun s w z ↦ (fderiv ℝ (φ s) (A_op s w + Dσ z)).comp (A_op s)
  let D₂Φ : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun s w z ↦
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin M)) ℝ).flip (A_op s)).comp
        ((fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z)).comp (A_op s))
  let stdG : Measure (EuclideanSpace ℝ (Fin M)) := stdGaussian (EuclideanSpace ℝ (Fin M))
  let I₀ : S → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦ ∫ z, Φ_val s w z ∂stdG
  let D₁I : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun s w ↦ ∫ z, D₁Φ s w z ∂stdG
  let D₂I : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun s w ↦ ∫ z, D₂Φ s w z ∂stdG
  have hΦ_meas : ∀ s w, AEStronglyMeasurable (Φ_val s w) stdG := fun s w ↦
    ((hφ_C2 s).continuous.comp
      (continuous_const.add Dσ.continuous)).aestronglyMeasurable
  have hΦ_int : ∀ s w, Integrable (Φ_val s w) stdG := by
    intro s w
    have hL1 : ∀ i : Fin M, Integrable (fun z : EuclideanSpace ℝ (Fin M) ↦ |z.ofLp i|) stdG :=
      fun i ↦ (IsGaussian.integrable_dual stdG
        (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i)).norm
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, (|(A_op s w).ofLp i| + |σ i| * |z.ofLp i|) + ‖g‖) stdG :=
      ((integrable_finset_sum_fun Finset.univ fun i _ ↦
        (integrable_const _).add ((hL1 i).const_mul |σ i|)).const_mul 2).add (integrable_const _)
    refine hdom.mono' (hΦ_meas s w) (Eventually.of_forall fun z ↦ ?_)
    have hDσ : ∀ i : Fin M, (A_op s w + Dσ z).ofLp i = (A_op s w).ofLp i + σ i * z.ofLp i := by
      intro i
      rw [PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [Matrix.diagonal_apply]
    have hlog_bd : |logCoshSum (A_op s w + Dσ z)| ≤
        2 * ∑ i : Fin M, (|(A_op s w).ofLp i| + |σ i| * |z.ofLp i|) := by
      have hnn : 0 ≤ logCoshSum (A_op s w + Dσ z) := mul_nonneg zero_le_two
        (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (Real.one_le_cosh _))
      rw [abs_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
      have hcosh : Real.cosh ((A_op s w + Dσ z).ofLp i) ≤
          Real.exp (|(A_op s w).ofLp i| + |σ i| * |z.ofLp i|) := by
        have habs : |(A_op s w + Dσ z).ofLp i| ≤ |(A_op s w).ofLp i| + |σ i| * |z.ofLp i| := by
          rw [hDσ i]
          simpa [abs_mul] using abs_add_le ((A_op s w).ofLp i) (σ i * z.ofLp i)
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr ((le_abs_self _).trans habs),
          Real.exp_le_exp.mpr ((neg_le_abs _).trans habs)]
      simpa [Real.log_exp] using Real.log_le_log (Real.cosh_pos _) hcosh
    exact (Real.norm_eq_abs _).le.trans ((abs_add_le _ _).trans
      (add_le_add hlog_bd (g.norm_coe_le_norm _)))
  have hD₁Φ_cont : ∀ s w, Continuous (D₁Φ s w) := by
    intro s w
    have hc1 : Continuous (fderiv ℝ (φ s)) := (hφ_C2 s).continuous_fderiv two_ne_zero
    have hcomp : Continuous fun z ↦ fderiv ℝ (φ s) (A_op s w + Dσ z) :=
      hc1.comp (continuous_const.add Dσ.continuous)
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin M)) ℝ).flip (A_op s)).continuous.comp hcomp
  have hD₁Φ_bd : ∀ s w z, ‖D₁Φ s w z‖ ≤ C₁ := fun s w z ↦ by
    calc ‖(fderiv ℝ (φ s) (A_op s w + Dσ z)).comp (A_op s)‖
        ≤ ‖fderiv ℝ (φ s) (A_op s w + Dσ z)‖ * ‖A_op s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₁ * 1 := mul_le_mul (hφ_d1 s _) (hA_norm s) (norm_nonneg _) hC₁_nn
      _ = C₁ := mul_one _
  have hD₁Φ_diff : ∀ s w z, HasFDerivAt (fun w' ↦ Φ_val s w' z) (D₁Φ s w z) w := by
    intro s w z
    have hf := ((hφ_C2 s).differentiable two_ne_zero (A_op s w + Dσ z)).hasFDerivAt
    exact hf.comp w ((A_op s).hasFDerivAt.add_const (Dσ z))
  have hI₀_diff : ∀ s w, HasFDerivAt (I₀ s) (D₁I s w) w ∧ ‖D₁I s w‖ ≤ C₁ := by
    intro s w
    refine ⟨?_, ?_⟩
    · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := stdG) univ_mem
        (Eventually.of_forall (hΦ_meas s)) (hΦ_int s w) (hD₁Φ_cont s w).aestronglyMeasurable
        (Eventually.of_forall fun z w' _ ↦ hD₁Φ_bd s w' z) (integrable_const C₁)
        (Eventually.of_forall fun z w' _ ↦ hD₁Φ_diff s w' z)
    · have hle := norm_integral_le_of_norm_le_const (μ := stdG) (C := C₁)
        (Eventually.of_forall fun z ↦ hD₁Φ_bd s w z)
      simpa [probReal_univ, mul_one] using hle
  have hD₂Φ_cont : ∀ s w, Continuous (D₂Φ s w) := by
    intro s w
    have hc2 : Continuous (fderiv ℝ (fderiv ℝ (φ s))) :=
      ((hφ_C2 s).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    have hcomp : Continuous fun z ↦
        (fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z)).comp (A_op s) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)).flip
        (A_op s)).continuous.comp (hc2.comp (continuous_const.add Dσ.continuous))
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin M)) ℝ).flip (A_op s))).continuous.comp hcomp
  have hD₂Φ_bd : ∀ s w z, ‖D₂Φ s w z‖ ≤ C₂ := by
    intro s w z
    refine ContinuousLinearMap.opNorm_le_bound _ hC₂_nn fun v₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₂_nn (norm_nonneg v₁)) fun v₂ ↦ ?_
    have heval : D₂Φ s w z v₁ v₂ =
        fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z) (A_op s v₁) (A_op s v₂) := rfl
    rw [heval]
    have hn1 : ‖A_op s v₁‖ ≤ ‖v₁‖ :=
      ((A_op s).le_opNorm v₁).trans (mul_le_of_le_one_left (norm_nonneg v₁) (hA_norm s))
    have hn2 : ‖A_op s v₂‖ ≤ ‖v₂‖ :=
      ((A_op s).le_opNorm v₂).trans (mul_le_of_le_one_left (norm_nonneg v₂) (hA_norm s))
    calc ‖fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z) (A_op s v₁) (A_op s v₂)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z) (A_op s v₁)‖ * ‖A_op s v₂‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z)‖ * ‖A_op s v₁‖) * ‖A_op s v₂‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₂ * ‖v₁‖) * ‖v₂‖ := by gcongr; exact hφ_d2 s _
  have hD₂Φ_diff : ∀ s w z, HasFDerivAt (fun w' ↦ D₁Φ s w' z) (D₂Φ s w z) w := by
    intro s w z
    let R_s : (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin M)) ℝ).flip (A_op s)
    have hd2 : HasFDerivAt (fun u' ↦ fderiv ℝ (φ s) u')
        (fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z)) (A_op s w + Dσ z) :=
      (((hφ_C2 s).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
        (A_op s w + Dσ z)).hasFDerivAt
    exact R_s.hasFDerivAt.comp w (hd2.comp w ((A_op s).hasFDerivAt.add_const (Dσ z)))
  have hD₁I_int : ∀ s w, Integrable (D₁Φ s w) stdG := fun s w ↦
    Integrable.of_bound (hD₁Φ_cont s w).aestronglyMeasurable C₁
      (Eventually.of_forall fun z ↦ hD₁Φ_bd s w z)
  have hD₁I_diff : ∀ s w, HasFDerivAt (D₁I s) (D₂I s w) w ∧ ‖D₂I s w‖ ≤ C₂ := by
    intro s w
    refine ⟨?_, ?_⟩
    · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := stdG) univ_mem
        (Eventually.of_forall fun w' ↦ (hD₁Φ_cont s w').aestronglyMeasurable) (hD₁I_int s w)
        (hD₂Φ_cont s w).aestronglyMeasurable
        (Eventually.of_forall fun z w' _ ↦ hD₂Φ_bd s w' z) (integrable_const C₂)
        (Eventually.of_forall fun z w' _ ↦ hD₂Φ_diff s w' z)
    · have hle := norm_integral_le_of_norm_le_const (μ := stdG) (C := C₂)
        (Eventually.of_forall fun z ↦ hD₂Φ_bd s w z)
      simpa [probReal_univ, mul_one] using hle
  have hI₀_eq : ∀ s w, I₀ s w =
      ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
        ∂(actorGaussianKernel x hx_meas σ w s) := by
    intro s w
    rw [actorGaussianKernel_apply]
    have hae : AEStronglyMeasurable
        (fun u : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
        (multivariateGaussian (actorMean x w s) (diagCov σ)) := by
      have hm1 : Measurable fun u : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          Real.measurable_log.comp (Real.continuous_cosh.measurable.comp
            (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable)).const_mul 2
      have hm2 : Measurable fun u : EuclideanSpace ℝ (Fin M) ↦ g (s, vecTanh u) :=
        g.measurable.comp (measurable_const.prodMk (measurable_vecTanh M))
      exact (hm1.add hm2).aestronglyMeasurable
    rw [integral_multivariateGaussian_diagCov (actorMean x w s) (fun i ↦ (hσ i).le) hae]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have h1 : A_op s w = actorMean x w s := (actorMean_def x w s).symm
    change logCoshSum (A_op s w + Dσ z) + g (s, vecTanh (A_op s w + Dσ z)) = _
    rw [h1]
  have hI₀_meas : ∀ w, Measurable fun s ↦ I₀ s w := by
    intro w
    have heq : (fun s ↦ I₀ s w) = fun s ↦
        ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
          ∂(actorGaussianKernel x hx_meas σ w s) := funext fun s ↦ hI₀_eq s w
    rw [heq]
    have hsm : StronglyMeasurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (su.2.ofLp i)) + g (su.1, vecTanh su.2) := by
      have h1 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (su.2.ofLp i)) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          Real.measurable_log.comp (Real.continuous_cosh.measurable.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp
              measurable_snd))).const_mul 2
      have h2 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ g (su.1, vecTanh su.2) :=
        g.measurable.comp (measurable_fst.prodMk ((measurable_vecTanh M).comp measurable_snd))
      exact (h1.add h2).stronglyMeasurable
    exact hsm.integral_kernel_prod_right'.measurable
  have hI₀_int : ∀ w, Integrable (fun s ↦ I₀ s w) μ := by
    intro w
    have heq : (fun s ↦ I₀ s w) = fun s ↦
        ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
          ∂(actorGaussianKernel x hx_meas σ w s) := funext fun s ↦ hI₀_eq s w
    rw [heq]
    exact integrable_state_actorPotential hx hσ w g μ
  have hD₁I_meas : ∀ w, Measurable fun s ↦ D₁I s w := fun w ↦
    measurable_fderiv_of_measurable hI₀_meas fun s ↦ (hI₀_diff s w).1
  have hD₂I_meas : ∀ w, Measurable fun s ↦ D₂I s w := fun w ↦
    measurable_sndFDeriv_of_measurable hD₁I_meas fun s ↦ (hD₁I_diff s w).1
  let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ s, I₀ s w ∂μ
  let DF₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun w ↦ ∫ s, D₁I s w ∂μ
  let D₂F₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun w ↦ ∫ s, D₂I s w ∂μ
  have hF₁_diff : ∀ w, HasFDerivAt F₁ (DF₁ w) w := fun w ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := μ) univ_mem
      (Eventually.of_forall fun w' ↦ (hI₀_meas w').aestronglyMeasurable) (hI₀_int w)
      (hD₁I_meas w).aestronglyMeasurable (Eventually.of_forall fun s w' _ ↦ (hI₀_diff s w').2)
      (integrable_const C₁) (Eventually.of_forall fun s w' _ ↦ (hI₀_diff s w').1)
  have hDF₁_int : ∀ w, Integrable (fun s ↦ D₁I s w) μ := fun w ↦
    Integrable.of_bound (hD₁I_meas w).aestronglyMeasurable C₁
      (Eventually.of_forall fun s ↦ (hI₀_diff s w).2)
  have hDF₁_diff : ∀ w, HasFDerivAt DF₁ (D₂F₁ w) w := fun w ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := μ) univ_mem
      (Eventually.of_forall fun w' ↦ (hD₁I_meas w').aestronglyMeasurable) (hDF₁_int w)
      (hD₂I_meas w).aestronglyMeasurable (Eventually.of_forall fun s w' _ ↦ (hD₁I_diff s w').2)
      (integrable_const C₂) (Eventually.of_forall fun s w' _ ↦ (hD₁I_diff s w').1)
  have hD₂I_cont_w : ∀ s, Continuous fun w ↦ D₂I s w := by
    intro s
    refine continuous_of_dominated (F := fun w z ↦ D₂Φ s w z) (bound := fun _ ↦ C₂)
      (fun w ↦ (hD₂Φ_cont s w).aestronglyMeasurable)
      (fun w ↦ Eventually.of_forall fun z ↦ hD₂Φ_bd s w z) (integrable_const C₂) ?_
    refine Eventually.of_forall fun z ↦ ?_
    have hc2 : Continuous (fderiv ℝ (fderiv ℝ (φ s))) :=
      ((hφ_C2 s).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    have hcomp : Continuous fun w ↦
        (fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z)).comp (A_op s) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)).flip
        (A_op s)).continuous.comp (hc2.comp ((A_op s).continuous.add continuous_const))
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin M)) ℝ).flip (A_op s))).continuous.comp hcomp
  have hD₂F₁_cont : Continuous D₂F₁ :=
    continuous_of_dominated (F := fun w s ↦ D₂I s w) (bound := fun _ ↦ C₂)
      (fun w ↦ (hD₂I_meas w).aestronglyMeasurable)
      (fun w ↦ Eventually.of_forall fun s ↦ (hD₁I_diff s w).2) (integrable_const C₂)
      (Eventually.of_forall hD₂I_cont_w)
  have hF₁_C2 : ContDiff ℝ 2 F₁ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun w ↦ (hF₁_diff w).differentiableAt, by simp, ?_⟩
    have heq : fderiv ℝ F₁ = DF₁ := funext fun w ↦ (hF₁_diff w).fderiv
    rw [heq, contDiff_one_iff_fderiv]
    refine ⟨fun w ↦ (hDF₁_diff w).differentiableAt, ?_⟩
    have heq2 : fderiv ℝ DF₁ = D₂F₁ := funext fun w ↦ (hDF₁_diff w).fderiv
    rwa [heq2]
  have hobj_eq : (fun w ↦ actorObjective x hx_meas σ μ w (gibbsKernel g)) =
      fun w ↦ F₁ w + ∫ s, gibbsConstTerm σ g s ∂μ := by
    ext w
    rw [actorObjective_gibbsKernel_eq hx hσ μ w g]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun s ↦ (hI₀_eq s w).symm)
  have hD₂I_eq_int : ∀ w v s,
      D₂I s w v v =
        ∫ u, fderiv ℝ (fderiv ℝ (φ s)) u (actorMean x v s) (actorMean x v s)
          ∂(actorGaussianKernel x hx_meas σ w s) := by
    intro w v s
    have hD₂Φ_int : Integrable (D₂Φ s w) stdG :=
      Integrable.of_bound (hD₂Φ_cont s w).aestronglyMeasurable C₂
        (Eventually.of_forall fun z ↦ hD₂Φ_bd s w z)
    have ha := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v) hD₂Φ_int
    have hb : (∫ z, D₂Φ s w z ∂stdG) v = ∫ z, D₂Φ s w z v ∂stdG := by simpa using ha.symm
    have hD₂Φ_int_v : Integrable (fun z ↦ D₂Φ s w z v) stdG :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v).integrable_comp hD₂Φ_int
    have hc := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ v) hD₂Φ_int_v
    have hd : (∫ z, D₂Φ s w z v ∂stdG) v = ∫ z, D₂Φ s w z v v ∂stdG := by simpa using hc.symm
    change (∫ z, D₂Φ s w z ∂stdG) v v = _
    rw [hb, hd, actorGaussianKernel_apply]
    have hae_s : AEStronglyMeasurable (fun u ↦ fderiv ℝ (fderiv ℝ (φ s)) u
        (actorMean x v s) (actorMean x v s))
        (multivariateGaussian (actorMean x w s) (diagCov σ)) := by
      have hc2 : Continuous (fderiv ℝ (fderiv ℝ (φ s))) :=
        ((hφ_C2 s).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
      have hcomp : Continuous fun u ↦ fderiv ℝ (fderiv ℝ (φ s)) u
          (actorMean x v s) (actorMean x v s) :=
        ((ContinuousLinearMap.apply ℝ ℝ (actorMean x v s)).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
            (actorMean x v s)).continuous.comp hc2))
      exact hcomp.aestronglyMeasurable
    rw [integral_multivariateGaussian_diagCov (actorMean x w s) (fun i ↦ (hσ i).le) hae_s]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have h1 : A_op s w = actorMean x w s := (actorMean_def x w s).symm
    have h2 : A_op s v = actorMean x v s := (actorMean_def x v s).symm
    change fderiv ℝ (fderiv ℝ (φ s)) (A_op s w + Dσ z) (A_op s v) (A_op s v) = _
    rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hobj_eq]; exact hF₁_C2.add contDiff_const
  · intro w v
    have hfd1_eq : fderiv ℝ (fun w' ↦ actorObjective x hx_meas σ μ w' (gibbsKernel g)) = DF₁ := by
      funext w'
      rw [hobj_eq]
      exact ((hF₁_diff w').add_const _).fderiv
    have hfd2_eq :
        fderiv ℝ (fderiv ℝ (fun w' ↦ actorObjective x hx_meas σ μ w' (gibbsKernel g))) w =
        D₂F₁ w := by
      rw [hfd1_eq]
      exact (hDF₁_diff w).fderiv
    rw [hfd2_eq]
    have hD₂F₁_int : Integrable (fun s ↦ D₂I s w) μ :=
      Integrable.of_bound (hD₂I_meas w).aestronglyMeasurable C₂
        (Eventually.of_forall fun s ↦ (hD₁I_diff s w).2)
    have h1 := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v) hD₂F₁_int
    have h2 : (∫ s, D₂I s w ∂μ) v = ∫ s, D₂I s w v ∂μ := by simpa using h1.symm
    have hD₂I_int_v : Integrable (fun s ↦ D₂I s w v) μ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v).integrable_comp hD₂F₁_int
    have h3 := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ v) hD₂I_int_v
    have h4 : (∫ s, D₂I s w v ∂μ) v = ∫ s, D₂I s w v v ∂μ := by simpa using h3.symm
    rw [h2, h4]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ hD₂I_eq_int w v s)
  · intro w v
    have heq : (fun s ↦ ∫ u, fderiv ℝ (fderiv ℝ (φ s)) u (actorMean x v s) (actorMean x v s)
        ∂(actorGaussianKernel x hx_meas σ w s)) = fun s ↦ D₂I s w v v :=
      funext fun s ↦ (hD₂I_eq_int w v s).symm
    rw [heq]
    have hmeas : Measurable fun s ↦ D₂I s w v v :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v).continuous.measurable
          |>.comp (hD₂I_meas w))
    exact hmeas.aestronglyMeasurable

theorem abs_sndFDeriv_comp_vecTanh_le_of_bdd {S : Type*} [MeasurableSpace S] {M : ℕ}
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat)
    (k : ℕ) (s : S) (u y : EuclideanSpace ℝ (Fin M)) :
    |fderiv ℝ (fderiv ℝ (fun u' ↦ QHat k (s, vecTanh u'))) u y y| ≤
      criticCurvatureSup QHat * ‖y‖ ^ 2 := by
  have h2 : ContDiff ℝ 2 fun u' ↦ QHat k (s, vecTanh u') := contDiff_comp_vecTanh (hC2 k s)
  rw [← fderiv_apply_eq_fderiv_fderiv h2 y y, sndFDeriv_comp_vecTanh_eq (hC2 k s) u y y]
  have hS_le : ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle1 : 1 - Real.tanh (u.ofLp i) ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh (u.ofLp i))]
    calc (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤ 1 * (y.ofLp i) ^ 2 :=
          mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ = (y.ofLp i) ^ 2 := one_mul _
  have hquad : |⟪y, Matrix.toEuclideanLin
      (actionSqrtDiagMatrix (vecTanh u) * legendreDiffOp (fun a ↦ QHat k (s, a)) (vecTanh u) *
        actionSqrtDiagMatrix (vecTanh u)) y⟫| ≤
      criticCurvatureSup QHat *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
    have : Nonempty S := ⟨s⟩
    have hop := euclMatrixOpNorm_legendreDiffOp_le_criticCurvatureSup hbdd k s (vecTanh u)
    have hzn : ‖Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y‖ ^ 2 =
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hzi : (Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y).ofLp i =
          √(1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i := by
        rw [actionSqrtDiagMatrix_def]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      rw [hzi, mul_pow, Real.sq_sqrt (by rw [Real.one_sub_tanh_sq]; positivity)]
    have hinner : ⟪y, Matrix.toEuclideanLin
        (actionSqrtDiagMatrix (vecTanh u) * legendreDiffOp (fun a ↦ QHat k (s, a)) (vecTanh u) *
          actionSqrtDiagMatrix (vecTanh u)) y⟫ =
        ⟪Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y,
          Matrix.toEuclideanLin (legendreDiffOp (fun a ↦ QHat k (s, a)) (vecTanh u))
            (Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y)⟫ := by
      have hadj : (Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u))).adjoint =
          Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          (isHermitian_actionSqrtDiagMatrix _).eq]
      have hmul : Matrix.toEuclideanLin
          (actionSqrtDiagMatrix (vecTanh u) * legendreDiffOp (fun a ↦ QHat k (s, a)) (vecTanh u) *
            actionSqrtDiagMatrix (vecTanh u)) y =
          Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u))
            (Matrix.toEuclideanLin (legendreDiffOp (fun a ↦ QHat k (s, a)) (vecTanh u))
              (Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y)) := by
        ext i
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec_mulVec]
        rw [Matrix.mul_assoc]
      rw [hmul, ← LinearMap.adjoint_inner_left, hadj]
    rw [hinner]
    have hS_nn : 0 ≤ ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by rw [Real.one_sub_tanh_sq]; positivity) (sq_nonneg _)
    calc |⟪Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y,
            Matrix.toEuclideanLin (legendreDiffOp (fun a ↦ QHat k (s, a)) (vecTanh u))
              (Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y)⟫|
        ≤ euclMatrixOpNorm (legendreDiffOp (fun a ↦ QHat k (s, a)) (vecTanh u)) *
            ‖Matrix.toEuclideanLin (actionSqrtDiagMatrix (vecTanh u)) y‖ ^ 2 :=
          abs_inner_toEuclideanLin_le_opNorm _ _
      _ ≤ criticCurvatureSup QHat *
            ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
          rw [hzn]
          exact mul_le_mul_of_nonneg_right hop hS_nn
  have hR_nn : 0 ≤ criticCurvatureSup QHat := by
    have : Nonempty S := ⟨s⟩; exact criticCurvatureSup_nonneg hbdd
  exact hquad.trans (mul_le_mul_of_nonneg_left hS_le hR_nn)

end Papers.arxiv_2609_35466
