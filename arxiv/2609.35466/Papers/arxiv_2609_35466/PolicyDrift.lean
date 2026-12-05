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

public import Papers.arxiv_2609_35466.ConstrainedMinimizer

/-!
# Target Policy Drift Bounds (Lemma 9 and Gibbs Counterpart)

Formalization of Lemma 9 and its classical Gibbs-target counterpart
for *An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `mirrorKLBound` ($M_J = K_{\Sigma, \mathrm{R}} + 2\widehat{Q}_{\max}/\tau$),
  `mirrorDriftConst` ($C_{\mathrm{drift}} = \kappa^{-1}(16\widehat{Q}_{\max} + 4\chi M_J)$),
  and `gibbsDriftConst` ($C_{\mathrm{drift,G}} = \kappa^{-1}\max\{8\widehat{Q}_{\max}, 4 M_G\}$).
* `lemma_policy_drift`:
  $\|w_*^{n+1} - w_*^n\|_2^2 \le C_{\mathrm{drift}}\lambda$ for all $n \in \mathbb{N}$.
* `gibbs_policy_drift` (`\label{cor:gibbs_actor_tracking}`, Eq. (1997)–(2005)):
  $\|w_{\mathrm{G},*}^{n+1} - w_{\mathrm{G},*}^n\|_2^2 \le
  C_{\mathrm{drift,G}}(\tau^{-1} + \chi\lambda)$ for all $n \in \mathbb{N}$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix F (`\label{lemma:policy_drift}`, Eq. (1314)–(1532)).
  * Appendix G (`\label{cor:gibbs_actor_tracking}`, Eq. (1955)–(2005)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Drift constants $M_J$, $C_{\mathrm{drift}}$, and $C_{\mathrm{drift,G}}$ -/

/-- Uniform KL bound constant $M_J := K_{\Sigma, \mathrm{R}} + \frac{2\widehat{Q}_{\max}}{\tau}$
(`main_arxiv.tex` Eq. (1457)–(1459), Eq. (1950)–(1952)). -/
def mirrorKLBound {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (σ : Fin M → ℝ) (R QMax : ℝ) : ℝ :=
  entropyLowerBound M σ R + 2 * QMax / mdp.tau

theorem mirrorKLBound_def {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (σ : Fin M → ℝ) (R QMax : ℝ) :
    mirrorKLBound mdp σ R QMax = entropyLowerBound M σ R + 2 * QMax / mdp.tau := by rfl

theorem mirrorKLBound_nonneg {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R QMax : ℝ} (hR : 0 ≤ R)
    (hQMax : 0 ≤ QMax) :
    0 ≤ mirrorKLBound mdp σ R QMax :=
  add_nonneg (entropyLowerBound_nonneg hσ hR)
    (div_nonneg (mul_nonneg zero_le_two hQMax) mdp.tau_pos.le)

/-- Mirror-descent policy drift constant
$C_{\mathrm{drift}} := \frac{1}{\kappa}(16\widehat{Q}_{\max} + 4\chi M_J)$
(`\label{lemma:policy_drift}`, `main_arxiv.tex` L1321). -/
def mirrorDriftConst {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R χ QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℝ :=
  (actorStrongConvexConst mdp x ρ σ R QHat)⁻¹ *
    (16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax)

theorem mirrorDriftConst_def {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R χ QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    mirrorDriftConst mdp x ρ σ R χ QMax QHat =
      (actorStrongConvexConst mdp x ρ σ R QHat)⁻¹ *
        (16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax) := by rfl

theorem mirrorDriftConst_nonneg {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (ρ : Measure S)
    (hpos : HasPosFeatureEigenvalue x ρ) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    {R χ QMax : ℝ} (hR : 0 ≤ R) (hχ : 0 ≤ χ) (hQMax : 0 ≤ QMax)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hcurv : criticCurvatureSup QHat / 2 < mdp.tau) :
    0 ≤ mirrorDriftConst mdp x ρ σ R χ QMax QHat := by
  have hκ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  have hMJ := mirrorKLBound_nonneg mdp hσ hR hQMax
  rw [mirrorDriftConst_def]
  exact mul_nonneg (inv_nonneg.mpr hκ.le) (by nlinarith)

/-- Gibbs-target policy drift constant
$C_{\mathrm{drift,G}} := \frac{1}{\kappa}\max\{8\widehat{Q}_{\max}, 4 M_G\}$
(`main_arxiv.tex` Eq. (2004)–(2005)). -/
def gibbsDriftConst {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℝ :=
  (actorStrongConvexConst mdp x ρ σ R QHat)⁻¹ *
    max (8 * QMax) (4 * mirrorKLBound mdp σ R QMax)

theorem gibbsDriftConst_def {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    gibbsDriftConst mdp x ρ σ R QMax QHat =
      (actorStrongConvexConst mdp x ρ σ R QHat)⁻¹ *
        max (8 * QMax) (4 * mirrorKLBound mdp σ R QMax) := by rfl

theorem gibbsDriftConst_nonneg {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (ρ : Measure S)
    (hpos : HasPosFeatureEigenvalue x ρ) (σ : Fin M → ℝ) (R : ℝ)
    {QMax : ℝ} (hQMax : 0 ≤ QMax)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hcurv : criticCurvatureSup QHat / 2 < mdp.tau) :
    0 ≤ gibbsDriftConst mdp x ρ σ R QMax QHat := by
  have hκ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  rw [gibbsDriftConst_def]
  exact mul_nonneg (inv_nonneg.mpr hκ.le) (le_max_of_le_left (by linarith))

/-! ### Target-potential oscillation and EMA replay oscillation bounds -/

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

private lemma integrable_log_cosh_coord_gauss {M : ℕ} (m : EuclideanSpace ℝ (Fin M))
    (σ : Fin M → ℝ) (i : Fin M) :
    Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ Real.log (Real.cosh (u.ofLp i)))
      (multivariateGaussian m (diagCov σ)) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin M)) := PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i
  have hL1 : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ |u.ofLp i|)
      (multivariateGaussian m (diagCov σ)) :=
    (IsGaussian.integrable_dual (multivariateGaussian m (diagCov σ)) L).norm
  refine hL1.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
  · exact (Real.measurable_log.comp (Real.continuous_cosh.comp
      (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i)).measurable).aestronglyMeasurable
  · have hnn : 0 ≤ Real.log (Real.cosh (u.ofLp i)) := Real.log_nonneg (Real.one_le_cosh _)
    rw [Real.norm_of_nonneg hnn]
    have hcosh : Real.cosh (u.ofLp i) ≤ Real.exp |u.ofLp i| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self (u.ofLp i)),
        Real.exp_le_exp.mpr (neg_le_abs (u.ofLp i))]
    simpa [Real.log_exp] using Real.log_le_log (Real.cosh_pos _) hcosh

private lemma integrable_actorPotential_inner {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S) :
    Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
      (actorGaussianKernel x hx σ w s) := by
  rw [actorGaussianKernel_apply]
  have hcosh : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)))
      (multivariateGaussian (actorMean x w s) (diagCov σ)) := by
    refine Integrable.const_mul ?_ 2
    exact integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_log_cosh_coord_gauss (actorMean x w s) σ i
  have hg : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ g (s, vecTanh u))
      (multivariateGaussian (actorMean x w s) (diagCov σ)) :=
    ((g.compL (fun u ↦ (s, vecTanh u))
      (measurable_const.prodMk (measurable_vecTanh M))).integrable _).congr
      (Eventually.of_forall fun u ↦ BoundedBorelMap.compL_apply _ _ g u)
  exact hcosh.add hg

private lemma abs_actorObjective_gibbsKernel_sub_diff_le {S : Type*} [MeasurableSpace S]
    {M d : ℕ} {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsProbabilityMeasure μ]
    (w w' : EuclideanSpace ℝ (Fin d)) (g₁ g₂ : BoundedBorelMap (S × ActionSpace M) ℝ) :
    |(actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel g₁) -
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel g₂)) -
      (actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g₁) -
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g₂))| ≤
      2 * ‖g₁ - g₂‖ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hterm_le : ∀ v : EuclideanSpace ℝ (Fin d),
      |(∫ s, ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₁ (s, vecTanh u))
            ∂(actorGaussianKernel x hx_meas σ v s) ∂μ) -
        (∫ s, ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₂ (s, vecTanh u))
            ∂(actorGaussianKernel x hx_meas σ v s) ∂μ)| ≤ ‖g₁ - g₂‖ := by
    intro v
    have hi₁ := integrable_state_actorPotential hx hσ v g₁ μ
    have hi₂ := integrable_state_actorPotential hx hσ v g₂ μ
    rw [← integral_sub hi₁ hi₂]
    have hpt : ∀ s : S,
        (∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₁ (s, vecTanh u))
            ∂(actorGaussianKernel x hx_meas σ v s)) -
          (∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₂ (s, vecTanh u))
            ∂(actorGaussianKernel x hx_meas σ v s)) =
          ∫ u, (g₁ (s, vecTanh u) - g₂ (s, vecTanh u))
            ∂(actorGaussianKernel x hx_meas σ v s) := by
      intro s
      rw [← integral_sub (integrable_actorPotential_inner x hx_meas σ v g₁ s)
        (integrable_actorPotential_inner x hx_meas σ v g₂ s)]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
    simp_rw [hpt]
    have hstate_norm : ∀ s : S,
        ‖∫ u, (g₁ (s, vecTanh u) - g₂ (s, vecTanh u))
          ∂(actorGaussianKernel x hx_meas σ v s)‖ ≤ ‖g₁ - g₂‖ := by
      intro s
      have hle := norm_integral_le_of_norm_le_const
        (μ := actorGaussianKernel x hx_meas σ v s) (C := ‖g₁ - g₂‖)
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs]
          simpa [BoundedBorelMap.sub_apply] using (g₁ - g₂).norm_coe_le_norm (s, vecTanh u))
      simpa [probReal_univ, mul_one] using hle
    have hmeas_diff : AEStronglyMeasurable (fun s ↦
        ∫ u, (g₁ (s, vecTanh u) - g₂ (s, vecTanh u))
          ∂(actorGaussianKernel x hx_meas σ v s)) μ :=
      (hi₁.sub hi₂).aestronglyMeasurable.congr (Eventually.of_forall hpt)
    have htot := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖g₁ - g₂‖)
      (Eventually.of_forall hstate_norm)
    simpa [Real.norm_eq_abs, probReal_univ, mul_one] using htot
  have hcancel :
      (actorObjective x hx_meas σ μ w (gibbsKernel g₁) -
          actorObjective x hx_meas σ μ w (gibbsKernel g₂)) -
        (actorObjective x hx_meas σ μ w' (gibbsKernel g₁) -
          actorObjective x hx_meas σ μ w' (gibbsKernel g₂)) =
        ((∫ s, ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₁ (s, vecTanh u))
              ∂(actorGaussianKernel x hx_meas σ w s) ∂μ) -
          (∫ s, ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₂ (s, vecTanh u))
              ∂(actorGaussianKernel x hx_meas σ w s) ∂μ)) -
        ((∫ s, ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₁ (s, vecTanh u))
              ∂(actorGaussianKernel x hx_meas σ w' s) ∂μ) -
          (∫ s, ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g₂ (s, vecTanh u))
              ∂(actorGaussianKernel x hx_meas σ w' s) ∂μ)) := by
    rw [actorObjective_gibbsKernel_eq hx hσ μ w g₁,
      actorObjective_gibbsKernel_eq hx hσ μ w g₂,
      actorObjective_gibbsKernel_eq hx hσ μ w' g₁,
      actorObjective_gibbsKernel_eq hx hσ μ w' g₂]
    ring
  rw [hcancel]
  exact (abs_sub _ _).trans (by linarith [hterm_le w, hterm_le w'])

private lemma norm_mirrorCumPot_le_div {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax) (n : ℕ) :
    ‖mirrorCumPot mdp lam QHat n‖ ≤ QMax / mdp.tau := by
  refine (BoundedBorelMap.norm_le (div_nonneg hQMax mdp.tau_pos.le)).mpr fun sa ↦ ?_
  rw [mirrorCumPot_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
  have hβ₀ : 0 ≤ 1 - mdp.tau * lam := sub_nonneg.mpr hτlam
  have hsum_le : |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k sa| ≤
      (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax := by
    calc |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k sa|
        ≤ ∑ k ∈ Finset.range (n + 1), |(1 - mdp.tau * lam) ^ (n - k) * QHat k sa| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QMax := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₀ _)]
          exact mul_le_mul_of_nonneg_left ((QHat k).norm_coe_le_norm sa |>.trans (hQ k))
            (pow_nonneg hβ₀ _)
      _ = (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax :=
          (Finset.sum_mul _ _ _).symm
  have hgeom : (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * (mdp.tau * lam) =
      1 - (1 - mdp.tau * lam) ^ (n + 1) := by
    have hrefl : ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) =
        ∑ j ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ j := by
      simpa using Finset.sum_range_reflect (fun k ↦ (1 - mdp.tau * lam) ^ k) (n + 1)
    have hx := geom_sum_mul_neg (1 - mdp.tau * lam) (n + 1)
    rw [hrefl]
    rwa [show 1 - (1 - mdp.tau * lam) = mdp.tau * lam by ring] at hx
  have hτlam_pos : 0 < mdp.tau * lam := mul_pos mdp.tau_pos hlam
  have hsum_inv : ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) ≤
      (mdp.tau * lam)⁻¹ := by
    rw [← one_div, le_div_iff₀ hτlam_pos]
    exact hgeom.le.trans (by linarith [pow_nonneg hβ₀ (n + 1)])
  calc lam * |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k sa|
      ≤ lam * ((∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax) :=
        mul_le_mul_of_nonneg_left hsum_le hlam.le
    _ ≤ lam * ((mdp.tau * lam)⁻¹ * QMax) := by gcongr
    _ = QMax / mdp.tau := by
        have hlam_ne := hlam.ne'; have htau_ne := mdp.tau_pos.ne'; field_simp

private lemma norm_mirrorPot_succ_sub_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax) (n : ℕ) :
    let g : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ := fun m ↦ match m with
      | 0 => 0
      | k + 1 => mirrorCumPot mdp lam QHat k
    ‖g (n + 1) - g n‖ ≤ 2 * lam * QMax := by
  intro g
  refine (BoundedBorelMap.norm_le (mul_nonneg (mul_nonneg zero_le_two hlam.le) hQMax)).mpr
    fun sa ↦ ?_
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
  cases n with
  | zero =>
      dsimp only [g]
      rw [BoundedBorelMap.zero_apply, sub_zero, mirrorCumPot_apply]
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, tsub_self, pow_zero,
        one_mul, abs_mul, abs_of_pos hlam]
      have h1 : lam * |QHat 0 sa| ≤ lam * QMax :=
        mul_le_mul_of_nonneg_left ((QHat 0).norm_coe_le_norm sa |>.trans (hQ 0)) hlam.le
      exact h1.trans (by linarith [mul_nonneg hlam.le hQMax])
  | succ k =>
      dsimp only [g]
      have hrec : mirrorCumPot mdp lam QHat (k + 1) sa =
          (1 - mdp.tau * lam) * mirrorCumPot mdp lam QHat k sa + lam * QHat (k + 1) sa := by
        rw [mirrorCumPot_apply, mirrorCumPot_apply, Finset.sum_range_succ, tsub_self, pow_zero,
          one_mul]
        have hsum :
            (∑ j ∈ Finset.range (k + 1), (1 - mdp.tau * lam) ^ (k + 1 - j) * QHat j sa) =
            (1 - mdp.tau * lam) *
              ∑ j ∈ Finset.range (k + 1), (1 - mdp.tau * lam) ^ (k - j) * QHat j sa := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
          ring
        rw [hsum]
        ring
      have hdiff : mirrorCumPot mdp lam QHat (k + 1) sa - mirrorCumPot mdp lam QHat k sa =
          -(mdp.tau * lam) * mirrorCumPot mdp lam QHat k sa + lam * QHat (k + 1) sa := by
        linarith
      rw [hdiff]
      have h1 : |-(mdp.tau * lam) * mirrorCumPot mdp lam QHat k sa| ≤ lam * QMax := by
        rw [abs_mul, abs_neg, abs_of_pos (mul_pos mdp.tau_pos hlam)]
        calc mdp.tau * lam * |mirrorCumPot mdp lam QHat k sa|
            ≤ mdp.tau * lam * (QMax / mdp.tau) :=
              mul_le_mul_of_nonneg_left
                ((mirrorCumPot mdp lam QHat k).norm_coe_le_norm sa |>.trans
                  (norm_mirrorCumPot_le_div mdp hlam hτlam hQMax QHat hQ k))
                (mul_pos mdp.tau_pos hlam).le
          _ = lam * QMax := by have := mdp.tau_pos.ne'; field_simp
      have h2 : |lam * QHat (k + 1) sa| ≤ lam * QMax := by
        rw [abs_mul, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left ((QHat (k + 1)).norm_coe_le_norm sa |>.trans (hQ (k + 1)))
          hlam.le
      exact (abs_add_le _ _).trans (by linarith)

private lemma norm_gibbsPot_succ_sub_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {QMax : ℝ} (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax) (n : ℕ) :
    let g : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ := fun m ↦ match m with
      | 0 => 0
      | k + 1 => mdp.tau⁻¹ • QHat k
    ‖g (n + 1) - g n‖ ≤ 2 * QMax / mdp.tau := by
  intro g
  have hdiv_nn : 0 ≤ QMax / mdp.tau := div_nonneg hQMax mdp.tau_pos.le
  refine (BoundedBorelMap.norm_le (div_nonneg (mul_nonneg zero_le_two hQMax) mdp.tau_pos.le)).mpr
    fun sa ↦ ?_
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
  have hterm : ∀ k, |(mdp.tau⁻¹ • QHat k) sa| ≤ QMax / mdp.tau := fun k ↦ by
    rw [BoundedBorelMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr mdp.tau_pos),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((QHat k).norm_coe_le_norm sa |>.trans (hQ k))
      mdp.tau_pos.le
  have htwo : 2 * QMax / mdp.tau = QMax / mdp.tau + QMax / mdp.tau := by ring
  cases n with
  | zero =>
      dsimp only [g]
      rw [BoundedBorelMap.zero_apply, sub_zero]
      exact (hterm 0).trans (by rw [htwo]; linarith)
  | succ k =>
      dsimp only [g]
      exact (abs_sub _ _).trans (by rw [htwo]; linarith [hterm (k + 1), hterm k])

private lemma abs_integral_ema_step_sub_le {S : Type*} [MeasurableSpace S]
    {ρNext ρCurr ν : Measure S} [IsProbabilityMeasure ρCurr] [IsProbabilityMeasure ν]
    {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hρNext : ρNext = ENNReal.ofReal (1 - α) • ρCurr + ENNReal.ofReal α • ν)
    {f : S → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ s, |f s| ≤ M) :
    |(∫ s, f s ∂ρNext) - ∫ s, f s ∂ρCurr| ≤ 2 * α * M := by
  have hf_ρ : Integrable f ρCurr :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hf_bdd s)
  have hf_ν : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hf_bdd s)
  have heq : (∫ s, f s ∂ρNext) - ∫ s, f s ∂ρCurr = α * ((∫ s, f s ∂ν) - ∫ s, f s ∂ρCurr) := by
    rw [hρNext, integral_add_measure (hf_ρ.smul_measure ENNReal.ofReal_ne_top)
        (hf_ν.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁), ENNReal.toReal_ofReal hα₀, smul_eq_mul,
      smul_eq_mul]
    ring
  have h1 : |∫ s, f s ∂ρCurr| ≤ M := by
    have hle := norm_integral_le_of_norm_le_const (μ := ρCurr) (C := M)
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hf_bdd s)
    simpa [Real.norm_eq_abs, probReal_univ, mul_one] using hle
  have h2 : |∫ s, f s ∂ν| ≤ M := by
    have hle := norm_integral_le_of_norm_le_const (μ := ν) (C := M)
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hf_bdd s)
    simpa [Real.norm_eq_abs, probReal_univ, mul_one] using hle
  rw [heq, abs_mul, abs_of_nonneg hα₀]
  calc α * |(∫ s, f s ∂ν) - ∫ s, f s ∂ρCurr|
      ≤ α * (|∫ s, f s ∂ν| + |∫ s, f s ∂ρCurr|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hα₀
    _ ≤ α * (M + M) := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hα₀
    _ = 2 * α * M := by ring

private lemma abs_replay_kl_diff_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) (σ : Fin M → ℝ) {R : ℝ}
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {QMax : ℝ}
    (wPrev : EuclideanSpace ℝ (Fin d)) {ρCurr ρNext : Measure S}
    [IsProbabilityMeasure ρCurr]
    (hρNext : ρNext = ENNReal.ofReal (1 - χ * lam) • ρCurr +
      ENNReal.ofReal (χ * lam) •
        occMeasure mdp (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ wPrev) ρ)
    (π_n : Kernel S (ActionSpace M)) [IsMarkovKernel π_n]
    (hπ_kl : ∀ {w : EuclideanSpace ℝ (Fin d)}, w ∈ paramBall d R → ∀ s : S,
      (klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) (π_n s)).toReal ≤
        mirrorKLBound mdp σ R QMax)
    {w w' : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R) (hw' : w' ∈ paramBall d R) :
    |(actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ ρNext w π_n -
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ ρCurr w π_n) -
      (actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ ρNext w' π_n -
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ ρCurr w' π_n)| ≤
      2 * (χ * lam) * mirrorKLBound mdp σ R QMax := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let _ : IsProbabilityMeasure ρNext := by
    rw [hρNext]
    constructor
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hχ₁) hχ₀, sub_add_cancel, ENNReal.ofReal_one]
  let F : EuclideanSpace ℝ (Fin d) → S → ℝ := fun v s ↦
    (klDiv (actorPolicy x hx_meas σ v s) (π_n s)).toReal
  have hF_meas : ∀ v : EuclideanSpace ℝ (Fin d), Measurable (F v) := fun v ↦
    (Kernel.measurable_klDiv (actorPolicy x hx_meas σ v) π_n).ennreal_toReal
  let f : S → ℝ := fun s ↦ F w s - F w' s
  have hf_meas : Measurable f := (hF_meas w).sub (hF_meas w')
  have hf_bdd : ∀ s : S, |f s| ≤ mirrorKLBound mdp σ R QMax := by
    intro s
    have hw_lo : 0 ≤ F w s := ENNReal.toReal_nonneg
    have hw'_lo : 0 ≤ F w' s := ENNReal.toReal_nonneg
    have hw_hi : F w s ≤ mirrorKLBound mdp σ R QMax := hπ_kl hw s
    have hw'_hi : F w' s ≤ mirrorKLBound mdp σ R QMax := hπ_kl hw' s
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_int : ∀ (v : EuclideanSpace ℝ (Fin d)) (_hv : v ∈ paramBall d R)
      (μ : Measure S) [IsFiniteMeasure μ], Integrable (F v) μ := fun v hv μ _ ↦
    Integrable.of_bound (hF_meas v).aestronglyMeasurable (mirrorKLBound mdp σ R QMax)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact hπ_kl hv s)
  have hre : (actorObjective x hx_meas σ ρNext w π_n - actorObjective x hx_meas σ ρCurr w π_n) -
      (actorObjective x hx_meas σ ρNext w' π_n - actorObjective x hx_meas σ ρCurr w' π_n) =
      (∫ s, f s ∂ρNext) - ∫ s, f s ∂ρCurr := by
    simp only [actorObjective_def]
    have h1 : (∫ s, F w s ∂ρNext) - (∫ s, F w' s ∂ρNext) = ∫ s, f s ∂ρNext :=
      (integral_sub (hF_int w hw ρNext) (hF_int w' hw' ρNext)).symm
    have h2 : (∫ s, F w s ∂ρCurr) - (∫ s, F w' s ∂ρCurr) = ∫ s, f s ∂ρCurr :=
      (integral_sub (hF_int w hw ρCurr) (hF_int w' hw' ρCurr)).symm
    change ((∫ s, F w s ∂ρNext) - (∫ s, F w s ∂ρCurr)) -
        ((∫ s, F w' s ∂ρNext) - (∫ s, F w' s ∂ρCurr)) = (∫ s, f s ∂ρNext) - ∫ s, f s ∂ρCurr
    linarith
  rw [hre]
  exact abs_integral_ema_step_sub_le hχ₀ hχ₁ hρNext hf_meas hf_bdd

/-! ### Lemma 9 (`lemma:policy_drift`) and Gibbs Drift Bound -/

private lemma drift_quad_step {d : ℕ} {κ B₁ B₂ : ℝ}
    {J₁₁ J₁₀ J₀₀ : EuclideanSpace ℝ (Fin d) → ℝ} {wCurr wNext : EuclideanSpace ℝ (Fin d)}
    (hqg : (κ / 2) * ‖wCurr - wNext‖ ^ 2 ≤ J₁₁ wCurr - J₁₁ wNext)
    (hmin : J₀₀ wCurr ≤ J₀₀ wNext)
    (hpot : |(J₁₁ wCurr - J₁₀ wCurr) - (J₁₁ wNext - J₁₀ wNext)| ≤ B₁)
    (hrep : |(J₁₀ wCurr - J₀₀ wCurr) - (J₁₀ wNext - J₀₀ wNext)| ≤ B₂) :
    (κ / 2) * ‖wNext - wCurr‖ ^ 2 ≤ B₁ + B₂ := by
  have hD_le : (J₁₁ wCurr - J₀₀ wCurr) - (J₁₁ wNext - J₀₀ wNext) ≤ B₁ + B₂ := by
    have hsplit : (J₁₁ wCurr - J₀₀ wCurr) - (J₁₁ wNext - J₀₀ wNext) =
        ((J₁₁ wCurr - J₁₀ wCurr) - (J₁₁ wNext - J₁₀ wNext)) +
          ((J₁₀ wCurr - J₀₀ wCurr) - (J₁₀ wNext - J₀₀ wNext)) := by ring
    rw [hsplit]
    exact add_le_add ((le_abs_self _).trans hpot) ((le_abs_self _).trans hrep)
  have hJ_le : J₁₁ wCurr - J₁₁ wNext ≤ (J₁₁ wCurr - J₀₀ wCurr) - (J₁₁ wNext - J₀₀ wNext) := by
    linarith
  rw [norm_sub_rev]
  exact hqg.trans (hJ_le.trans hD_le)

/-- **Lemma 9 (`\label{lemma:policy_drift}`, `main_arxiv.tex` L1314–1532)**:
for every $n \in \mathbb{N}$, the constrained mirror-descent objective minimizers satisfy
$\|w_*^{n+1} - w_*^n\|_2^2 \le C_{\mathrm{drift}} \lambda$. -/
theorem lemma_policy_drift {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} (hR : 0 ≤ R)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (hpos : HasPosFeatureEigenvalue x ρ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QMax : ℝ} (hQMax : 0 ≤ QMax)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a))) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let wStar := fun m ↦ actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat m
    ‖wStar (n + 1) - wStar n‖ ^ 2 ≤
      mirrorDriftConst mdp x ρ σ R χ QMax QHat * lam := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left mdp.tau_pos).mp hlam_pos
  set κ := actorStrongConvexConst mdp x ρ σ R QHat
  have hκ_pos : 0 < κ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  let wStar : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat m
  let ρSeq : ℕ → Measure S := fun m ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat m
  let πSeq : ℕ → Kernel S (ActionSpace M) := mirrorTarget mdp lam QHat
  have : IsProbabilityMeasure (ρSeq n) :=
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  have : IsProbabilityMeasure (ρSeq (n + 1)) :=
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat (n + 1)
  obtain ⟨hw_mem_n, hw_min_n⟩ :=
    actorMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat n
  obtain ⟨hw_mem_succ, hw_min_succ⟩ :=
    actorMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat (n + 1)
  have hsc := strongConvexOn_actorObjective_mirrorTarget mdp hx hσ R hχ₀ hχ₁ h ρ w₀
    hlam_pos hlam_lt hC2 hbdd hcurv (n + 1)
  have hdiff := differentiable_actorObjective_mirrorTarget mdp hx hσ (ρSeq (n + 1)) lam QHat (n + 1)
  have hqg : (κ / 2) * ‖wStar n - wStar (n + 1)‖ ^ 2 ≤
      actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar n) (πSeq (n + 1)) -
        actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar (n + 1)) (πSeq (n + 1)) :=
    half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn hsc hdiff hw_mem_succ hw_min_succ hw_mem_n
  have hmin_n_le :
      actorObjective x hx_meas σ (ρSeq n) (wStar n) (πSeq n) ≤
        actorObjective x hx_meas σ (ρSeq n) (wStar (n + 1)) (πSeq n) :=
    hw_min_n hw_mem_succ
  let g : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => mirrorCumPot mdp lam QHat k
  have hpot_diff :
      |(actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar n) (πSeq (n + 1)) -
          actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar n) (πSeq n)) -
        (actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar (n + 1)) (πSeq (n + 1)) -
          actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar (n + 1)) (πSeq n))| ≤
        8 * lam * QMax := by
    dsimp only [πSeq]
    rw [mirrorTarget_eq_gibbsKernel mdp lam QHat (n + 1),
      mirrorTarget_eq_gibbsKernel mdp lam QHat n]
    have h1 := abs_actorObjective_gibbsKernel_sub_diff_le hx hσ (ρSeq (n + 1))
      (wStar n) (wStar (n + 1)) (g (n + 1)) (g n)
    have h2 : ‖g (n + 1) - g n‖ ≤ 2 * lam * QMax :=
      norm_mirrorPot_succ_sub_le mdp hlam hlam_lt.le hQMax QHat hQ n
    have h3 := mul_le_mul_of_nonneg_left h2 zero_le_two
    have hnn : 0 ≤ lam * QMax := mul_nonneg hlam.le hQMax
    exact h1.trans (h3.trans (by linarith))
  have hρNext : ρSeq (n + 1) = ENNReal.ofReal (1 - χ * lam) • ρSeq n +
      ENNReal.ofReal (χ * lam) •
        occMeasure mdp (actorPolicy x hx_meas σ
          (projectedSACState mdp x hx_meas σ R χ lam h ρ w₀ (mirrorTarget mdp lam QHat) n).1)
          ρ := by
    dsimp only [ρSeq]
    rw [replayIter_def, replayIter_def, projectedSACState_succ_snd]
  have hrep_diff :
      |(actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar n) (πSeq n) -
          actorObjective x hx_meas σ (ρSeq n) (wStar n) (πSeq n)) -
        (actorObjective x hx_meas σ (ρSeq (n + 1)) (wStar (n + 1)) (πSeq n) -
          actorObjective x hx_meas σ (ρSeq n) (wStar (n + 1)) (πSeq n))| ≤
        2 * (χ * lam) * mirrorKLBound mdp σ R QMax :=
    abs_replay_kl_diff_le mdp hx σ hχ₀ hχ₁ ρ
      (projectedSACState mdp x hx_meas σ R χ lam h ρ w₀ (mirrorTarget mdp lam QHat) n).1
      hρNext (πSeq n)
      (fun hw s ↦ klDiv_actorPolicy_mirrorTarget_le mdp hx hσ hlam hlam_lt.le hQMax QHat hQ hw
        n s)
      hw_mem_n hw_mem_succ
  have hkap := drift_quad_step
    (J₁₁ := fun w ↦ actorObjective x hx_meas σ (ρSeq (n + 1)) w (πSeq (n + 1)))
    (J₁₀ := fun w ↦ actorObjective x hx_meas σ (ρSeq (n + 1)) w (πSeq n))
    (J₀₀ := fun w ↦ actorObjective x hx_meas σ (ρSeq n) w (πSeq n))
    hqg hmin_n_le hpot_diff hrep_diff
  rw [mirrorDriftConst_def]
  have hmul := mul_le_mul_of_nonneg_left hkap (by positivity : 0 ≤ 2 * κ⁻¹)
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  calc ‖wStar (n + 1) - wStar n‖ ^ 2
      = 2 * κ⁻¹ * ((κ / 2) * ‖wStar (n + 1) - wStar n‖ ^ 2) := by
        field_simp [hκ_ne]
    _ ≤ 2 * κ⁻¹ * (8 * lam * QMax + 2 * (χ * lam) * mirrorKLBound mdp σ R QMax) := hmul
    _ = κ⁻¹ * (16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax) * lam := by ring

/-- **Gibbs-target policy drift bound** (`\label{cor:gibbs_actor_tracking}`,
`main_arxiv.tex` Eq. (1997)–(2005)): for every $n \in \mathbb{N}$,
$\|w_{\mathrm{G},*}^{n+1} - w_{\mathrm{G},*}^n\|_2^2 \le
C_{\mathrm{drift,G}} (\tau^{-1} + \chi\lambda)$. -/
theorem gibbs_policy_drift {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} (hR : 0 ≤ R)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (hpos : HasPosFeatureEigenvalue x ρ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {QMax : ℝ} (hQMax : 0 ≤ QMax)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a))) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let wGStar := fun m ↦ gibbsMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat m
    ‖wGStar (n + 1) - wGStar n‖ ^ 2 ≤
      gibbsDriftConst mdp x ρ σ R QMax QHat * (mdp.tau⁻¹ + χ * lam) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  set κ := actorStrongConvexConst mdp x ρ σ R QHat
  have hκ_pos : 0 < κ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  let wGStar : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    gibbsMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat m
  let ρSeq : ℕ → Measure S := fun m ↦ gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat m
  let πSeq : ℕ → Kernel S (ActionSpace M) := gibbsTarget mdp QHat
  have : IsProbabilityMeasure (ρSeq n) :=
    isProbabilityMeasure_gibbsReplayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  have : IsProbabilityMeasure (ρSeq (n + 1)) :=
    isProbabilityMeasure_gibbsReplayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat (n + 1)
  obtain ⟨hw_mem_n, hw_min_n⟩ :=
    gibbsMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat n
  obtain ⟨hw_mem_succ, hw_min_succ⟩ :=
    gibbsMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat (n + 1)
  have hsc := strongConvexOn_actorObjective_gibbsTarget mdp hx hσ R hχ₀ hχ₁ h ρ w₀
    hC2 hbdd hcurv (n + 1)
  have hdiff := differentiable_actorObjective_gibbsTarget mdp hx hσ (ρSeq (n + 1)) QHat (n + 1)
  have hqg : (κ / 2) * ‖wGStar n - wGStar (n + 1)‖ ^ 2 ≤
      actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar n) (πSeq (n + 1)) -
        actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar (n + 1)) (πSeq (n + 1)) :=
    half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn hsc hdiff hw_mem_succ hw_min_succ hw_mem_n
  have hmin_n_le :
      actorObjective x hx_meas σ (ρSeq n) (wGStar n) (πSeq n) ≤
        actorObjective x hx_meas σ (ρSeq n) (wGStar (n + 1)) (πSeq n) :=
    hw_min_n hw_mem_succ
  let g : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => mdp.tau⁻¹ • QHat k
  have hpot_diff :
      |(actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar n) (πSeq (n + 1)) -
          actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar n) (πSeq n)) -
        (actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar (n + 1)) (πSeq (n + 1)) -
          actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar (n + 1)) (πSeq n))| ≤
        4 * QMax / mdp.tau := by
    dsimp only [πSeq]
    rw [gibbsTarget_eq_gibbsKernel mdp QHat (n + 1),
      gibbsTarget_eq_gibbsKernel mdp QHat n]
    have h1 := abs_actorObjective_gibbsKernel_sub_diff_le hx hσ (ρSeq (n + 1))
      (wGStar n) (wGStar (n + 1)) (g (n + 1)) (g n)
    have h2 : ‖g (n + 1) - g n‖ ≤ 2 * QMax / mdp.tau :=
      norm_gibbsPot_succ_sub_le mdp hQMax QHat hQ n
    have h3 := mul_le_mul_of_nonneg_left h2 zero_le_two
    exact h1.trans (h3.trans (le_of_eq (by ring)))
  have hρNext : ρSeq (n + 1) = ENNReal.ofReal (1 - χ * lam) • ρSeq n +
      ENNReal.ofReal (χ * lam) •
        occMeasure mdp (actorPolicy x hx_meas σ
          (projectedSACState mdp x hx_meas σ R χ lam h ρ w₀ (gibbsTarget mdp QHat) n).1)
          ρ := by
    dsimp only [ρSeq]
    rw [gibbsReplayIter_def, gibbsReplayIter_def, projectedSACState_succ_snd]
  have hrep_diff :
      |(actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar n) (πSeq n) -
          actorObjective x hx_meas σ (ρSeq n) (wGStar n) (πSeq n)) -
        (actorObjective x hx_meas σ (ρSeq (n + 1)) (wGStar (n + 1)) (πSeq n) -
          actorObjective x hx_meas σ (ρSeq n) (wGStar (n + 1)) (πSeq n))| ≤
        2 * (χ * lam) * mirrorKLBound mdp σ R QMax :=
    abs_replay_kl_diff_le mdp hx σ hχ₀ hχ₁ ρ
      (projectedSACState mdp x hx_meas σ R χ lam h ρ w₀ (gibbsTarget mdp QHat) n).1
      hρNext (πSeq n)
      (fun hw s ↦ klDiv_actorPolicy_gibbsTarget_le mdp hx hσ hQMax QHat hQ hw n s)
      hw_mem_n hw_mem_succ
  have hkap := drift_quad_step
    (J₁₁ := fun w ↦ actorObjective x hx_meas σ (ρSeq (n + 1)) w (πSeq (n + 1)))
    (J₁₀ := fun w ↦ actorObjective x hx_meas σ (ρSeq (n + 1)) w (πSeq n))
    (J₀₀ := fun w ↦ actorObjective x hx_meas σ (ρSeq n) w (πSeq n))
    hqg hmin_n_le hpot_diff hrep_diff
  rw [gibbsDriftConst_def]
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  set M_max := max (8 * QMax) (4 * mirrorKLBound mdp σ R QMax)
  have hbound : 2 * (4 * QMax / mdp.tau + 2 * (χ * lam) * mirrorKLBound mdp σ R QMax) ≤
      M_max * (mdp.tau⁻¹ + χ * lam) := by
    have h1 : 8 * QMax ≤ M_max := le_max_left _ _
    have h2 : 4 * mirrorKLBound mdp σ R QMax ≤ M_max := le_max_right _ _
    have htau_inv : 0 ≤ mdp.tau⁻¹ := (inv_pos.mpr mdp.tau_pos).le
    calc 2 * (4 * QMax / mdp.tau + 2 * (χ * lam) * mirrorKLBound mdp σ R QMax)
        = (8 * QMax) * mdp.tau⁻¹ + (4 * mirrorKLBound mdp σ R QMax) * (χ * lam) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ M_max * mdp.tau⁻¹ + M_max * (χ * lam) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 htau_inv)
            (mul_le_mul_of_nonneg_right h2 hχ₀)
      _ = M_max * (mdp.tau⁻¹ + χ * lam) := by ring
  calc ‖wGStar (n + 1) - wGStar n‖ ^ 2
      = κ⁻¹ * (2 * ((κ / 2) * ‖wGStar (n + 1) - wGStar n‖ ^ 2)) := by
        field_simp [hκ_ne]
    _ ≤ κ⁻¹ * (2 * (4 * QMax / mdp.tau + 2 * (χ * lam) * mirrorKLBound mdp σ R QMax)) := by
        gcongr
    _ ≤ κ⁻¹ * (M_max * (mdp.tau⁻¹ + χ * lam)) := by gcongr
    _ = κ⁻¹ * M_max * (mdp.tau⁻¹ + χ * lam) := by ring

end Papers.arxiv_2609_35466
