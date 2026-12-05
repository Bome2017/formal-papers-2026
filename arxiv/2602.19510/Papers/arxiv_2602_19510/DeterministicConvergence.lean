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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deterministic Convergence of Unrolled Data Mixing with Approximate Hessian

Deterministic convergence guarantees, hypergradient bias bounds, logarithmic horizon scaling, and
isotropic Hessian approximation for bilevel data mixing (`arXiv:2602.19510v1`).

## Main declarations & source correspondence
* Section 5.2:
  `thm_main_convergence`, `rmk_det_horizon_scaling`.
* Appendix C: `mirrorStep_regret_le_sum_norm_sq`,
  `lem1_mirror_descent_regret`, `detRadius`, `norm_alg2Theta_zero_sub_thetaStar_le`,
  `alg2Theta_mem_trajectoryTube`, `lem3_hypergrad_term_error`, `norm_approxHypergrad_le`,
  `norm_coordGrad_outerObj_sub_approxHypergrad_le`, `detReducibleError`, `detBudgetError`,
  `thm2_detailed_convergence`, `isBigO_detBudgetError_ceil_log`.
* Appendix E: `isHessianApproximator_isotropicHessianApprox`.
* Errata: `HasDomainCurvature` and `HasGradNormBoundOn` on `trajectoryTube ℓ R`
  repair global Lipschitzness; see `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2602_19510
open Set Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Gradient BigOperators InnerProductSpace Topology ENNReal NNReal

private lemma simplex_log_sum_exp_le {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplexSet m)
    (g : Fin m → ℝ) (α : ℝ) : Real.log (∑ j : Fin m, w j * Real.exp (-α * g j)) ≤
      -α * (∑ j : Fin m, w j * g j) + α ^ 2 * ‖g‖ ^ 2 / 2 := by
  obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
  have hpmf : ∑ j : Fin m, ENNReal.ofReal (w j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hw_nn j, hw_sum, ENNReal.ofReal_one]
  let p : PMF (Fin m) := PMF.ofFintype (fun j ↦ ENNReal.ofReal (w j)) hpmf
  have hp : ∀ j : Fin m, (p j).toReal = w j := fun j ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn j)]
  let _ : MeasurableSpace (Fin m) := ⊤
  have _ : MeasurableSingletonClass (Fin m) := ⟨fun _ ↦ trivial⟩
  have hm_ae : AEMeasurable g p.toMeasure := Measurable.aemeasurable fun _ _ ↦ trivial
  have hg : ∀ j : Fin m, g j ∈ Icc (-‖g‖) ‖g‖ := fun j ↦
    mem_Icc.mpr (abs_le.mp (Real.norm_eq_abs (g j) ▸ norm_le_pi_norm g j))
  have hmgf := (hasSubgaussianMGF_of_mem_Icc hm_ae (ae_of_all _ hg)).mgf_le (-α)
  rw [show (fun j ↦ g j - ∫ x, g x ∂p.toMeasure) = fun j ↦ g j + -∫ x, g x ∂p.toMeasure from
    funext fun _ ↦ sub_eq_add_neg _ _, mgf_add_const] at hmgf
  simp only [mgf, PMF.integral_eq_sum, smul_eq_mul, hp] at hmgf
  obtain ⟨j₀, hj₀⟩ := p.support_nonempty
  have hZ := Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw_nn j) (Real.exp_pos (-α * g j)).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos
      (hp j₀ ▸ ENNReal.toReal_pos ((PMF.mem_support_iff p j₀).mp hj₀) (p.apply_ne_top j₀))
      (Real.exp_pos _)⟩
  have hlog := Real.log_le_log (mul_pos hZ (Real.exp_pos _)) hmgf
  rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have hba : ((‖‖g‖ - -‖g‖‖₊ / 2) ^ 2 : ℝ≥0) * (-α) ^ 2 / 2 = α ^ 2 * ‖g‖ ^ 2 / 2 := by
    push_cast; rw [sub_neg_eq_add, Real.norm_of_nonneg (by positivity)]; ring
  linarith
private lemma mirrorStep_seq_mem_and_pos {m : ℕ} (hm : 0 < m) (α : ℝ) {wSeq gSeq : ℕ → Fin m → ℝ}
    (hw₀ : wSeq 0 = uniformWeights m) (hstep : ∀ k, wSeq (k + 1) = mirrorStep α (wSeq k) (gSeq k))
    (k : ℕ) : wSeq k ∈ simplexSet m ∧ ∀ j : Fin m, 0 < wSeq k j := by
  induction k with
  | zero => rw [hw₀]; exact ⟨uniformWeights_mem_simplexSet hm,
      fun j ↦ uniformWeights_apply m j ▸ inv_pos.mpr (Nat.cast_pos.mpr hm)⟩
  | succ k ih =>
    rw [hstep k]; refine ⟨mirrorStep_mem_simplexSet α ih.1 (gSeq k), fun j ↦ ?_⟩
    rw [mirrorStep_apply]; exact div_pos (mul_pos (ih.2 j) (Real.exp_pos _))
      (Finset.sum_pos (fun s _ ↦ mul_pos (ih.2 s) (Real.exp_pos _)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
/-- Pointwise entropic mirror-descent sum-of-squares regret bound on `simplexSet m`. -/
theorem mirrorStep_regret_le_sum_norm_sq {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α)
    {wSeq gSeq : ℕ → Fin m → ℝ} (hw₀ : wSeq 0 = uniformWeights m)
    (hstep : ∀ k : ℕ, wSeq (k + 1) = mirrorStep α (wSeq k) (gSeq k)) {wStar : Fin m → ℝ}
    (hwStar : wStar ∈ simplexSet m) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ j : Fin m, gSeq k j * (wSeq k j - wStar j) ≤
      Real.log m / α + α / 2 * ∑ k ∈ Finset.range K, ‖gSeq k‖ ^ 2 := by
  obtain ⟨hwStar_nn, hwStar_sum⟩ := mem_simplexSet_iff.mp hwStar
  let Ψ : ℕ → ℝ := fun k ↦ ∑ j : Fin m, wStar j * Real.log (wSeq k j)
  have hΨ_step : ∀ k : ℕ, α * (∑ j : Fin m, gSeq k j * (wSeq k j - wStar j)) ≤
      (Ψ (k + 1) - Ψ k) + α ^ 2 * ‖gSeq k‖ ^ 2 / 2 := fun k ↦ by
    obtain ⟨hwk_mem, hwk_pos⟩ := mirrorStep_seq_mem_and_pos hm α hw₀ hstep k
    set Z := ∑ s : Fin m, wSeq k s * Real.exp (-α * gSeq k s)
    have hZ_pos := Finset.sum_pos (fun s _ ↦ mul_pos (hwk_pos s) (Real.exp_pos (-α * gSeq k s)))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hlog_step : ∀ j, Real.log (wSeq (k + 1) j) =
        Real.log (wSeq k j) - α * gSeq k j - Real.log Z := fun j ↦ by
      rw [hstep k, mirrorStep_apply,
        Real.log_div (mul_pos (hwk_pos j) (Real.exp_pos _)).ne' hZ_pos.ne',
        Real.log_mul (hwk_pos j).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hdiff : Ψ (k + 1) - Ψ k = -α * (∑ j : Fin m, wStar j * gSeq k j) - Real.log Z := by
      dsimp only [Ψ]; rw [← Finset.sum_sub_distrib, show (∑ j : Fin m,
          (wStar j * Real.log (wSeq (k + 1) j) - wStar j * Real.log (wSeq k j))) =
        ∑ j : Fin m, (-α * (wStar j * gSeq k j) - wStar j * Real.log Z) from
          Finset.sum_congr rfl fun j _ ↦ by rw [hlog_step j]; ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hwStar_sum, one_mul]
    rw [show ∑ j : Fin m, gSeq k j * (wSeq k j - wStar j) =
      (∑ j, wSeq k j * gSeq k j) - ∑ j, wStar j * gSeq k j by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      mul_sub, hdiff]; linarith [simplex_log_sum_exp_le hwk_mem (gSeq k) α]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hΨ_step k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub Ψ K,
    show Ψ 0 = -Real.log m by simp [Ψ, hw₀, ← Finset.sum_mul, hwStar_sum],
    show ∑ k ∈ Finset.range K, α ^ 2 * ‖gSeq k‖ ^ 2 / 2 =
      α ^ 2 / 2 * ∑ k ∈ Finset.range K, ‖gSeq k‖ ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  obtain ⟨hwKm, hwKp⟩ := mirrorStep_seq_mem_and_pos hm α hw₀ hstep K
  obtain ⟨hwKn, hwKs⟩ := mem_simplexSet_iff.mp hwKm
  have hΨK_le : Ψ K ≤ 0 := Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hwStar_nn j)
    (Real.log_nonpos (hwKp j).le
      (hwKs ▸ Finset.single_le_sum (fun s _ ↦ hwKn s) (Finset.mem_univ j)))
  rw [show Real.log m / α + α / 2 * ∑ k ∈ Finset.range K, ‖gSeq k‖ ^ 2 =
    (Real.log m + α ^ 2 / 2 * ∑ k ∈ Finset.range K, ‖gSeq k‖ ^ 2) / α by field_simp [hα.ne'],
    le_div_iff₀' hα]; linarith
/-- Uniform `ℓ_∞` entropic mirror-descent regret bound on `simplexSet m` when `‖gSeq k‖ ≤ G_max`. -/
theorem lem1_mirror_descent_regret {m K : ℕ} (hm : 0 < m) {α G_max : ℝ} (hα : 0 < α)
    {wSeq gSeq : ℕ → Fin m → ℝ} (hw₀ : wSeq 0 = uniformWeights m)
    (hstep : ∀ k : ℕ, wSeq (k + 1) = mirrorStep α (wSeq k) (gSeq k))
    (hbound : ∀ k < K, ‖gSeq k‖ ≤ G_max) {wStar : Fin m → ℝ} (hwStar : wStar ∈ simplexSet m) :
    ∑ k ∈ Finset.range K, ∑ j : Fin m, gSeq k j * (wSeq k j - wStar j) ≤
      Real.log m / α + (K : ℝ) * α * G_max ^ 2 / 2 := by
  refine (mirrorStep_regret_le_sum_norm_sq hm hα hw₀ hstep hwStar K).trans ?_
  have hsum_sq : ∑ k ∈ Finset.range K, ‖gSeq k‖ ^ 2 ≤ (K : ℝ) * G_max ^ 2 :=
    (Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hbound k (Finset.mem_range.mp hk)) 2).trans_eq (by simp)
  linarith [mul_le_mul_of_nonneg_left hsum_sq (half_pos hα).le]
/-- Radius $R = 2 \max(\|\theta_0 - \theta^*(w_0)\|, (2 L / \mu + 1) D)$ for Algorithm 2. -/
noncomputable def detRadius {E : Type*} [NormedAddCommGroup E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (μ L D : ℝ) (θ₀ : E) : ℝ := 2 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D)
lemma detRadius_def {E : Type*} [NormedAddCommGroup E] {m : ℕ} (ℓ : Fin m → E → ℝ) (μ L D : ℝ)
    (θ₀ : E) : detRadius ℓ μ L D θ₀ =
      2 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D) := by rfl
private lemma detRadius_nonneg {E : Type*} [NormedAddCommGroup E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (μ L D : ℝ) (θ₀ : E) : 0 ≤ detRadius ℓ μ L D θ₀ :=
  detRadius_def ℓ μ L D θ₀ ▸ mul_nonneg zero_le_two ((norm_nonneg _).trans (le_max_left _ _))
/-- For any $w \in \Delta^m$ and $R \ge 0$, $\theta^*(w)$ belongs to `trajectoryTube ℓ R`. -/
theorem thetaStar_mem_trajectoryTube {E : Type*} [NormedAddCommGroup E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {R : ℝ} (hR : 0 ≤ R) :
    thetaStar ℓ w ∈ trajectoryTube ℓ R := mem_trajectoryTube_iff.mpr ⟨w, hw, by simpa using hR⟩
private lemma pow_one_sub_le_exp_neg {x : ℝ} (hx : 0 ≤ 1 - x) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) :=
  (pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x)) n).trans_eq
    (by rw [← Real.exp_nat_mul]; ring_nf)

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  {μ L L_V μ_hat L_hat δ : ℝ} {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ}
  {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
private lemma norm_pow_le_of_le [Nontrivial E] {A : E →L[ℝ] E} {c : ℝ} (h : ‖A‖ ≤ c) (i : ℕ) :
    ‖A ^ i‖ ≤ c ^ i := (norm_pow_le A i).trans (pow_le_pow_left₀ (norm_nonneg A) h i)
private lemma abs_inner_clm_le {u v : E} {A : E →L[ℝ] E} {bu ba bv : ℝ} (hu : ‖u‖ ≤ bu)
    (hA : ‖A‖ ≤ ba) (hv : ‖v‖ ≤ bv) (hbu : 0 ≤ bu) (hba : 0 ≤ ba) : |⟪u, A v⟫_ℝ| ≤ bu * ba * bv :=
  ((abs_real_inner_le_norm u (A v)).trans (mul_le_mul hu ((A.le_opNorm v).trans
    (mul_le_mul hA hv (norm_nonneg v) hba)) (norm_nonneg _) hbu)).trans_eq (mul_assoc bu ba bv).symm
variable [CompleteSpace E]
private lemma grad_bound_nonneg_of_simplex {S : Set E} {G : ℝ} {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (hG : ∀ j : Fin m, HasGradNormBoundOn S G (ℓ j)) : 0 ≤ G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (mem_simplexSet_iff.mp hw).2 (by simp)
  · exact (hasGradNormBoundOn_iff.mp (hG ⟨0, hm⟩)).1
private lemma mu_le_L_of_nontrivial [Nontrivial E] (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) : μ ≤ L := by
  have hL := (hasDomainCurvature_iff.mp hcurv).2.1
  have h := (norm_nonneg _).trans (norm_one_sub_smul_le_of_nontrivial
    (smul_one_le_exactOptHessian hcurv hw) (exactOptHessian_le_smul_one hcurv hw) hL
    (one_div_nonneg.mpr hL.le) le_rfl)
  have h1 := mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hL.le
  rwa [mul_one, ← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at h1
private lemma div_sq_le_inv_L [Nontrivial E] (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) : μ / L ^ 2 ≤ 1 / L := by
  have hL := (hasDomainCurvature_iff.mp hcurv).2.1; have := mu_le_L_of_nontrivial hcurv hw
  exact (div_le_div_iff₀ (sq_pos_of_pos hL) hL).mpr (by nlinarith)
private lemma one_sub_half_eta_mu_nonneg [Nontrivial E] {η : ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) :
    0 ≤ 1 - η * μ / 2 := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have h := (norm_nonneg _).trans (norm_one_sub_smul_le_of_nontrivial
    (smul_one_le_exactOptHessian hcurv hw) (exactOptHessian_le_smul_one hcurv hw) hL hη0
    (hη.trans (div_sq_le_inv_L hcurv hw)))
  linarith [mul_nonneg hη0 hμ.le]
private lemma innerTraj_mem_trajectoryTube {η R : ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) {θ₀ : E}
    (hθ₀ : ‖θ₀ - thetaStar ℓ w‖ ≤ R) (t : ℕ) : innerTraj ℓ η θ₀ w t ∈ trajectoryTube ℓ R := by
  rw [mem_trajectoryTube_iff]; refine ⟨w, hw, ?_⟩; rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (innerTraj ℓ η θ₀ w t) (thetaStar ℓ w), sub_self, norm_zero]
    exact (norm_nonneg _).trans hθ₀
  · have hpow : (1 - η * μ / 2) ^ t ≤ 1 := pow_le_one₀ (one_sub_half_eta_mu_nonneg hcurv hw hη0 hη)
      (by linarith [mul_nonneg hη0 (hasDomainCurvature_iff.mp hcurv).1.le])
    exact (norm_innerTraj_sub_thetaStar_le hcurv hw hη0 hη θ₀ t).trans
      ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (by linarith))
/-- Uniform bound $\|\theta_{k,0} - \theta^*(w_k)\| \le R$ across all outer rounds $k \ge 0$. -/
theorem norm_alg2Theta_zero_sub_thetaStar_le {T : ℕ} {D η : ℝ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (valLoss : E → ℝ) (α : ℝ) (θ₀ : E) (hcurv : HasDomainCurvature μ L ℓ) (hm : 0 < m) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (hη0 : 0 < η) (hη : η ≤ μ / L ^ 2)
    (hT : Nat.ceil (Real.log 4 / (η * μ)) ≤ T) (k : ℕ) :
    ‖alg2Theta H_approx ℓ valLoss η α T θ₀ (uniformWeights m) k 0 -
        thetaStar ℓ (alg2Weights H_approx ℓ valLoss η α T θ₀ (uniformWeights m) k)‖ ≤
      detRadius ℓ μ L D θ₀ := by
  let θSeq := alg2Theta H_approx ℓ valLoss η α T θ₀ (uniformWeights m)
  let wSeq := alg2Weights H_approx ℓ valLoss η α T θ₀ (uniformWeights m)
  set R := detRadius ℓ μ L D θ₀; change ‖θSeq k 0 - thetaStar ℓ (wSeq k)‖ ≤ R
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (θSeq k 0) (thetaStar ℓ _), sub_self, norm_zero]
    exact detRadius_nonneg ℓ μ L D θ₀
  · have hμ := (hasDomainCurvature_iff.mp hcurv).1; have hw0 := uniformWeights_mem_simplexSet hm
    have hexp_le : (1 - η * μ / 2) ^ T ≤ 1 / 2 := by
      have hmul := (div_le_iff₀ (mul_pos hη0 hμ)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hT))
      have hlog4 : Real.log 4 = -2 * Real.log (1 / 2) := by
        rw [show (4 : ℝ) = (1 / 2 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]; ring
      exact (pow_one_sub_le_exp_neg (one_sub_half_eta_mu_nonneg hcurv hw0 hη0.le hη) T).trans
        ((Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by norm_num)))
    induction k with
    | zero =>
      dsimp only [θSeq, wSeq, R]; rw [alg2Theta_zero_zero, alg2Weights_zero, detRadius_def]
      linarith [le_max_left ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D),
        norm_nonneg (θ₀ - thetaStar ℓ (uniformWeights m))]
    | succ k ih =>
      have hwk := alg2Weights_mem_simplexSet H_approx ℓ valLoss η α T θ₀ hw0 k
      have hwk1 := alg2Weights_mem_simplexSet H_approx ℓ valLoss η α T θ₀ hw0 (k + 1)
      dsimp only [θSeq]; rw [alg2Theta_succ_zero, alg2Theta_eq_innerTraj]
      change ‖innerTraj ℓ η (θSeq k 0) (wSeq k) T - thetaStar ℓ (wSeq (k + 1))‖ ≤ R
      have hcontr := (norm_innerTraj_sub_thetaStar_le hcurv hwk hη0.le hη (θSeq k 0) T).trans
        (mul_le_mul hexp_le ih (norm_nonneg _) (by norm_num))
      have hshift := norm_thetaStar_sub_thetaStar_le hcurv hD hdist hwk hwk1
      dsimp only [R] at *; rw [detRadius_def] at *
      linarith [le_max_right ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D),
        norm_sub_le_norm_sub_add_norm_sub (innerTraj ℓ η (θSeq k 0) (wSeq k) T)
          (thetaStar ℓ (wSeq k)) (thetaStar ℓ (wSeq (k + 1)))]
/-- Algorithm 2 iterates $\theta_{k,t}$ lie in `trajectoryTube ℓ (detRadius ℓ μ L D θ₀)`. -/
theorem alg2Theta_mem_trajectoryTube {T : ℕ} {D η : ℝ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (valLoss : E → ℝ) (α : ℝ) (θ₀ : E) (hcurv : HasDomainCurvature μ L ℓ) (hm : 0 < m) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (hη0 : 0 < η) (hη : η ≤ μ / L ^ 2)
    (hT : Nat.ceil (Real.log 4 / (η * μ)) ≤ T) (k t : ℕ) :
    alg2Theta H_approx ℓ valLoss η α T θ₀ (uniformWeights m) k t ∈
      trajectoryTube ℓ (detRadius ℓ μ L D θ₀) :=
  alg2Theta_eq_innerTraj H_approx ℓ valLoss η α T θ₀ (uniformWeights m) k t ▸
    innerTraj_mem_trajectoryTube hcurv
      (alg2Weights_mem_simplexSet H_approx ℓ valLoss η α T θ₀ (uniformWeights_mem_simplexSet hm) k)
      hη0.le hη (norm_alg2Theta_zero_sub_thetaStar_le H_approx valLoss α θ₀ hcurv hm hD hdist hη0 hη
        hT k) t
private lemma norm_step_ops_le [Nontrivial E] {η : ℝ} {w : Fin m → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ) (hH : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hw : w ∈ simplexSet m) (hη0 : 0 ≤ η) (hη : η < min (1 / L_hat) (μ / L ^ 2)) :
    ‖(1 : E →L[ℝ] E) - η • H_approx w‖ ≤ 1 - η * μ_hat ∧
      ‖(1 : E →L[ℝ] E) - η • exactOptHessian ℓ w‖ ≤ 1 - η * μ := by
  obtain ⟨_, hLh, _, hHw⟩ := isHessianApproximator_iff.mp hH; obtain ⟨hlo, hhi, _⟩ := hHw w hw
  have hη_L := (lt_of_lt_of_le hη (min_le_right _ _)).trans_le (div_sq_le_inv_L hcurv hw)
  exact ⟨norm_one_sub_smul_le_of_nontrivial hlo hhi hLh hη0
      (lt_of_lt_of_le hη (min_le_left _ _)).le,
    norm_one_sub_smul_le_of_nontrivial (smul_one_le_exactOptHessian hcurv hw)
      (exactOptHessian_le_smul_one hcurv hw) (hasDomainCurvature_iff.mp hcurv).2.1 hη0 hη_L.le⟩
/-- Single-term error between the $i$-th approximate and exact hypergradient summands ($i < T$). -/
theorem lem3_hypergrad_term_error [Nontrivial E] {T i : ℕ} {R G G_V η : ℝ} {w : Fin m → ℝ} {θ₀ : E}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hH : IsHessianApproximator ℓ μ_hat L_hat δ H_approx) (hw : w ∈ simplexSet m)
    (hθ₀ : ‖θ₀ - thetaStar ℓ w‖ ≤ R)
    (hG : ∀ j : Fin m, HasGradNormBoundOn (trajectoryTube ℓ R) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ R) G_V valLoss) (hη0 : 0 < η)
    (hη : η < min (1 / L_hat) (μ / L ^ 2)) (hi : i < T) (j : Fin m) :
    |⟪∇ valLoss (innerTraj ℓ η θ₀ w T),
        (((1 : E →L[ℝ] E) - η • H_approx w) ^ i) (∇ (ℓ j) (innerTraj ℓ η θ₀ w (T - 1 - i)))⟫_ℝ -
      ⟪∇ valLoss (thetaStar ℓ w),
        (((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ| ≤
      η * δ * G_V * G * (i : ℝ) * (1 - η * min μ μ_hat) ^ (i - 1) +
        (L * G_V + L_V * G) * (1 - η * μ / 2) ^ (T - 1) * ‖θ₀ - thetaStar ℓ w‖ := by
  obtain ⟨hμ, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hLV0, _, hval_lip⟩ := hasValLossSmoothness_iff.mp hval
  obtain ⟨_, _, hδ0, hHw⟩ := isHessianApproximator_iff.mp hH
  have hG_bd := (hasGradNormBoundOn_iff.mp (hG j)).2
  obtain ⟨hGV0, hGV_bd⟩ := hasGradNormBoundOn_iff.mp hGV
  have hη_sc : η ≤ μ / L ^ 2 := (lt_of_lt_of_le hη (min_le_right _ _)).le
  set P : E →L[ℝ] E := 1 - η • H_approx w; set Q : E →L[ℝ] E := 1 - η • exactOptHessian ℓ w
  obtain ⟨hP, hQ⟩ := norm_step_ops_le hcurv hH hw hη0.le hη
  have hPQ : ‖P - Q‖ ≤ η * δ := by
    rw [show P - Q = -(η • (H_approx w - exactOptHessian ℓ w)) by dsimp [P, Q]; rw [smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]
    exact mul_le_mul_of_nonneg_left (hHw w hw).2.2 hη0.le
  set u₁ := ∇ valLoss (innerTraj ℓ η θ₀ w T); set u₂ := ∇ valLoss (thetaStar ℓ w)
  set v₁ := ∇ (ℓ j) (innerTraj ℓ η θ₀ w (T - 1 - i)); set v₂ := ∇ (ℓ j) (thetaStar ℓ w)
  have hu₁ := hGV_bd _ (innerTraj_mem_trajectoryTube hcurv hw hη0.le hη_sc hθ₀ T)
  have hfac_nn := one_sub_half_eta_mu_nonneg hcurv hw hη0.le hη_sc
  have hfac_le1 : 1 - η * μ / 2 ≤ 1 := by linarith [mul_pos hη0 hμ]
  have hQi_half : ‖Q ^ i‖ ≤ (1 - η * μ / 2) ^ i := (norm_pow_le_of_le hQ i).trans
    (pow_le_pow_left₀ ((norm_nonneg Q).trans hQ) (by linarith [mul_pos hη0 hμ]) i)
  have hdiff_pow := norm_pow_sub_pow_le_of_bounds hη0.le hδ0 hP hQ hPQ i
  have hterm1 := abs_inner_clm_le hu₁ hdiff_pow
    (hG_bd _ (innerTraj_mem_trajectoryTube hcurv hw hη0.le hη_sc hθ₀ (T - 1 - i))) hGV0
    ((norm_nonneg _).trans hdiff_pow)
  have hterm2 := abs_inner_clm_le hu₁ hQi_half (((hdom j).2.2.lipschitz _ _).trans
    (mul_le_mul_of_nonneg_left (norm_innerTraj_sub_thetaStar_le hcurv hw hη0.le hη_sc θ₀
      (T - 1 - i)) hL.le)) hGV0 (pow_nonneg hfac_nn i)
  have hterm3 := abs_inner_clm_le ((hval_lip.lipschitz _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_innerTraj_sub_thetaStar_le hcurv hw hη0.le hη_sc θ₀ T).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hfac_nn hfac_le1 (Nat.sub_le T 1)) (norm_nonneg _))) hLV0))
    (hQi_half.trans (pow_le_one₀ hfac_nn hfac_le1))
    (hG_bd _ (thetaStar_mem_trajectoryTube ℓ hw ((norm_nonneg _).trans hθ₀)))
    (by positivity) zero_le_one
  have hpow : (1 - η * μ / 2) ^ i * (1 - η * μ / 2) ^ (T - 1 - i) = (1 - η * μ / 2) ^ (T - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [show ⟪u₁, (P ^ i) v₁⟫_ℝ - ⟪u₂, (Q ^ i) v₂⟫_ℝ = ⟪u₁, (P ^ i - Q ^ i) v₁⟫_ℝ +
    ⟪u₁, (Q ^ i) (v₁ - v₂)⟫_ℝ + ⟪u₁ - u₂, (Q ^ i) v₂⟫_ℝ by
      rw [sub_apply, map_sub, inner_sub_right, inner_sub_right, inner_sub_left]; ring]
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
    ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq
      (by linear_combination L * G_V * ‖θ₀ - thetaStar ℓ w‖ * hpow))
private lemma one_sub_sq_mul_sum_deriv_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) :
    (1 - r) ^ 2 * (∑ i ∈ Finset.range T, (i : ℝ) * r ^ (i - 1)) ≤ 1 := by
  rcases T with _ | K; · simp
  have hid : ∀ k : ℕ, (1 - r) ^ 2 * (∑ i ∈ Finset.range (k + 1), (i : ℝ) * r ^ (i - 1)) =
      1 - r ^ k * (1 + (k : ℝ) * (1 - r)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel, pow_succ]; push_cast; ring
  rw [hid K]; linarith [mul_nonneg (pow_nonneg hr0 K) (by positivity : 0 ≤ 1 + (K : ℝ) * (1 - r))]
/-- Uniform `ℓ_∞` bound `‖approxHypergrad H_approx ℓ valLoss η T θ₀ w‖ ≤ G * G_V / μ_hat`. -/
theorem norm_approxHypergrad_le [Nontrivial E] {T : ℕ} {R G G_V η : ℝ} {w : Fin m → ℝ} {θ₀ : E}
    (hcurv : HasDomainCurvature μ L ℓ) (hH : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hw : w ∈ simplexSet m) (hθ₀ : ‖θ₀ - thetaStar ℓ w‖ ≤ R)
    (hG : ∀ j : Fin m, HasGradNormBoundOn (trajectoryTube ℓ R) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ R) G_V valLoss) (hη0 : 0 < η)
    (hη : η < min (1 / L_hat) (μ / L ^ 2)) :
    ‖approxHypergrad H_approx ℓ valLoss η T θ₀ w‖ ≤ G * G_V / μ_hat := by
  have hμ_hat := (isHessianApproximator_iff.mp hH).1; have hG0 := grad_bound_nonneg_of_simplex hw hG
  obtain ⟨hGV0, hGV_bd⟩ := hasGradNormBoundOn_iff.mp hGV
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hη_sc : η ≤ μ / L ^ 2 := (lt_of_lt_of_le hη (min_le_right _ _)).le
  set P : E →L[ℝ] E := 1 - η • H_approx w; have hP := (norm_step_ops_le hcurv hH hw hη0.le hη).1
  have hr0 : 0 ≤ 1 - η * μ_hat := (norm_nonneg P).trans hP
  have huT := hGV_bd _ (innerTraj_mem_trajectoryTube hcurv hw hη0.le hη_sc hθ₀ T)
  rw [Real.norm_eq_abs, approxHypergrad_eq_sum, ← ContinuousLinearMap.one_def, abs_mul, abs_neg,
    abs_of_pos hη0, le_div_iff₀ hμ_hat]
  have hsum_le : |∑ i ∈ Finset.range T, ⟪∇ valLoss (innerTraj ℓ η θ₀ w T),
      (P ^ (T - 1 - i)) (∇ (ℓ j) (innerTraj ℓ η θ₀ w i))⟫_ℝ| ≤
      G * G_V * ∑ l ∈ Finset.range T, (1 - η * μ_hat) ^ l := by
    rw [← Finset.sum_range_reflect (fun l ↦ (1 - η * μ_hat) ^ l) T]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    exact (abs_inner_clm_le huT (norm_pow_le_of_le hP _) ((hasGradNormBoundOn_iff.mp (hG j)).2 _
      (innerTraj_mem_trajectoryTube hcurv hw hη0.le hη_sc hθ₀ i)) hGV0 (pow_nonneg hr0 _)).trans_eq
      (by ring)
  have hid : (1 - (1 - η * μ_hat)) * ∑ l ∈ Finset.range T, (1 - η * μ_hat) ^ l =
      1 - (1 - η * μ_hat) ^ T := by linear_combination geom_sum_mul_neg (1 - η * μ_hat) T
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hη0.le)
    hμ_hat.le).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
      (by linarith [pow_nonneg hr0 T] : (η * μ_hat) * ∑ l ∈ Finset.range T, (1 - η * μ_hat) ^ l ≤ 1)
      (mul_nonneg hG0 hGV0)).trans_eq (mul_one _))
/-- Uniform `ℓ_∞` bias bound between `coordGrad (outerObj ℓ valLoss)` and `approxHypergrad`. -/
theorem norm_coordGrad_outerObj_sub_approxHypergrad_le [Nontrivial E] {T : ℕ} {R G G_V η : ℝ}
    {w : Fin m → ℝ} {θ₀ : E} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) (hH : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hw : w ∈ simplexSet m) (hθ₀ : ‖θ₀ - thetaStar ℓ w‖ ≤ R)
    (hG : ∀ j : Fin m, HasGradNormBoundOn (trajectoryTube ℓ R) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ R) G_V valLoss) (hη0 : 0 < η)
    (hη : η < min (1 / L_hat) (μ / L ^ 2)) :
    ‖coordGrad (outerObj ℓ valLoss) w - approxHypergrad H_approx ℓ valLoss η T θ₀ w‖ ≤
      δ * G * G_V / min (μ ^ 2) (μ_hat ^ 2) + (1 - η * μ / 2) ^ (T - 1) *
        (η * (T : ℝ) * (L * G_V + L_V * G) * ‖θ₀ - thetaStar ℓ w‖ + G * G_V / μ) := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hLV0 := (hasValLossSmoothness_iff.mp hval).1
  obtain ⟨hμ_hat, _, hδ0, _⟩ := isHessianApproximator_iff.mp hH
  obtain ⟨hGV0, hGV_bd⟩ := hasGradNormBoundOn_iff.mp hGV
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hθ₀; have hG0 := grad_bound_nonneg_of_simplex hw hG
  have hη_sc : η < μ / L ^ 2 := lt_of_lt_of_le hη (min_le_right _ _)
  have hfac_nn := one_sub_half_eta_mu_nonneg hcurv hw hη0.le hη_sc.le
  have hmin_pos : 0 < min (μ ^ 2) (μ_hat ^ 2) := lt_min (sq_pos_of_pos hμ) (sq_pos_of_pos hμ_hat)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  set Q : E →L[ℝ] E := 1 - η • exactOptHessian ℓ w; set P : E →L[ℝ] E := 1 - η • H_approx w
  obtain ⟨hP, hQ⟩ := norm_step_ops_le hcurv hH hw hη0.le hη
  have h1μ_nn : 0 ≤ 1 - η * μ := (norm_nonneg Q).trans hQ
  set termStar : ℕ → ℝ := fun i ↦ ⟪∇ valLoss (thetaStar ℓ w), (Q ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ
  set termApprox : ℕ → ℝ := fun i ↦
    ⟪∇ valLoss (innerTraj ℓ η θ₀ w T), (P ^ i) (∇ (ℓ j) (innerTraj ℓ η θ₀ w (T - 1 - i)))⟫_ℝ
  have hsplit : coordGrad (outerObj ℓ valLoss) w j - approxHypergrad H_approx ℓ valLoss η T θ₀ w j =
      -η * (∑ i ∈ Finset.range T, (termStar i - termApprox i)) + (-η * ∑' k, termStar (k + T)) := by
    have htsum_eq := ((hasSum_nat_add_iff' T).mpr (hasSum_neumann_coordGrad_outerObj hcurv hval hw
      hη0 (hη_sc.trans_le (div_sq_le_inv_L hcurv hw)) j)).tsum_eq
    rw [tsum_mul_left] at htsum_eq
    have happ : approxHypergrad H_approx ℓ valLoss η T θ₀ w j =
        -η * ∑ i ∈ Finset.range T, termApprox i := by
      rw [approxHypergrad_eq_sum]; congr 1; rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; dsimp only [termApprox, P]
      rw [ContinuousLinearMap.one_def, show T - 1 - (T - 1 - i) = i by
        have := Finset.mem_range.mp hi; omega]
    rw [happ, Finset.sum_sub_distrib]; linarith [Finset.mul_sum (Finset.range T) termStar (-η)]
  rw [Pi.sub_apply, Real.norm_eq_abs, hsplit]
  refine ((abs_add_le _ _).trans (add_le_add
    (b := δ * G * G_V / min (μ ^ 2) (μ_hat ^ 2) + (1 - η * μ / 2) ^ (T - 1) *
      (η * (T : ℝ) * (L * G_V + L_V * G) * ‖θ₀ - thetaStar ℓ w‖))
    (d := G * G_V / μ * (1 - η * μ / 2) ^ (T - 1)) ?_ ?_)).trans_eq (by ring)
  · rw [abs_mul, abs_neg, abs_of_pos hη0]
    have hsum1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
      abs_sub_comm (termApprox i) (termStar i) ▸ lem3_hypergrad_term_error hcurv hval hH hw hθ₀
        hG hGV hη0 hη (Finset.mem_range.mp hi) j)
    set r := 1 - η * min μ μ_hat
    have ⟨hr0, h1mr_sq⟩ : 0 ≤ r ∧ (1 - r) ^ 2 = η ^ 2 * min (μ ^ 2) (μ_hat ^ 2) := by
      rcases le_total μ μ_hat with hle | hle
      · exact ⟨by simpa [r, min_eq_left hle] using h1μ_nn, by dsimp [r]; rw [sub_sub_cancel,
          mul_pow, min_eq_left hle, min_eq_left (pow_le_pow_left₀ hμ.le hle 2)]⟩
      · exact ⟨by simpa [r, min_eq_right hle] using (norm_nonneg P).trans hP, by dsimp [r]; rw [
          sub_sub_cancel, mul_pow, min_eq_right hle, min_eq_right
            (pow_le_pow_left₀ hμ_hat.le hle 2)]⟩
    have hderiv_sum : η ^ 2 * (∑ i ∈ Finset.range T, (i : ℝ) * r ^ (i - 1)) ≤
        1 / min (μ ^ 2) (μ_hat ^ 2) := by
      rw [le_div_iff₀ hmin_pos]; linarith [h1mr_sq ▸ one_sub_sq_mul_sum_deriv_geom_le hr0
        (by dsimp only [r]; linarith [mul_pos hη0 (lt_min hμ hμ_hat)]) T]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show ∑ x ∈ Finset.range T, η * δ * G_V * G * (x : ℝ) * r ^ (x - 1) =
        δ * G * G_V * η * ∑ x ∈ Finset.range T, (x : ℝ) * r ^ (x - 1) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum1
    linarith [mul_le_mul_of_nonneg_left hsum1 hη0.le,
      mul_one_div (δ * G * G_V) (min (μ ^ 2) (μ_hat ^ 2)),
      mul_le_mul_of_nonneg_left hderiv_sum (by positivity : 0 ≤ δ * G * G_V)]
  · have hts_bd : ∀ n : ℕ, ‖termStar n‖ ≤ G * G_V * (1 - η * μ) ^ n := fun n ↦
      Real.norm_eq_abs _ ▸ (abs_inner_clm_le (hGV_bd _ (thetaStar_mem_trajectoryTube ℓ hw hR0))
        (norm_pow_le_of_le hQ n) ((hasGradNormBoundOn_iff.mp (hG j)).2 _
          (thetaStar_mem_trajectoryTube ℓ hw hR0)) hGV0 (pow_nonneg h1μ_nn n)).trans_eq (by ring)
    have hgeom_hs : HasSum (fun k ↦ G * G_V * (1 - η * μ) ^ (k + T)) _ :=
      ((hasSum_geometric_of_lt_one h1μ_nn (by linarith [mul_pos hη0 hμ])).mul_left
        (G * G_V * (1 - η * μ) ^ T)).congr_fun fun k ↦ by rw [pow_add]; ring
    have hsumm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hts_bd (k + T))
      hgeom_hs.summable
    have htsum_le := Real.norm_eq_abs (∑' k, termStar (k + T)) ▸ (norm_tsum_le_tsum_norm
      hsumm).trans ((Summable.tsum_le_tsum (fun k ↦ hts_bd (k + T)) hsumm
        hgeom_hs.summable).trans_eq hgeom_hs.tsum_eq)
    have hpow_le : (1 - η * μ) ^ T ≤ (1 - η * μ / 2) ^ (T - 1) := by
      rcases T with _ | s; · simp
      exact (pow_le_pow_left₀ h1μ_nn (by linarith [mul_pos hη0 hμ]) (s + 1)).trans
        (pow_le_pow_of_le_one hfac_nn (by linarith [mul_pos hη0 hμ]) (Nat.le_succ s))
    rw [abs_mul, abs_neg, abs_of_pos hη0]; exact ((mul_le_mul_of_nonneg_left htsum_le hη0.le
      |>.trans_eq (by rw [sub_sub_cancel]; field_simp [hη0.ne', hμ.ne']))).trans
      (mul_le_mul_of_nonneg_left hpow_le (div_nonneg (mul_nonneg hG0 hGV0) hμ.le))
private lemma sum_mul_sub_simplex_le_two_mul_norm (d : Fin m → ℝ) {u v : Fin m → ℝ}
    (hu : u ∈ simplexSet m) (hv : v ∈ simplexSet m) :
    ∑ j : Fin m, d j * (u j - v j) ≤ 2 * ‖d‖ := by
  obtain ⟨hu_nn, hu_sum⟩ := mem_simplexSet_iff.mp hu
  obtain ⟨hv_nn, hv_sum⟩ := mem_simplexSet_iff.mp hv
  refine (Finset.sum_le_sum (g := fun j ↦ ‖d‖ * (u j + v j)) fun j _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_add_distrib, hu_sum, hv_sum]; ring)
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul
    (Real.norm_eq_abs (d j) ▸ norm_le_pi_norm d j) ((abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hu_nn j), abs_of_nonneg (hv_nn j)])) (abs_nonneg _) (norm_nonneg d)))
private lemma outerObj_ergodicWeights_sub_le {K : ℕ} {wSeq : ℕ → Fin m → ℝ} {wStar : Fin m → ℝ}
    (hK : 0 < K) (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss))
    (hwSeq : ∀ k < K, wSeq k ∈ simplexSet m) (hwStar : wStar ∈ simplexSet m) :
    outerObj ℓ valLoss (ergodicWeights wSeq K) - outerObj ℓ valLoss wStar ≤ (K : ℝ)⁻¹ *
      ∑ k ∈ Finset.range K,
        ∑ j, coordGrad (outerObj ℓ valLoss) (wSeq k) j * (wSeq k j - wStar j) := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK; have hwB := ergodicWeights_mem_simplexSet hK hwSeq
  have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range K) ↦
    outerObj_sub_le_sum_coordGrad hcurv hval hconv hwB (hwSeq k (Finset.mem_range.mp hk))
  have hzero : ∑ k ∈ Finset.range K, ∑ j, coordGrad (outerObj ℓ valLoss)
      (ergodicWeights wSeq K) j * (ergodicWeights wSeq K j - wSeq k j) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ergodicWeights_apply, mul_inv_cancel_left₀ hKp.ne', sub_self, mul_zero]
  have hlin := Finset.sum_le_sum fun k (hk : k ∈ Finset.range K) ↦
    outerObj_sub_le_sum_coordGrad hcurv hval hconv (hwSeq k (Finset.mem_range.mp hk)) hwStar
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum hlin
  rw [le_inv_mul_iff₀ hKp]; linarith
private lemma outerObj_sub_outerOptVal_eq_zero_of_one {ℓ₁ : Fin 1 → E → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ₁) (hval : HasValLossSmoothness L_V valLoss)
    {w : Fin 1 → ℝ} (hw : w ∈ simplexSet 1) :
    outerObj ℓ₁ valLoss w - outerOptVal ℓ₁ valLoss = 0 := by
  obtain ⟨wStar, hwStar, hwStar_eq⟩ := exists_outerObj_eq_outerOptVal hcurv hval zero_lt_one
  have heq : w = wStar := by ext i; rw [Subsingleton.elim i 0, show w 0 = 1 by
    simpa using (mem_simplexSet_iff.mp hw).2, show wStar 0 = 1 by
    simpa using (mem_simplexSet_iff.mp hwStar).2]
  rw [← hwStar_eq, heq, sub_self]
/-- Detailed deterministic convergence guarantee for Algorithm 2 at outer step size $\alpha$. -/
theorem thm2_detailed_convergence [Nontrivial E] {K T : ℕ} {D G G_V η : ℝ} (θ₀ : E) (hm : 0 < m)
    (hK : 0 < K) (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hH : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss)) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (hG_pos : 0 < G)
    (hGV_pos : 0 < G_V)
    (hG : ∀ j : Fin m, HasGradNormBoundOn (trajectoryTube ℓ (detRadius ℓ μ L D θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (detRadius ℓ μ L D θ₀)) G_V valLoss) (hη0 : 0 < η)
    (hη : η < min (1 / L_hat) (μ / L ^ 2)) (hT : Nat.ceil (Real.log 4 / (η * μ)) ≤ T) :
    let R := detRadius ℓ μ L D θ₀; let α := μ_hat * Real.sqrt (Real.log m) / (Real.sqrt K * G * G_V)
    outerObj ℓ valLoss
        (ergodicWeights (alg2Weights H_approx ℓ valLoss η α T θ₀ (uniformWeights m)) K) -
      outerOptVal ℓ valLoss ≤
      3 * G * G_V * Real.sqrt (Real.log m) / (2 * μ_hat * Real.sqrt K) +
        2 * (1 - η * μ / 2) ^ (T - 1) * (η * (T : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ) +
        2 * δ * G * G_V / min (μ ^ 2) (μ_hat ^ 2) := by
  intro R α; obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hLV0 := (hasValLossSmoothness_iff.mp hval).1
  obtain ⟨hμ_hat, _, hδ0, _⟩ := isHessianApproximator_iff.mp hH
  have hη_sc : η ≤ μ / L ^ 2 := (lt_of_lt_of_le hη (min_le_right _ _)).le
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · rw [outerObj_sub_outerOptVal_eq_zero_of_one hcurv hval (ergodicWeights_mem_simplexSet hK
      fun k _ ↦ alg2Weights_mem_simplexSet H_approx ℓ valLoss η α T θ₀
        (uniformWeights_mem_simplexSet zero_lt_one) k)]
    have := detRadius_nonneg ℓ μ L D θ₀; have := lt_min (sq_pos_of_pos hμ) (sq_pos_of_pos hμ_hat)
    have := one_sub_half_eta_mu_nonneg hcurv (uniformWeights_mem_simplexSet zero_lt_one)
      hη0.le hη_sc; positivity
  · obtain ⟨wStar, hwStar, hwStar_eq⟩ := exists_outerObj_eq_outerOptVal hcurv hval hm
    rw [← hwStar_eq]; have hlogm_pos := Real.log_pos (Nat.one_lt_cast.mpr hm2)
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsqrt_logm_pos := Real.sqrt_pos.mpr hlogm_pos; have hsqrtK_pos := Real.sqrt_pos.mpr hK_pos
    let w0 := uniformWeights m; set wSeq := alg2Weights H_approx ℓ valLoss η α T θ₀ w0
    set gSeq : ℕ → Fin m → ℝ := fun k ↦ approxHypergrad H_approx ℓ valLoss η T
      (alg2Theta H_approx ℓ valLoss η α T θ₀ w0 k 0) (wSeq k)
    have hwSeq := alg2Weights_mem_simplexSet H_approx ℓ valLoss η α T θ₀
      (uniformWeights_mem_simplexSet hm)
    have hθ_bd := norm_alg2Theta_zero_sub_thetaStar_le H_approx valLoss α θ₀ hcurv hm hD hdist hη0
      hη_sc hT
    have htermI : (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, ∑ j : Fin m, gSeq k j * (wSeq k j - wStar j)) ≤
        3 * G * G_V * Real.sqrt (Real.log m) / (2 * μ_hat * Real.sqrt K) := by
      refine (mul_le_mul_of_nonneg_left (lem1_mirror_descent_regret (K := K) hm
        (by dsimp only [α]; positivity) (alg2Weights_zero H_approx ℓ valLoss η α T θ₀ w0)
        (alg2Weights_succ H_approx ℓ valLoss η α T θ₀ w0)
        (fun k _ ↦ norm_approxHypergrad_le hcurv hH (hwSeq k) (hθ_bd k) hG hGV hη0 hη) hwStar)
        (inv_nonneg.mpr hK_pos.le)).trans_eq ?_
      dsimp only [α]; field_simp [hK_pos.ne', hsqrt_logm_pos.ne', hsqrtK_pos.ne', hμ_hat.ne',
        hG_pos.ne', hGV_pos.ne']; rw [Real.sq_sqrt hlogm_pos.le, Real.sq_sqrt hK_pos.le]; ring
    have hfac_nn := one_sub_half_eta_mu_nonneg hcurv (uniformWeights_mem_simplexSet hm) hη0.le hη_sc
    set biasBound := δ * G * G_V / min (μ ^ 2) (μ_hat ^ 2) +
      (1 - η * μ / 2) ^ (T - 1) * (η * (T : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ)
    have hstep_k : ∀ k : ℕ, ∑ j : Fin m,
        coordGrad (outerObj ℓ valLoss) (wSeq k) j * (wSeq k j - wStar j) ≤
        (∑ j : Fin m, gSeq k j * (wSeq k j - wStar j)) + 2 * biasBound := fun k ↦ by
      have hnorm_le : ‖coordGrad (outerObj ℓ valLoss) (wSeq k) - gSeq k‖ ≤ biasBound :=
        (norm_coordGrad_outerObj_sub_approxHypergrad_le hcurv hval hH (hwSeq k) (hθ_bd k) hG hGV
          hη0 hη).trans (by
            dsimp only [biasBound]; nlinarith [pow_nonneg hfac_nn (T - 1),
              mul_le_mul_of_nonneg_left (hθ_bd k)
                (by positivity : 0 ≤ η * (T : ℝ) * (L * G_V + L_V * G))])
      have hbias := (sum_mul_sub_simplex_le_two_mul_norm _ (hwSeq k) hwStar).trans
        (mul_le_mul_of_nonneg_left hnorm_le zero_le_two)
      rw [show ∑ j : Fin m, coordGrad (outerObj ℓ valLoss) (wSeq k) j * (wSeq k j - wStar j) =
        (∑ j, gSeq k j * (wSeq k j - wStar j)) + ∑ j,
          (coordGrad (outerObj ℓ valLoss) (wSeq k) - gSeq k) j * (wSeq k j - wStar j) by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.sub_apply]; ring]; linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_k k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact (outerObj_ergodicWeights_sub_le hK hcurv hval hconv (fun k _ ↦ hwSeq k) hwStar).trans
      (((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)).trans_eq
        (by rw [mul_add, inv_mul_cancel_left₀ hK_pos.ne'])).trans
          ((add_le_add htermI le_rfl).trans_eq (by dsimp only [biasBound]; ring)))
/-- Main deterministic convergence guarantee for Algorithm 2 under budget $N = K T$. -/
theorem thm_main_convergence [Nontrivial E] {D G G_V : ℝ} (θ₀ : E) (hm : 0 < m)
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hH : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss)) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D)
    (hG : ∀ j : Fin m, HasGradNormBoundOn (trajectoryTube ℓ (detRadius ℓ μ L D θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (detRadius ℓ μ L D θ₀)) G_V valLoss) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0, ∃ c₄ ≥ 0, ∀ (K T N : ℕ), 0 < K → K * T = N →
      ∃ α > 0, ∀ η : ℝ, 0 < η → η < min (1 / L_hat) (μ / L ^ 2) →
        Nat.ceil (Real.log 4 / (η * μ)) ≤ T →
        outerObj ℓ valLoss
            (ergodicWeights (alg2Weights H_approx ℓ valLoss η α T θ₀ (uniformWeights m)) K) -
          outerOptVal ℓ valLoss ≤ c₁ * Real.sqrt T / Real.sqrt N +
            (1 - η * μ / 2) ^ (T - 1) * (c₂ * η * (T : ℝ) + c₃) + c₄ * δ := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hμh, _, hδ0, _⟩ := isHessianApproximator_iff.mp hH
  have hLV0 := (hasValLossSmoothness_iff.mp hval).1; set R := detRadius ℓ μ L D θ₀
  have hR0 := detRadius_nonneg ℓ μ L D θ₀; have := lt_min (sq_pos_of_pos hμ) (sq_pos_of_pos hμh)
  set G' := max G 1; have hG'p : 0 < G' := zero_lt_one.trans_le (le_max_right G 1)
  set G_V' := max G_V 1; have hGV'p : 0 < G_V' := zero_lt_one.trans_le (le_max_right G_V 1)
  have hG' : ∀ j : Fin m, HasGradNormBoundOn (trajectoryTube ℓ R) G' (ℓ j) := fun j ↦
    hasGradNormBoundOn_iff.mpr ⟨hG'p.le, fun _ h ↦
      ((hasGradNormBoundOn_iff.mp (hG j)).2 _ h).trans (le_max_left G 1)⟩
  have hGV' : HasGradNormBoundOn (trajectoryTube ℓ R) G_V' valLoss := hasGradNormBoundOn_iff.mpr
    ⟨hGV'p.le, fun _ h ↦ ((hasGradNormBoundOn_iff.mp hGV).2 _ h).trans (le_max_left G_V 1)⟩
  refine ⟨3 * G' * G_V' * Real.sqrt (Real.log m) / (2 * μ_hat), by positivity,
    2 * (L * G_V' + L_V * G') * R, by positivity, 2 * G' * G_V' / μ, by positivity,
    2 * G' * G_V' / min (μ ^ 2) (μ_hat ^ 2), by positivity, fun K T N hK hN ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨1, zero_lt_one, fun η hη0 hη _ ↦ ?_⟩
    rw [outerObj_sub_outerOptVal_eq_zero_of_one hcurv hval (ergodicWeights_mem_simplexSet hK
      fun k _ ↦ alg2Weights_mem_simplexSet H_approx ℓ valLoss η 1 T θ₀
        (uniformWeights_mem_simplexSet zero_lt_one) k)]
    have := one_sub_half_eta_mu_nonneg hcurv (uniformWeights_mem_simplexSet zero_lt_one) hη0.le
      (lt_of_lt_of_le hη (min_le_right _ _)).le; positivity
  · set α := μ_hat * Real.sqrt (Real.log m) / (Real.sqrt K * G' * G_V')
    have := Real.sqrt_pos.mpr (Real.log_pos (Nat.one_lt_cast.mpr hm2))
    have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    refine ⟨α, by dsimp only [α]; positivity, fun η hη0 hη hT ↦ (thm2_detailed_convergence θ₀ hm
      hK hcurv hval hH hconv hD hdist hG'p hGV'p hG' hGV' hη0 hη hT).trans_eq ?_⟩
    have hT_pos : 0 < T := lt_of_lt_of_le
      (Nat.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) (mul_pos hη0 hμ))) hT
    have hterm1_eq : 3 * G' * G_V' * Real.sqrt (Real.log m) / (2 * μ_hat * Real.sqrt K) =
        (3 * G' * G_V' * Real.sqrt (Real.log m) / (2 * μ_hat)) * Real.sqrt T / Real.sqrt N := by
      subst hN; rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg K),
        div_mul_eq_div_mul_one_div _ (2 * μ_hat) (Real.sqrt K)]
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)).ne', hμh.ne']
    dsimp only [R]; rw [hterm1_eq]; ring
/-- For $\gamma > 0$, $\gamma I$ satisfies `IsHessianApproximator ℓ γ γ (max |γ - μ| |L - γ|)`. -/
theorem isHessianApproximator_isotropicHessianApprox {γ : ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hγ : 0 < γ) : IsHessianApproximator ℓ γ γ (max |γ - μ| |L - γ|)
      (isotropicHessianApprox (E := E) (fun _ ↦ γ)) := by
  have hμ := (hasDomainCurvature_iff.mp hcurv).1; set M := max |γ - μ| |L - γ|
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hsmul_le {a b : ℝ} (hab : a ≤ b) : a • (1 : E →L[ℝ] E) ≤ b • (1 : E →L[ℝ] E) :=
    ContinuousLinearMap.le_def.mpr <| by simpa only [sub_smul] using
      (ContinuousLinearMap.isPositive_one (E := E)).smul_of_nonneg (sub_nonneg.mpr hab)
  rw [isHessianApproximator_iff]; refine ⟨hγ, hγ, hM0, fun w hw ↦ ?_⟩
  rw [isotropicHessianApprox_def, ← ContinuousLinearMap.one_def]; refine ⟨le_rfl, le_rfl, ?_⟩
  have hlo := smul_one_le_exactOptHessian hcurv hw; have hhi := exactOptHessian_le_smul_one hcurv hw
  have h0γ : (0 : E →L[ℝ] E) ≤ γ • 1 := by simpa only [zero_smul] using hsmul_le hγ.le
  have h0μ : (0 : E →L[ℝ] E) ≤ μ • 1 := by simpa only [zero_smul] using hsmul_le hμ.le
  rw [(((ContinuousLinearMap.nonneg_iff_isPositive.mp h0γ).isSelfAdjoint).sub
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp (h0μ.trans hlo)).isSelfAdjoint)
      |>.opNorm_le_iff_smul_one_bounds hM0)]
  have hsub_lo : (γ - L) • (1 : E →L[ℝ] E) ≤ γ • 1 - exactOptHessian ℓ w := by
    simpa only [sub_smul] using sub_le_sub_left hhi (γ • (1 : E →L[ℝ] E))
  have hsub_hi : γ • (1 : E →L[ℝ] E) - exactOptHessian ℓ w ≤ (γ - μ) • 1 := by
    simpa only [sub_smul] using sub_le_sub_left hlo (γ • (1 : E →L[ℝ] E))
  exact ⟨(hsmul_le (by linarith [(le_abs_self (L - γ)).trans (le_max_right |γ - μ| |L - γ|)])).trans
    hsub_lo, hsub_hi.trans (hsmul_le ((le_abs_self (γ - μ)).trans (le_max_left _ _)))⟩
end Hilbert
/-- Reducible error bound $\mathcal{E}(K, T)$ in terms of outer rounds $K$ and inner horizon $T$. -/
noncomputable def detReducibleError (m K T : ℕ) (G G_V L L_V μ μ_hat η R : ℝ) : ℝ :=
  3 * G * G_V * Real.sqrt (Real.log m) / (2 * μ_hat * Real.sqrt K) +
    2 * (1 - η * μ / 2) ^ (T - 1) * (η * (T : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ)
lemma detReducibleError_def (m K T : ℕ) (G G_V L L_V μ μ_hat η R : ℝ) :
    detReducibleError m K T G G_V L L_V μ μ_hat η R =
      3 * G * G_V * Real.sqrt (Real.log m) / (2 * μ_hat * Real.sqrt K) + 2 *
        (1 - η * μ / 2) ^ (T - 1) * (η * (T : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ) := by rfl
/-- Reducible error $\mathcal{E}(N, T)$ in terms of total budget $N = K T$ and inner horizon $T$. -/
noncomputable def detBudgetError (m N T : ℕ) (G G_V L L_V μ μ_hat η R : ℝ) : ℝ :=
  3 * G * G_V * Real.sqrt (Real.log m) * Real.sqrt T / (2 * μ_hat * Real.sqrt N) +
    2 * (1 - η * μ / 2) ^ (T - 1) * (η * (T : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ)
lemma detBudgetError_def (m N T : ℕ) (G G_V L L_V μ μ_hat η R : ℝ) :
    detBudgetError m N T G G_V L L_V μ μ_hat η R =
      3 * G * G_V * Real.sqrt (Real.log m) * Real.sqrt T / (2 * μ_hat * Real.sqrt N) + 2 *
        (1 - η * μ / 2) ^ (T - 1) * (η * (T : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ) := by rfl
/-- Under $K T = N$ with $T > 0$, `detReducibleError` coincides with `detBudgetError`. -/
theorem detReducibleError_eq_detBudgetError {m K T N : ℕ} (hT : 0 < T) (hN : K * T = N)
    (G G_V L L_V μ μ_hat η R : ℝ) : detReducibleError m K T G G_V L L_V μ μ_hat η R =
      detBudgetError m N T G G_V L L_V μ μ_hat η R := by
  subst hN; rw [detReducibleError_def, detBudgetError_def, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg K), ← mul_assoc (2 * μ_hat),
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne']
private lemma log_nat_ge_one_of_ge {N : ℕ} (hN : Nat.ceil (Real.exp 1) + 1 ≤ N) :
    (0 : ℝ) < N ∧ 1 ≤ Real.log N := by
  have hN_exp : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_of_lt hN)
  exact ⟨(Real.exp_pos 1).trans_le hN_exp, by simpa using Real.log_le_log (Real.exp_pos 1) hN_exp⟩
private lemma ceil_two_mul_log_bounds {η μ : ℝ} (hη0 : 0 < η) (hμ0 : 0 < μ) {N : ℕ}
    (hN : Nat.ceil (Real.exp 1) + 1 ≤ N) :
    (2 / (η * μ)) * Real.log N ≤ (Nat.ceil (2 * Real.log N / (η * μ)) : ℝ) ∧
      (Nat.ceil (2 * Real.log N / (η * μ)) : ℝ) ≤ (2 / (η * μ) + 1) * Real.log N := by
  have hlog1 := (log_nat_ge_one_of_ge hN).2; have ha := div_pos zero_lt_two (mul_pos hη0 hμ0)
  have harg : 2 * Real.log N / (η * μ) = (2 / (η * μ)) * Real.log N := by ring
  exact ⟨harg ▸ Nat.le_ceil _, by
    linarith [harg ▸ (Nat.ceil_lt_add_one (mul_nonneg ha.le (zero_le_one.trans hlog1))).le]⟩
private lemma isTheta_ceil_two_mul_log {η μ : ℝ} (hη0 : 0 < η) (hμ0 : 0 < μ) :
    (fun N : ℕ ↦ (Nat.ceil (2 * Real.log N / (η * μ)) : ℝ)) =Θ[atTop] (fun N : ℕ ↦ Real.log N) := by
  have ha : 0 < 2 / (η * μ) := div_pos zero_lt_two (mul_pos hη0 hμ0)
  refine ⟨IsBigO.of_bound (2 / (η * μ) + 1) ?_, IsBigO.of_bound (2 / (η * μ))⁻¹ ?_⟩ <;>
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with N hN <;>
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (zero_le_one.trans (log_nat_ge_one_of_ge hN).2)]
  · exact (ceil_two_mul_log_bounds hη0 hμ0 hN).2
  · exact (le_inv_mul_iff₀ ha).mpr ((ceil_two_mul_log_bounds hη0 hμ0 hN).1)
/-- For $T(N) = \lceil 2 \log N / (\eta \mu) \rceil$, `detBudgetError` is $O(\sqrt{\log N / N})$. -/
theorem isBigO_detBudgetError_ceil_log (m : ℕ) (G G_V L L_V μ μ_hat η R : ℝ) (hη0 : 0 < η)
    (hμ0 : 0 < μ) (hημ : η * μ < 2) :
    (fun N : ℕ ↦ detBudgetError m N (Nat.ceil (2 * Real.log N / (η * μ))) G G_V L L_V μ μ_hat η R)
      =O[atTop] (fun N : ℕ ↦ Real.sqrt (Real.log N) / Real.sqrt N) := by
  set a := 2 / (η * μ); have ha : 0 < a := div_pos zero_lt_two (mul_pos hη0 hμ0)
  set q := 1 - η * μ / 2; have hq : 0 < q := by dsimp only [q]; linarith
  set C₁ := |3 * G * G_V * Real.sqrt (Real.log m) / (2 * μ_hat)|
  set C₂ := |η * (L * G_V + L_V * G) * R|; set C₃ := |G * G_V / μ|
  refine IsBigO.of_bound (C₁ * Real.sqrt (a + 1) + 2 * q⁻¹ * (C₂ * (a + 1) + C₃)) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with N hN
  obtain ⟨hNp, hlog1⟩ := log_nat_ge_one_of_ge hN; set TN := Nat.ceil (2 * Real.log N / (η * μ))
  obtain ⟨hTN_lo, hTN_hi⟩ := ceil_two_mul_log_bounds hη0 hμ0 hN
  have hTN_ge1 : 1 ≤ TN := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((mul_pos ha (zero_lt_one.trans_le hlog1)).trans_le hTN_lo))
  have hq1 : q ^ (TN - 1) ≤ q⁻¹ * (N : ℝ)⁻¹ := by
    have hm := mul_le_mul_of_nonneg_right hTN_lo (half_pos (mul_pos hη0 hμ0)).le
    have hsimp : a * Real.log N * (η * μ / 2) = Real.log N := by
      dsimp only [a]; have := (mul_pos hη0 hμ0).ne'; field_simp
    have hq_TN := (pow_one_sub_le_exp_neg (x := η * μ / 2) hq.le TN).trans
      ((Real.exp_le_exp.mpr (by rw [Real.log_inv]; linarith)).trans_eq
        (Real.exp_log (inv_pos.mpr hNp)))
    have hpow : q ^ (TN - 1) * q = q ^ TN := by rw [← pow_succ, Nat.sub_add_cancel hTN_ge1]
    exact (le_inv_mul_iff₀ hq).mpr (by linarith)
  have hrat : Real.log N / (N : ℝ) ≤ Real.sqrt (Real.log N) / Real.sqrt N := by
    have h1 : Real.sqrt (Real.log N) / Real.sqrt N ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hNp)).mpr
      (Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hNp]))
    have hsq_eq : (Real.sqrt (Real.log N) / Real.sqrt N) ^ 2 = Real.log N / (N : ℝ) := by
      rw [div_pow, Real.sq_sqrt (zero_le_one.trans hlog1), Real.sq_sqrt hNp.le]
    nlinarith [show 0 ≤ Real.sqrt (Real.log N) / Real.sqrt N by positivity]
  rw [detBudgetError_def, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine ((abs_add_le _ _).trans (add_le_add
    (b := C₁ * Real.sqrt (a + 1) * (Real.sqrt (Real.log N) / Real.sqrt N))
    (d := 2 * q⁻¹ * (C₂ * (a + 1) + C₃) * (Real.sqrt (Real.log N) / Real.sqrt N))
    ?_ ?_)).trans_eq (by ring)
  · rw [show 3 * G * G_V * Real.sqrt (Real.log m) * Real.sqrt TN / (2 * μ_hat * Real.sqrt N) =
        (3 * G * G_V * Real.sqrt (Real.log m) / (2 * μ_hat)) * (Real.sqrt TN / Real.sqrt N) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg TN) (Real.sqrt_nonneg N))]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((Real.sqrt_le_sqrt hTN_hi).trans_eq (Real.sqrt_mul (by positivity) _))
      (Real.sqrt_nonneg N)) (abs_nonneg _)).trans_eq (by dsimp only [C₁]; ring)
  · have hlin_abs : |η * (TN : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ| ≤
        (C₂ * (a + 1) + C₃) * Real.log N := (abs_add_le _ _).trans <| by
      rw [show η * (TN : ℝ) * (L * G_V + L_V * G) * R =
          (TN : ℝ) * (η * (L * G_V + L_V * G) * R) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg TN)]
      nlinarith [abs_nonneg (η * (L * G_V + L_V * G) * R), abs_nonneg (G * G_V / μ)]
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (pow_nonneg hq.le _)]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left hq1 zero_le_two) hlin_abs (abs_nonneg _)
      (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hrat (by positivity))
private lemma tendsto_sqrt_log_div_sqrt_zero :
    Tendsto (fun N : ℕ ↦ Real.sqrt (Real.log N) / Real.sqrt N) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max 0 b ^ 2, fun x hx ↦ (le_max_right 0 b).trans
      ((Real.sqrt_sq (le_max_left 0 b)).symm.le.trans (Real.sqrt_le_sqrt hx))⟩
  have hupper_lim : Tendsto (fun N : ℕ ↦ 2 * (Real.sqrt (Real.sqrt N))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (hsqrt_top.comp (hsqrt_top.comp tendsto_natCast_atTop_atTop))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN; set u := Real.sqrt (Real.sqrt N)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  have hu_sq : u ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg N)
  have hlog_le : Real.log N ≤ (2 * u) ^ 2 := by
    rw [show (N : ℝ) = u ^ 4 by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu_sq, Real.sq_sqrt (Nat.cast_nonneg N)], Real.log_pow]
    push_cast; nlinarith [Real.log_le_sub_one_of_pos hu_pos, sq_nonneg (2 * u - 1)]
  rw [← hu_sq]; exact (div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt hlog_le).trans_eq
    (Real.sqrt_sq (by positivity))) (sq_nonneg u)).trans_eq (by field_simp [hu_pos.ne'])
/-- Horizon scaling dichotomy between bounded $T(N)$ and logarithmic $T^*(N) = \Theta(\log N)$. -/
theorem rmk_det_horizon_scaling {m : ℕ} {G G_V L L_V μ μ_hat η R : ℝ} (hm : 2 ≤ m) (hG : 0 < G)
    (hGV : 0 < G_V) (hμ_hat : 0 < μ_hat) (hL : 0 ≤ L) (hLV : 0 ≤ L_V) (hR : 0 ≤ R) (hη0 : 0 < η)
    (hμ0 : 0 < μ) (hημ : η * μ < 2) :
    (∀ (T : ℕ → ℕ) (T_max : ℕ), (∀ N, 1 ≤ T N) → (∀ N, T N ≤ T_max) →
      ∃ c₀ > 0, ∀ N : ℕ, 1 ≤ N → c₀ ≤ detBudgetError m N (T N) G G_V L L_V μ μ_hat η R) ∧
    ((fun N : ℕ ↦ (Nat.ceil (2 * Real.log N / (η * μ)) : ℝ)) =Θ[atTop] (fun N : ℕ ↦ Real.log N)) ∧
    ((fun N : ℕ ↦ detBudgetError m N (Nat.ceil (2 * Real.log N / (η * μ)))
        G G_V L L_V μ μ_hat η R) =Θ[atTop] (fun N : ℕ ↦ Real.sqrt (Real.log N) / Real.sqrt N)) ∧
    Tendsto (fun N : ℕ ↦ detBudgetError m N (Nat.ceil (2 * Real.log N / (η * μ)))
        G G_V L L_V μ μ_hat η R) atTop (𝓝 0) := by
  have hq : 0 < 1 - η * μ / 2 := by linarith
  have hbigO := isBigO_detBudgetError_ceil_log m G G_V L L_V μ μ_hat η R hη0 hμ0 hημ
  refine ⟨fun T T_max hT1 hTmax ↦ ?_, isTheta_ceil_two_mul_log hη0 hμ0, ⟨hbigO, ?_⟩,
    hbigO.trans_tendsto tendsto_sqrt_log_div_sqrt_zero⟩
  · refine ⟨2 * (1 - η * μ / 2) ^ T_max * (G * G_V / μ), by positivity, fun N hN ↦ ?_⟩
    rw [detBudgetError_def]
    have ht1_nn := div_nonneg (mul_nonneg (by positivity : 0 ≤ 3 * G * G_V * Real.sqrt (Real.log m))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hT1 N))).le)
      (mul_pos (by positivity : 0 < 2 * μ_hat) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))).le
    have hpow_ge := pow_le_pow_of_le_one hq.le (by linarith [mul_pos hη0 hμ0])
      ((Nat.sub_le (T N) 1).trans (hTmax N))
    linarith [show 0 ≤ η * (T N : ℝ) * (L * G_V + L_V * G) * R by positivity,
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge zero_le_two)
        (by linarith [show 0 ≤ η * (T N : ℝ) * (L * G_V + L_V * G) * R by positivity] :
          G * G_V / μ ≤ η * (T N : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ)
        (by positivity) (by positivity)]
  · set c₀ := 3 * G * G_V * Real.sqrt (Real.log m) / (2 * μ_hat)
    set c := c₀ * Real.sqrt (2 / (η * μ))
    have := Real.sqrt_pos.mpr (Real.log_pos (Nat.one_lt_cast.mpr hm))
    have hc_pos : 0 < c := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with N hN
    set TN := Nat.ceil (2 * Real.log N / (η * μ))
    have hslo := (Real.sqrt_mul (by positivity : 0 ≤ 2 / (η * μ)) (Real.log N)).symm.le.trans
      (Real.sqrt_le_sqrt (ceil_two_mul_log_bounds hη0 hμ0 hN).1)
    have ht1_lo : c * (Real.sqrt (Real.log N) / Real.sqrt N) ≤
        3 * G * G_V * Real.sqrt (Real.log m) * Real.sqrt TN / (2 * μ_hat * Real.sqrt N) :=
      (le_of_eq (by dsimp only [c]; ring)).trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hslo (Real.sqrt_nonneg N))
        (by positivity : 0 ≤ c₀)).trans_eq (by dsimp only [c₀]; ring))
    have herr_lo : c * (Real.sqrt (Real.log N) / Real.sqrt N) ≤
        detBudgetError m N TN G G_V L L_V μ μ_hat η R := by
      rw [detBudgetError_def]
      linarith [show 0 ≤ 2 * (1 - η * μ / 2) ^ (TN - 1) *
        (η * (TN : ℝ) * (L * G_V + L_V * G) * R + G * G_V / μ) by positivity]
    have hlhs : 0 ≤ Real.sqrt (Real.log N) / Real.sqrt N := by positivity
    rw [Real.norm_of_nonneg hlhs, Real.norm_of_nonneg ((mul_nonneg hc_pos.le hlhs).trans herr_lo)]
    exact (le_inv_mul_iff₀ hc_pos).mpr herr_lo
end Papers.arxiv_2602_19510
