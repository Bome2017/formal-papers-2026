module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.ArbitraryLower

import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Anisotropic Counterexample & Intended-Domain Witnesses (`arXiv:2608.10155`, Section 5 & App. E)

This module constructs the genuine-carrier anisotropic correlated-prediction counterexample
refuting Eq. (E.5) (`guess.tex:1315`) and the un-repaired spherical-boundary rate
`intrinsicAdaptiveCapRateSphere`, together with joint intended-domain non-vacuity witnesses on
$d = 4, m = 2$ (both orthogonal and correlated predictions) simultaneously inhabiting Theorem 5 and
Lemma 7, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.exists_anisotropic_intrinsic_proj_counterexample`: counterexample
  refuting Eq. (E.5) and `intrinsicAdaptiveCapRateSphere` for arbitrary $\alpha, \beta, C > 0$
  with $\alpha + \beta < 1$.
* `Papers.arxiv_2608_10155.intended_domain_nonvacuity_witnesses`: joint non-vacuity witnesses on
  $d = 4, m = 2$ ($\alpha = 1/10, \beta = 1/10$) for orthogonal ($\mathrm{Int}\,\Sigma^2 = 2$) and
  correlated ($\mathrm{Int}\,\Sigma^2 = 17/16 \in (1, 2)$) predictions.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Anisotropic Counterexample Refuting Eq. (E.5) and `intrinsicAdaptiveCapRateSphere` -/

private def anisoPred (k : ℕ) (i : Fin (k + k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  match finSumFinEquiv.symm i with
  | Sum.inl _ => stdBasisVec 0
  | Sum.inr j => (3 : ℝ) • stdBasisVec 0 + (4 : ℝ) • stdBasisVec j.succ

private lemma anisoPred_inl (k : ℕ) (a : Fin k) :
    anisoPred k (finSumFinEquiv (Sum.inl a)) = stdBasisVec 0 := by
  unfold anisoPred; rw [Equiv.symm_apply_apply]

private lemma anisoPred_inr (k : ℕ) (j : Fin k) :
    anisoPred k (finSumFinEquiv (Sum.inr j)) =
      (3 : ℝ) • stdBasisVec 0 + (4 : ℝ) • stdBasisVec j.succ := by
  unfold anisoPred; rw [Equiv.symm_apply_apply]

private def anisoAcc (k : ℕ) (j : Fin k) (i : Fin (k + k)) : ℝ≥0 :=
  match finSumFinEquiv.symm i with
  | Sum.inl _ => 2
  | Sum.inr j' => if j' = j then 4 else 10

private lemma anisoAcc_inl (k : ℕ) (j a : Fin k) :
    anisoAcc k j (finSumFinEquiv (Sum.inl a)) = 2 := by
  unfold anisoAcc; rw [Equiv.symm_apply_apply]

private lemma anisoAcc_inr (k : ℕ) (j j' : Fin k) :
    anisoAcc k j (finSumFinEquiv (Sum.inr j')) = if j' = j then 4 else 10 := by
  unfold anisoAcc; rw [Equiv.symm_apply_apply]

private lemma norm_comb_stdBasisVec {k : ℕ} (a b : ℝ) (j : Fin k) :
    ‖a • stdBasisVec (d := k + 1) 0 + b • stdBasisVec j.succ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right,
    inner_stdBasisVec_of_ne (Fin.succ_ne_zero j).symm, norm_smul, norm_smul,
    norm_stdBasisVec, norm_stdBasisVec, Real.norm_eq_abs, Real.norm_eq_abs]
  ring_nf; rw [sq_abs, sq_abs]; ring

/-- **Anisotropic Counterexample (`guess.tex:474-480,733-741,1315`)**: for any $\alpha > 0$,
$\beta > 0$ with $\alpha + \beta < 1$, and any constant $C > 0$, there exist $d, m, n \ge 1$,
nonzero predictions $\hat{\theta}_1, \dots, \hat{\theta}_m \in \mathbb{R}^d$, and an accuracy
vector $r_0 \in \mathbb{R}_+^m$ such that $S_1 \cap B_{r_0} \neq \emptyset$,
$\tilde{\gamma}_{\mathrm{alt},*}^2(1, r_0) < \tilde{\gamma}_*^2(1, r_0)$ (refuting Eq. (E.5)), and
even for the exact spherical-boundary separation curve $\epsilon_{*,\mathrm{sphere}}(r) =
\inf\{\epsilon \ge 0 : S_\epsilon \cap B_r \neq \emptyset \text{ and } n \ge C \cdot
g_{\mathrm{sphere}}(\epsilon, r)\}$, $R_*(\mathcal{P}(\epsilon_{*,\mathrm{sphere}})) > \beta$. -/
theorem exists_anisotropic_intrinsic_proj_counterexample
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hC : 0 < C) :
    ∃ (d m n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r₀ : Fin m → ℝ≥0),
      0 < d ∧ 0 < m ∧ 0 < n ∧ IsNonzeroPredictions θHat ∧
      (sepSphere d 1 ∩ predBall θHat r₀).Nonempty ∧
      minIntrinsicProjNormSqAlt θHat 1 r₀ < minIntrinsicProjNormSqSphere θHat 1 r₀ ∧
      IsValidTest α {nullSeqMeasure d n} (adaptiveIntrinsicProjTest n θHat α) ∧
      let εStarSphere : (Fin m → ℝ≥0) → ℝ := fun r ↦
        sInf {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
          ENNReal.ofReal C * intrinsicAdaptiveCapRateSphere θHat ε r ≤ (n : ℝ≥0∞)}
      β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εStarSphere) ∧
        ∀ ψ, ¬ IsPowerfulTest α β {nullSeqMeasure d n}
          (adaptiveAltMeasures n θHat εStarSphere) ψ := by
  obtain ⟨n, hn_pos, h17C⟩ : ∃ n : ℕ, 0 < n ∧ 17 * C ≤ (n : ℝ) :=
    ⟨max 1 (Nat.ceil (17 * C)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      (Nat.le_ceil (17 * C)).trans (Nat.cast_le.mpr (le_max_right 1 _))⟩
  have hη_pos : 0 < fuzzyHypothesesConst α β := fuzzyHypothesesConst_pos hαβ
  have hE_nonneg : 0 ≤ Real.exp (9 * (n : ℝ) / 4) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  obtain ⟨k, hk13, hk_div_le⟩ : ∃ k : ℕ, 13 ≤ k ∧
      (Real.exp (9 * (n : ℝ) / 4) - 1) / (k : ℝ) ≤ fuzzyHypothesesConst α β := by
    let k₀ := max 13 (Nat.ceil ((Real.exp (9 * (n : ℝ) / 4) - 1) / fuzzyHypothesesConst α β))
    have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
    have hCeil : (Real.exp (9 * (n : ℝ) / 4) - 1) / fuzzyHypothesesConst α β ≤ (k₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 13 _))
    exact ⟨k₀, le_max_left _ _,
      (div_le_iff₀ hk₀_pos).mpr (by linarith [(div_le_iff₀ hη_pos).mp hCeil])⟩
  have hk_pos : 0 < k := by omega
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hNorm_inr : ∀ j : Fin k,
      ‖(3 : ℝ) • stdBasisVec (d := k + 1) 0 + (4 : ℝ) • stdBasisVec j.succ‖ = 5 := fun j ↦
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [norm_comb_stdBasisVec]; norm_num)
  have hNz : IsNonzeroPredictions (anisoPred k) := by
    rw [isNonzeroPredictions_iff]; intro i; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rcases s with a | j
    · rw [anisoPred_inl]; intro h0; have h1 := norm_stdBasisVec (d := k + 1) 0
      rw [h0, norm_zero] at h1; norm_num at h1
    · rw [anisoPred_inr]; intro h0; have h5 := hNorm_inr j; rw [h0, norm_zero] at h5; norm_num at h5
  have hDir_inl : ∀ a : Fin k,
      predDir (anisoPred k) (finSumFinEquiv (Sum.inl a)) = stdBasisVec 0 := fun a ↦ by
    rw [predDir_apply, anisoPred_inl, norm_stdBasisVec, inv_one, one_smul]
  have hDir_inr : ∀ j : Fin k, predDir (anisoPred k) (finSumFinEquiv (Sum.inr j)) =
      (3 / 5 : ℝ) • stdBasisVec 0 + (4 / 5 : ℝ) • stdBasisVec j.succ := fun j ↦ by
    rw [predDir_apply, anisoPred_inr, hNorm_inr j, smul_add, smul_smul, smul_smul]; norm_num
  have hUT_sq : ∀ x : EuclideanSpace ℝ (Fin (k + 1)),
      ‖(predDirMatrix (anisoPred k))ᵀ.toEuclideanLin x‖ ^ 2 =
        (k : ℝ) * x.ofLp 0 ^ 2 +
          ∑ j : Fin k, ((3 / 5 : ℝ) * x.ofLp 0 + (4 / 5 : ℝ) * x.ofLp j.succ) ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · have h1 : ∀ a : Fin k, ‖((predDirMatrix (anisoPred k))ᵀ.toEuclideanLin x).ofLp
          (finSumFinEquiv (Sum.inl a))‖ ^ 2 = x.ofLp 0 ^ 2 := fun a ↦ by
        rw [predDirMatrix_transpose_toEuclideanLin_apply, hDir_inl, inner_stdBasisVec,
          Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [predDirMatrix_transpose_toEuclideanLin_apply, hDir_inr, inner_add_right,
          inner_smul_right, inner_smul_right, inner_stdBasisVec, inner_stdBasisVec,
          Real.norm_eq_abs, sq_abs]
  have hU_sq_ge : (k : ℝ) ≤ ‖predDirMatrix (anisoPred k)‖ ^ 2 := by
    have hNormT : ‖(predDirMatrix (anisoPred k))ᵀ‖ = ‖predDirMatrix (anisoPred k)‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (predDirMatrix (anisoPred k))
    have h1 : ‖(predDirMatrix (anisoPred k))ᵀ.toEuclideanLin (stdBasisVec 0)‖ ≤
        ‖predDirMatrix (anisoPred k)‖ * ‖stdBasisVec (d := k + 1) 0‖ := by
      rw [← hNormT, Matrix.l2_opNorm_def]
      exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin (k + k)) (n := Fin (k + 1))).trans
        LinearMap.toContinuousLinearMap (predDirMatrix (anisoPred k))ᵀ).le_opNorm (stdBasisVec 0)
    rw [norm_stdBasisVec 0, mul_one] at h1
    have hSq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hEval := hUT_sq (stdBasisVec 0)
    have h0 : (stdBasisVec (d := k + 1) 0).ofLp 0 = 1 := by simp [stdBasisVec_ofLp]
    have hPosSum : 0 ≤ ∑ j : Fin k, ((3 / 5 : ℝ) * (1 : ℝ) +
        (4 / 5 : ℝ) * (stdBasisVec (d := k + 1) 0).ofLp j.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [h0] at hEval; linarith
  have hU_sq_le : ‖predDirMatrix (anisoPred k)‖ ^ 2 ≤ 3 * (k : ℝ) := by
    have hNormT : ‖predDirMatrix (anisoPred k)‖ = ‖(predDirMatrix (anisoPred k))ᵀ‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose (predDirMatrix (anisoPred k))).symm
    have hBound : ‖(predDirMatrix (anisoPred k))ᵀ‖ ≤ Real.sqrt (3 * (k : ℝ)) := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hNormDecomp : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + ∑ j : Fin k, x.ofLp j.succ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [Real.norm_eq_abs, sq_abs]
      have hTermLe : ∑ j : Fin k, ((3 / 5 : ℝ) * x.ofLp 0 + (4 / 5 : ℝ) * x.ofLp j.succ) ^ 2 ≤
          (18 / 25 : ℝ) * ((k : ℝ) * x.ofLp 0 ^ 2) +
            (32 / 25 : ℝ) * ∑ j : Fin k, x.ofLp j.succ ^ 2 := by
        calc
          ∑ j : Fin k, ((3 / 5 : ℝ) * x.ofLp 0 + (4 / 5 : ℝ) * x.ofLp j.succ) ^ 2
            ≤ ∑ j : Fin k, ((18 / 25 : ℝ) * x.ofLp 0 ^ 2 + (32 / 25 : ℝ) * x.ofLp j.succ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ by
                linarith [sq_nonneg ((3 / 5 : ℝ) * x.ofLp 0 - (4 / 5 : ℝ) * x.ofLp j.succ)]
          _ = (18 / 25 : ℝ) * ((k : ℝ) * x.ofLp 0 ^ 2) +
                (32 / 25 : ℝ) * ∑ j : Fin k, x.ofLp j.succ ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hSumSuccNonneg : 0 ≤ ∑ j : Fin k, x.ofLp j.succ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
      have hSqLe : ‖(predDirMatrix (anisoPred k))ᵀ.toEuclideanLin x‖ ^ 2 ≤
          (Real.sqrt (3 * (k : ℝ)) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hUT_sq x, hNormDecomp]
        nlinarith [sq_nonneg (x.ofLp 0)]
      exact le_of_sq_le_sq hSqLe (by positivity)
    rw [hNormT]
    exact (pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans (by rw [Real.sq_sqrt (by positivity)])
  have hIntLe4 : predIntrinsicDim (anisoPred k) ≤ 4 := by
    have hTrEq := (canonicalThinSVD_predDirMatrix_sums (anisoPred k)).2.2.2
    have hTrLe : (predCosineMatrix (anisoPred k) * predCosineMatrix (anisoPred k)).trace ≤
        4 * (k : ℝ) ^ 2 := by
      rw [Matrix.trace]
      have hEntrySq : ∀ i₁ i₂ : Fin (k + k), (predCosineMatrix (anisoPred k) i₁ i₂) ^ 2 ≤ 1 := by
        intro i₁ i₂
        have hEntry : predCosineMatrix (anisoPred k) i₁ i₂ =
            ⟪predDir (anisoPred k) i₁, predDir (anisoPred k) i₂⟫ := by
          rw [predCosineMatrix_def, Matrix.mul_apply, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp [Matrix.transpose_apply, predDirMatrix_apply, mul_comm]
        rw [hEntry, ← sq_abs]
        have hCS := abs_real_inner_le_norm (predDir (anisoPred k) i₁) (predDir (anisoPred k) i₂)
        rw [norm_predDir hNz i₁, norm_predDir hNz i₂, mul_one] at hCS
        nlinarith [abs_nonneg ⟪predDir (anisoPred k) i₁, predDir (anisoPred k) i₂⟫]
      have hSymm : ∀ i₁ i₂ : Fin (k + k),
          predCosineMatrix (anisoPred k) i₂ i₁ = predCosineMatrix (anisoPred k) i₁ i₂ :=
        fun i₁ i₂ ↦ congrFun (congrFun (by simp [predCosineMatrix_def, Matrix.transpose_mul] :
          (predCosineMatrix (anisoPred k))ᵀ = predCosineMatrix (anisoPred k)) i₁) i₂
      calc
        ∑ i₁ : Fin (k + k),
            (predCosineMatrix (anisoPred k) * predCosineMatrix (anisoPred k)).diag i₁
          = ∑ i₁ : Fin (k + k), ∑ i₂ : Fin (k + k), (predCosineMatrix (anisoPred k) i₁ i₂) ^ 2 :=
            Finset.sum_congr rfl fun i₁ _ ↦ by
              rw [Matrix.diag_apply, Matrix.mul_apply]
              exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [hSymm i₁ i₂, sq]
        _ ≤ ∑ _ : Fin (k + k), ∑ _ : Fin (k + k), (1 : ℝ) :=
            Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ hEntrySq i₁ i₂
        _ = 4 * (k : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; ring
    have hU4_ge : (k : ℝ) ^ 2 ≤ ‖predDirMatrix (anisoPred k)‖ ^ 4 := by nlinarith
    have hU4_pos : 0 < ‖predDirMatrix (anisoPred k)‖ ^ 4 :=
      lt_of_lt_of_le (pow_pos hk_real_pos 2) hU4_ge
    rw [hTrEq] at hTrLe
    have hIntNonneg : 0 ≤ predIntrinsicDim (anisoPred k) :=
      le_trans zero_le_one (one_le_opNorm_and_predIntrinsicDim (by omega) hNz).2
    nlinarith
  let θSph : Fin k → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun j ↦ (3 / 5 : ℝ) • stdBasisVec 0 + (4 / 5 : ℝ) • stdBasisVec j.succ
  let θAlt : Fin k → EuclideanSpace ℝ (Fin (k + 1)) := fun j ↦ (3 / 2 : ℝ) • stdBasisVec j.succ
  have hSphMem : ∀ j : Fin k,
      θSph j ∈ sepSphere (k + 1) 1 ∩ predBall (anisoPred k) (anisoAcc k j) := by
    intro j
    have hNorm1 : ‖θSph j‖ = 1 := by
      rw [show θSph j = predDir (anisoPred k) (finSumFinEquiv (Sum.inr j)) from (hDir_inr j).symm,
        norm_predDir hNz]
    refine ⟨mem_sepSphere_iff.mpr hNorm1, mem_predBall_iff.mpr fun i ↦ ?_⟩
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rcases s with a | j'
    · rw [anisoPred_inl, anisoAcc_inl]
      have hSub : θSph j - stdBasisVec 0 =
          (-2 / 5 : ℝ) • stdBasisVec 0 + (4 / 5 : ℝ) • stdBasisVec j.succ := by
        ext l; simp [θSph]; ring
      exact le_of_sq_le_sq (by rw [hSub, norm_comb_stdBasisVec]; norm_num) (by positivity)
    · rw [anisoPred_inr, anisoAcc_inr]; split_ifs with hjj'
      · subst j'
        have hSub : θSph j - ((3 : ℝ) • stdBasisVec 0 + (4 : ℝ) • stdBasisVec j.succ) =
            (-12 / 5 : ℝ) • stdBasisVec 0 + (-16 / 5 : ℝ) • stdBasisVec j.succ := by
          ext l; simp [θSph]; ring
        exact le_of_sq_le_sq (by rw [hSub, norm_comb_stdBasisVec]; norm_num) (by positivity)
      · exact (norm_sub_le _ _).trans (by rw [hNorm1, hNorm_inr j']; norm_num)
  have hSphLower : ∀ j : Fin k,
      3 / 25 ≤ minIntrinsicProjNormSqSphere (anisoPred k) 1 (anisoAcc k j) := by
    intro j; rw [minIntrinsicProjNormSqSphere_def]
    refine le_csInf (Set.Nonempty.image _ ⟨θSph j, hSphMem j⟩) ?_
    rintro _ ⟨θ, ⟨hS, hB⟩, rfl⟩
    have hNormθ : ‖θ‖ = 1 := mem_sepSphere_iff.mp hS
    have hDist4 := mem_predBall_iff.mp hB (finSumFinEquiv (Sum.inr j))
    rw [anisoPred_inr, anisoAcc_inr] at hDist4; simp only [↓reduceIte] at hDist4
    have hDistSq : ‖θ - ((3 : ℝ) • stdBasisVec 0 + (4 : ℝ) • stdBasisVec j.succ)‖ ^ 2 ≤ 16 := by
      have hN := norm_nonneg (θ - ((3 : ℝ) • stdBasisVec 0 + (4 : ℝ) • stdBasisVec j.succ))
      have hD4 : ‖θ - ((3 : ℝ) • stdBasisVec 0 + (4 : ℝ) • stdBasisVec j.succ)‖ ≤ 4 := by
        simpa using hDist4
      nlinarith
    rw [norm_sub_sq_real, hNormθ, hNorm_inr j, inner_add_right, inner_smul_right,
      inner_smul_right, inner_stdBasisVec, inner_stdBasisVec] at hDistSq
    have hCoordSq : θ.ofLp 0 ^ 2 + θ.ofLp j.succ ^ 2 ≤ 1 := by
      have h1 : ‖θ‖ ^ 2 = 1 := by rw [hNormθ]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      linarith [Finset.single_le_sum (fun l _ ↦ sq_nonneg (θ.ofLp l.succ)) (Finset.mem_univ j)]
    have hθ0 : θ.ofLp 0 = 3 / 5 := by
      have hZeroSq : (θ.ofLp 0 - 3 / 5) ^ 2 + (θ.ofLp j.succ - 4 / 5) ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg (θ.ofLp 0 - 3 / 5), sq_nonneg (θ.ofLp j.succ - 4 / 5)]
    rw [intrinsicProjNormSq_def]
    have hNumGe :
        (9 / 25 : ℝ) * (k : ℝ) ≤ ‖(predDirMatrix (anisoPred k))ᵀ.toEuclideanLin θ‖ ^ 2 := by
      have hEval := hUT_sq θ
      have hPosSum : 0 ≤ ∑ l : Fin k,
          ((3 / 5 : ℝ) * (3 / 5 : ℝ) + (4 / 5 : ℝ) * θ.ofLp l.succ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [hθ0] at hEval; linarith
    rw [le_div_iff₀ (lt_of_lt_of_le hk_real_pos hU_sq_ge)]; nlinarith
  have hAltMem : ∀ j : Fin k, θAlt j ∈ altParamSet (anisoPred k) 1 (anisoAcc k j) := by
    intro j
    have hNormAlt : ‖θAlt j‖ = 3 / 2 := by
      dsimp [θAlt]; rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec]; norm_num
    refine mem_altParamSet_iff.mpr ⟨by linarith, mem_predBall_iff.mpr fun i ↦ ?_⟩
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rcases s with a | j'
    · rw [anisoPred_inl, anisoAcc_inl]
      have hSub : θAlt j - stdBasisVec 0 =
          (-1 : ℝ) • stdBasisVec 0 + (3 / 2 : ℝ) • stdBasisVec j.succ := by
        ext l; simp [θAlt]; ring
      exact le_of_sq_le_sq (by rw [hSub, norm_comb_stdBasisVec]; norm_num) (by positivity)
    · rw [anisoPred_inr, anisoAcc_inr]; split_ifs with hjj'
      · subst j'
        have hSub : θAlt j - ((3 : ℝ) • stdBasisVec 0 + (4 : ℝ) • stdBasisVec j.succ) =
            (-3 : ℝ) • stdBasisVec 0 + (-5 / 2 : ℝ) • stdBasisVec j.succ := by
          ext l; simp [θAlt]; ring
        exact le_of_sq_le_sq (by rw [hSub, norm_comb_stdBasisVec]; norm_num) (by positivity)
      · exact (norm_sub_le _ _).trans (by rw [hNormAlt, hNorm_inr j']; norm_num)
  have hAltUpper : ∀ j : Fin k,
      minIntrinsicProjNormSqAlt (anisoPred k) 1 (anisoAcc k j) ≤ (36 / 25 : ℝ) / (k : ℝ) := by
    intro j
    have hUT_alt : ‖(predDirMatrix (anisoPred k))ᵀ.toEuclideanLin (θAlt j)‖ ^ 2 = 36 / 25 := by
      rw [hUT_sq (θAlt j)]
      have h0 : (θAlt j).ofLp 0 = 0 := by simp [θAlt, stdBasisVec_ofLp, (Fin.succ_ne_zero j).symm]
      have hSucc : ∀ l : Fin k, (θAlt j).ofLp l.succ = if l = j then 3 / 2 else 0 := fun l ↦ by
        simp [θAlt, stdBasisVec_ofLp]
      rw [h0, zero_pow two_ne_zero, mul_zero, zero_add]
      have hSum : (∑ l : Fin k, ((3 / 5 : ℝ) * 0 + (4 / 5 : ℝ) * (θAlt j).ofLp l.succ) ^ 2) =
          ∑ l : Fin k, if l = j then (36 / 25 : ℝ) else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by rw [hSucc l]; split_ifs <;> norm_num
      rw [hSum, Finset.sum_ite_eq' Finset.univ j]; simp
    have hLe : minIntrinsicProjNormSqAlt (anisoPred k) 1 (anisoAcc k j) ≤
        intrinsicProjNormSq (anisoPred k) (θAlt j) := by
      rw [minIntrinsicProjNormSqAlt_def]
      exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; rw [intrinsicProjNormSq_def]; positivity⟩
        ⟨θAlt j, hAltMem j, rfl⟩
    refine hLe.trans ?_; rw [intrinsicProjNormSq_def, hUT_alt]
    exact div_le_div_of_nonneg_left (by positivity) hk_real_pos hU_sq_ge
  let j₀ : Fin k := ⟨0, hk_pos⟩
  have hStrictGap : minIntrinsicProjNormSqAlt (anisoPred k) 1 (anisoAcc k j₀) <
      minIntrinsicProjNormSqSphere (anisoPred k) 1 (anisoAcc k j₀) := by
    have hk13_real : (13 : ℝ) ≤ k := Nat.cast_le.mpr hk13
    have hFrac : (36 / 25 : ℝ) / (k : ℝ) < 3 / 25 := by rw [div_lt_iff₀ hk_real_pos]; linarith
    linarith [hAltUpper j₀, hSphLower j₀]
  let εStarSphere : (Fin (k + k) → ℝ≥0) → ℝ := fun r ↦
    sInf {ε : ℝ | 0 ≤ ε ∧ (sepSphere (k + 1) ε ∩ predBall (anisoPred k) r).Nonempty ∧
      ENNReal.ofReal C * intrinsicAdaptiveCapRateSphere (anisoPred k) ε r ≤ (n : ℝ≥0∞)}
  have hAltInAdapt : ∀ j : Fin k, θAlt j ∈ adaptiveParamSet (anisoPred k) εStarSphere := by
    intro j
    have hEpsLe1 : εStarSphere (anisoAcc k j) ≤ 1 := by
      refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, ⟨θSph j, hSphMem j⟩, ?_⟩
      have hSqrtLe2 : Real.sqrt (predIntrinsicDim (anisoPred k)) ≤ 2 := by
        have hEq4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [hEq4]; exact Real.sqrt_le_sqrt hIntLe4
      have hCapLe : intrinsicAdaptiveCapRateSphere (anisoPred k) 1 (anisoAcc k j) ≤
          ENNReal.ofReal 17 := by
        rw [intrinsicAdaptiveCapRateSphere_def]; refine inf_le_of_left_le ?_
        have hSphPos : 0 < minIntrinsicProjNormSqSphere (anisoPred k) 1 (anisoAcc k j) :=
          lt_of_lt_of_le (by positivity) (hSphLower j)
        rw [← ENNReal.ofReal_div_of_pos hSphPos]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hSphPos).mpr (by linarith [hSphLower j]))
      calc
        ENNReal.ofReal C * intrinsicAdaptiveCapRateSphere (anisoPred k) 1 (anisoAcc k j)
          ≤ ENNReal.ofReal C * ENNReal.ofReal 17 := mul_le_mul_of_nonneg_left hCapLe zero_le
        _ = ENNReal.ofReal (17 * C) := by rw [← ENNReal.ofReal_mul hC.le, mul_comm]
        _ ≤ (n : ℝ≥0∞) := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h17C
    have hMem1 := mem_altParamSet_iff.mp (hAltMem j)
    exact mem_adaptiveParamSet_iff.mpr ⟨anisoAcc k j,
      mem_altParamSet_iff.mpr ⟨hEpsLe1.trans hMem1.1, hMem1.2⟩⟩
  have : Nonempty (Fin k) := ⟨j₀⟩
  let μ : Measure (EuclideanSpace ℝ (Fin (k + 1))) := uniformFinMeasure θAlt
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFinMeasure θAlt
  have hSupp : ∀ᵐ θ ∂μ, gaussianSeqMeasure (k + 1) n θ ∈
      adaptiveAltMeasures n (anisoPred k) εStarSphere :=
    ae_uniformFinMeasure_of_forall θAlt fun j ↦ by
      rw [adaptiveAltMeasures_def]; exact ⟨θAlt j, hAltInAdapt j, rfl⟩
  have hChiLe : chiSqDiv (μ.bind (gaussianSeqMeasure (k + 1) n)) (nullSeqMeasure (k + 1) n) ≤
      ENNReal.ofReal (fuzzyHypothesesConst α β) := by
    have hId := one_add_chiSqDiv_bind_gaussianSeqMeasure hn_pos μ
    let E_exp : ℝ := Real.exp (9 * (n : ℝ) / 4) - 1
    let G : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪p.1, p.2⟫))
    have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp
      (by fun_prop : Continuous fun p :
        EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)) ↦
          Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)).measurable
    have hk_enn_ne0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hk_enn_top : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
    have hProd : ∫⁻ p, G p ∂(μ.prod μ) = 1 + ENNReal.ofReal (E_exp / (k : ℝ)) := by
      rw [lintegral_prod G hG_meas.aemeasurable]
      have hInner : ∀ x : EuclideanSpace ℝ (Fin (k + 1)),
          ∫⁻ y, G (x, y) ∂μ = (k : ℝ≥0∞)⁻¹ * ∑ j : Fin k, G (x, θAlt j) := fun x ↦ by
        simpa [Fintype.card_fin] using lintegral_uniformFinMeasure θAlt
          (hG_meas.comp (by fun_prop : Continuous (fun y ↦ (x, y))).measurable)
      simp_rw [hInner]
      have hOuterMeas : Measurable (fun x ↦ (k : ℝ≥0∞)⁻¹ * ∑ j : Fin k, G (x, θAlt j)) :=
        (Finset.measurable_sum _ fun j _ ↦
          hG_meas.comp (by fun_prop : Continuous (fun x ↦ (x, θAlt j))).measurable).const_mul _
      rw [lintegral_uniformFinMeasure θAlt hOuterMeas, Fintype.card_fin]
      have hPair : ∀ i j : Fin k,
          G (θAlt i, θAlt j) = 1 + if j = i then ENNReal.ofReal E_exp else 0 := by
        intro i j; dsimp only [G]
        by_cases hij : j = i
        · subst j
          have hIn : ⟪θAlt i, θAlt i⟫ = 9 / 4 := by
            dsimp [θAlt]
            rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_stdBasisVec]
            norm_num
          simp only [↓reduceIte, hIn, show (n : ℝ) * (9 / 4) = 9 * (n : ℝ) / 4 by ring]
          have hSplit : Real.exp (9 * (n : ℝ) / 4) = 1 + E_exp := by dsimp [E_exp]; ring
          rw [hSplit, ENNReal.ofReal_add zero_le_one hE_nonneg, ENNReal.ofReal_one]
        · simp only [hij, ↓reduceIte, add_zero]
          have hIn : ⟪θAlt i, θAlt j⟫ = 0 := by
            dsimp [θAlt]
            rw [inner_smul_left, inner_smul_right,
              inner_stdBasisVec_of_ne (fun h ↦ hij (Fin.succ_inj.mp h.symm))]; norm_num
          simp [hIn]
      have hRow : ∀ i : Fin k,
          (k : ℝ≥0∞)⁻¹ * ∑ j : Fin k, G (θAlt i, θAlt j) =
            1 + ENNReal.ofReal (E_exp / (k : ℝ)) := by
        intro i; simp_rw [hPair i]; rw [Finset.sum_add_distrib, mul_add]
        have h1 : (k : ℝ≥0∞)⁻¹ * (∑ _ : Fin k, (1 : ℝ≥0∞)) = 1 := by
          simp [ENNReal.inv_mul_cancel hk_enn_ne0 hk_enn_top]
        have h2 : (k : ℝ≥0∞)⁻¹ * (∑ j : Fin k, if j = i then ENNReal.ofReal E_exp else 0) =
            ENNReal.ofReal (E_exp / (k : ℝ)) := by
          rw [Finset.sum_ite_eq' Finset.univ i]; simp only [Finset.mem_univ, ↓reduceIte]
          rw [ENNReal.ofReal_div_of_pos hk_real_pos, ENNReal.ofReal_natCast, div_eq_mul_inv,
            mul_comm]
        rw [h1, h2]
      simp_rw [hRow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel hk_enn_ne0 hk_enn_top, one_mul]
    rw [hProd] at hId
    rw [(ENNReal.add_right_inj ENNReal.one_ne_top).mp hId]
    exact ENNReal.ofReal_le_ofReal hk_div_le
  have hRiskGt : β < minimaxTestingRisk α {nullSeqMeasure (k + 1) n}
      (adaptiveAltMeasures n (anisoPred k) εStarSphere) :=
    minimaxTestingRisk_gt_of_chiSqDiv_bind_le
      (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP)
      (measurable_gaussianSeqMeasure (k + 1) hn_pos)
      (fun _ ↦ inferInstance) μ hSupp hα.le hαβ hChiLe
  exact ⟨k + 1, k + k, n, anisoPred k, anisoAcc k j₀, by omega, by omega, hn_pos, hNz,
    ⟨θSph j₀, hSphMem j₀⟩, hStrictGap,
    adaptiveIntrinsicProjTest_isValidTest n (anisoPred k) hα (by linarith), hRiskGt,
    fun ψ hPow ↦ not_le_of_gt hRiskGt (minimaxTestingRisk_le_of_isPowerfulTest
      (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP) hPow)⟩

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses ($d = 4, m = 2$) -/

private lemma unitTwoPred_nonvacuous_at
    {θHat : Fin 2 → EuclideanSpace ℝ (Fin 4)}
    (hUnit : ∀ i : Fin 2, ‖θHat i‖ = 1) (hSumGt1 : 1 < ‖θHat 0 + θHat 1‖ ^ 2)
    {n : ℕ} (hn_pos : 0 < n) {C_up C_lb C'_lb : ℝ}
    (hCup : 0 < C_up) (hClb : 0 < C_lb) (hC'lb : 0 < C'_lb)
    (h2Cup : 2 * C_up ≤ (n : ℝ)) (h2C'lb : 2 * C'_lb ≤ (n : ℝ)) :
    IsNonzeroPredictions θHat ∧ 2 * Module.finrank ℝ (predSpan θHat) ≤ 4 ∧
      ∃ (εCurveUp εTildeLb : (Fin 2 → ℝ≥0) → ℝ) (r₀ : Fin 2 → ℝ≥0),
        (adaptiveAltMeasures n θHat εCurveUp).Nonempty ∧
        (∀ r : Fin 2 → ℝ≥0, (altParamSet θHat (εCurveUp r) r).Nonempty →
          {ε : ℝ | 0 ≤ ε ∧ (sepSphere 4 ε ∩ predBall θHat r).Nonempty ∧
              ENNReal.ofReal C_up * intrinsicAdaptiveRateAlt θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty ∧
            sInf {ε : ℝ | 0 ≤ ε ∧ (sepSphere 4 ε ∩ predBall θHat r).Nonempty ∧
              ENNReal.ofReal C_up * intrinsicAdaptiveRateAlt θHat ε r ≤ (n : ℝ≥0∞)} <
                εCurveUp r) ∧
        HasIntrinsicSameSeparation θHat εTildeLb ∧
        (altParamSet θHat (εTildeLb r₀) r₀).Nonempty ∧
        (looseIntrinsicLowerSet n C'_lb θHat r₀).Nonempty ∧
        looseIntrinsicGamma θHat (εTildeLb r₀) r₀ *
            Real.sqrt ((2 : ℝ) / predIntrinsicDim θHat) ≤ εTildeLb r₀ ∧
        εTildeLb r₀ < C_lb * sInf (looseIntrinsicLowerSet n C'_lb θHat r₀) := by
  have hNz : IsNonzeroPredictions θHat := isNonzeroPredictions_iff.mpr fun i h0 ↦ by
    have h1 := hUnit i; rw [h0, norm_zero] at h1; norm_num at h1
  have hRank : 2 * Module.finrank ℝ (predSpan θHat) ≤ 4 := by
    have hLe := finrank_predSpan_le_min θHat; omega
  obtain ⟨hOp1, hInt1⟩ := one_le_opNorm_and_predIntrinsicDim (by decide) hNz
  have hSqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  let r₁ : Fin 2 → ℝ≥0 := fun _ ↦ 3
  let εCurveUp : (Fin 2 → ℝ≥0) → ℝ := fun r ↦ if r = r₁ then 2 else (r 0 : ℝ) + 2
  have hθ2_mem : (2 : ℝ) • stdBasisVec (d := 4) 0 ∈ altParamSet θHat (εCurveUp r₁) r₁ := by
    dsimp [εCurveUp]; simp only [↓reduceIte]
    have hN2 : ‖(2 : ℝ) • stdBasisVec (d := 4) 0‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec]; norm_num
    refine mem_altParamSet_iff.mpr ⟨hN2.ge, mem_predBall_iff.mpr fun i ↦ ?_⟩
    exact (norm_sub_le _ _).trans (by rw [hN2, hUnit i]; dsimp [r₁]; norm_num)
  have hUpHyp : ∀ r : Fin 2 → ℝ≥0, (altParamSet θHat (εCurveUp r) r).Nonempty →
      {ε : ℝ | 0 ≤ ε ∧ (sepSphere 4 ε ∩ predBall θHat r).Nonempty ∧
          ENNReal.ofReal C_up * intrinsicAdaptiveRateAlt θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty ∧
        sInf {ε : ℝ | 0 ≤ ε ∧ (sepSphere 4 ε ∩ predBall θHat r).Nonempty ∧
          ENNReal.ofReal C_up * intrinsicAdaptiveRateAlt θHat ε r ≤ (n : ℝ≥0∞)} < εCurveUp r := by
    intro r ⟨θ, hθ⟩
    by_cases hr : r = r₁
    · subst r
      have h1Mem : (1 : ℝ) ∈ {ε : ℝ | 0 ≤ ε ∧ (sepSphere 4 ε ∩ predBall θHat r₁).Nonempty ∧
          ENNReal.ofReal C_up * intrinsicAdaptiveRateAlt θHat ε r₁ ≤ (n : ℝ≥0∞)} := by
        refine ⟨zero_le_one, ⟨stdBasisVec 0, mem_sepSphere_iff.mpr (norm_stdBasisVec 0),
          mem_predBall_iff.mpr fun i ↦ (norm_sub_le _ _).trans
            (by rw [norm_stdBasisVec, hUnit i]; dsimp [r₁]; norm_num)⟩, ?_⟩
        have hRateLe2 : intrinsicAdaptiveRateAlt θHat 1 r₁ ≤ ENNReal.ofReal 2 := by
          rw [intrinsicAdaptiveRateAlt_def]; refine inf_le_of_right_le ?_
          rw [hSqrt4]; norm_num
        calc
          ENNReal.ofReal C_up * intrinsicAdaptiveRateAlt θHat 1 r₁
            ≤ ENNReal.ofReal C_up * ENNReal.ofReal 2 := mul_le_mul_of_nonneg_left hRateLe2 zero_le
          _ = ENNReal.ofReal (2 * C_up) := by rw [← ENNReal.ofReal_mul hCup.le, mul_comm]
          _ ≤ (n : ℝ≥0∞) := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h2Cup
      refine ⟨⟨1, h1Mem⟩, lt_of_le_of_lt (csInf_le ⟨0, fun _ h ↦ h.1⟩ h1Mem) ?_⟩
      dsimp [εCurveUp]; norm_num
    · exfalso
      obtain ⟨hGe, hB⟩ := mem_altParamSet_iff.mp hθ
      have hDist0 := mem_predBall_iff.mp hB 0
      have hNormLe : ‖θ‖ ≤ (r 0 : ℝ) + 1 := by
        calc ‖θ‖ = ‖(θ - θHat 0) + θHat 0‖ := by abel_nf
          _ ≤ ‖θ - θHat 0‖ + ‖θHat 0‖ := norm_add_le _ _
          _ ≤ (r 0 : ℝ) + 1 := by linarith [hUnit 0]
      dsimp [εCurveUp] at hGe; simp only [hr, ↓reduceIte] at hGe; linarith
  let r₀ : Fin 2 → ℝ≥0 := fun _ ↦ 1
  have hGammaSq : ∀ ε : ℝ,
      looseIntrinsicGamma θHat ε r₀ ^ 2 = ε ^ 4 / (2 * ‖predDirMatrix θHat‖ ^ 2) := fun ε ↦ by
    have hA : ∀ i : Fin 2, coordLowerBound θHat ε r₀ i = ε ^ 2 / 2 := fun i ↦ by
      rw [coordLowerBound_def, predNorm_apply, hUnit i]; dsimp [r₀]; ring
    have hNormASq : ‖coordLowerVec θHat ε r₀‖ ^ 2 = ε ^ 4 / 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, coordLowerVec_apply, coordLowerVec_apply,
        hA 0, hA 1, Real.norm_eq_abs, sq_abs]; ring
    rw [looseIntrinsicGamma_def, div_pow, hNormASq, div_div]
  have hFeasOfLe1 : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      looseIntrinsicGamma θHat ε r₀ * Real.sqrt ((2 : ℝ) / predIntrinsicDim θHat) ≤ ε := by
    intro ε hε0 hε1
    have hProdSq : (looseIntrinsicGamma θHat ε r₀ *
        Real.sqrt ((2 : ℝ) / predIntrinsicDim θHat)) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow, hGammaSq ε, Real.sq_sqrt (by positivity)]
      have hDenomGe1 : 1 ≤ ‖predDirMatrix θHat‖ ^ 2 * predIntrinsicDim θHat :=
        one_le_mul_of_one_le_of_one_le (by nlinarith) hInt1
      have h1 : ε ^ 4 / (2 * ‖predDirMatrix θHat‖ ^ 2) * (2 / predIntrinsicDim θHat) =
          ε ^ 4 / (‖predDirMatrix θHat‖ ^ 2 * predIntrinsicDim θHat) := by
        field_simp [(lt_of_lt_of_le zero_lt_one hOp1).ne',
          (lt_of_lt_of_le zero_lt_one hInt1).ne']
      rw [h1]
      exact (div_le_self (by positivity) hDenomGe1).trans
        (pow_le_pow_of_le_one hε0 hε1 (by omega))
    exact le_of_sq_le_sq hProdSq hε0
  have h1InLb : (1 : ℝ) ∈ looseIntrinsicLowerSet n C'_lb θHat r₀ := by
    refine mem_looseIntrinsicLowerSet_iff.mpr ⟨zero_le_one, ?_, hFeasOfLe1 1 zero_le_one le_rfl⟩
    have hCapLe2 : looseIntrinsicCapRate θHat 1 r₀ ≤ ENNReal.ofReal 2 := by
      rw [looseIntrinsicCapRate_def]; refine inf_le_of_right_le ?_
      rw [hSqrt4]; norm_num
    calc
      ENNReal.ofReal C'_lb * looseIntrinsicCapRate θHat 1 r₀
        ≤ ENNReal.ofReal C'_lb * ENNReal.ofReal 2 := mul_le_mul_of_nonneg_left hCapLe2 zero_le
      _ = ENNReal.ofReal (2 * C'_lb) := by rw [← ENNReal.ofReal_mul hC'lb.le, mul_comm]
      _ ≤ (n : ℝ≥0∞) := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h2C'lb
  set δ := min (1 / 2 : ℝ) (Real.sqrt (C'_lb / (2 * (n : ℝ))))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ_le_inf : δ ≤ sInf (looseIntrinsicLowerSet n C'_lb θHat r₀) := by
    refine le_csInf ⟨1, h1InLb⟩ fun ε hε ↦ ?_
    obtain ⟨hε0, hRate, _⟩ := mem_looseIntrinsicLowerSet_iff.mp hε
    by_contra hLt; push Not at hLt
    have hε_lt_half : ε < 1 / 2 := lt_of_lt_of_le hLt (min_le_left _ _)
    have hε_lt_sqrt : ε < Real.sqrt (C'_lb / (2 * (n : ℝ))) :=
      lt_of_lt_of_le hLt (min_le_right _ _)
    have hε2_lt : ε ^ 2 < C'_lb / (2 * (n : ℝ)) := by
      have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (C'_lb / (2 * (n : ℝ)))]) hε_lt_sqrt
      rwa [Real.sq_sqrt (by positivity)] at h
    have hnε2_lt : (n : ℝ) * ε ^ 2 < C'_lb / 2 := by
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hMul := mul_lt_mul_of_pos_left hε2_lt hn_real_pos
      have hRhs : (n : ℝ) * (C'_lb / (2 * (n : ℝ))) = C'_lb / 2 := by field_simp [hn_real_pos.ne']
      linarith
    rw [looseIntrinsicCapRate_def] at hRate
    have hNotBranch : ∀ {a q : ℝ}, 1 ≤ a → q ≤ ε ^ 2 →
        ¬ (ENNReal.ofReal C'_lb * (ENNReal.ofReal a / ENNReal.ofReal q) ≤ (n : ℝ≥0∞)) := by
      intro a q ha hq hLe
      have hq0 : ENNReal.ofReal q ≠ 0 := fun h0 ↦ by
        rw [h0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one ha)).ne',
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC'lb).ne'] at hLe
        exact ENNReal.natCast_ne_top n (top_le_iff.mp hLe)
      have hq_pos : 0 < q := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hq0)
      rw [← ENNReal.ofReal_div_of_pos hq_pos, ← ENNReal.ofReal_mul hC'lb.le, ← mul_div_assoc,
        ← ENNReal.ofReal_natCast] at hLe
      have hReal := (div_le_iff₀ hq_pos).mp
        ((ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp hLe)
      have hnq_le : (n : ℝ) * q ≤ (n : ℝ) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)
      nlinarith
    rcases le_total (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
          ENNReal.ofReal (looseIntrinsicGamma θHat ε r₀ ^ 2))
        (ENNReal.ofReal (Real.sqrt ((4 : ℕ) : ℝ)) / ENNReal.ofReal (ε ^ 2)) with hLeft | hRight
    · rw [inf_of_le_left hLeft] at hRate
      have hGamLe : looseIntrinsicGamma θHat ε r₀ ^ 2 ≤ ε ^ 2 := by
        rw [hGammaSq ε]
        have hDenGe2 : 2 ≤ 2 * ‖predDirMatrix θHat‖ ^ 2 := by nlinarith
        have hPow4Le2 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0 (by linarith) (by omega)
        exact (div_le_of_le_mul₀ (by positivity) (sq_nonneg ε) (by nlinarith)).trans le_rfl
      exact hNotBranch (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hInt1) hGamLe hRate
    · rw [inf_of_le_right hRight] at hRate
      exact hNotBranch (by rw [hSqrt4]; norm_num) le_rfl hRate
  set ε_lb := min (1 / 2 : ℝ) (C_lb * δ / 2)
  have hε_lb_pos : 0 < ε_lb := lt_min (by positivity) (by positivity)
  let εTildeLb : (Fin 2 → ℝ≥0) → ℝ := fun _ ↦ ε_lb
  let θMid : EuclideanSpace ℝ (Fin 4) := (1 / 2 : ℝ) • (θHat 0 + θHat 1)
  have hMidMem : θMid ∈ altParamSet θHat (εTildeLb r₀) r₀ := by
    have hPara : ‖θHat 0 + θHat 1‖ ^ 2 + ‖θHat 0 - θHat 1‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hUnit 0, hUnit 1]; ring
    have hDiffLe2 : ‖θHat 0 - θHat 1‖ ≤ 2 :=
      le_of_sq_le_sq (by linarith [sq_nonneg ‖θHat 0 + θHat 1‖]) zero_le_two
    have hMidNormGt : 1 / 2 < ‖θMid‖ := by
      have hGt1 : 1 < ‖θHat 0 + θHat 1‖ := by
        by_contra hLe1; push Not at hLe1
        nlinarith [norm_nonneg (θHat 0 + θHat 1)]
      dsimp [θMid]; rw [norm_smul, Real.norm_eq_abs]; linarith
    refine mem_altParamSet_iff.mpr
      ⟨by dsimp [εTildeLb]; linarith [min_le_left (1 / 2) (C_lb * δ / 2)],
        mem_predBall_iff.mpr fun i ↦ ?_⟩
    fin_cases i <;> dsimp only
    · change ‖θMid - θHat 0‖ ≤ (r₀ 0 : ℝ)
      have hEq : θMid - θHat 0 = (-1 / 2 : ℝ) • (θHat 0 - θHat 1) := by
        dsimp [θMid]; ext l; simp; ring
      rw [hEq, norm_smul, Real.norm_eq_abs]; dsimp [r₀]; norm_num; linarith
    · change ‖θMid - θHat 1‖ ≤ (r₀ 1 : ℝ)
      have hEq : θMid - θHat 1 = (1 / 2 : ℝ) • (θHat 0 - θHat 1) := by
        dsimp [θMid]; ext l; simp; ring
      rw [hEq, norm_smul, Real.norm_eq_abs]; dsimp [r₀]; norm_num; linarith
  exact ⟨hNz, hRank, εCurveUp, εTildeLb, r₀,
    by rw [adaptiveAltMeasures_def]
       exact Set.Nonempty.image _ ⟨_, mem_adaptiveParamSet_iff.mpr ⟨r₁, hθ2_mem⟩⟩,
    hUpHyp, hasIntrinsicSameSeparation_iff.mpr fun _ _ _ hEq _ ↦ hEq,
    ⟨θMid, hMidMem⟩, ⟨1, h1InLb⟩,
    hFeasOfLe1 ε_lb hε_lb_pos.le ((min_le_left _ _).trans (by norm_num)),
    by dsimp [εTildeLb]; nlinarith [min_le_right (1 / 2) (C_lb * δ / 2)]⟩

/-- **Joint Intended-Domain Non-Vacuity Witnesses (`d = 4, m = 2`, `α = 1/10, β = 1/10`)**:
constructs both an orthonormal prediction pair $\hat{\theta}^{\mathrm{orth}} = (e_0, e_1)$
($\mathrm{Int}\,\Sigma^2 = 2$) and a genuinely correlated prediction pair
$\hat{\theta}^{\mathrm{corr}} = (e_0, \frac{3}{5} e_0 + \frac{4}{5} e_1)$
($\mathrm{Int}\,\Sigma^2 = 17/16 \in (1, 2)$) on $\mathbb{R}^4$, and verifies that on BOTH models
the upper bound (Theorem 5) and adaptive lower bound (Lemma 7) are jointly inhabited on nonempty
alternative sets at the same sample size $n$. -/
theorem intended_domain_nonvacuity_witnesses :
    let α : ℝ := 1 / 10
    let β : ℝ := 1 / 10
    ∃ (θHatOrth θHatCorr : Fin 2 → EuclideanSpace ℝ (Fin 4)) (n : ℕ)
      (εUpOrth εLbOrth εUpCorr εLbCorr : (Fin 2 → ℝ≥0) → ℝ),
      0 < n ∧
      IsNonzeroPredictions θHatOrth ∧ AreOrthogonalPredictions θHatOrth ∧
      predIntrinsicDim θHatOrth = 2 ∧
      IsNonzeroPredictions θHatCorr ∧ ¬ AreOrthogonalPredictions θHatCorr ∧
      predIntrinsicDim θHatCorr = 17 / 16 ∧
      (adaptiveAltMeasures n θHatOrth εUpOrth).Nonempty ∧
      IsPowerfulTest α β {nullSeqMeasure 4 n}
        (adaptiveAltMeasures n θHatOrth εUpOrth) (adaptiveIntrinsicProjTest n θHatOrth α) ∧
      β < minimaxTestingRisk α {nullSeqMeasure 4 n}
        (adaptiveAltMeasures n θHatOrth εLbOrth) ∧
      (adaptiveAltMeasures n θHatCorr εUpCorr).Nonempty ∧
      IsPowerfulTest α β {nullSeqMeasure 4 n}
        (adaptiveAltMeasures n θHatCorr εUpCorr) (adaptiveIntrinsicProjTest n θHatCorr α) ∧
      β < minimaxTestingRisk α {nullSeqMeasure 4 n}
        (adaptiveAltMeasures n θHatCorr εLbCorr) := by
  dsimp only
  have hα0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hα1 : (1 / 10 : ℝ) < 1 := by norm_num
  have hβ0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hαβ : (1 / 10 : ℝ) + 1 / 10 < 1 := by norm_num
  obtain ⟨C_up, hCup, hThm5⟩ := thm_upperbound_adaptive_test_arbitrary_predictions hα0 hα1 hβ0
  obtain ⟨C_lb, C'_lb, hClb, hC'lb, hLem54⟩ :=
    lemma_lb_union_multiple_gaussian_seq_l2_testing hα0.le hαβ
  obtain ⟨n, hn_pos, hMaxN⟩ : ∃ n : ℕ, 0 < n ∧ max (2 * C_up) (2 * C'_lb) ≤ (n : ℝ) :=
    ⟨max 1 (Nat.ceil (max (2 * C_up) (2 * C'_lb))),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))⟩
  have h2Cup : 2 * C_up ≤ (n : ℝ) := (le_max_left _ _).trans hMaxN
  have h2C'lb : 2 * C'_lb ≤ (n : ℝ) := (le_max_right _ _).trans hMaxN
  let θHatOrth : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![stdBasisVec 0, stdBasisVec 1]
  let θHatCorr : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
    ![stdBasisVec 0, (3 / 5 : ℝ) • stdBasisVec 0 + (4 / 5 : ℝ) • stdBasisVec 1]
  have hUnitOrth : ∀ i : Fin 2, ‖θHatOrth i‖ = 1 := fun i ↦ by
    fin_cases i <;> simp [θHatOrth, norm_stdBasisVec]
  have hOrthOrth : AreOrthogonalPredictions θHatOrth := by
    rw [areOrthogonalPredictions_iff]; intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact inner_stdBasisVec_of_ne (by decide)
    · exact inner_stdBasisVec_of_ne (by decide)
    · exact absurd rfl hij
  have hSumOrth : 1 < ‖θHatOrth 0 + θHatOrth 1‖ ^ 2 := by
    dsimp [θHatOrth]
    rw [norm_add_sq_real, inner_stdBasisVec_of_ne (by decide), norm_stdBasisVec, norm_stdBasisVec]
    norm_num
  have hNormCorr1 : ‖(3 / 5 : ℝ) • stdBasisVec (d := 4) 0 + (4 / 5 : ℝ) • stdBasisVec 1‖ = 1 := by
    have hSq : ‖(3 / 5 : ℝ) • stdBasisVec (d := 4) 0 + (4 / 5 : ℝ) • stdBasisVec 1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right,
        inner_stdBasisVec_of_ne (by decide), norm_smul, norm_smul, norm_stdBasisVec,
        norm_stdBasisVec]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hSq)
  have hUnitCorr : ∀ i : Fin 2, ‖θHatCorr i‖ = 1 := fun i ↦ by
    fin_cases i
    · simp [θHatCorr, norm_stdBasisVec]
    · simpa [θHatCorr] using hNormCorr1
  have hNotOrthCorr : ¬ AreOrthogonalPredictions θHatCorr := fun hOrth ↦ by
    have h01 := areOrthogonalPredictions_iff.mp hOrth (show (0 : Fin 2) ≠ 1 by decide)
    dsimp [θHatCorr] at h01
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_stdBasisVec, inner_stdBasisVec_of_ne (by decide)] at h01
    norm_num at h01
  have hSumCorr : 1 < ‖θHatCorr 0 + θHatCorr 1‖ ^ 2 := by
    have hEq : θHatCorr 0 + θHatCorr 1 =
        (8 / 5 : ℝ) • stdBasisVec 0 + (4 / 5 : ℝ) • stdBasisVec 1 := by
      ext l; simp [θHatCorr]; ring
    rw [hEq, norm_add_sq_real, inner_smul_left, inner_smul_right,
      inner_stdBasisVec_of_ne (by decide), norm_smul, norm_smul, norm_stdBasisVec,
      norm_stdBasisVec]; norm_num
  obtain ⟨hNzOrth, hRankOrth, εUpOrth, εLbOrth, r₀, hNeOrth, hUpH_O, hSame_O, _, _, hFeas_O,
    hLt_O⟩ := unitTwoPred_nonvacuous_at hUnitOrth hSumOrth hn_pos hCup hClb hC'lb h2Cup h2C'lb
  obtain ⟨hNzCorr, hRankCorr, εUpCorr, εLbCorr, r₀', hNeCorr, hUpH_C, hSame_C, _, _, hFeas_C,
    hLt_C⟩ := unitTwoPred_nonvacuous_at hUnitCorr hSumCorr hn_pos hCup hClb hC'lb h2Cup h2C'lb
  have hIntOrth : predIntrinsicDim θHatOrth = 2 := by
    exact_mod_cast (predIntrinsicDim_and_proj_eq_of_orthogonal hNzOrth hOrthOrth (by decide)).2.1
  have hIntCorr : predIntrinsicDim θHatCorr = 17 / 16 := by
    have hDirEq : ∀ i : Fin 2, predDir θHatCorr i = θHatCorr i := fun i ↦ by
      rw [predDir_apply, hUnitCorr i, inv_one, one_smul]
    have hUT_corr : ∀ x : EuclideanSpace ℝ (Fin 4),
        ‖(predDirMatrix θHatCorr)ᵀ.toEuclideanLin x‖ ^ 2 =
          x.ofLp 0 ^ 2 + ((3 / 5 : ℝ) * x.ofLp 0 + (4 / 5 : ℝ) * x.ofLp 1) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [predDirMatrix_transpose_toEuclideanLin_apply, hDirEq, Real.norm_eq_abs, sq_abs]
      dsimp [θHatCorr]
      rw [inner_stdBasisVec, inner_add_right, inner_smul_right, inner_smul_right,
        inner_stdBasisVec, inner_stdBasisVec]
    have hNormU_sq : ‖predDirMatrix θHatCorr‖ ^ 2 = 8 / 5 := by
      have hNormT : ‖predDirMatrix θHatCorr‖ = ‖(predDirMatrix θHatCorr)ᵀ‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.l2_opNorm_conjTranspose (predDirMatrix θHatCorr)).symm
      rw [hNormT]
      apply le_antisymm
      · have hB : ‖(predDirMatrix θHatCorr)ᵀ‖ ≤ Real.sqrt (8 / 5) := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
          have hSqLe : ‖(predDirMatrix θHatCorr)ᵀ.toEuclideanLin x‖ ^ 2 ≤
              (Real.sqrt (8 / 5) * ‖x‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), hUT_corr x, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_four]
            simp only [Real.norm_eq_abs, sq_abs]
            nlinarith [sq_nonneg (x.ofLp 0 - 2 * x.ofLp 1), sq_nonneg (x.ofLp 2),
              sq_nonneg (x.ofLp 3)]
          exact le_of_sq_le_sq hSqLe (by positivity)
        exact (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans (by rw [Real.sq_sqrt (by positivity)])
      · let z : EuclideanSpace ℝ (Fin 4) :=
          (2 / Real.sqrt 5) • stdBasisVec 0 + (1 / Real.sqrt 5) • stdBasisVec 1
        have hz_norm : ‖z‖ ^ 2 = 1 := by
          dsimp [z]; rw [norm_add_sq_real, inner_smul_left, inner_smul_right,
            inner_stdBasisVec_of_ne (by decide), norm_smul, norm_smul, norm_stdBasisVec,
            norm_stdBasisVec, Real.norm_eq_abs, Real.norm_eq_abs, RCLike.conj_to_real,
            mul_one, mul_one, sq_abs, sq_abs, div_pow, div_pow, Real.sq_sqrt (by positivity)];
            norm_num
        have hLe := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 4)).trans
          LinearMap.toContinuousLinearMap (predDirMatrix θHatCorr)ᵀ).le_opNorm z
        rw [← Matrix.l2_opNorm_def] at hLe
        have hSq := pow_le_pow_left₀ (norm_nonneg _) hLe 2
        change ‖(predDirMatrix θHatCorr)ᵀ.toEuclideanLin z‖ ^ 2 ≤
          (‖(predDirMatrix θHatCorr)ᵀ‖ * ‖z‖) ^ 2 at hSq
        rw [mul_pow, hz_norm, mul_one, hUT_corr z] at hSq
        have hz0 : z.ofLp 0 = 2 / Real.sqrt 5 := by simp [z, stdBasisVec_ofLp]
        have hz1 : z.ofLp 1 = 1 / Real.sqrt 5 := by simp [z, stdBasisVec_ofLp]
        rw [hz0, hz1] at hSq
        have hLhs : (2 / Real.sqrt 5) ^ 2 +
            ((3 / 5 : ℝ) * (2 / Real.sqrt 5) + (4 / 5 : ℝ) * (1 / Real.sqrt 5)) ^ 2 = 8 / 5 := by
          have h1 : (3 / 5 : ℝ) * (2 / Real.sqrt 5) + (4 / 5 : ℝ) * (1 / Real.sqrt 5) =
              2 / Real.sqrt 5 := by ring
          rw [h1, div_pow, Real.sq_sqrt (by positivity)]; norm_num
        linarith
    have hTrSig2 : (predCosineMatrix θHatCorr * predCosineMatrix θHatCorr).trace = 68 / 25 := by
      have hEntry : ∀ i j : Fin 2, predCosineMatrix θHatCorr i j = ⟪θHatCorr i, θHatCorr j⟫ := by
        intro i j; rw [predCosineMatrix_def, Matrix.mul_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by
          simp only [Matrix.transpose_apply, predDirMatrix_apply, RCLike.inner_apply,
            starRingEnd_apply, star_trivial, predDir_apply, PiLp.smul_apply, smul_eq_mul,
            hUnitCorr i, hUnitCorr j, inv_one, one_mul]
          ring
      have h00 : predCosineMatrix θHatCorr 0 0 = 1 := by
        rw [hEntry, real_inner_self_eq_norm_sq, hUnitCorr 0]; norm_num
      have h11 : predCosineMatrix θHatCorr 1 1 = 1 := by
        rw [hEntry, real_inner_self_eq_norm_sq, hUnitCorr 1]; norm_num
      have h01 : predCosineMatrix θHatCorr 0 1 = 3 / 5 := by
        rw [hEntry]; dsimp [θHatCorr]
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          norm_stdBasisVec, inner_stdBasisVec_of_ne (by decide)]; norm_num
      have h10 : predCosineMatrix θHatCorr 1 0 = 3 / 5 := by
        rw [hEntry, real_inner_comm (θHatCorr 0), ← hEntry, h01]
      rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, h10, h11]; norm_num
    have hRel := (canonicalThinSVD_predDirMatrix_sums θHatCorr).2.2.2
    have hU4 : ‖predDirMatrix θHatCorr‖ ^ 4 = 64 / 25 := by
      calc ‖predDirMatrix θHatCorr‖ ^ 4 = (‖predDirMatrix θHatCorr‖ ^ 2) ^ 2 := by ring
        _ = (8 / 5) ^ 2 := by rw [hNormU_sq]
        _ = 64 / 25 := by norm_num
    rw [hTrSig2, hU4] at hRel; linarith
  exact ⟨θHatOrth, θHatCorr, n, εUpOrth, εLbOrth, εUpCorr, εLbCorr, hn_pos, hNzOrth, hOrthOrth,
    hIntOrth, hNzCorr, hNotOrthCorr, hIntCorr, hNeOrth,
    (hThm5 (by decide) (by decide) hn_pos hNzOrth hUpH_O).1,
    ((hLem54 (by decide) (by decide) hn_pos hNzOrth hRankOrth hSame_O).1 r₀ hFeas_O (.inr hLt_O)).1,
    hNeCorr, (hThm5 (by decide) (by decide) hn_pos hNzCorr hUpH_C).1,
    ((hLem54 (by decide) (by decide) hn_pos hNzCorr hRankCorr hSame_C).1 r₀' hFeas_C
      (.inr hLt_C)).1⟩

end Papers.arxiv_2608_10155
