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

public import Papers.arxiv_2608_10155.PredOrthSVD

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adaptive Upper Bounds for Arbitrary Predictions (`arXiv:2608.10155`, Section 5 & Appendix E.1)

This module formalizes the upper-bound theory for adaptive minimax hypothesis testing with
arbitrary (possibly correlated and non-orthogonal) black-box predictions from Section 5,
Section 1.1 (Theorem 5), and Appendix E.1 of `arXiv:2608.10155`, together with the infeasible-regime
achievability counterexample for Lemma 7, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.stdProjAdaptiveRate`,
  `Papers.arxiv_2608_10155.lemma_performance_adaptive_test_with_standard_projection`: Lemma 5.
* `Papers.arxiv_2608_10155.intrinsicAdaptiveRate`,
  `Papers.arxiv_2608_10155.minIntrinsicProjNormSq_eq_of_orthogonal`,
  `Papers.arxiv_2608_10155.lemma_upperbound_adaptive_test_arbitrary_predictions`,
  `Papers.arxiv_2608_10155.thm_upperbound_adaptive_test_arbitrary_predictions`: repaired
  Lemma 6, repaired Theorem 5, and orthogonal rate recovery.
* `Papers.arxiv_2608_10155.looseIntrinsicLowerSet`,
  `Papers.arxiv_2608_10155.exists_arb_adaptive_lb_infeasible_counterexample`: genuine-carrier
  counterexample showing why the feasibility condition $\tilde{\gamma}(\tilde{\epsilon}(r_*), r_*)
  \sqrt{m / \mathrm{Int}\,\Sigma^2} \le \tilde{\epsilon}(r_*)$ is required at $r_*$ in Lemma 7.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Basis Vectors, Finite Uniform Mixtures, and Extended-Real Adaptive Rates -/

/-- Standard basis vector $e_a \in \mathbb{R}^d$. -/
def stdBasisVec {d : ℕ} (a : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Pi.single a (1 : ℝ))

lemma stdBasisVec_ofLp {d : ℕ} (a b : Fin d) :
    (stdBasisVec a).ofLp b = if b = a then 1 else 0 := by simp [stdBasisVec]

lemma inner_stdBasisVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    ⟪x, stdBasisVec a⟫ = x.ofLp a := by rw [PiLp.inner_apply]; simp [stdBasisVec]

lemma norm_stdBasisVec {d : ℕ} (a : Fin d) : ‖stdBasisVec a‖ = 1 := by
  have hSq : ‖stdBasisVec a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
    · simp [stdBasisVec_ofLp]
    · intro b _ hba; simp [stdBasisVec_ofLp, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hSq)

lemma inner_stdBasisVec_of_ne {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    ⟪stdBasisVec a, stdBasisVec b⟫ = 0 := by
  rw [inner_stdBasisVec, stdBasisVec_ofLp]; simp [hab.symm]

/-- Uniform finite Dirac mixture $\frac{1}{|\iota|} \sum_{i \in \iota} \delta_{v(i)}$. -/
def uniformFinMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α] (v : ι → α) : Measure α :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.sum (fun i : ι ↦ Measure.dirac (v i))

lemma uniformFinMeasure_def {ι α : Type*} [Fintype ι] [MeasurableSpace α] (v : ι → α) :
    uniformFinMeasure v =
      (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.sum (fun i : ι ↦ Measure.dirac (v i)) := by rfl

theorem isProbabilityMeasure_uniformFinMeasure {ι α : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace α] (v : ι → α) : IsProbabilityMeasure (uniformFinMeasure v) :=
  ⟨by rw [uniformFinMeasure, smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp [smul_eq_mul, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]⟩

theorem lintegral_uniformFinMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α] (v : ι → α)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂uniformFinMeasure v = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, f (v i) := by
  rw [uniformFinMeasure, lintegral_smul_measure, lintegral_sum_measure, tsum_fintype, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ lintegral_dirac' _ hf

theorem uniformFinMeasure_compl_range {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (v : ι → α) :
    uniformFinMeasure v (Set.range v)ᶜ = 0 := by
  have hFin : (Set.range v).Finite := Set.finite_range v
  rw [uniformFinMeasure, smul_apply, Measure.sum_apply _ hFin.measurableSet.compl, tsum_fintype,
    Finset.sum_eq_zero (fun i _ ↦ by simp [Measure.dirac_apply' _ hFin.measurableSet.compl]),
    smul_zero]

theorem ae_uniformFinMeasure_of_forall {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (v : ι → α) {P : α → Prop} (hP : ∀ i : ι, P (v i)) :
    ∀ᵐ x ∂uniformFinMeasure v, P x := by
  filter_upwards [compl_mem_ae_iff.mpr (uniformFinMeasure_compl_range v)] with x hx
  rw [compl_compl] at hx; rcases hx with ⟨i, rfl⟩; exact hP i

/-- Full standard-projection adaptive sample-complexity rate $g(\epsilon, r)$ in
$\mathbb{R}_{\ge 0 \infty}$ (`\label{lemma:performance_adaptive_test_with_standard_projection}`,
`guess.tex:708-711`). -/
def stdProjAdaptiveRate (d : ℕ) {m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ := by
  classical
  exact if (sepSphere d ε ∩ predBall θHat r).Nonempty then stdProjAdaptiveCapRate θHat ε r
  else (ENNReal.ofReal (Real.sqrt (Module.finrank ℝ (predSpan θHat) : ℝ)) /
      ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2)) ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma stdProjAdaptiveRate_of_nonempty {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (h : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    stdProjAdaptiveRate d θHat ε r = stdProjAdaptiveCapRate θHat ε r := by
  classical unfold stdProjAdaptiveRate; split_ifs; rfl

lemma stdProjAdaptiveRate_of_not_nonempty {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (h : ¬ (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    stdProjAdaptiveRate d θHat ε r =
      (ENNReal.ofReal (Real.sqrt (Module.finrank ℝ (predSpan θHat) : ℝ)) /
          ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by
  classical unfold stdProjAdaptiveRate; split_ifs; rfl

/-- Repaired full intrinsic-projection adaptive sample-complexity rate $g(\epsilon, r)$ in
$\mathbb{R}_{\ge 0 \infty}$ (`\label{lemma:upperbound_adaptive_test_arbitrary_predictions}`,
`guess.tex:735-741`). -/
def intrinsicAdaptiveRate (d : ℕ) {m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ := by
  classical
  exact if (sepSphere d ε ∩ predBall θHat r).Nonempty then intrinsicAdaptiveRateAlt θHat ε r
  else (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
      ENNReal.ofReal (minIntrinsicProjNormSqBall θHat r)) ⊓
    (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))

lemma intrinsicAdaptiveRate_of_nonempty {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (h : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    intrinsicAdaptiveRate d θHat ε r = intrinsicAdaptiveRateAlt θHat ε r := by
  classical unfold intrinsicAdaptiveRate; split_ifs; rfl

lemma intrinsicAdaptiveRate_of_not_nonempty {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (h : ¬ (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    intrinsicAdaptiveRate d θHat ε r =
      (ENNReal.ofReal (Real.sqrt (predIntrinsicDim θHat)) /
          ENNReal.ofReal (minIntrinsicProjNormSqBall θHat r)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by
  classical unfold intrinsicAdaptiveRate; split_ifs; rfl

/-- Feasible rate set $\{\epsilon \ge 0 : n \ge C' \cdot g_{\mathrm{lb}}(\epsilon, r) \text{ and }
\tilde{\gamma}(\epsilon, r) \sqrt{m / \mathrm{Int}\,\Sigma^2} \le \epsilon\}$ underlying
$\tilde{\epsilon}_*(r)$ in Eq. (34) (`\label{eq:epsilon_star_arbitary_predictions_lowerbound}`,
`guess.tex:759`). -/
def looseIntrinsicLowerSet {d m : ℕ} (n : ℕ) (C' : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) : Set ℝ :=
  {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C' * looseIntrinsicCapRate θHat ε r ≤ (n : ℝ≥0∞) ∧
    looseIntrinsicGamma θHat ε r * Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ ε}

lemma looseIntrinsicLowerSet_def {d m : ℕ} (n : ℕ) (C' : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) :
    looseIntrinsicLowerSet n C' θHat r =
      {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C' * looseIntrinsicCapRate θHat ε r ≤ (n : ℝ≥0∞) ∧
        looseIntrinsicGamma θHat ε r * Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ ε} := by rfl

@[simp, grind =]
lemma mem_looseIntrinsicLowerSet_iff {d m : ℕ} {n : ℕ} {C' : ℝ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {r : Fin m → ℝ≥0} {ε : ℝ} :
    ε ∈ looseIntrinsicLowerSet n C' θHat r ↔
      0 ≤ ε ∧ ENNReal.ofReal C' * looseIntrinsicCapRate θHat ε r ≤ (n : ℝ≥0∞) ∧
        looseIntrinsicGamma θHat ε r * Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ ε := by rfl

/-- Lower bounds $\|\hat{U}\|_{\mathrm{op}} \ge 1$ and $\mathrm{Int}\,\Sigma^2 \ge 1$ for $m \ge 1$
nonzero predictions. -/
theorem one_le_opNorm_and_predIntrinsicDim {d m : ℕ} (hm : 0 < m)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} (hNz : IsNonzeroPredictions θHat) :
    1 ≤ ‖predDirMatrix θHat‖ ∧ 1 ≤ predIntrinsicDim θHat := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hMap : (predDirMatrix θHat).toEuclideanLin (stdBasisVec i₀) = predDir θHat i₀ := by
    rw [predDirMatrix_toEuclideanLin_apply]; simp [stdBasisVec_ofLp]
  have hOp : 1 ≤ ‖predDirMatrix θHat‖ := by
    have h1 : ‖(predDirMatrix θHat).toEuclideanLin (stdBasisVec i₀)‖ ≤
        ‖predDirMatrix θHat‖ * ‖stdBasisVec i₀‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin m)).trans
        LinearMap.toContinuousLinearMap (predDirMatrix θHat)).le_opNorm (stdBasisVec i₀)
    rwa [hMap, norm_predDir hNz i₀, norm_stdBasisVec i₀, mul_one] at h1
  refine ⟨hOp, ?_⟩
  let U := predDirMatrix θHat
  let Sig := predCosineMatrix θHat
  have hSig_def : Sig = Uᵀ * U := predCosineMatrix_def θHat
  have hSig_herm : Sig.IsHermitian := by
    rw [hSig_def]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self U
  have hConj : Sigᴴ * Sig = Sig * Sig := by rw [hSig_herm.eq]
  have hSig2_psd : (Sig * Sig).PosSemidef := by
    rw [← hConj]; exact Matrix.posSemidef_conjTranspose_mul_self Sig
  have hNormSig : ‖Sig‖ = ‖U‖ ^ 2 := by
    rw [hSig_def]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
      Matrix.l2_opNorm_conjTranspose_mul_self U
  have hNormSig2 : ‖Sig * Sig‖ = ‖U‖ ^ 4 := by
    rw [← hConj, Matrix.l2_opNorm_conjTranspose_mul_self, hNormSig]; ring
  have hSig2_ne : Sig * Sig ≠ 0 := fun h0 ↦
    (pow_ne_zero 4 (lt_of_lt_of_le zero_lt_one hOp).ne') (hNormSig2.symm.trans (by simp [h0]))
  rw [predIntrinsicDim_def]; exact hSig2_psd.one_le_intrinsicDim_of_ne_zero hSig2_ne

private lemma one_le_finrank_predSpan {d m : ℕ} (hm : 0 < m)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} (hNz : IsNonzeroPredictions θHat) :
    1 ≤ Module.finrank ℝ (predSpan θHat) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hu_ne : predDir θHat i₀ ≠ 0 := fun h0 ↦ by
    have h1 := norm_predDir hNz i₀; rw [h0, norm_zero] at h1; norm_num at h1
  have : Nontrivial (predSpan θHat) :=
    ⟨⟨predDir θHat i₀, predDir_mem_predSpan θHat i₀⟩, 0, fun h ↦ hu_ne (congrArg Subtype.val h)⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

private lemma ennreal_mul_div_le_natCast_imp {C a q : ℝ} {n : ℕ} (hC : 0 < C) (ha : 0 < a)
    (h : ENNReal.ofReal C * (ENNReal.ofReal a / ENNReal.ofReal q) ≤ (n : ℝ≥0∞)) :
    0 < q ∧ C * a ≤ (n : ℝ) * q := by
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := fun hZero ↦ by
    rw [hZero, ENNReal.div_zero ha0, ENNReal.mul_top hC0] at h
    exact ENNReal.natCast_ne_top n (top_le_iff.mp h)
  have hq_pos : 0 < q := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hq0)
  refine ⟨hq_pos, ?_⟩
  rw [← ENNReal.ofReal_div_of_pos hq_pos, ← ENNReal.ofReal_mul hC.le, ← mul_div_assoc,
    ← ENNReal.ofReal_natCast] at h
  exact (div_le_iff₀ hq_pos).mp ((ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp h)

private lemma mul_inf_le_iff_or {c x y z : ℝ≥0∞} (h : c * (x ⊓ y) ≤ z) :
    c * x ≤ z ∨ c * y ≤ z := by
  rcases le_total x y with hxy | hyx
  · rw [inf_of_le_left hxy] at h; exact Or.inl h
  · rw [inf_of_le_right hyx] at h; exact Or.inr h

private lemma exists_eps_mul_div_sqrt_d_le {C : ℝ} (hC : 0 < C) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ εBig : ℝ, 0 < εBig ∧
      ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (εBig ^ 2)) ≤
        (n : ℝ≥0∞) := by
  set εBig := Real.sqrt (C * Real.sqrt (d : ℝ) / (n : ℝ)) + 1
  have hεBig_pos : 0 < εBig := by positivity
  refine ⟨εBig, hεBig_pos, ?_⟩
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hεBig_pos),
    ← ENNReal.ofReal_mul hC.le, ← mul_div_assoc, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hεBig_pos)).mpr ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGe : Real.sqrt (C * Real.sqrt (d : ℝ) / (n : ℝ)) ≤ εBig := by dsimp [εBig]; linarith
  have hSq : C * Real.sqrt (d : ℝ) / (n : ℝ) ≤ εBig ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ C * Real.sqrt (d : ℝ) / (n : ℝ))]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (C * Real.sqrt (d : ℝ) / (n : ℝ))]) hGe
  have hMul := mul_le_mul_of_nonneg_left hSq hn_pos.le
  rwa [mul_div_cancel₀ _ hn_pos.ne'] at hMul

private lemma worstCaseTypeIIError_bonferroni_le_of_pointwise {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsBinaryTest ψ₁) (h₂ : IsBinaryTest ψ₂) {β : ℝ} (hβ : 0 ≤ β)
    (hPt : ∀ θ ∈ S, worstCaseTypeIIError (gaussianSeqMeasure d n '' {θ}) ψ₁ ≤ β ∨
      worstCaseTypeIIError (gaussianSeqMeasure d n '' {θ}) ψ₂ ≤ β) :
    worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (bonferroniTest ψ₁ ψ₂) ≤ β := by
  by_cases hNe : S.Nonempty
  · rw [worstCaseTypeIIError_def]
    refine csSup_le (Set.Nonempty.image _ (Set.Nonempty.image _ hNe)) ?_
    rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    have hSing := bonferroniTest_worstCaseTypeIIError_le h₁ h₂ hβ
      (fun P hP ↦ by rcases hP with ⟨_, rfl, rfl⟩; infer_instance) (hPt θ hθ)
    simpa [worstCaseTypeIIError_def] using hSing
  · rw [Set.not_nonempty_iff_eq_empty.mp hNe, Set.image_empty, worstCaseTypeIIError_empty]
    exact hβ

/-- Every distribution in `adaptiveAltMeasures` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_adaptiveAltMeasures {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εCurve : (Fin m → ℝ≥0) → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ adaptiveAltMeasures n θHat εCurve) :
    IsProbabilityMeasure P := by
  rw [adaptiveAltMeasures_def] at hP; rcases hP with ⟨_, _, rfl⟩; infer_instance

/-- Any level-$\alpha$ valid test with worst-case type-II error $\le \beta$ against
$\mathcal{P}_1$ (consisting of probability measures) certifies $R_*(\mathcal{P}_1) \le \beta$. -/
theorem minimaxTestingRisk_le_of_isPowerfulTest {d n : ℕ}
    {P₁ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hProb : ∀ P ∈ P₁, IsProbabilityMeasure P) {α β : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hPow : IsPowerfulTest α β {nullSeqMeasure d n} P₁ ψ) :
    minimaxTestingRisk α {nullSeqMeasure d n} P₁ ≤ β := by
  rw [isPowerfulTest_iff] at hPow; rw [minimaxTestingRisk_def]
  have hBdd : BddBelow (worstCaseTypeIIError P₁ '' validTests α {nullSeqMeasure d n}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨φ, _, rfl⟩
    by_cases hNe : P₁.Nonempty
    · obtain ⟨P, hP⟩ := hNe; rw [worstCaseTypeIIError_def]
      have hBddAbove : BddAbove ((fun Q : Measure _ ↦ Q.real {x | φ x = 0}) '' P₁) :=
        ⟨1, by rintro _ ⟨Q, hQ, rfl⟩; have := hProb Q hQ; exact measureReal_le_one⟩
      exact le_trans measureReal_nonneg (le_csSup hBddAbove ⟨P, hP, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]
  exact (csInf_le hBdd ⟨ψ, mem_validTests_iff.mpr hPow.1, rfl⟩).trans hPow.2

/-! ### 2. Lemma 5: Adaptive Standard-Projection Test on Arbitrary Predictions -/

private lemma minProjNorm_le_norm_predProj_any {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    (hCap : (sepSphere d ε ∩ predBall θHat r).Nonempty)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ altParamSet θHat ε r) :
    minProjNorm θHat ε r ≤ ‖predProj θHat θ‖ := by
  have hLeD : Module.finrank ℝ (predSpan θHat) ≤ d :=
    (Submodule.finrank_le (predSpan θHat)).trans (by simp)
  rcases lt_or_eq_of_le hLeD with hLt | hEq
  · exact minProjNorm_le_norm_predProj hLt hCap hθ
  · have hTop : predSpan θHat = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hEq, finrank_euclideanSpace_fin])
    have hId : ∀ x : EuclideanSpace ℝ (Fin d), predProj θHat x = x := fun x ↦ by
      rw [predProj_apply, hTop]; exact Submodule.starProjection_eq_self_iff.mpr trivial
    obtain ⟨z₀, hz₀⟩ := hCap
    have hMinLe : minProjNorm θHat ε r ≤ ε := by
      rw [minProjNorm_def]
      calc
        sInf ((fun z ↦ ‖predProj θHat z‖) '' (sepSphere d ε ∩ predBall θHat r))
          ≤ ‖predProj θHat z₀‖ :=
            csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩ ⟨z₀, hz₀, rfl⟩
        _ = ε := by rw [hId z₀, mem_sepSphere_iff.mp hz₀.1]
    rw [hId θ]; exact hMinLe.trans (mem_altParamSet_iff.mp hθ).1

/-- **Lemma 5 (`\label{lemma:performance_adaptive_test_with_standard_projection}`,
`guess.tex:706-713`)**: there exists $C > 0$ depending only on $\alpha \in (0, 1)$ and $\beta > 0$
such that `adaptiveStdProjTest n θHat α` is valid at level $\alpha$ and powerful at level $\beta$
against $\mathcal{P}(\epsilon)$ whenever $H_1(\epsilon(r), r) = \emptyset$ or $n \ge C \cdot
g(\epsilon(r), r)$ (and in particular for every curve strictly above $\epsilon_*(r) =
\inf\{\epsilon \ge 0 : n \ge C \cdot g(\epsilon, r)\}$). -/
theorem lemma_performance_adaptive_test_with_standard_projection
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < d → 0 < m → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)}, IsNonzeroPredictions θHat →
        (∀ {εCurve : (Fin m → ℝ≥0) → ℝ},
          (∀ r : Fin m → ℝ≥0, 0 ≤ εCurve r ∧
            (altParamSet θHat (εCurve r) r = ∅ ∨
              ENNReal.ofReal C * stdProjAdaptiveRate d θHat (εCurve r) r ≤ (n : ℝ≥0∞))) →
          IsPowerfulTest α β {nullSeqMeasure d n}
            (adaptiveAltMeasures n θHat εCurve) (adaptiveStdProjTest n θHat α) ∧
            IsSeparationCurve n α β θHat εCurve) ∧
        (∀ {εCurve : (Fin m → ℝ≥0) → ℝ},
          (∀ r : Fin m → ℝ≥0,
            sInf {ε : ℝ | 0 ≤ ε ∧
              ENNReal.ofReal C * stdProjAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} < εCurve r) →
          IsPowerfulTest α β {nullSeqMeasure d n}
            (adaptiveAltMeasures n θHat εCurve) (adaptiveStdProjTest n θHat α) ∧
            IsSeparationCurve n α β θHat εCurve) := by
  have hHalf0 : 0 < α / 2 := by linarith
  have hHalf1 : α / 2 < 1 := by linarith
  set C := 2 * quadPowerConst (α / 2) β
  have hQpos : 0 < quadPowerConst (α / 2) β := quadPowerConst_pos hHalf0 hβ
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun {d m n} hd hm hn {θHat} hNz ↦ ?_⟩
  have hSqrtK_pos : 0 < Real.sqrt (Module.finrank ℝ (predSpan θHat) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast one_le_finrank_predSpan hm hNz)
  have hSqrtD_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hBin₁ : IsBinaryTest (projTest n θHat (α / 2)) :=
    (isValidTest_iff.mp (projTest_isValidTest n θHat hHalf0 hHalf1)).1
  have hBin₂ : IsBinaryTest (orthProjTest n θHat (α / 2)) :=
    (isValidTest_iff.mp (orthProjTest_isValidTest n θHat hHalf0 hHalf1)).1
  have hCore : ∀ {εCurve : (Fin m → ℝ≥0) → ℝ},
      (∀ r : Fin m → ℝ≥0, (altParamSet θHat (εCurve r) r).Nonempty →
        ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ ε₀ ≤ εCurve r ∧
          ENNReal.ofReal C * stdProjAdaptiveRate d θHat ε₀ r ≤ (n : ℝ≥0∞)) →
      IsPowerfulTest α β {nullSeqMeasure d n}
        (adaptiveAltMeasures n θHat εCurve) (adaptiveStdProjTest n θHat α) ∧
        IsSeparationCurve n α β θHat εCurve := by
    intro εCurve hEx
    have hPow : IsPowerfulTest α β {nullSeqMeasure d n}
        (adaptiveAltMeasures n θHat εCurve) (adaptiveStdProjTest n θHat α) := by
      rw [isPowerfulTest_iff]
      refine ⟨adaptiveStdProjTest_isValidTest n θHat hα0 hα1, ?_⟩
      rw [adaptiveAltMeasures_def, adaptiveStdProjTest_def]
      refine worstCaseTypeIIError_bonferroni_le_of_pointwise hBin₁ hBin₂ hβ.le fun θ hθ ↦ ?_
      obtain ⟨r, hr⟩ := mem_adaptiveParamSet_iff.mp hθ
      obtain ⟨ε₀, hε₀, hε₀_le, hRate⟩ := hEx r ⟨θ, hr⟩
      have hθ₀ : θ ∈ altParamSet θHat ε₀ r :=
        mem_altParamSet_iff.mpr ⟨hε₀_le.trans (mem_altParamSet_iff.mp hr).1,
          (mem_altParamSet_iff.mp hr).2⟩
      have hNormBranch :
          ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε₀ ^ 2)) ≤
              (n : ℝ≥0∞) →
            worstCaseTypeIIError (gaussianSeqMeasure d n '' {θ}) (projTest n θHat (α / 2)) ≤ β ∨
              worstCaseTypeIIError (gaussianSeqMeasure d n '' {θ})
                (orthProjTest n θHat (α / 2)) ≤ β := by
        intro hChi
        obtain ⟨_, hMulD⟩ := ennreal_mul_div_le_natCast_imp hCpos hSqrtD_pos hChi
        have hHalfPos : 0 < ε₀ ^ 2 / 2 := by positivity
        have hDecomp : ε₀ ^ 2 ≤ ‖predProj θHat θ‖ ^ 2 + ‖predOrthProj θHat θ‖ ^ 2 := by
          rw [← norm_sq_eq_proj_add_orthProj θHat θ]
          exact sq_le_sq' (by linarith [norm_nonneg θ]) (mem_altParamSet_iff.mp hθ₀).1
        rcases le_total (ε₀ ^ 2 / 2) (‖predProj θHat θ‖ ^ 2) with hP | hP
        · left
          have hk_le : Module.finrank ℝ (predSpan θHat) ≤ d :=
            (Submodule.finrank_le (predSpan θHat)).trans (by simp)
          have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hk_le)) hQpos.le
          exact projTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hHalfPos
            (fun z hz ↦ by rcases hz with rfl; exact hP) (by dsimp only [C] at hMulD; linarith)
        · right
          have hO : ε₀ ^ 2 / 2 ≤ ‖predOrthProj θHat θ‖ ^ 2 := by linarith
          have hk_le : Module.finrank ℝ (predSpan θHat)ᗮ ≤ d :=
            (Submodule.finrank_le (predSpan θHat)ᗮ).trans (by simp)
          have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hk_le)) hQpos.le
          exact orthProjTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hHalfPos
            (fun z hz ↦ by rcases hz with rfl; exact hO) (by dsimp only [C] at hMulD; linarith)
      by_cases hCap : (sepSphere d ε₀ ∩ predBall θHat r).Nonempty
      · rw [stdProjAdaptiveRate_of_nonempty θHat ε₀ r hCap, stdProjAdaptiveCapRate_def] at hRate
        rcases mul_inf_le_iff_or hRate with hSpan | hChi
        · left
          obtain ⟨hq_pos, hMulK⟩ := ennreal_mul_div_le_natCast_imp hCpos hSqrtK_pos hSpan
          have hMin0 : 0 ≤ minProjNorm θHat ε₀ r := by
            rw [minProjNorm_def]
            exact le_csInf (Set.Nonempty.image _ hCap)
              (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
          have hMinLe := minProjNorm_le_norm_predProj_any hCap hθ₀
          refine projTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hq_pos
            (fun z hz ↦ by rcases hz with rfl; exact pow_le_pow_left₀ hMin0 hMinLe 2) ?_
          dsimp only [C] at hMulK
          nlinarith [Real.sqrt_nonneg (Module.finrank ℝ (predSpan θHat) : ℝ)]
        · exact hNormBranch hChi
      · rw [stdProjAdaptiveRate_of_not_nonempty θHat ε₀ r hCap] at hRate
        rcases mul_inf_le_iff_or hRate with hBall | hChi
        · left
          obtain ⟨hq_pos, hMulK⟩ := ennreal_mul_div_le_natCast_imp hCpos hSqrtK_pos hBall
          have hBNe : (predBall θHat r).Nonempty := ⟨θ, (mem_altParamSet_iff.mp hθ₀).2⟩
          have hCloseLe :=
            (closestBallPoint_variational θHat r hBNe).2.2.1 θ (mem_altParamSet_iff.mp hθ₀).2
          refine projTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hq_pos
            (fun z hz ↦ by rcases hz with rfl; exact pow_le_pow_left₀ (norm_nonneg _) hCloseLe 2) ?_
          dsimp only [C] at hMulK
          nlinarith [Real.sqrt_nonneg (Module.finrank ℝ (predSpan θHat) : ℝ)]
        · exact hNormBranch hChi
    exact ⟨hPow, isSeparationCurve_iff.mpr
      (minimaxTestingRisk_le_of_isPowerfulTest
        (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP) hPow)⟩
  refine ⟨fun {εCurve} hCurve ↦ hCore fun r hNe ↦ ?_, fun {εCurve} hStrict ↦ hCore fun r _ ↦ ?_⟩
  · rcases (hCurve r).2 with hEmpty | hRate
    · exact False.elim (hNe.ne_empty hEmpty)
    · exact ⟨εCurve r, (hCurve r).1, le_rfl, hRate⟩
  · obtain ⟨εBig, hεBig_pos, hεBig_le⟩ := exists_eps_mul_div_sqrt_d_le hCpos d hn
    have hS_ne : {ε : ℝ | 0 ≤ ε ∧
        ENNReal.ofReal C * stdProjAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty := by
      refine ⟨εBig, hεBig_pos.le, (mul_le_mul_of_nonneg_left ?_ zero_le).trans hεBig_le⟩
      by_cases hCap : (sepSphere d εBig ∩ predBall θHat r).Nonempty
      · rw [stdProjAdaptiveRate_of_nonempty θHat εBig r hCap, stdProjAdaptiveCapRate_def]
        exact inf_le_right
      · rw [stdProjAdaptiveRate_of_not_nonempty θHat εBig r hCap]; exact inf_le_right
    obtain ⟨ε₀, ⟨hε₀0, hε₀R⟩, hLt⟩ := exists_lt_of_csInf_lt hS_ne (hStrict r)
    exact ⟨ε₀, hε₀0, hLt.le, hε₀R⟩

/-! ### 3. Repaired Lemma 6, Theorem 5, and Orthogonal Rate Recovery -/

/-- Orthogonal-prediction reduction (`guess.tex:488-489,742`): when predictions are nonzero and
pairwise orthogonal with $0 < m < d$ and $S_\epsilon \cap B_r \neq \emptyset$, both
`minIntrinsicProjNormSqAlt` and `minIntrinsicProjNormSqSphere` equal $\gamma_*(\epsilon, r)^2$, and
`intrinsicAdaptiveRateAlt` equals `orthAdaptiveCapRate`. -/
theorem minIntrinsicProjNormSq_eq_of_orthogonal {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    (hm : 0 < m) (hmd : m < d) {ε : ℝ} {r : Fin m → ℝ≥0}
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    minIntrinsicProjNormSqAlt θHat ε r = minProjNorm θHat ε r ^ 2 ∧
      minIntrinsicProjNormSqSphere θHat ε r = minProjNorm θHat ε r ^ 2 ∧
      intrinsicAdaptiveRateAlt θHat ε r = orthAdaptiveCapRate θHat ε r := by
  obtain ⟨_, hIntDim, hProjEq⟩ := predIntrinsicDim_and_proj_eq_of_orthogonal hNz hOrth hm
  have hRank : Module.finrank ℝ (predSpan θHat) < d := by
    rwa [finrank_predSpan_eq_of_orthogonal hNz hOrth]
  obtain ⟨_, ⟨θStar, hθStarCap, hProjStar⟩, hNormEq, _, _⟩ := lemma_Astar hRank hNe
  have hMinNonneg : 0 ≤ minProjNorm θHat ε r := by rw [← hNormEq]; exact norm_nonneg _
  have hStarSq : intrinsicProjNormSq θHat θStar = minProjNorm θHat ε r ^ 2 := by
    rw [hProjEq θStar, hProjStar, hNormEq]
  have hθStarAlt : θStar ∈ altParamSet θHat ε r :=
    mem_altParamSet_iff.mpr ⟨(mem_sepSphere_iff.mp hθStarCap.1).ge, hθStarCap.2⟩
  have hAltEq : minIntrinsicProjNormSqAlt θHat ε r = minProjNorm θHat ε r ^ 2 := by
    rw [minIntrinsicProjNormSqAlt_def]; apply le_antisymm
    · rw [← hStarSq]
      exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; rw [hProjEq]; exact sq_nonneg _⟩
        ⟨θStar, hθStarAlt, rfl⟩
    · refine le_csInf (Set.Nonempty.image _ ⟨θStar, hθStarAlt⟩) ?_
      rintro _ ⟨θ, hθ, rfl⟩; rw [hProjEq θ]
      exact pow_le_pow_left₀ hMinNonneg (minProjNorm_le_norm_predProj hRank hNe hθ) 2
  have hSphEq : minIntrinsicProjNormSqSphere θHat ε r = minProjNorm θHat ε r ^ 2 := by
    rw [minIntrinsicProjNormSqSphere_def]; apply le_antisymm
    · rw [← hStarSq]
      exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; rw [hProjEq]; exact sq_nonneg _⟩
        ⟨θStar, hθStarCap, rfl⟩
    · refine le_csInf (Set.Nonempty.image _ hNe) ?_
      rintro _ ⟨θ, hθ, rfl⟩; rw [hProjEq θ]
      have hθA : θ ∈ altParamSet θHat ε r :=
        mem_altParamSet_iff.mpr ⟨(mem_sepSphere_iff.mp hθ.1).ge, hθ.2⟩
      exact pow_le_pow_left₀ hMinNonneg (minProjNorm_le_norm_predProj hRank hNe hθA) 2
  refine ⟨hAltEq, hSphEq, ?_⟩
  rw [intrinsicAdaptiveRateAlt_def, orthAdaptiveCapRate_def, hIntDim, hAltEq]

/-- **Repaired Lemma 6 (`\label{lemma:upperbound_adaptive_test_arbitrary_predictions}`,
`guess.tex:733-741`)**: replacing $\tilde{\gamma}_*^2(\epsilon, r)$ on $S_\epsilon \cap B_r \neq
\emptyset$ by $\tilde{\gamma}_{\mathrm{alt},*}^2(\epsilon, r) = \inf_{\theta \in H_1(\epsilon, r)}
\|\Pi^{\mathrm{Int}}_{\hat{U}} \theta\|_2^2$, there exists $C > 0$ depending only on $\alpha \in
(0, 1)$ and $\beta > 0$ such that `adaptiveIntrinsicProjTest n θHat α` is valid at level $\alpha$
and powerful at level $\beta$ against $\mathcal{P}(\epsilon)$ whenever $H_1(\epsilon(r), r) =
\emptyset$ or $n \ge C \cdot g(\epsilon(r), r)$ (and in particular for every curve strictly above
$\epsilon_*(r) = \inf\{\epsilon \ge 0 : n \ge C \cdot g(\epsilon, r)\}$). -/
theorem lemma_upperbound_adaptive_test_arbitrary_predictions
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < d → 0 < m → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)}, IsNonzeroPredictions θHat →
        (∀ {εCurve : (Fin m → ℝ≥0) → ℝ},
          (∀ r : Fin m → ℝ≥0, 0 ≤ εCurve r ∧
            (altParamSet θHat (εCurve r) r = ∅ ∨
              ENNReal.ofReal C * intrinsicAdaptiveRate d θHat (εCurve r) r ≤ (n : ℝ≥0∞))) →
          IsPowerfulTest α β {nullSeqMeasure d n}
            (adaptiveAltMeasures n θHat εCurve) (adaptiveIntrinsicProjTest n θHat α) ∧
            IsSeparationCurve n α β θHat εCurve) ∧
        (∀ {εCurve : (Fin m → ℝ≥0) → ℝ},
          (∀ r : Fin m → ℝ≥0,
            sInf {ε : ℝ | 0 ≤ ε ∧
              ENNReal.ofReal C * intrinsicAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} < εCurve r) →
          IsPowerfulTest α β {nullSeqMeasure d n}
            (adaptiveAltMeasures n θHat εCurve) (adaptiveIntrinsicProjTest n θHat α) ∧
            IsSeparationCurve n α β θHat εCurve) := by
  have hHalf0 : 0 < α / 2 := by linarith
  have hHalf1 : α / 2 < 1 := by linarith
  set C := quadPowerConst (α / 2) β
  have hCpos : 0 < C := quadPowerConst_pos hHalf0 hβ
  refine ⟨C, hCpos, fun {d m n} hd hm hn {θHat} hNz ↦ ?_⟩
  have hSqrtInt_pos : 0 < Real.sqrt (predIntrinsicDim θHat) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_opNorm_and_predIntrinsicDim hm hNz).2)
  have hSqrtD_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hBin₁ : IsBinaryTest (intrinsicProjTest n θHat (α / 2)) :=
    (isValidTest_iff.mp (intrinsicProjTest_isValidTest n θHat hHalf0 hHalf1)).1
  have hBin₂ : IsBinaryTest (chiSqTest d n (α / 2)) :=
    (isValidTest_iff.mp (chiSqTest_isValidTest d n hHalf0 hHalf1)).1
  have hCore : ∀ {εCurve : (Fin m → ℝ≥0) → ℝ},
      (∀ r : Fin m → ℝ≥0, (altParamSet θHat (εCurve r) r).Nonempty →
        ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ ε₀ ≤ εCurve r ∧
          ENNReal.ofReal C * intrinsicAdaptiveRate d θHat ε₀ r ≤ (n : ℝ≥0∞)) →
      IsPowerfulTest α β {nullSeqMeasure d n}
        (adaptiveAltMeasures n θHat εCurve) (adaptiveIntrinsicProjTest n θHat α) ∧
        IsSeparationCurve n α β θHat εCurve := by
    intro εCurve hEx
    have hPow : IsPowerfulTest α β {nullSeqMeasure d n}
        (adaptiveAltMeasures n θHat εCurve) (adaptiveIntrinsicProjTest n θHat α) := by
      rw [isPowerfulTest_iff]
      refine ⟨adaptiveIntrinsicProjTest_isValidTest n θHat hα0 hα1, ?_⟩
      rw [adaptiveAltMeasures_def, adaptiveIntrinsicProjTest_def]
      refine worstCaseTypeIIError_bonferroni_le_of_pointwise hBin₁ hBin₂ hβ.le fun θ hθ ↦ ?_
      obtain ⟨r, hr⟩ := mem_adaptiveParamSet_iff.mp hθ
      obtain ⟨ε₀, hε₀, hε₀_le, hRate⟩ := hEx r ⟨θ, hr⟩
      have hθ₀ : θ ∈ altParamSet θHat ε₀ r :=
        mem_altParamSet_iff.mpr ⟨hε₀_le.trans (mem_altParamSet_iff.mp hr).1,
          (mem_altParamSet_iff.mp hr).2⟩
      have hEqAlt : intrinsicAdaptiveRate d θHat ε₀ r = intrinsicAdaptiveRateAlt θHat ε₀ r := by
        by_cases hCap : (sepSphere d ε₀ ∩ predBall θHat r).Nonempty
        · exact intrinsicAdaptiveRate_of_nonempty θHat ε₀ r hCap
        · rw [intrinsicAdaptiveRate_of_not_nonempty θHat ε₀ r hCap, intrinsicAdaptiveRateAlt_def,
            minIntrinsicProjNormSqAlt_def, minIntrinsicProjNormSqBall_def,
            (altParamSet_eq_predBall_of_disjoint ⟨θ, hθ₀⟩ hCap).2.1]
      rw [hEqAlt, intrinsicAdaptiveRateAlt_def] at hRate
      rcases mul_inf_le_iff_or hRate with hInt | hChi
      · left
        obtain ⟨hq_pos, hMulI⟩ := ennreal_mul_div_le_natCast_imp hCpos hSqrtInt_pos hInt
        have hq_le : minIntrinsicProjNormSqAlt θHat ε₀ r ≤ intrinsicProjNormSq θHat θ := by
          rw [minIntrinsicProjNormSqAlt_def]
          exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; rw [intrinsicProjNormSq_def]; positivity⟩
            ⟨θ, hθ₀, rfl⟩
        exact intrinsicProjTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hq_pos
          (fun z hz ↦ by rcases hz with rfl; exact hq_le) hMulI
      · right
        obtain ⟨hεSq_pos, hMulD⟩ := ennreal_mul_div_le_natCast_imp hCpos hSqrtD_pos hChi
        have hε_pos : 0 < ε₀ := lt_of_le_of_ne hε₀ (fun h0 ↦ by simp [← h0] at hεSq_pos)
        exact chiSqTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hε_pos
          (fun z hz ↦ by rcases hz with rfl; exact (mem_altParamSet_iff.mp hθ₀).1) hMulD
    exact ⟨hPow, isSeparationCurve_iff.mpr
      (minimaxTestingRisk_le_of_isPowerfulTest
        (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP) hPow)⟩
  refine ⟨fun {εCurve} hCurve ↦ hCore fun r hNe ↦ ?_, fun {εCurve} hStrict ↦ hCore fun r _ ↦ ?_⟩
  · rcases (hCurve r).2 with hEmpty | hRate
    · exact False.elim (hNe.ne_empty hEmpty)
    · exact ⟨εCurve r, (hCurve r).1, le_rfl, hRate⟩
  · obtain ⟨εBig, hεBig_pos, hεBig_le⟩ := exists_eps_mul_div_sqrt_d_le hCpos d hn
    have hS_ne : {ε : ℝ | 0 ≤ ε ∧
        ENNReal.ofReal C * intrinsicAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty := by
      refine ⟨εBig, hεBig_pos.le, (mul_le_mul_of_nonneg_left ?_ zero_le).trans hεBig_le⟩
      by_cases hCap : (sepSphere d εBig ∩ predBall θHat r).Nonempty
      · rw [intrinsicAdaptiveRate_of_nonempty θHat εBig r hCap, intrinsicAdaptiveRateAlt_def]
        exact inf_le_right
      · rw [intrinsicAdaptiveRate_of_not_nonempty θHat εBig r hCap]; exact inf_le_right
    obtain ⟨ε₀, ⟨hε₀0, hε₀R⟩, hLt⟩ := exists_lt_of_csInf_lt hS_ne (hStrict r)
    exact ⟨ε₀, hε₀0, hLt.le, hε₀R⟩

/-- **Repaired Theorem 5 (`\label{thm:upperbound_adaptive_test_arbitrary_predictions}`,
`guess.tex:473-481`)**: spherical-cap adaptive upper bound for arbitrary nonzero predictions using
`intrinsicAdaptiveRateAlt`. Whenever at every $r \in \mathbb{R}_+^m$ with $H_1(\epsilon(r), r) \neq
\emptyset$, the spherical-cap rate set $\{\epsilon \ge 0 : S_\epsilon \cap B_r \neq \emptyset
\text{ and } n \ge C \cdot g_{\mathrm{alt}}(\epsilon, r)\}$ is nonempty and strictly below
$\epsilon(r)$, `adaptiveIntrinsicProjTest n θHat α` is valid and powerful (`IsSeparationCurve`). -/
theorem thm_upperbound_adaptive_test_arbitrary_predictions
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < d → 0 < m → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)}, IsNonzeroPredictions θHat →
      ∀ {εCurve : (Fin m → ℝ≥0) → ℝ},
        (∀ r : Fin m → ℝ≥0, (altParamSet θHat (εCurve r) r).Nonempty →
          {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
              ENNReal.ofReal C * intrinsicAdaptiveRateAlt θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty ∧
            sInf {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
              ENNReal.ofReal C * intrinsicAdaptiveRateAlt θHat ε r ≤ (n : ℝ≥0∞)} < εCurve r) →
        IsPowerfulTest α β {nullSeqMeasure d n}
          (adaptiveAltMeasures n θHat εCurve) (adaptiveIntrinsicProjTest n θHat α) ∧
          IsSeparationCurve n α β θHat εCurve := by
  classical
  obtain ⟨C, hCpos, hLem⟩ := lemma_upperbound_adaptive_test_arbitrary_predictions hα0 hα1 hβ
  refine ⟨C, hCpos, fun {d m n} hd hm hn {θHat} hNz {εCurve} hCapCurve ↦ ?_⟩
  let εEff : (Fin m → ℝ≥0) → ℝ := fun r ↦
    if (altParamSet θHat (εCurve r) r).Nonempty then εCurve r else
      sInf {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C * intrinsicAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} + 1
  have hStrictEff : ∀ r : Fin m → ℝ≥0,
      sInf {ε : ℝ | 0 ≤ ε ∧
        ENNReal.ofReal C * intrinsicAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} < εEff r := by
    intro r; dsimp only [εEff]; split_ifs with hNe
    · obtain ⟨hCapNe, hLt⟩ := hCapCurve r hNe
      obtain ⟨ε₀, ⟨hε₀0, hCap₀, hRate₀⟩, hε₀Lt⟩ := exists_lt_of_csInf_lt hCapNe hLt
      have hMemFull : ε₀ ∈ {ε : ℝ | 0 ≤ ε ∧
          ENNReal.ofReal C * intrinsicAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} :=
        ⟨hε₀0, by rwa [intrinsicAdaptiveRate_of_nonempty θHat ε₀ r hCap₀]⟩
      exact lt_of_le_of_lt (csInf_le ⟨0, fun _ h ↦ h.1⟩ hMemFull) hε₀Lt
    · linarith
  obtain ⟨hPowEff, _⟩ := (hLem hd hm hn hNz).2 hStrictEff
  rw [isPowerfulTest_iff] at hPowEff
  have hPow : IsPowerfulTest α β {nullSeqMeasure d n}
      (adaptiveAltMeasures n θHat εCurve) (adaptiveIntrinsicProjTest n θHat α) := by
    rw [isPowerfulTest_iff]; refine ⟨hPowEff.1, ?_⟩
    by_cases hAltNe : (adaptiveAltMeasures n θHat εCurve).Nonempty
    · rw [worstCaseTypeIIError_def]; refine csSup_le (Set.Nonempty.image _ hAltNe) ?_
      rintro _ ⟨P, hP, rfl⟩
      have hPEff : P ∈ adaptiveAltMeasures n θHat εEff := by
        rw [adaptiveAltMeasures_def] at hP ⊢; rcases hP with ⟨θ, hθ, rfl⟩
        obtain ⟨r, hr⟩ := mem_adaptiveParamSet_iff.mp hθ
        have hNe : (altParamSet θHat (εCurve r) r).Nonempty := ⟨θ, hr⟩
        exact ⟨θ, mem_adaptiveParamSet_iff.mpr ⟨r, by simpa [εEff, hNe] using hr⟩, rfl⟩
      have hBdd : BddAbove ((fun Q : Measure _ ↦
          Q.real {x | adaptiveIntrinsicProjTest n θHat α x = 0}) ''
            adaptiveAltMeasures n θHat εEff) :=
        ⟨1, by rintro _ ⟨Q, hQ, rfl⟩; have := isProbabilityMeasure_of_mem_adaptiveAltMeasures hQ
               exact measureReal_le_one⟩
      rw [worstCaseTypeIIError_def] at hPowEff
      exact (le_csSup hBdd ⟨P, hPEff, rfl⟩).trans hPowEff.2
    · rw [Set.not_nonempty_iff_eq_empty.mp hAltNe, worstCaseTypeIIError_empty]; exact hβ.le
  exact ⟨hPow, isSeparationCurve_iff.mpr
    (minimaxTestingRisk_le_of_isPowerfulTest
      (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP) hPow)⟩

/-! ### 4. Infeasible-Regime Counterexample for Un-guarded Lemma 7 -/

/-- **Infeasible-Regime Counterexample (`guess.tex:758-760,1363-1365`)**: for any $\alpha \in
(0, 1)$, $\beta > 0$, $C > 0$, and $C' > 0$, on $d = 2, m = 1$ with $\hat{\theta}_1 = 2 e_1$,
$r_* = (1)$, and constant curve $\tilde{\epsilon} \equiv \min(1/2, C/2)$, Property 2
(`HasIntrinsicSameSeparation`) holds, $H_1(\tilde{\epsilon}(r_*), r_*)$ and
`looseIntrinsicLowerSet n C' θHat r_*` are nonempty, and $\tilde{\epsilon}(r_*) < C \cdot
\tilde{\epsilon}_*(r_*)$, yet for sufficiently large $n$, `chiSqTest 2 n α` IS valid and powerful
(`IsSeparationCurve`), because $\tilde{\gamma}(\tilde{\epsilon}(r_*), r_*)
\sqrt{m / \mathrm{Int}\,\Sigma^2} > \tilde{\epsilon}(r_*)$. -/
theorem exists_arb_adaptive_lb_infeasible_counterexample
    {α β C C' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hC : 0 < C) (hC' : 0 < C') :
    ∃ (n : ℕ) (θHat : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (εTilde : (Fin 1 → ℝ≥0) → ℝ) (rStar : Fin 1 → ℝ≥0),
      0 < n ∧ IsNonzeroPredictions θHat ∧
      2 * Module.finrank ℝ (predSpan θHat) ≤ 2 ∧
      HasIntrinsicSameSeparation θHat εTilde ∧
      (altParamSet θHat (εTilde rStar) rStar).Nonempty ∧
      (looseIntrinsicLowerSet n C' θHat rStar).Nonempty ∧
      εTilde rStar < C * sInf (looseIntrinsicLowerSet n C' θHat rStar) ∧
      εTilde rStar <
        looseIntrinsicGamma θHat (εTilde rStar) rStar *
          Real.sqrt ((1 : ℝ) / predIntrinsicDim θHat) ∧
      IsPowerfulTest α β {nullSeqMeasure 2 n}
        (adaptiveAltMeasures n θHat εTilde) (chiSqTest 2 n α) ∧
      IsSeparationCurve n α β θHat εTilde := by
  set ε₀ : ℝ := min (1 / 2) (C / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀_le_C2 : ε₀ ≤ C / 2 := min_le_right _ _
  set B : ℝ := max (quadPowerConst α β * Real.sqrt 2 / ε₀ ^ 2) (C' * Real.sqrt 2)
  obtain ⟨n, hn_pos, hBn⟩ : ∃ n : ℕ, 0 < n ∧ B ≤ (n : ℝ) :=
    ⟨max 1 (Nat.ceil B), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right 1 _))⟩
  let θHat : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (2 : ℝ) • stdBasisVec 0
  let εTilde : (Fin 1 → ℝ≥0) → ℝ := fun _ ↦ ε₀
  let rStar : Fin 1 → ℝ≥0 := fun _ ↦ 1
  have hNormθHat : ∀ i : Fin 1, ‖θHat i‖ = 2 := fun _ ↦ by
    dsimp [θHat]; rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec]; norm_num
  have hNz : IsNonzeroPredictions θHat := isNonzeroPredictions_iff.mpr fun i ↦ by
    intro h0; have h2 := hNormθHat i; rw [h0, norm_zero] at h2; norm_num at h2
  have hOrth : AreOrthogonalPredictions θHat :=
    areOrthogonalPredictions_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hRank : 2 * Module.finrank ℝ (predSpan θHat) ≤ 2 := by
    rw [finrank_predSpan_eq_of_orthogonal hNz hOrth]
  obtain ⟨hU1, hInt1, _⟩ := predIntrinsicDim_and_proj_eq_of_orthogonal hNz hOrth zero_lt_one
  have hSame : HasIntrinsicSameSeparation θHat εTilde :=
    hasIntrinsicSameSeparation_iff.mpr fun _ _ _ hEq _ ↦ hEq
  have hAltNe : (altParamSet θHat (εTilde rStar) rStar).Nonempty := by
    refine ⟨stdBasisVec 0, mem_altParamSet_iff.mpr ⟨?_, mem_predBall_iff.mpr fun i ↦ ?_⟩⟩
    · rw [norm_stdBasisVec]; dsimp [εTilde]; linarith
    · have hSub : stdBasisVec (d := 2) 0 - θHat i = (-1 : ℝ) • stdBasisVec 0 := by
        ext l; simp [θHat]; ring
      rw [hSub, norm_smul, Real.norm_eq_abs, norm_stdBasisVec]; dsimp [rStar]; norm_num
  have hGammaFormula : ∀ ε : ℝ, 0 ≤ ε →
      looseIntrinsicGamma θHat ε rStar = (ε ^ 2 + 3) / 4 := fun ε _ ↦ by
    have hA0 : coordLowerBound θHat ε rStar 0 = (ε ^ 2 + 3) / 4 := by
      rw [coordLowerBound_def, predNorm_apply, hNormθHat 0]; dsimp [rStar]; ring
    have hNormA : ‖coordLowerVec θHat ε rStar‖ = (ε ^ 2 + 3) / 4 := by
      have hSq : ‖coordLowerVec θHat ε rStar‖ ^ 2 = ((ε ^ 2 + 3) / 4) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, coordLowerVec_apply, hA0,
          Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hSq
    rw [looseIntrinsicGamma_def, hNormA, hU1, div_one]
  have hOneMem : (1 : ℝ) ∈ looseIntrinsicLowerSet n C' θHat rStar := by
    refine mem_looseIntrinsicLowerSet_iff.mpr ⟨zero_le_one, ?_, ?_⟩
    · have hCapLe : looseIntrinsicCapRate θHat 1 rStar ≤ ENNReal.ofReal (Real.sqrt 2) := by
        rw [looseIntrinsicCapRate_def]; refine inf_le_of_right_le ?_
        norm_num
      calc
        ENNReal.ofReal C' * looseIntrinsicCapRate θHat 1 rStar
          ≤ ENNReal.ofReal C' * ENNReal.ofReal (Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left hCapLe zero_le
        _ = ENNReal.ofReal (C' * Real.sqrt 2) := (ENNReal.ofReal_mul hC'.le).symm
        _ ≤ (n : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans hBn)
    · rw [hGammaFormula 1 zero_le_one, hInt1]; norm_num
  have hInfGe1 : 1 ≤ sInf (looseIntrinsicLowerSet n C' θHat rStar) := by
    refine le_csInf ⟨1, hOneMem⟩ fun ε hε ↦ ?_
    obtain ⟨hε0, _, hFeas⟩ := mem_looseIntrinsicLowerSet_iff.mp hε
    rw [hGammaFormula ε hε0, hInt1] at hFeas
    simp only [Nat.cast_one, div_self one_ne_zero, Real.sqrt_one, mul_one] at hFeas
    by_contra hLt; push Not at hLt
    nlinarith
  have hStrictLt : εTilde rStar < C * sInf (looseIntrinsicLowerSet n C' θHat rStar) := by
    dsimp [εTilde]; nlinarith
  have hInfeas : εTilde rStar <
      looseIntrinsicGamma θHat (εTilde rStar) rStar *
        Real.sqrt ((1 : ℝ) / predIntrinsicDim θHat) := by
    dsimp [εTilde]
    rw [hGammaFormula ε₀ hε₀_pos.le, hInt1]
    simp only [Nat.cast_one, div_self one_ne_zero, Real.sqrt_one, mul_one]
    nlinarith
  have hPow : IsPowerfulTest α β {nullSeqMeasure 2 n}
      (adaptiveAltMeasures n θHat εTilde) (chiSqTest 2 n α) := by
    rw [isPowerfulTest_iff, adaptiveAltMeasures_def]
    refine ⟨chiSqTest_isValidTest 2 n hα0 hα1,
      chiSqTest_worstCaseTypeIIError_le hα0 hα1 hβ hε₀_pos (fun θ hθ ↦ ?_) ?_⟩
    · obtain ⟨r, hr⟩ := mem_adaptiveParamSet_iff.mp hθ
      exact (mem_altParamSet_iff.mp hr).1
    · have h1 : quadPowerConst α β * Real.sqrt 2 / ε₀ ^ 2 ≤ (n : ℝ) := (le_max_left _ _).trans hBn
      have hMul := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε₀)
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hε₀_pos).ne'] at hMul
  exact ⟨n, θHat, εTilde, rStar, hn_pos, hNz, hRank, hSame, hAltNe, ⟨1, hOneMem⟩, hStrictLt,
    hInfeas, hPow, isSeparationCurve_iff.mpr
      (minimaxTestingRisk_le_of_isPowerfulTest
        (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP) hPow)⟩

end Papers.arxiv_2608_10155
