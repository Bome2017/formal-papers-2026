module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04994.GaussWienerSpace

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Linearized Kalman–Bucy Filter, Projection Orthogonality, and LQG Cost Identity

This module establishes the continuous-time stochastic LQG and Kalman–Bucy filtering bridge
for partially observable stochastic optimal feedforward-feedback control in Lean with standard
axioms:

1. **Linearized State-Observation-Filter System**:
   Global strong $L^2$ existence and pathwise uniqueness for the coupled linearized
   state-estimator system under linear feedback $\delta u_t = L(t)\,\delta\hat{x}_t$.
2. **Projection Orthogonality and Error Covariance**:
   Zero-mean propagation, Kalman–Bucy error covariance $\mathrm{Cov}(\delta\hat{x}_t - \delta x_t)
   = P(t)$, projection orthogonality $\mathbb{E}[(\delta\hat{x}_t - \delta x_t)\,
   \delta\hat{x}_t^\top] = 0$, and estimator/state covariances $\Sigma_L(t)$ and
   $\Sigma_L(t) + P(t)$.
3. **Exact LQG Cost Identity**:
   Proof of `lqgExpectedCost P cost T δx (fun t ω ↦ L t *ᵥ δxhat t ω) = deltaJ cost T L P Sgm_L`
   ($\Delta J(u^{\mathrm{ol}}, L) = \mathbb{J}^{\mathrm{lq}}(L\,\delta\hat{x})$).

## Main declarations

- `Papers.«arxiv-2603.04994».IsLinearizedStateObsSol`,
  `Papers.«arxiv-2603.04994».IsRepairedKalmanBucyFilter`,
  `Papers.«arxiv-2603.04994».exists_repairedKalmanBucyClosedLoop`,
  `Papers.«arxiv-2603.04994».repairedKalmanBucy_moments_and_orthogonality`,
  `Papers.«arxiv-2603.04994».lqgExpectedCost_eq_deltaJ`.

## Source correspondence

- `arXiv:2603.04994v1`, Methods, proof of `\label{th:main}`: Remark `\label{re:lien_KF}`
  (Kalman–Bucy error covariance and projection theorem), linearized LQG state-observation system,
  and the identity $\Delta J(u^{\mathrm{ol}}, L) = \mathbb{J}^{\mathrm{lq}}(L\,\delta\hat{x})$.

## Formalization notes

See `Papers.«arxiv-2603.04994».InnovationCounterexample` for the concrete refutation of the
innovation typo $d\delta y_t - C(t)\,\delta x_t\,dt$ in `\label{eq:KB}` (repaired here as
$d\delta y_t - C(t)\,\delta\hat{x}_t\,dt$, matching `\label{eq:LKF}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal ENNReal Topology InnerProductSpace

section RepairedKalmanBucy

private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private def matrixEntryCLM {α β : Type*} (i : α) (j : β) :
    Matrix α β ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply j).comp (continuous_apply i) }

private lemma matrix_intervalIntegral_apply {α β : Type*} [Fintype α] [Fintype β]
    {F : ℝ → Matrix α β ℝ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) (i : α) (j : β) :
    (∫ s in a..b, F s) i j = ∫ s in a..b, F s i j :=
  ((matrixEntryCLM i j).intervalIntegral_comp_comm hF).symm

private lemma norm_matrix_mul_le_kb {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖A * B‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i k
  rw [Matrix.mul_apply, Real.norm_eq_abs]
  calc |∑ j : n, A i j * B j k|
      ≤ ∑ j : n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma continuous_matrix_mul_kb {m n p : Type*} [Fintype n] :
    Continuous (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) :=
  continuous_matrix fun i k ↦ by
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact Continuous.mul
      (f := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 i j)
      (g := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.2 j k)
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd))

private lemma continuous_matrix_transpose_kb {m n : Type*} :
    Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
  continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma continuousOn_matrix_inv_kb {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {s : Set ℝ} (hM : ContinuousOn M s)
    (hdet : ∀ t ∈ s, IsUnit (M t).det) :
    ContinuousOn (fun t ↦ (M t)⁻¹) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hM ⊢
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  exact hM.continuousAt.matrix_inv (isUnit_iff_ne_zero.mp (hdet x.1 x.2))

private lemma integrableOn_mul_continuousOn_kb {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ((Integrable.norm hk).mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_matrix_mul_continuousOn_kb {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {A : ℝ → Matrix m n ℝ} {P : ℝ → Matrix n p ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T)) :
    IntegrableOn (fun s ↦ A s * P s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (continuous_matrix_mul_kb.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (hP.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
    (by positivity : 0 ≤ (Fintype.card n : ℝ) * ‖A s‖)
  exact (norm_matrix_mul_le_kb _ _).trans (by linarith)

private lemma integrableOn_continuousOn_mul_matrix_kb {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {P : ℝ → Matrix m n ℝ} {A : ℝ → Matrix n p ℝ} {T : ℝ}
    (hP : ContinuousOn P (Icc 0 T)) (hA : IntegrableOn A (Icc 0 T)) :
    IntegrableOn (fun s ↦ P s * A s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (continuous_matrix_mul_kb.comp_aestronglyMeasurable
      ((hP.aestronglyMeasurable measurableSet_Icc).prodMk hA.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
      (Nat.cast_nonneg (Fintype.card n))) (norm_nonneg (A s))
  exact (norm_matrix_mul_le_kb _ _).trans (by linarith)

private lemma integrableOn_transpose_kb {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {s : Set ℝ} (hA : IntegrableOn A s) :
    IntegrableOn (fun t ↦ (A t)ᵀ) s :=
  (Integrable.norm hA).mono'
    (continuous_matrix_transpose_kb.comp_aestronglyMeasurable hA.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by rw [Matrix.norm_transpose])

private lemma integrableOn_of_memGainL2 {n m : ℕ} {T : ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L) :
    IntegrableOn L (Icc 0 T) := by
  have hentry (i : Fin m) (j : Fin n) : IntegrableOn (fun t ↦ L t i j) (Icc 0 T) := by
    simpa only [IntegrableOn, ← horizonMeasure_def] using (hL i j).integrable one_le_two
  have hsum : L = fun t ↦ ∑ i : Fin m, ∑ j : Fin n, Matrix.single i j (L t i j) := by
    ext t r c
    simp only [Matrix.sum_apply, Matrix.single]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro r' _ hne
      rw [Finset.sum_eq_zero]
      intro c' _; simp [hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  let e : ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap
  exact e.integrable_comp (hentry i j)

private lemma sylvester_zero_of_integral {ι : Type*} [Fintype ι] {T : ℝ}
    {A₁ A₂ M : ℝ → Matrix ι ι ℝ}
    (hA₁ : IntegrableOn A₁ (Icc 0 T)) (hA₂ : IntegrableOn A₂ (Icc 0 T))
    (hM_cont : ContinuousOn M (Icc 0 T))
    (hM_eq : ∀ t ∈ Icc 0 T, M t = ∫ s in (0 : ℝ)..t, (A₁ s * M s + M s * (A₂ s)ᵀ)) :
    ∀ t ∈ Icc 0 T, M t = 0 := by
  let k : ℝ → ℝ := fun s ↦ (Fintype.card ι : ℝ) * (‖A₁ s‖ + ‖A₂ s‖)
  have hk_int : IntegrableOn k (Icc 0 T) :=
    ((Integrable.norm hA₁).add (Integrable.norm hA₂)).const_mul _
  let u : ℝ → ℝ := fun t ↦ ‖M t‖
  have hu_cont : ContinuousOn u (Icc 0 T) := continuous_norm.comp_continuousOn hM_cont
  have hu_ineq : ∀ t ∈ Icc 0 T, u t ≤ 0 + ∫ s in (0 : ℝ)..t, k s * u s := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hRHS_int : IntegrableOn (fun s ↦ A₁ s * M s + M s * (A₂ s)ᵀ) (Icc 0 t) :=
      (integrableOn_matrix_mul_continuousOn_kb (hA₁.mono_set hsub) (hM_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hM_cont.mono hsub)
          (integrableOn_transpose_kb (hA₂.mono_set hsub)))
    rw [zero_add]
    calc ‖M t‖ = ‖∫ s in (0 : ℝ)..t, (A₁ s * M s + M s * (A₂ s)ᵀ)‖ := by rw [← hM_eq t ht]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖A₁ s * M s + M s * (A₂ s)ᵀ‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, k s * u s := by
          refine intervalIntegral.integral_mono_on ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (Integrable.norm hRHS_int))
            ?_ (fun s _ ↦ ?_)
          · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (integrableOn_mul_continuousOn_kb (hk_int.mono_set hsub) (hu_cont.mono hsub))
          · calc ‖A₁ s * M s + M s * (A₂ s)ᵀ‖
                ≤ ‖A₁ s * M s‖ + ‖M s * (A₂ s)ᵀ‖ := norm_add_le _ _
              _ ≤ (Fintype.card ι : ℝ) * ‖A₁ s‖ * ‖M s‖ +
                  (Fintype.card ι : ℝ) * ‖M s‖ * ‖(A₂ s)ᵀ‖ :=
                  add_le_add (norm_matrix_mul_le_kb _ _) (norm_matrix_mul_le_kb _ _)
              _ = k s * u s := by rw [Matrix.norm_transpose]; dsimp only [k, u]; ring
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
    (.of_forall fun s ↦ by dsimp only [k]; positivity) hu_ineq
  intro t ht
  have hle0 : ‖M t‖ ≤ 0 := by simpa only [zero_mul] using hgron t ht
  exact norm_le_zero_iff.mp hle0

private lemma vecCrossMoment_add_left {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → EuclideanSpace ℝ n'} {Z : Ω → EuclideanSpace ℝ m'}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hZ : MemLp Z 2 P) :
    vecCrossMoment P (X₁ + X₂) Z = vecCrossMoment P X₁ Z + vecCrossMoment P X₂ Z := by
  have h1 := memLp_two_euclidean_iff.mp hX₁
  have h2 := memLp_two_euclidean_iff.mp hX₂
  have hz := memLp_two_euclidean_iff.mp hZ
  ext i k
  simp only [vecCrossMoment_apply, Pi.add_apply, PiLp.add_apply, add_mul, Matrix.add_apply]
  exact integral_add ((h1 i).integrable_mul (hz k)) ((h2 i).integrable_mul (hz k))

private lemma vecCrossMoment_add_right {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n'} {Z₁ Z₂ : Ω → EuclideanSpace ℝ m'}
    (hX : MemLp X 2 P) (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P) :
    vecCrossMoment P X (Z₁ + Z₂) = vecCrossMoment P X Z₁ + vecCrossMoment P X Z₂ := by
  rw [← vecCrossMoment_transpose, vecCrossMoment_add_left hZ₁ hZ₂ hX, transpose_add,
    vecCrossMoment_transpose, vecCrossMoment_transpose]

private lemma vecCrossMoment_neg_left {Ω n' m' : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ n') (Z : Ω → EuclideanSpace ℝ m') :
    vecCrossMoment P (-X) Z = -vecCrossMoment P X Z := by
  ext i k
  simp only [vecCrossMoment_apply, Pi.neg_apply, PiLp.neg_apply, neg_mul, integral_neg,
    Matrix.neg_apply]

private lemma vecCrossMoment_neg_right {Ω n' m' : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ n') (Z : Ω → EuclideanSpace ℝ m') :
    vecCrossMoment P X (-Z) = -vecCrossMoment P X Z := by
  ext i k
  simp only [vecCrossMoment_apply, Pi.neg_apply, PiLp.neg_apply, mul_neg, integral_neg,
    Matrix.neg_apply]

private lemma vecCrossMoment_sub_left {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → EuclideanSpace ℝ n'} {Z : Ω → EuclideanSpace ℝ m'}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hZ : MemLp Z 2 P) :
    vecCrossMoment P (X₁ - X₂) Z = vecCrossMoment P X₁ Z - vecCrossMoment P X₂ Z := by
  rw [sub_eq_add_neg, vecCrossMoment_add_left hX₁ hX₂.neg hZ, vecCrossMoment_neg_left,
    sub_eq_add_neg]

private lemma vecCrossMoment_sub_right {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n'} {Z₁ Z₂ : Ω → EuclideanSpace ℝ m'}
    (hX : MemLp X 2 P) (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P) :
    vecCrossMoment P X (Z₁ - Z₂) = vecCrossMoment P X Z₁ - vecCrossMoment P X Z₂ := by
  rw [sub_eq_add_neg, vecCrossMoment_add_right hX hZ₁ hZ₂.neg, vecCrossMoment_neg_right,
    sub_eq_add_neg]

private lemma vecCov_eq_vecCrossMoment_of_vecMean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {x : Ω → Fin n → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hmean : vecMean P x = 0) :
    vecCov P x = vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (x ω))
      (fun ω ↦ WithLp.toLp 2 (x ω)) := by
  rw [vecCrossMoment_eq_vecSecondMoment, vecSecondMoment_eq_secondMomentMatrix hx, hmean]
  ext i j; simp [secondMomentMatrix_apply]


/-- Channel-indexed state diffusion vector for $G(t)\,dw_t$ on `Fin k ⊕ Fin p`. -/
def linStateNoiseCol {Ω : Type*} {n k p : ℕ} (G : ℝ → Matrix (Fin n) (Fin k) ℝ) :
    (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)
  | Sum.inl j, t => fun _ ↦ WithLp.toLp 2 fun i ↦ G (t : ℝ) i j
  | Sum.inr _, _ => 0

@[simp, grind =]
theorem linStateNoiseCol_inl {Ω : Type*} {n k p : ℕ} (G : ℝ → Matrix (Fin n) (Fin k) ℝ)
    (j : Fin k) (t : ℝ≥0) :
    linStateNoiseCol (Ω := Ω) (p := p) G (Sum.inl j) t =
      fun _ ↦ WithLp.toLp 2 fun i ↦ G (t : ℝ) i j := rfl

@[simp, grind =]
theorem linStateNoiseCol_inr {Ω : Type*} {n k p : ℕ} (G : ℝ → Matrix (Fin n) (Fin k) ℝ)
    (l : Fin p) (t : ℝ≥0) :
    linStateNoiseCol (Ω := Ω) G (Sum.inr l) t = 0 := rfl

/-- Channel-indexed observation diffusion vector for $H(t)\,dv_t$ on `Fin k ⊕ Fin p`. -/
def linObsNoiseCol {Ω : Type*} {k p : ℕ} (H : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)
  | Sum.inl _, _ => 0
  | Sum.inr l, t => fun _ ↦ WithLp.toLp 2 fun r ↦ H (t : ℝ) r l

@[simp, grind =]
theorem linObsNoiseCol_inl {Ω : Type*} {k p : ℕ} (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (j : Fin k) (t : ℝ≥0) :
    linObsNoiseCol (Ω := Ω) H (Sum.inl j) t = 0 := rfl

@[simp, grind =]
theorem linObsNoiseCol_inr {Ω : Type*} {k p : ℕ} (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (l : Fin p) (t : ℝ≥0) :
    linObsNoiseCol (Ω := Ω) (k := k) H (Sum.inr l) t =
      fun _ ↦ WithLp.toLp 2 fun r ↦ H (t : ℝ) r l := rfl

/-- Channel-indexed filter diffusion vector for $K(t) H(t)\,dv_t$ on `Fin k ⊕ Fin p`. -/
def linFilterNoiseCol {Ω : Type*} {n k p : ℕ} (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (H : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)
  | Sum.inl _, _ => 0
  | Sum.inr l, t => fun _ ↦ WithLp.toLp 2 fun i ↦ (K (t : ℝ) * H (t : ℝ)) i l

@[simp, grind =]
theorem linFilterNoiseCol_inl {Ω : Type*} {n k p : ℕ} (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (H : ℝ → Matrix (Fin p) (Fin p) ℝ) (j : Fin k) (t : ℝ≥0) :
    linFilterNoiseCol (Ω := Ω) K H (Sum.inl j) t = 0 := rfl

@[simp, grind =]
theorem linFilterNoiseCol_inr {Ω : Type*} {n k p : ℕ} (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (H : ℝ → Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (t : ℝ≥0) :
    linFilterNoiseCol (Ω := Ω) (k := k) K H (Sum.inr l) t =
      fun _ ↦ WithLp.toLp 2 fun i ↦ (K (t : ℝ) * H (t : ℝ)) i l := rfl

/-- Strong $L^2$ Itô solution of the linearized state-observation SDE system:
$d\delta x_t = (A(t)\,\delta x_t + B(t)\,\delta u_t)\,dt + G(t)\,dw_t$ with $\delta x_0$ given, and
$d\delta y_t = C(t)\,\delta x_t\,dt + H(t)\,dv_t$ with $\delta y_0 = 0$. -/
def IsLinearizedStateObsSol {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (G : ℝ → Matrix (Fin n) (Fin k) ℝ)
    (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (δx₀ : Ω → Fin n → ℝ) (δx : ℝ≥0 → Ω → Fin n → ℝ)
    (δy : ℝ≥0 → Ω → Fin p → ℝ) (δu : ℝ≥0 → Ω → Fin m → ℝ) : Prop :=
  IsCrossOrthogonalBrownian ℱ W P hW ∧
    IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 (δx t ω))
      (fun ω ↦ WithLp.toLp 2 (δx₀ ω))
      (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δx s ω + B (s : ℝ) *ᵥ δu s ω))
      (linStateNoiseCol G) ∧
    IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 (δy t ω))
      0
      (fun s ω ↦ WithLp.toLp 2 (C (s : ℝ) *ᵥ δx s ω))
      (linObsNoiseCol H)

theorem isLinearizedStateObsSol_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (G : ℝ → Matrix (Fin n) (Fin k) ℝ)
    (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (δx₀ : Ω → Fin n → ℝ) (δx : ℝ≥0 → Ω → Fin n → ℝ)
    (δy : ℝ≥0 → Ω → Fin p → ℝ) (δu : ℝ≥0 → Ω → Fin m → ℝ) :
    IsLinearizedStateObsSol A B C G H ℱ W P hW δx₀ δx δy δu =
      (IsCrossOrthogonalBrownian ℱ W P hW ∧
        IsVectorMultiItoProcess ℱ W P hW
          (fun t ω ↦ WithLp.toLp 2 (δx t ω))
          (fun ω ↦ WithLp.toLp 2 (δx₀ ω))
          (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δx s ω + B (s : ℝ) *ᵥ δu s ω))
          (linStateNoiseCol G) ∧
        IsVectorMultiItoProcess ℱ W P hW
          (fun t ω ↦ WithLp.toLp 2 (δy t ω))
          0
          (fun s ω ↦ WithLp.toLp 2 (C (s : ℝ) *ᵥ δx s ω))
          (linObsNoiseCol H)) := rfl

@[simp, grind =]
theorem isLinearizedStateObsSol_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {G : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    {δx₀ : Ω → Fin n → ℝ} {δx : ℝ≥0 → Ω → Fin n → ℝ}
    {δy : ℝ≥0 → Ω → Fin p → ℝ} {δu : ℝ≥0 → Ω → Fin m → ℝ} :
    IsLinearizedStateObsSol A B C G H ℱ W P hW δx₀ δx δy δu ↔
      IsCrossOrthogonalBrownian ℱ W P hW ∧
        IsVectorMultiItoProcess ℱ W P hW
          (fun t ω ↦ WithLp.toLp 2 (δx t ω))
          (fun ω ↦ WithLp.toLp 2 (δx₀ ω))
          (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δx s ω + B (s : ℝ) *ᵥ δu s ω))
          (linStateNoiseCol G) ∧
        IsVectorMultiItoProcess ℱ W P hW
          (fun t ω ↦ WithLp.toLp 2 (δy t ω))
          0
          (fun s ω ↦ WithLp.toLp 2 (C (s : ℝ) *ᵥ δx s ω))
          (linObsNoiseCol H) := Iff.rfl

/-- Repaired linearized Kalman–Bucy filter with standard innovation
$d\delta y_t - C(t)\,\delta\hat{x}_t\,dt = C(t)\,(\delta x_t - \delta\hat{x}_t)\,dt + H(t)\,dv_t$:
$$d\delta\hat{x}_t = \bigl(A(t)\,\delta\hat{x}_t + B(t)\,\delta u_t +
  K(t)\,C(t)\,(\delta x_t - \delta\hat{x}_t)\bigr)\,dt + K(t)\,H(t)\,dv_t, \qquad
  \delta\hat{x}_0 = 0.$$ -/
def IsRepairedKalmanBucyFilter {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (δx : ℝ≥0 → Ω → Fin n → ℝ) (δu : ℝ≥0 → Ω → Fin m → ℝ)
    (δxhat : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW
    (fun t ω ↦ WithLp.toLp 2 (δxhat t ω))
    0
    (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ δu s ω +
      K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx s ω - δxhat s ω))))
    (linFilterNoiseCol K H)

theorem isRepairedKalmanBucyFilter_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (δx : ℝ≥0 → Ω → Fin n → ℝ) (δu : ℝ≥0 → Ω → Fin m → ℝ)
    (δxhat : ℝ≥0 → Ω → Fin n → ℝ) :
    IsRepairedKalmanBucyFilter A B C H K ℱ W P hW δx δu δxhat =
      IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ WithLp.toLp 2 (δxhat t ω))
        0
        (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ δu s ω +
          K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx s ω - δxhat s ω))))
        (linFilterNoiseCol K H) := rfl

@[simp, grind =]
theorem isRepairedKalmanBucyFilter_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {K : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    {δx : ℝ≥0 → Ω → Fin n → ℝ} {δu : ℝ≥0 → Ω → Fin m → ℝ}
    {δxhat : ℝ≥0 → Ω → Fin n → ℝ} :
    IsRepairedKalmanBucyFilter A B C H K ℱ W P hW δx δu δxhat ↔
      IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ WithLp.toLp 2 (δxhat t ω))
        0
        (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ δu s ω +
          K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx s ω - δxhat s ω))))
        (linFilterNoiseCol K H) := Iff.rfl

private lemma brownianIntegrable_det_of_locBdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_m : Measurable g)
    (hg_bdd : ∀ U : ℝ≥0, BddAbove ((fun s : ℝ≥0 ↦ |g (s : ℝ)|) '' Icc 0 U)) :
    BrownianIntegrable ℱ P (fun s _ ↦ g (s : ℝ)) := by
  have hpred : IsStronglyPredictable ℱ (fun s _ ↦ g (s : ℝ)) :=
    (hg_m.comp NNReal.continuous_coe.measurable).stronglyMeasurable.comp_measurable
      (Filtration.measurable_fst_predictable (ℱ := ℱ))
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨M, hM⟩ := hg_bdd T
  have hm : AEStronglyMeasurable (fun r : ℝ≥0 × Ω ↦ g (r.1 : ℝ)) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine MemLp.of_bound hm (max 0 M) ?_
  have hae : ∀ᵐ s ∂(timeMeasure T), s ∈ Ioc 0 T := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hae] with r hr
  rw [Real.norm_eq_abs]
  exact (hM ⟨r.1, ⟨zero_le, hr.2⟩, rfl⟩).trans (le_max_right 0 M)

private lemma brownianIntegrable_det_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : ℝ → ℝ} (hg_m : Measurable g)
    (hg_bdd : ∀ U : ℝ≥0, BddAbove ((fun s : ℝ≥0 ↦ |g (s : ℝ)|) '' Icc 0 U))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ g (s : ℝ) * H s ω) := by
  have hg_pred : StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ g (r.1 : ℝ)) :=
    (hg_m.comp NNReal.continuous_coe.measurable).stronglyMeasurable.comp_measurable
      (Filtration.measurable_fst_predictable (ℱ := ℱ))
  have hmul_pred : IsStronglyPredictable ℱ (fun s ω ↦ g (s : ℝ) * H s ω) :=
    hg_pred.mul hH.isStronglyPredictable
  refine ⟨hmul_pred, fun T ↦ ?_⟩
  obtain ⟨M, hM⟩ := hg_bdd T
  have hHT := hH.memLp T
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at hHT ⊢
  have hae : ∀ᵐ s ∂(timeMeasure T), s ∈ Ioc 0 T := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  refine (hHT.norm.const_mul (max 0 M)).mono'
    (hmul_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hae] with r hr
  change |g (r.1 : ℝ) * H r.1 r.2| ≤ max 0 M * |H r.1 r.2|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hM ⟨r.1, ⟨zero_le, hr.2⟩, rfl⟩).trans (le_max_right 0 M))
    (abs_nonneg _)

private lemma brownianIntegrable_finsetSum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hH a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- **Global strong $L^2$ existence and pathwise uniqueness** for the coupled linearized
state-observation-estimator system under linear feedback $\delta u_t = L(t)\,\delta\hat{x}_t$
when $A, B, C, G, H, L, K$ are measurable and locally bounded on compact time intervals. -/
theorem exists_repairedKalmanBucyClosedLoop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m p k : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {G : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {H : ℝ → Matrix (Fin p) (Fin p) ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin n) (Fin p) ℝ}
    (hA_m : Measurable A) (hB_m : Measurable B) (hC_m : Measurable C)
    (hG_m : Measurable G) (hH_m : Measurable H) (hL_m : Measurable L) (hK_m : Measurable K)
    (hA_b : ∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |A (s : ℝ) i j|) '' Icc 0 U))
    (hB_b : ∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |B (s : ℝ) i j|) '' Icc 0 U))
    (hC_b : ∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |C (s : ℝ) i j|) '' Icc 0 U))
    (hG_b : ∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |G (s : ℝ) i j|) '' Icc 0 U))
    (hH_b : ∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |H (s : ℝ) i j|) '' Icc 0 U))
    (hL_b : ∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |L (s : ℝ) i j|) '' Icc 0 U))
    (hK_b : ∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |K (s : ℝ) i j|) '' Icc 0 U))
    {δx₀ : Ω → Fin n → ℝ} (hδx₀_m : StronglyMeasurable[ℱ 0] δx₀)
    (hδx₀_lp : ∀ i, MemLp (fun ω ↦ δx₀ ω i) 2 P) :
    ∃ (δx : ℝ≥0 → Ω → Fin n → ℝ) (δy : ℝ≥0 → Ω → Fin p → ℝ)
      (δxhat : ℝ≥0 → Ω → Fin n → ℝ),
      IsLinearizedStateObsSol A B C G H ℱ W P hW δx₀ δx δy
        (fun s ω ↦ L (s : ℝ) *ᵥ δxhat s ω) ∧
      IsRepairedKalmanBucyFilter A B C H K ℱ W P hW δx
        (fun s ω ↦ L (s : ℝ) *ᵥ δxhat s ω) δxhat ∧
      ∀ (δx' : ℝ≥0 → Ω → Fin n → ℝ) (δy' : ℝ≥0 → Ω → Fin p → ℝ)
        (δxhat' : ℝ≥0 → Ω → Fin n → ℝ),
        IsLinearizedStateObsSol A B C G H ℱ W P hW δx₀ δx' δy'
          (fun s ω ↦ L (s : ℝ) *ᵥ δxhat' s ω) →
        IsRepairedKalmanBucyFilter A B C H K ℱ W P hW δx'
          (fun s ω ↦ L (s : ℝ) *ᵥ δxhat' s ω) δxhat' →
        (δx' ≡ᵐ[P] δx) ∧ (δy' ≡ᵐ[P] δy) ∧ (δxhat' ≡ᵐ[P] δxhat) := by
  have hmul_b : ∀ {α β γ : Type} [Fintype β] {M₁ : ℝ → Matrix α β ℝ} {M₂ : ℝ → Matrix β γ ℝ},
      (∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |M₁ (s : ℝ) i j|) '' Icc 0 U)) →
      (∀ U : ℝ≥0, ∀ i j, BddAbove ((fun s : ℝ≥0 ↦ |M₂ (s : ℝ) i j|) '' Icc 0 U)) →
      ∀ (U : ℝ≥0) (i : α) (j : γ),
        BddAbove ((fun s : ℝ≥0 ↦ |(M₁ (s : ℝ) * M₂ (s : ℝ)) i j|) '' Icc 0 U) := by
    intro α β γ _ M₁ M₂ hb₁ hb₂ U i j
    choose c₁ hc₁ using fun b ↦ hb₁ U i b
    choose c₂ hc₂ using fun b ↦ hb₂ U b j
    refine ⟨∑ b : β, max 0 (c₁ b) * max 0 (c₂ b), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    calc |∑ b : β, M₁ (s : ℝ) i b * M₂ (s : ℝ) b j|
        ≤ ∑ b : β, |M₁ (s : ℝ) i b| * |M₂ (s : ℝ) b j| := by
          simpa only [abs_mul] using
            Finset.abs_sum_le_sum_abs (fun b : β ↦ M₁ (s : ℝ) i b * M₂ (s : ℝ) b j) Finset.univ
      _ ≤ ∑ b : β, max 0 (c₁ b) * max 0 (c₂ b) := Finset.sum_le_sum fun b _ ↦
          mul_le_mul ((hc₁ b ⟨s, hs, rfl⟩).trans (le_max_right _ _))
            ((hc₂ b ⟨s, hs, rfl⟩).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  let 𝒜 : ℝ≥0 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun s ↦
    Matrix.fromBlocks (A (s : ℝ)) (B (s : ℝ) * L (s : ℝ)) (K (s : ℝ) * C (s : ℝ))
      (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ))
  have h𝒜_m : Measurable 𝒜 := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    have hAn := hA_m.comp NNReal.continuous_coe.measurable
    have hBn := hB_m.comp NNReal.continuous_coe.measurable
    have hCn := hC_m.comp NNReal.continuous_coe.measurable
    have hLn := hL_m.comp NNReal.continuous_coe.measurable
    have hKn := hK_m.comp NNReal.continuous_coe.measurable
    cases r <;> cases c <;> simp only [𝒜, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply]
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hAn)
    · exact Finset.measurable_sum _ fun _ _ ↦
        (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hBn)).mul
          ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hLn)))
    · exact Finset.measurable_sum _ fun _ _ ↦
        (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hKn)).mul
          ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hCn)))
    · exact (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hAn)).add
        (Finset.measurable_sum _ fun _ _ ↦
          (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hBn)).mul
            ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hLn))))).sub
        (Finset.measurable_sum _ fun _ _ ↦
          (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hKn)).mul
            ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hCn))))
  have hBL_b := hmul_b hB_b hL_b
  have hKC_b := hmul_b hK_b hC_b
  have hKH_b := hmul_b hK_b hH_b
  have h𝒜_b : ∀ U : ℝ≥0, ∀ r c, BddAbove ((fun s : ℝ≥0 ↦ |𝒜 s r c|) '' Icc 0 U) := by
    intro U r c
    cases r with
    | inl i =>
      cases c with
      | inl j => exact hA_b U i j
      | inr j => exact hBL_b U i j
    | inr i =>
      cases c with
      | inl j => exact hKC_b U i j
      | inr j =>
        obtain ⟨cA, hcA⟩ := hA_b U i j
        obtain ⟨cBL, hcBL⟩ := hBL_b U i j
        obtain ⟨cKC, hcKC⟩ := hKC_b U i j
        refine ⟨cA + cBL + cKC, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        simp only [𝒜, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply]
        have h1 := hcA ⟨s, hs, rfl⟩
        have h2 := hcBL ⟨s, hs, rfl⟩
        have h3 := hcKC ⟨s, hs, rfl⟩
        have habs : |A (s : ℝ) i j + (B (s : ℝ) * L (s : ℝ)) i j -
            (K (s : ℝ) * C (s : ℝ)) i j| ≤
            |A (s : ℝ) i j| + |(B (s : ℝ) * L (s : ℝ)) i j| +
              |(K (s : ℝ) * C (s : ℝ)) i j| := by
          linarith [abs_sub (A (s : ℝ) i j + (B (s : ℝ) * L (s : ℝ)) i j)
            ((K (s : ℝ) * C (s : ℝ)) i j),
            abs_add_le (A (s : ℝ) i j) ((B (s : ℝ) * L (s : ℝ)) i j)]
        linarith
  let σ_stack : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n) := fun ch s ω ↦
    WithLp.toLp 2 (Sum.elim (fun i ↦ (linStateNoiseCol G ch s ω).ofLp i)
      (fun i ↦ (linFilterNoiseCol K H ch s ω).ofLp i))
  have hbi0 : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hσ_bi : ∀ ch r, BrownianIntegrable ℱ P (fun s ω ↦ (σ_stack ch s ω).ofLp r) := by
    intro ch r
    cases ch with
    | inl j =>
      cases r with
      | inl i =>
        exact brownianIntegrable_det_of_locBdd ℱ P
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG_m))
          (fun U ↦ hG_b U i j)
      | inr i => exact hbi0
    | inr l =>
      cases r with
      | inl i => exact hbi0
      | inr i =>
        have hKH_ij : Measurable (fun t : ℝ ↦ (K t * H t) i l) := by
          simp only [Matrix.mul_apply]
          exact Finset.measurable_sum _ fun q _ ↦
            ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hK_m)).mul
              ((measurable_pi_apply l).comp ((measurable_pi_apply q).comp hH_m))
        exact brownianIntegrable_det_of_locBdd ℱ P hKH_ij (fun U ↦ hKH_b U i l)
  let Z₀ : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n) := fun ω ↦
    WithLp.toLp 2 (Sum.elim (δx₀ ω) 0)
  have hZ₀_m : StronglyMeasurable[ℱ 0] Z₀ := by
    rw [stronglyMeasurable_euclidean_iff]
    rintro (i | i)
    · exact (continuous_apply i).comp_stronglyMeasurable hδx₀_m
    · exact stronglyMeasurable_zero
  have hZ₀_lp : MemLp Z₀ 2 P := by
    rw [memLp_two_euclidean_iff]
    rintro (i | i)
    · exact hδx₀_lp i
    · exact MemLp.zero
  let Z := linearItoSDE ℱ W P hW 𝒜 0 0 σ_stack Z₀
  have hZ_sol : IsLinearItoSDESolution ℱ W P hW 𝒜 0 0 σ_stack Z₀ Z :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont h𝒜_m h𝒜_b
      (fun _ ↦ hbi0) (fun _ ↦ measurable_const)
      (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hσ_bi hZ₀_m hZ₀_lp
  let δx : ℝ≥0 → Ω → Fin n → ℝ := fun t ω i ↦ (Z t ω).ofLp (Sum.inl i)
  let δxhat : ℝ≥0 → Ω → Fin n → ℝ := fun t ω i ↦ (Z t ω).ofLp (Sum.inr i)
  have hZ_vec := hZ_sol.isVectorMultiItoProcess
  have hδx_ito : IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 (δx t ω))
      (fun ω ↦ WithLp.toLp 2 (δx₀ ω))
      (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δx s ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat s ω)))
      (linStateNoiseCol G) := by
    intro i
    have hi := hZ_vec (Sum.inl i)
    have hdrift : (fun s ω ↦ (WithLp.toLp 2 (𝒜 s *ᵥ (Z s ω).ofLp) +
        (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n)) s ω).ofLp (Sum.inl i)) =
        fun (s : ℝ≥0) ω ↦ (A (s : ℝ) *ᵥ δx s ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat s ω)) i := by
      ext s ω
      simp only [𝒜, Pi.zero_apply, add_zero, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Pi.add_apply, Matrix.mulVec_mulVec, δx, δxhat]
    have hdiff : (fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin k ⊕ Fin p) → ℝ≥0 →
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) c s *ᵥ (Z s ω).ofLp) +
        σ_stack c s ω).ofLp (Sum.inl i)) =
        fun c s ω ↦ (linStateNoiseCol G c s ω).ofLp i := by
      ext c s ω; simp [σ_stack]
    rwa [hdrift, hdiff] at hi
  have hδxhat_ito : IsRepairedKalmanBucyFilter A B C H K ℱ W P hW δx
      (fun s ω ↦ L (s : ℝ) *ᵥ δxhat s ω) δxhat := by
    intro i
    have hi := hZ_vec (Sum.inr i)
    have hdrift : (fun s ω ↦ (WithLp.toLp 2 (𝒜 s *ᵥ (Z s ω).ofLp) +
        (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n)) s ω).ofLp (Sum.inr i)) =
        fun (s : ℝ≥0) ω ↦ (A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat s ω) +
          K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx s ω - δxhat s ω))) i := by
      ext s ω
      have hvec : (𝒜 s *ᵥ (Z s ω).ofLp) (Sum.inr i) =
          ((K (s : ℝ) * C (s : ℝ)) *ᵥ δx s ω +
            (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ δxhat s ω) i := by
        simp only [𝒜, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, δx, δxhat]
      have halg : ((K (s : ℝ) * C (s : ℝ)) *ᵥ δx s ω +
          (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ δxhat s ω) =
          A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat s ω) +
            K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx s ω - δxhat s ω)) := by
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        abel
      simp only [Pi.zero_apply, add_zero, PiLp.toLp_apply, hvec, halg]
    have hdiff : (fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin k ⊕ Fin p) → ℝ≥0 →
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) c s *ᵥ (Z s ω).ofLp) +
        σ_stack c s ω).ofLp (Sum.inr i)) =
        fun c s ω ↦ (linFilterNoiseCol K H c s ω).ofLp i := by
      ext c s ω; simp [σ_stack]
    rwa [hdrift, hdiff] at hi
  let b_y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p) := fun s ω ↦
    WithLp.toLp 2 (C (s : ℝ) *ᵥ δx s ω)
  have hb_y_bi : ∀ r : Fin p, BrownianIntegrable ℱ P (fun s ω ↦ (b_y s ω).ofLp r) := by
    intro r
    have hsum : (fun s ω ↦ (b_y s ω).ofLp r) =
        fun (s : ℝ≥0) ω ↦ ∑ j : Fin n, C (s : ℝ) r j * δx s ω j := by
      ext s ω; simp [b_y, Matrix.mulVec, dotProduct]
    rw [hsum]
    refine brownianIntegrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact brownianIntegrable_det_mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp hC_m))
      (fun U ↦ hC_b U r j) ((hδx_ito j).brownianIntegrable hW_cont)
  have hσ_y_bi : ∀ (ch : Fin k ⊕ Fin p) r,
      BrownianIntegrable ℱ P (fun s ω ↦ (linObsNoiseCol H ch s ω).ofLp r) := by
    intro ch r
    cases ch with
    | inl _ => exact hbi0
    | inr l =>
      exact brownianIntegrable_det_of_locBdd ℱ P
        ((measurable_pi_apply l).comp ((measurable_pi_apply r).comp hH_m)) (fun U ↦ hH_b U r l)
  let Y := linearItoSDE ℱ W P hW 0 b_y 0 (linObsNoiseCol H) 0
  have hY_sol : IsLinearItoSDESolution ℱ W P hW 0 b_y 0 (linObsNoiseCol H) 0 Y :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont measurable_const
      (fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hb_y_bi
      (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
      hσ_y_bi stronglyMeasurable_zero MemLp.zero
  let δy : ℝ≥0 → Ω → Fin p → ℝ := fun t ω r ↦ (Y t ω).ofLp r
  have hδy_ito : IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 (δy t ω)) 0 b_y (linObsNoiseCol H) := by
    intro r
    have hr := hY_sol.isVectorMultiItoProcess r
    have hdrift : (fun s ω ↦ (WithLp.toLp 2 ((0 : ℝ≥0 → Matrix (Fin p) (Fin p) ℝ) s *ᵥ
        (Y s ω).ofLp) + b_y s ω).ofLp r) = fun s ω ↦ (b_y s ω).ofLp r := by
      ext s ω; simp
    have hdiff : (fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin k ⊕ Fin p) → ℝ≥0 →
        Matrix (Fin p) (Fin p) ℝ) c s *ᵥ (Y s ω).ofLp) + linObsNoiseCol H c s ω).ofLp r) =
        fun c s ω ↦ (linObsNoiseCol H c s ω).ofLp r := by
      ext c s ω; simp
    rwa [hdrift, hdiff] at hr
  refine ⟨δx, δy, δxhat, ⟨hW_orth, hδx_ito, hδy_ito⟩, hδxhat_ito,
    fun δx' δy' δxhat' ⟨_, hδx'_ito, hδy'_ito⟩ hδxhat'_ito ↦ ?_⟩
  let Z' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n) := fun t ω ↦
    WithLp.toLp 2 (Sum.elim (δx' t ω) (δxhat' t ω))
  have hZ'_sol : IsLinearItoSDESolution ℱ W P hW 𝒜 0 0 σ_stack Z₀ Z' := by
    rw [isLinearItoSDESolution_iff]
    rintro (i | i)
    · have hi := hδx'_ito i
      have hdrift : (fun (s : ℝ≥0) ω ↦ (A (s : ℝ) *ᵥ δx' s ω +
          B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat' s ω)) i) =
          fun s ω ↦ (WithLp.toLp 2 (𝒜 s *ᵥ (Z' s ω).ofLp) +
            (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n)) s ω).ofLp (Sum.inl i) := by
        ext s ω
        simp only [𝒜, Pi.zero_apply, add_zero, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Pi.add_apply, Matrix.mulVec_mulVec, Z', Sum.elim_inl, Sum.elim_inr]
      have hdiff : (fun c s ω ↦ (linStateNoiseCol G c s ω).ofLp i) =
          fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin k ⊕ Fin p) → ℝ≥0 →
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) c s *ᵥ (Z' s ω).ofLp) +
            σ_stack c s ω).ofLp (Sum.inl i) := by
        ext c s ω; simp [σ_stack]
      rwa [hdrift, hdiff] at hi
    · have hi := hδxhat'_ito i
      have hdrift : (fun (s : ℝ≥0) ω ↦ (A (s : ℝ) *ᵥ δxhat' s ω +
          B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat' s ω) +
          K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx' s ω - δxhat' s ω))) i) =
          fun s ω ↦ (WithLp.toLp 2 (𝒜 s *ᵥ (Z' s ω).ofLp) +
            (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n)) s ω).ofLp (Sum.inr i) := by
        ext s ω
        have hvec : (𝒜 s *ᵥ (Z' s ω).ofLp) (Sum.inr i) =
            ((K (s : ℝ) * C (s : ℝ)) *ᵥ δx' s ω +
              (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ δxhat' s ω) i := by
          simp only [𝒜, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Z',
            Sum.elim_inl, Sum.elim_inr]
        have halg : ((K (s : ℝ) * C (s : ℝ)) *ᵥ δx' s ω +
            (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ δxhat' s ω) =
            A (s : ℝ) *ᵥ δxhat' s ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat' s ω) +
              K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx' s ω - δxhat' s ω)) := by
          simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
          abel
        simp only [Pi.zero_apply, add_zero, PiLp.toLp_apply, hvec, halg]
      have hdiff : (fun c s ω ↦ (linFilterNoiseCol K H c s ω).ofLp i) =
          fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin k ⊕ Fin p) → ℝ≥0 →
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) c s *ᵥ (Z' s ω).ofLp) +
            σ_stack c s ω).ofLp (Sum.inr i) := by
        ext c s ω; simp [σ_stack]
      rwa [hdrift, hdiff] at hi
  have hZ_indist : Z' ≡ᵐ[P] Z := hZ'_sol.indist hW_cont h𝒜_b
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) Filter.EventuallyEq.rfl hZ_sol
  have hδx_indist : δx' ≡ᵐ[P] δx := by
    filter_upwards [hZ_indist] with ω hω t
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ v.ofLp (Sum.inl i)) (hω t)
  have hδxhat_indist : δxhat' ≡ᵐ[P] δxhat := by
    filter_upwards [hZ_indist] with ω hω t
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ v.ofLp (Sum.inr i)) (hω t)
  have hY'_sol : IsLinearItoSDESolution ℱ W P hW 0 b_y 0 (linObsNoiseCol H) 0
      (fun t ω ↦ WithLp.toLp 2 (δy' t ω)) := by
    rw [isLinearItoSDESolution_iff]; intro r
    have hr := hδy'_ito r
    rw [isMultiItoProcess_iff] at hr ⊢
    refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, ?_, ?_, fun t ↦ ?_⟩
    · simpa using hb_y_bi r
    · intro ch; simpa using hσ_y_bi ch r
    · filter_upwards [hr.2.2.2.2.2.2.2 t, hδx_indist] with ω hω hx
      have hint_eq : (∫ s in Set.Ioc 0 t, (C (s : ℝ) *ᵥ δx' s ω) r ∂nnvolume) =
          ∫ s in Set.Ioc 0 t,
            (WithLp.toLp 2 ((0 : ℝ≥0 → Matrix (Fin p) (Fin p) ℝ) s *ᵥ (δy' s ω)) +
              b_y s ω).ofLp r ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        simp [b_y, hx s]
      have hito_eq : (∑ ch : Fin k ⊕ Fin p,
          (hW ch).itoIntegral (fun s ω' ↦ (linObsNoiseCol H ch s ω').ofLp r) t ω) =
          ∑ ch : Fin k ⊕ Fin p, (hW ch).itoIntegral (fun s ω' ↦
            (WithLp.toLp 2 ((0 : (Fin k ⊕ Fin p) → ℝ≥0 → Matrix (Fin p) (Fin p) ℝ) ch s *ᵥ
              (δy' s ω')) + linObsNoiseCol H ch s ω').ofLp r) t ω := by
        refine Finset.sum_congr rfl fun ch _ ↦ ?_
        congr 2; ext s ω'; simp
      rw [hω, hint_eq, hito_eq]; rfl
  have hY_indist := hY'_sol.indist hW_cont (fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) Filter.EventuallyEq.rfl hY_sol
  have hδy_indist : δy' ≡ᵐ[P] δy := by
    filter_upwards [hY_indist] with ω hω t
    ext r
    exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp r) (hω t)
  exact ⟨hδx_indist, hδy_indist, hδxhat_indist⟩

/-- Core compact-horizon moment and projection-orthogonality engine for any pair of vector
Itô processes `(δx, δxhat)` whose drifts and diffusions on `(0, T]` match the repaired linearized
Kalman–Bucy closed-loop equations. -/
theorem repairedKalmanBucy_moments_on_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m p k : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {G : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {H : ℝ → Matrix (Fin p) (Fin p) ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hC : ContinuousOn C (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T)) (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hL : MemGainL2 T L)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀_symm : P₀.IsSymm)
    {P_cov Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP_ric : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t)
      (fun t ↦ G t * (G t)ᵀ) P₀ T P_cov)
    (hSgm : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P_cov t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P_cov t) 0 T Sgm_L)
    {δx₀ : Ω → Fin n → ℝ} (hδx₀_mean : vecMean P δx₀ = 0) (hδx₀_cov : vecCov P δx₀ = P₀)
    {δx δxhat : ℝ → Ω → Fin n → ℝ}
    {a_x a_hat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hδx_ito : IsVectorMultiItoProcess ℱ W P hW
      (fun s ω ↦ WithLp.toLp 2 (δx (s : ℝ) ω)) (fun ω ↦ WithLp.toLp 2 (δx₀ ω))
      a_x (linStateNoiseCol G))
    (hδxhat_ito : IsVectorMultiItoProcess ℱ W P hW
      (fun s ω ↦ WithLp.toLp 2 (δxhat (s : ℝ) ω)) 0
      a_hat (linFilterNoiseCol (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) H))
    (ha_x_eq : ∀ᵐ s : ℝ≥0 ∂nnvolume, (↑s : ℝ) ≤ T → ∀ ω, a_x s ω =
      WithLp.toLp 2 (A (↑s : ℝ) *ᵥ δx (↑s : ℝ) ω + B (↑s : ℝ) *ᵥ (L (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω)))
    (ha_hat_eq : ∀ᵐ s : ℝ≥0 ∂nnvolume, (↑s : ℝ) ≤ T → ∀ ω, a_hat s ω =
      WithLp.toLp 2 (A (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω +
        B (↑s : ℝ) *ᵥ (L (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω) +
        kalmanGain (P_cov (↑s : ℝ)) (C (↑s : ℝ)) (H (↑s : ℝ)) *ᵥ
          (C (↑s : ℝ) *ᵥ (δx (↑s : ℝ) ω - δxhat (↑s : ℝ) ω)))) :
    ∀ t ∈ Icc 0 T,
      (vecMean P (δx t) = 0 ∧ vecMean P (δxhat t) = 0) ∧
      vecCov P (fun ω ↦ δxhat t ω - δx t ω) = P_cov t ∧
      vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω))
        (fun ω ↦ WithLp.toLp 2 (δxhat t ω)) = 0 ∧
      (vecCov P (δxhat t) = Sgm_L t ∧ vecCov P (δx t) = Sgm_L t + P_cov t) := by
  let K : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦ kalmanGain (P_cov t) (C t) (H t)
  let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t
  let Ω_w : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ G t * (G t)ᵀ
  have hP_cont : ContinuousOn P_cov (Icc 0 T) := by
    have h := hP_ric.1.continuousOn; rwa [uIcc_of_le hT] at h
  have hCT_cont : ContinuousOn (fun t ↦ (C t)ᵀ) (Icc 0 T) :=
    continuous_matrix_transpose_kb.comp_continuousOn hC
  have hHHT_cont : ContinuousOn (fun t ↦ H t * (H t)ᵀ) (Icc 0 T) :=
    continuous_matrix_mul_kb.comp_continuousOn
      (hH.prodMk (continuous_matrix_transpose_kb.comp_continuousOn hH))
  have hHHT_unit : ∀ t ∈ Icc 0 T, IsUnit (H t * (H t)ᵀ) := fun t ht ↦ by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).mp (hH_unit t ht)
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact h1.mul h1)
  have hHHT_inv_cont : ContinuousOn (fun t ↦ (H t * (H t)ᵀ)⁻¹) (Icc 0 T) :=
    continuousOn_matrix_inv_kb hHHT_cont fun t ht ↦
      (Matrix.isUnit_iff_isUnit_det _).mp (hHHT_unit t ht)
  have hK_cont : ContinuousOn K (Icc 0 T) :=
    continuous_matrix_mul_kb.comp_continuousOn
      ((continuous_matrix_mul_kb.comp_continuousOn (hP_cont.prodMk hCT_cont)).prodMk hHHT_inv_cont)
  have hKC_cont : ContinuousOn (fun t ↦ K t * C t) (Icc 0 T) :=
    continuous_matrix_mul_kb.comp_continuousOn (hK_cont.prodMk hC)
  have hKH_cont : ContinuousOn (fun t ↦ K t * H t) (Icc 0 T) :=
    continuous_matrix_mul_kb.comp_continuousOn (hK_cont.prodMk hH)
  have hΨ_cont : ContinuousOn Ψ (Icc 0 T) :=
    continuous_matrix_mul_kb.comp_continuousOn
      ((continuous_matrix_mul_kb.comp_continuousOn (hCT_cont.prodMk hHHT_inv_cont)).prodMk hC)
  have hΩ_cont : ContinuousOn Ω_w (Icc 0 T) :=
    continuous_matrix_mul_kb.comp_continuousOn
      (hG.prodMk (continuous_matrix_transpose_kb.comp_continuousOn hG))
  have hA_int : IntegrableOn A (Icc 0 T) := hA.integrableOn_compact isCompact_Icc
  have hΨ_int : IntegrableOn Ψ (Icc 0 T) := hΨ_cont.integrableOn_compact isCompact_Icc
  have hΩ_int : IntegrableOn Ω_w (Icc 0 T) := hΩ_cont.integrableOn_compact isCompact_Icc
  have hΨ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).IsSymm := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    have h1 : (H t * (H t)ᵀ).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
    have hinv_symm : (H t * (H t)ᵀ)⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, h1.eq]
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hinv_symm.eq,
      ← Matrix.mul_assoc]
  have hΩ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω_w t).IsSymm := by
    filter_upwards with t; rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have hP_symm : ∀ t ∈ Icc 0 T, (P_cov t).IsSymm :=
    hP_ric.isSymm hT hA_int hΨ_int hΩ_int hP₀_symm hΨ_symm hΩ_symm
  have hL_int : IntegrableOn L (Icc 0 T) := integrableOn_of_memGainL2 hL
  have hBL_int : IntegrableOn (fun t ↦ B t * L t) (Icc 0 T) :=
    integrableOn_continuousOn_mul_matrix_kb hB hL_int
  have hABL_int : IntegrableOn (fun t ↦ A t + B t * L t) (Icc 0 T) := hA_int.add hBL_int
  have hKC_int : IntegrableOn (fun t ↦ K t * C t) (Icc 0 T) :=
    hKC_cont.integrableOn_compact isCompact_Icc
  have hAKC_int : IntegrableOn (fun t ↦ A t - K t * C t) (Icc 0 T) := hA_int.sub hKC_int
  let X_nn : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun s ω ↦ WithLp.toLp 2 (δx (s : ℝ) ω)
  let Xhat_nn : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun s ω ↦ WithLp.toLp 2 (δxhat (s : ℝ) ω)
  let m_stack : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun t ↦
    Matrix.of fun r (_ : Fin n ⊕ Fin n) ↦
      Sum.elim (vecMean P (fun ω ↦ (X_nn t.toNNReal ω).ofLp))
        (vecMean P (fun ω ↦ (Xhat_nn t.toNNReal ω).ofLp)) r
  have hm_x_cont : Continuous (fun s : ℝ≥0 ↦ vecMean P (fun ω ↦ (X_nn s ω).ofLp)) := by
    refine continuous_pi fun i ↦ ?_
    have hrep : (fun s : ℝ≥0 ↦ vecMean P (fun ω ↦ (X_nn s ω).ofLp) i) =
        fun s ↦ (∫ ω, δx₀ ω i ∂P) +
          ∫ u in Set.Ioc 0 s, (∫ ω, (a_x u ω).ofLp i ∂P) ∂nnvolume := by
      ext s; exact (hδx_ito i).integral_eq hW_cont s
    rw [hrep]
    refine continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun U ↦ ?_)
    have hp := (((hδx_ito i).brownianIntegrable_drift).memLp_timeMeasure U).integrable one_le_two
    have hpl := hp.integral_prod_left
    change Integrable (fun u ↦ ∫ ω, (a_x u ω).ofLp i ∂P) (timeMeasure U) at hpl
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict] using hpl
  have hm_hat_cont : Continuous (fun s : ℝ≥0 ↦ vecMean P (fun ω ↦ (Xhat_nn s ω).ofLp)) := by
    refine continuous_pi fun i ↦ ?_
    have hrep : (fun s : ℝ≥0 ↦ vecMean P (fun ω ↦ (Xhat_nn s ω).ofLp) i) =
        fun s ↦ (∫ _ : Ω, (0 : ℝ) ∂P) +
          ∫ u in Set.Ioc 0 s, (∫ ω, (a_hat u ω).ofLp i ∂P) ∂nnvolume := by
      ext s; exact (hδxhat_ito i).integral_eq hW_cont s
    rw [hrep]
    refine continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun U ↦ ?_)
    have hp := (((hδxhat_ito i).brownianIntegrable_drift).memLp_timeMeasure U).integrable one_le_two
    have hpl := hp.integral_prod_left
    change Integrable (fun u ↦ ∫ ω, (a_hat u ω).ofLp i ∂P) (timeMeasure U) at hpl
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict] using hpl
  have hm_stack_cont : ContinuousOn m_stack (Icc 0 T) := by
    refine (continuous_matrix fun r _ ↦ ?_).continuousOn
    cases r with
    | inl i => exact ((continuous_apply i).comp hm_x_cont).comp continuous_real_toNNReal
    | inr i => exact ((continuous_apply i).comp hm_hat_cont).comp continuous_real_toNNReal
  let 𝒜_real : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun t ↦
    Matrix.fromBlocks (A t) (B t * L t) (K t * C t) (A t + B t * L t - K t * C t)
  have h𝒜_int : IntegrableOn 𝒜_real (Icc 0 T) := by
    have hsum : 𝒜_real = fun t ↦ ∑ r : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n,
        Matrix.single r c (𝒜_real t r c) := by
      ext t r c; simp only [Matrix.sum_apply, Matrix.single]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro r' _ hne
        rw [Finset.sum_eq_zero]
        intro c' _; simp [hne]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hsum]
    refine integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦ ?_
    let e : ℝ →L[ℝ] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      (Matrix.singleLinearMap ℝ r c).toContinuousLinearMap
    refine e.integrable_comp ?_
    cases r with
    | inl i =>
      cases c with
      | inl j => exact (matrixEntryCLM i j).integrable_comp hA_int
      | inr j => exact (matrixEntryCLM i j).integrable_comp hBL_int
    | inr i =>
      cases c with
      | inl j => exact (matrixEntryCLM i j).integrable_comp hKC_int
      | inr j => exact (matrixEntryCLM i j).integrable_comp (hABL_int.sub hKC_int)
  have hm_stack_eq : ∀ t ∈ Icc 0 T,
      m_stack t = ∫ s in (0 : ℝ)..t, (𝒜_real s * m_stack s + m_stack s * (0 : Matrix _ _ ℝ)ᵀ) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hprod_int : IntervalIntegrable (fun s ↦ 𝒜_real s * m_stack s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_matrix_mul_continuousOn_kb (h𝒜_int.mono_set hsub) (hm_stack_cont.mono hsub))
    simp only [transpose_zero, Matrix.mul_zero, add_zero]
    ext r c
    rw [matrix_intervalIntegral_apply hprod_int r c]
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    cases r with
    | inl i =>
      have hi := (hδx_ito i).integral_eq hW_cont t.toNNReal
      have hi0 : ∫ ω, δx₀ ω i ∂P = 0 := by
        simpa only [vecMean_apply, Pi.zero_apply] using congrFun hδx₀_mean i
      rw [hi0, zero_add] at hi
      have hcongr : ∫ s in Set.Ioc 0 t.toNNReal, (∫ ω, (a_x s ω).ofLp i ∂P) ∂nnvolume =
          ∫ s in Set.Ioc 0 t.toNNReal,
            (𝒜_real (s : ℝ) * m_stack (s : ℝ)) (Sum.inl i) c ∂nnvolume := by
        refine setIntegral_congr_ae measurableSet_Ioc (ha_x_eq.mono fun s hax hs ↦ ?_)
        have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.mpr hs.2).trans (by rw [hcoe]; exact ht.2)
        have ha_eq : (fun ω ↦ (a_x s ω).ofLp i) = fun ω ↦
            (A (s : ℝ) *ᵥ δx (s : ℝ) ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat (s : ℝ) ω)) i := by
          ext ω; rw [hax hsT ω]
        have hint_x : ∀ j, Integrable (fun ω ↦ δx (s : ℝ) ω j) P :=
          fun j ↦ ((hδx_ito j).memLp_X s).integrable one_le_two
        have hint_hat : ∀ j, Integrable (fun ω ↦ δxhat (s : ℝ) ω j) P :=
          fun j ↦ ((hδxhat_ito j).memLp_X s).integrable one_le_two
        have hmean_a : ∫ ω, (a_x s ω).ofLp i ∂P =
            (A (s : ℝ) *ᵥ vecMean P (δx (s : ℝ)) +
              (B (s : ℝ) * L (s : ℝ)) *ᵥ vecMean P (δxhat (s : ℝ))) i := by
          rw [ha_eq]
          have heq_vec : (fun ω ↦ (A (s : ℝ) *ᵥ δx (s : ℝ) ω +
              B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat (s : ℝ) ω)) i) =
              fun ω ↦ (A (s : ℝ) *ᵥ δx (s : ℝ) ω +
                (B (s : ℝ) * L (s : ℝ)) *ᵥ δxhat (s : ℝ) ω) i := by
            ext ω; simp only [Matrix.mulVec_mulVec]
          rw [heq_vec]
          change vecMean P (fun ω ↦ A (s : ℝ) *ᵥ δx (s : ℝ) ω +
            (B (s : ℝ) * L (s : ℝ)) *ᵥ δxhat (s : ℝ) ω) i = _
          rw [vecMean_add (fun j ↦ (memLp_mulVec (A (s : ℝ)) (fun l ↦ (hδx_ito l).memLp_X s) j
              |>.integrable one_le_two))
              (fun j ↦ (memLp_mulVec (B (s : ℝ) * L (s : ℝ)) (fun l ↦ (hδxhat_ito l).memLp_X s) j
              |>.integrable one_le_two)),
            vecMean_mulVec (A (s : ℝ)) hint_x, vecMean_mulVec (B (s : ℝ) * L (s : ℝ)) hint_hat]
        rw [hmean_a]
        simp only [𝒜_real, m_stack, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, Real.toNNReal_coe, X_nn, Xhat_nn, Pi.add_apply, Matrix.mulVec, dotProduct]
      dsimp only [m_stack, Matrix.of_apply, Sum.elim_inl, vecMean_apply]
      rw [hi, hcongr, setIntegral_Ioc_coe_nnvolume
        (fun r ↦ (𝒜_real r * m_stack r) (Sum.inl i) c) t.toNNReal, hcoe]
    | inr i =>
      have hi := (hδxhat_ito i).integral_eq hW_cont t.toNNReal
      simp only [Pi.zero_apply, PiLp.zero_apply, integral_zero, zero_add] at hi
      have hcongr : ∫ s in Set.Ioc 0 t.toNNReal, (∫ ω, (a_hat s ω).ofLp i ∂P) ∂nnvolume =
          ∫ s in Set.Ioc 0 t.toNNReal,
            (𝒜_real (s : ℝ) * m_stack (s : ℝ)) (Sum.inr i) c ∂nnvolume := by
        refine setIntegral_congr_ae measurableSet_Ioc (ha_hat_eq.mono fun s hahat hs ↦ ?_)
        have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.mpr hs.2).trans (by rw [hcoe]; exact ht.2)
        have ha_eq : (fun ω ↦ (a_hat s ω).ofLp i) = fun ω ↦
            ((K (s : ℝ) * C (s : ℝ)) *ᵥ δx (s : ℝ) ω +
              (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ
                δxhat (s : ℝ) ω) i := by
          ext ω; rw [hahat hsT ω]
          have halg : A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
              B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat (s : ℝ) ω) +
              K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx (s : ℝ) ω - δxhat (s : ℝ) ω)) =
              (K (s : ℝ) * C (s : ℝ)) *ᵥ δx (s : ℝ) ω +
                (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ
                  δxhat (s : ℝ) ω := by
            rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
            simp only [Matrix.mulVec_mulVec]
            abel
          exact congrFun halg i
        have hint_x : ∀ j, Integrable (fun ω ↦ δx (s : ℝ) ω j) P :=
          fun j ↦ ((hδx_ito j).memLp_X s).integrable one_le_two
        have hint_hat : ∀ j, Integrable (fun ω ↦ δxhat (s : ℝ) ω j) P :=
          fun j ↦ ((hδxhat_ito j).memLp_X s).integrable one_le_two
        have hmean_a : ∫ ω, (a_hat s ω).ofLp i ∂P =
            ((K (s : ℝ) * C (s : ℝ)) *ᵥ vecMean P (δx (s : ℝ)) +
              (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ
                vecMean P (δxhat (s : ℝ))) i := by
          rw [ha_eq]
          change (vecMean P (fun ω ↦ (K (s : ℝ) * C (s : ℝ)) *ᵥ δx (s : ℝ) ω +
            (A (s : ℝ) + B (s : ℝ) * L (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ δxhat (s : ℝ) ω)) i = _
          rw [vecMean_add (fun j ↦ (memLp_mulVec _ (fun l ↦ (hδx_ito l).memLp_X s) j
              |>.integrable one_le_two))
              (fun j ↦ (memLp_mulVec _ (fun l ↦ (hδxhat_ito l).memLp_X s) j
              |>.integrable one_le_two)),
            vecMean_mulVec _ hint_x, vecMean_mulVec _ hint_hat]
        rw [hmean_a]
        simp only [𝒜_real, m_stack, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, Real.toNNReal_coe, X_nn, Xhat_nn, Pi.add_apply, Matrix.mulVec, dotProduct]
      dsimp only [m_stack, Matrix.of_apply, Sum.elim_inr, vecMean_apply]
      rw [hi, hcongr, setIntegral_Ioc_coe_nnvolume
        (fun r ↦ (𝒜_real r * m_stack r) (Sum.inr i) c) t.toNNReal, hcoe]
  have hm_zero_mat := sylvester_zero_of_integral (M := m_stack) h𝒜_int (integrableOn_zero)
    hm_stack_cont hm_stack_eq
  have hmean_zero : ∀ t ∈ Icc 0 T, vecMean P (δx t) = 0 ∧ vecMean P (δxhat t) = 0 := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hmat := hm_zero_mat t ht
    constructor
    · ext i
      have h1 := congrFun (congrFun hmat (Sum.inl i)) (Sum.inl i)
      simpa only [m_stack, Matrix.of_apply, Sum.elim_inl, Matrix.zero_apply, X_nn, hcoe,
        Pi.zero_apply] using h1
    · ext i
      have h1 := congrFun (congrFun hmat (Sum.inr i)) (Sum.inl i)
      simpa only [m_stack, Matrix.of_apply, Sum.elim_inr, Matrix.zero_apply, Xhat_nn, hcoe,
        Pi.zero_apply] using h1
  let E_nn : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := Xhat_nn - X_nn
  let E₀ : Ω → EuclideanSpace ℝ (Fin n) := -(fun ω ↦ WithLp.toLp 2 (δx₀ ω))
  let a_e : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := a_hat - a_x
  let b_e : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
    linFilterNoiseCol K H - linStateNoiseCol G
  have hE_ito : IsVectorMultiItoProcess ℱ W P hW E_nn E₀ a_e b_e := by
    simpa only [E_nn, E₀, zero_sub, a_e, b_e] using hδxhat_ito.sub hW_cont hδx_ito
  have ha_e_eq : ∀ᵐ s : ℝ≥0 ∂nnvolume, (↑s : ℝ) ≤ T → ∀ ω,
      a_e s ω = WithLp.toLp 2 ((A (↑s : ℝ) - K (↑s : ℝ) * C (↑s : ℝ)) *ᵥ (E_nn s ω).ofLp) := by
    filter_upwards [ha_x_eq, ha_hat_eq] with s hax hahat hsT ω
    change a_hat s ω - a_x s ω = _
    rw [hahat hsT ω, hax hsT ω]
    ext i
    have halg : (A (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω + B (↑s : ℝ) *ᵥ (L (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω) +
        K (↑s : ℝ) *ᵥ (C (↑s : ℝ) *ᵥ (δx (↑s : ℝ) ω - δxhat (↑s : ℝ) ω))) -
        (A (↑s : ℝ) *ᵥ δx (↑s : ℝ) ω + B (↑s : ℝ) *ᵥ (L (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω)) =
        (A (↑s : ℝ) - K (↑s : ℝ) * C (↑s : ℝ)) *ᵥ (δxhat (↑s : ℝ) ω - δx (↑s : ℝ) ω) := by
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      abel
    exact congrFun halg i
  let E_cov : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ vecCrossMoment P (E_nn t.toNNReal) (E_nn t.toNNReal)
  have hE_cov_cont : ContinuousOn E_cov (Icc 0 T) :=
    ((hE_ito.continuous_vecCrossMoment hW_cont hW_orth hE_ito).comp
      continuous_real_toNNReal).continuousOn
  have hE₀_cm : vecCrossMoment P E₀ E₀ = P₀ := by
    rw [vecCrossMoment_neg_left, vecCrossMoment_neg_right, neg_neg]
    have hδx₀_lp : ∀ i, MemLp (fun ω ↦ δx₀ ω i) 2 P := fun i ↦ (hδx_ito i).memLp_init
    rw [← vecCov_eq_vecCrossMoment_of_vecMean_zero hδx₀_lp hδx₀_mean, hδx₀_cov]
  let Ω_jos : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ P_cov s * Ψ s * P_cov s + Ω_w s
  have hPΨP_cont : ContinuousOn (fun s ↦ P_cov s * Ψ s * P_cov s) (Icc 0 T) :=
    continuous_matrix_mul_kb.comp_continuousOn
      ((continuous_matrix_mul_kb.comp_continuousOn (hP_cont.prodMk hΨ_cont)).prodMk hP_cont)
  have hΩ_jos_int : IntegrableOn Ω_jos (Icc 0 T) :=
    (hPΨP_cont.integrableOn_compact isCompact_Icc).add hΩ_int
  have hKHHTKT_eq : ∀ s ∈ Icc 0 T,
      K s * H s * (K s * H s)ᵀ = P_cov s * Ψ s * P_cov s := by
    intro s hs
    rw [transpose_mul, Matrix.mul_assoc (K s) (H s), ← Matrix.mul_assoc (H s),
      ← Matrix.mul_assoc (K s)]
    simpa only [K, Ψ, Matrix.mul_assoc] using
      kalmanGain_mul_obsCov_mul_transpose (hP_symm s hs) (C s) (hH_unit s hs)
  have hKC_eq_PΨ : ∀ s ∈ Icc 0 T, K s * C s = P_cov s * Ψ s := by
    intro s _; simp only [K, Ψ, kalmanGain_def, Matrix.mul_assoc]
  have hE_lyap : ∀ t ∈ Icc 0 T,
      E_cov t = P₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s - K s * C s) (Ω_jos s) (E_cov s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hrhs_int : IntervalIntegrable
        (fun s ↦ lyapunovRHS (A s - K s * C s) (Ω_jos s) (E_cov s)) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      exact ((integrableOn_matrix_mul_continuousOn_kb (hAKC_int.mono_set hsub)
          (hE_cov_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hE_cov_cont.mono hsub)
          (integrableOn_transpose_kb (hAKC_int.mono_set hsub)))).add
        (hΩ_jos_int.mono_set hsub)
    ext i r
    have hsub_eq := hE_ito.vecCrossMoment_sub_apply hW_cont hW_orth hE_ito t.toNNReal i r
    rw [hE₀_cm, sub_eq_iff_eq_add'] at hsub_eq
    have hint_coe := setIntegral_Ioc_coe_nnvolume
      (fun u ↦ lyapunovRHS (A u - K u * C u) (Ω_jos u) (E_cov u) i r) t.toNNReal
    rw [hcoe] at hint_coe
    rw [Matrix.add_apply, matrix_intervalIntegral_apply hrhs_int i r, ← hint_coe]
    change vecCrossMoment P (E_nn t.toNNReal) (E_nn t.toNNReal) i r = _
    rw [hsub_eq]; congr 1
    refine setIntegral_congr_ae measurableSet_Ioc (ha_e_eq.mono fun s hae hs ↦ ?_)
    have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.mpr hs.2).trans (by rw [hcoe]; exact ht.2)
    have hs_mem : (s : ℝ) ∈ Icc 0 T := ⟨s.coe_nonneg, hsT⟩
    have hE_lp : MemLp (E_nn s) 2 P := hE_ito.memLp s
    have hae_s : a_e s = fun ω ↦ WithLp.toLp 2 ((A (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ
        (E_nn s ω).ofLp) := funext (hae hsT)
    have h1 : vecCrossMoment P (E_nn s) (a_e s) =
        E_cov (s : ℝ) * (A (s : ℝ) - K (s : ℝ) * C (s : ℝ))ᵀ := by
      rw [hae_s]
      have hm := vecCrossMoment_mulVec (1 : Matrix (Fin n) (Fin n) ℝ)
        (A (s : ℝ) - K (s : ℝ) * C (s : ℝ)) hE_lp hE_lp
      simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul, E_cov,
        Real.toNNReal_coe] using hm
    have h2 : vecCrossMoment P (a_e s) (E_nn s) =
        (A (s : ℝ) - K (s : ℝ) * C (s : ℝ)) * E_cov (s : ℝ) := by
      rw [hae_s]
      have hm := vecCrossMoment_mulVec (A (s : ℝ) - K (s : ℝ) * C (s : ℝ))
        (1 : Matrix (Fin n) (Fin n) ℝ) hE_lp hE_lp
      simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, transpose_one, Matrix.mul_one, E_cov,
        Real.toNNReal_coe] using hm
    have hdiff_sum : (∑ ch : Fin k ⊕ Fin p, vecCrossMoment P (b_e ch s) (b_e ch s) i r) =
        Ω_jos (s : ℝ) i r := by
      rw [Fintype.sum_sum_type]
      have hinl : (∑ j : Fin k, vecCrossMoment P (b_e (Sum.inl j) s) (b_e (Sum.inl j) s) i r) =
          (G (s : ℝ) * (G (s : ℝ))ᵀ) i r := by
        simp only [b_e, Pi.sub_apply, linFilterNoiseCol_inl, linStateNoiseCol_inl, zero_sub,
          vecCrossMoment_neg_left, vecCrossMoment_neg_right, neg_neg, vecCrossMoment_const,
          Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have hinr : (∑ l : Fin p, vecCrossMoment P (b_e (Sum.inr l) s) (b_e (Sum.inr l) s) i r) =
          (K (s : ℝ) * H (s : ℝ) * (K (s : ℝ) * H (s : ℝ))ᵀ) i r := by
        simp only [b_e, Pi.sub_apply, linFilterNoiseCol_inr, linStateNoiseCol_inr, sub_zero,
          vecCrossMoment_const, Matrix.vecMulVec_apply, Matrix.mul_apply,
          Matrix.transpose_apply]
      rw [hinl, hinr, hKHHTKT_eq (s : ℝ) hs_mem]
      simp only [Ω_jos, Ω_w, Matrix.add_apply, add_comm]
    rw [congrFun (congrFun h1 i) r, congrFun (congrFun h2 i) r, hdiff_sum]
    simp only [lyapunovRHS_apply]; ring
  have hP_lyap : ∀ t ∈ Icc 0 T,
      P_cov t = P₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s - K s * C s) (Ω_jos s) (P_cov s) := by
    intro t ht
    rw [hP_ric.2.2 t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΨ_symm] with s hsΨ hst
    rw [uIoc_of_le ht.1] at hst
    have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    rw [hKC_eq_PΨ s hs]
    exact riccatiFilterRHS_eq_lyapunovRHS_joseph (hsΨ hs) (hP_symm s hs)
  have hE_eq_P : EqOn E_cov P_cov (Icc 0 T) :=
    eqOn_of_lyapunov_integral hT hAKC_int hΩ_jos_int hE_cov_cont hP_cont hE_lyap hP_lyap
  let M_ehat : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ vecCrossMoment P (E_nn t.toNNReal) (Xhat_nn t.toNNReal)
  have hM_cont : ContinuousOn M_ehat (Icc 0 T) :=
    ((hE_ito.continuous_vecCrossMoment hW_cont hW_orth hδxhat_ito).comp
      continuous_real_toNNReal).continuousOn
  have hM_syl : ∀ t ∈ Icc 0 T, M_ehat t =
      ∫ s in (0 : ℝ)..t, ((A s - K s * C s) * M_ehat s + M_ehat s * (A s + B s * L s)ᵀ) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hrhs_int : IntervalIntegrable
        (fun s ↦ (A s - K s * C s) * M_ehat s + M_ehat s * (A s + B s * L s)ᵀ) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      exact (integrableOn_matrix_mul_continuousOn_kb (hAKC_int.mono_set hsub)
          (hM_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hM_cont.mono hsub)
          (integrableOn_transpose_kb (hABL_int.mono_set hsub)))
    ext i r
    have hsub_eq := hE_ito.vecCrossMoment_sub_apply hW_cont hW_orth hδxhat_ito t.toNNReal i r
    rw [vecCrossMoment_zero_right, Matrix.zero_apply, sub_zero] at hsub_eq
    have hint_coe := setIntegral_Ioc_coe_nnvolume
      (fun u ↦ ((A u - K u * C u) * M_ehat u + M_ehat u * (A u + B u * L u)ᵀ) i r) t.toNNReal
    rw [hcoe] at hint_coe
    rw [matrix_intervalIntegral_apply hrhs_int i r, ← hint_coe]
    change vecCrossMoment P (E_nn t.toNNReal) (Xhat_nn t.toNNReal) i r = _
    rw [hsub_eq]
    refine setIntegral_congr_ae measurableSet_Ioc
      ((ha_e_eq.and ha_hat_eq).mono fun s ⟨hae, hahat⟩ hs ↦ ?_)
    have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.mpr hs.2).trans (by rw [hcoe]; exact ht.2)
    have hs_mem : (s : ℝ) ∈ Icc 0 T := ⟨s.coe_nonneg, hsT⟩
    have hE_lp : MemLp (E_nn s) 2 P := hE_ito.memLp s
    have hhat_lp : MemLp (Xhat_nn s) 2 P := hδxhat_ito.memLp s
    have hae_s : a_e s = fun ω ↦ WithLp.toLp 2 ((A (s : ℝ) - K (s : ℝ) * C (s : ℝ)) *ᵥ
        (E_nn s ω).ofLp) := funext (hae hsT)
    have hahat_s : a_hat s = (fun ω ↦ WithLp.toLp 2 ((A (s : ℝ) + B (s : ℝ) * L (s : ℝ)) *ᵥ
        (Xhat_nn s ω).ofLp)) - (fun ω ↦ WithLp.toLp 2 ((K (s : ℝ) * C (s : ℝ)) *ᵥ
        (E_nn s ω).ofLp)) := by
      ext ω j
      rw [hahat hsT ω]
      have halg : A (s : ℝ) *ᵥ δxhat (s : ℝ) ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat (s : ℝ) ω) +
          K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx (s : ℝ) ω - δxhat (s : ℝ) ω)) =
          (A (s : ℝ) + B (s : ℝ) * L (s : ℝ)) *ᵥ δxhat (s : ℝ) ω -
            (K (s : ℝ) * C (s : ℝ)) *ᵥ (δxhat (s : ℝ) ω - δx (s : ℝ) ω) := by
        simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
        abel
      exact congrFun halg j
    have h1 : vecCrossMoment P (E_nn s) (a_hat s) =
        M_ehat (s : ℝ) * (A (s : ℝ) + B (s : ℝ) * L (s : ℝ))ᵀ -
          P_cov (s : ℝ) * (C (s : ℝ))ᵀ * (K (s : ℝ))ᵀ := by
      rw [hahat_s, vecCrossMoment_sub_right hE_lp
        (memLp_two_euclidean_iff.mpr (memLp_mulVec _ (memLp_two_euclidean_iff.mp hhat_lp)))
        (memLp_two_euclidean_iff.mpr (memLp_mulVec _ (memLp_two_euclidean_iff.mp hE_lp)))]
      have hm₁ := vecCrossMoment_mulVec (1 : Matrix (Fin n) (Fin n) ℝ)
        (A (s : ℝ) + B (s : ℝ) * L (s : ℝ)) hE_lp hhat_lp
      have hm₂ := vecCrossMoment_mulVec (1 : Matrix (Fin n) (Fin n) ℝ)
        (K (s : ℝ) * C (s : ℝ)) hE_lp hE_lp
      simp only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul] at hm₁ hm₂
      rw [hm₁, hm₂, show vecCrossMoment P (E_nn s) (Xhat_nn s) = M_ehat (s : ℝ) by
          simp [M_ehat, Real.toNNReal_coe],
        show vecCrossMoment P (E_nn s) (E_nn s) = P_cov (s : ℝ) by
          simpa [E_cov, Real.toNNReal_coe] using hE_eq_P hs_mem,
        transpose_mul, ← Matrix.mul_assoc]
    have h2 : vecCrossMoment P (a_e s) (Xhat_nn s) =
        (A (s : ℝ) - K (s : ℝ) * C (s : ℝ)) * M_ehat (s : ℝ) := by
      rw [hae_s]
      have hm := vecCrossMoment_mulVec (A (s : ℝ) - K (s : ℝ) * C (s : ℝ))
        (1 : Matrix (Fin n) (Fin n) ℝ) hE_lp hhat_lp
      simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, transpose_one, Matrix.mul_one, M_ehat,
        Real.toNNReal_coe] using hm
    have hdiff_sum : (∑ ch : Fin k ⊕ Fin p,
        vecCrossMoment P (b_e ch s) (linFilterNoiseCol K H ch s) i r) =
        (P_cov (s : ℝ) * (C (s : ℝ))ᵀ * (K (s : ℝ))ᵀ) i r := by
      rw [Fintype.sum_sum_type]
      have hinl : (∑ j : Fin k,
          vecCrossMoment P (b_e (Sum.inl j) s)
            (linFilterNoiseCol (k := k) K H (Sum.inl j) s) i r) = 0 := by
        simp [linFilterNoiseCol_inl]
      have hinr : (∑ l : Fin p,
          vecCrossMoment P (b_e (Sum.inr l) s)
            (linFilterNoiseCol (k := k) K H (Sum.inr l) s) i r) =
          (K (s : ℝ) * H (s : ℝ) * (K (s : ℝ) * H (s : ℝ))ᵀ) i r := by
        simp only [b_e, Pi.sub_apply, linFilterNoiseCol_inr, linStateNoiseCol_inr, sub_zero,
          vecCrossMoment_const, Matrix.vecMulVec_apply, Matrix.mul_apply,
          Matrix.transpose_apply]
      have hKH_cancel : K (s : ℝ) * H (s : ℝ) * (K (s : ℝ) * H (s : ℝ))ᵀ =
          P_cov (s : ℝ) * (C (s : ℝ))ᵀ * (K (s : ℝ))ᵀ := by
        rw [transpose_mul, Matrix.mul_assoc (K (s : ℝ)) (H (s : ℝ)),
          ← Matrix.mul_assoc (H (s : ℝ)), ← Matrix.mul_assoc (K (s : ℝ)),
          kalmanGain_mul_obsCov (P := P_cov (s : ℝ)) (C := C (s : ℝ)) (hH_unit (s : ℝ) hs_mem)]
      rw [hinl, zero_add, hinr, hKH_cancel]
    rw [congrFun (congrFun h1 i) r, congrFun (congrFun h2 i) r, hdiff_sum]
    simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hM_zero := sylvester_zero_of_integral (M := M_ehat) hAKC_int hABL_int hM_cont hM_syl
  let Sgm_est : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ vecCrossMoment P (Xhat_nn t.toNNReal) (Xhat_nn t.toNNReal)
  have hSgm_est_cont : ContinuousOn Sgm_est (Icc 0 T) :=
    ((hδxhat_ito.continuous_vecCrossMoment hW_cont hW_orth hδxhat_ito).comp
      continuous_real_toNNReal).continuousOn
  have hSgm_L_cont : ContinuousOn Sgm_L (Icc 0 T) := by
    have h := hSgm.1.continuousOn; rwa [uIcc_of_le hT] at h
  have hPΨP_int : IntegrableOn (fun s ↦ P_cov s * Ψ s * P_cov s) (Icc 0 T) :=
    hPΨP_cont.integrableOn_compact isCompact_Icc
  have hSgm_est_lyap : ∀ t ∈ Icc 0 T, Sgm_est t =
      0 + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s + B s * L s) (P_cov s * Ψ s * P_cov s)
        (Sgm_est s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hrhs_int : IntervalIntegrable
        (fun s ↦ lyapunovRHS (A s + B s * L s) (P_cov s * Ψ s * P_cov s) (Sgm_est s))
        volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      exact ((integrableOn_matrix_mul_continuousOn_kb (hABL_int.mono_set hsub)
          (hSgm_est_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hSgm_est_cont.mono hsub)
          (integrableOn_transpose_kb (hABL_int.mono_set hsub)))).add
        (hPΨP_int.mono_set hsub)
    rw [zero_add]
    ext i r
    have hsub_eq := hδxhat_ito.vecCrossMoment_sub_apply hW_cont hW_orth hδxhat_ito t.toNNReal i r
    rw [vecCrossMoment_zero_left, Matrix.zero_apply, sub_zero] at hsub_eq
    have hint_coe := setIntegral_Ioc_coe_nnvolume
      (fun u ↦ lyapunovRHS (A u + B u * L u) (P_cov u * Ψ u * P_cov u) (Sgm_est u) i r)
      t.toNNReal
    rw [hcoe] at hint_coe
    rw [matrix_intervalIntegral_apply hrhs_int i r, ← hint_coe]
    change vecCrossMoment P (Xhat_nn t.toNNReal) (Xhat_nn t.toNNReal) i r = _
    rw [hsub_eq]
    refine setIntegral_congr_ae measurableSet_Ioc (ha_hat_eq.mono fun s hahat hs ↦ ?_)
    have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.mpr hs.2).trans (by rw [hcoe]; exact ht.2)
    have hs_mem : (s : ℝ) ∈ Icc 0 T := ⟨s.coe_nonneg, hsT⟩
    have hE_lp : MemLp (E_nn s) 2 P := hE_ito.memLp s
    have hhat_lp : MemLp (Xhat_nn s) 2 P := hδxhat_ito.memLp s
    have hahat_s : a_hat s = (fun ω ↦ WithLp.toLp 2 ((A (s : ℝ) + B (s : ℝ) * L (s : ℝ)) *ᵥ
        (Xhat_nn s ω).ofLp)) - (fun ω ↦ WithLp.toLp 2 ((K (s : ℝ) * C (s : ℝ)) *ᵥ
        (E_nn s ω).ofLp)) := by
      ext ω j
      rw [hahat hsT ω]
      have halg : A (s : ℝ) *ᵥ δxhat (s : ℝ) ω + B (s : ℝ) *ᵥ (L (s : ℝ) *ᵥ δxhat (s : ℝ) ω) +
          K (s : ℝ) *ᵥ (C (s : ℝ) *ᵥ (δx (s : ℝ) ω - δxhat (s : ℝ) ω)) =
          (A (s : ℝ) + B (s : ℝ) * L (s : ℝ)) *ᵥ δxhat (s : ℝ) ω -
            (K (s : ℝ) * C (s : ℝ)) *ᵥ (δxhat (s : ℝ) ω - δx (s : ℝ) ω) := by
        simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
        abel
      exact congrFun halg j
    have hM_s : vecCrossMoment P (E_nn s) (Xhat_nn s) = 0 := by
      simpa only [M_ehat, Real.toNNReal_coe] using hM_zero (s : ℝ) hs_mem
    have hM_s_tr : vecCrossMoment P (Xhat_nn s) (E_nn s) = 0 := by
      rw [← vecCrossMoment_transpose, hM_s, transpose_zero]
    have h1 : vecCrossMoment P (Xhat_nn s) (a_hat s) =
        Sgm_est (s : ℝ) * (A (s : ℝ) + B (s : ℝ) * L (s : ℝ))ᵀ := by
      rw [hahat_s, vecCrossMoment_sub_right hhat_lp
        (memLp_two_euclidean_iff.mpr (memLp_mulVec _ (memLp_two_euclidean_iff.mp hhat_lp)))
        (memLp_two_euclidean_iff.mpr (memLp_mulVec _ (memLp_two_euclidean_iff.mp hE_lp)))]
      have hm₁ := vecCrossMoment_mulVec (1 : Matrix (Fin n) (Fin n) ℝ)
        (A (s : ℝ) + B (s : ℝ) * L (s : ℝ)) hhat_lp hhat_lp
      have hm₂ := vecCrossMoment_mulVec (1 : Matrix (Fin n) (Fin n) ℝ)
        (K (s : ℝ) * C (s : ℝ)) hhat_lp hE_lp
      simp only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul] at hm₁ hm₂
      rw [hm₁, hm₂, hM_s_tr, Matrix.zero_mul, sub_zero]
      simp [Sgm_est, Real.toNNReal_coe]
    have h2 : vecCrossMoment P (a_hat s) (Xhat_nn s) =
        (A (s : ℝ) + B (s : ℝ) * L (s : ℝ)) * Sgm_est (s : ℝ) := by
      rw [← vecCrossMoment_transpose, h1, transpose_mul, transpose_transpose,
        isSymm_vecCrossMoment_self]
    have hdiff_sum : (∑ ch : Fin k ⊕ Fin p,
        vecCrossMoment P (linFilterNoiseCol K H ch s) (linFilterNoiseCol K H ch s) i r) =
        (P_cov (s : ℝ) * Ψ (s : ℝ) * P_cov (s : ℝ)) i r := by
      rw [Fintype.sum_sum_type]
      have hinl : (∑ j : Fin k, vecCrossMoment P (linFilterNoiseCol (k := k) K H (Sum.inl j) s)
          (linFilterNoiseCol (k := k) K H (Sum.inl j) s) i r) = 0 := by
        simp [linFilterNoiseCol_inl]
      have hinr : (∑ l : Fin p,
          vecCrossMoment P (linFilterNoiseCol (k := k) K H (Sum.inr l) s)
          (linFilterNoiseCol (k := k) K H (Sum.inr l) s) i r) =
          (K (s : ℝ) * H (s : ℝ) * (K (s : ℝ) * H (s : ℝ))ᵀ) i r := by
        simp only [linFilterNoiseCol_inr, vecCrossMoment_const, Matrix.vecMulVec_apply,
          Matrix.mul_apply, Matrix.transpose_apply]
      rw [hinl, zero_add, hinr, hKHHTKT_eq (s : ℝ) hs_mem]
    rw [congrFun (congrFun h1 i) r, congrFun (congrFun h2 i) r, hdiff_sum]
    simp only [lyapunovRHS_apply]; ring
  have hSgm_eq : EqOn Sgm_est Sgm_L (Icc 0 T) :=
    eqOn_of_lyapunov_integral hT hABL_int hPΨP_int hSgm_est_cont hSgm_L_cont hSgm_est_lyap
      (fun t ht ↦ by simpa only [Ψ, Matrix.mul_assoc] using hSgm.2.2 t ht)
  intro t ht
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
  obtain ⟨hmx, hmhat⟩ := hmean_zero t ht
  have hx_lp : ∀ i, MemLp (fun ω ↦ δx t ω i) 2 P := by
    intro i; simpa only [X_nn, hcoe] using (hδx_ito i).memLp_X t.toNNReal
  have hhat_lp : ∀ i, MemLp (fun ω ↦ δxhat t ω i) 2 P := by
    intro i; simpa only [Xhat_nn, hcoe] using (hδxhat_ito i).memLp_X t.toNNReal
  have he_lp : ∀ i, MemLp (fun ω ↦ (δxhat t ω - δx t ω) i) 2 P :=
    fun i ↦ (hhat_lp i).sub (hx_lp i)
  have hme : vecMean P (fun ω ↦ δxhat t ω - δx t ω) = 0 := by
    rw [vecMean_sub (fun i ↦ (hhat_lp i).integrable one_le_two)
      (fun i ↦ (hx_lp i).integrable one_le_two), hmhat, hmx, sub_zero]
  have hE_t_eq : (fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω)) = E_nn t.toNNReal := by
    ext ω i; simp [E_nn, Xhat_nn, X_nn, hcoe]
  have horth_t : vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω))
      (fun ω ↦ WithLp.toLp 2 (δxhat t ω)) = 0 := by
    rw [hE_t_eq]
    simpa only [M_ehat, Xhat_nn, hcoe] using hM_zero t ht
  have hcov_e : vecCov P (fun ω ↦ δxhat t ω - δx t ω) = P_cov t := by
    rw [vecCov_eq_vecCrossMoment_of_vecMean_zero he_lp hme, hE_t_eq]
    exact hE_eq_P ht
  have hcov_hat : vecCov P (δxhat t) = Sgm_L t := by
    rw [vecCov_eq_vecCrossMoment_of_vecMean_zero hhat_lp hmhat]
    simpa only [Sgm_est, Xhat_nn, hcoe] using hSgm_eq ht
  have hcov_x : vecCov P (δx t) = Sgm_L t + P_cov t := by
    rw [vecCov_eq_vecCrossMoment_of_vecMean_zero hx_lp hmx]
    let X_t : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (δx t ω)
    let Xhat_t : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (δxhat t ω)
    let E_t : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω)
    have hX_eq : X_t = Xhat_t - E_t := by ext ω i; simp [X_t, Xhat_t, E_t]
    have hhat_euc : MemLp Xhat_t 2 P := memLp_two_euclidean_iff.mpr hhat_lp
    have he_euc : MemLp E_t 2 P := memLp_two_euclidean_iff.mpr he_lp
    have horth_tr : vecCrossMoment P Xhat_t E_t = 0 := by
      rw [← vecCrossMoment_transpose, horth_t, transpose_zero]
    calc vecCrossMoment P X_t X_t = vecCrossMoment P (Xhat_t - E_t) (Xhat_t - E_t) := by rw [hX_eq]
      _ = vecCrossMoment P Xhat_t Xhat_t - vecCrossMoment P Xhat_t E_t -
          (vecCrossMoment P E_t Xhat_t - vecCrossMoment P E_t E_t) := by
          rw [vecCrossMoment_sub_left hhat_euc he_euc (hhat_euc.sub he_euc),
            vecCrossMoment_sub_right hhat_euc hhat_euc he_euc,
            vecCrossMoment_sub_right he_euc hhat_euc he_euc]
      _ = Sgm_L t + P_cov t := by
          rw [horth_t, horth_tr, sub_zero, zero_sub, sub_neg_eq_add,
            ← vecCov_eq_vecCrossMoment_of_vecMean_zero hhat_lp hmhat, hcov_hat,
            ← vecCov_eq_vecCrossMoment_of_vecMean_zero he_lp hme, hcov_e]
  exact ⟨⟨hmx, hmhat⟩, hcov_e, horth_t, ⟨hcov_hat, hcov_x⟩⟩

end RepairedKalmanBucy

end Papers.arxiv_2603_04994

end
