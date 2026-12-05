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

public import Papers.arxiv_2603_04994.LinearizedKalmanBucy

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Kalman–Bucy Projection Orthogonality and LQG Cost Identity

This module establishes the second-moment projection orthogonality and exact LQG cost
equivalence for the linearized Kalman–Bucy filter under standard Lean axioms:

1. **Error Covariance and Projection Orthogonality (`\label{re:lien_KF}`)**:
   Zero-mean propagation, error covariance $\mathrm{Cov}(\delta\hat{x}_t - \delta x_t) = P(t)$,
   and projection orthogonality
   $\mathbb{E}[(\delta\hat{x}_t - \delta x_t)\,\delta\hat{x}_t^\top] = 0$.
2. **Exact LQG Cost Identity**:
   Proof of `lqgExpectedCost P cost T δx (fun t ω ↦ L t *ᵥ δxhat t ω) = deltaJ cost T L P Sgm_L`
   ($\Delta J(u^{\mathrm{ol}}, L) = \mathbb{J}^{\mathrm{lq}}(L\,\delta\hat{x})$).

## Main declarations

- `Papers.«arxiv-2603.04994».repairedKalmanBucy_moments_and_orthogonality`,
  `Papers.«arxiv-2603.04994».lqgExpectedCost_eq_deltaJ`.

## Source correspondence

- `arXiv:2603.04994v1`, Methods, Remark 4 and lines 518–521
  ($\Delta J(u^{\mathrm{ol}}, L) = \mathbb{J}^{\mathrm{lq}}(L\,\delta\hat{x})$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal ENNReal Topology InnerProductSpace


section KalmanBucyEquivalence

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


/-- **Kalman–Bucy moments and projection orthogonality** for the repaired linearized
state-estimator system under linear feedback $\delta u_t = L(t)\,\delta\hat{x}_t$. -/
theorem repairedKalmanBucy_moments_and_orthogonality {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m p k : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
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
    {δx δxhat : ℝ → Ω → Fin n → ℝ} {δy : ℝ≥0 → Ω → Fin p → ℝ}
    (hsol : IsLinearizedStateObsSol A B C G H ℱ W P hW δx₀
      (fun s ↦ δx (s : ℝ)) δy (fun s ω ↦ L (s : ℝ) *ᵥ δxhat (s : ℝ) ω))
    (hfilt : IsRepairedKalmanBucyFilter A B C H
      (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) ℱ W P hW
      (fun s ↦ δx (s : ℝ)) (fun s ω ↦ L (s : ℝ) *ᵥ δxhat (s : ℝ) ω)
      (fun s ↦ δxhat (s : ℝ))) :
    ∀ t ∈ Icc 0 T,
      (vecMean P (δx t) = 0 ∧ vecMean P (δxhat t) = 0) ∧
      vecCov P (fun ω ↦ δxhat t ω - δx t ω) = P_cov t ∧
      vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω))
        (fun ω ↦ WithLp.toLp 2 (δxhat t ω)) = 0 ∧
      (vecCov P (δxhat t) = Sgm_L t ∧ vecCov P (δx t) = Sgm_L t + P_cov t) :=
  repairedKalmanBucy_moments_on_Icc hW_cont hsol.1 hT hA hB hC hG hH hH_unit hL hP₀_symm
    hP_ric hSgm hδx₀_mean hδx₀_cov hsol.2.1 hfilt
    (.of_forall fun _ _ _ ↦ rfl) (.of_forall fun _ _ _ ↦ rfl)

theorem memLp_horizonMeasure_of_isMultiItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → Ω → ℝ} {X₀ : Ω → ℝ}
    {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW (fun s ↦ x (s : ℝ)) X₀ a b) :
    MemLp (Function.uncurry x) 2 ((horizonMeasure T).prod P) := by
  let T_nn : ℝ≥0 := ⟨T, hT⟩
  have hmem_nn : MemLp (fun p : ℝ≥0 × Ω ↦ x (p.1 : ℝ) p.2) 2 ((timeMeasure T_nn).prod P) :=
    hX.memLp_timeMeasure hW_cont T_nn
  have he_nn : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hmap_time : (timeMeasure T_nn).map ((↑) : ℝ≥0 → ℝ) = horizonMeasure T := by
    ext s hs
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs, timeMeasure_eq_nnvolume_restrict,
      Measure.restrict_apply (NNReal.continuous_coe.measurable hs), nnvolume_apply,
      horizonMeasure_def, ← restrict_Ioc_eq_restrict_Icc, Measure.restrict_apply hs]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, T_nn]
    constructor
    · rintro ⟨u, ⟨hus, hu0, huT⟩, rfl⟩
      exact ⟨hus, NNReal.coe_pos.mpr hu0, huT⟩
    · rintro ⟨hrs, hr0, hrT⟩
      exact ⟨⟨r, hr0.le⟩, ⟨hrs, hr0, hrT⟩, rfl⟩
  let φ : ℝ≥0 × Ω → ℝ × Ω := Prod.map ((↑) : ℝ≥0 → ℝ) id
  have hmp₁ : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T_nn) (horizonMeasure T) :=
    ⟨NNReal.continuous_coe.measurable, hmap_time⟩
  have hmp : MeasurePreserving φ ((timeMeasure T_nn).prod P) ((horizonMeasure T).prod P) :=
    hmp₁.prod (MeasurePreserving.id P)
  have hcomp : (Function.uncurry x) ∘ φ = fun p : ℝ≥0 × Ω ↦ x (p.1 : ℝ) p.2 := rfl
  let emb : MeasurableEmbedding φ := he_nn.prodMap MeasurableEmbedding.id
  have hae_meas : AEStronglyMeasurable (Function.uncurry x) ((horizonMeasure T).prod P) := by
    rw [← hmp.map_eq]
    exact emb.aestronglyMeasurable_map_iff.mpr hmem_nn.aestronglyMeasurable
  rw [← hmp.map_eq]
  rw [memLp_map_measure_iff (by rwa [hmp.map_eq]) hmp.measurable.aemeasurable, hcomp]
  exact hmem_nn

private def homogeneousBolzaCost {n m : ℕ} (cost : QuadraticBolzaCost n m) :
    QuadraticBolzaCost n m where
  R := cost.R
  Q := cost.Q
  q := 0
  r := 0
  Q_ψ := cost.Q_ψ
  q_ψ := 0

private lemma lqgPathCost_eq_homogeneous_pathCost {n m : ℕ} (cost : QuadraticBolzaCost n m)
    (T : ℝ) (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) :
    lqgPathCost cost T δx δu = (homogeneousBolzaCost cost).pathCost T δx δu := by
  rw [lqgPathCost_def, QuadraticBolzaCost.pathCost_def, QuadraticBolzaCost.terminalCost_def]
  simp [homogeneousBolzaCost]

private lemma isRegularOn_homogeneousBolzaCost {n m : ℕ} {cost : QuadraticBolzaCost n m}
    {T : ℝ} (hcost : cost.IsRegularOn T) : (homogeneousBolzaCost cost).IsRegularOn T :=
  ⟨hcost.1, hcost.2.1, continuousOn_const, continuousOn_const, hcost.2.2.2.2.1, hcost.2.2.2.2.2⟩

/-- **Repaired LQG Cost Identity**: under the repaired linearized Kalman–Bucy filter
(`IsRepairedKalmanBucyFilter`), the expected quadratic LQG cost under feedback
$\delta u_t = L(t)\,\delta\hat{x}_t$ equals $\Delta J(\mathrm{cost}, T, L, P_{\mathrm{cov}},
\Sigma_L)$ identically. -/
theorem lqgExpectedCost_eq_deltaJ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m p k : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    {cost : QuadraticBolzaCost n m} {T : ℝ} (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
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
    {δx δxhat : ℝ → Ω → Fin n → ℝ} {δy : ℝ≥0 → Ω → Fin p → ℝ}
    (hsol : IsLinearizedStateObsSol A B C G H ℱ W P hW δx₀
      (fun s ↦ δx (s : ℝ)) δy (fun s ω ↦ L (s : ℝ) *ᵥ δxhat (s : ℝ) ω))
    (hfilt : IsRepairedKalmanBucyFilter A B C H
      (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) ℱ W P hW
      (fun s ↦ δx (s : ℝ)) (fun s ω ↦ L (s : ℝ) *ᵥ δxhat (s : ℝ) ω)
      (fun s ↦ δxhat (s : ℝ))) :
    lqgExpectedCost P cost T δx (fun t ω ↦ L t *ᵥ δxhat t ω) =
      deltaJ cost T L P_cov Sgm_L := by
  have hmom := repairedKalmanBucy_moments_and_orthogonality hW_cont hT hA hB hC hG hH hH_unit
    hL hP₀_symm hP_ric hSgm hδx₀_mean hδx₀_cov hsol hfilt
  have hx_prod : ∀ i : Fin n,
      MemLp (fun q : ℝ × Ω ↦ δx q.1 q.2 i) 2 ((horizonMeasure T).prod P) := by
    intro i
    exact memLp_horizonMeasure_of_isMultiItoProcess hW_cont hT (x := fun t ω ↦ δx t ω i)
      (hsol.2.1 i)
  have hhat_prod : ∀ i : Fin n,
      MemLp (fun q : ℝ × Ω ↦ δxhat q.1 q.2 i) 2 ((horizonMeasure T).prod P) := by
    intro i
    exact memLp_horizonMeasure_of_isMultiItoProcess hW_cont hT (x := fun t ω ↦ δxhat t ω i)
      (hfilt i)
  have hx_T : ∀ i : Fin n, MemLp (fun ω ↦ δx T ω i) 2 P := by
    intro i
    exact (hsol.2.1 i).memLp_X ⟨T, hT⟩
  have hP_cont : ContinuousOn P_cov (Icc 0 T) := by
    have h := hP_ric.1.continuousOn; rwa [uIcc_of_le hT] at h
  have hSgm_cont : ContinuousOn Sgm_L (Icc 0 T) := by
    have h := hSgm.1.continuousOn; rwa [uIcc_of_le hT] at h
  obtain ⟨M_bdd, hM_bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hSgm_cont
  have hhat_bdd : ∃ C_bdd : ℝ, ∀ t ∈ Icc 0 T, ∀ i : Fin n,
      Integrable (fun ω ↦ (δxhat t ω i) ^ 2) P ∧ ∫ ω, (δxhat t ω i) ^ 2 ∂P ≤ C_bdd := by
    refine ⟨max 0 M_bdd, fun t ht i ↦ ?_⟩
    have hm := (hmom t ht).1.2
    have hcov := (hmom t ht).2.2.2.1
    have hhat_lp_t : ∀ j, MemLp (fun ω ↦ δxhat t ω j) 2 P := by
      intro j
      simpa only [Real.coe_toNNReal t ht.1] using (hfilt j).memLp_X t.toNNReal
    refine ⟨(hhat_lp_t i).integrable_sq, ?_⟩
    have heq_sq : ∫ ω, (δxhat t ω i) ^ 2 ∂P = Sgm_L t i i := by
      have h1 := congrFun (congrFun (vecCov_eq_vecCrossMoment_of_vecMean_zero hhat_lp_t hm) i) i
      rw [hcov] at h1
      simpa only [vecCrossMoment_apply, sq] using h1.symm
    rw [heq_sq]
    have hle_norm : Sgm_L t i i ≤ ‖Sgm_L t‖ := by
      have hle : |Sgm_L t i i| ≤ ‖Sgm_L t‖ := by
        simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (Sgm_L t)
      exact (le_abs_self _).trans hle
    exact hle_norm.trans ((hM_bdd t ht).trans (le_max_right 0 M_bdd))
  obtain ⟨C_bdd, hC_bdd⟩ := hhat_bdd
  have hpath_eq : lqgExpectedCost P cost T δx (fun t ω ↦ L t *ᵥ δxhat t ω) =
      ∫ ω, (homogeneousBolzaCost cost).pathCost T (fun t ↦ δx t ω)
        (fun t ↦ affineControlLaw 0 L 0 δxhat t ω) ∂P := by
    rw [lqgExpectedCost_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [lqgPathCost_eq_homogeneous_pathCost]
    congr 1; ext t i; rw [affineControlLaw_apply]; simp
  have h0_ol : MemOpenLoopL2 T (0 : ℝ → Fin m → ℝ) := fun _ ↦ MemLp.zero
  have h0_cont : ContinuousOn (0 : ℝ → Fin n → ℝ) (Icc 0 T) := continuousOn_const
  rw [hpath_eq, expected_pathCost_affineControlLaw_eq_of_bddSecondMoment hT
    (isRegularOn_homogeneousBolzaCost hcost) h0_ol hL h0_cont hx_T hx_prod hhat_prod C_bdd hC_bdd]
  have hquad_eq : quadraticMomentCost (homogeneousBolzaCost cost) T 0 L 0
      (fun t ↦ vecMean P (δx t)) (fun t ↦ vecMean P (δxhat t))
      (fun t ↦ vecCov P (δx t)) (fun t ↦ vecCov P (δxhat t)) =
      statLinApproxCost (homogeneousBolzaCost cost) T 0 0 L P_cov Sgm_L := by
    rw [quadraticMomentCost_def, statLinApproxCost_def]
    simp only [homogeneousBolzaCost, zero_dotProduct, add_zero]
    have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    rw [(hmom T hT_mem).1.1, (hmom T hT_mem).2.2.2.2, add_comm (Sgm_L T) (P_cov T)]
    congr 1
    · simp [add_comm]
    refine intervalIntegral.integral_congr (E := ℝ) fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    rw [(hmom t ht).1.1, (hmom t ht).1.2, (hmom t ht).2.2.2.1, (hmom t ht).2.2.2.2]
    simp [add_comm]
  rw [hquad_eq, statLinApproxCost_eq_pathCost_add_deltaJ
    (m_ol := (0 : ℝ → Fin n → ℝ)) (u_ol := (0 : ℝ → Fin m → ℝ))
    hT (isRegularOn_homogeneousBolzaCost hcost) h0_ol hL h0_cont hP_cont hSgm_cont]
  have hp0 : (homogeneousBolzaCost cost).pathCost T
      (0 : ℝ → Fin n → ℝ) (0 : ℝ → Fin m → ℝ) = 0 := by
    rw [QuadraticBolzaCost.pathCost_def, QuadraticBolzaCost.terminalCost_def]
    simp only [QuadraticBolzaCost.runningCost_def, homogeneousBolzaCost, Pi.zero_apply,
      Matrix.mulVec_zero, dotProduct_zero, add_zero, intervalIntegral.integral_zero]
  have hdelta_eq : deltaJ (homogeneousBolzaCost cost) T L P_cov Sgm_L =
      deltaJ cost T L P_cov Sgm_L := by
    simp [deltaJ_def, homogeneousBolzaCost]
  rw [hp0, zero_add, hdelta_eq]


end KalmanBucyEquivalence

end Papers.arxiv_2603_04994
