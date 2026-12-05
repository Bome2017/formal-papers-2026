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
# Innovation Typo Analysis for the Linearized Kalman–Bucy Equation

This module formalizes under standard Lean axioms an analysis of the innovation term in
equation `\label{eq:KB}` of `arXiv:2603.04994v1` (Methods, lines 511–513):

- `IsLiteralKalmanBucyFilter`: the literal equation
  $d\delta\hat{x}_t = (A(t)\delta\hat{x}_t + B(t)\delta u_t)\,dt +
    K(t)(d\delta y_t - C(t)\delta x_t\,dt)$
  in which $C(t)\delta x_t\,dt$ appears instead of $C(t)\delta\hat{x}_t\,dt$.
- `literalKalmanBucy_counterexample_on_gaussWiener`: an explicit 1D linear-Gaussian system on
  `GaussWienerSpace 1 1 1` satisfying Hypothesis `(H)` and invertible observation diffusion
  where `deltaJ ≤ 5 / 9 < 1 ≤ lqgExpectedCost` and projection orthogonality fails strictly.

## Main declarations

- `Papers.«arxiv-2603.04994».IsLiteralKalmanBucyFilter`,
  `Papers.«arxiv-2603.04994».literalKalmanBucy_counterexample_on_gaussWiener`.

## Source correspondence

- `arXiv:2603.04994v1`, Methods, linearized Kalman–Bucy filter equation (lines 511–513),
  contrasted with the non-linearized Kalman–Bucy filter equation in Remark 1 (line 221).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal ENNReal Topology InnerProductSpace


section Helpers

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


end Helpers

/-! ### 4. Innovation Typo Analysis for Equation `(eq:KB)` -/

section LiteralKalmanBucyCounterexample

/-- Literal transcription of the linearized filter equation subtracting $C(t)\,\delta x_t\,dt$
instead of $C(t)\,\delta\hat{x}_t\,dt$:
$$d\delta\hat{x}_t = \bigl(A(t)\,\delta\hat{x}_t + B(t)\,\delta u_t\bigr)\,dt +
  K(t)\,\bigl(d\delta y_t - C(t)\,\delta x_t\,dt\bigr), \qquad \delta\hat{x}_0 = 0.$$
Substituting $d\delta y_t = C(t)\,\delta x_t\,dt + H(t)\,dv_t$ cancels $C(t)\,\delta x_t\,dt$
identically, leaving the open-loop noise-driven equation
$d\delta\hat{x}_t = (A(t)\,\delta\hat{x}_t + B(t)\,\delta u_t)\,dt + K(t) H(t)\,dv_t$. -/
def IsLiteralKalmanBucyFilter {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (H : ℝ → Matrix (Fin p) (Fin p) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (δu : ℝ≥0 → Ω → Fin m → ℝ) (δxhat : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW
    (fun t ω ↦ WithLp.toLp 2 (δxhat t ω))
    0
    (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ δu s ω))
    (linFilterNoiseCol K H)

theorem isLiteralKalmanBucyFilter_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (H : ℝ → Matrix (Fin p) (Fin p) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (δu : ℝ≥0 → Ω → Fin m → ℝ) (δxhat : ℝ≥0 → Ω → Fin n → ℝ) :
    IsLiteralKalmanBucyFilter A B H K ℱ W P hW δu δxhat =
      IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ WithLp.toLp 2 (δxhat t ω))
        0
        (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ δu s ω))
        (linFilterNoiseCol K H) := rfl

@[simp, grind =]
theorem isLiteralKalmanBucyFilter_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {H : ℝ → Matrix (Fin p) (Fin p) ℝ} {K : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    {δu : ℝ≥0 → Ω → Fin m → ℝ} {δxhat : ℝ≥0 → Ω → Fin n → ℝ} :
    IsLiteralKalmanBucyFilter A B H K ℱ W P hW δu δxhat ↔
      IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ WithLp.toLp 2 (δxhat t ω))
        0
        (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat s ω + B (s : ℝ) *ᵥ δu s ω))
        (linFilterNoiseCol K H) := Iff.rfl

private lemma literalKalmanBucy_cost_strict_gt
    {P_meas : Measure (GaussWienerSpace 1 1 1)} [IsProbabilityMeasure P_meas]
    {cost : QuadraticBolzaCost 1 1} {L_ol P_cov Sgm : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    {δx δxhat : ℝ → GaussWienerSpace 1 1 1 → Fin 1 → ℝ}
    (hcost_eq : cost = { R := fun _ ↦ 1, Q := fun _ ↦ 1, q := 0, r := 0, Q_ψ := 1, q_ψ := 0 })
    (hL_eq : ∀ t : ℝ, L_ol t = -1)
    (hP_cov_eq : P_cov = fun _ ↦ 1)
    (hx_mean : ∀ t ∈ Icc (0 : ℝ) 1, vecMean P_meas (δx t) = 0)
    (hmhat_zero : ∀ t : ℝ, 0 ≤ t → vecMean P_meas (δxhat t) = 0)
    (hx_cov : ∀ t ∈ Icc (0 : ℝ) 1,
      vecCov P_meas (δx t) 0 0 =
        Sgm t 0 0 + 1 + (2 * t + 2 * Real.exp (-t) - 2))
    (hhat_cov : ∀ t ∈ Icc (0 : ℝ) 1, vecCov P_meas (δxhat t) = Sgm t)
    (hSgm_cont : ContinuousOn Sgm (Icc 0 1))
    (hx1_lp : ∀ i : Fin 1, MemLp (fun ω ↦ δx 1 ω i) 2 P_meas)
    (hx_prod_lp : ∀ i : Fin 1,
      MemLp (fun p : ℝ × GaussWienerSpace 1 1 1 ↦ δx p.1 p.2 i) 2
        ((horizonMeasure 1).prod P_meas))
    (hhat_prod_lp : ∀ i : Fin 1,
      MemLp (fun p : ℝ × GaussWienerSpace 1 1 1 ↦ δxhat p.1 p.2 i) 2
        ((horizonMeasure 1).prod P_meas))
    (M_sgm : ℝ)
    (hhat_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 1,
      Integrable (fun ω ↦ (δxhat t ω i) ^ 2) P_meas ∧
        ∫ ω, (δxhat t ω i) ^ 2 ∂P_meas ≤ M_sgm) :
    deltaJ cost 1 L_ol P_cov Sgm + 2 * Real.exp (-1) ≤
      lqgExpectedCost P_meas cost 1 δx (fun t ω ↦ L_ol t *ᵥ δxhat t ω) ∧
    lqgExpectedCost P_meas cost 1 δx (fun t ω ↦ L_ol t *ᵥ δxhat t ω) ≠
      deltaJ cost 1 L_ol P_cov Sgm := by
  subst hcost_eq hP_cov_eq
  let cost : QuadraticBolzaCost 1 1 :=
    { R := fun _ ↦ 1, Q := fun _ ↦ 1, q := 0, r := 0, Q_ψ := 1, q_ψ := 0 }
  let P_cov : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hcost_reg : cost.IsRegularOn 1 :=
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ ↦ h1_pd, fun _ _ ↦ h1_pd.posSemidef, h1_pd.posSemidef⟩
  have hL_l2 : MemGainL2 1 L_ol := by
    intro i j; fin_cases i; fin_cases j
    simp only [horizonMeasure_def, Fin.zero_eta, Fin.isValue]
    rw [show (fun t ↦ L_ol t 0 0) = fun _ ↦ (-1 : ℝ) by ext t; simp [hL_eq]]
    exact memLp_const (-1)
  have hexp_cost : lqgExpectedCost P_meas cost 1 δx
      (fun t ω ↦ L_ol t *ᵥ δxhat t ω) =
      quadraticMomentCost cost 1 0 L_ol 0
        (fun t ↦ vecMean P_meas (δx t))
        (fun t ↦ vecMean P_meas (δxhat t))
        (fun t ↦ vecCov P_meas (δx t))
        (fun t ↦ vecCov P_meas (δxhat t)) := by
    have hpath : ∀ ω, lqgPathCost cost 1 (fun t ↦ δx t ω) (fun t ↦ L_ol t *ᵥ δxhat t ω) =
        cost.pathCost 1 (fun t ↦ δx t ω) (fun t ↦ affineControlLaw 0 L_ol 0 δxhat t ω) := by
      intro ω
      simp only [lqgPathCost_def, QuadraticBolzaCost.pathCost_def,
        QuadraticBolzaCost.terminalCost_def, QuadraticBolzaCost.runningCost_def,
        affineControlLaw_def, cost, Pi.zero_apply, zero_dotProduct,
        add_zero, zero_add, sub_zero]
    rw [lqgExpectedCost_def, integral_congr_ae (.of_forall hpath)]
    exact expected_pathCost_affineControlLaw_eq_of_bddSecondMoment hT hcost_reg
      (fun _ ↦ memLp_const 0) hL_l2 continuousOn_const hx1_lp hx_prod_lp hhat_prod_lp
      M_sgm hhat_bdd
  have hcost_lb : deltaJ cost 1 L_ol P_cov Sgm + 2 * Real.exp (-1) ≤
      lqgExpectedCost P_meas cost 1 δx (fun t ω ↦ L_ol t *ᵥ δxhat t ω) := by
    rw [hexp_cost, quadraticMomentCost_def, deltaJ_def]
    simp only [Pi.zero_apply]
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
    rw [hx_mean 1 h1_mem]
    have hterm : (cost.Q_ψ * vecCov P_meas (δx 1)).trace =
        (cost.Q_ψ * (Sgm 1 + P_cov 1)).trace + 2 * Real.exp (-1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, cost, P_cov, Matrix.one_mul, Matrix.add_apply, Matrix.one_apply_eq]
      rw [hx_cov 1 h1_mem]
      ring
    have hint_le : (∫ t in (0 : ℝ)..1, (((L_ol t)ᵀ * cost.R t * L_ol t * Sgm t).trace +
        (cost.Q t * (Sgm t + P_cov t)).trace)) ≤
        ∫ t in (0 : ℝ)..1,
          ((0 + L_ol t *ᵥ (vecMean P_meas (δxhat t) - 0)) ⬝ᵥ
              (cost.R t *ᵥ (0 + L_ol t *ᵥ (vecMean P_meas (δxhat t) - 0))) +
            ((L_ol t)ᵀ * cost.R t * L_ol t * vecCov P_meas (δxhat t)).trace +
            vecMean P_meas (δx t) ⬝ᵥ
              (cost.Q t *ᵥ vecMean P_meas (δx t)) +
            (cost.Q t * vecCov P_meas (δx t)).trace +
            cost.q t ⬝ᵥ vecMean P_meas (δx t) + cost.r t ⬝ᵥ 0 +
            cost.r t ⬝ᵥ (L_ol t *ᵥ (vecMean P_meas (δxhat t) - 0))) := by
      have hint_lhs : IntervalIntegrable
          (fun t ↦ (((L_ol t)ᵀ * cost.R t * L_ol t * Sgm t).trace +
            (cost.Q t * (Sgm t + P_cov t)).trace)) volume 0 1 := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
        have hcont : ContinuousOn (fun t ↦ Sgm t 0 0 + (Sgm t 0 0 + 1)) (Icc 0 1) := by
          have hs0 : ContinuousOn (fun t ↦ Sgm t 0 0) (Icc 0 1) :=
            (matrixEntryCLM (0 : Fin 1) 0).continuous.comp_continuousOn hSgm_cont
          exact hs0.add (hs0.add continuousOn_const)
        refine hcont.integrableOn_Icc.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
        simp [hL_eq, cost, P_cov, Matrix.trace, Matrix.diag_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
      have hint_rhs : IntervalIntegrable
          (fun t ↦ ((0 + L_ol t *ᵥ (vecMean P_meas (δxhat t) - 0)) ⬝ᵥ
              (cost.R t *ᵥ (0 + L_ol t *ᵥ (vecMean P_meas (δxhat t) - 0))) +
            ((L_ol t)ᵀ * cost.R t * L_ol t * vecCov P_meas (δxhat t)).trace +
            vecMean P_meas (δx t) ⬝ᵥ
              (cost.Q t *ᵥ vecMean P_meas (δx t)) +
            (cost.Q t * vecCov P_meas (δx t)).trace +
            cost.q t ⬝ᵥ vecMean P_meas (δx t) + cost.r t ⬝ᵥ 0 +
            cost.r t ⬝ᵥ (L_ol t *ᵥ (vecMean P_meas (δxhat t) - 0))))
          volume 0 1 := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
        have hs0 : ContinuousOn (fun t ↦ Sgm t 0 0) (Icc 0 1) :=
          (matrixEntryCLM (0 : Fin 1) 0).continuous.comp_continuousOn hSgm_cont
        have hcont : ContinuousOn
            (fun t ↦ Sgm t 0 0 + (Sgm t 0 0 + 1 + (2 * t + 2 * Real.exp (-t) - 2)))
            (Icc 0 1) :=
          hs0.add ((hs0.add continuousOn_const).add
            (((continuous_const.mul continuous_id).add
              (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).sub
              continuous_const).continuousOn)
        refine hcont.integrableOn_Icc.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
        rw [hx_mean t ht, hmhat_zero t ht.1, hhat_cov t ht]
        simp only [sub_zero, Matrix.mulVec_zero, add_zero, dotProduct_zero,
          hL_eq, cost, Matrix.trace, Matrix.diag_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, transpose_neg, transpose_one,
          neg_mul, one_mul, neg_neg, Pi.zero_apply]
        rw [hx_cov t ht]
        ring
      refine intervalIntegral.integral_mono_on hT hint_lhs hint_rhs fun t ht ↦ ?_
      rw [hx_mean t ht, hmhat_zero t ht.1, hhat_cov t ht]
      simp only [sub_zero, Matrix.mulVec_zero, add_zero, dotProduct_zero,
        hL_eq, cost, P_cov, Matrix.trace, Matrix.diag_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, transpose_neg, transpose_one,
        neg_mul, one_mul, neg_neg, Matrix.add_apply, Matrix.one_apply_eq, Pi.zero_apply]
      rw [hx_cov t ht]
      have hexp_ge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      linarith
    simp only [zero_dotProduct, dotProduct_zero, add_zero, zero_add] at hterm hint_le ⊢
    linarith
  exact ⟨hcost_lb, fun heq ↦ by
    have hpos : 0 < 2 * Real.exp (-1 : ℝ) := by positivity
    linarith⟩

private lemma literalKalmanBucy_counterexample_moments
    {P_meas : Measure (GaussWienerSpace 1 1 1)} [IsProbabilityMeasure P_meas]
    (hP_meas : P_meas = gaussWienerMeasure 1 1 1)
    {K L_ol P_cov Sgm : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    (hK_eq : ∀ t : ℝ, K t = 1) (hL_eq : ∀ t : ℝ, L_ol t = -1)
    (hP_cov_eq : P_cov = fun _ ↦ 1)
    (hSgm_sol : IsForwardLyapunovSolOn
      (fun t ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * L_ol t)
      (fun t ↦ P_cov t * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ)⁻¹ * 1 * P_cov t) 0 1 Sgm) :
    let ℱ := gaussWienerFiltration 1 1 1
    let W := gaussWienerCoord (k := 1) (p := 1)
    let hW : ∀ c, IsFilteredPreBrownianReal ℱ (W c) P_meas :=
      hP_meas ▸ isFilteredPreBrownianReal_gaussWienerCoord (k := 1) (p := 1)
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let G : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let H : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let δx₀ := gaussInitVec (k := 1) (p := 1) P₀
    ∃ (δx δxhat : ℝ → GaussWienerSpace 1 1 1 → Fin 1 → ℝ)
      (δy : ℝ≥0 → GaussWienerSpace 1 1 1 → Fin 1 → ℝ),
      IsLinearizedStateObsSol A B C G H ℱ W P_meas hW δx₀
        (fun s ↦ δx (↑s : ℝ)) δy (fun s ω ↦ L_ol (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω) ∧
      IsLiteralKalmanBucyFilter A B H K ℱ W P_meas hW
        (fun s ω ↦ L_ol (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω) (fun s ↦ δxhat (↑s : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → vecMean P_meas (δxhat t) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → vecMean P_meas (fun ω ↦ δxhat t ω - δx t ω) = 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        vecCrossMoment P_meas (fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω))
          (fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω)) =
          (1 + 2 * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        vecCrossMoment P_meas (fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω))
          (fun ω ↦ WithLp.toLp 2 (δxhat t ω)) =
          (1 - Real.exp (-t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        vecCrossMoment P_meas (fun ω ↦ WithLp.toLp 2 (δxhat t ω))
          (fun ω ↦ WithLp.toLp 2 (δxhat t ω)) = Sgm t) := by
  intro ℱ W hW A B C G H P₀ δx₀
  have hW_cont : ∀ c, ∀ᵐ ω ∂P_meas, Continuous (fun t ↦ W c t ω) :=
    fun c ↦ Eventually.of_forall (continuous_gaussWienerCoord c)
  have hW_orth : IsCrossOrthogonalBrownian ℱ W P_meas hW := by
    subst hP_meas; exact isCrossOrthogonalBrownian_gaussWienerCoord (n := 1) (k := 1) (p := 1)
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hABL_eq : (fun t ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * L_ol t) =
      fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext t i j; fin_cases i; fin_cases j; simp [hL_eq]
  have hPΨP_eq : (fun t ↦ P_cov t * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ)⁻¹ * 1 * P_cov t) =
      fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext t i j; fin_cases i; fin_cases j; simp [hP_cov_eq]
  let 𝒜_lit : ℝ≥0 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun _ ↦ Matrix.fromBlocks 0 (-1) 0 (-1)
  let σ_lit : (Fin 1 ⊕ Fin 1) → ℝ≥0 → GaussWienerSpace 1 1 1 →
      EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun ch s ω ↦
    WithLp.toLp 2 (Sum.elim (fun i ↦ (linStateNoiseCol G ch s ω).ofLp i)
      (fun i ↦ (linFilterNoiseCol K H ch s ω).ofLp i))
  have hbi0 : BrownianIntegrable ℱ P_meas (0 : ℝ≥0 → GaussWienerSpace 1 1 1 → ℝ) :=
    (brownianIntegrable_const_iff (P := P_meas)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hbi1 : BrownianIntegrable ℱ P_meas (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P_meas)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hσ_bi : ∀ ch r, BrownianIntegrable ℱ P_meas (fun s ω ↦ (σ_lit ch s ω).ofLp r) := by
    rintro (j | l) (i | i) <;> fin_cases i
    · fin_cases j; exact hbi1
    · exact hbi0
    · exact hbi0
    · fin_cases l; simpa only [σ_lit, Sum.elim_inr, linFilterNoiseCol_inr, PiLp.toLp_apply,
        hK_eq, H, Matrix.mul_one, Matrix.one_apply_eq] using hbi1
  let Z₀ : GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun ω ↦ WithLp.toLp 2 (Sum.elim (δx₀ ω) 0)
  have hZ₀_m : StronglyMeasurable[ℱ 0] Z₀ := by
    rw [stronglyMeasurable_euclidean_iff]
    rintro (i | i)
    · exact (continuous_apply i).comp_stronglyMeasurable (stronglyMeasurable_gaussInitVec P₀)
    · exact stronglyMeasurable_zero
  have hZ₀_lp : MemLp Z₀ 2 P_meas := by
    rw [memLp_two_euclidean_iff]
    rintro (i | i)
    · subst hP_meas; exact memLp_gaussInitVec P₀ i
    · exact MemLp.zero
  let Z := linearItoSDE ℱ W P_meas hW 𝒜_lit 0 0 σ_lit Z₀
  have hZ_sol : IsLinearItoSDESolution ℱ W P_meas hW 𝒜_lit 0 0 σ_lit Z₀ Z :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont measurable_const
      (fun _ r c ↦ ⟨|Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (-1) 0 (-1) r c|,
        by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
      (fun _ ↦ hbi0) (fun _ ↦ measurable_const)
      (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hσ_bi hZ₀_m hZ₀_lp
  let δx : ℝ → GaussWienerSpace 1 1 1 → Fin 1 → ℝ :=
    fun t ω i ↦ (Z t.toNNReal ω).ofLp (Sum.inl i)
  let δxhat : ℝ → GaussWienerSpace 1 1 1 → Fin 1 → ℝ :=
    fun t ω i ↦ (Z t.toNNReal ω).ofLp (Sum.inr i)
  have hZ_vec := hZ_sol.isVectorMultiItoProcess
  have hδx_ito : IsVectorMultiItoProcess ℱ W P_meas hW
      (fun s ω ↦ WithLp.toLp 2 (δx (s : ℝ) ω)) (fun ω ↦ WithLp.toLp 2 (δx₀ ω))
      (fun s ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δx (s : ℝ) ω +
        B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω)))
      (linStateNoiseCol G) := by
    intro i; fin_cases i
    have hi := hZ_vec (Sum.inl 0)
    have hX_eq : (fun t ω ↦ (Z t ω).ofLp (Sum.inl 0)) =
        fun (s : ℝ≥0) ω ↦ δx (s : ℝ) ω 0 := by ext s ω; simp [δx]
    have hdrift : (fun s ω ↦ (WithLp.toLp 2 (𝒜_lit s *ᵥ (Z s ω).ofLp) +
        (0 : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) s ω).ofLp
          (Sum.inl 0)) =
        fun (s : ℝ≥0) ω ↦ (A (s : ℝ) *ᵥ δx (s : ℝ) ω +
          B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω)) 0 := by
      ext s ω
      simp [𝒜_lit, A, B, hL_eq, δxhat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hdiff : (fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin 1 ⊕ Fin 1) → ℝ≥0 →
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) c s *ᵥ (Z s ω).ofLp) +
        σ_lit c s ω).ofLp (Sum.inl 0)) =
        fun c s ω ↦ (linStateNoiseCol G c s ω).ofLp 0 := by
      ext c s ω; simp [σ_lit]
    rwa [hX_eq, hdrift, hdiff] at hi
  have hδxhat_ito : IsLiteralKalmanBucyFilter A B H K ℱ W P_meas hW
      (fun s ω ↦ L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω) (fun s ↦ δxhat (s : ℝ)) := by
    intro i; fin_cases i
    have hi := hZ_vec (Sum.inr 0)
    have hX_eq : (fun t ω ↦ (Z t ω).ofLp (Sum.inr 0)) =
        fun (s : ℝ≥0) ω ↦ δxhat (s : ℝ) ω 0 := by ext s ω; simp [δxhat]
    have hdrift : (fun s ω ↦ (WithLp.toLp 2 (𝒜_lit s *ᵥ (Z s ω).ofLp) +
        (0 : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) s ω).ofLp
          (Sum.inr 0)) =
        fun (s : ℝ≥0) ω ↦ (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
          B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω)) 0 := by
      ext s ω
      simp [𝒜_lit, A, B, hL_eq, δxhat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hdiff : (fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin 1 ⊕ Fin 1) → ℝ≥0 →
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) c s *ᵥ (Z s ω).ofLp) +
        σ_lit c s ω).ofLp (Sum.inr 0)) =
        fun c s ω ↦ (linFilterNoiseCol K H c s ω).ofLp 0 := by
      ext c s ω; simp [σ_lit]
    rwa [hX_eq, hdrift, hdiff] at hi
  let b_y : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1) :=
    fun s ω ↦ WithLp.toLp 2 (C (s : ℝ) *ᵥ δx (s : ℝ) ω)
  have hb_y_bi : ∀ r : Fin 1, BrownianIntegrable ℱ P_meas (fun s ω ↦ (b_y s ω).ofLp r) := by
    intro r; fin_cases r
    change BrownianIntegrable ℱ P_meas (fun (s : ℝ≥0) ω ↦ (b_y s ω).ofLp 0)
    have heq : (fun (s : ℝ≥0) ω ↦ (b_y s ω).ofLp 0) = fun (s : ℝ≥0) ω ↦ δx (s : ℝ) ω 0 := by
      ext s ω; simp [b_y, C, Matrix.mulVec, dotProduct]
    rw [heq]; exact (hδx_ito 0).brownianIntegrable hW_cont
  have hσ_y_bi : ∀ (ch : Fin 1 ⊕ Fin 1) r,
      BrownianIntegrable ℱ P_meas (fun s ω ↦ (linObsNoiseCol H ch s ω).ofLp r) := by
    rintro (j | l) r <;> fin_cases r
    · exact hbi0
    · fin_cases l; exact hbi1
  let Y := linearItoSDE ℱ W P_meas hW 0 b_y 0 (linObsNoiseCol H) 0
  have hY_sol : IsLinearItoSDESolution ℱ W P_meas hW 0 b_y 0 (linObsNoiseCol H) 0 Y :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont measurable_const
      (fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hb_y_bi
      (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
      hσ_y_bi stronglyMeasurable_zero MemLp.zero
  let δy : ℝ≥0 → GaussWienerSpace 1 1 1 → Fin 1 → ℝ := fun t ω r ↦ (Y t ω).ofLp r
  have hδy_ito : IsVectorMultiItoProcess ℱ W P_meas hW
      (fun t ω ↦ WithLp.toLp 2 (δy t ω)) 0 b_y (linObsNoiseCol H) := by
    intro r
    have hr := hY_sol.isVectorMultiItoProcess r
    have hdrift : (fun s ω ↦ (WithLp.toLp 2 ((0 : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) s *ᵥ
        (Y s ω).ofLp) + b_y s ω).ofLp r) = fun s ω ↦ (b_y s ω).ofLp r := by ext s ω; simp
    have hdiff : (fun c s ω ↦ (WithLp.toLp 2 ((0 : (Fin 1 ⊕ Fin 1) → ℝ≥0 →
        Matrix (Fin 1) (Fin 1) ℝ) c s *ᵥ (Y s ω).ofLp) + linObsNoiseCol H c s ω).ofLp r) =
        fun c s ω ↦ (linObsNoiseCol H c s ω).ofLp r := by ext c s ω; simp
    rwa [hdrift, hdiff] at hr
  let Xhat_nn : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1) :=
    fun s ω ↦ WithLp.toLp 2 (δxhat (s : ℝ) ω)
  let X_nn : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1) :=
    fun s ω ↦ WithLp.toLp 2 (δx (s : ℝ) ω)
  let E_nn : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1) := Xhat_nn - X_nn
  let b_e : (Fin 1 ⊕ Fin 1) → ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1) :=
    linFilterNoiseCol K H - linStateNoiseCol G
  have hE_ito : IsVectorMultiItoProcess ℱ W P_meas hW E_nn
      (-(fun ω ↦ WithLp.toLp 2 (δx₀ ω))) 0 b_e := by
    have hsub := hδxhat_ito.sub hW_cont hδx_ito
    have hsub1 : ((fun (s : ℝ≥0) (ω : GaussWienerSpace 1 1 1) ↦ WithLp.toLp 2 (δxhat (s : ℝ) ω)) -
        fun (s : ℝ≥0) (ω : GaussWienerSpace 1 1 1) ↦ WithLp.toLp 2 (δx (s : ℝ) ω)) = E_nn := by
      ext s ω i; rfl
    have hdr0 : ((fun (s : ℝ≥0) (ω : GaussWienerSpace 1 1 1) ↦
          WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
            B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω))) -
        (fun (s : ℝ≥0) (ω : GaussWienerSpace 1 1 1) ↦
          WithLp.toLp 2 (A (s : ℝ) *ᵥ δx (s : ℝ) ω +
            B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω)))) = 0 := by
      ext s ω i; simp [A]
    simpa only [hsub1, zero_sub, hdr0, b_e] using hsub
  have hmhat_zero : ∀ t : ℝ, 0 ≤ t → vecMean P_meas (δxhat t) = 0 := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
    let m_hat : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun r ↦ Matrix.of fun _ _ ↦ vecMean P_meas (δxhat (max 0 r)) 0
    have hm_cont : ContinuousOn m_hat (Icc 0 (max 1 t)) := by
      have hc : Continuous (fun s : ℝ≥0 ↦ vecMean P_meas (δxhat (s : ℝ)) 0) := by
        have hrep : (fun s : ℝ≥0 ↦ vecMean P_meas (δxhat (s : ℝ)) 0) =
            fun s ↦ (∫ _ : GaussWienerSpace 1 1 1, (0 : ℝ) ∂P_meas) +
              ∫ u in Set.Ioc 0 s, (∫ ω, ((WithLp.toLp 2 (A (u : ℝ) *ᵥ δxhat (u : ℝ) ω +
                B (u : ℝ) *ᵥ (L_ol (u : ℝ) *ᵥ δxhat (u : ℝ) ω))).ofLp 0) ∂P_meas) ∂nnvolume := by
          ext s; exact (hδxhat_ito 0).integral_eq hW_cont s
        rw [hrep]
        refine continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun U ↦ ?_)
        have hp :=
          (((hδxhat_ito 0).brownianIntegrable_drift).memLp_timeMeasure U).integrable one_le_two
        have hpl := hp.integral_prod_left
        change Integrable (fun (u : ℝ≥0) ↦ ∫ ω, ((WithLp.toLp 2 (A (u : ℝ) *ᵥ δxhat (u : ℝ) ω +
          B (u : ℝ) *ᵥ (L_ol (u : ℝ) *ᵥ δxhat (u : ℝ) ω))).ofLp 0) ∂P_meas) (timeMeasure U) at hpl
        simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict] using hpl
      exact (continuous_matrix fun _ _ ↦ hc.comp continuous_real_toNNReal).continuousOn.congr
        fun r hr ↦ by ext i j; simp [m_hat, Real.coe_toNNReal r hr.1, max_eq_right hr.1]
    have hm_syl : ∀ r ∈ Icc 0 (max 1 t), m_hat r =
        ∫ s in (0 : ℝ)..r, ((-1 : Matrix (Fin 1) (Fin 1) ℝ) * m_hat s +
          m_hat s * (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) := by
      intro r hr
      have hrcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
      have hi := (hδxhat_ito 0).integral_eq hW_cont r.toNNReal
      simp only [Pi.zero_apply, PiLp.zero_apply, integral_zero, zero_add] at hi
      have hprod_int : IntervalIntegrable (fun s ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ) * m_hat s)
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (integrableOn_matrix_mul_continuousOn_kb
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (hm_cont.mono (Icc_subset_Icc_right hr.2)))
      simp only [transpose_zero, Matrix.mul_zero, add_zero]
      ext i j; fin_cases i; fin_cases j
      change m_hat r 0 0 =
        (∫ (s : ℝ) in 0..r, (-1 : Matrix (Fin 1) (Fin 1) ℝ) * m_hat s) 0 0
      rw [matrix_intervalIntegral_apply hprod_int 0 0, ← hrcoe,
        ← setIntegral_Ioc_coe_nnvolume (fun u ↦ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) * m_hat u) 0 0)
          r.toNNReal, hrcoe]
      dsimp only [m_hat, Matrix.of_apply]
      rw [max_eq_right hr.1, vecMean_apply, ← hrcoe, hi, Real.toNNReal_coe]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hint_s : Integrable (fun ω ↦ δxhat (s : ℝ) ω 0) P_meas :=
        ((hδxhat_ito 0).memLp_X s).integrable one_le_two
      have hdr_s : (fun ω ↦ (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
          B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω)) 0) =
          fun ω ↦ -δxhat (s : ℝ) ω 0 := by
        ext ω; simp [A, B, hL_eq, Matrix.mulVec, dotProduct]
      simp only [hdr_s, integral_neg, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.neg_apply, Matrix.one_apply_eq,
        neg_one_mul, max_eq_right s.coe_nonneg, vecMean_apply, Matrix.of_apply]
    have hm0 := sylvester_zero_of_integral (M := m_hat)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) integrableOn_zero
      hm_cont hm_syl t ⟨ht, le_max_right 1 t⟩
    ext i; fin_cases i
    have h00 := congrFun (congrFun hm0 0) 0
    simpa [m_hat, max_eq_right ht] using h00
  have hme_zero : ∀ t : ℝ, 0 ≤ t → vecMean P_meas (fun ω ↦ δxhat t ω - δx t ω) = 0 := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
    ext i; fin_cases i
    have hi := (hE_ito 0).integral_eq hW_cont t.toNNReal
    have h0 : ∫ ω, -(δx₀ ω 0) ∂P_meas = 0 := by
      subst hP_meas
      rw [integral_neg, ← vecMean_apply, vecMean_gaussInitVec, Pi.zero_apply, neg_zero]
    simp only [Pi.zero_apply, PiLp.zero_apply, integral_zero, add_zero, Pi.neg_apply,
      PiLp.neg_apply] at hi
    rw [h0] at hi
    simpa [E_nn, Xhat_nn, X_nn, hcoe, vecMean_apply] using hi
  have hE₀_cm : vecCrossMoment P_meas (-(fun ω ↦ WithLp.toLp 2 (δx₀ ω)))
      (-(fun ω ↦ WithLp.toLp 2 (δx₀ ω))) = 1 := by
    subst hP_meas
    rw [vecCrossMoment_neg_left, vecCrossMoment_neg_right, neg_neg,
      ← vecCov_eq_vecCrossMoment_of_vecMean_zero (memLp_gaussInitVec P₀)
        (vecMean_gaussInitVec P₀),
      vecCov_gaussInitVec h1_pd.posSemidef]
  have hE_cm : ∀ t : ℝ, 0 ≤ t →
      vecCrossMoment P_meas (E_nn t.toNNReal) (E_nn t.toNNReal) =
        (1 + 2 * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
    ext i j; fin_cases i; fin_cases j
    change vecCrossMoment P_meas (E_nn t.toNNReal) (E_nn t.toNNReal) 0 0 =
      ((1 + 2 * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    have hsub_eq := hE_ito.vecCrossMoment_sub_apply hW_cont hW_orth hE_ito t.toNNReal 0 0
    rw [hE₀_cm, sub_eq_iff_eq_add'] at hsub_eq
    rw [hsub_eq]
    have hdiff_2 : ∀ s : ℝ≥0,
        vecCrossMoment P_meas (E_nn s)
          ((0 : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1)) s) 0 0 +
        vecCrossMoment P_meas
          ((0 : ℝ≥0 → GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1)) s) (E_nn s) 0 0 +
        (∑ ch : Fin 1 ⊕ Fin 1, vecCrossMoment P_meas (b_e ch s) (b_e ch s) 0 0) = 2 := by
      intro s
      rw [Pi.zero_apply, vecCrossMoment_zero_right, vecCrossMoment_zero_left,
        Matrix.zero_apply, add_zero, zero_add, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, b_e,
        Pi.sub_apply, linFilterNoiseCol_inl, linStateNoiseCol_inl, zero_sub,
        vecCrossMoment_neg_left, vecCrossMoment_neg_right, neg_neg, linFilterNoiseCol_inr,
        linStateNoiseCol_inr, sub_zero, vecCrossMoment_const, Matrix.vecMulVec_apply,
        G, hK_eq, H, Matrix.mul_one, Matrix.one_apply_eq]
      norm_num
    simp_rw [hdiff_2]
    rw [setIntegral_Ioc_coe_nnvolume (fun _ ↦ (2 : ℝ)) t.toNNReal, hcoe,
      intervalIntegral.integral_const, sub_zero]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  let M_ehat : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t ↦ vecCrossMoment P_meas (E_nn t.toNNReal) (Xhat_nn t.toNNReal)
  have hM_cont : ContinuousOn M_ehat (Icc 0 1) :=
    ((hE_ito.continuous_vecCrossMoment hW_cont hW_orth hδxhat_ito).comp
      continuous_real_toNNReal).continuousOn
  have hM_lyap : ∀ t ∈ Icc 0 1, M_ehat t =
      0 + ∫ s in (0 : ℝ)..t, lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1
        (M_ehat s) := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hrhs_int : IntervalIntegrable
        (fun s ↦ lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (M_ehat s))
        volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
      exact ((integrableOn_matrix_mul_continuousOn_kb
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hM_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hM_cont.mono hsub)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)))).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    rw [zero_add]; ext i j; fin_cases i; fin_cases j
    change M_ehat t 0 0 =
      (∫ (s : ℝ) in 0..t,
        lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (M_ehat s)) 0 0
    have hsub_eq := hE_ito.vecCrossMoment_sub_apply hW_cont hW_orth hδxhat_ito t.toNNReal 0 0
    rw [vecCrossMoment_zero_right, Matrix.zero_apply, sub_zero] at hsub_eq
    rw [matrix_intervalIntegral_apply hrhs_int 0 0, ← hcoe,
      ← setIntegral_Ioc_coe_nnvolume
        (fun u ↦ lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (M_ehat u) 0 0)
        t.toNNReal, hcoe]
    change vecCrossMoment P_meas (E_nn t.toNNReal) (Xhat_nn t.toNNReal) 0 0 = _
    rw [hsub_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hE_lp : MemLp (E_nn s) 2 P_meas := hE_ito.memLp s
    have hhat_lp : MemLp (Xhat_nn s) 2 P_meas := hδxhat_ito.memLp s
    have hdr_hat : (fun ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
        B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω))) =
        fun ω ↦ WithLp.toLp 2 ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (Xhat_nn s ω).ofLp) := by
      ext ω r; fin_cases r; simp [A, B, hL_eq, Xhat_nn]
    have h1 : vecCrossMoment P_meas (E_nn s)
        (fun ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
          B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω))) = -M_ehat (s : ℝ) := by
      rw [hdr_hat]
      have hm := vecCrossMoment_mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) hE_lp hhat_lp
      simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul, transpose_neg,
        transpose_one, Matrix.mul_neg, Matrix.mul_one, M_ehat, Real.toNNReal_coe] using hm
    have hdiff_1 : (∑ ch : Fin 1 ⊕ Fin 1,
        vecCrossMoment P_meas (b_e ch s) (linFilterNoiseCol K H ch s) 0 0) = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, b_e,
        Pi.sub_apply, linFilterNoiseCol_inl, vecCrossMoment_zero_right, Matrix.zero_apply,
        zero_add, linFilterNoiseCol_inr, linStateNoiseCol_inr, sub_zero, vecCrossMoment_const,
        Matrix.vecMulVec_apply, hK_eq, H, Matrix.mul_one, Matrix.one_apply_eq]
      norm_num
    rw [congrFun (congrFun h1 0) 0, Pi.zero_apply, vecCrossMoment_zero_left, Matrix.zero_apply,
      add_zero, hdiff_1]
    simp only [lyapunovRHS_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.one_apply_eq, smul_eq_mul]
    ring
  let M_exp : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ (1 - Real.exp (-t)) • 1
  have hM_exp_cont : ContinuousOn M_exp (Icc 0 1) :=
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
      continuous_const).continuousOn
  have hM_exp_lyap : ∀ t ∈ Icc 0 1, M_exp t =
      0 + ∫ s in (0 : ℝ)..t, lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1
        (M_exp s) := by
    intro t ht
    have hrhs_int : IntervalIntegrable
        (fun s ↦ lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (M_exp s))
        volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
      exact ((integrableOn_matrix_mul_continuousOn_kb
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hM_exp_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hM_exp_cont.mono hsub)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)))).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    rw [zero_add]; ext i j; fin_cases i; fin_cases j
    change M_exp t 0 0 =
      (∫ (s : ℝ) in 0..t,
        lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (M_exp s)) 0 0
    rw [matrix_intervalIntegral_apply hrhs_int 0 0]
    have hcongr : (∫ s in (0 : ℝ)..t,
        lyapunovRHS ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (M_exp s) 0 0) =
        ∫ s in (0 : ℝ)..t, Real.exp (-s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [M_exp, lyapunovRHS_apply, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply_eq, smul_eq_mul]
      ring
    have hftc : (∫ s in (0 : ℝ)..t, Real.exp (-s)) = 1 - Real.exp (-t) := by
      have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s ↦ 1 - Real.exp (-s)) (Real.exp (-x)) x := by
        intro x _
        simpa using ((hasDerivAt_id x).neg.exp.const_sub 1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)]
      simp
    simp only [M_exp, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hcongr, hftc]
  have hM_eq : EqOn M_ehat M_exp (Icc 0 1) :=
    eqOn_of_lyapunov_integral hT (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hM_cont hM_exp_cont
      hM_lyap hM_exp_lyap
  let Sgm_est : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t ↦ vecCrossMoment P_meas (Xhat_nn t.toNNReal) (Xhat_nn t.toNNReal)
  have hSgm_est_cont : ContinuousOn Sgm_est (Icc 0 1) :=
    ((hδxhat_ito.continuous_vecCrossMoment hW_cont hW_orth hδxhat_ito).comp
      continuous_real_toNNReal).continuousOn
  have hSgm_cont : ContinuousOn Sgm (Icc 0 1) := by
    have h := hSgm_sol.1.continuousOn; rwa [uIcc_of_le hT] at h
  have hSgm_est_lyap : ∀ t ∈ Icc 0 1, Sgm_est t =
      0 + ∫ s in (0 : ℝ)..t, lyapunovRHS (-1) 1 (Sgm_est s) := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hrhs_int : IntervalIntegrable (fun s ↦ lyapunovRHS (-1) 1 (Sgm_est s)) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
      exact ((integrableOn_matrix_mul_continuousOn_kb
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hSgm_est_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hSgm_est_cont.mono hsub)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)))).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    rw [zero_add]; ext i j; fin_cases i; fin_cases j
    change Sgm_est t 0 0 = (∫ (s : ℝ) in 0..t, lyapunovRHS (-1) 1 (Sgm_est s)) 0 0
    have hsub_eq := hδxhat_ito.vecCrossMoment_sub_apply hW_cont hW_orth hδxhat_ito t.toNNReal 0 0
    rw [vecCrossMoment_zero_left, Matrix.zero_apply, sub_zero] at hsub_eq
    rw [matrix_intervalIntegral_apply hrhs_int 0 0, ← hcoe,
      ← setIntegral_Ioc_coe_nnvolume (fun u ↦ lyapunovRHS (-1) 1 (Sgm_est u) 0 0) t.toNNReal,
      hcoe]
    change vecCrossMoment P_meas (Xhat_nn t.toNNReal) (Xhat_nn t.toNNReal) 0 0 = _
    rw [hsub_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hhat_lp : MemLp (Xhat_nn s) 2 P_meas := hδxhat_ito.memLp s
    have hdr_hat : (fun ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
        B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω))) =
        fun ω ↦ WithLp.toLp 2 ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (Xhat_nn s ω).ofLp) := by
      ext ω r; fin_cases r; simp [A, B, hL_eq, Xhat_nn]
    have h1 : vecCrossMoment P_meas (Xhat_nn s)
        (fun ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
          B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω))) = -Sgm_est (s : ℝ) := by
      rw [hdr_hat]
      have hm := vecCrossMoment_mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) hhat_lp hhat_lp
      simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul, transpose_neg,
        transpose_one, Matrix.mul_neg, Matrix.mul_one, Sgm_est, Real.toNNReal_coe] using hm
    have h2 : vecCrossMoment P_meas
        (fun ω ↦ WithLp.toLp 2 (A (s : ℝ) *ᵥ δxhat (s : ℝ) ω +
          B (s : ℝ) *ᵥ (L_ol (s : ℝ) *ᵥ δxhat (s : ℝ) ω))) (Xhat_nn s) = -Sgm_est (s : ℝ) := by
      rw [← vecCrossMoment_transpose, h1, transpose_neg]
      simp only [Sgm_est, Real.toNNReal_coe]
      rw [isSymm_vecCrossMoment_self]
    have hdiff_1 : (∑ ch : Fin 1 ⊕ Fin 1,
        vecCrossMoment P_meas (linFilterNoiseCol K H ch s)
          (linFilterNoiseCol K H ch s) 0 0) = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        linFilterNoiseCol_inl, vecCrossMoment_zero_left, Matrix.zero_apply, zero_add,
        linFilterNoiseCol_inr, vecCrossMoment_const, Matrix.vecMulVec_apply,
        hK_eq, H, Matrix.mul_one, Matrix.one_apply_eq]
      norm_num
    rw [congrFun (congrFun h1 0) 0, congrFun (congrFun h2 0) 0, hdiff_1]
    simp only [lyapunovRHS_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
    ring
  have hSgm_eq : EqOn Sgm_est Sgm (Icc 0 1) :=
    eqOn_of_lyapunov_integral hT (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hSgm_est_cont hSgm_cont
      hSgm_est_lyap fun t ht ↦ by
        have h2 := hSgm_sol.2.2 t ht
        rwa [hABL_eq, hPΨP_eq] at h2
  refine ⟨δx, δxhat, δy, ⟨hW_orth, hδx_ito, hδy_ito⟩, hδxhat_ito, hmhat_zero, hme_zero,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
    have hE_eq : E_nn t.toNNReal = fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω) := by
      ext ω i; simp [E_nn, Xhat_nn, X_nn, hcoe]
    rw [← hE_eq]; exact hE_cm t ht
  · have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hE_eq : E_nn t.toNNReal = fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω) := by
      ext ω i; simp [E_nn, Xhat_nn, X_nn, hcoe]
    have hX_eq : Xhat_nn t.toNNReal = fun ω ↦ WithLp.toLp 2 (δxhat t ω) := by
      ext ω i; simp [Xhat_nn, hcoe]
    rw [← hE_eq, ← hX_eq]; exact hM_eq ht
  · have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    simpa only [Sgm_est, Xhat_nn, hcoe] using hSgm_eq ht

/-- Specification of the scalar counterexample on `(GaussWienerSpace 1 1 1, P_meas)` with
closed-loop estimator covariance `Sgm` refuting the literal innovation-free filter equation
`\label{eq:KB}` (`T = 1`, `A = 0`, `B = C = G = H = P₀ = R = Q = Q_ψ = 1`, `L^ol = -1`). -/
def LiteralCounterexampleSpec
    (P_meas : Measure (GaussWienerSpace 1 1 1))
    (hP_meas : P_meas = gaussWienerMeasure 1 1 1)
    (Sgm : ℝ → Matrix (Fin 1) (Fin 1) ℝ) : Prop :=
  let ℱ := gaussWienerFiltration 1 1 1
  let W := gaussWienerCoord (k := 1) (p := 1)
  let hW : ∀ c, IsFilteredPreBrownianReal ℱ (W c) P_meas :=
    hP_meas ▸ isFilteredPreBrownianReal_gaussWienerCoord (k := 1) (p := 1)
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let G : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let H : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let cost : QuadraticBolzaCost 1 1 :=
    { R := fun _ ↦ 1, Q := fun _ ↦ 1, q := 0, r := 0, Q_ψ := 1, q_ψ := 0 }
  let P_cov : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
  let K : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ kalmanGain (P_cov t) (C t) (H t)
  let L_ol : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t ↦ optimalControlGain (cost.R t) (B t) (S t)
  let δx₀ := gaussInitVec (k := 1) (p := 1) P₀
  cost.IsRegularOn 1 ∧ P₀.PosDef ∧ (∀ t : ℝ, IsUnit (H t)) ∧
    IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t)
      (fun t ↦ G t * (G t)ᵀ) P₀ 1 P_cov ∧
    IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ) cost.Q cost.Q_ψ 1 S ∧
    IsForwardLyapunovSolOn (fun t ↦ A t + B t * L_ol t)
      (fun t ↦ P_cov t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P_cov t) 0 1 Sgm ∧
    ∃ (δx δxhat : ℝ → GaussWienerSpace 1 1 1 → Fin 1 → ℝ)
      (δy : ℝ≥0 → GaussWienerSpace 1 1 1 → Fin 1 → ℝ),
      IsLinearizedStateObsSol A B C G H ℱ W P_meas hW δx₀
        (fun s ↦ δx (↑s : ℝ)) δy (fun s ω ↦ L_ol (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω) ∧
      IsLiteralKalmanBucyFilter A B H K ℱ W P_meas hW
        (fun s ω ↦ L_ol (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω) (fun s ↦ δxhat (↑s : ℝ)) ∧
      vecCov P_meas (fun ω ↦ δxhat 1 ω - δx 1 ω) = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      vecCov P_meas (fun ω ↦ δxhat 1 ω - δx 1 ω) ≠ P_cov 1 ∧
      vecCrossMoment P_meas (fun ω ↦ WithLp.toLp 2 (δxhat 1 ω - δx 1 ω))
        (fun ω ↦ WithLp.toLp 2 (δxhat 1 ω)) =
        (1 - Real.exp (-1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      vecCrossMoment P_meas (fun ω ↦ WithLp.toLp 2 (δxhat 1 ω - δx 1 ω))
        (fun ω ↦ WithLp.toLp 2 (δxhat 1 ω)) ≠ 0 ∧
      deltaJ cost 1 L_ol P_cov Sgm + 2 * Real.exp (-1) ≤
        lqgExpectedCost P_meas cost 1 δx (fun t ω ↦ L_ol t *ᵥ δxhat t ω) ∧
      lqgExpectedCost P_meas cost 1 δx (fun t ω ↦ L_ol t *ᵥ δxhat t ω) ≠
        deltaJ cost 1 L_ol P_cov Sgm

private lemma literalKalmanBucy_counterexample_aux
    {P_meas : Measure (GaussWienerSpace 1 1 1)}
    (hP_meas : P_meas = gaussWienerMeasure 1 1 1)
    {Sgm : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    (hSgm_sol : IsForwardLyapunovSolOn
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * optimalControlGain 1 1 (-1))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ * (1 * 1ᵀ)⁻¹ * 1 * 1) 0 1 Sgm) :
    LiteralCounterexampleSpec P_meas hP_meas Sgm := by
  unfold LiteralCounterexampleSpec
  intro ℱ W hW A B C G H P₀ cost P_cov S K L_ol δx₀
  have : IsProbabilityMeasure P_meas := hP_meas ▸ inferInstance
  have hW_cont : ∀ c, ∀ᵐ ω ∂P_meas, Continuous (fun t ↦ W c t ω) :=
    fun c ↦ Eventually.of_forall (continuous_gaussWienerCoord c)
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hcost_reg : cost.IsRegularOn 1 :=
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ ↦ h1_pd, fun _ _ ↦ h1_pd.posSemidef, h1_pd.posSemidef⟩
  have hH_unit : ∀ t : ℝ, IsUnit (H t) := fun _ ↦ isUnit_one
  have hK_eq : ∀ t : ℝ, K t = 1 := by
    intro t; ext i j
    fin_cases i; fin_cases j
    simp [K, kalmanGain_def, P_cov, C, H]
  have hL_eq : ∀ t : ℝ, L_ol t = -1 := by
    intro t; ext i j
    fin_cases i; fin_cases j
    simp [L_ol, optimalControlGain_def, cost, B, S]
  have hac_const : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ M) 0 1 := fun _ ↦
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one integrableOn_zero).mpr fun _ _ ↦ by simp).1
  have hP_ric : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t)
      (fun t ↦ G t * (G t)ᵀ) P₀ 1 P_cov := by
    refine ⟨hac_const 1, rfl, fun t _ ↦ ?_⟩
    have hrhs : ∀ s : ℝ, riccatiFilterRHS (A s) ((C s)ᵀ * (H s * (H s)ᵀ)⁻¹ * C s)
        (G s * (G s)ᵀ) (P_cov s) = 0 := by
      intro s; ext i j; fin_cases i; fin_cases j
      simp [A, C, H, G, P_cov]
    simp only [P_cov, P₀, hrhs, intervalIntegral.integral_zero, add_zero]
  have hS_ric : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ)
      cost.Q cost.Q_ψ 1 S := by
    refine ⟨hac_const (-1), rfl, fun t _ ↦ ?_⟩
    have hrhs : ∀ s : ℝ, riccatiControlRHS (A s) (B s * (cost.R s)⁻¹ * (B s)ᵀ)
        (cost.Q s) (S s) = 0 := by
      intro s; ext i j; fin_cases i; fin_cases j
      simp [A, B, cost, S]
    simp only [S, cost, hrhs, intervalIntegral.integral_zero, sub_zero]
  have hSgm_cont : ContinuousOn Sgm (Icc 0 1) := by
    have h := hSgm_sol.1.continuousOn; rwa [uIcc_of_le hT] at h
  obtain ⟨δx, δxhat, δy, hobs_sol, hkb_lit, hmhat_zero, hme_zero, hE_cm, hM_eq, hSgm_eq⟩ :=
    literalKalmanBucy_counterexample_moments hP_meas hK_eq hL_eq rfl hSgm_sol
  have hδx_ito := hobs_sol.2.1
  have hδxhat_ito := hkb_lit
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  refine ⟨hcost_reg, h1_pd, hH_unit, hP_ric, hS_ric, hSgm_sol, δx, δxhat, δy,
    hobs_sol, hkb_lit, ?_, ?_, ?_, ?_, ?_⟩
  · have he_lp : ∀ i, MemLp (fun ω ↦ (δxhat 1 ω - δx 1 ω) i) 2 P_meas := by
      intro i
      have h := ((hδxhat_ito.sub hW_cont hδx_ito) i).memLp_X 1
      simpa using h
    rw [vecCov_eq_vecCrossMoment_of_vecMean_zero he_lp (hme_zero 1 zero_le_one)]
    simpa only [(by norm_num : (1 : ℝ) + 2 * 1 = 3)] using hE_cm 1 zero_le_one
  · have he_lp : ∀ i, MemLp (fun ω ↦ (δxhat 1 ω - δx 1 ω) i) 2 P_meas := by
      intro i
      have h := ((hδxhat_ito.sub hW_cont hδx_ito) i).memLp_X 1
      simpa using h
    rw [vecCov_eq_vecCrossMoment_of_vecMean_zero he_lp (hme_zero 1 zero_le_one)]
    have h3 : vecCrossMoment P_meas (fun ω ↦ WithLp.toLp 2 (δxhat 1 ω - δx 1 ω))
        (fun ω ↦ WithLp.toLp 2 (δxhat 1 ω - δx 1 ω)) =
        (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simpa only [(by norm_num : (1 : ℝ) + 2 * 1 = 3)] using hE_cm 1 zero_le_one
    rw [h3]; intro hcontra
    have h00 := congrFun (congrFun hcontra 0) 0
    simp [P_cov] at h00
  · exact hM_eq 1 h1_mem
  · rw [hM_eq 1 h1_mem]; intro hcontra
    have h00 := congrFun (congrFun hcontra 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · have hx_mean : ∀ t ∈ Icc (0 : ℝ) 1, vecMean P_meas (δx t) = 0 := by
      intro t ht
      have hhat_int : ∀ i, Integrable (fun ω ↦ δxhat t ω i) P_meas := by
        intro i
        have h := (hδxhat_ito i).memLp_X t.toNNReal
        dsimp only at h
        rw [Real.coe_toNNReal t ht.1] at h
        exact h.integrable one_le_two
      have hx_int : ∀ i, Integrable (fun ω ↦ δx t ω i) P_meas := by
        intro i
        have h := (hδx_ito i).memLp_X t.toNNReal
        dsimp only at h
        rw [Real.coe_toNNReal t ht.1] at h
        exact h.integrable one_le_two
      have hsub := hme_zero t ht.1
      rw [vecMean_sub hhat_int hx_int, hmhat_zero t ht.1, zero_sub, neg_eq_zero] at hsub
      exact hsub
    have hx_cov : ∀ t ∈ Icc (0 : ℝ) 1,
        vecCov P_meas (δx t) 0 0 = Sgm t 0 0 + 1 + (2 * t + 2 * Real.exp (-t) - 2) := by
      intro t ht
      have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
      have hx_lp : ∀ i, MemLp (fun ω ↦ δx t ω i) 2 P_meas := by
        intro i
        have h := (hδx_ito i).memLp_X t.toNNReal
        dsimp only at h
        rwa [hcoe] at h
      let Xhat_t : GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1) :=
        fun ω ↦ WithLp.toLp 2 (δxhat t ω)
      let E_t : GaussWienerSpace 1 1 1 → EuclideanSpace ℝ (Fin 1) :=
        fun ω ↦ WithLp.toLp 2 (δxhat t ω - δx t ω)
      have hhat_lp : MemLp Xhat_t 2 P_meas := by
        have h := hδxhat_ito.memLp t.toNNReal
        simpa only [Xhat_t, hcoe] using h
      have he_lp : MemLp E_t 2 P_meas := by
        have h := (hδxhat_ito.sub hW_cont hδx_ito).memLp t.toNNReal
        have heq_sub : ((fun t ω ↦ WithLp.toLp 2 ((fun s ↦ δxhat (s : ℝ)) t ω)) -
            fun t ω ↦ WithLp.toLp 2 ((fun s ↦ δx (s : ℝ)) t ω)) t.toNNReal = E_t := by
          ext ω i; simp [E_t, hcoe]
        exact heq_sub ▸ h
      rw [vecCov_eq_vecCrossMoment_of_vecMean_zero hx_lp (hx_mean t ht)]
      have hX_eq : (fun ω ↦ WithLp.toLp 2 (δx t ω)) = Xhat_t - E_t := by
        ext ω i; simp [Xhat_t, E_t]
      have hM_t := congrFun (congrFun (hM_eq t ht) 0) 0
      have hM_tr : vecCrossMoment P_meas Xhat_t E_t 0 0 = 1 - Real.exp (-t) := by
        rw [← vecCrossMoment_transpose]
        simpa only [transpose_apply, Xhat_t, E_t, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one] using hM_t
      have hE_t := congrFun (congrFun (hE_cm t ht.1) 0) 0
      have hSgm_t := congrFun (congrFun (hSgm_eq t ht) 0) 0
      rw [hX_eq, vecCrossMoment_sub_left hhat_lp he_lp (hhat_lp.sub he_lp),
        vecCrossMoment_sub_right hhat_lp hhat_lp he_lp,
        vecCrossMoment_sub_right he_lp hhat_lp he_lp]
      simp only [Matrix.sub_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hM_t hE_t
      dsimp only [Xhat_t] at hSgm_t
      linarith
    have hhat_cov : ∀ t ∈ Icc (0 : ℝ) 1, vecCov P_meas (δxhat t) = Sgm t := by
      intro t ht
      have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
      have hhat_lp : ∀ i, MemLp (fun ω ↦ δxhat t ω i) 2 P_meas := by
        intro i
        have h := (hδxhat_ito i).memLp_X t.toNNReal
        dsimp only at h
        rwa [hcoe] at h
      rw [vecCov_eq_vecCrossMoment_of_vecMean_zero hhat_lp (hmhat_zero t ht.1)]
      exact hSgm_eq t ht
    have hx1_lp : ∀ i : Fin 1, MemLp (fun ω ↦ δx 1 ω i) 2 P_meas := by
      intro i
      have h := (hδx_ito i).memLp_X 1
      dsimp only at h
      simpa only [NNReal.coe_one] using h
    have h_prod_of_ito : ∀ (z : ℝ → GaussWienerSpace 1 1 1 → Fin 1 → ℝ)
        (z₀ : GaussWienerSpace 1 1 1 → ℝ)
        (az : ℝ≥0 → GaussWienerSpace 1 1 1 → ℝ)
        (bz : (Fin 1 ⊕ Fin 1) → ℝ≥0 → GaussWienerSpace 1 1 1 → ℝ),
        IsMultiItoProcess ℱ W P_meas hW (fun s ω ↦ z (s : ℝ) ω 0) z₀ az bz →
        ∀ i : Fin 1, MemLp (fun p : ℝ × GaussWienerSpace 1 1 1 ↦ z p.1 p.2 i) 2
          ((horizonMeasure 1).prod P_meas) := by
      intro z z₀ az bz hz i; fin_cases i
      have hmem_nn := hz.memLp_timeMeasure hW_cont 1
      have he_nn : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
        NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
      have hmap_time : (timeMeasure (1 : ℝ≥0)).map ((↑) : ℝ≥0 → ℝ) = horizonMeasure 1 := by
        ext s hs
        rw [Measure.map_apply NNReal.continuous_coe.measurable hs, timeMeasure_eq_nnvolume_restrict,
          Measure.restrict_apply (NNReal.continuous_coe.measurable hs), nnvolume_apply,
          horizonMeasure_def, ← restrict_Ioc_eq_restrict_Icc, Measure.restrict_apply hs]
        congr 1; ext r
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
        exact ⟨fun ⟨u, ⟨hus, hu0, huT⟩, hur⟩ ↦ by
            subst hur; exact ⟨hus, NNReal.coe_pos.mpr hu0, huT⟩,
          fun ⟨hrs, hr0, hrT⟩ ↦ ⟨⟨r, hr0.le⟩, ⟨hrs, hr0, hrT⟩, rfl⟩⟩
      let φ : ℝ≥0 × GaussWienerSpace 1 1 1 → ℝ × GaussWienerSpace 1 1 1 :=
        Prod.map ((↑) : ℝ≥0 → ℝ) id
      have hmp1 : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure (1 : ℝ≥0)) (horizonMeasure 1) :=
        ⟨NNReal.continuous_coe.measurable, hmap_time⟩
      have hmp : MeasurePreserving φ ((timeMeasure 1).prod P_meas)
          ((horizonMeasure 1).prod P_meas) :=
        hmp1.prod (MeasurePreserving.id P_meas)
      let emb : MeasurableEmbedding φ := he_nn.prodMap MeasurableEmbedding.id
      have hae_meas : AEStronglyMeasurable
          (fun p : ℝ × GaussWienerSpace 1 1 1 ↦ z p.1 p.2 ((fun i ↦ i) ⟨0, Nat.zero_lt_one⟩))
          ((horizonMeasure 1).prod P_meas) := by
        rw [← hmp.map_eq]
        exact emb.aestronglyMeasurable_map_iff.mpr hmem_nn.aestronglyMeasurable
      rw [← hmp.map_eq, memLp_map_measure_iff (by rwa [hmp.map_eq]) hmp.measurable.aemeasurable]
      exact hmem_nn
    have hx_prod_lp : ∀ i : Fin 1, MemLp (fun p : ℝ × GaussWienerSpace 1 1 1 ↦ δx p.1 p.2 i) 2
        ((horizonMeasure 1).prod P_meas) :=
      h_prod_of_ito δx _ _ _ (hδx_ito 0)
    have hhat_prod_lp : ∀ i : Fin 1, MemLp (fun p : ℝ × GaussWienerSpace 1 1 1 ↦ δxhat p.1 p.2 i) 2
        ((horizonMeasure 1).prod P_meas) :=
      h_prod_of_ito δxhat _ _ _ (hδxhat_ito 0)
    obtain ⟨M_sgm, hM_sgm⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn
        hSgm_cont)
    have hhat_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 1,
        Integrable (fun ω ↦ (δxhat t ω i) ^ 2) P_meas ∧
          ∫ ω, (δxhat t ω i) ^ 2 ∂P_meas ≤ M_sgm := by
      intro t ht i; fin_cases i
      have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
      have hlp0 : MemLp (fun ω ↦ δxhat t ω 0) 2 P_meas := by
        have h := (hδxhat_ito 0).memLp_X t.toNNReal
        dsimp only at h
        rwa [hcoe] at h
      refine ⟨hlp0.integrable_sq, ?_⟩
      have heq : (∫ ω, (δxhat t ω ((fun i ↦ i) ⟨0, Nat.zero_lt_one⟩)) ^ 2 ∂P_meas) =
          vecCrossMoment P_meas (fun ω ↦ WithLp.toLp 2 (δxhat t ω))
            (fun ω ↦ WithLp.toLp 2 (δxhat t ω)) 0 0 := by
        simp [vecCrossMoment_apply, sq]
      have hSgm00 := congrFun (congrFun (hSgm_eq t ht) 0) 0
      rw [heq, hSgm00]
      have hM_entry : |Sgm t 0 0| ≤ M_sgm := hM_sgm t ht
      exact (le_abs_self _).trans hM_entry
    exact literalKalmanBucy_cost_strict_gt (P_meas := P_meas)
      rfl hL_eq rfl hx_mean hmhat_zero hx_cov hhat_cov
      hSgm_cont hx1_lp hx_prod_lp hhat_prod_lp M_sgm hhat_bdd

/-- **Concrete refutation of the literal linearized filter equation on `GaussWienerSpace 1 1 1`:**
on the smooth, controllable, observable, uniformly elliptic scalar system ($T = 1$, $A = 0$,
$B = C = G = H = P_0 = R = Q = Q_\psi = 1$) satisfying Hypothesis `(H)` and evaluated at the
optimal feedback gain $L^{\mathrm{ol}}(t) = R(t)^{-1} B(t)^\top S(t) = -1$, the strong solution
$(\delta x, \delta y, \delta\hat{x})$ of `IsLinearizedStateObsSol` + `IsLiteralKalmanBucyFilter`
violates:
1. the filtering Riccati error covariance identity ($\mathrm{Cov}(\delta\hat{x}_1 - \delta x_1)
   = 3 \ne 1 = P(1)$),
2. Kalman–Bucy projection orthogonality ($\mathbb{E}[(\delta\hat{x}_1 - \delta x_1)\,
   \delta\hat{x}_1^\top] = (1 - e^{-1})\cdot I_1 \ne 0$), and
3. the LQG cost identity ($\Delta J + 2 e^{-1} \le \mathbb{J}^{\mathrm{lq}}(L^{\mathrm{ol}}\,
   \delta\hat{x})$, so $\mathbb{J}^{\mathrm{lq}}(L^{\mathrm{ol}}\,\delta\hat{x}) > \Delta J$). -/
theorem literalKalmanBucy_counterexample_on_gaussWiener :
    ∃ (P_meas : Measure (GaussWienerSpace 1 1 1)) (_ : IsProbabilityMeasure P_meas)
      (hP_meas : P_meas = gaussWienerMeasure 1 1 1)
      (Sgm : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      LiteralCounterexampleSpec P_meas hP_meas Sgm := by
  have hex_sgm := exists_isForwardLyapunovSolOn
    (A := fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * optimalControlGain 1 1 (-1))
    (Ω := fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ * (1 * 1ᵀ)⁻¹ * 1 * 1)
    (0 : Matrix (Fin 1) (Fin 1) ℝ) zero_le_one
    (by
      have h : (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * optimalControlGain 1 1 (-1)) =
          fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext _ i j; fin_cases i; fin_cases j; simp [optimalControlGain_def]
      rw [h]; exact integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  obtain ⟨Sgm, hSgm_sol⟩ := hex_sgm
  exact ⟨gaussWienerMeasure 1 1 1, inferInstance, rfl, Sgm,
    literalKalmanBucy_counterexample_aux rfl hSgm_sol⟩

end LiteralKalmanBucyCounterexample

end Papers.arxiv_2603_04994

end
end
