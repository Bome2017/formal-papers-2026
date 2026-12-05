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

import Papers.arxiv_2603_04994.KalmanBucyEquivalence
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Affine-Linear Gaussian Exactness

This module establishes exactness of the statistical-linearization approximation in the
affine-linear Gaussian regime under standard Lean axioms:

For affine-linear partially observed SDEs (`affineLinearSDE`) with state- and control-independent
diffusions, the true closed-loop process `(x, xhat)` under $\pi(u^{\mathrm{ol}}, L)$ satisfies
exact moment agreement with the statistical linearization ODEs, and the expected Bolza path cost
coincides with `statLinApproxCost` with zero approximation error
(`affineLinear_expected_pathCost_eq_statLinApproxCost`).

## Main declarations

- `Papers.«arxiv-2603.04994».affineLinearSDE`,
  `Papers.«arxiv-2603.04994».linStateMat_affineLinearSDE`,
  `Papers.«arxiv-2603.04994».linControlMat_affineLinearSDE`,
  `Papers.«arxiv-2603.04994».linObsMat_affineLinearSDE`,
  `Papers.«arxiv-2603.04994».affineLinear_expected_pathCost_eq_statLinApproxCost`.

## Source correspondence

- `arXiv:2603.04994v1`, Section "Results" (exactness in the linear-Gaussian case).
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

/-! ### 3. Zero Approximation Error in the Affine-Linear Gaussian Case -/

section AffineLinearZeroError

/-- Affine-linear partially observed controlled SDE with state- and control-independent diffusions:
$$dx_t = \bigl(A(t)\,x_t + B(t)\,u_t + d(t)\bigr)\,dt + G(t)\,dw_t, \qquad
  dy_t = \bigl(C(t)\,x_t + c(t)\bigr)\,dt + H(t)\,dv_t.$$ -/
def affineLinearSDE {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    PartiallyObservedSDE n m p k where
  drift t x u := A t *ᵥ x + B t *ᵥ u + d t
  diff t _ _ := G t
  obsDrift t x := C t *ᵥ x + c t
  obsDiff t _ := H t

@[simp, grind =]
theorem affineLinearSDE_drift {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (affineLinearSDE A B d C c G H).drift t x u = A t *ᵥ x + B t *ᵥ u + d t := rfl

@[simp, grind =]
theorem affineLinearSDE_diff {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (affineLinearSDE A B d C c G H).diff t x u = G t := rfl

@[simp, grind =]
theorem affineLinearSDE_obsDrift {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (x : Fin n → ℝ) :
    (affineLinearSDE A B d C c G H).obsDrift t x = C t *ᵥ x + c t := rfl

@[simp, grind =]
theorem affineLinearSDE_obsDiff {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (x : Fin n → ℝ) :
    (affineLinearSDE A B d C c G H).obsDiff t x = H t := rfl

@[simp, grind =]
theorem linStateMat_affineLinearSDE {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) :
    linStateMat (affineLinearSDE A B d C c G H) m_ol u_ol t = A t := by
  let Lx : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ A t *ᵥ x
        map_add' := Matrix.mulVec_add (A t)
        map_smul' := fun r x ↦ by simp [Matrix.mulVec_smul] }
  have hLx : HasFDerivAt (fun x ↦ (affineLinearSDE A B d C c G H).drift t x (u_ol t)) Lx
      (m_ol t) :=
    (Lx.hasFDerivAt.add_const (B t *ᵥ u_ol t)).add_const (d t)
  ext i j
  have hv := congrFun (linStateMat_mulVec_of_hasFDerivAt
    (affineLinearSDE A B d C c G H) m_ol u_ol t hLx (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Lx,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] using hv

@[simp, grind =]
theorem linControlMat_affineLinearSDE {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) :
    linControlMat (affineLinearSDE A B d C c G H) m_ol u_ol t = B t := by
  let Lu : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ B t *ᵥ u
        map_add' := Matrix.mulVec_add (B t)
        map_smul' := fun r u ↦ by simp [Matrix.mulVec_smul] }
  have hLu : HasFDerivAt (fun u ↦ (affineLinearSDE A B d C c G H).drift t (m_ol t) u) Lu
      (u_ol t) :=
    ((Lu.hasFDerivAt.const_add (A t *ᵥ m_ol t)).add_const (d t))
  ext i j
  have hv := congrFun (linControlMat_mulVec_of_hasFDerivAt
    (affineLinearSDE A B d C c G H) m_ol u_ol t hLu (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Lu,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] using hv

@[simp, grind =]
theorem linObsMat_affineLinearSDE {n m p k : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (d : ℝ → Fin n → ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (c : ℝ → Fin p → ℝ)
    (G : ℝ → Matrix (Fin n) (Fin k) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (m_ol : ℝ → Fin n → ℝ) (t : ℝ) :
    linObsMat (affineLinearSDE A B d C c G H) m_ol t = C t := by
  let Cx : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ C t *ᵥ x
        map_add' := Matrix.mulVec_add (C t)
        map_smul' := fun r x ↦ by simp [Matrix.mulVec_smul] }
  have hCx : HasFDerivAt (fun x ↦ (affineLinearSDE A B d C c G H).obsDrift t x) Cx (m_ol t) :=
    Cx.hasFDerivAt.add_const (c t)
  ext i j
  have hv := congrFun (linObsMat_mulVec_of_hasFDerivAt
    (affineLinearSDE A B d C c G H) m_ol t hCx (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Cx,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] using hv

private lemma quasiMeasurePreserving_coe_nnvolume :
    QuasiMeasurePreserving ((↑) : ℝ≥0 → ℝ) nnvolume volume :=
  ⟨NNReal.continuous_coe.measurable.aemeasurable, by
    rw [map_coe_nnvolume]; exact Measure.restrict_le_self.absolutelyContinuous⟩

private lemma isVectorMultiItoProcess_nominalMeanClamp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m p k : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {d : ℝ → Fin n → ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {c : ℝ → Fin p → ℝ}
    {G : ℝ → Matrix (Fin n) (Fin k) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hd : ContinuousOn d (Icc 0 T))
    {u_ol : ℝ → Fin m → ℝ} (hu_ol : MemOpenLoopL2 T u_ol)
    {m₀ : Fin n → ℝ} {m_ol : ℝ → Fin n → ℝ}
    (hm_ol : IsNominalMeanTrajOn (affineLinearSDE A B d C c G H) m₀ u_ol T m_ol) :
    ∃ a_m : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      IsVectorMultiItoProcess ℱ W P hW
        (fun s _ ↦ WithLp.toLp 2 (m_ol (min T (↑s : ℝ))))
        (fun _ ↦ WithLp.toLp 2 m₀) a_m 0 ∧
      (∀ᵐ s : ℝ≥0 ∂nnvolume, (↑s : ℝ) ≤ T → ∀ ω,
        a_m s ω = WithLp.toLp 2 (A (↑s : ℝ) *ᵥ m_ol (↑s : ℝ) +
          B (↑s : ℝ) *ᵥ u_ol (↑s : ℝ) + d (↑s : ℝ))) := by
  have hm_cont : ContinuousOn m_ol (Icc 0 T) := hm_ol.continuousOn hT
  let f_nom : ℝ → Fin n → ℝ := fun r ↦ A r *ᵥ m_ol r + B r *ᵥ u_ol r + d r
  have hf_lp : ∀ i : Fin n, MemLp (fun r ↦ f_nom r i) 2 (horizonMeasure T) := by
    intro i
    have hAd_cont : ContinuousOn (fun r ↦ (A r *ᵥ m_ol r + d r) i) (Icc 0 T) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      refine (continuousOn_finsetSum Finset.univ fun j _ ↦
        ((continuous_id.matrix_elem i j).comp_continuousOn hA).mul
          ((continuous_apply j).comp_continuousOn hm_cont)).add
        ((continuous_apply i).comp_continuousOn hd)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAd_cont
    have hAd_lp : MemLp (fun r ↦ (A r *ᵥ m_ol r + d r) i) 2 (horizonMeasure T) := by
      rw [horizonMeasure_def]
      exact MemLp.of_bound (hAd_cont.aestronglyMeasurable measurableSet_Icc) M₀
        ((ae_restrict_mem measurableSet_Icc).mono hM₀)
    have hBu_lp : MemLp (fun r ↦ (B r *ᵥ u_ol r) i) 2 (horizonMeasure T) := by
      have hterm : ∀ j : Fin m, MemLp (fun r ↦ B r i j * u_ol r j) 2 (horizonMeasure T) := by
        intro j
        have hBij : ContinuousOn (fun r ↦ B r i j) (Icc 0 T) :=
          (continuous_id.matrix_elem i j).comp_continuousOn hB
        obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBij
        have hu_j := hu_ol j
        rw [horizonMeasure_def] at hu_j ⊢
        refine (hu_j.norm.const_mul (max 0 MB)).mono'
          ((hBij.aestronglyMeasurable measurableSet_Icc).mul hu_j.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        change |B r i j * u_ol r j| ≤ max 0 MB * |u_ol r j|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hMB r hr).trans (le_max_right 0 MB)) (abs_nonneg _)
      have hsum : (fun r ↦ (B r *ᵥ u_ol r) i) = ∑ j : Fin m, fun r ↦ B r i j * u_ol r j := by
        ext r; simp [Matrix.mulVec, dotProduct]
      rw [hsum]
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
      · simp
      · intro j s hjs ih
        rw [Finset.sum_insert hjs]
        exact (hterm j).add ih
    have hrew : (fun r ↦ f_nom r i) =
        fun r ↦ (A r *ᵥ m_ol r + d r) i + (B r *ᵥ u_ol r) i := by
      ext r; simp only [f_nom, Pi.add_apply]; ring
    rw [hrew]; exact hAd_lp.add hBu_lp
  let g_mk : Fin n → ℝ → ℝ := fun i r ↦
    if r ∈ Icc 0 T then ((hf_lp i).aestronglyMeasurable.mk (fun s ↦ f_nom s i)) r else 0
  have hg_meas : ∀ i, Measurable (g_mk i) := fun i ↦
    Measurable.ite measurableSet_Icc
      (hf_lp i).aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const
  have hg_ae_Icc : ∀ i, ∀ᵐ r ∂(volume.restrict (Icc 0 T)), g_mk i r = f_nom r i := by
    intro i
    have hmk : (fun r ↦ f_nom r i) =ᵐ[volume.restrict (Icc 0 T)]
        (hf_lp i).aestronglyMeasurable.mk (fun s ↦ f_nom s i) := by
      rw [← horizonMeasure_def]; exact (hf_lp i).aestronglyMeasurable.ae_eq_mk
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmk] with r hr hmr
    simp only [g_mk, hr, ↓reduceIte, hmr]
  have hind_g : ∀ i, g_mk i = (Icc 0 T).indicator (g_mk i) := by
    intro i; ext r
    by_cases hr : r ∈ Icc 0 T
    · rw [Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr]
      dsimp only [g_mk]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
  have hg_lp_vol : ∀ i, MemLp (g_mk i) 2 volume := by
    intro i
    rw [hind_g i]
    have hflp : MemLp (fun r ↦ f_nom r i) 2 (volume.restrict (Icc 0 T)) := by
      rw [← horizonMeasure_def]; exact hf_lp i
    have hg_symm : (fun r ↦ f_nom r i) =ᵐ[volume.restrict (Icc 0 T)] g_mk i :=
      (hg_ae_Icc i).mono fun _ hr ↦ hr.symm
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (hflp.ae_eq hg_symm)
  have hg_int_vol : ∀ i, Integrable (g_mk i) volume := by
    intro i
    rw [hind_g i, integrable_indicator_iff measurableSet_Icc]
    exact ((hg_lp_vol i).restrict (Icc 0 T)).integrable one_le_two
  let a_m : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
    fun s _ ↦ WithLp.toLp 2 fun i ↦ g_mk i (↑s : ℝ)
  have ha_bi : ∀ i, BrownianIntegrable ℱ P (fun s ω ↦ (a_m s ω).ofLp i) := by
    intro i
    have hpred : IsStronglyPredictable ℱ (fun s _ ↦ g_mk i (↑s : ℝ)) :=
      ((hg_meas i).comp NNReal.continuous_coe.measurable).stronglyMeasurable.comp_measurable
        (Filtration.measurable_fst_predictable (ℱ := ℱ))
    refine ⟨hpred, fun U ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hmap_lp : MemLp (g_mk i) 2 (Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume) := by
      rw [map_coe_nnvolume]; exact (hg_lp_vol i).mono_measure Measure.restrict_le_self
    have hnn_lp : MemLp (fun s : ℝ≥0 ↦ g_mk i (↑s : ℝ)) 2 nnvolume :=
      (NNReal.isClosedEmbedding_coe.measurableEmbedding.memLp_map_measure_iff).mp hmap_lp
    have htm_lp : MemLp (fun s : ℝ≥0 ↦ g_mk i (↑s : ℝ)) 2 (timeMeasure U) := by
      rw [timeMeasure_eq_nnvolume_restrict]; exact hnn_lp.restrict (Ioc 0 U)
    exact htm_lp.comp_measurePreserving (measurePreserving_fst (μ := timeMeasure U) (ν := P))
  have hm_clamp_cont : Continuous (fun s : ℝ≥0 ↦ m_ol (min T (↑s : ℝ))) :=
    hm_cont.comp_continuous (continuous_const.min NNReal.continuous_coe)
      fun s ↦ ⟨le_min hT s.coe_nonneg, min_le_left T (↑s : ℝ)⟩
  refine ⟨a_m, ?_, ?_⟩
  · intro i
    rw [isMultiItoProcess_iff]
    have hi_cont : Continuous (fun s : ℝ≥0 ↦ m_ol (min T (↑s : ℝ)) i) :=
      (continuous_apply i).comp hm_clamp_cont
    have hi_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ m_ol (min T (↑s : ℝ)) i) :=
      hi_cont.measurable.stronglyMeasurable.comp_measurable
        (Filtration.measurable_fst_predictable (ℱ := ℱ))
    refine ⟨stronglyMeasurable_const, memLp_const _, hi_pred,
      .of_forall fun _ ↦ hi_cont, fun _ ↦ memLp_const _, ha_bi i,
      fun _ ↦ (brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩, fun t ↦ ?_⟩
    have hzero_all : ∀ᵐ ω ∂P, ∀ ch : Fin k ⊕ Fin p,
        (hW ch).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 :=
      ae_all_iff.mpr fun ch ↦ ((hW ch).itoIntegral_zero_indist (hW_cont ch)).ae_eq_eval t
    filter_upwards [hzero_all] with ω h0
    have hsum0 : (∑ ch : Fin k ⊕ Fin p, (hW ch).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω) = 0 :=
      Finset.sum_eq_zero fun ch _ ↦ h0 ch
    change m_ol (min T (↑t : ℝ)) i = m₀ i + (∫ s in Ioc 0 t, g_mk i (↑s : ℝ) ∂nnvolume) +
      ∑ ch : Fin k ⊕ Fin p, (hW ch).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω
    rw [hsum0, add_zero, setIntegral_Ioc_coe_nnvolume (g_mk i) t]
    have hf_nom_eq : (fun s ↦ (affineLinearSDE A B d C c G H).drift s (m_ol s) (u_ol s)) =
        f_nom := by
      ext s j; simp [f_nom, affineLinearSDE]
    rcases le_total (↑t : ℝ) T with htT | hTt
    · rw [min_eq_right htT]
      have hm_eq := congrFun (hm_ol.2.2 (↑t : ℝ) ⟨t.coe_nonneg, htT⟩) i
      rw [hf_nom_eq] at hm_eq
      have hf_int : IntervalIntegrable (fun r ↦ f_nom r i) volume 0 (↑t : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg]
        have hf_Icc : IntegrableOn (fun r ↦ f_nom r i) (Icc 0 T) := by
          change Integrable _ _; rw [← horizonMeasure_def]
          exact (hf_lp i).integrable one_le_two
        exact hf_Icc.mono_set (Icc_subset_Icc_right htT)
      have hint_apply : (∫ r in (0 : ℝ)..(↑t : ℝ), f_nom r) i =
          ∫ r in (0 : ℝ)..(↑t : ℝ), f_nom r i := by
        have hv_int : IntervalIntegrable f_nom volume 0 (↑t : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg]
          refine integrable_pi_iff.mpr fun j ↦ ?_
          have hj_Icc : IntegrableOn (fun r ↦ f_nom r j) (Icc 0 T) := by
            change Integrable _ _; rw [← horizonMeasure_def]
            exact (hf_lp j).integrable one_le_two
          exact hj_Icc.mono_set (Icc_subset_Icc_right htT)
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          i).intervalIntegral_comp_comm hv_int).symm
      rw [Pi.add_apply, hint_apply] at hm_eq
      rw [hm_eq]; congr 1
      refine (intervalIntegral.integral_congr_ae ?_).symm
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hg_ae_Icc i)] with r hr hru
      rw [uIoc_of_le t.coe_nonneg] at hru
      exact hr ⟨hru.1.le, hru.2.trans htT⟩
    · rw [min_eq_left hTt]
      have hm_eq := congrFun (hm_ol.2.2 T ⟨hT, le_rfl⟩) i
      rw [hf_nom_eq] at hm_eq
      have hv_int : IntervalIntegrable f_nom volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
        refine integrable_pi_iff.mpr fun j ↦ ?_
        rw [← horizonMeasure_def]
        exact (hf_lp j).integrable one_le_two
      have hint_apply : (∫ r in (0 : ℝ)..T, f_nom r) i = ∫ r in (0 : ℝ)..T, f_nom r i :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).intervalIntegral_comp_comm
          hv_int).symm
      rw [Pi.add_apply, hint_apply] at hm_eq
      have hg_0T : (∫ r in (0 : ℝ)..T, g_mk i r) = ∫ r in (0 : ℝ)..T, f_nom r i := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hg_ae_Icc i)] with r hr hru
        rw [uIoc_of_le hT] at hru
        exact hr ⟨hru.1.le, hru.2⟩
      have hg_Tt : (∫ r in T..(↑t : ℝ), g_mk i r) = 0 := by
        rw [intervalIntegral.integral_of_le hTt]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        dsimp only [g_mk]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr.1.not_ge h.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hg_int_vol i).intervalIntegrable) ((hg_int_vol i).intervalIntegrable),
        hg_Tt, add_zero, hg_0T, hm_eq]
  · have hall : ∀ᵐ r ∂volume, r ∈ Icc 0 T → ∀ i : Fin n, g_mk i r = f_nom r i := by
      have hvec := ae_all_iff.mpr hg_ae_Icc
      exact (ae_restrict_iff' measurableSet_Icc).mp hvec
    filter_upwards [quasiMeasurePreserving_coe_nnvolume.ae hall] with s hs hsT ω
    ext i
    exact hs ⟨s.coe_nonneg, hsT⟩ i

/-- **Exact statistical-linearization moment agreement and zero cost approximation error in the
affine-linear Gaussian case:** for `affineLinearSDE A B d C c G H` under the affine policy
$\pi(u^{\mathrm{ol}}, L)_t = u^{\mathrm{ol}}(t) + L(t)(\hat{x}_t - m^{\mathrm{ol}}(t))$ and the
linearized Kalman filter `IsLinearizedKalmanFilter`, the true closed-loop state and estimator
means equal $m^{\mathrm{ol}}(t)$, their covariances equal $\Sigma_L(t) + P(t)$ and $\Sigma_L(t)$,
and the true expected Bolza cost equals `statLinApproxCost cost T m_ol u_ol L P_cov Sgm_L` with
zero approximation error. -/
theorem affineLinear_expected_pathCost_eq_statLinApproxCost
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    {cost : QuadraticBolzaCost n m} {T : ℝ} (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {d : ℝ → Fin n → ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {c : ℝ → Fin p → ℝ}
    {G : ℝ → Matrix (Fin n) (Fin k) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hd : ContinuousOn d (Icc 0 T)) (hC : ContinuousOn C (Icc 0 T))
    (hG : ContinuousOn G (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    {u_ol : ℝ → Fin m → ℝ} (hu_ol : MemOpenLoopL2 T u_ol)
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀_symm : P₀.IsSymm)
    {P_cov Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP_ric : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t)
      (fun t ↦ G t * (G t)ᵀ) P₀ T P_cov)
    (hSgm : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P_cov t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P_cov t) 0 T Sgm_L)
    {ξ : Ω → Fin n → ℝ} (hξ_cov : vecCov P ξ = P₀)
    {m_ol : ℝ → Fin n → ℝ}
    (hm_ol : IsNominalMeanTrajOn (affineLinearSDE A B d C c G H) (vecMean P ξ) u_ol T m_ol)
    {x xhat : ℝ → Ω → Fin n → ℝ} {y : ℝ≥0 → Ω → Fin p → ℝ}
    (hsol : IsControlledPartiallyObservedSol (affineLinearSDE A B d C c G H) ℱ W P hW ξ
      (fun s ↦ x (s : ℝ)) y
      (fun s ω ↦ affineControlLaw u_ol L m_ol xhat (s : ℝ) ω))
    (hfilt : IsLinearizedKalmanFilter (affineLinearSDE A B d C c G H) ℱ W P hW
      (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) ξ (fun s ↦ x (s : ℝ))
      (fun s ω ↦ affineControlLaw u_ol L m_ol xhat (s : ℝ) ω)
      (fun s ↦ xhat (s : ℝ))) :
    (∀ t ∈ Icc 0 T,
      vecMean P (x t) = m_ol t ∧ vecMean P (xhat t) = m_ol t ∧
      vecCov P (fun ω ↦ xhat t ω - x t ω) = P_cov t ∧
      vecCov P (xhat t) = Sgm_L t ∧ vecCov P (x t) = Sgm_L t + P_cov t) ∧
    (∫ ω, cost.pathCost T (fun t ↦ x t ω)
        (fun t ↦ affineControlLaw u_ol L m_ol xhat t ω) ∂P =
      statLinApproxCost cost T m_ol u_ol L P_cov Sgm_L) := by
  obtain ⟨a_m, hM_ito, ha_m_eq⟩ :=
    isVectorMultiItoProcess_nominalMeanClamp hW_cont hT hA hB hd hu_ol hm_ol
  let δx : ℝ → Ω → Fin n → ℝ := fun t ω ↦ x t ω - m_ol (min T t)
  let δxhat : ℝ → Ω → Fin n → ℝ := fun t ω ↦ xhat t ω - m_ol (min T t)
  let δx₀ : Ω → Fin n → ℝ := fun ω ↦ ξ ω - vecMean P ξ
  have hξ_lp : ∀ i, MemLp (fun ω ↦ ξ ω i) 2 P := fun i ↦ (hsol.2.1 i).memLp_init
  have hδx₀_mean : vecMean P δx₀ = 0 := by
    ext i
    simp only [vecMean_apply, δx₀, Pi.sub_apply, Pi.zero_apply]
    rw [integral_sub ((hξ_lp i).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hδx₀_cov : vecCov P δx₀ = P₀ := by
    ext i j
    simp only [δx₀, vecCov_apply, Pi.sub_apply]
    rw [← hξ_cov, vecCov_apply]
    exact (covariance_sub_const_left ((hξ_lp i).integrable one_le_two) (vecMean P ξ i)).trans
      (covariance_sub_const_right ((hξ_lp j).integrable one_le_two) (vecMean P ξ j))
  have hdiff_x : stateNoiseDiffCol (affineLinearSDE A B d C c G H) (fun s ↦ x (↑s : ℝ))
      (fun s ω ↦ affineControlLaw u_ol L m_ol xhat (↑s : ℝ) ω) = linStateNoiseCol G := by
    ext ch s ω; cases ch <;> rfl
  have hdiff_hat : lkfNoiseDiffCol (affineLinearSDE A B d C c G H)
      (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) (fun s ↦ x (↑s : ℝ)) =
      linFilterNoiseCol (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) H := by
    ext ch s ω; cases ch <;> rfl
  have hx_ito' := hsol.2.1
  rw [hdiff_x] at hx_ito'
  have hhat_ito' : IsVectorMultiItoProcess ℱ W P hW
      (fun s ω ↦ WithLp.toLp 2 (xhat (↑s : ℝ) ω))
      (fun _ ↦ WithLp.toLp 2 (vecMean P ξ))
      (fun s ω ↦ WithLp.toLp 2 ((affineLinearSDE A B d C c G H).drift (↑s : ℝ) (xhat (↑s : ℝ) ω)
        (affineControlLaw u_ol L m_ol xhat (↑s : ℝ) ω) +
        kalmanGain (P_cov (↑s : ℝ)) (C (↑s : ℝ)) (H (↑s : ℝ)) *ᵥ
          ((affineLinearSDE A B d C c G H).obsDrift (↑s : ℝ) (x (↑s : ℝ) ω) -
            (affineLinearSDE A B d C c G H).obsDrift (↑s : ℝ) (xhat (↑s : ℝ) ω))))
      (linFilterNoiseCol (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) H) := by
    have h := hfilt; rwa [isLinearizedKalmanFilter_iff, hdiff_hat] at h
  have hδx_ito : IsVectorMultiItoProcess ℱ W P hW
      (fun s ω ↦ WithLp.toLp 2 (δx (↑s : ℝ) ω)) (fun ω ↦ WithLp.toLp 2 (δx₀ ω))
      ((fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2
        ((affineLinearSDE A B d C c G H).drift (↑s : ℝ) (x (↑s : ℝ) ω)
          (affineControlLaw u_ol L m_ol xhat (↑s : ℝ) ω))) - a_m)
      (linStateNoiseCol G) := by
    have hsub1 : ((fun (t : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2 ((fun s ↦ x (↑s : ℝ)) t ω)) -
        fun (s : ℝ≥0) (_ : Ω) ↦ WithLp.toLp 2 (m_ol (min T (↑s : ℝ)))) =
        fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2 (δx (↑s : ℝ) ω) := by
      ext s ω i; rfl
    have hsub0 : ((fun (ω : Ω) ↦ WithLp.toLp 2 (ξ ω)) -
        fun (_ : Ω) ↦ WithLp.toLp 2 (vecMean P ξ)) =
        fun ω ↦ WithLp.toLp 2 (δx₀ ω) := by
      ext ω i; rfl
    simpa only [hsub1, hsub0, sub_zero] using
      (hx_ito'.sub hW_cont hM_ito : IsVectorMultiItoProcess ℱ W P hW
        ((fun (t : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2 ((fun s ↦ x (↑s : ℝ)) t ω)) -
          fun (s : ℝ≥0) (_ : Ω) ↦ WithLp.toLp 2 (m_ol (min T (↑s : ℝ))))
        ((fun (ω : Ω) ↦ WithLp.toLp 2 (ξ ω)) - fun (_ : Ω) ↦ WithLp.toLp 2 (vecMean P ξ)) _
        (linStateNoiseCol G - 0))
  have hδxhat_ito : IsVectorMultiItoProcess ℱ W P hW
      (fun s ω ↦ WithLp.toLp 2 (δxhat (↑s : ℝ) ω)) 0
      ((fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2
        ((affineLinearSDE A B d C c G H).drift (↑s : ℝ) (xhat (↑s : ℝ) ω)
          (affineControlLaw u_ol L m_ol xhat (↑s : ℝ) ω) +
          kalmanGain (P_cov (↑s : ℝ)) (C (↑s : ℝ)) (H (↑s : ℝ)) *ᵥ
            ((affineLinearSDE A B d C c G H).obsDrift (↑s : ℝ) (x (↑s : ℝ) ω) -
              (affineLinearSDE A B d C c G H).obsDrift (↑s : ℝ) (xhat (↑s : ℝ) ω)))) - a_m)
      (linFilterNoiseCol (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) H) := by
    have hsub1 : ((fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2 (xhat (↑s : ℝ) ω)) -
        fun (s : ℝ≥0) (_ : Ω) ↦ WithLp.toLp 2 (m_ol (min T (↑s : ℝ)))) =
        fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2 (δxhat (↑s : ℝ) ω) := by
      ext s ω i; rfl
    simpa only [hsub1, sub_zero, sub_self] using
      (hhat_ito'.sub hW_cont hM_ito : IsVectorMultiItoProcess ℱ W P hW
        ((fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2 (xhat (↑s : ℝ) ω)) -
          fun (s : ℝ≥0) (_ : Ω) ↦ WithLp.toLp 2 (m_ol (min T (↑s : ℝ))))
        ((fun (_ : Ω) ↦ WithLp.toLp 2 (vecMean P ξ)) -
          fun (_ : Ω) ↦ WithLp.toLp 2 (vecMean P ξ)) _
        (linFilterNoiseCol (fun t ↦ kalmanGain (P_cov t) (C t) (H t)) H - 0))
  have ha_x_eq : ∀ᵐ s : ℝ≥0 ∂nnvolume, (↑s : ℝ) ≤ T → ∀ ω,
      ((fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2
        ((affineLinearSDE A B d C c G H).drift (↑s : ℝ) (x (↑s : ℝ) ω)
          (affineControlLaw u_ol L m_ol xhat (↑s : ℝ) ω))) - a_m) s ω =
      WithLp.toLp 2 (A (↑s : ℝ) *ᵥ δx (↑s : ℝ) ω +
        B (↑s : ℝ) *ᵥ (L (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω)) := by
    filter_upwards [ha_m_eq] with s has hsT ω
    change WithLp.toLp 2 _ - a_m s ω = _
    rw [has hsT ω]
    ext i
    simp only [affineLinearSDE_drift, affineControlLaw_def, δx, δxhat, min_eq_right hsT,
      PiLp.sub_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply,
      Pi.sub_apply]
    ring
  have ha_hat_eq : ∀ᵐ s : ℝ≥0 ∂nnvolume, (↑s : ℝ) ≤ T → ∀ ω,
      ((fun (s : ℝ≥0) (ω : Ω) ↦ WithLp.toLp 2
        ((affineLinearSDE A B d C c G H).drift (↑s : ℝ) (xhat (↑s : ℝ) ω)
          (affineControlLaw u_ol L m_ol xhat (↑s : ℝ) ω) +
          kalmanGain (P_cov (↑s : ℝ)) (C (↑s : ℝ)) (H (↑s : ℝ)) *ᵥ
            ((affineLinearSDE A B d C c G H).obsDrift (↑s : ℝ) (x (↑s : ℝ) ω) -
              (affineLinearSDE A B d C c G H).obsDrift (↑s : ℝ) (xhat (↑s : ℝ) ω)))) - a_m) s ω =
      WithLp.toLp 2 (A (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω +
        B (↑s : ℝ) *ᵥ (L (↑s : ℝ) *ᵥ δxhat (↑s : ℝ) ω) +
        kalmanGain (P_cov (↑s : ℝ)) (C (↑s : ℝ)) (H (↑s : ℝ)) *ᵥ
          (C (↑s : ℝ) *ᵥ (δx (↑s : ℝ) ω - δxhat (↑s : ℝ) ω))) := by
    filter_upwards [ha_m_eq] with s has hsT ω
    change WithLp.toLp 2 _ - a_m s ω = _
    rw [has hsT ω]
    have hobs_sub : (C (↑s : ℝ) *ᵥ x (↑s : ℝ) ω + c (↑s : ℝ)) -
        (C (↑s : ℝ) *ᵥ xhat (↑s : ℝ) ω + c (↑s : ℝ)) =
        C (↑s : ℝ) *ᵥ (δx (↑s : ℝ) ω - δxhat (↑s : ℝ) ω) := by
      have hdiff_state : x (↑s : ℝ) ω - xhat (↑s : ℝ) ω = δx (↑s : ℝ) ω - δxhat (↑s : ℝ) ω := by
        simp [δx, δxhat]
      rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, hdiff_state]
    ext i
    simp only [affineLinearSDE_drift, affineLinearSDE_obsDrift, hobs_sub, affineControlLaw_def,
      δxhat, min_eq_right hsT, PiLp.sub_apply, Matrix.mulVec_add,
      Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
    ring
  have hmom := repairedKalmanBucy_moments_on_Icc hW_cont hsol.1 hT hA hB hC hG hH hH_unit hL
    hP₀_symm hP_ric hSgm hδx₀_mean hδx₀_cov hδx_ito hδxhat_ito ha_x_eq ha_hat_eq
  have hmom_uncentered : ∀ t ∈ Icc 0 T,
      vecMean P (x t) = m_ol t ∧ vecMean P (xhat t) = m_ol t ∧
      vecCov P (fun ω ↦ xhat t ω - x t ω) = P_cov t ∧
      vecCov P (xhat t) = Sgm_L t ∧ vecCov P (x t) = Sgm_L t + P_cov t := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hmin : min T t = t := min_eq_right ht.2
    obtain ⟨⟨hmx0, hmhat0⟩, hcove, _, ⟨hcovhat, hcovx⟩⟩ := hmom t ht
    have hx_int : ∀ i, Integrable (fun ω ↦ x t ω i) P := by
      intro i
      have hlp := (hx_ito' i).memLp_X t.toNNReal
      dsimp only at hlp
      rw [hcoe] at hlp
      exact hlp.integrable one_le_two
    have hhat_int : ∀ i, Integrable (fun ω ↦ xhat t ω i) P := by
      intro i
      have hlp := (hhat_ito' i).memLp_X t.toNNReal
      dsimp only at hlp
      rw [hcoe] at hlp
      exact hlp.integrable one_le_two
    have hmx : vecMean P (x t) = m_ol t := by
      ext i
      have h0 := congrFun hmx0 i
      simp only [vecMean_apply, δx, hmin, Pi.sub_apply, Pi.zero_apply] at h0 ⊢
      rw [integral_sub (hx_int i) (integrable_const _), integral_const, probReal_univ,
        one_smul] at h0
      exact sub_eq_zero.mp h0
    have hmhat : vecMean P (xhat t) = m_ol t := by
      ext i
      have h0 := congrFun hmhat0 i
      simp only [vecMean_apply, δxhat, hmin, Pi.sub_apply, Pi.zero_apply] at h0 ⊢
      rw [integral_sub (hhat_int i) (integrable_const _), integral_const, probReal_univ,
        one_smul] at h0
      exact sub_eq_zero.mp h0
    have herr_eq : (fun ω ↦ xhat t ω - x t ω) = fun ω ↦ δxhat t ω - δx t ω := by
      ext ω i; simp [δxhat, δx]
    have hcov_shift_x : vecCov P (x t) = vecCov P (δx t) := by
      ext i j
      simp only [δx, hmin, vecCov_apply, Pi.sub_apply]
      symm
      exact (covariance_sub_const_left (hx_int i) (m_ol t i)).trans
        (covariance_sub_const_right (hx_int j) (m_ol t j))
    have hcov_shift_hat : vecCov P (xhat t) = vecCov P (δxhat t) := by
      ext i j
      simp only [δxhat, hmin, vecCov_apply, Pi.sub_apply]
      symm
      exact (covariance_sub_const_left (hhat_int i) (m_ol t i)).trans
        (covariance_sub_const_right (hhat_int j) (m_ol t j))
    exact ⟨hmx, hmhat, herr_eq ▸ hcove, hcov_shift_hat.trans hcovhat, hcov_shift_x.trans hcovx⟩
  refine ⟨hmom_uncentered, ?_⟩
  have hcoeT : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT
  have hxT_lp : ∀ i : Fin n, MemLp (fun ω ↦ x T ω i) 2 P := by
    intro i
    have h := (hx_ito' i).memLp_X T.toNNReal
    dsimp only at h
    rw [hcoeT] at h
    exact h
  have hx_prod_lp : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ x p.1 p.2 i) 2
      ((horizonMeasure T).prod P) := by
    intro i
    have h := hx_ito' i
    dsimp only at h
    exact memLp_horizonMeasure_of_isMultiItoProcess hW_cont hT (x := fun r ω ↦ x r ω i) h
  have hhat_prod_lp : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ xhat p.1 p.2 i) 2
      ((horizonMeasure T).prod P) := by
    intro i
    have h := hhat_ito' i
    dsimp only at h
    exact memLp_horizonMeasure_of_isMultiItoProcess hW_cont hT (x := fun r ω ↦ xhat r ω i) h
  let Xhat_nn : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun s ω ↦ WithLp.toLp 2 (xhat (↑s : ℝ) ω)
  have hcm_cont : ContinuousOn
      (fun t : ℝ ↦ ∑ i : Fin n, (vecCrossMoment P (Xhat_nn t.toNNReal) (Xhat_nn t.toNNReal)) i i)
      (Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((matrixEntryCLM i i).continuous.comp
        ((hhat_ito'.continuous_vecCrossMoment hW_cont hsol.1 hhat_ito').comp
          continuous_real_toNNReal)).continuousOn
  obtain ⟨M_tr, hM_tr⟩ := isCompact_Icc.exists_bound_of_continuousOn hcm_cont
  have hhat_bdd : ∀ t ∈ Icc 0 T, ∀ i : Fin n,
      Integrable (fun ω ↦ (xhat t ω i) ^ 2) P ∧ ∫ ω, (xhat t ω i) ^ 2 ∂P ≤ M_tr := by
    intro t ht i
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hlp_i : MemLp (fun ω ↦ xhat t ω i) 2 P := by
      have h := (hhat_ito' i).memLp_X t.toNNReal
      dsimp only at h
      rw [hcoe] at h
      exact h
    refine ⟨hlp_i.integrable_sq, ?_⟩
    have hnn_all : ∀ j : Fin n, 0 ≤ ∫ ω, (xhat t ω j) ^ 2 ∂P :=
      fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hle_sum : ∫ ω, (xhat t ω i) ^ 2 ∂P ≤ ∑ j : Fin n, ∫ ω, (xhat t ω j) ^ 2 ∂P :=
      Finset.single_le_sum (fun j _ ↦ hnn_all j) (Finset.mem_univ i)
    have hsum_eq : (∑ j : Fin n, ∫ ω, (xhat t ω j) ^ 2 ∂P) =
        ∑ j : Fin n, (vecCrossMoment P (Xhat_nn t.toNNReal) (Xhat_nn t.toNNReal)) j j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [vecCrossMoment_apply, Xhat_nn, hcoe, sq]
    have htr_le : ∑ j : Fin n, (vecCrossMoment P (Xhat_nn t.toNNReal) (Xhat_nn t.toNNReal)) j j ≤
        M_tr := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM_tr t ht)
    linarith
  have hm_cont : ContinuousOn m_ol (Icc 0 T) := hm_ol.continuousOn hT
  have hexp := expected_pathCost_affineControlLaw_eq_of_bddSecondMoment hT hcost hu_ol hL hm_cont
    hxT_lp hx_prod_lp hhat_prod_lp M_tr hhat_bdd
  rw [hexp, statLinApproxCost_def]
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_refl T⟩
  rw [quadraticMomentCost_def, quadraticMomentCost_def,
    (hmom_uncentered T hT_mem).1, (hmom_uncentered T hT_mem).2.2.2.2]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  obtain ⟨hmx, hmhat, _, hcovhat, hcovx⟩ := hmom_uncentered t ht
  rw [hmx, hmhat, hcovhat, hcovx]

end AffineLinearZeroError

end Papers.arxiv_2603_04994
