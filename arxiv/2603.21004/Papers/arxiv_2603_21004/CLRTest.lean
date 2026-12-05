module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21004.DensitySeparation

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Rotated CLR Test, Size Control, and Exponential Power Lower Bound

This module formalizes the rotated randomized CLR test, Kraft minimax upper bound, exact null
size control, and uniform alternative power lower bound from Section 3
of Moreira, Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`) under standard Lean axioms:

1. **Worst-case power--size gap and Kraft upper bound**: `testPowerSizeGap` and
   `any_test_power_size_gap_le_minHullTVDist`.
2. **Rotated randomized CLR test and exponential gap bound**: `clrTestRotated`,
   `clrPowerSizeGap`, measurability of `lrStat` and `condCriticalValue`,
   `clrTestRotated_isRandomizedTest`, null size control `clrTestRotated_null_power_le`, uniform
   alternative power lower bound `clrTestRotated_alt_power_ge`, and `clrPowerSizeGap_ge`.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 3, Kraft's minimax upper bound, and the
finite-sample size control and
power lower bound preceding Theorem 1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

section CLRTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma kronLeft_toEuclideanLin_apply {m : Type*}
    (A : Matrix m (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2 × ι)) (c : m) (i : ι) :
    ((A ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin v) (c, i) =
      A c 0 * v (0, i) + A c 1 * v (1, i) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_toLp, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp

private lemma measurable_lrStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (hS : S.PosDef) (β₀ : ℝ) :
    Measurable (lrStat S β₀) := by
  have hq_cont : ∀ β : ℝ, Continuous (quadObj S β) := fun β ↦ by
    have hfun : quadObj S β = fun vecR : EuclideanSpace ℝ (Fin 2 × ι) ↦
        ‖((CFC.sqrt (quadCovMatrix S β))⁻¹ * kronRowMat (bVec β)).toEuclideanLin vecR‖ ^ 2 := by
      ext vecR
      rw [quadObj_def,
        ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt (posDef_quadCovMatrix hS β)]
      congr 2; ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hfun]; fun_prop
  have h_toLp : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.continuous
  have h_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv.continuous
  have hinf_eq : ∀ vecR : EuclideanSpace ℝ (Fin 2 × ι),
      sInf (Set.range fun β : ℝ ↦ quadObj S β vecR) = ⨅ q : ℚ, quadObj S (q : ℝ) vecR := by
    intro vecR
    have hcont_β : Continuous (fun β : ℝ ↦ quadObj S β vecR) := by
      have hfun : (fun β : ℝ ↦ quadObj S β vecR) = fun β : ℝ ↦
          ⟪(kronRowMat (bVec β)).toEuclideanLin vecR,
            (quadCovMatrix S β)⁻¹.toEuclideanLin
              ((kronRowMat (bVec β)).toEuclideanLin vecR)⟫ := by
        ext β; rw [quadObj_def, ProbabilityTheory.mahalanobisForm_def]
      rw [hfun]
      have hkron_cont : Continuous (fun β : ℝ ↦ (kronRowMat (bVec β)).toEuclideanLin vecR) := by
        refine h_toLp.comp (continuous_pi fun i ↦ ?_)
        have hentry : (fun β : ℝ ↦ ((kronRowMat (bVec β)).toEuclideanLin vecR) i) =
            fun β : ℝ ↦ (-β) * vecR (1, i) + vecR (0, i) := funext fun β ↦ by
          simp only [kronRowMat_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, Matrix.submatrix_apply, id_eq,
            Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
          rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
              (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
            Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
              (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
          simp [bVec_def]
          ring
        change Continuous (fun β : ℝ ↦ ((kronRowMat (bVec β)).toEuclideanLin vecR) i)
        rw [hentry]
        exact (continuous_id.neg.mul continuous_const).add continuous_const
      have hinv_cont : Continuous (fun β : ℝ ↦ (quadCovMatrix S β)⁻¹) := by
        have hrew : (fun β : ℝ ↦ (quadCovMatrix S β)⁻¹) =
            fun β : ℝ ↦ (quadCovMatrix S β).det⁻¹ • (quadCovMatrix S β).adjugate := by
          ext β i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
        rw [hrew]
        exact ((continuous_quadCovMatrix S).matrix_det.inv₀ fun β ↦
          (posDef_quadCovMatrix hS β).det_pos.ne').smul
          (continuous_quadCovMatrix S).matrix_adjugate
      have hmat_vec_cont : Continuous (fun β : ℝ ↦
          (quadCovMatrix S β)⁻¹.toEuclideanLin ((kronRowMat (bVec β)).toEuclideanLin vecR)) := by
        refine h_toLp.comp (continuous_pi fun i ↦ ?_)
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        refine continuous_sum_finset fun j _ ↦ ?_
        exact ((continuous_apply j).comp ((continuous_apply i).comp hinv_cont)).mul
          ((continuous_apply j).comp (h_ofLp.comp hkron_cont))
      exact hkron_cont.inner hmat_vec_cont
    have hbdd_all := bddBelow_range_quadObj hS vecR
    have hbdd_rat : BddBelow (Set.range fun q : ℚ ↦ quadObj S (q : ℝ) vecR) :=
      ⟨0, by rintro _ ⟨q, rfl⟩; exact quadObj_nonneg hS (q : ℝ) vecR⟩
    refine le_antisymm (le_ciInf fun q ↦ csInf_le hbdd_all ⟨(q : ℝ), rfl⟩)
      (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨β, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem0 : β ∈ (fun b : ℝ ↦ quadObj S b vecR) ⁻¹' Iio (quadObj S β vecR + ε) := by
      change quadObj S β vecR < quadObj S β vecR + ε; linarith
    obtain ⟨q, hqU⟩ := Rat.denseRange_cast.exists_mem_open
      (hcont_β.isOpen_preimage _ isOpen_Iio) ⟨β, hmem0⟩
    have hq' : quadObj S (q : ℝ) vecR < quadObj S β vecR + ε := hqU
    exact (ciInf_le hbdd_rat q).trans hq'.le
  have hinf_meas : Measurable (fun vecR : EuclideanSpace ℝ (Fin 2 × ι) ↦
      sInf (Set.range fun β : ℝ ↦ quadObj S β vecR)) := by
    simp_rw [hinf_eq]; exact Measurable.iInf fun q ↦ (hq_cont (q : ℝ)).measurable
  have hlr : lrStat S β₀ = fun vecR ↦
      quadObj S β₀ vecR - sInf (Set.range fun β : ℝ ↦ quadObj S β vecR) :=
    funext fun vecR ↦ lrStat_def S β₀ vecR
  rw [hlr]
  exact (hq_cont β₀).measurable.sub hinf_meas

private lemma chiSqQuantile_mem_condCriticalValue_set
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (t : EuclideanSpace ℝ ι) :
    chiSqQuantile (Fintype.card ι) α ∈
      {c : ℝ | (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real
        {s | c < lrStat S β₀ (reconstructVecR S β₀ s t)} ≤ α} := by
  let q := chiSqQuantile (Fintype.card ι) α
  let P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  change P₀.real {s | q < lrStat S β₀ (reconstructVecR S β₀ s t)} ≤ α
  have hsub : {s : EuclideanSpace ℝ ι | q < lrStat S β₀ (reconstructVecR S β₀ s t)} ⊆
      {s : EuclideanSpace ℝ ι | q < ‖s‖ ^ 2} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    calc
      q < lrStat S β₀ (reconstructVecR S β₀ s t) := hs
      _ ≤ quadObj S β₀ (reconstructVecR S β₀ s t) := lrStat_le_quadObj_beta0 hS β₀ _
      _ = arStat S β₀ (reconstructVecR S β₀ s t) := quadObj_beta0_eq_arStat hS β₀ _
      _ = ‖pivotalStat S β₀ (reconstructVecR S β₀ s t)‖ ^ 2 := arStat_def _ _ _
      _ = ‖s‖ ^ 2 := by rw [pivotalStat_reconstructVecR hS β₀ s t]
  have hchi_law : P₀.map (fun s : EuclideanSpace ℝ ι ↦ ‖s‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Fintype.card ι) := by
    have hfun : (fun s : EuclideanSpace ℝ ι ↦ ‖s‖ ^ 2) = ProbabilityTheory.mahalanobisForm 1 :=
      funext fun s ↦ (ProbabilityTheory.mahalanobisForm_one s).symm
    rw [hfun]
    exact ProbabilityTheory.map_mahalanobisForm_multivariateGaussian_zero Matrix.PosDef.one
  have hprob_inst : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hprob_eq : P₀.real {s : EuclideanSpace ℝ ι | q < ‖s‖ ^ 2} =
      1 - cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) q := by
    change P₀.real ((fun s : EuclideanSpace ℝ ι ↦ ‖s‖ ^ 2) ⁻¹' Set.Ioi q) = _
    rw [← map_measureReal_apply (by fun_prop) measurableSet_Ioi, hchi_law,
      MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hq_le : 1 - α ≤ cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) q := by
    dsimp [q]; rw [chiSqQuantile_def]
    exact MeasureTheory.Measure.le_cdf_quantile _ (by linarith [hα.1])
  exact (measureReal_mono hsub).trans (by linarith)

private lemma measurable_condCriticalValue_lr (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ)
    (hS : S.PosDef) (β₀ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable (condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α) := by
  let P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  let ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun s t ↦ lrStat S β₀ (reconstructVecR S β₀ s t)
  have hψ_meas : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ψ p.2 p.1) := by
    refine (measurable_lrStat S hS β₀).comp ?_; simp_rw [reconstructVecR_def]; fun_prop
  have hanti : ∀ t : EuclideanSpace ℝ ι, Antitone (fun c : ℝ ↦ P₀.real {s | c < ψ s t}) :=
    fun _ _ _ hc ↦ measureReal_mono fun _ hs ↦ lt_of_le_of_lt hc hs
  have hbdd : ∀ t : EuclideanSpace ℝ ι, BddBelow {c : ℝ | P₀.real {s | c < ψ s t} ≤ α} := fun t ↦ by
    refine ⟨0, fun c hc ↦ ?_⟩
    by_contra hc_neg; push Not at hc_neg
    have huniv : {s : EuclideanSpace ℝ ι | c < ψ s t} = Set.univ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hc_neg.trans_le (lrStat_nonneg hS β₀ _)
    dsimp [P₀] at hc; rw [huniv, probReal_univ] at hc; linarith [hα.2]
  have hiff_rat : ∀ (t : EuclideanSpace ℝ ι) (y : ℝ),
      condCriticalValue ψ α t < y ↔
        ∃ q : ℚ, (q : ℝ) < y ∧ P₀.real {s | (q : ℝ) < ψ s t} ≤ α := by
    intro t y; rw [condCriticalValue_def]; constructor
    · intro hlt
      obtain ⟨c, hc_mem, hc_lt⟩ := exists_lt_of_csInf_lt
        ⟨_, chiSqQuantile_mem_condCriticalValue_set hS β₀ hα t⟩ hlt
      obtain ⟨q, hcq, hqy⟩ := exists_rat_btwn hc_lt
      exact ⟨q, hqy, (hanti t hcq.le).trans hc_mem⟩
    · rintro ⟨q, hqy, hq_mem⟩; exact (csInf_le (hbdd t) hq_mem).trans_lt hqy
  have hmeas_q : ∀ q : ℚ,
      Measurable (fun t : EuclideanSpace ℝ ι ↦ P₀.real {s | (q : ℝ) < ψ s t}) := fun q ↦ by
    let A : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := {p | (q : ℝ) < ψ p.2 p.1}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hψ_meas
    have heq : (fun t : EuclideanSpace ℝ ι ↦ P₀.real {s | (q : ℝ) < ψ s t}) =
        fun t ↦ (∫⁻ s : EuclideanSpace ℝ ι,
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, s) ∂P₀).toReal := by
      ext t
      have hsec : (fun s ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, s)) =
          {s | (q : ℝ) < ψ s t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext s; by_cases hs : (q : ℝ) < ψ s t <;> simp [A, hs]
      have hslice_meas : MeasurableSet {s | (q : ℝ) < ψ s t} := hA.preimage measurable_prodMk_left
      rw [hsec, MeasureTheory.lintegral_indicator_const hslice_meas, one_mul]; rfl
    rw [heq]; exact (measurable_const.indicator hA).lintegral_prod_right'.ennreal_toReal
  refine measurable_of_Iio fun y ↦ ?_
  have hpre : condCriticalValue ψ α ⁻¹' Set.Iio y =
      ⋃ q : ℚ, if (q : ℝ) < y then {t | P₀.real {s | (q : ℝ) < ψ s t} ≤ α} else ∅ := by
    ext t; simp only [Set.mem_preimage, Set.mem_Iio, hiff_rat, Set.mem_iUnion]; constructor
    · rintro ⟨q, hqy, hq_mem⟩; exact ⟨q, by simp [hqy, hq_mem]⟩
    · rintro ⟨q, hq⟩; split_ifs at hq with hqy
      · exact ⟨q, hqy, hq⟩
      · simp at hq
  rw [hpre]
  refine MeasurableSet.iUnion fun q ↦ ?_
  split_ifs
  · exact measurableSet_le (hmeas_q q) measurable_const
  · exact MeasurableSet.empty

/-- Worst-case power--size gap $\inf_{g \in \mathcal{C}_1(d)} \mathbb{E}_g[\psi(R_0)] -
\sup_{f \in \mathcal{C}_0} \mathbb{E}_f[\psi(R_0)]$ of a test $\psi$ on $\mathbb{R}^{2k}$. -/
def testPowerSizeGap (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2 × ι) → ℝ) : ℝ :=
  sInf ((fun g : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
      ProbabilityTheory.testPower ψ (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) ''
    altDensityHull S β₀ d) -
    sSup ((fun f : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
      ProbabilityTheory.testPower ψ (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ''
    nullDensityHull S β₀)

lemma testPowerSizeGap_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2 × ι) → ℝ) :
    testPowerSizeGap S β₀ d ψ =
      sInf ((fun g : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
          ProbabilityTheory.testPower ψ (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) ''
        altDensityHull S β₀ d) -
        sSup ((fun f : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
          ProbabilityTheory.testPower ψ (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ''
        nullDensityHull S β₀) := by
  unfold testPowerSizeGap; rfl

/-- Kraft's upper bound (`\citet{Kraft55}`): the power--size gap of any randomized test
cannot exceed `minHullTVDist S β₀ d`. -/
theorem any_test_power_size_gap_le_minHullTVDist [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {ψ : EuclideanSpace ℝ (Fin 2 × ι) → ℝ} (hψ : ProbabilityTheory.IsRandomizedTest ψ) :
    testPowerSizeGap S β₀ d ψ ≤ minHullTVDist S β₀ d := by
  rw [minHullTVDist_def, ← ProbabilityTheory.kraft_minimax_tvDist volume
    (nullDensityHull S β₀) (altDensityHull S β₀ d)
    (nullDensityHull_nonempty S β₀)
    (by rw [nullDensityHull_def]; exact convex_convexHull ℝ _)
    (fun f hf ↦ isProbDensity_of_mem_nullDensityHull hS β₀ hf)
    (altDensityHull_nonempty hS β₀ hd)
    (by rw [altDensityHull_def]; exact convex_convexHull ℝ _)
    (fun g hg ↦ isProbDensity_of_mem_altDensityHull hS β₀ d hg)]
  refine ⟨ψ, hψ, fun f hf g hg ↦ ?_⟩
  have hbdd_alt : BddBelow ((fun g' : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
      ProbabilityTheory.testPower ψ (volume.withDensity fun x ↦ ENNReal.ofReal (g' x))) ''
    altDensityHull S β₀ d) :=
    ⟨0, by rintro _ ⟨g', _, rfl⟩; exact hψ.testPower_nonneg _⟩
  have hbdd_null : BddAbove ((fun f' : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
      ProbabilityTheory.testPower ψ (volume.withDensity fun x ↦ ENNReal.ofReal (f' x))) ''
    nullDensityHull S β₀) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f', hf', rfl⟩
    obtain ⟨_, hf'_nn, hf'_int, hf'_one⟩ := isProbDensity_of_mem_nullDensityHull hS β₀ hf'
    have hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f' x)) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ .univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf'_int (ae_of_all _ hf'_nn), hf'_one,
        ENNReal.ofReal_one]
    exact hψ.testPower_le_one _
  rw [testPowerSizeGap_def]
  linarith [csInf_le hbdd_alt ⟨g, hg, rfl⟩, le_csSup hbdd_null ⟨f, hf, rfl⟩]

/-- CLR rejection indicator expressed as a function of the rotated vector
$r_0 = \mathrm{vec}(R_0)$. -/
def clrTestRotated (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ α : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  if condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
      (sufficientStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)) <
    lrStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀) then 1 else 0

lemma clrTestRotated_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ α : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 2 × ι)) :
    clrTestRotated S β₀ α r₀ =
      if condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
          (sufficientStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)) <
        lrStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)
      then 1 else 0 := by
  unfold clrTestRotated; rfl

/-- Worst-case power--size gap of the CLR test at separation level $d$ and nominal size $\alpha$. -/
def clrPowerSizeGap (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d α : ℝ) : ℝ :=
  testPowerSizeGap S β₀ d (clrTestRotated S β₀ α)

lemma clrPowerSizeGap_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d α : ℝ) :
    clrPowerSizeGap S β₀ d α = testPowerSizeGap S β₀ d (clrTestRotated S β₀ α) := by
  unfold clrPowerSizeGap; rfl

/-- For any $\alpha \in (0, 1)$ and positive-definite $S$, `clrTestRotated S β₀ α` is a
randomized test. -/
theorem clrTestRotated_isRandomizedTest {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.IsRandomizedTest (clrTestRotated S β₀ α) := by
  rw [ProbabilityTheory.isRandomizedTest_iff]
  have hrec_meas : Measurable
      (fun r₀ : EuclideanSpace ℝ (Fin 2 × ι) ↦
        ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀) := by fun_prop
  have hcv_meas : Measurable (fun r₀ : EuclideanSpace ℝ (Fin 2 × ι) ↦
      condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
        (sufficientStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀))) :=
    (measurable_condCriticalValue_lr S hS β₀ hα).comp
      ((measurable_sufficientStat S β₀).comp hrec_meas)
  have hlr_meas : Measurable (fun r₀ : EuclideanSpace ℝ (Fin 2 × ι) ↦
      lrStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)) :=
    (measurable_lrStat S hS β₀).comp hrec_meas
  refine ⟨?_, fun r₀ ↦ ?_⟩
  · have hfun : clrTestRotated S β₀ α = fun r₀ ↦
        if condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
            (sufficientStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)) <
          lrStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)
        then (1 : ℝ) else 0 := funext (clrTestRotated_def S β₀ α)
    rw [hfun]
    exact Measurable.ite (measurableSet_lt hcv_meas hlr_meas) measurable_const measurable_const
  · rw [clrTestRotated_def]; split_ifs <;> simp

private lemma hasLaw_unrotate_rotatedGaussian {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ Δ : ℝ) (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun r₀ : EuclideanSpace ℝ (Fin 2 × ι) ↦
        ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)
      (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S)
      (multivariateGaussian (vecOuter μ (aVec Δ)) (rotatedCov S β₀)) := by
  have hS0 : (rotatedCov S β₀).PosDef := posDef_rotatedCov hS β₀
  have hmean : ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin
      (vecOuter μ (aVec Δ)) = vecOuter μ (aVec (β₀ + Δ)) := by
    ext ⟨c, i⟩
    rw [kronLeft_toEuclideanLin_apply]
    fin_cases c
    · simp [rotMatrixInv_apply, vecOuter_apply, aVec_def]; ring
    · simp [rotMatrixInv_apply, vecOuter_apply, aVec_def]
  have hcov : ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * rotatedCov S β₀ *
      ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ = S := by
    rw [rotatedCov_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
      Matrix.transpose_one]
    have hL : ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
        ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.transpose_mul, rotMatrix_mul_inv,
        Matrix.transpose_one, Matrix.one_kronecker_one]
    have hR : (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
        (rotMatrixInv β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, rotMatrix_mul_inv, Matrix.one_kronecker_one]
    calc
      ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
          (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))) *
          (rotMatrixInv β₀ ⊗ₖ (1 : Matrix ι ι ℝ))
          = (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
              ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))) * S *
            ((rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
              (rotMatrixInv β₀ ⊗ₖ (1 : Matrix ι ι ℝ))) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  refine HasLaw.mk (by fun_prop) ?_
  simpa only [add_zero, hmean, hcov] using
    TauCeti.Probability.map_affine_multivariateGaussian (vecOuter μ (aVec Δ))
      hS0.posSemidef ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) 0

private lemma testPower_clrTestRotated_eq_measureReal {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ν : Measure (EuclideanSpace ℝ (Fin 2 × ι))} :
    ProbabilityTheory.testPower (clrTestRotated S β₀ α) ν =
      ν.real {r₀ | condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
          (sufficientStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)) <
        lrStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)} := by
  let E := {r₀ : EuclideanSpace ℝ (Fin 2 × ι) |
    condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
        (sufficientStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)) <
      lrStat S β₀ (((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀)}
  have hrec_meas : Measurable
      (fun r₀ : EuclideanSpace ℝ (Fin 2 × ι) ↦
        ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀) := by fun_prop
  have hE : MeasurableSet E :=
    measurableSet_lt
      ((measurable_condCriticalValue_lr S hS β₀ hα).comp
        ((measurable_sufficientStat S β₀).comp hrec_meas))
      ((measurable_lrStat S hS β₀).comp hrec_meas)
  have hind : clrTestRotated S β₀ α = E.indicator 1 := by
    ext r₀
    rw [clrTestRotated_def]
    change (if r₀ ∈ E then (1 : ℝ) else 0) = E.indicator 1 r₀
    by_cases hr : r₀ ∈ E <;> simp [hr]
  rw [ProbabilityTheory.testPower_def, hind, integral_indicator_one hE]

private lemma testPower_withDensity_add_smul {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {ψ f₁ f₂ : X → ℝ} (hψ : ProbabilityTheory.IsRandomizedTest ψ)
    (hm₁ : Measurable f₁) (hnn₁ : ∀ x, 0 ≤ f₁ x) (hint₁ : Integrable f₁ ν)
    (hm₂ : Measurable f₂) (hnn₂ : ∀ x, 0 ≤ f₂ x) (hint₂ : Integrable f₂ ν)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ProbabilityTheory.testPower ψ
        (ν.withDensity fun x ↦ ENNReal.ofReal ((u • f₁ + v • f₂) x)) =
      u * ProbabilityTheory.testPower ψ (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) +
        v * ProbabilityTheory.testPower ψ (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) := by
  have hcomb_m : Measurable (u • f₁ + v • f₂) := (hm₁.const_smul u).add (hm₂.const_smul v)
  have hcomb_nn : ∀ x, 0 ≤ (u • f₁ + v • f₂) x := fun x ↦
    add_nonneg (mul_nonneg hu (hnn₁ x)) (mul_nonneg hv (hnn₂ x))
  have hpow : ∀ {h : X → ℝ}, Measurable h → (∀ x, 0 ≤ h x) →
      ProbabilityTheory.testPower ψ (ν.withDensity fun x ↦ ENNReal.ofReal (h x)) =
        ∫ x, ψ x * h x ∂ν := fun {h} hh_m hh_nn ↦ by
    rw [ProbabilityTheory.testPower_def,
      integral_withDensity_eq_integral_toReal_smul hh_m.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hh_nn x), smul_eq_mul, mul_comm]
  have hint_ψ1 : Integrable (fun x ↦ ψ x * f₁ x) ν :=
    Integrable.bdd_mul (c := 1) hint₁ hψ.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg x)]; exact hψ.le_one x)
  have hint_ψ2 : Integrable (fun x ↦ ψ x * f₂ x) ν :=
    Integrable.bdd_mul (c := 1) hint₂ hψ.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg x)]; exact hψ.le_one x)
  have hsplit : (fun x ↦ ψ x * (u • f₁ + v • f₂) x) =
      fun x ↦ u * (ψ x * f₁ x) + v * (ψ x * f₂ x) := by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpow hcomb_m hcomb_nn, hsplit, integral_add (hint_ψ1.const_mul u) (hint_ψ2.const_mul v),
    integral_const_mul, integral_const_mul, ← hpow hm₁ hnn₁, ← hpow hm₂ hnn₂]

/-- Size control of `clrTestRotated`: for every null mixture $f \in \mathcal{C}_0$, the
rejection probability of `clrTestRotated S β₀ α` is at most $\alpha$. -/
theorem clrTestRotated_null_power_le {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : EuclideanSpace ℝ (Fin 2 × ι) → ℝ} (hf : f ∈ nullDensityHull S β₀) :
    ProbabilityTheory.testPower (clrTestRotated S β₀ α)
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ≤ α := by
  have hrand := clrTestRotated_isRandomizedTest hS β₀ hα
  have hconv : Convex ℝ {h : EuclideanSpace ℝ (Fin 2 × ι) → ℝ |
      Measurable h ∧ (∀ x, 0 ≤ h x) ∧ Integrable h volume ∧
        ProbabilityTheory.testPower (clrTestRotated S β₀ α)
          (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ≤ α} := by
    rintro f₁ ⟨hm₁, hnn₁, hint₁, hle₁⟩ f₂ ⟨hm₂, hnn₂, hint₂, hle₂⟩ u v hu hv huv
    refine ⟨(hm₁.const_smul u).add (hm₂.const_smul v),
      fun x ↦ add_nonneg (mul_nonneg hu (hnn₁ x)) (mul_nonneg hv (hnn₂ x)),
      (hint₁.smul u).add (hint₂.smul v), ?_⟩
    rw [testPower_withDensity_add_smul volume hrand hm₁ hnn₁ hint₁ hm₂ hnn₂ hint₂ hu hv]
    calc
      u * ProbabilityTheory.testPower (clrTestRotated S β₀ α)
            (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) +
          v * ProbabilityTheory.testPower (clrTestRotated S β₀ α)
            (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x))
          ≤ u * α + v * α :=
            add_le_add (mul_le_mul_of_nonneg_left hle₁ hu) (mul_le_mul_of_nonneg_left hle₂ hv)
      _ = α := by linear_combination α * huv
  rw [nullDensityHull_def] at hf
  refine (convexHull_min ?_ hconv hf).2.2.2
  rintro _ ⟨μ, rfl⟩
  obtain ⟨hm, hnn, hint, _⟩ := isProbDensity_rotatedNormalDensity hS β₀ 0 μ
  refine ⟨hm, hnn, hint, ?_⟩
  rw [withDensity_rotatedNormalDensity hS β₀ 0 μ,
    testPower_clrTestRotated_eq_measureReal hS β₀ hα]
  let P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  let P_null : Measure (EuclideanSpace ℝ (Fin 2 × ι)) :=
    multivariateGaussian (vecOuter μ (aVec 0)) (rotatedCov S β₀)
  let vecR₀ : EuclideanSpace ℝ (Fin 2 × ι) → EuclideanSpace ℝ (Fin 2 × ι) := fun r₀ ↦
    ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin r₀
  let S_piv : EuclideanSpace ℝ (Fin 2 × ι) → EuclideanSpace ℝ ι := fun r₀ ↦
    pivotalStat S β₀ (vecR₀ r₀)
  let T : EuclideanSpace ℝ (Fin 2 × ι) → EuclideanSpace ℝ ι := fun r₀ ↦
    sufficientStat S β₀ (vecR₀ r₀)
  let ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun s t ↦
    lrStat S β₀ (reconstructVecR S β₀ s t)
  have hR₀ : HasLaw vecR₀ (multivariateGaussian (vecOuter μ (aVec (β₀ + 0))) S) P_null := by
    simpa only [add_zero] using hasLaw_unrotate_rotatedGaussian hS β₀ 0 μ
  have hS_law : HasLaw S_piv (multivariateGaussian 0 1) P_null :=
    hasLaw_pivotalStat_null hS β₀ μ (by simpa only [add_zero] using hR₀)
  have hind : IndepFun S_piv T P_null := indepFun_pivotalStat_sufficientStat hS β₀ 0 μ hR₀
  have hS_meas : Measurable S_piv :=
    (measurable_pivotalStat S β₀).comp (by dsimp [vecR₀]; fun_prop)
  have hT_meas : Measurable T :=
    (measurable_sufficientStat S β₀).comp (by dsimp [vecR₀]; fun_prop)
  have hψ_meas : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ψ p.1 p.2) := by
    refine (measurable_lrStat S hS β₀).comp ?_; simp_rw [reconstructVecR_def]; fun_prop
  let E_prod : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    {p | condCriticalValue ψ α p.2 < ψ p.1 p.2}
  have hE_prod : MeasurableSet E_prod :=
    measurableSet_lt ((measurable_condCriticalValue_lr S hS β₀ hα).comp measurable_snd) hψ_meas
  have hrec_eq : ∀ r₀, lrStat S β₀ (vecR₀ r₀) = ψ (S_piv r₀) (T r₀) := fun r₀ ↦ by
    dsimp [ψ, S_piv, T]; rw [reconstructVecR_pivotalStat_sufficientStat hS β₀]
  have hset_eq : {r₀ | condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
      (sufficientStat S β₀ (vecR₀ r₀)) < lrStat S β₀ (vecR₀ r₀)} =
      (fun r₀ ↦ (S_piv r₀, T r₀)) ⁻¹' E_prod := by
    ext r₀; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_prod, ← hrec_eq r₀]; rfl
  have hmap_prod : P_null.map (fun r₀ ↦ (S_piv r₀, T r₀)) = P₀.prod (P_null.map T) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable hT_meas.aemeasurable).mp hind,
      hS_law.map_eq]
  have hslice_le : ∀ t : EuclideanSpace ℝ ι, P₀.real {s | condCriticalValue ψ α t < ψ s t} ≤ α := by
    intro t
    let c₀ : ℝ := condCriticalValue ψ α t
    let A : ℕ → Set (EuclideanSpace ℝ ι) := fun m ↦ {s | c₀ + 1 / (m + 1 : ℝ) < ψ s t}
    have hA_mono : Monotone A := fun m n hmn s hs ↦ by
      have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by gcongr
      have hs' : c₀ + 1 / (m + 1 : ℝ) < ψ s t := hs
      exact lt_of_le_of_lt (by linarith) hs'
    have hA_union : (⋃ m : ℕ, A m) = {s | c₀ < ψ s t} := by
      ext s; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]; constructor
      · rintro ⟨m, hm⟩
        have hm_pos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
        linarith
      · intro hs
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
        refine ⟨m, ?_⟩
        have hm' : 1 / ((m : ℝ) + 1) < ψ s t - c₀ := hm
        linarith
    have hA_le : ∀ m : ℕ, P₀.real (A m) ≤ α := fun m ↦ by
      have hlt : condCriticalValue ψ α t < c₀ + 1 / (m + 1 : ℝ) := by
        dsimp [c₀]
        have hm_pos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
        linarith
      rw [condCriticalValue_def] at hlt
      obtain ⟨c, hc_mem, hc_lt⟩ := exists_lt_of_csInf_lt
        ⟨_, chiSqQuantile_mem_condCriticalValue_set hS β₀ hα t⟩ hlt
      exact (measureReal_mono fun s hs ↦ lt_of_le_of_lt hc_lt.le hs).trans hc_mem
    have htends_real : Tendsto (fun m ↦ P₀.real (A m)) atTop (𝓝 (P₀.real (⋃ m, A m))) :=
      (ENNReal.tendsto_toReal (measure_ne_top P₀ _)).comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hA_mono)
    rw [hA_union] at htends_real
    exact le_of_tendsto htends_real (Eventually.of_forall hA_le)
  rw [hset_eq, ← map_measureReal_apply (hS_meas.prodMk hT_meas) hE_prod, hmap_prod,
    Measure.real, Measure.prod_apply_symm hE_prod]
  have hlint_le : ∫⁻ t : EuclideanSpace ℝ ι, P₀ {s | (s, t) ∈ E_prod} ∂(P_null.map T) ≤
      ENNReal.ofReal α := by
    calc
      ∫⁻ t : EuclideanSpace ℝ ι, P₀ {s | (s, t) ∈ E_prod} ∂(P_null.map T)
          ≤ ∫⁻ _ : EuclideanSpace ℝ ι, ENNReal.ofReal α ∂(P_null.map T) := by
            refine lintegral_mono fun t ↦ ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
            exact ENNReal.ofReal_le_ofReal (hslice_le t)
      _ = ENNReal.ofReal α * (P_null.map T) univ := lintegral_const _
      _ = ENNReal.ofReal α := by
            have hprob_T : IsProbabilityMeasure (P_null.map T) :=
              (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
            simp
  calc
    (∫⁻ t : EuclideanSpace ℝ ι, P₀ {s | (s, t) ∈ E_prod} ∂(P_null.map T)).toReal
        ≤ (ENNReal.ofReal α).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = α := ENNReal.toReal_ofReal hα.1.le

private lemma clr_lower_bound_mono {k q d d' : ℝ} (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (hdd' : d ≤ d') :
    let x := max 0 (d - q)
    let x' := max 0 (d' - q)
    1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
        2 * Real.exp (-x ^ 2 / (128 * d)) ≤
      1 - 2 * k * Real.exp (-x' / (4 * k)) - 2 * k * Real.exp (-x' / (8 * k)) -
        2 * Real.exp (-x' ^ 2 / (128 * d')) := by
  intro x x'
  have hd'_nn : 0 ≤ d' := hd.trans hdd'
  have hxx' : x ≤ x' := max_le_max le_rfl (sub_le_sub_right hdd' q)
  have hx_nn : 0 ≤ x := le_max_left _ _
  have h1 : Real.exp (-x' / (4 * k)) ≤ Real.exp (-x / (4 * k)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hxx' (by positivity))
  have h2 : Real.exp (-x' / (8 * k)) ≤ Real.exp (-x / (8 * k)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hxx' (by positivity))
  have h3 : Real.exp (-x' ^ 2 / (128 * d')) ≤ Real.exp (-x ^ 2 / (128 * d)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div]; refine neg_le_neg ?_
    by_cases hxq : d ≤ q
    · have hx0 : x = 0 := max_eq_left (sub_nonpos.mpr hxq)
      have hzero : (0 : ℝ) ^ 2 / (128 * d) = 0 := by norm_num
      rw [hx0, hzero]; positivity
    · push Not at hxq
      have hd_pos : 0 < d := hq.trans_lt hxq
      have hd'_pos : 0 < d' := hd_pos.trans_le hdd'
      have hx_eq : x = d - q := max_eq_right (sub_pos.mpr hxq).le
      have hx'_eq : x' = d' - q := max_eq_right (sub_pos.mpr (hxq.trans_le hdd')).le
      rw [hx_eq, hx'_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (d' - q) ^ 2 * (128 * d) - (d - q) ^ 2 * (128 * d') =
          128 * (d' - d) * (d * d' - q ^ 2) := by ring
      have hprod_ge : q ^ 2 ≤ d * d' := by nlinarith [hxq.le, hdd']
      have hnonneg : 0 ≤ 128 * (d' - d) * (d * d' - q ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hdd')) (sub_nonneg.mpr hprod_ge)
      linarith
  have hm1 : 2 * k * Real.exp (-x' / (4 * k)) ≤ 2 * k * Real.exp (-x / (4 * k)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hm2 : 2 * k * Real.exp (-x' / (8 * k)) ≤ 2 * k * Real.exp (-x / (8 * k)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- Power lower bound of `clrTestRotated` over all alternative mixtures $g \in \mathcal{C}_1(d)$. -/
theorem clrTestRotated_alt_power_ge {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d : ℝ} (hd : 0 ≤ d)
    {g : EuclideanSpace ℝ (Fin 2 × ι) → ℝ} (hg : g ∈ altDensityHull S β₀ d) :
    let k : ℝ := Fintype.card ι
    let q : ℝ := chiSqQuantile k α
    let x : ℝ := max 0 (d - q)
    1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
        2 * Real.exp (-x ^ 2 / (128 * d)) ≤
      ProbabilityTheory.testPower (clrTestRotated S β₀ α)
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  intro k q x
  let L := 1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
    2 * Real.exp (-x ^ 2 / (128 * d))
  have hrand := clrTestRotated_isRandomizedTest hS β₀ hα
  have hconv : Convex ℝ {h : EuclideanSpace ℝ (Fin 2 × ι) → ℝ |
      Measurable h ∧ (∀ x, 0 ≤ h x) ∧ Integrable h volume ∧
        L ≤ ProbabilityTheory.testPower (clrTestRotated S β₀ α)
          (volume.withDensity fun x ↦ ENNReal.ofReal (h x))} := by
    rintro f₁ ⟨hm₁, hnn₁, hint₁, hge₁⟩ f₂ ⟨hm₂, hnn₂, hint₂, hge₂⟩ u v hu hv huv
    refine ⟨(hm₁.const_smul u).add (hm₂.const_smul v),
      fun x ↦ add_nonneg (mul_nonneg hu (hnn₁ x)) (mul_nonneg hv (hnn₂ x)),
      (hint₁.smul u).add (hint₂.smul v), ?_⟩
    rw [testPower_withDensity_add_smul volume hrand hm₁ hnn₁ hint₁ hm₂ hnn₂ hint₂ hu hv]
    calc
      L = u * L + v * L := by linear_combination L * huv.symm
      _ ≤ u * ProbabilityTheory.testPower (clrTestRotated S β₀ α)
            (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) +
          v * ProbabilityTheory.testPower (clrTestRotated S β₀ α)
            (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) :=
            add_le_add (mul_le_mul_of_nonneg_left hge₁ hu) (mul_le_mul_of_nonneg_left hge₂ hv)
  rw [altDensityHull_def] at hg
  refine (convexHull_min ?_ hconv hg).2.2.2
  rintro _ ⟨Δ, μ, hd', rfl⟩
  obtain ⟨hm, hnn, hint, _⟩ := isProbDensity_rotatedNormalDensity hS β₀ Δ μ
  refine ⟨hm, hnn, hint, ?_⟩
  rw [withDensity_rotatedNormalDensity hS β₀ Δ μ,
    testPower_clrTestRotated_eq_measureReal hS β₀ hα]
  have hprop3 := clr_power_lower_bound hS β₀ Δ hα μ (hasLaw_unrotate_rotatedGaussian hS β₀ Δ μ)
  dsimp only at hprop3
  exact (clr_lower_bound_mono (k := Fintype.card ι) (Nat.cast_nonneg _)
    (chiSqQuantile_nonneg (Fintype.card ι) (Nat.cast_nonneg _) hα) hd hd').trans hprop3

/-- Explicit exponential lower bound on the worst-case power--size gap `clrPowerSizeGap`. -/
theorem clrPowerSizeGap_ge [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d : ℝ} (hd : 0 ≤ d) :
    let k : ℝ := Fintype.card ι
    let q : ℝ := chiSqQuantile k α
    let x : ℝ := max 0 (d - q)
    1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
        2 * Real.exp (-x ^ 2 / (128 * d)) - α ≤
      clrPowerSizeGap S β₀ d α := by
  intro k q x
  let L := 1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
    2 * Real.exp (-x ^ 2 / (128 * d))
  have hinf_ge : L ≤ sInf ((fun g : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
      ProbabilityTheory.testPower (clrTestRotated S β₀ α)
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) '' altDensityHull S β₀ d) :=
    le_csInf ((altDensityHull_nonempty hS β₀ hd).image _)
      (by rintro _ ⟨g, hg, rfl⟩; exact clrTestRotated_alt_power_ge hS β₀ hα hd hg)
  have hsup_le : sSup ((fun f : EuclideanSpace ℝ (Fin 2 × ι) → ℝ ↦
      ProbabilityTheory.testPower (clrTestRotated S β₀ α)
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) '' nullDensityHull S β₀) ≤ α :=
    csSup_le ((nullDensityHull_nonempty S β₀).image _)
      (by rintro _ ⟨f, hf, rfl⟩; exact clrTestRotated_null_power_le hS β₀ hα hf)
  rw [clrPowerSizeGap_def, testPowerSizeGap_def]
  linarith

end CLRTest

end Papers.arxiv_2603_21004

end
