module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Rishav Gupta, Li Zeyong,
   "Hardness Amplification for (Sparse) LPN", arXiv:2605.10056,
   https://arxiv.org/abs/2605.10056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10056.Finale

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic

/-!
# Joint Non-Vacuity Witnesses for Headline Amplification Theorems

This module provides unconditional, non-degenerate joint satisfiability witnesses demonstrating
that all hypotheses of every headline theorem in `Papers.arxiv_2605_10056` are simultaneously
inhabited on concrete intended-domain finite fields (`ZMod 2` and `ZMod 3`), concrete positive
parameters, and explicit solvers.

## Main results

* `Papers.arxiv_2605_10056.direct_product_amplification_nonvacuous`: non-degenerate witness for
  `direct_product_amplification`.
* `Papers.arxiv_2605_10056.main_gen_lpn_nonvacuous`, `main_lpn_nonvacuous`: non-degenerate
  witnesses for Theorems `thm: main_gen_lpn` (`ZMod 3`) and `thm: main_lpn` (`ZMod 2`).
* `Papers.arxiv_2605_10056.main_sparse_lpn_q_nonvacuous`, `main_sparse_lpn_nonvacuous`:
  non-degenerate witnesses for Theorems `thm: main_sparse_lpn_q` (`ZMod 3`) and
  `thm: main_sparse_lpn` (`ZMod 2`).
* `Papers.arxiv_2605_10056.finale_sparse_lpn_field_nonvacuous`,
  `finale_sparse_lpn_binary_nonvacuous`: non-degenerate witnesses for `approx_exact_q`,
  `approx_exact`, `finale_sparse_lpn_field` (`ZMod 3`), and `finale_sparse_lpn_binary` (`ZMod 2`).
-/

public section

namespace Papers.arxiv_2605_10056

open Real Matrix Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Helper Solvers and Elementary Bounds -/

/-- Threshold brute-force decoder turning a unique-decodability guarantee into a solver for
`lpnProblem`. -/
private noncomputable def thresholdSolver {F : Type} [CommRing F] [DecidableEq F]
    {m n : ℕ} (τ : ℝ) : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F) := by
  classical
  exact fun x ↦ PMF.pure
    (if h : ∃! s : Fin n → F, (hammingNorm (x.2 - x.1 *ᵥ s) : ℝ) ≤ τ then Classical.choose h else 0)

private lemma thresholdSolver_success_ge {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    [DecidableEq F] {m n : ℕ} (rowDist : PMF (Fin n → F)) (errDist : PMF F) (τ : ℝ) :
    ((lpnSampleDist m n rowDist errDist).toOuterMeasure
        {t | ∀ v : Fin n → F,
          (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}).toReal ≤
      successProb (lpnProblem m n rowDist errDist) (thresholdSolver τ) := by
  classical
  set G : Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    {t | ∀ v : Fin n → F,
      (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}
  rw [PMF.toOuterMeasure_apply_toReal, successProb_eq_experiment_toReal,
    DistributionalSearchProblem.experiment,
    PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top
      (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases ht : t ∈ G
  · simp only [ht, ↓reduceIte]
    have huniq : ∃! s : Fin n → F,
        (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ s) : ℝ) ≤ τ :=
      ⟨t.2.1, (ht t.2.1).mpr rfl, fun v hv ↦ (ht v).mp hv⟩
    have hchoose : Classical.choose huniq = t.2.1 :=
      (ht (Classical.choose huniq)).mp (Classical.choose_spec huniq).1
    have hsol : thresholdSolver τ (t.1, t.1 *ᵥ t.2.1 + t.2.2) = PMF.pure t.2.1 := by
      simp only [thresholdSolver, huniq, ↓reduceDIte, hchoose]
    have hmap : (((thresholdSolver τ) ((lpnProblem m n rowDist errDist).observe t)).map
        (fun s' ↦ @decide ((lpnProblem m n rowDist errDist).accepts t s')
          (Classical.propDecidable _))) true = 1 := by
      change ((thresholdSolver τ (t.1, t.1 *ᵥ t.2.1 + t.2.2)).map
        (fun s' ↦ @decide (s' = t.2.1) (Classical.propDecidable _))) true = 1
      rw [hsol, PMF.pure_map, PMF.pure_apply]
      simp
    change (lpnSampleDist m n rowDist errDist t).toReal ≤
      (lpnSampleDist m n rowDist errDist t *
        (((thresholdSolver τ) ((lpnProblem m n rowDist errDist).observe t)).map
          (fun s' ↦ @decide ((lpnProblem m n rowDist errDist).accepts t s')
            (Classical.propDecidable _))) true).toReal
    rw [hmap, mul_one]
  · simp only [ht, ↓reduceIte]
    exact ENNReal.toReal_nonneg

/-- Zero-noise linear-system solver: recovers the unique `s` with `A *ᵥ s = b` when one exists. -/
private noncomputable def exactZeroNoiseSolver {F : Type} [CommRing F]
    {m d : ℕ} : (Matrix (Fin m) (Fin d) F × (Fin m → F)) → PMF (Fin d → F) := by
  classical
  exact fun x ↦ PMF.pure (if h : ∃! s : Fin d → F, x.1 *ᵥ s = x.2 then Classical.choose h else 0)

private lemma exactZeroNoiseSolver_success_ge {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m d : ℕ} (rowDist : PMF (Fin d → F)) (errDist : PMF F) :
    ((lpnMatrixPMF rowDist m).toOuterMeasure {A | ∀ v : Fin d → F, v ≠ 0 → A *ᵥ v ≠ 0}).toReal *
        ((errDist 0).toReal ^ m) ≤
      successProb (lpnProblem m d rowDist errDist) exactZeroNoiseSolver := by
  classical
  rw [successProb_lpnProblem, PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs with hA
  · have hsum_s : (∑ s : Fin d → F, (PMF.uniformOfFintype (Fin d → F) s).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
      have h1 : (∑ s : Fin d → F, PMF.uniformOfFintype (Fin d → F) s) = 1 := by
        simpa [tsum_fintype] using (PMF.uniformOfFintype (Fin d → F)).tsum_coe
      rw [h1, ENNReal.toReal_one]
    have hterm_s : ∀ s : Fin d → F,
        (lpnMatrixPMF rowDist m A).toReal * (PMF.uniformOfFintype (Fin d → F) s).toReal *
            (errDist 0).toReal ^ m ≤
          ∑ e : Fin m → F,
            (lpnMatrixPMF rowDist m A).toReal * (PMF.uniformOfFintype (Fin d → F) s).toReal *
              (PMF.iid errDist m e).toReal *
              (exactZeroNoiseSolver (A, A *ᵥ s + e) s).toReal := by
      intro s
      have h0_le := Finset.single_le_sum (f := fun e : Fin m → F ↦
          (lpnMatrixPMF rowDist m A).toReal * (PMF.uniformOfFintype (Fin d → F) s).toReal *
            (PMF.iid errDist m e).toReal *
            (exactZeroNoiseSolver (A, A *ᵥ s + e) s).toReal)
        (fun _ _ ↦ by positivity) (Finset.mem_univ (0 : Fin m → F))
      have he0 : (PMF.iid errDist m (0 : Fin m → F)).toReal = (errDist 0).toReal ^ m := by
        rw [PMF.iid_apply]
        simp_rw [Pi.zero_apply]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      have huniq : ∃! s' : Fin d → F, A *ᵥ s' = A *ᵥ s + 0 := by
        refine ⟨s, by simp, fun s' hs' ↦ ?_⟩
        rw [add_zero] at hs'
        by_contra hne
        exact hA (s' - s) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hs', sub_self])
      have hchoose : Classical.choose huniq = s := by
        have hspec : A *ᵥ Classical.choose huniq = A *ᵥ s := by
          simpa using (Classical.choose_spec huniq).1
        by_contra hne
        exact hA (Classical.choose huniq - s) (sub_ne_zero.mpr hne)
          (by rw [Matrix.mulVec_sub, hspec, sub_self])
      have hsol : (exactZeroNoiseSolver (A, A *ᵥ s + 0) s).toReal = 1 := by
        simp only [exactZeroNoiseSolver, huniq, ↓reduceDIte, hchoose, PMF.pure_apply_self,
          ENNReal.toReal_one]
      rw [he0, hsol, mul_one] at h0_le
      exact h0_le
    calc (lpnMatrixPMF rowDist m A).toReal * (errDist 0).toReal ^ m
        = (lpnMatrixPMF rowDist m A).toReal *
            (∑ s : Fin d → F, (PMF.uniformOfFintype (Fin d → F) s).toReal) *
            (errDist 0).toReal ^ m := by rw [hsum_s, mul_one]
      _ = ∑ s : Fin d → F,
            (lpnMatrixPMF rowDist m A).toReal * (PMF.uniformOfFintype (Fin d → F) s).toReal *
              (errDist 0).toReal ^ m := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ s : Fin d → F, ∑ e : Fin m → F,
            (lpnMatrixPMF rowDist m A).toReal * (PMF.uniformOfFintype (Fin d → F) s).toReal *
              (PMF.iid errDist m e).toReal *
              (exactZeroNoiseSolver (A, A *ᵥ s + e) s).toReal :=
          Finset.sum_le_sum fun s _ ↦ hterm_s s
  · rw [zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Upper bound `qaryEntropy q ρ < 1 / 2` for `q ∈ {2, 3}` and `0 ≤ ρ ≤ 1 / 250`. -/
private lemma qaryEntropy_lt_half {q : ℕ} (hq2 : 2 ≤ q) (hq3 : q ≤ 3) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 250) : qaryEntropy q ρ < 1 / 2 := by
  have hq_pos : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq2)
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogq
  rw [qaryEntropy_eq_logb]
  simp_rw [Real.logb]
  have hcomb :
      ρ * (Real.log ((q : ℝ) - 1) / Real.log q) - ρ * (Real.log ρ / Real.log q) -
          (1 - ρ) * (Real.log (1 - ρ) / Real.log q) =
        (ρ * Real.log ((q : ℝ) - 1) + -(ρ * Real.log ρ) + -((1 - ρ) * Real.log (1 - ρ))) /
          Real.log q := by
    ring
  rw [hcomb, div_lt_iff₀ hlogq_pos]
  have hterm1 : ρ * Real.log ((q : ℝ) - 1) ≤ 1 / 250 := by
    have hqsub : (q : ℝ) - 1 ≤ 2 := by
      have : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
      linarith
    have hqsub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hlog_le : Real.log ((q : ℝ) - 1) ≤ 1 := by
      calc Real.log ((q : ℝ) - 1) ≤ Real.log 2 := Real.log_le_log hqsub_pos hqsub
        _ ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hterm2 : -(ρ * Real.log ρ) ≤ 2 / 15 := by
    by_cases h0 : ρ = 0
    · rw [h0]; norm_num
    · have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
      have hsqp : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρp
      have hlog : -Real.log ρ ≤ 2 / Real.sqrt ρ := by
        have h1 : Real.log (1 / Real.sqrt ρ) ≤ 1 / Real.sqrt ρ - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : -Real.log ρ = 2 * Real.log (1 / Real.sqrt ρ) := by
          rw [one_div, Real.log_inv, Real.log_sqrt hρ0]
          ring
        have h3 : 2 * (1 / Real.sqrt ρ) = 2 / Real.sqrt ρ := by ring
        linarith
      have hsq_le : Real.sqrt ρ ≤ 1 / 15 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
        linarith
      calc -(ρ * Real.log ρ) = ρ * (-Real.log ρ) := by ring
        _ ≤ ρ * (2 / Real.sqrt ρ) := mul_le_mul_of_nonneg_left hlog hρ0
        _ = 2 * Real.sqrt ρ := by
            have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ0
            field_simp [hsqp.ne']
            linarith
        _ ≤ 2 / 15 := by linarith
  have hterm3 : -((1 - ρ) * Real.log (1 - ρ)) ≤ 1 / 250 := by
    have h1p : 0 < 1 - ρ := by linarith
    have hlog : -Real.log (1 - ρ) ≤ 1 / (1 - ρ) - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 - ρ)⁻¹ by positivity)
      rw [Real.log_inv] at h1
      rw [one_div]
      exact h1
    calc -((1 - ρ) * Real.log (1 - ρ)) = (1 - ρ) * (-Real.log (1 - ρ)) := by ring
      _ ≤ (1 - ρ) * (1 / (1 - ρ) - 1) := mul_le_mul_of_nonneg_left hlog h1p.le
      _ = ρ := by field_simp [h1p.ne']; ring
      _ ≤ 1 / 250 := hρ
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- Union-bound probability of injectivity for random matrices whose rows have dot-product
non-vanishing probability at least `p` against every nonzero vector. -/
private lemma matrix_inj_prob_ge {F : Type} [CommRing F] [Fintype F]
    {m d : ℕ} (rowDist : PMF (Fin d → F)) {p : ℝ}
    (hdot : ∀ v : Fin d → F, v ≠ 0 →
      (rowDist.toOuterMeasure {a | a ⬝ᵥ v = 0}).toReal ≤ 1 - p) :
    1 - ((Fintype.card F : ℝ) ^ d) * Real.exp (-(p * (m : ℝ))) ≤
      ((lpnMatrixPMF rowDist m).toOuterMeasure
        {A | ∀ v : Fin d → F, v ≠ 0 → A *ᵥ v ≠ 0}).toReal := by
  classical
  have hbad :
      ((lpnMatrixPMF rowDist m).toOuterMeasure
          {A : Matrix (Fin m) (Fin d) F | ∃ v : Fin d → F, v ≠ 0 ∧ A *ᵥ v = 0}).toReal ≤
        ((Fintype.card F : ℝ) ^ d) * Real.exp (-(p * (m : ℝ))) := by
    have hunion :
        {A : Matrix (Fin m) (Fin d) F | ∃ v : Fin d → F, v ≠ 0 ∧ A *ᵥ v = 0} =
          ⋃ v ∈ (Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0),
            {A : Matrix (Fin m) (Fin d) F | A *ᵥ v = 0} := by
      ext A; simp
    rw [hunion]
    have hbi := MeasureTheory.measure_biUnion_finset_le
      (μ := (lpnMatrixPMF rowDist m).toOuterMeasure)
      (Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0)
      (fun v ↦ {A : Matrix (Fin m) (Fin d) F | A *ᵥ v = 0})
    have hto := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _) hbi
    rw [ENNReal.toReal_sum (fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _)] at hto
    have heach : ∀ v ∈ (Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0),
        ((lpnMatrixPMF rowDist m).toOuterMeasure
            {A : Matrix (Fin m) (Fin d) F | A *ᵥ v = 0}).toReal ≤
          Real.exp (-(p * (m : ℝ))) := by
      intro v hv
      have hv_ne : v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hfactor :
          (lpnMatrixPMF rowDist m).toOuterMeasure {A : Matrix (Fin m) (Fin d) F | A *ᵥ v = 0} =
            (rowDist.toOuterMeasure {a | a ⬝ᵥ v = 0}) ^ m := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype]
        have h1 :
            (∑ A : Matrix (Fin m) (Fin d) F,
              Set.indicator {A | A *ᵥ v = 0} (lpnMatrixPMF rowDist m) A) =
            ∑ A : Fin m → Fin d → F, ∏ i : Fin m, if A i ⬝ᵥ v = 0 then rowDist (A i) else 0 := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          by_cases hAv : A *ᵥ v = 0
          · have hall : ∀ i : Fin m, A i ⬝ᵥ v = 0 := fun i ↦ congrFun hAv i
            rw [Set.indicator_of_mem hAv, lpnMatrixPMF_apply]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [hall i]
          · rw [Set.indicator_of_notMem hAv]
            have hex : ∃ i : Fin m, A i ⬝ᵥ v ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hAv (funext hall)
            rcases hex with ⟨i₀, hi₀⟩
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [h1]
        have hps : (∑ A : Fin m → Fin d → F,
            ∏ i : Fin m, if A i ⬝ᵥ v = 0 then rowDist (A i) else 0) =
            ∏ _i : Fin m, ∑ a : Fin d → F, if a ⬝ᵥ v = 0 then rowDist a else 0 :=
          (Fintype.prod_sum (fun (_ : Fin m) (a : Fin d → F) ↦
            if a ⬝ᵥ v = 0 then rowDist a else 0)).symm
        rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
      rw [hfactor, ENNReal.toReal_pow]
      have hbase : (rowDist.toOuterMeasure {a | a ⬝ᵥ v = 0}).toReal ≤ Real.exp (-p) :=
        (hdot v hv_ne).trans (by linarith [Real.add_one_le_exp (-p)])
      calc (rowDist.toOuterMeasure {a | a ⬝ᵥ v = 0}).toReal ^ m
          ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ ENNReal.toReal_nonneg hbase m
        _ = Real.exp (-(p * (m : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    calc ((lpnMatrixPMF rowDist m).toOuterMeasure
            (⋃ v ∈ Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0, {A | A *ᵥ v = 0})).toReal
        ≤ ∑ v ∈ Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0,
            ((lpnMatrixPMF rowDist m).toOuterMeasure {A | A *ᵥ v = 0}).toReal := hto
      _ ≤ ∑ _v ∈ Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0, Real.exp (-(p * (m : ℝ))) :=
          Finset.sum_le_sum heach
      _ = ((Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0).card : ℝ) *
            Real.exp (-(p * (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card F : ℝ) ^ d) * Real.exp (-(p * (m : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hcard_le : (Finset.univ.filter fun v : Fin d → F ↦ v ≠ 0).card ≤
              Fintype.card (Fin d → F) := Finset.card_le_univ _
          have hcast : (Fintype.card (Fin d → F) : ℝ) = (Fintype.card F : ℝ) ^ d := by
            rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
          rw [← hcast]
          exact_mod_cast hcard_le
  have hcompl :
      ((lpnMatrixPMF rowDist m).toOuterMeasure
          {A : Matrix (Fin m) (Fin d) F | ∀ v : Fin d → F, v ≠ 0 → A *ᵥ v ≠ 0}).toReal +
        ((lpnMatrixPMF rowDist m).toOuterMeasure
          {A : Matrix (Fin m) (Fin d) F | ∃ v : Fin d → F, v ≠ 0 ∧ A *ᵥ v = 0}).toReal = 1 := by
    have hset : {A : Matrix (Fin m) (Fin d) F | ∃ v : Fin d → F, v ≠ 0 ∧ A *ᵥ v = 0} =
        {A : Matrix (Fin m) (Fin d) F | ∀ v : Fin d → F, v ≠ 0 → A *ᵥ v ≠ 0}ᶜ := by
      ext A
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      push Not
      rfl
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  linarith

/-- Over `ZMod 3`, an exact weight-`s` random row has dot product `0` with any nonzero `v` with
probability at most `1 - s / (2 * d)`. -/
private lemma exactWeight_dot_zero_zmod3 {d s : ℕ} (hs : s ≤ d) (hd : 0 < d)
    (v : Fin d → ZMod 3) (hv : v ≠ 0) :
    ((exactWeightRowDist (ZMod 3) d s hs (by rw [ZMod.card]; omega)).toOuterMeasure
        {a | a ⬝ᵥ v = 0}).toReal ≤
      1 - (s : ℝ) / (2 * (d : ℝ)) := by
  classical
  have hq3 : 2 ≤ Fintype.card (ZMod 3) := by rw [ZMod.card]; omega
  have hex : ∃ i₀ : Fin d, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  set S_all := exactWeightFinset (ZMod 3) d s
  set T₁ := S_all.filter fun a ↦ a i₀ = 1
  set T₂ := S_all.filter fun a ↦ a i₀ = 2
  set Tnz := S_all.filter fun a ↦ a i₀ ≠ 0
  set Tdot := S_all.filter fun a ↦ a ⬝ᵥ v ≠ 0
  have h2ne0 : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : T₁.card = T₂.card := by
    refine Finset.card_bij (fun a _ ↦ Function.update a i₀ 2) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, ha1⟩
      refine Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_, by simp⟩
      have hsupp : (Finset.univ.filter fun j : Fin d ↦ Function.update a i₀ 2 j ≠ 0) =
          Finset.univ.filter fun j : Fin d ↦ a j ≠ 0 := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [ha1, h2ne0]
        · simp [hj]
      simpa [hammingNorm, hsupp] using mem_exactWeightFinset.mp haS
    · intro a ha b hb hab
      funext j
      by_cases hj : j = i₀
      · subst hj; rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      · have := congrFun hab j
        simpa [hj] using this
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbS, hb2⟩
      refine ⟨Function.update b i₀ 1, Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_,
          by simp⟩, ?_⟩
      · have hsupp : (Finset.univ.filter fun j : Fin d ↦ Function.update b i₀ 1 j ≠ 0) =
            Finset.univ.filter fun j : Fin d ↦ b j ≠ 0 := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp [hb2, h2ne0]
          · simp [hj]
        simpa [hammingNorm, hsupp] using mem_exactWeightFinset.mp hbS
      · funext j
        by_cases hj : j = i₀
        · subst hj; simp [hb2]
        · simp [hj]
  have h2T₁ : 2 * T₁.card = Tnz.card := by
    have hunion : Tnz = T₁ ∪ T₂ := by
      ext a
      simp only [Tnz, T₁, T₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨haS, hne⟩
        generalize hx : a i₀ = x at hne ⊢
        fin_cases x
        · exact absurd rfl hne
        · exact Or.inl ⟨haS, rfl⟩
        · exact Or.inr ⟨haS, rfl⟩
      · rintro (⟨haS, h1⟩ | ⟨haS, h2⟩)
        · exact ⟨haS, by rw [h1]; decide⟩
        · exact ⟨haS, by rw [h2]; exact h2ne0⟩
    have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      rw [ha1] at ha2
      exact absurd ha2 (by decide)
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← h12]
    omega
  have hsym : ∀ i : Fin d, (S_all.filter fun a ↦ a i ≠ 0).card = Tnz.card := fun i ↦ by
    let σ := Equiv.swap i i₀
    refine Finset.card_bij (fun a _ ↦ a ∘ σ) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, hai⟩
      refine Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_, by simpa [σ] using hai⟩
      have hbij : (Finset.univ.filter fun j : Fin d ↦ a (σ j) ≠ 0).card =
          (Finset.univ.filter fun j : Fin d ↦ a j ≠ 0).card :=
        Finset.card_bij (fun j _ ↦ σ j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun k hk ↦ ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [σ] using (Finset.mem_filter.mp hk).2⟩, by simp [σ]⟩)
      simpa [hammingNorm] using hbij.trans (mem_exactWeightFinset.mp haS)
    · intro a _ b _ hab
      funext j
      have := congrFun hab (σ j)
      simpa [σ] using this
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbS, hbi⟩
      refine ⟨b ∘ σ, Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_, by
          simpa [σ] using hbi⟩, by funext j; simp [σ]⟩
      have hbij : (Finset.univ.filter fun j : Fin d ↦ b (σ j) ≠ 0).card =
          (Finset.univ.filter fun j : Fin d ↦ b j ≠ 0).card :=
        Finset.card_bij (fun j _ ↦ σ j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun k hk ↦ ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [σ] using (Finset.mem_filter.mp hk).2⟩, by simp [σ]⟩)
      simpa [hammingNorm] using hbij.trans (mem_exactWeightFinset.mp hbS)
  have hcount : d * Tnz.card = s * S_all.card := by
    calc d * Tnz.card
        = ∑ _i : Fin d, Tnz.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ i : Fin d, (S_all.filter fun a ↦ a i ≠ 0).card :=
          Finset.sum_congr rfl fun i _ ↦ (hsym i).symm
      _ = ∑ i : Fin d, ∑ a ∈ S_all, if a i ≠ 0 then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Finset.card_filter]
      _ = ∑ a ∈ S_all, ∑ i : Fin d, if a i ≠ 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ S_all, hammingNorm a :=
          Finset.sum_congr rfl fun a _ ↦ by simp [hammingNorm, Finset.card_filter]
      _ = ∑ _a ∈ S_all, s := Finset.sum_congr rfl fun a ha ↦ mem_exactWeightFinset.mp ha
      _ = s * S_all.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hTdot : T₁.card ≤ Tdot.card := by
    refine Finset.card_le_card_of_injOn
      (fun a ↦ if a ⬝ᵥ v ≠ 0 then a else Function.update a i₀ 2) ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, ha1⟩
      dsimp only
      split_ifs with hdot
      · exact Finset.mem_filter.mpr ⟨haS, hdot⟩
      · push Not at hdot
        refine Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_, ?_⟩
        · have hsupp : (Finset.univ.filter fun j : Fin d ↦ Function.update a i₀ 2 j ≠ 0) =
              Finset.univ.filter fun j : Fin d ↦ a j ≠ 0 := by
            ext j
            by_cases hj : j = i₀
            · subst hj; simp [ha1, h2ne0]
            · simp [hj]
          simpa [hammingNorm, hsupp] using mem_exactWeightFinset.mp haS
        · have hdiff : (Function.update a i₀ 2) ⬝ᵥ v - a ⬝ᵥ v = v i₀ := by
            simp only [dotProduct, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single i₀]
            · simp [ha1]; ring
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hdot, sub_zero] at hdiff
          rw [hdiff]
          exact hi₀
    · intro a ha b hb hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      split_ifs at hab with hda hdb hdb
      · exact hab
      · have h := congrFun hab i₀
        rw [ha1, Function.update_self] at h
        exact absurd h (by decide)
      · have h := congrFun hab i₀
        rw [hb1, Function.update_self] at h
        exact absurd h (by decide)
      · funext j
        by_cases hj : j = i₀
        · subst hj; rw [ha1, hb1]
        · have h := congrFun hab j
          simpa [hj] using h
  have hS_pos : (0 : ℝ) < S_all.card := by
    exact_mod_cast (exactWeightFinset_nonempty (F := ZMod 3) hs hq3).card_pos
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hprob_nz : (s : ℝ) / (2 * (d : ℝ)) ≤
      ((exactWeightRowDist (ZMod 3) d s hs hq3).toOuterMeasure {a | a ⬝ᵥ v ≠ 0}).toReal := by
    have heq :
        ((exactWeightRowDist (ZMod 3) d s hs hq3).toOuterMeasure {a | a ⬝ᵥ v ≠ 0}).toReal =
          (Tdot.card : ℝ) / (S_all.card : ℝ) := by
      rw [PMF.toOuterMeasure_apply_toReal]
      trans (∑ a : Fin d → ZMod 3, if a ∈ Tdot then ((S_all.card : ℝ))⁻¹ else 0)
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs with hdot ha ha
        · have hnorm : hammingNorm a = s := mem_exactWeightFinset.mp (Finset.mem_filter.mp ha).1
          rw [exactWeightRowDist_apply (F := ZMod 3) hs hq3,
            ite_eq_left_iff.mpr (fun h ↦ absurd hnorm h),
            ← card_exactWeightFinset, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · have hnotS : hammingNorm a ≠ s := fun hn ↦
            ha (Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr hn, hdot⟩)
          rw [exactWeightRowDist_apply (F := ZMod 3) hs hq3,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnotS), ENNReal.toReal_zero]
        · exact absurd (Finset.mem_filter.mp ha).2 hdot
        · rfl
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [heq, div_le_div_iff₀ (by positivity) hS_pos]
    have h1 : (2 * d : ℝ) * (T₁.card : ℝ) = (s : ℝ) * (S_all.card : ℝ) := by
      have hnat : 2 * d * T₁.card = s * S_all.card := by
        calc 2 * d * T₁.card = d * (2 * T₁.card) := by ring
          _ = d * Tnz.card := by rw [h2T₁]
          _ = s * S_all.card := hcount
      exact_mod_cast hnat
    have hle : (T₁.card : ℝ) ≤ (Tdot.card : ℝ) := by exact_mod_cast hTdot
    nlinarith
  have hcompl :
      ((exactWeightRowDist (ZMod 3) d s hs hq3).toOuterMeasure {a | a ⬝ᵥ v = 0}).toReal +
        ((exactWeightRowDist (ZMod 3) d s hs hq3).toOuterMeasure {a | a ⬝ᵥ v ≠ 0}).toReal = 1 := by
    have hset : {a : Fin d → ZMod 3 | a ⬝ᵥ v ≠ 0} = {a : Fin d → ZMod 3 | a ⬝ᵥ v = 0}ᶜ := rfl
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  linarith

/-- Over `ZMod 2` with odd weight `s` (`1 ≤ s < d`), an exact weight-`s` random row has dot
product `0` with any nonzero `v` with probability at most `1 - s * (d - s) / (d * (d - 1))`. -/
private lemma exactWeight_dot_zero_zmod2_odd {d s : ℕ} (hs0 : 1 ≤ s) (hsd : s < d)
    (hodd : s % 2 = 1) (v : Fin d → ZMod 2) (hv : v ≠ 0) :
    ((exactWeightRowDist (ZMod 2) d s hsd.le (by rw [ZMod.card])).toOuterMeasure
        {a | a ⬝ᵥ v = 0}).toReal ≤
      1 - (s : ℝ) * ((d - s : ℕ) : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
  classical
  have hq2 : 2 ≤ Fintype.card (ZMod 2) := by rw [ZMod.card]
  have hd2 : 2 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by positivity
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac_le1 : (s : ℝ) * ((d - s : ℕ) : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hs_le : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd.le
    have hds_le : ((d - s : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d - s ≤ d - 1)
    nlinarith
  by_cases hall1 : v = fun _ ↦ 1
  · have hzero :
        ((exactWeightRowDist (ZMod 2) d s hsd.le hq2).toOuterMeasure
          {a | a ⬝ᵥ v = 0}).toReal = 0 := by
      rw [PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : hammingNorm a = s
      · have hdot1 : a ⬝ᵥ v = 1 := by
          have hsum : a ⬝ᵥ v = (hammingNorm a : ZMod 2) := by
            rw [hall1, dotProduct, hammingNorm, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            generalize hx : a j = x
            fin_cases x <;> decide
          rw [hsum, ha]
          have hmod : (s : ZMod 2) = ((s % 2 : ℕ) : ZMod 2) := by rw [ZMod.natCast_mod]
          rw [hmod, hodd]
          decide
        have hne : a ⬝ᵥ v ≠ 0 := by rw [hdot1]; decide
        simp [hne]
      · simp [exactWeightRowDist_apply (F := ZMod 2) hsd.le hq2, ha]
    rw [hzero]
    linarith
  have hex1 : ∃ i₀ : Fin d, v i₀ = 1 := by
    by_contra h
    push Not at h
    apply hv
    funext j
    have hj := h j
    generalize hx : v j = x at hj ⊢
    fin_cases x
    · rfl
    · exact absurd rfl hj
  have hex0 : ∃ i₁ : Fin d, v i₁ = 0 := by
    by_contra h
    push Not at h
    apply hall1
    funext j
    have hj := h j
    generalize hx : v j = x at hj ⊢
    fin_cases x
    · exact absurd rfl hj
    · rfl
  rcases hex1 with ⟨i₀, hi₀⟩
  rcases hex0 with ⟨i₁, hi₁⟩
  have hne01 : i₀ ≠ i₁ := fun h ↦ by rw [h, hi₁] at hi₀; exact absurd hi₀ (by decide)
  set S_all := exactWeightFinset (ZMod 2) d s
  set T₁₀ := S_all.filter fun a ↦ a i₀ = 1 ∧ a i₁ = 0
  set Tdot := S_all.filter fun a ↦ a ⬝ᵥ v ≠ 0
  have hpair_sym : ∀ (i j : Fin d), i ≠ j →
      (S_all.filter fun a ↦ a i = 1 ∧ a j = 0).card = T₁₀.card := by
    intro i j hij
    let p₁ : Equiv.Perm (Fin d) := Equiv.swap i₀ i
    let p₂ : Equiv.Perm (Fin d) := Equiv.swap (p₁ i₁) j
    let perm : Equiv.Perm (Fin d) := p₁.trans p₂
    have hπ0 : perm i₀ = i := by
      have h1 : p₁ i₀ = i := Equiv.swap_apply_left i₀ i
      have hne_i : p₁ i₁ ≠ i := fun h ↦ hne01.symm (p₁.injective (h.trans h1.symm))
      simp only [perm, Equiv.trans_apply, h1, p₂, Equiv.swap_apply_of_ne_of_ne hne_i.symm hij]
    have hπ1 : perm i₁ = j := by simp only [perm, Equiv.trans_apply, p₂, Equiv.swap_apply_left]
    refine Finset.card_bij (fun a _ ↦ a ∘ perm) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, hai, haj⟩
      refine Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_,
        by simpa [hπ0] using hai, by simpa [hπ1] using haj⟩
      have hbij : (Finset.univ.filter fun k : Fin d ↦ a (perm k) ≠ 0).card =
          (Finset.univ.filter fun k : Fin d ↦ a k ≠ 0).card :=
        Finset.card_bij (fun k _ ↦ perm k)
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h ↦ perm.injective h)
          (fun k hk ↦ ⟨perm.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
      simpa [hammingNorm] using hbij.trans (mem_exactWeightFinset.mp haS)
    · intro a _ b _ hab
      funext k
      have := congrFun hab (perm.symm k)
      simpa using this
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbS, hb0, hb1⟩
      refine ⟨b ∘ perm.symm, Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_,
        by simpa [← hπ0] using hb0, by simpa [← hπ1] using hb1⟩, by funext k; simp⟩
      have hbij : (Finset.univ.filter fun k : Fin d ↦ b (perm.symm k) ≠ 0).card =
          (Finset.univ.filter fun k : Fin d ↦ b k ≠ 0).card :=
        Finset.card_bij (fun k _ ↦ perm.symm k)
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h ↦ perm.symm.injective h)
          (fun k hk ↦ ⟨perm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
      simpa [hammingNorm] using hbij.trans (mem_exactWeightFinset.mp hbS)
  have hcount : d * (d - 1) * T₁₀.card = s * (d - s) * S_all.card := by
    let P := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 ≠ p.2
    have hPcard : P.card = d * (d - 1) := by
      have h1 : P.card = ∑ i : Fin d, (Finset.univ.erase i).card := by
        calc P.card = ∑ p : Fin d × Fin d, if p.1 ≠ p.2 then 1 else 0 := by
              rw [Finset.card_filter]
          _ = ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then 1 else 0 := Fintype.sum_prod_type _
          _ = ∑ i : Fin d, (Finset.univ.erase i).card := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have h2 : (∑ j : Fin d, if i ≠ j then 1 else 0) =
                  (Finset.univ.filter fun j : Fin d ↦ j ≠ i).card := by
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases h : i = j <;> simp [h, ne_comm]
              rw [h2]
              have h3 : (Finset.univ.filter fun j : Fin d ↦ j ≠ i) = Finset.univ.erase i := by
                ext j; simp
              rw [h3]
      rw [h1]
      simp [Finset.card_erase_of_mem]
    calc d * (d - 1) * T₁₀.card
        = ∑ _p ∈ P, T₁₀.card := by rw [Finset.sum_const, hPcard, smul_eq_mul]
      _ = ∑ p ∈ P, (S_all.filter fun a ↦ a p.1 = 1 ∧ a p.2 = 0).card :=
          Finset.sum_congr rfl fun p hp ↦ (hpair_sym p.1 p.2 (Finset.mem_filter.mp hp).2).symm
      _ = ∑ p ∈ P, ∑ a ∈ S_all, if a p.1 = 1 ∧ a p.2 = 0 then 1 else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]
      _ = ∑ a ∈ S_all, ∑ p ∈ P, if a p.1 = 1 ∧ a p.2 = 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ S_all, s * (d - s) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hnorm : hammingNorm a = s := mem_exactWeightFinset.mp ha
          let A1 := Finset.univ.filter fun i : Fin d ↦ a i = 1
          let A0 := Finset.univ.filter fun j : Fin d ↦ a j = 0
          have hA1 : A1.card = s := by
            have heq : A1 = Finset.univ.filter fun i : Fin d ↦ a i ≠ 0 := by
              ext i; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
              have h01 : a i = 0 ∨ a i = 1 := by
                generalize hx : a i = x; fin_cases x <;> [left; right] <;> rfl
              rcases h01 with h0 | h1
              · simp [h0]
              · simp [h1]
            simpa [hammingNorm, heq] using hnorm
          have hA0 : A0.card = d - s := by
            have heq : A0 = A1ᶜ := by
              ext i; simp only [A0, A1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
                true_and]
              have h01 : a i = 0 ∨ a i = 1 := by
                generalize hx : a i = x; fin_cases x <;> [left; right] <;> rfl
              rcases h01 with h0 | h1
              · simp [h0]
              · simp [h1]
            rw [heq, Finset.card_compl, Fintype.card_fin, hA1]
          have hprod : (P.filter fun p ↦ a p.1 = 1 ∧ a p.2 = 0) = A1 ×ˢ A0 := by
            ext ⟨i, j⟩
            simp only [P, A1, A0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, h1, h0⟩; exact ⟨h1, h0⟩
            · rintro ⟨h1, h0⟩
              refine ⟨?_, h1, h0⟩
              intro hij; rw [hij, h0] at h1; exact absurd h1 (by decide)
          rw [← Finset.card_filter, hprod, Finset.card_product, hA1, hA0]
      _ = s * (d - s) * S_all.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hTdot : T₁₀.card ≤ Tdot.card := by
    let sw := Equiv.swap i₀ i₁
    refine Finset.card_le_card_of_injOn
      (fun a ↦ if a ⬝ᵥ v ≠ 0 then a else a ∘ sw) ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, ha0, ha1⟩
      dsimp only
      split_ifs with hdot
      · exact Finset.mem_filter.mpr ⟨haS, hdot⟩
      · push Not at hdot
        refine Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr ?_, ?_⟩
        · have hbij : (Finset.univ.filter fun j : Fin d ↦ a (sw j) ≠ 0).card =
              (Finset.univ.filter fun j : Fin d ↦ a j ≠ 0).card :=
            Finset.card_bij (fun j _ ↦ sw j)
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ sw.injective h)
              (fun k hk ↦ ⟨sw k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [sw] using (Finset.mem_filter.mp hk).2⟩, by simp [sw]⟩)
          simpa [hammingNorm] using hbij.trans (mem_exactWeightFinset.mp haS)
        · have hdiff : (a ∘ sw) ⬝ᵥ v - a ⬝ᵥ v = 1 := by
            simp only [dotProduct, ← Finset.sum_sub_distrib, Function.comp_apply]
            have hsum_sub :
                (∑ j : Fin d, (a (sw j) * v j - a j * v j)) =
                  (a (sw i₀) * v i₀ - a i₀ * v i₀) + (a (sw i₁) * v i₁ - a i₁ * v i₁) := by
              rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin d)))]
              · rw [Finset.sum_pair hne01]
              · intro j _ hj
                have hj0 : j ≠ i₀ := fun h ↦ hj (by simp [h])
                have hj1 : j ≠ i₁ := fun h ↦ hj (by simp [h])
                simp [sw, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            rw [hsum_sub]
            simp [sw, hi₀, hi₁, ha0, ha1]
          rw [hdot, sub_zero] at hdiff
          rw [hdiff]
          decide
    · intro a ha b hb hab
      rcases Finset.mem_filter.mp ha with ⟨_, ha0, ha1⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hb0, hb1⟩
      dsimp only at hab
      split_ifs at hab with hda hdb hdb
      · exact hab
      · have h := congrFun hab i₀
        simp only [Function.comp_apply, sw, Equiv.swap_apply_left, ha0, hb1] at h
        exact absurd h (by decide)
      · have h := congrFun hab i₀
        simp only [Function.comp_apply, sw, Equiv.swap_apply_left, ha1, hb0] at h
        exact absurd h (by decide)
      · funext j
        have h := congrFun hab (sw j)
        simpa [sw] using h
  have hS_pos : (0 : ℝ) < S_all.card := by
    exact_mod_cast (exactWeightFinset_nonempty (F := ZMod 2) hsd.le hq2).card_pos
  have hprob_nz : (s : ℝ) * ((d - s : ℕ) : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ≤
      ((exactWeightRowDist (ZMod 2) d s hsd.le hq2).toOuterMeasure {a | a ⬝ᵥ v ≠ 0}).toReal := by
    have heq :
        ((exactWeightRowDist (ZMod 2) d s hsd.le hq2).toOuterMeasure {a | a ⬝ᵥ v ≠ 0}).toReal =
          (Tdot.card : ℝ) / (S_all.card : ℝ) := by
      rw [PMF.toOuterMeasure_apply_toReal]
      trans (∑ a : Fin d → ZMod 2, if a ∈ Tdot then ((S_all.card : ℝ))⁻¹ else 0)
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs with hdot ha ha
        · have hnorm : hammingNorm a = s := mem_exactWeightFinset.mp (Finset.mem_filter.mp ha).1
          rw [exactWeightRowDist_apply (F := ZMod 2) hsd.le hq2,
            ite_eq_left_iff.mpr (fun h ↦ absurd hnorm h),
            ← card_exactWeightFinset, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · have hnotS : hammingNorm a ≠ s := fun hn ↦
            ha (Finset.mem_filter.mpr ⟨mem_exactWeightFinset.mpr hn, hdot⟩)
          rw [exactWeightRowDist_apply (F := ZMod 2) hsd.le hq2,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnotS), ENNReal.toReal_zero]
        · exact absurd (Finset.mem_filter.mp ha).2 hdot
        · rfl
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [heq, div_le_div_iff₀ (by positivity) hS_pos]
    have hcast : ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * (T₁₀.card : ℝ) =
        ((s : ℝ) * ((d - s : ℕ) : ℝ)) * (S_all.card : ℝ) := by exact_mod_cast hcount
    have hle : (T₁₀.card : ℝ) ≤ (Tdot.card : ℝ) := by exact_mod_cast hTdot
    calc ((s : ℝ) * ((d - s : ℕ) : ℝ)) * (S_all.card : ℝ)
        = ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * (T₁₀.card : ℝ) := hcast.symm
      _ ≤ ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * (Tdot.card : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (Tdot.card : ℝ) * ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) := by ring
  have hcompl :
      ((exactWeightRowDist (ZMod 2) d s hsd.le hq2).toOuterMeasure {a | a ⬝ᵥ v = 0}).toReal +
        ((exactWeightRowDist (ZMod 2) d s hsd.le hq2).toOuterMeasure {a | a ⬝ᵥ v ≠ 0}).toReal =
        1 := by
    have hset : {a : Fin d → ZMod 2 | a ⬝ᵥ v ≠ 0} = {a : Fin d → ZMod 2 | a ⬝ᵥ v = 0}ᶜ := rfl
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  linarith

/-! ### Joint Non-Vacuity Witnesses for Every Headline Theorem -/

/-- Joint non-vacuity witness for `direct_product_amplification` on a non-degenerate finite
domain `X = Fin 4`, `Z = Bool`, non-constant `f`, `k = 500`, `ε = δ = γ = 1/2`. -/
theorem direct_product_amplification_nonvacuous :
    let X := Fin 4
    let Z := Bool
    let f : X → Z := fun x ↦ decide (x.1 < 2)
    let μ : PMF X := PMF.uniformOfFintype X
    let k : ℕ := 500
    let O : (Fin k → X) → PMF (Fin k → Z) := fun xs ↦ PMF.pure (fun i ↦ f (xs i))
    let B : X → Z → Bool := fun x z ↦ decide (z = f x)
    let δ : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let ϑ : ℝ := 0
    (0 < k) ∧ (0 < δ) ∧ (0 < ε) ∧ (0 < γ) ∧
    (32 / δ * Real.log (4 / ε) ≤ (k : ℝ)) ∧
    (ε ≤ successProb (directProductProblem f μ k) O) ∧
    ((μ.toOuterMeasure {x | ¬ ∀ z, B x z = true ↔ z = f x}).toReal ≤ ϑ) := by
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have h8 : (4 : ℝ) / (1 / 2) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · rw [successProb_directProductProblem]
    have h1 : ∀ xs : Fin 500 → Fin 4,
        ((PMF.pure (fun i ↦ decide ((xs i).1 < 2)))
          (directProductFun (fun x : Fin 4 ↦ decide (x.1 < 2)) 500 xs)).toReal = 1 := by
      intro xs
      change (PMF.pure (fun i ↦ decide ((xs i).1 < 2)) (fun i ↦ decide ((xs i).1 < 2))).toReal = 1
      rw [PMF.pure_apply_self, ENNReal.toReal_one]
    have hsum : (∑ xs : Fin 500 → Fin 4,
        ((PMF.iid (PMF.uniformOfFintype (Fin 4)) 500) xs).toReal *
          ((PMF.pure (fun i ↦ decide ((xs i).1 < 2)))
            (directProductFun (fun x : Fin 4 ↦ decide (x.1 < 2)) 500 xs)).toReal) = 1 := by
      simp_rw [h1, mul_one]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
      have ht : (∑ xs : Fin 500 → Fin 4, PMF.iid (PMF.uniformOfFintype (Fin 4)) 500 xs) = 1 :=
        (tsum_fintype _).symm.trans (PMF.iid (PMF.uniformOfFintype (Fin 4)) 500).tsum_coe
      rw [ht, ENNReal.toReal_one]
    linarith
  · have hempty : {x : Fin 4 | ¬ ∀ z : Bool, decide (z = decide (x.1 < 2)) = true ↔
        z = decide (x.1 < 2)} = ∅ := by
      ext x; simp
    rw [hempty]
    simp

/-- Joint non-vacuity witness for Theorem `thm: main_gen_lpn` (`main_gen_lpn`) over the non-binary
finite field `ZMod 3` with `n = 12, k = 2000, m = 10^9, η = 1 / 2000000, ε = δ = 1/2`. -/
theorem main_gen_lpn_nonvacuous :
    let F := ZMod 3
    let n : ℕ := 12
    let k : ℕ := 2000
    let m : ℕ := 1000000000
    let η : ℝ := 1 / 2000000
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (0 < k) ∧ (0 < η) ∧ (η < 1 / 8) ∧
    (2 / (1 - qaryEntropy (Fintype.card F) (4 * η)) * (n : ℝ) < m) ∧
    (0 < ε) ∧ (0 < δ) ∧
    (192 / δ * Real.log (8 / ε) < k) ∧
    ((k : ℝ) < ε / 8 * min ((Fintype.card F : ℝ) ^ n) (Real.exp (η * (m : ℝ) / 3))) ∧
    ∃ alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F),
      ε ≤ successProb (lpnField F m (k * n) (phi k η)
        (phi_mem_Icc k (by norm_num) (by norm_num)).1
        (phi_mem_Icc k (by norm_num) (by norm_num)).2) alg := by
  dsimp only
  simp only [Nat.cast_ofNat]
  have hη0 : (0 : ℝ) ≤ 1 / 2000000 := by norm_num
  have hη1 : (1 / 2000000 : ℝ) ≤ 1 := by norm_num
  have hq3 : (Fintype.card (ZMod 3) : ℝ) = 3 := by rw [ZMod.card]; norm_num
  have hphi_le : phi 2000 (1 / 2000000) ≤ 1 / 1000 := by
    have := phi_le_mul 2000 hη0 hη1
    linarith
  have hphi_ge : (1 / 2000000 : ℝ) ≤ phi 2000 (1 / 2000000) :=
    phi_ge_self (by omega) hη0 hη1
  have hH_η : qaryEntropy (Fintype.card (ZMod 3)) (4 * (1 / 2000000 : ℝ)) < 1 / 2 :=
    qaryEntropy_lt_half (by rw [ZMod.card]; omega) (by rw [ZMod.card])
      (by norm_num) (by norm_num)
  have hH_phi : qaryEntropy (Fintype.card (ZMod 3)) (4 * phi 2000 (1 / 2000000)) < 1 / 2 :=
    qaryEntropy_lt_half (by rw [ZMod.card]; omega) (by rw [ZMod.card])
      (by linarith [(phi_mem_Icc 2000 hη0 hη1).1]) (by linarith)
  have hexp_big : ((Fintype.card (ZMod 3) : ℝ) ^ 12) ≤
      Real.exp ((1 / 2000000 : ℝ) * (1000000000 : ℝ) / 3) := by
    rw [hq3]
    have h2 : (3 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 20 := by norm_num
    have h20 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 20
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp20 : Real.exp 20 ≤ Real.exp ((1 / 2000000 : ℝ) * (1000000000 : ℝ) / 3) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith
  refine ⟨by omega, by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have h1 : 2 / (1 - qaryEntropy (Fintype.card (ZMod 3)) (4 * (1 / 2000000 : ℝ))) < 4 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  · have h16 : (8 : ℝ) / (1 / 2) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · rw [min_eq_left hexp_big, hq3]
    norm_num
  · refine ⟨thresholdSolver (2 * phi 2000 (1 / 2000000) * (1000000000 : ℝ)), ?_⟩
    have hm_kn : 2 / (1 - qaryEntropy (Fintype.card (ZMod 3))
        (4 * phi 2000 (1 / 2000000))) * ((2000 * 12 : ℕ) : ℝ) < ((1000000000 : ℕ) : ℝ) := by
      have h1 : 2 / (1 - qaryEntropy (Fintype.card (ZMod 3))
          (4 * phi 2000 (1 / 2000000))) < 4 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hη_lt : phi 2000 (1 / 2000000) < (1 - 1 / (Fintype.card (ZMod 3) : ℝ)) / 4 := by
      rw [hq3]
      linarith
    have hdec := lpn_unique_decode_field (F := ZMod 3) (m := 1000000000) (n := 2000 * 12)
      (phi_mem_Icc 2000 hη0 hη1).1 (phi_mem_Icc 2000 hη0 hη1).2 hη_lt hm_kn
    simp only [Nat.cast_ofNat] at hdec
    have hsol := thresholdSolver_success_ge (F := ZMod 3) (m := 1000000000) (n := 2000 * 12)
      (PMF.uniformOfFintype (Fin (2000 * 12) → ZMod 3))
      (bernoulliField (ZMod 3) (phi 2000 (1 / 2000000))
        (phi_mem_Icc 2000 hη0 hη1).1 (phi_mem_Icc 2000 hη0 hη1).2)
      (2 * phi 2000 (1 / 2000000) * (1000000000 : ℝ))
    have hcomb := hdec.trans hsol
    have hq_inv : ((Fintype.card (ZMod 3) : ℝ) ^ (2000 * 12))⁻¹ ≤ 1 / 4 := by
      rw [hq3]
      have h4 : (4 : ℝ) ≤ (3 : ℝ) ^ (2000 * 12) := by
        calc (4 : ℝ) ≤ (3 : ℝ) ^ 2 := by norm_num
          _ ≤ (3 : ℝ) ^ (2000 * 12) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((3 : ℝ) ^ (2000 * 12))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
        _ = 1 / 4 := by norm_num
    have hexp_inv : Real.exp (-(phi 2000 (1 / 2000000) * (1000000000 : ℝ) / 3)) ≤ 1 / 4 := by
      have h1 : Real.exp (-(phi 2000 (1 / 2000000) * (1000000000 : ℝ) / 3)) ≤
          Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
        have he2 : (4 : ℝ) ≤ Real.exp 2 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      exact h1.trans h2
    rw [successProb_lpnField]
    calc (1 : ℝ) / 2 = 1 - 1 / 4 - 1 / 4 := by norm_num
      _ ≤ 1 - ((Fintype.card (ZMod 3) : ℝ) ^ (2000 * 12))⁻¹ -
            Real.exp (-(phi 2000 (1 / 2000000) * (1000000000 : ℝ) / 3)) :=
          sub_le_sub (sub_le_sub_left hq_inv 1) hexp_inv
      _ ≤ _ := hcomb

/-- Joint non-vacuity witness for Corollary `thm: main_lpn` (`main_lpn`) over `ZMod 2` with
`n = 18, k = 2000, m = 10^9, η = 1 / 2000000, ε = δ = 1/2`. -/
theorem main_lpn_nonvacuous :
    let n : ℕ := 18
    let k : ℕ := 2000
    let m : ℕ := 1000000000
    let η : ℝ := 1 / 2000000
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (0 < k) ∧ (0 < η) ∧ (η < 1 / 8) ∧
    (2 / (1 - qaryEntropy 2 (4 * η)) * (n : ℝ) < m) ∧
    (0 < ε) ∧ (0 < δ) ∧
    (192 / δ * Real.log (8 / ε) < k) ∧
    ((k : ℝ) < ε / 8 * min ((2 : ℝ) ^ n) (Real.exp (η * (m : ℝ) / 3))) ∧
    ∃ alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
        PMF (Fin (k * n) → ZMod 2),
      ε ≤ successProb (lpnBinary m (k * n) (theta k η)
        (theta_mem_Icc k (by norm_num) (by norm_num)).1
        (theta_mem_Icc k (by norm_num) (by norm_num)).2) alg := by
  dsimp only
  simp only [Nat.cast_ofNat]
  have hη0 : (0 : ℝ) ≤ 1 / 2000000 := by norm_num
  have hη1 : (1 / 2000000 : ℝ) ≤ 1 := by norm_num
  have hth_le : theta 2000 (1 / 2000000) ≤ 1 / 1000 := by
    have := theta_le_mul 2000 hη0 (by norm_num)
    linarith
  have hth_ge : (1 / 2000000 : ℝ) ≤ theta 2000 (1 / 2000000) :=
    theta_ge_self (by omega) hη0 (by norm_num)
  have hH_η : qaryEntropy 2 (4 * (1 / 2000000 : ℝ)) < 1 / 2 :=
    qaryEntropy_lt_half (by omega) (by omega) (by norm_num) (by norm_num)
  have hH_th : qaryEntropy 2 (4 * theta 2000 (1 / 2000000)) < 1 / 2 :=
    qaryEntropy_lt_half (by omega) (by omega)
      (by linarith [(theta_mem_Icc 2000 hη0 hη1).1]) (by linarith)
  have hexp_big : ((2 : ℝ) ^ 18) ≤ Real.exp ((1 / 2000000 : ℝ) * (1000000000 : ℝ) / 3) := by
    have h20 : (2 : ℝ) ^ 18 ≤ Real.exp 18 := by
      calc (2 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 18
        _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
    exact h20.trans (Real.exp_le_exp.mpr (by norm_num))
  refine ⟨by omega, by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have h1 : 2 / (1 - qaryEntropy 2 (4 * (1 / 2000000 : ℝ))) < 4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  · have h16 : (8 : ℝ) / (1 / 2) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · rw [min_eq_left hexp_big]
    norm_num
  · refine ⟨thresholdSolver (2 * theta 2000 (1 / 2000000) * (1000000000 : ℝ)), ?_⟩
    have hm_kn : 2 / (1 - qaryEntropy 2 (4 * theta 2000 (1 / 2000000))) *
        ((2000 * 18 : ℕ) : ℝ) < ((1000000000 : ℕ) : ℝ) := by
      have h1 : 2 / (1 - qaryEntropy 2 (4 * theta 2000 (1 / 2000000))) < 4 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hdec := lpn_unique_decode_binary (m := 1000000000) (n := 2000 * 18)
      (theta_mem_Icc 2000 hη0 hη1).1 (by linarith) hm_kn
    simp only [Nat.cast_ofNat] at hdec
    have hsol := thresholdSolver_success_ge (F := ZMod 2) (m := 1000000000) (n := 2000 * 18)
      (PMF.uniformOfFintype (Fin (2000 * 18) → ZMod 2))
      (bernoulliZMod2 (theta 2000 (1 / 2000000))
        (theta_mem_Icc 2000 hη0 hη1).1 (theta_mem_Icc 2000 hη0 hη1).2)
      (2 * theta 2000 (1 / 2000000) * (1000000000 : ℝ))
    have hcomb := hdec.trans hsol
    have h2_inv : ((2 : ℝ) ^ (2000 * 18))⁻¹ ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2000 * 18) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (2000 * 18) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2 : ℝ) ^ (2000 * 18))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
        _ = 1 / 4 := by norm_num
    have hexp_inv : Real.exp (-(theta 2000 (1 / 2000000) * (1000000000 : ℝ) / 3)) ≤
        1 / 4 := by
      have h1 : Real.exp (-(theta 2000 (1 / 2000000) * (1000000000 : ℝ) / 3)) ≤
          Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
        have he2 : (4 : ℝ) ≤ Real.exp 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      exact h1.trans h2
    rw [successProb_lpnBinary]
    calc (1 : ℝ) / 2 = 1 - 1 / 4 - 1 / 4 := by norm_num
      _ ≤ 1 - ((2 : ℝ) ^ (2000 * 18))⁻¹ -
            Real.exp (-(theta 2000 (1 / 2000000) * (1000000000 : ℝ) / 3)) :=
          sub_le_sub (sub_le_sub_left h2_inv 1) hexp_inv
      _ ≤ _ := hcomb

/-- Joint non-vacuity witness for Theorem `thm: main_sparse_lpn_q` (`main_sparse_lpn_q`) over
`ZMod 3` with `n = 12, σ = 1, k = 2000, m = 4 * 10^8, η = 1 / 200000, ε = δ = 1/2`. -/
theorem main_sparse_lpn_q_nonvacuous :
    let F := ZMod 3
    let n : ℕ := 12
    let σ : ℕ := 1
    let k : ℕ := 2000
    let m : ℕ := 400000000
    let η : ℝ := 1 / 200000
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (0 < n) ∧ (0 < k) ∧ (0 < σ) ∧
    (Fintype.card F * σ ≤ (Fintype.card F - 1) * n) ∧
    (0 < η) ∧ (η < 1 / 8) ∧
    (48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log (Fintype.card F) ≤ m) ∧
    (0 < ε) ∧ (6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ) ∧
    (192 / δ * Real.log (8 / ε) < k) ∧
    ((k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε) ∧
    ∃ alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F),
      ε ≤ successProb
        (lpnFieldApproxSparse F m (k * n) (k * σ) (phi k η) Fintype.one_lt_card (by omega)
          (by rw [ZMod.card]; omega) (phi_mem_Icc k (by norm_num) (by norm_num)).1
          (phi_mem_Icc k (by norm_num) (by norm_num)).2) alg := by
  dsimp only
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have hq3 : (Fintype.card (ZMod 3) : ℝ) = 3 := by rw [ZMod.card]; norm_num
  have hlog3 : Real.log (Fintype.card (ZMod 3) : ℝ) ≤ 2 := by
    rw [hq3]
    calc Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 2 := by norm_num
  have hphi_lt : phi 2000 (1 / 200000) < 1 / 8 := by
    have := phi_le_mul 2000 (by norm_num : (0 : ℝ) ≤ 1 / 200000) (by norm_num)
    linarith
  refine ⟨by omega, by omega, by omega, by rw [ZMod.card]; omega, by norm_num, by norm_num,
    by linarith, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · have h16 : (8 : ℝ) / (1 / 2) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · let τ : ℝ := ((1 - 1 / (Fintype.card (ZMod 3) : ℝ)) * phi 2000 (1 / 200000) +
      (1 / 4 - phi 2000 (1 / 200000)) * (((2000 * 1 : ℕ) : ℝ) / ((2000 * 12 : ℕ) : ℝ))) *
      (400000000 : ℝ)
    refine ⟨thresholdSolver τ, ?_⟩
    have hm_kn : 48 * (((2000 * 12 : ℕ) : ℝ) ^ 3 / ((2000 * 1 : ℕ) : ℝ) ^ 2) *
        Real.log (Fintype.card (ZMod 3) : ℝ) ≤ ((400000000 : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have hdec_s := decode_sparse_field (F := ZMod 3) (m := 400000000) (n := 2000 * 12)
      (σ := 2000 * 1) (by omega) (by omega) (by rw [ZMod.card]; omega)
      (phi_mem_Icc 2000 (by norm_num) (by norm_num)).1 hphi_lt hm_kn
    simp only [Nat.cast_ofNat] at hdec_s
    have hdec : 1 - ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ ≤
        ((lpnSampleDist 400000000 (2000 * 12)
            (approxSparseRowDistField (ZMod 3) (2000 * 12) (2000 * 1) (by rw [ZMod.card]; omega)
              (by omega) (by rw [ZMod.card]; omega))
            (bernoulliField (ZMod 3) (phi 2000 (1 / 200000))
              (phi_mem_Icc 2000 (by norm_num) (by norm_num)).1
              (phi_mem_Icc 2000 (by norm_num) (by norm_num)).2)).toOuterMeasure
          {t | ∀ v : Fin (2000 * 12) → ZMod 3,
            (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}).toReal := by
      refine hdec_s.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono ?_))
      rintro t ⟨hs, hother⟩ v
      constructor
      · intro hv; dsimp [τ] at hv; by_contra hne; linarith [hother v hne]
      · rintro rfl; exact hs.le
    have hsol := thresholdSolver_success_ge (F := ZMod 3) (m := 400000000) (n := 2000 * 12)
      (approxSparseRowDistField (ZMod 3) (2000 * 12) (2000 * 1) (by rw [ZMod.card]; omega)
        (by omega) (by rw [ZMod.card]; omega))
      (bernoulliField (ZMod 3) (phi 2000 (1 / 200000))
        (phi_mem_Icc 2000 (by norm_num) (by norm_num)).1
        (phi_mem_Icc 2000 (by norm_num) (by norm_num)).2) τ
    have hcomb := hdec.trans hsol
    have h2inv : ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * (2000 * 12) - 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * (2000 * 12) - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 2 := by norm_num
    rw [successProb_lpnFieldApproxSparse]
    calc (1 : ℝ) / 2 = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ := sub_le_sub_left h2inv 1
      _ ≤ _ := hcomb

/-- Joint non-vacuity witness for Corollary `thm: main_sparse_lpn` (`main_sparse_lpn`) over
`ZMod 2` with `n = 12, σ = 1, k = 2000, m = 3 * 10^8, η = 1 / 200000, ε = δ = 1/2`. -/
theorem main_sparse_lpn_nonvacuous :
    let n : ℕ := 12
    let σ : ℕ := 1
    let k : ℕ := 2000
    let m : ℕ := 300000000
    let η : ℝ := 1 / 200000
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (0 < n) ∧ (0 < k) ∧ (0 < σ) ∧ (2 * σ ≤ n) ∧
    (0 < η) ∧ (η < 1 / 8) ∧
    (48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) ≤ m) ∧
    (0 < ε) ∧ (6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ) ∧
    (192 / δ * Real.log (8 / ε) < k) ∧
    ((k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε) ∧
    ∃ alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
        PMF (Fin (k * n) → ZMod 2),
      ε ≤ successProb
        (lpnBinaryApproxSparse m (k * n) (k * σ) (theta k η) (by omega) (by omega)
          (theta_mem_Icc k (by norm_num) (by norm_num)).1
          (theta_mem_Icc k (by norm_num) (by norm_num)).2) alg := by
  dsimp only
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have hth_lt : theta 2000 (1 / 200000) < 1 / 8 := by
    have := theta_le_mul 2000 (by norm_num : (0 : ℝ) ≤ 1 / 200000) (by norm_num)
    linarith
  refine ⟨by omega, by omega, by omega, by omega, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · have h16 : (8 : ℝ) / (1 / 2) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · set τ : ℝ := (theta 2000 (1 / 200000) +
      (1 / 4 - theta 2000 (1 / 200000)) * (((2000 * 1 : ℕ) : ℝ) / ((2000 * 12 : ℕ) : ℝ))) *
      (300000000 : ℝ)
    refine ⟨thresholdSolver τ, ?_⟩
    have hm_kn : 48 * (((2000 * 12 : ℕ) : ℝ) ^ 3 / ((2000 * 1 : ℕ) : ℝ) ^ 2) ≤
        ((300000000 : ℕ) : ℝ) := by norm_num
    have hdec_s := decode_sparse_binary (m := 300000000) (n := 2000 * 12) (σ := 2000 * 1)
      (by omega) (by omega) (by omega)
      (theta_mem_Icc 2000 (by norm_num) (by norm_num)).1 hth_lt hm_kn
    simp only [Nat.cast_ofNat] at hdec_s
    have hdec : 1 - ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ ≤
        ((lpnSampleDist 300000000 (2000 * 12)
            (approxSparseRowDistBinary (2000 * 12) (2000 * 1) (by omega) (by omega))
            (bernoulliZMod2 (theta 2000 (1 / 200000))
              (theta_mem_Icc 2000 (by norm_num) (by norm_num)).1
              (theta_mem_Icc 2000 (by norm_num) (by norm_num)).2)).toOuterMeasure
          {t | ∀ v : Fin (2000 * 12) → ZMod 2,
            (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}).toReal := by
      refine hdec_s.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono ?_))
      rintro t ⟨hs, hother⟩ v
      constructor
      · intro hv; dsimp [τ] at hv; by_contra hne; linarith [hother v hne]
      · rintro rfl; exact hs.le
    have hsol := thresholdSolver_success_ge (F := ZMod 2) (m := 300000000) (n := 2000 * 12)
      (approxSparseRowDistBinary (2000 * 12) (2000 * 1) (by omega) (by omega))
      (bernoulliZMod2 (theta 2000 (1 / 200000))
        (theta_mem_Icc 2000 (by norm_num) (by norm_num)).1
        (theta_mem_Icc 2000 (by norm_num) (by norm_num)).2) τ
    have hcomb := hdec.trans hsol
    have h2inv : ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * (2000 * 12) - 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * (2000 * 12) - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 2 := by norm_num
    rw [successProb_lpnBinaryApproxSparse]
    calc (1 : ℝ) / 2 = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - ((2 : ℝ) ^ (2 * (2000 * 12) - 1))⁻¹ := sub_le_sub_left h2inv 1
      _ ≤ _ := hcomb

/-- Abstract success-probability lower bound `≥ 1/2` for `exactZeroNoiseSolver` on exact-sparse
LPN over `ZMod 3`, avoiding concrete large exponents during proof elaboration. -/
private lemma zmod3_exact_solver_ge_half {m d s : ℕ} {ε_noise : ℝ}
    (hd : 0 < d) (hs : s ≤ d) (hε0 : 0 ≤ ε_noise) (hε1 : ε_noise ≤ 1)
    (hnoise : (m : ℝ) * ε_noise ≤ 1 / 10)
    (hcap : 2 * (d : ℝ) + 2 ≤ ((s : ℝ) / (2 * (d : ℝ))) * (m : ℝ)) :
    (1 : ℝ) / 2 ≤ successProb
      (lpnFieldExactSparse (ZMod 3) m d s ε_noise hs (by rw [ZMod.card]; omega) hε0 hε1)
      exactZeroNoiseSolver := by
  have hq3 : (Fintype.card (ZMod 3) : ℝ) = 3 := by rw [ZMod.card]; norm_num
  have hsol := exactZeroNoiseSolver_success_ge (F := ZMod 3) (m := m) (d := d)
    (exactWeightRowDist (ZMod 3) d s hs (by rw [ZMod.card]; omega))
    (bernoulliField (ZMod 3) ε_noise hε0 hε1)
  have herr_ge : (9 : ℝ) / 10 ≤ ((bernoulliField (ZMod 3) ε_noise hε0 hε1 0).toReal) ^ m := by
    have h0 : 1 - ε_noise ≤ (bernoulliField (ZMod 3) ε_noise hε0 hε1 0).toReal := by
      rw [bernoulliField_toReal_zero]
      have : 0 ≤ ε_noise / (Fintype.card (ZMod 3) : ℝ) := div_nonneg hε0 (by positivity)
      linarith
    have hb := one_add_mul_le_pow (a := -ε_noise) (by linarith) m
    rw [← sub_eq_add_neg] at hb
    calc (9 : ℝ) / 10 ≤ 1 + (m : ℝ) * (-ε_noise) := by linarith
      _ ≤ (1 - ε_noise) ^ m := hb
      _ ≤ ((bernoulliField (ZMod 3) ε_noise hε0 hε1 0).toReal) ^ m :=
          pow_le_pow_left₀ (by linarith) h0 m
  have hinj := matrix_inj_prob_ge (F := ZMod 3) (m := m) (d := d)
    (exactWeightRowDist (ZMod 3) d s hs (by rw [ZMod.card]; omega))
    (p := (s : ℝ) / (2 * (d : ℝ)))
    (fun v hv ↦ exactWeight_dot_zero_zmod3 hs hd v hv)
  have htail : ((Fintype.card (ZMod 3) : ℝ) ^ d) *
      Real.exp (-(((s : ℝ) / (2 * (d : ℝ))) * (m : ℝ))) ≤ 1 / 4 := by
    rw [hq3]
    have h2e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h3e : (3 : ℝ) ^ d ≤ Real.exp (2 * (d : ℝ)) := by
      calc (3 : ℝ) ^ d ≤ (Real.exp 2) ^ d := pow_le_pow_left₀ (by norm_num) (by linarith) d
        _ = Real.exp ((d : ℝ) * 2) := (Real.exp_nat_mul 2 d).symm
        _ = Real.exp (2 * (d : ℝ)) := by ring_nf
    calc (3 : ℝ) ^ d * Real.exp (-(((s : ℝ) / (2 * (d : ℝ))) * (m : ℝ)))
        ≤ Real.exp (2 * (d : ℝ)) * Real.exp (-(((s : ℝ) / (2 * (d : ℝ))) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right h3e (Real.exp_pos _).le
      _ = Real.exp (2 * (d : ℝ) - ((s : ℝ) / (2 * (d : ℝ))) * (m : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
          linarith
  have hinj34 : (3 : ℝ) / 4 ≤ ((lpnMatrixPMF
      (exactWeightRowDist (ZMod 3) d s hs (by rw [ZMod.card]; omega)) m).toOuterMeasure
        {A | ∀ v : Fin d → ZMod 3, v ≠ 0 → A *ᵥ v ≠ 0}).toReal := by linarith
  rw [successProb_lpnFieldExactSparse]
  calc (1 : ℝ) / 2 ≤ (3 / 4) * (9 / 10) := by norm_num
    _ ≤ _ := mul_le_mul hinj34 herr_ge (by norm_num) (by linarith)
    _ ≤ _ := hsol

/-- Abstract success-probability lower bound `≥ 1/2` for `exactZeroNoiseSolver` on exact-sparse
binary LPN over `ZMod 2` with odd sparsity `s`, avoiding large concrete exponents. -/
private lemma zmod2_exact_solver_ge_half {m d s : ℕ} {ε_noise : ℝ}
    (hs0 : 1 ≤ s) (hsd : s < d) (hodd : s % 2 = 1) (hε0 : 0 ≤ ε_noise) (hε1 : ε_noise ≤ 1)
    (hnoise : (m : ℝ) * ε_noise ≤ 1 / 10)
    (hcap : (d : ℝ) + 2 ≤
      ((s : ℝ) * ((d - s : ℕ) : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ))) * (m : ℝ)) :
    (1 : ℝ) / 2 ≤ successProb
      (lpnBinaryExactSparse m d s ε_noise hsd.le hε0 hε1) exactZeroNoiseSolver := by
  have hq2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by rw [ZMod.card]; norm_num
  have hsol := exactZeroNoiseSolver_success_ge (F := ZMod 2) (m := m) (d := d)
    (exactWeightRowDist (ZMod 2) d s hsd.le (by rw [ZMod.card]))
    (bernoulliZMod2 ε_noise hε0 hε1)
  have herr_ge : (9 : ℝ) / 10 ≤ ((bernoulliZMod2 ε_noise hε0 hε1 0).toReal) ^ m := by
    have h0 : (bernoulliZMod2 ε_noise hε0 hε1 0).toReal = 1 - ε_noise := by
      rw [bernoulliZMod2_apply_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]
    rw [h0]
    have hb := one_add_mul_le_pow (a := -ε_noise) (by linarith) m
    rw [← sub_eq_add_neg] at hb
    calc (9 : ℝ) / 10 ≤ 1 + (m : ℝ) * (-ε_noise) := by linarith
      _ ≤ (1 - ε_noise) ^ m := hb
  set p : ℝ := (s : ℝ) * ((d - s : ℕ) : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ))
  have hinj := matrix_inj_prob_ge (F := ZMod 2) (m := m) (d := d)
    (exactWeightRowDist (ZMod 2) d s hsd.le (by rw [ZMod.card]))
    (p := p) (fun v hv ↦ exactWeight_dot_zero_zmod2_odd hs0 hsd hodd v hv)
  have htail : ((Fintype.card (ZMod 2) : ℝ) ^ d) * Real.exp (-(p * (m : ℝ))) ≤ 1 / 4 := by
    rw [hq2]
    have h2e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h2e : (2 : ℝ) ^ d ≤ Real.exp (d : ℝ) := by
      calc (2 : ℝ) ^ d ≤ (Real.exp 1) ^ d := pow_le_pow_left₀ (by norm_num) h2e1 d
        _ = Real.exp ((d : ℝ) * 1) := (Real.exp_nat_mul 1 d).symm
        _ = Real.exp (d : ℝ) := by ring_nf
    calc (2 : ℝ) ^ d * Real.exp (-(p * (m : ℝ)))
        ≤ Real.exp (d : ℝ) * Real.exp (-(p * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp ((d : ℝ) - p * (m : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
          linarith
  have hinj34 : (3 : ℝ) / 4 ≤ ((lpnMatrixPMF
      (exactWeightRowDist (ZMod 2) d s hsd.le (by rw [ZMod.card])) m).toOuterMeasure
        {A | ∀ v : Fin d → ZMod 2, v ≠ 0 → A *ᵥ v ≠ 0}).toReal := by linarith
  rw [successProb_lpnBinaryExactSparse]
  calc (1 : ℝ) / 2 ≤ (3 / 4) * (9 / 10) := by norm_num
    _ ≤ _ := mul_le_mul hinj34 herr_ge (by norm_num) (by linarith)
    _ ≤ _ := hsol

/-- Joint non-vacuity witness for Theorem `thm: approx_exact_q` (`approx_exact_q`) and repaired
Theorem 5.3.2 (`finale_sparse_lpn_field`) over the non-binary finite field `ZMod 3` with
`n = 10, σ = 1, k = 2000, m = 10^6, η = 1 / (10 * k * m), ε = δ = 1/2`. -/
theorem finale_sparse_lpn_field_nonvacuous :
    let F := ZMod 3
    let n : ℕ := 10
    let σ : ℕ := 1
    let k : ℕ := 2000
    let m : ℕ := 1000000
    let η : ℝ := 1 / (10 * (k : ℝ) * (m : ℝ))
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (0 < n) ∧ (0 < k) ∧ (0 < σ) ∧
    (Fintype.card F * σ ≤ (Fintype.card F - 1) * n) ∧
    (0 < η) ∧ (η < 1 / 8) ∧
    (48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log (Fintype.card F) ≤ m) ∧
    (1200 * n ≤ m) ∧
    (0 < ε) ∧ (6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ) ∧
    (192 / δ * Real.log (16 / ε) < k) ∧
    ((k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε) ∧
    ∃ alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F),
      ε ≤ successProb
        (lpnFieldExactSparse F m (k * n) (k * σ) (phi k η) (by omega) (by rw [ZMod.card]; omega)
          (phi_mem_Icc k (by norm_num) (by norm_num)).1
          (phi_mem_Icc k (by norm_num) (by norm_num)).2) alg := by
  dsimp only
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have hq3 : (Fintype.card (ZMod 3) : ℝ) = 3 := by rw [ZMod.card]; norm_num
  have hlog3 : Real.log (Fintype.card (ZMod 3) : ℝ) ≤ 2 := by
    rw [hq3]
    calc Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 2 := by norm_num
  refine ⟨by omega, by omega, by omega, by rw [ZMod.card]; omega, by norm_num, by norm_num,
    by linarith, by omega, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · have h32 : (16 : ℝ) / (1 / 2) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · refine ⟨exactZeroNoiseSolver, zmod3_exact_solver_ge_half (by omega) (by omega)
      (phi_mem_Icc 2000 (by norm_num) (by norm_num)).1
      (phi_mem_Icc 2000 (by norm_num) (by norm_num)).2 ?_ ?_⟩
    · have h := phi_le_mul 2000 (by norm_num : (0 : ℝ) ≤ 1 / (10 * 2000 * 1000000)) (by norm_num)
      simp only [Nat.cast_ofNat] at h ⊢
      linarith
    · norm_num

/-- Joint non-vacuity witness for Corollary `thm: approx_exact` (`approx_exact`) and repaired
Theorem 5.3.1 (`finale_sparse_lpn_binary`) over `ZMod 2` with odd `k = 2001`, `n = 10, σ = 1`,
`m = 300000`, `η = 1 / (10 * k * m)`, `ε = δ = 1/2`. -/
theorem finale_sparse_lpn_binary_nonvacuous :
    let n : ℕ := 10
    let σ : ℕ := 1
    let k : ℕ := 2001
    let m : ℕ := 300000
    let η : ℝ := 1 / (10 * (k : ℝ) * (m : ℝ))
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (0 < n) ∧ (0 < k) ∧ (0 < σ) ∧ (2 * σ ≤ n) ∧
    (0 < η) ∧ (η < 1 / 8) ∧
    (48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) ≤ m) ∧
    (1200 * n ≤ m) ∧
    (0 < ε) ∧ (6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ) ∧
    (192 / δ * Real.log (16 / ε) < k) ∧
    ((k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε) ∧
    ∃ alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
        PMF (Fin (k * n) → ZMod 2),
      ε ≤ successProb
        (lpnBinaryExactSparse m (k * n) (k * σ) (theta k η) (by omega)
          (theta_mem_Icc k (by norm_num) (by norm_num)).1
          (theta_mem_Icc k (by norm_num) (by norm_num)).2) alg := by
  dsimp only
  simp only [Nat.cast_ofNat, Nat.cast_one]
  refine ⟨by omega, by omega, by omega, by omega, by norm_num, by norm_num,
    by norm_num, by omega, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · have h32 : (16 : ℝ) / (1 / 2) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · refine ⟨exactZeroNoiseSolver, zmod2_exact_solver_ge_half (by omega) (by omega) (by omega)
      (theta_mem_Icc 2001 (by norm_num) (by norm_num)).1
      (theta_mem_Icc 2001 (by norm_num) (by norm_num)).2 ?_ ?_⟩
    · have h := theta_le_mul 2001 (by norm_num : (0 : ℝ) ≤ 1 / (10 * 2001 * 300000)) (by norm_num)
      simp only [Nat.cast_ofNat] at h ⊢
      linarith
    · norm_num

end Papers.arxiv_2605_10056
