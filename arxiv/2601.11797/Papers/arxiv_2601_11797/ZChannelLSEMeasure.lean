module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya
   Mazumdar, "The Noisy Quantitative Group Testing Problem", arXiv:2601.11797 (v2),
   https://arxiv.org/abs/2601.11797. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11797.LinearEstimatorMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Measure Decomposition and Good-Environment Event for Z-Channel LSE Refutation

Provides the support-split product-measure decomposition (`combineMat`, `muEnv`, `muCol`, `muCols`)
and the concentration event (`goodEnv`, `prob_goodEnv_ge`) used in
`Papers.arxiv_2601_11797.ZChannelLSERefutation`.
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Matrix NNReal Topology

namespace ZChannelLSE

lemma unitInterval_symm_half : unitInterval.symm halfUnitInterval = halfUnitInterval := by
  ext
  rw [unitInterval.coe_symm_eq, coe_halfUnitInterval]
  norm_num

/-- Symmetric Bernoulli `Ber(1 / 2)` probability measure on `ℝ`. -/
noncomputable def bernHalf : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) 0 halfUnitInterval

lemma bernHalf_def : bernHalf = bernoulliMeasure (1 : ℝ) 0 halfUnitInterval := by rfl

scoped instance isProb_bernHalf : IsProbabilityMeasure bernHalf := by
  dsimp [bernHalf]; infer_instance

/-- Law of the test-matrix entries restricted to the support `D`. -/
noncomputable def muMatD (m : ℕ) {n : ℕ} (D : Finset (Fin n)) :
    Measure (Fin m → D → ℝ) :=
  Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : D ↦ bernHalf

lemma muMatD_def (m : ℕ) {n : ℕ} (D : Finset (Fin n)) :
    muMatD m D = Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : D ↦ bernHalf := by rfl

scoped instance isProb_muMatD (m : ℕ) {n : ℕ} (D : Finset (Fin n)) :
    IsProbabilityMeasure (muMatD m D) := by
  dsimp [muMatD]; infer_instance

/-- Law of a single i.i.d. `Ber(1 / 2)` column vector of length `m`. -/
noncomputable def muCol (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ bernHalf

lemma muCol_def (m : ℕ) : muCol m = Measure.pi fun _ : Fin m ↦ bernHalf := by rfl

scoped instance isProb_muCol (m : ℕ) : IsProbabilityMeasure (muCol m) := by
  dsimp [muCol]; infer_instance

/-- Joint law of the off-support columns `{j // j ∉ D}` of the test matrix. -/
noncomputable def muCols (m : ℕ) {n : ℕ} (D : Finset (Fin n)) :
    Measure ({j : Fin n // j ∉ D} → (Fin m → ℝ)) :=
  Measure.pi fun _ ↦ muCol m

lemma muCols_def (m : ℕ) {n : ℕ} (D : Finset (Fin n)) :
    muCols m D = Measure.pi fun _ ↦ muCol m := by rfl

scoped instance isProb_muCols (m : ℕ) {n : ℕ} (D : Finset (Fin n)) :
    IsProbabilityMeasure (muCols m D) := by
  dsimp [muCols]; infer_instance

/-- Joint environment measure pairing the support-restricted design `muMatD` with Z-channel
noise. -/
noncomputable def muEnv (m n : ℕ) (D : Finset (Fin n)) :
    Measure ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) :=
  (muMatD m D).prod (zChannelNoiseMeasure m n halfUnitInterval)

lemma muEnv_def (m n : ℕ) (D : Finset (Fin n)) :
    muEnv m n D = (muMatD m D).prod (zChannelNoiseMeasure m n halfUnitInterval) := by rfl

scoped instance isProb_muEnv (m n : ℕ) (D : Finset (Fin n)) :
    IsProbabilityMeasure (muEnv m n D) := by
  dsimp [muEnv]; infer_instance

/-- Reconstructs an `m × n` test matrix from its support columns `aD` and off-support columns
`aDc`. -/
noncomputable def combineMat {m n : ℕ} (D : Finset (Fin n))
    (aD : Fin m → D → ℝ) (aDc : {j : Fin n // j ∉ D} → Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun t j ↦ if hj : j ∈ D then aD t ⟨j, hj⟩ else aDc ⟨j, hj⟩ t

@[simp]
lemma combineMat_apply {m n : ℕ} (D : Finset (Fin n))
    (aD : Fin m → D → ℝ) (aDc : {j : Fin n // j ∉ D} → Fin m → ℝ) (t : Fin m) (j : Fin n) :
    combineMat D aD aDc t j = if hj : j ∈ D then aD t ⟨j, hj⟩ else aDc ⟨j, hj⟩ t := by
  simp [combineMat]

lemma measurable_combineMat {m n : ℕ} (D : Finset (Fin n)) :
    Measurable (fun p : (Fin m → D → ℝ) × ({j : Fin n // j ∉ D} → Fin m → ℝ) ↦
      combineMat D p.1 p.2) := by
  refine Matrix.measurable_iff.mpr fun t j ↦ ?_
  by_cases hj : j ∈ D
  · simp only [combineMat, Matrix.of_apply, hj, ↓reduceDIte]
    exact (measurable_pi_apply (⟨j, hj⟩ : D)).comp ((measurable_pi_apply t).comp measurable_fst)
  · simp only [combineMat, Matrix.of_apply, hj, ↓reduceDIte]
    exact (measurable_pi_apply t).comp ((measurable_pi_apply (⟨j, hj⟩ : {j // j ∉ D})).comp
      measurable_snd)

lemma map_combineMat_eq_bernoulliMatrixMeasure (m n : ℕ) (D : Finset (Fin n)) :
    ((muMatD m D).prod (muCols m D)).map (fun p ↦ combineMat D p.1 p.2) =
      bernoulliMatrixMeasure m n := by
  let nuFlat : Measure (Fin m × Fin n → ℝ) := Measure.pi fun _ : Fin m × Fin n ↦ bernHalf
  let toFlatA : (Fin m → Fin n → ℝ) → (Fin m × Fin n → ℝ) := fun A e ↦ A e.1 e.2
  let toFlatSplit :
      (Fin m → D → ℝ) × ({j : Fin n // j ∉ D} → Fin m → ℝ) → (Fin m × Fin n → ℝ) :=
    fun p e ↦ if he : e.2 ∈ D then p.1 e.1 ⟨e.2, he⟩ else p.2 ⟨e.2, he⟩ e.1
  let fromFlat : (Fin m × Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ :=
    fun f ↦ Matrix.of fun t j ↦ f (t, j)
  have m_toFlatA : Measurable toFlatA :=
    Measurable.of_eval fun e ↦ (measurable_pi_apply e.2).comp (measurable_pi_apply e.1)
  have m_toFlatSplit : Measurable toFlatSplit := Measurable.of_eval fun e ↦ by
    by_cases he : e.2 ∈ D
    · simp only [toFlatSplit, he, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e.2, he⟩ : D)).comp
        ((measurable_pi_apply e.1).comp measurable_fst)
    · simp only [toFlatSplit, he, ↓reduceDIte]
      exact (measurable_pi_apply e.1).comp
        ((measurable_pi_apply (⟨e.2, he⟩ : {j // j ∉ D})).comp measurable_snd)
  have m_fromFlat : Measurable fromFlat :=
    Matrix.measurable_iff.mpr fun t j ↦ measurable_pi_apply (t, j)
  have h1 : (Measure.pi fun _ : Fin m ↦ rowBernoulliMeasure n halfUnitInterval).map toFlatA =
      nuFlat := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply m_toFlatA (MeasurableSet.univ_pi hs)]
    have hpre : toFlatA ⁻¹' Set.univ.pi s =
        Set.univ.pi fun t ↦ Set.univ.pi fun j ↦ s (t, j) := by
      ext A; simp [toFlatA]
    rw [hpre, Measure.pi_pi]
    simp_rw [rowBernoulliMeasure_def, Measure.pi_pi]
    exact (Fintype.prod_prod_type fun e : Fin m × Fin n ↦ bernHalf (s e)).symm
  have h2 : ((muMatD m D).prod (muCols m D)).map toFlatSplit = nuFlat := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply m_toFlatSplit (MeasurableSet.univ_pi hs)]
    have hpre : toFlatSplit ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun t ↦ Set.univ.pi fun d : D ↦ s (t, d.1)) ×ˢ
          (Set.univ.pi fun j : {j : Fin n // j ∉ D} ↦ Set.univ.pi fun t ↦ s (t, j.1)) := by
      ext ⟨aD, aDc⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
        toFlatSplit]
      constructor
      · intro h
        exact ⟨fun t d ↦ by simpa [d.2] using h (t, d.1),
          fun j t ↦ by simpa [j.2] using h (t, j.1)⟩
      · rintro ⟨hD, hDc⟩ ⟨t, j⟩
        by_cases hj : j ∈ D
        · simpa [hj] using hD t ⟨j, hj⟩
        · simpa [hj] using hDc ⟨j, hj⟩ t
    rw [hpre, Measure.prod_prod, muMatD, muCols, Measure.pi_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi, muCol, Measure.pi_pi]
    rw [Finset.prod_comm
        (f := fun (j : {j : Fin n // j ∉ D}) (t : Fin m) ↦ bernHalf (s (t, j.1))),
      ← Finset.prod_mul_distrib]
    conv_rhs => rw [Fintype.prod_prod_type]
    refine Fintype.prod_congr _ _ fun t ↦ ?_
    convert Fintype.prod_subtype_mul_prod_subtype (fun j ↦ j ∈ D) (fun j ↦ bernHalf (s (t, j)))
  have h3 : (fun p : (Fin m → D → ℝ) × ({j : Fin n // j ∉ D} → Fin m → ℝ) ↦
      combineMat D p.1 p.2) = fromFlat ∘ toFlatSplit := by
    ext ⟨aD, aDc⟩ t j; rfl
  have h4 : (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ : (Fin m → Fin n → ℝ) →
      Matrix (Fin m) (Fin n) ℝ) = fromFlat ∘ toFlatA := by
    ext A t j; rfl
  rw [h3, ← Measure.map_map m_fromFlat m_toFlatSplit, h2, ← h1,
    Measure.map_map m_fromFlat m_toFlatA, ← h4, bernoulliMatrixMeasure_def,
    matrixBernoulliMeasure_def]

lemma map_prod_combineMat (m n : ℕ) (D : Finset (Fin n)) :
    ((muEnv m n D).prod (muCols m D)).map
        (fun q : ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) ×
            ({j : Fin n // j ∉ D} → Fin m → ℝ) ↦
          (combineMat D q.1.1 q.2, q.1.2)) =
      (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n halfUnitInterval) := by
  let swap : ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) ×
        ({j : Fin n // j ∉ D} → Fin m → ℝ) →
      ((Fin m → D → ℝ) × ({j : Fin n // j ∉ D} → Fin m → ℝ)) × Matrix (Fin m) (Fin n) ℝ :=
    fun q ↦ ((q.1.1, q.2), q.1.2)
  have m_swap : Measurable swap :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have hswap : ((muEnv m n D).prod (muCols m D)).map swap =
      ((muMatD m D).prod (muCols m D)).prod (zChannelNoiseMeasure m n halfUnitInterval) := by
    classical
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply m_swap (hs.prod ht), Measure.prod_apply (m_swap (hs.prod ht))]
    have hpre : ∀ q : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ,
        Prod.mk q ⁻¹' (swap ⁻¹' (s ×ˢ t)) =
          if q.2 ∈ t then Prod.mk q.1 ⁻¹' s else ∅ := fun ⟨aD, Z⟩ ↦ by
      ext aDc; by_cases hZ : Z ∈ t <;> simp [swap, hZ]
    have hlint : ∫⁻ q, (muCols m D) (Prod.mk q ⁻¹' (swap ⁻¹' (s ×ˢ t))) ∂muEnv m n D =
        ∫⁻ q, (Prod.snd ⁻¹' t).indicator (fun q ↦ (muCols m D) (Prod.mk q.1 ⁻¹' s)) q
          ∂muEnv m n D := by
      refine lintegral_congr fun ⟨aD, Z⟩ ↦ ?_
      rw [hpre ⟨aD, Z⟩]
      by_cases hZ : Z ∈ t <;> simp [hZ]
    have hm_ind : Measurable (fun q : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
        (Prod.snd ⁻¹' t).indicator (fun q ↦ (muCols m D) (Prod.mk q.1 ⁻¹' s)) q) :=
      ((measurable_measure_prodMk_left hs).comp measurable_fst).indicator
        (ht.preimage measurable_snd)
    rw [hlint, muEnv, lintegral_prod
      (f := fun q ↦ (Prod.snd ⁻¹' t).indicator (fun q ↦ (muCols m D) (Prod.mk q.1 ⁻¹' s)) q)
      hm_ind.aemeasurable]
    simp_rw [show ∀ aD Z, (Prod.snd ⁻¹' t).indicator
        (fun q ↦ (muCols m D) (Prod.mk q.1 ⁻¹' s)) (aD, Z) =
          t.indicator (fun _ ↦ (muCols m D) (Prod.mk aD ⁻¹' s)) Z from fun _ _ ↦ rfl,
      lintegral_indicator ht, lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), ← Measure.prod_apply hs,
      mul_comm]
  have hcomp : (fun q : ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) ×
        ({j : Fin n // j ∉ D} → Fin m → ℝ) ↦ (combineMat D q.1.1 q.2, q.1.2)) =
      Prod.map (fun p ↦ combineMat D p.1 p.2) id ∘ swap := rfl
  rw [hcomp, ← Measure.map_map ((measurable_combineMat D).prodMap measurable_id) m_swap, hswap,
    ← Measure.map_prod_map _ _ (measurable_combineMat D) measurable_id,
    map_combineMat_eq_bernoulliMatrixMeasure, Measure.map_id]

/-- Residual vector `y_t - (1 / 2) ∑_{d ∈ D} A_{t, d}` at row `t` for environment `ω`. -/
noncomputable def rVec {m n : ℕ} (D : Finset (Fin n))
    (ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) (t : Fin m) : ℝ :=
  ∑ d : D, ω.1 t d * (ω.2 t d.1 - 1 / 2)

lemma rVec_def {m n : ℕ} (D : Finset (Fin n))
    (ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) (t : Fin m) :
    rVec D ω t = ∑ d : D, ω.1 t d * (ω.2 t d.1 - 1 / 2) := by rfl

lemma measurable_rVec {m n : ℕ} (D : Finset (Fin n)) (t : Fin m) :
    Measurable (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦ rVec D ω t) := by
  refine Finset.measurable_sum Finset.univ fun d _ ↦ ?_
  refine Measurable.mul
    ((measurable_pi_apply d).comp ((measurable_pi_apply t).comp measurable_fst)) ?_
  exact Measurable.sub ((Matrix.measurable_apply (i := t) (j := d.1)).comp measurable_snd)
    measurable_const

lemma ae_bernHalf_zero_one : ∀ᵐ x ∂bernHalf, x = 0 ∨ x = 1 := by
  rw [ae_iff, show {x : ℝ | ¬ (x = 0 ∨ x = 1)} = ({0, 1} : Set ℝ)ᶜ by ext x; simp [not_or],
    measure_compl (by simp) (measure_ne_top _ _), measure_univ]
  dsimp [bernHalf]
  rw [bernoulliMeasure_apply_of_mem_of_mem halfUnitInterval (by simp) (by simp) (by simp),
    tsub_self]

lemma ae_muMatD_zero_one {m n : ℕ} (D : Finset (Fin n)) :
    ∀ᵐ aD ∂muMatD m D, ∀ (t : Fin m) (d : D), aD t d = 0 ∨ aD t d = 1 := by
  refine ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun d ↦ ?_
  have heval : HasLaw (fun aD : Fin m → D → ℝ ↦ aD t d) bernHalf (muMatD m D) :=
    ((measurePreserving_eval (fun _ : D ↦ bernHalf) d).comp
      (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : D ↦ bernHalf) t)).hasLaw
  exact (ae_map_iff heval.aemeasurable
    ((measurableSet_singleton 0).union (measurableSet_singleton 1))).mp
    (heval.map_eq.symm ▸ ae_bernHalf_zero_one)

lemma ae_muCols_zero_one {m n : ℕ} (D : Finset (Fin n)) :
    ∀ᵐ aDc ∂muCols m D, ∀ (j : {j : Fin n // j ∉ D}) (t : Fin m),
      aDc j t = 0 ∨ aDc j t = 1 := by
  refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun t ↦ ?_
  have heval : HasLaw (fun aDc : {j : Fin n // j ∉ D} → Fin m → ℝ ↦ aDc j t)
      bernHalf (muCols m D) :=
    ((measurePreserving_eval (fun _ : Fin m ↦ bernHalf) t).comp
      (measurePreserving_eval (fun _ ↦ muCol m) j)).hasLaw
  exact (ae_map_iff heval.aemeasurable
    ((measurableSet_singleton 0).union (measurableSet_singleton 1))).mp
    (heval.map_eq.symm ▸ ae_bernHalf_zero_one)

lemma ae_zChannelHalf_zero_one (m n : ℕ) :
    ∀ᵐ Z ∂zChannelNoiseMeasure m n halfUnitInterval, IsBinaryMatrix Z := by
  rw [zChannelNoiseMeasure_def, unitInterval_symm_half]
  exact ae_isBinaryMatrix_matrixBernoulliMeasure halfUnitInterval

lemma muEnv_ae_rVec_abs_le {m n k : ℕ} {D : Finset (Fin n)} (hD : D ∈ sparseSubsets n k) :
    ∀ᵐ ω ∂muEnv m n D, ∀ t : Fin m, |rVec D ω t| ≤ k := by
  filter_upwards [(measurePreserving_fst
      (ν := zChannelNoiseMeasure m n halfUnitInterval)).quasiMeasurePreserving.ae
      (ae_muMatD_zero_one D),
    (measurePreserving_snd (μ := muMatD m D)).quasiMeasurePreserving.ae
      (ae_zChannelHalf_zero_one m n)] with ω hA hZ t
  calc |rVec D ω t|
      ≤ ∑ d : D, |ω.1 t d * (ω.2 t d.1 - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : D, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ by
        rcases hA t d with h | h <;> rcases (isBinaryMatrix_iff _).mp hZ t d.1 with k0 | k0 <;>
          simp [h, k0] <;> norm_num
    _ = k := by simp [mem_sparseSubsets_iff.mp hD]

lemma muEnv_row_moments {m n k : ℕ} {D : Finset (Fin n)} (hD : D ∈ sparseSubsets n k)
    (hk1 : 1 ≤ k) (i₀ : Fin n) (hi₀ : i₀ ∈ D) (t : Fin m) :
    let P := muEnv m n D
    let u : ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) → ℝ := fun ω ↦ ω.1 t ⟨i₀, hi₀⟩
    let r : ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) → ℝ := fun ω ↦ rVec D ω t
    ∫ ω, r ω ^ 2 ∂P = (k : ℝ) / 8 ∧
    ∫ ω, r ω ^ 4 ∂P ≤ 5 * (k : ℝ) ^ 2 / 64 ∧
    ∫ ω, (1 - 2 * u ω) * r ω ∂P = 0 ∧
    ∫ ω, ((1 - 2 * u ω) * r ω) ^ 2 ∂P = (k : ℝ) / 8 := by
  intro P u r
  let X : D → ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) → ℝ :=
    fun d ω ↦ ω.1 t d * (ω.2 t d.1 - 1 / 2)
  have mX : ∀ d, Measurable (X d) := fun d ↦ by
    refine Measurable.mul
      ((measurable_pi_apply d).comp ((measurable_pi_apply t).comp measurable_fst)) ?_
    exact Measurable.sub ((Matrix.measurable_apply (i := t) (j := d.1)).comp measurable_snd)
      measurable_const
  have hindA : iIndepFun (fun (d : D) (aD : Fin m → D → ℝ) ↦ aD t d) (muMatD m D) := by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : D ↦ bernHalf) t
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun d : D ↦
      (((measurable_pi_apply d).comp (measurable_pi_apply t) :
        Measurable (fun aD : Fin m → D → ℝ ↦ aD t d)).aemeasurable))).mpr ?_
    dsimp [muMatD]
    rw [show (fun aD : Fin m → D → ℝ ↦ fun d : D ↦ aD t d) = Function.eval t from rfl, hmp.map_eq]
    congr 1; funext d
    exact ((measurePreserving_eval (fun _ : D ↦ bernHalf) d).comp hmp).map_eq.symm
  have hindZ : iIndepFun (fun (d : D) (Z : Matrix (Fin m) (Fin n) ℝ) ↦ Z t d.1)
      (zChannelNoiseMeasure m n halfUnitInterval) := by
    rw [zChannelNoiseMeasure_def, unitInterval_symm_half]
    exact (iIndepFun_row_entries_matrixBernoulliMeasure
      halfUnitInterval t).precomp Subtype.val_injective
  have hpair : iIndepFun (fun (d : D) ω ↦ (ω.1 t d, ω.2 t d.1)) P :=
    iIndepFun_prod_pair hindA hindZ (fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply t))
      (fun _ ↦ Matrix.measurable_apply)
  have hX_ind : iIndepFun X P :=
    hpair.comp (fun _ p ↦ p.1 * (p.2 - 1 / 2))
      (fun _ ↦ measurable_fst.mul (measurable_snd.sub measurable_const))
  have haeAZ : ∀ᵐ ω ∂P, ∀ d : D, (ω.1 t d = 0 ∨ ω.1 t d = 1) ∧
      (ω.2 t d.1 = 0 ∨ ω.2 t d.1 = 1) := by
    filter_upwards [(measurePreserving_fst
        (ν := zChannelNoiseMeasure m n halfUnitInterval)).quasiMeasurePreserving.ae
        (ae_muMatD_zero_one D),
      (measurePreserving_snd (μ := muMatD m D)).quasiMeasurePreserving.ae
        (ae_zChannelHalf_zero_one m n)] with ω hA hZ d
    exact ⟨hA t d, (isBinaryMatrix_iff _).mp hZ t d.1⟩
  have hX_Lp : ∀ d, MemLp (X d) 4 P := fun d ↦
    MemLp.of_bound (mX d).aestronglyMeasurable 1 <| by
      filter_upwards [haeAZ] with ω hω
      rcases (hω d).1 with h | h <;> rcases (hω d).2 with k0 | k0 <;>
        simp [X, h, k0, Real.norm_eq_abs] <;> norm_num
  have hA_law : ∀ d : D, HasLaw (fun aD : Fin m → D → ℝ ↦ aD t d) bernHalf (muMatD m D) :=
    fun d ↦ ((measurePreserving_eval (fun _ : D ↦ bernHalf) d).comp
      (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : D ↦ bernHalf) t)).hasLaw
  have hZ_law : ∀ d : D, HasLaw (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z t d.1) bernHalf
      (zChannelNoiseMeasure m n halfUnitInterval) := fun d ↦ by
    rw [zChannelNoiseMeasure_def, unitInterval_symm_half]
    exact hasLaw_entry_matrixBernoulliMeasure halfUnitInterval t d.1
  have hA_int1 : ∀ d, ∫ aD : Fin m → D → ℝ, aD t d ∂muMatD m D = 1 / 2 := fun d ↦ by
    rw [← coe_halfUnitInterval]
    exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hA_law d)
  have hA_int2 : ∀ d, ∫ aD : Fin m → D → ℝ, (aD t d) ^ 2 ∂muMatD m D = 1 / 2 := fun d ↦ by
    have hae : (fun aD : Fin m → D → ℝ ↦ (aD t d) ^ 2) =ᵐ[muMatD m D] fun aD ↦ aD t d := by
      filter_upwards [ae_muMatD_zero_one D] with aD hA
      rcases hA t d with h | h <;> simp [h]
    rw [integral_congr_ae hae, hA_int1 d]
  have hZ_int1 : ∀ d : D, ∫ Z : Matrix (Fin m) (Fin n) ℝ, Z t d.1 - 1 / 2
      ∂zChannelNoiseMeasure m n halfUnitInterval = 0 := fun d ↦ by
    have hint := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hZ_law d)
    rw [coe_halfUnitInterval] at hint
    have hZ_int : Integrable (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z t d.1)
        (zChannelNoiseMeasure m n halfUnitInterval) :=
      Integrable.of_bound (Matrix.measurable_apply.aestronglyMeasurable) 1 <| by
        filter_upwards [ae_zChannelHalf_zero_one m n] with Z hZ
        rcases (isBinaryMatrix_iff _).mp hZ t d.1 with h | h <;> simp [h]
    rw [integral_sub hZ_int (integrable_const _), hint, integral_const, probReal_univ, one_smul,
      sub_self]
  have hZ_int2 : ∀ d : D, ∫ Z : Matrix (Fin m) (Fin n) ℝ, (Z t d.1 - 1 / 2) ^ 2
      ∂zChannelNoiseMeasure m n halfUnitInterval = 1 / 4 := fun d ↦ by
    have hae : (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ (Z t d.1 - 1 / 2) ^ 2) =ᵐ[
        zChannelNoiseMeasure m n halfUnitInterval] fun _ ↦ (1 / 4 : ℝ) := by
      filter_upwards [ae_zChannelHalf_zero_one m n] with Z hZ
      rcases (isBinaryMatrix_iff _).mp hZ t d.1 with h | h <;> simp [h] <;> norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hX_mean : ∀ d, ∫ ω, X d ω ∂P = 0 := fun d ↦ by
    dsimp [P, X, muEnv]
    rw [integral_prod_mul (f := fun aD : Fin m → D → ℝ ↦ aD t d)
      (g := fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z t d.1 - 1 / 2), hZ_int1 d, mul_zero]
  have hX_sq : ∀ d, ∫ ω, X d ω ^ 2 ∂P = 1 / 8 := fun d ↦ by
    have hfun : (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦ X d ω ^ 2) =
        fun ω ↦ (ω.1 t d) ^ 2 * (ω.2 t d.1 - 1 / 2) ^ 2 := by ext ω; dsimp [X]; ring
    rw [hfun]
    dsimp [P, muEnv]
    rw [integral_prod_mul (f := fun aD : Fin m → D → ℝ ↦ (aD t d) ^ 2)
      (g := fun Z : Matrix (Fin m) (Fin n) ℝ ↦ (Z t d.1 - 1 / 2) ^ 2), hA_int2 d, hZ_int2 d]
    norm_num
  have hX_four : ∀ d, ∫ ω, X d ω ^ 4 ∂P = 1 / 32 := fun d ↦ by
    have hae : (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦ X d ω ^ 4) =ᵐ[P]
        fun ω ↦ (1 / 4 : ℝ) * X d ω ^ 2 := by
      filter_upwards [haeAZ] with ω hω
      rcases (hω d).1 with h | h <;> rcases (hω d).2 with k0 | k0 <;>
        simp [X, h, k0] <;> norm_num
    rw [integral_congr_ae hae, integral_const_mul, hX_sq d]; norm_num
  have hr_eq : r = ∑ d : D, X d := by ext ω; simp [r, rVec, X]
  have hcardD : (Fintype.card D : ℝ) = k := by simp [mem_sparseSubsets_iff.mp hD]
  have hr_mean : ∫ ω, r ω ∂P = 0 := by
    rw [hr_eq, Finset.sum_fn]
    rw [integral_finsetSum _ fun d _ ↦ (hX_Lp d).integrable (by norm_num)]
    simp [hX_mean]
  have hr_sq : ∫ ω, r ω ^ 2 ∂P = (k : ℝ) / 8 := by
    have hr_var := IndepFun.variance_sum (μ := P) (X := X) (s := Finset.univ)
      (fun d _ ↦ (hX_Lp d).mono_exponent (by norm_num)) (fun _ _ _ _ hne ↦ hX_ind.indepFun hne)
    rw [show (∑ d : D, X d) = r from hr_eq.symm,
      variance_of_integral_eq_zero (measurable_rVec D t).aemeasurable hr_mean] at hr_var
    rw [hr_var]
    have hsum : ∑ d : D, Var[X d; P] = ∑ _d : D, (1 / 8 : ℝ) :=
      Finset.sum_congr rfl fun d _ ↦ by
        rw [variance_of_integral_eq_zero (mX d).aemeasurable (hX_mean d), hX_sq d]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardD]; ring
  have hr_four : ∫ ω, r ω ^ 4 ∂P ≤ 5 * (k : ℝ) ^ 2 / 64 := by
    have h4 := integral_sum_pow_four_le_of_iIndepFun hX_ind mX hX_Lp hX_mean Finset.univ
    rw [show (fun ω ↦ (∑ d : D, X d ω) ^ 4) = fun ω ↦ r ω ^ 4 from funext fun ω ↦ by
      simp [r, rVec, X]] at h4
    simp only [hX_four, hX_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardD] at h4
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith
  have hur_mean : ∫ ω, (1 - 2 * u ω) * r ω ∂P = 0 := by
    have hsum : (fun ω ↦ (1 - 2 * u ω) * r ω) =
        ∑ d : D, fun ω ↦ ((1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * ω.1 t d) * (ω.2 t d.1 - 1 / 2) := by
      ext ω; simp only [r, rVec, u, Finset.sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl
        fun _ _ ↦ by ring
    have hint_d : ∀ d : D, Integrable
        (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
          ((1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * ω.1 t d) * (ω.2 t d.1 - 1 / 2)) P := fun d ↦ by
      have hm : Measurable (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
          ((1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * ω.1 t d) * (ω.2 t d.1 - 1 / 2)) := by
        refine Measurable.mul (Measurable.mul ?_ ?_) ?_
        · exact Measurable.sub measurable_const (Measurable.mul measurable_const
            ((measurable_pi_apply (⟨i₀, hi₀⟩ : D)).comp ((measurable_pi_apply t).comp
              measurable_fst)))
        · exact (measurable_pi_apply d).comp ((measurable_pi_apply t).comp measurable_fst)
        · exact Measurable.sub ((Matrix.measurable_apply (i := t) (j := d.1)).comp measurable_snd)
            measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards [haeAZ] with ω hω
      rcases (hω ⟨i₀, hi₀⟩).1 with h1 | h1 <;> rcases (hω d).1 with h2 | h2 <;>
        rcases (hω d).2 with k0 | k0 <;> simp [h1, h2, k0, Real.norm_eq_abs] <;> norm_num
    rw [hsum, Finset.sum_fn]
    rw [integral_finsetSum _ fun d _ ↦ hint_d d]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    dsimp [P, muEnv]
    rw [integral_prod_mul (f := fun aD : Fin m → D → ℝ ↦ (1 - 2 * aD t ⟨i₀, hi₀⟩) * aD t d)
      (g := fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z t d.1 - 1 / 2), hZ_int1 d, mul_zero]
  have hur_sq : ∫ ω, ((1 - 2 * u ω) * r ω) ^ 2 ∂P = (k : ℝ) / 8 := by
    have hae : (fun ω ↦ ((1 - 2 * u ω) * r ω) ^ 2) =ᵐ[P] fun ω ↦ r ω ^ 2 := by
      filter_upwards [haeAZ] with ω hω
      rcases (hω ⟨i₀, hi₀⟩).1 with h | h <;> (dsimp [u]; rw [h]; ring)
    rw [integral_congr_ae hae, hr_sq]
  exact ⟨hr_sq, hr_four, hur_mean, hur_sq⟩

/-- High-probability environment event controlling second/fourth residual moments and correlation
with column `i₀ ∈ D`. -/
noncomputable def goodEnv {m n : ℕ} (k : ℕ) (D : Finset (Fin n)) (i₀ : Fin n) :
    Set ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) :=
  {ω | (m : ℝ) * k / 16 ≤ ∑ t : Fin m, rVec D ω t ^ 2 ∧
       ∑ t : Fin m, rVec D ω t ^ 2 ≤ 3 * (m : ℝ) * k / 16 ∧
       ∑ t : Fin m, rVec D ω t ^ 4 ≤ (m : ℝ) * k ^ 2 ∧
       if h : i₀ ∈ D then
         |∑ t : Fin m, (1 - 2 * ω.1 t ⟨i₀, h⟩) * rVec D ω t| ≤ Real.sqrt ((m : ℝ) * k)
       else False}

lemma mem_goodEnv_iff {m n k : ℕ} {D : Finset (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∈ D)
    {ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ} :
    ω ∈ goodEnv (m := m) k D i₀ ↔
      (m : ℝ) * k / 16 ≤ ∑ t : Fin m, rVec D ω t ^ 2 ∧
      ∑ t : Fin m, rVec D ω t ^ 2 ≤ 3 * (m : ℝ) * k / 16 ∧
      ∑ t : Fin m, rVec D ω t ^ 4 ≤ (m : ℝ) * k ^ 2 ∧
      |∑ t : Fin m, (1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * rVec D ω t| ≤ Real.sqrt ((m : ℝ) * k) := by
  simp only [goodEnv, Set.mem_ofPred_eq, hi₀, ↓reduceDIte]

lemma measurableSet_goodEnv {m n k : ℕ} (D : Finset (Fin n)) (i₀ : Fin n) :
    MeasurableSet (goodEnv (m := m) k D i₀) := by
  have mR2 : Measurable (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
      ∑ t : Fin m, rVec D ω t ^ 2) :=
    Finset.measurable_sum Finset.univ fun t _ ↦ (measurable_rVec D t).pow_const 2
  have mR4 : Measurable (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
      ∑ t : Fin m, rVec D ω t ^ 4) :=
    Finset.measurable_sum Finset.univ fun t _ ↦ (measurable_rVec D t).pow_const 4
  have h1 : MeasurableSet {ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ |
      (m : ℝ) * k / 16 ≤ ∑ t : Fin m, rVec D ω t ^ 2} :=
    measurableSet_le measurable_const mR2
  have h2 : MeasurableSet {ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ |
      ∑ t : Fin m, rVec D ω t ^ 2 ≤ 3 * (m : ℝ) * k / 16} :=
    measurableSet_le mR2 measurable_const
  have h3 : MeasurableSet {ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ |
      ∑ t : Fin m, rVec D ω t ^ 4 ≤ (m : ℝ) * k ^ 2} :=
    measurableSet_le mR4 measurable_const
  have h4 : MeasurableSet {ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ |
      if h : i₀ ∈ D then
        |∑ t : Fin m, (1 - 2 * ω.1 t ⟨i₀, h⟩) * rVec D ω t| ≤ Real.sqrt ((m : ℝ) * k)
      else False} := by
    by_cases hi₀ : i₀ ∈ D
    · simp only [hi₀, ↓reduceDIte]
      have mW : Measurable (fun ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
          |∑ t : Fin m, (1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * rVec D ω t|) := by
        refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
        refine Measurable.mul (Measurable.sub measurable_const (Measurable.mul measurable_const ?_))
          (measurable_rVec D t)
        exact (measurable_pi_apply (⟨i₀, hi₀⟩ : D)).comp
          ((measurable_pi_apply t).comp measurable_fst)
      exact measurableSet_le mW measurable_const
    · simp [hi₀]
  exact h1.inter (h2.inter (h3.inter h4))

lemma prob_goodEnv_ge {m n k : ℕ} {D : Finset (Fin n)} (hD : D ∈ sparseSubsets n k)
    (hk1 : 1 ≤ k) (hm : 160 ≤ m) {i₀ : Fin n} (hi₀ : i₀ ∈ D) :
    (2 / 3 : ℝ) ≤ (muEnv m n D).real (goodEnv (m := m) k D i₀) := by
  let P := muEnv m n D
  let R₂ : Fin m → ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) → ℝ :=
    fun t ω ↦ rVec D ω t ^ 2
  let R₄ : Fin m → ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) → ℝ :=
    fun t ω ↦ rVec D ω t ^ 4
  let W : Fin m → ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) → ℝ :=
    fun t ω ↦ (1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * rVec D ω t
  have mR₂ : ∀ t, Measurable (R₂ t) := fun t ↦ (measurable_rVec D t).pow_const 2
  have mW : ∀ t, Measurable (W t) := fun t ↦ by
    refine Measurable.mul (Measurable.sub measurable_const (Measurable.mul measurable_const ?_))
      (measurable_rVec D t)
    exact (measurable_pi_apply (⟨i₀, hi₀⟩ : D)).comp ((measurable_pi_apply t).comp measurable_fst)
  have hrows : iIndepFun (fun t ω ↦ (ω.1 t, ω.2 t)) P := by
    refine iIndepFun_prod_pair (iIndepFun_pi fun _ ↦ aemeasurable_id) ?_
      (fun _ ↦ measurable_pi_apply _)
      (fun _ ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
    rw [zChannelNoiseMeasure_def, unitInterval_symm_half]
    exact iIndepFun_rows_matrixBernoulliMeasure halfUnitInterval
  have hR₂_ind : iIndepFun R₂ P :=
    hrows.comp (fun _ p ↦ (∑ d : D, p.1 d * (p.2 d.1 - 1 / 2)) ^ 2) fun _ ↦
      (Finset.measurable_sum Finset.univ fun d _ ↦
        ((measurable_pi_apply d).comp measurable_fst).mul
          (((measurable_pi_apply d.1).comp measurable_snd).sub measurable_const)).pow_const 2
  have hW_ind : iIndepFun W P :=
    hrows.comp (fun _ p ↦ (1 - 2 * p.1 ⟨i₀, hi₀⟩) * ∑ d : D, p.1 d * (p.2 d.1 - 1 / 2))
      fun _ ↦ (measurable_const.sub (measurable_const.mul
        ((measurable_pi_apply (⟨i₀, hi₀⟩ : D)).comp measurable_fst))).mul
          (Finset.measurable_sum Finset.univ fun d _ ↦
            ((measurable_pi_apply d).comp measurable_fst).mul
              (((measurable_pi_apply d.1).comp measurable_snd).sub measurable_const))
  have haeR : ∀ t, ∀ᵐ ω ∂P, |rVec D ω t| ≤ k := fun t ↦
    (muEnv_ae_rVec_abs_le hD).mono fun ω hω ↦ hω t
  have hR₂_Lp2 : ∀ t, MemLp (R₂ t) 2 P := fun t ↦
    MemLp.of_bound (mR₂ t).aestronglyMeasurable ((k : ℝ) ^ 2) <| by
      filter_upwards [haeR t] with ω hω
      dsimp only [R₂]; rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hR₄_int : ∀ t, Integrable (R₄ t) P := fun t ↦
    Integrable.of_bound ((measurable_rVec D t).pow_const 4).aestronglyMeasurable ((k : ℝ) ^ 4) <| by
      filter_upwards [haeR t] with ω hω
      simp only [R₄, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 4
  have hW_Lp2 : ∀ t, MemLp (W t) 2 P := fun t ↦
    MemLp.of_bound (mW t).aestronglyMeasurable (k : ℝ) <| by
      filter_upwards [(measurePreserving_fst
          (ν := zChannelNoiseMeasure m n halfUnitInterval)).quasiMeasurePreserving.ae
          (ae_muMatD_zero_one D), haeR t] with ω hA hω
      dsimp only [W]; rw [Real.norm_eq_abs, abs_mul]
      have h1 : |1 - 2 * ω.1 t ⟨i₀, hi₀⟩| = 1 := by
        rcases hA t ⟨i₀, hi₀⟩ with h | h <;> (rw [h]; norm_num)
      rw [h1, one_mul]; exact hω
  have hmoms : ∀ t, ∫ ω, R₂ t ω ∂P = (k : ℝ) / 8 ∧ ∫ ω, R₄ t ω ∂P ≤ 5 * (k : ℝ) ^ 2 / 64 ∧
      ∫ ω, W t ω ∂P = 0 ∧ ∫ ω, W t ω ^ 2 ∂P = (k : ℝ) / 8 :=
    fun t ↦ muEnv_row_moments hD hk1 i₀ hi₀ t
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hSR2_mean : ∫ ω, (∑ t : Fin m, R₂ t ω) ∂P = (m : ℝ) * k / 8 := by
    rw [integral_finsetSum _ fun t _ ↦ (hR₂_Lp2 t).integrable one_le_two]
    simp_rw [fun t ↦ (hmoms t).1]; simp; ring
  have hSR2_var : Var[fun ω ↦ ∑ t : Fin m, R₂ t ω; P] ≤ 5 * (m : ℝ) * k ^ 2 / 64 := by
    rw [show (fun ω ↦ ∑ t : Fin m, R₂ t ω) = ∑ t : Fin m, R₂ t from by ext ω; simp,
      IndepFun.variance_sum (fun t _ ↦ hR₂_Lp2 t) (fun _ _ _ _ hne ↦ hR₂_ind.indepFun hne)]
    calc ∑ t : Fin m, Var[R₂ t; P]
        ≤ ∑ t : Fin m, ∫ ω, R₂ t ω ^ 2 ∂P := Finset.sum_le_sum fun t _ ↦ by
            rw [variance_eq_sub (hR₂_Lp2 t)]; simp only [Pi.pow_apply]
            linarith [sq_nonneg (∫ ω, R₂ t ω ∂P)]
      _ = ∑ t : Fin m, ∫ ω, R₄ t ω ∂P :=
          Finset.sum_congr rfl fun t _ ↦ integral_congr_ae <| ae_of_all _ fun ω ↦ by
            dsimp [R₂, R₄]; ring
      _ ≤ ∑ _t : Fin m, (5 * (k : ℝ) ^ 2 / 64) :=
          Finset.sum_le_sum fun t _ ↦ (hmoms t).2.1
      _ = 5 * (m : ℝ) * k ^ 2 / 64 := by simp; ring
  let E1 : Set ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) :=
    {ω | (m : ℝ) * k / 16 ≤ |∑ t : Fin m, R₂ t ω - (m : ℝ) * k / 8|}
  have hE1_meas : MeasurableSet E1 :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((Finset.measurable_sum Finset.univ fun t _ ↦ mR₂ t).sub measurable_const))
  have hE1_prob : P.real E1 ≤ 1 / 8 := by
    have hch := ProbabilityTheory.meas_ge_le_variance_div_sq
      (memLp_finsetSum Finset.univ fun t _ ↦ hR₂_Lp2 t) (by positivity : 0 < (m : ℝ) * k / 16)
    have hch' : P.real E1 ≤ Var[fun ω ↦ ∑ t : Fin m, R₂ t ω; P] / ((m : ℝ) * k / 16) ^ 2 := by
      have he1 : P E1 ≤ ENNReal.ofReal
          (Var[fun ω ↦ ∑ t : Fin m, R₂ t ω; P] / ((m : ℝ) * k / 16) ^ 2) := by
        simpa only [E1, hSR2_mean] using hch
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) he1
    have hvar_div : Var[fun ω ↦ ∑ t : Fin m, R₂ t ω; P] / ((m : ℝ) * k / 16) ^ 2 ≤
        20 / (m : ℝ) := by
      calc Var[fun ω ↦ ∑ t : Fin m, R₂ t ω; P] / ((m : ℝ) * k / 16) ^ 2
          ≤ (5 * (m : ℝ) * k ^ 2 / 64) / ((m : ℝ) * k / 16) ^ 2 :=
            div_le_div_of_nonneg_right hSR2_var (sq_nonneg _)
        _ = 20 / (m : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']; ring
    have hmR : (160 : ℝ) ≤ m := by exact_mod_cast hm
    have h20 : 20 / (m : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    exact hch'.trans (hvar_div.trans h20)
  let E2 : Set ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) :=
    {ω | (m : ℝ) * k ^ 2 ≤ ∑ t : Fin m, R₄ t ω}
  have hE2_prob : P.real E2 ≤ 5 / 64 := by
    have hm4 := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω ↦ ∑ t : Fin m, R₄ t ω)
      (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun t _ ↦ by dsimp [R₄]; positivity)
      (integrable_finsetSum _ fun t _ ↦ hR₄_int t) ((m : ℝ) * k ^ 2)
    have hint4 : ∫ ω, ∑ t : Fin m, R₄ t ω ∂P ≤ 5 * (m : ℝ) * k ^ 2 / 64 := by
      rw [integral_finsetSum _ fun t _ ↦ hR₄_int t]
      calc ∑ t : Fin m, ∫ ω, R₄ t ω ∂P
          ≤ ∑ _t : Fin m, (5 * (k : ℝ) ^ 2 / 64) :=
            Finset.sum_le_sum fun t _ ↦ (hmoms t).2.1
        _ = 5 * (m : ℝ) * k ^ 2 / 64 := by simp; ring
    have hm_k2 : 0 < (m : ℝ) * k ^ 2 := by positivity
    have hmul : (m : ℝ) * k ^ 2 * P.real E2 ≤ (m : ℝ) * k ^ 2 * (5 / 64 : ℝ) := by
      linarith [hm4.trans hint4]
    exact le_of_mul_le_mul_left hmul hm_k2
  have hSW_mean : ∫ ω, (∑ t : Fin m, W t ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun t _ ↦ (hW_Lp2 t).integrable one_le_two]
    simp_rw [fun t ↦ (hmoms t).2.2.1]; simp
  have hSW_var : Var[fun ω ↦ ∑ t : Fin m, W t ω; P] = (m : ℝ) * k / 8 := by
    rw [show (fun ω ↦ ∑ t : Fin m, W t ω) = ∑ t : Fin m, W t from by ext ω; simp,
      IndepFun.variance_sum (fun t _ ↦ hW_Lp2 t) (fun _ _ _ _ hne ↦ hW_ind.indepFun hne)]
    simp_rw [fun t ↦ variance_of_integral_eq_zero (mW t).aemeasurable (hmoms t).2.2.1,
      fun t ↦ (hmoms t).2.2.2]
    simp; ring
  let E3 : Set ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) :=
    {ω | Real.sqrt ((m : ℝ) * k) ≤ |∑ t : Fin m, W t ω|}
  have hE3_prob : P.real E3 ≤ 1 / 8 := by
    have hch := ProbabilityTheory.meas_ge_le_variance_div_sq
      (memLp_finsetSum Finset.univ fun t _ ↦ hW_Lp2 t)
      (Real.sqrt_pos.mpr (by positivity : 0 < (m : ℝ) * k))
    have hch' : P.real E3 ≤
        Var[fun ω ↦ ∑ t : Fin m, W t ω; P] / (Real.sqrt ((m : ℝ) * k)) ^ 2 := by
      have he3 : P E3 ≤ ENNReal.ofReal
          (Var[fun ω ↦ ∑ t : Fin m, W t ω; P] / (Real.sqrt ((m : ℝ) * k)) ^ 2) := by
        simpa only [E3, hSW_mean, sub_zero] using hch
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) he3
    rw [hSW_var, Real.sq_sqrt (by positivity)] at hch'
    exact hch'.trans_eq (by field_simp [hm_pos.ne', hk_pos.ne'])
  have hsub : (goodEnv (m := m) k D i₀)ᶜ ⊆ E1 ∪ E2 ∪ E3 := fun ω hω ↦ by
    by_contra hmem
    simp only [Set.mem_union, not_or] at hmem
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmem
    simp only [Set.mem_compl_iff, goodEnv, Set.mem_ofPred_eq, hi₀, ↓reduceDIte,
      not_and, not_le] at hω
    have h1' : |∑ t : Fin m, R₂ t ω - (m : ℝ) * k / 8| < (m : ℝ) * k / 16 := not_le.mp h1
    have h2' : ∑ t : Fin m, R₄ t ω < (m : ℝ) * k ^ 2 := not_le.mp h2
    have h3' : |∑ t : Fin m, W t ω| < Real.sqrt ((m : ℝ) * k) := not_le.mp h3
    obtain ⟨hlb, hub⟩ := abs_lt.mp h1'
    have hg1 : (m : ℝ) * k / 16 ≤ ∑ t : Fin m, R₂ t ω := by linarith
    have hg2 : ∑ t : Fin m, R₂ t ω ≤ 3 * (m : ℝ) * k / 16 := by linarith
    exact absurd h3'.le (not_le.mpr (hω hg1 hg2 h2'.le))
  have hcomp_le : P.real (goodEnv (m := m) k D i₀)ᶜ ≤ 1 / 3 := by
    calc P.real (goodEnv (m := m) k D i₀)ᶜ
        ≤ P.real (E1 ∪ E2 ∪ E3) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ P.real (E1 ∪ E2) + P.real E3 := measureReal_union_le _ _
      _ ≤ P.real E1 + P.real E2 + P.real E3 :=
          add_le_add (measureReal_union_le E1 E2) le_rfl
      _ ≤ 1 / 8 + 5 / 64 + 1 / 8 := by linarith [hE1_prob, hE2_prob, hE3_prob]
      _ ≤ 1 / 3 := by norm_num
  have hcompl := probReal_compl_eq_one_sub (μ := P) (measurableSet_goodEnv (m := m) (k := k) D i₀)
  linarith

end ZChannelLSE

end Papers.arxiv_2601_11797
