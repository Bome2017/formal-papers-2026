module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00552.StateFrequency

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bilinear Output and Quadratic Throughput Gain Bounds

This module formalizes Sections 4 and 5 of Birgit Hillebrecht,
*"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for quadratic output systems"* (`arXiv:2607.00552v2`),
proved under standard Lean axioms:

* **Section 4 (`Hil26.tex:321-371`)**: $L_2$-regularity of bilinear outputs `bilinOutput_memTimeL2`,
  **Theorem 3** (`thm:onlyR`, `Hil26.tex:332-338`) in squared (`timeL2NormSq_bilinOutput_le`) and
  unsquared (`timeL2Norm_bilinOutput_le`) form, and **Remark 5** (`Hil26.tex:369-371`) identifying
  the single-output ($p = 1$) gain bound with the $\mathcal{H}_2$ norm `ltiH2Norm`
  (`timeL2Norm_bilinOutput_le_ltiH2Norm_of_unique`).
* **Section 5 (`sec:throughput`, `Hil26.tex:373-420`)**: pure quadratic throughput regularity
  `thruOutput_memTimeL2`, the $L_4$ and $L_2 \cap L_\infty$ gain bounds
  (`timeL2NormSq_thruOutput_le_integral_pow_four`, `timeL2Norm_thruOutput_le_timeL4Norm_sq`,
  `timeL2Norm_thruOutput_le`), the counterexample showing
  $u \in L_2 \not\Rightarrow y_{\mathcal{P}} \in L_2$ (`exists_memTimeL2_not_memTimeL2_thruOutput`),
  and the combined bilinear-plus-throughput $\mathcal{H}_\infty$ gain bound
  (`bilinThruOutput_memTimeL2`, `timeL2Norm_bilinThruOutput_le`).
-/

public section

open MeasureTheory Matrix
open scoped Matrix

namespace Papers.arxiv_2607_00552

/-! ### Private Analytical Helpers -/

private lemma pred_sum_finset {α ι E : Type*} [AddCommMonoid E] {P : (α → E) → Prop}
    (h0 : P (fun _ ↦ 0)) (hadd : ∀ {f g}, P f → P g → P (fun x ↦ f x + g x))
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, P (f i)) :
    P (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact hadd (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : α ↦ ∑ i ∈ s, f i x) :=
  pred_sum_finset (P := Continuous) continuous_const Continuous.add s hf

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  pred_sum_finset (P := fun g ↦ Integrable g μ) (integrable_zero α E μ) Integrable.add s hf

private lemma aestronglyMeasurable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  pred_sum_finset (P := fun g ↦ AEStronglyMeasurable g μ)
    aestronglyMeasurable_const AEStronglyMeasurable.add s hf

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma aestronglyMeasurable_pi_fin {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Finite ι] [NormedField 𝕜] {f : α → ι → 𝕜}
    (hf : ∀ i : ι, AEStronglyMeasurable (fun x ↦ f x i) μ) : AEStronglyMeasurable f μ := by
  classical
  have := Fintype.ofFinite ι
  rw [show f = fun x ↦ ∑ i : ι, Pi.single (M := fun _ : ι ↦ 𝕜) i (f x i) from
    funext fun x ↦ funext fun j ↦ by simp [Pi.single_apply]]
  refine aestronglyMeasurable_sum_finset Finset.univ fun i _ ↦ ?_
  have hcont : Continuous (Pi.single (M := fun _ : ι ↦ 𝕜) i) :=
    continuous_pi fun j ↦ by
      by_cases hij : j = i
      · subst hij
        simpa [Pi.single_apply] using continuous_id'
      · simpa [Pi.single_apply, hij] using continuous_const
  exact hcont.comp_aestronglyMeasurable (hf i)

private lemma continuous_vecNormSq {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    Continuous (vecNormSq : (ι → 𝕜) → ℝ) := by
  rw [show (vecNormSq : (ι → 𝕜) → ℝ) = fun v ↦ ∑ i : ι, ‖v i‖ ^ 2 from funext vecNormSq_def]
  exact continuous_sum_finset Finset.univ fun i _ ↦ (continuous_apply i).norm.pow 2

private lemma continuous_vecNorm {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    Continuous (vecNorm : (ι → 𝕜) → ℝ) := by
  rw [show (vecNorm : (ι → 𝕜) → ℝ) = fun v ↦ Real.sqrt (vecNormSq v) from funext vecNorm_def]
  exact Real.continuous_sqrt.comp continuous_vecNormSq

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {φ ψ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 ≤ φ t) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hφm : AEStronglyMeasurable φ μ) (hψm : AEStronglyMeasurable ψ μ)
    (hφ2 : Integrable (fun t ↦ φ t ^ 2) μ) (hψ2 : Integrable (fun t ↦ ψ t ^ 2) μ) :
    ∫ t, φ t * ψ t ∂μ ≤ Real.sqrt (∫ t, φ t ^ 2 ∂μ) * Real.sqrt (∫ t, ψ t ^ 2 ∂μ) := by
  have hφp : MemLp φ (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq_norm hφm]
    exact hφ2.congr (.of_forall fun t ↦ by dsimp only; rw [Real.norm_of_nonneg (hφ0 t)])
  have hψp : MemLp ψ (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq_norm hψm]
    exact hψ2.congr (.of_forall fun t ↦ by dsimp only; rw [Real.norm_of_nonneg (hψ0 t)])
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using
    integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ))
      Real.HolderConjugate.two_two (.of_forall hφ0) (.of_forall hψ0) hφp hψp

private lemma vecNorm_integral_le {n : Type*} [Fintype n] {μ : Measure ℝ}
    {g : ℝ → n → ℝ} (hg : Integrable g μ) :
    vecNorm (∫ τ, g τ ∂μ) ≤ ∫ τ, vecNorm (g τ) ∂μ := by
  set w := ∫ τ, g τ ∂μ
  have hcoord : ∀ i : n, w i = ∫ τ, g τ i ∂μ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).integral_comp_comm hg).symm
  have hint_c : ∀ i : n, Integrable (fun τ ↦ w i * g τ i) μ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).integrable_comp hg).const_mul _
  have hint_v : Integrable (fun τ ↦ vecNorm (g τ)) μ := by
    refine (hg.norm.const_mul (Real.sqrt (Fintype.card n : ℝ))).mono'
      ((continuous_vecNorm (ι := n) (𝕜 := ℝ)).comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (.of_forall fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (vecNorm_nonneg _), vecNorm_def,
      ← Real.sqrt_sq (norm_nonneg (g τ)), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt; rw [vecNormSq_def]
    calc ∑ i : n, ‖g τ i‖ ^ 2
        ≤ ∑ _i : n, ‖g τ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (g τ) i) 2
      _ = (Fintype.card n : ℝ) * ‖g τ‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsq : vecNormSq w ≤ vecNorm w * ∫ τ, vecNorm (g τ) ∂μ :=
    calc vecNormSq w
        = ∑ i : n, ∫ τ, w i * g τ i ∂μ := by
            rw [vecNormSq_def]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs, sq, hcoord i, integral_const_mul]
      _ = ∫ τ, ∑ i : n, w i * g τ i ∂μ := (integral_sum_finset Finset.univ fun i _ ↦ hint_c i).symm
      _ ≤ ∫ τ, vecNorm w * vecNorm (g τ) ∂μ :=
          integral_mono (integrable_sum_finset Finset.univ fun i _ ↦ hint_c i)
            (hint_v.const_mul (vecNorm w)) fun τ ↦
            (le_abs_self _).trans (by
              simpa [dotProduct] using norm_dotProduct_le_vecNorm_mul_vecNorm w (g τ))
      _ = vecNorm w * ∫ τ, vecNorm (g τ) ∂μ := integral_const_mul _ _
  rw [← sq_vecNorm] at hsq
  by_cases hw : vecNorm w = 0
  · rw [hw]; exact integral_nonneg fun _ ↦ vecNorm_nonneg _
  · have hwpos : 0 < vecNorm w := lt_of_le_of_ne (vecNorm_nonneg w) (Ne.symm hw)
    nlinarith

private lemma measurePreserving_sub_left_real (t : ℝ) :
    MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume := by
  rw [show (fun τ : ℝ ↦ t - τ) = (fun x : ℝ ↦ t + x) ∘ (fun τ : ℝ ↦ -τ) from
    funext fun τ ↦ sub_eq_add_neg t τ]
  exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)

private lemma integrable_vecNormSq_of_memTimeL2 {d : Type*} [Fintype d]
    {u : ℝ → d → ℝ} (hu : MemTimeL2 u) : Integrable (fun t : ℝ ↦ vecNormSq (u t)) volume := by
  have hint := hu.integrableOn
  rw [← integrable_indicator_iff measurableSet_Ici] at hint
  refine hint.congr (.of_forall fun t ↦ ?_)
  by_cases ht : 0 ≤ t
  · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
  · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht),
      hu.causal t (lt_of_not_ge ht)]

private lemma continuous_frobNormSq_exp_smul_mul {n m q : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype q] (A : Matrix n n ℝ) (C : Matrix q n ℝ) (B : Matrix n m ℝ) :
    Continuous (fun τ : ℝ ↦ frobNormSq (C * NormedSpace.exp (τ • A) * B)) := by
  rw [show (fun τ : ℝ ↦ frobNormSq (C * NormedSpace.exp (τ • A) * B)) =
      fun τ ↦ ∑ i : q, ∑ j : m, ‖(C * NormedSpace.exp (τ • A) * B) i j‖ ^ 2 from
      funext fun _ ↦ frobNormSq_def _]
  exact continuous_sum_finset Finset.univ fun i _ ↦ continuous_sum_finset Finset.univ fun j _ ↦
    (continuous_exp_smul_mul_entry A C B i j).norm.pow 2

private lemma integrableOn_frobNormSq_exp_smul_mul {n m q : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype q] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix q n ℝ) (B : Matrix n m ℝ) :
    IntegrableOn (fun τ : ℝ ↦ frobNormSq (C * NormedSpace.exp (τ • A) * B))
      (Set.Ici 0) volume := by
  obtain ⟨K, α, _, hα, hF⟩ := exists_exp_decay_frobNorm_mul hA C B
  refine Integrable.mono'
    ((integrableOn_exp_neg_mul_Ici (show 0 < 2 * α by positivity)).const_mul (K ^ 2))
    (continuous_frobNormSq_exp_smul_mul A C B).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [Real.norm_of_nonneg (frobNormSq_nonneg _), ← sq_frobNorm]
  calc frobNorm (C * NormedSpace.exp (τ • A) * B) ^ 2
      ≤ (K * Real.exp (-α * τ)) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) (hF τ hτ) 2
    _ = K ^ 2 * Real.exp (-(2 * α) * τ) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

private lemma integrable_mulVec_exp_smul_mul_Ioc {n m q : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype q] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix q n ℝ) (B : Matrix n m ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ))
      (Set.Ioc 0 t) volume := by
  obtain ⟨K, α, hK, _, hF⟩ := exists_exp_decay_frobNorm_mul hA C B
  have hmeas_u : AEStronglyMeasurable (fun τ : ℝ ↦ u (t - τ)) volume :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_sub_left_real t).quasiMeasurePreserving
  have hmeas_g : AEStronglyMeasurable
      (fun τ : ℝ ↦ (C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ))
      (volume.restrict (Set.Ioc 0 t)) := by
    refine (aestronglyMeasurable_pi_fin fun i ↦ ?_).restrict
    simp only [Matrix.mulVec, dotProduct]
    exact aestronglyMeasurable_sum_finset Finset.univ fun j _ ↦
      (continuous_exp_smul_mul_entry A C B i j).aestronglyMeasurable.mul
        ((continuous_apply j).comp_aestronglyMeasurable hmeas_u)
  have hdom : IntegrableOn (fun τ : ℝ ↦ K * (1 + vecNormSq (u (t - τ)))) (Set.Ioc 0 t) volume :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).add
      ((integrable_vecNormSq_of_memTimeL2 hu).comp_sub_left t).integrableOn).const_mul K
  refine hdom.mono' hmeas_g ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hnorm_le : ‖(C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)‖ ≤
      vecNorm ((C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) := by
    rw [pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)]
    intro i; rw [vecNorm_def, ← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt; rw [vecNormSq_def]
    exact Finset.single_le_sum
      (f := fun k ↦ ‖((C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hKbound : frobNorm (C * NormedSpace.exp (τ • A) * B) ≤ K := by
    have h1 := hF τ hτ.1.le
    have hexp : Real.exp (-α * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
    nlinarith
  have hvec : vecNorm (u (t - τ)) ≤ 1 + vecNormSq (u (t - τ)) := by
    nlinarith [sq_nonneg (vecNorm (u (t - τ)) - 1), sq_vecNorm (u (t - τ)),
      vecNorm_nonneg (u (t - τ))]
  exact hnorm_le.trans ((vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _).trans
    (mul_le_mul hKbound hvec (vecNorm_nonneg _) hK.le))

private lemma vecNormSq_mulVec_causalState_le {n m q : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype q] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix q n ℝ) (B : Matrix n m ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u)
    {t : ℝ} (ht : 0 ≤ t) :
    vecNormSq (C *ᵥ causalState A B u t) ≤
      ((2 * Real.pi)⁻¹ * freqLFNormSq (fun s ↦ C.map Complex.ofReal * stateTransferMat A B s)) *
        timeL2NormSq u := by
  have hpull : C *ᵥ causalState A B u t =
      ∫ τ in Set.Ioc (0 : ℝ) t, (C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ) := by
    have hg1 : IntegrableOn (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ))
        (Set.Ioc 0 t) volume := by
      simpa [Matrix.one_mul] using integrable_mulVec_exp_smul_mul_Ioc hA (1 : Matrix n n ℝ) B hu t
    let L : (n → ℝ) →L[ℝ] (q → ℝ) := ⟨Matrix.mulVecLin C, continuous_pi fun i ↦
      continuous_sum_finset Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)⟩
    rw [causalState_of_nonneg A B u ht, intervalIntegral.integral_of_le ht]
    change L (∫ τ in Set.Ioc (0 : ℝ) t, (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) = _
    rw [← L.integral_comp_comm hg1]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only; change C *ᵥ ((NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← sq_vecNorm, hpull]
  have hg := integrable_mulVec_exp_smul_mul_Ioc hA C B hu t
  have hcfrob : Continuous (fun τ : ℝ ↦ frobNorm (C * NormedSpace.exp (τ • A) * B)) := by
    rw [show (fun τ : ℝ ↦ frobNorm (C * NormedSpace.exp (τ • A) * B)) =
        fun τ ↦ Real.sqrt (frobNormSq (C * NormedSpace.exp (τ • A) * B)) from
        funext fun _ ↦ frobNorm_def _]
    exact Real.continuous_sqrt.comp (continuous_frobNormSq_exp_smul_mul A C B)
  have hmeas_u : AEStronglyMeasurable (fun τ : ℝ ↦ vecNorm (u (t - τ)))
      (volume.restrict (Set.Ioc 0 t)) :=
    ((continuous_vecNorm (ι := m) (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_left_real t).quasiMeasurePreserving)).restrict
  have hsub : Set.Ioc 0 t ⊆ Set.Ici (0 : ℝ) := fun _ h ↦ h.1.le
  have hf2 : Integrable (fun τ : ℝ ↦ frobNorm (C * NormedSpace.exp (τ • A) * B) ^ 2)
      (volume.restrict (Set.Ioc 0 t)) := by
    simpa only [sq_frobNorm] using
      (show Integrable _ _ from (integrableOn_frobNormSq_exp_smul_mul hA C B).mono_set hsub)
  have hu2 : Integrable (fun τ : ℝ ↦ vecNorm (u (t - τ)) ^ 2)
      (volume.restrict (Set.Ioc 0 t)) := by
    simpa only [sq_vecNorm] using (show Integrable _ _ from
      ((integrable_vecNormSq_of_memTimeL2 hu).comp_sub_left t).integrableOn)
  have hprod : Integrable (fun τ : ℝ ↦ frobNorm (C * NormedSpace.exp (τ • A) * B) *
      vecNorm (u (t - τ))) (volume.restrict (Set.Ioc 0 t)) := by
    refine ((hf2.add hu2).div_const 2).mono' (hcfrob.aestronglyMeasurable.mul hmeas_u)
      (.of_forall fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (frobNorm_nonneg _) (vecNorm_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (frobNorm (C * NormedSpace.exp (τ • A) * B) - vecNorm (u (t - τ)))]
  have hint_vg : Integrable (fun τ : ℝ ↦
      vecNorm ((C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)))
      (volume.restrict (Set.Ioc 0 t)) :=
    hprod.mono' ((continuous_vecNorm (ι := q) (𝕜 := ℝ)).comp_aestronglyMeasurable
      hg.aestronglyMeasurable) (.of_forall fun τ ↦ by
        rw [Real.norm_of_nonneg (vecNorm_nonneg _)]
        exact vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _)
  have hKmono : ∫ τ in Set.Ioc 0 t, frobNormSq (C * NormedSpace.exp (τ • A) * B) ≤
      ∫ τ in Set.Ici (0 : ℝ), frobNormSq (C * NormedSpace.exp (τ • A) * B) :=
    setIntegral_mono_set (integrableOn_frobNormSq_exp_smul_mul hA C B)
      (.of_forall fun _ ↦ frobNormSq_nonneg _) (.of_forall hsub)
  have humono : ∫ τ in Set.Ioc 0 t, vecNormSq (u (t - τ)) ≤ timeL2NormSq u := by
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left (fun s ↦ vecNormSq (u s)) t, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht, timeL2NormSq_def]
    exact setIntegral_mono_set hu.integrableOn (.of_forall fun _ ↦ vecNormSq_nonneg _)
      (.of_forall hsub)
  have hvec_le :
      vecNorm (∫ τ in Set.Ioc (0 : ℝ) t, (C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) ≤
        Real.sqrt (∫ τ in Set.Ici (0 : ℝ), frobNormSq (C * NormedSpace.exp (τ • A) * B)) *
          Real.sqrt (timeL2NormSq u) :=
    calc vecNorm (∫ τ in Set.Ioc (0 : ℝ) t, (C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ))
        ≤ ∫ τ in Set.Ioc 0 t,
            frobNorm (C * NormedSpace.exp (τ • A) * B) * vecNorm (u (t - τ)) :=
          (vecNorm_integral_le hg).trans
            (integral_mono hint_vg hprod fun τ ↦ vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _)
      _ ≤ Real.sqrt (∫ τ in Set.Ioc 0 t, frobNormSq (C * NormedSpace.exp (τ • A) * B)) *
            Real.sqrt (∫ τ in Set.Ioc 0 t, vecNormSq (u (t - τ))) := by
          simpa only [sq_frobNorm, sq_vecNorm] using integral_mul_le_sqrt_mul_sqrt
            (fun _ ↦ frobNorm_nonneg _) (fun _ ↦ vecNorm_nonneg _)
            hcfrob.aestronglyMeasurable hmeas_u hf2 hu2
      _ ≤ Real.sqrt (∫ τ in Set.Ici (0 : ℝ), frobNormSq (C * NormedSpace.exp (τ • A) * B)) *
            Real.sqrt (timeL2NormSq u) :=
          mul_le_mul (Real.sqrt_le_sqrt hKmono) (Real.sqrt_le_sqrt humono)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc vecNorm (∫ τ in Set.Ioc (0 : ℝ) t, (C * NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) ^ 2
      ≤ (Real.sqrt (∫ τ in Set.Ici (0 : ℝ), frobNormSq (C * NormedSpace.exp (τ • A) * B)) *
          Real.sqrt (timeL2NormSq u)) ^ 2 := pow_le_pow_left₀ (vecNorm_nonneg _) hvec_le 2
    _ = ((2 * Real.pi)⁻¹ *
          freqLFNormSq (fun s ↦ C.map Complex.ofReal * stateTransferMat A B s)) *
          timeL2NormSq u := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ frobNormSq_nonneg _),
          Real.sq_sqrt (timeL2NormSq_nonneg u), parseval_exp_smul_mul hA C B]

/-! ### Section 4: Bilinear Outputs (`Hil26.tex:321-371`) -/

/-- Square-integrability (`MemTimeL2`) of the bilinear output `bilinOutput A B Rvec u` for Hurwitz
$A$ and $u \in L_2([0, \infty), \mathbb{R}^m)$ (`\eqref{eq:onlyR}`, `Hil26.tex:321-338`). -/
theorem bilinOutput_memTimeL2 {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    MemTimeL2 (bilinOutput A B Rvec u) := by
  have hxL2 := causalState_memTimeL2 hA B hu
  have hxInf := causalState_memTimeLinf hA B hu
  have hcont : Continuous (fun xv : (n → ℝ) × (m → ℝ) ↦ Rvec *ᵥ vecKronecker xv.1 xv.2) := by
    rw [show (fun xv : (n → ℝ) × (m → ℝ) ↦ Rvec *ᵥ vecKronecker xv.1 xv.2) =
        fun xv i ↦ ∑ jk : n × m, Rvec i jk * (xv.1 jk.1 * xv.2 jk.2) from
      funext fun xv ↦ funext fun i ↦ by simp [Matrix.mulVec, dotProduct, vecKronecker_apply]]
    exact continuous_pi fun i ↦ continuous_sum_finset Finset.univ fun jk _ ↦
      continuous_const.mul
        (((continuous_apply jk.1).comp continuous_fst).mul
          ((continuous_apply jk.2).comp continuous_snd))
  have hmeas : AEStronglyMeasurable (bilinOutput A B Rvec u) volume := by
    rw [show bilinOutput A B Rvec u =
        (fun xv : (n → ℝ) × (m → ℝ) ↦ Rvec *ᵥ vecKronecker xv.1 xv.2) ∘
          (fun t ↦ (causalState A B u t, u t)) from
      funext fun t ↦ bilinOutput_def A B Rvec u t]
    exact hcont.comp_aestronglyMeasurable (hxL2.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  rw [memTimeL2_iff]
  refine ⟨fun t ht ↦ ?_, hmeas, ?_⟩
  · rw [bilinOutput_def, hu.causal t ht]
    have h0 : vecKronecker (causalState A B u t) (0 : m → ℝ) = 0 := by ext jk; simp
    rw [h0, Matrix.mulVec_zero]
  · refine (hu.integrableOn.const_mul
        (frobNormSq Rvec * timeLinfNorm (causalState A B u) ^ 2)).mono'
      ((continuous_vecNormSq (ι := p) (𝕜 := ℝ)).comp_aestronglyMeasurable hmeas.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _), bilinOutput_def]
    have hxt : vecNormSq (causalState A B u t) ≤ timeLinfNorm (causalState A B u) ^ 2 := by
      rw [← sq_vecNorm]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) (hxInf.vecNorm_le_timeLinfNorm ht) 2
    calc vecNormSq (Rvec *ᵥ vecKronecker (causalState A B u t) (u t))
        ≤ frobNormSq Rvec * (vecNormSq (causalState A B u t) * vecNormSq (u t)) := by
          rw [← vecNormSq_vecKronecker]
          exact vecNormSq_mulVec_le_frobNormSq_mul_vecNormSq _ _
      _ ≤ (frobNormSq Rvec * timeLinfNorm (causalState A B u) ^ 2) * vecNormSq (u t) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxt (vecNormSq_nonneg _)) (frobNormSq_nonneg _)

/-- **Theorem 3 (`thm:onlyR`, `Hil26.tex:332-338`, squared form): Bilinear output $L_2$-$L_2$ gain
bound**: for Hurwitz $A$ and any $u \in L_2([0, \infty), \mathbb{R}^m)$, the bilinear output
$y_{\mathcal{R}}$ satisfies
$$\|y_{\mathcal{R}}\|_{L_2}^2 \le
  \left(\frac{1}{2\pi} \sum_{i=1}^p \|R_i (s I - A)^{-1} B\|_{L_F}^2\right) \|u\|_{L_2}^4.$$ -/
theorem timeL2NormSq_bilinOutput_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2NormSq (bilinOutput A B Rvec u) ≤
      ((2 * Real.pi)⁻¹ * ∑ i : p,
        freqLFNormSq (fun s ↦ (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) *
        timeL2Norm u ^ 4 := by
  set C : ℝ := (2 * Real.pi)⁻¹ * ∑ i : p,
    freqLFNormSq (fun s ↦ (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)
  have hy := bilinOutput_memTimeL2 hA B Rvec hu
  have hpt : ∀ t ∈ Set.Ici (0 : ℝ),
      vecNormSq (bilinOutput A B Rvec u t) ≤ (C * timeL2NormSq u) * vecNormSq (u t) := by
    intro t ht
    have hsum : ∑ i : p, vecNormSq (vtf (Rvec i) *ᵥ causalState A B u t) ≤
        C * timeL2NormSq u :=
      calc ∑ i : p, vecNormSq (vtf (Rvec i) *ᵥ causalState A B u t)
          ≤ ∑ i : p, ((2 * Real.pi)⁻¹ *
              freqLFNormSq (fun s ↦ (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) *
              timeL2NormSq u :=
            Finset.sum_le_sum fun i _ ↦ vecNormSq_mulVec_causalState_le hA (vtf (Rvec i)) B hu ht
        _ = C * timeL2NormSq u := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc vecNormSq (bilinOutput A B Rvec u t)
        = ∑ i : p, ‖u t ⬝ᵥ (vtf (Rvec i) *ᵥ causalState A B u t)‖ ^ 2 := by
          rw [vecNormSq_def]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [bilinOutput_apply_eq_dotProduct]
      _ ≤ ∑ i : p, vecNormSq (u t) * vecNormSq (vtf (Rvec i) *ᵥ causalState A B u t) :=
          Finset.sum_le_sum fun i _ ↦ sq_norm_dotProduct_le_vecNormSq_mul_vecNormSq _ _
      _ = (∑ i : p, vecNormSq (vtf (Rvec i) *ᵥ causalState A B u t)) * vecNormSq (u t) := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ (C * timeL2NormSq u) * vecNormSq (u t) :=
          mul_le_mul_of_nonneg_right hsum (vecNormSq_nonneg _)
  calc timeL2NormSq (bilinOutput A B Rvec u)
      = ∫ t in Set.Ici (0 : ℝ), vecNormSq (bilinOutput A B Rvec u t) := timeL2NormSq_def _
    _ ≤ ∫ t in Set.Ici (0 : ℝ), (C * timeL2NormSq u) * vecNormSq (u t) :=
        integral_mono_ae hy.integrableOn (hu.integrableOn.const_mul _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; exact hpt t ht)
    _ = (C * timeL2NormSq u) * timeL2NormSq u := by rw [integral_const_mul, ← timeL2NormSq_def]
    _ = C * timeL2Norm u ^ 4 := by rw [pow_four_timeL2Norm]; ring

/-- **Theorem 3 (`thm:onlyR`, `Hil26.tex:332-338`, unsquared form): Bilinear output $L_2$-$L_2$ gain
bound**: for Hurwitz $A$ and any $u \in L_2([0, \infty), \mathbb{R}^m)$,
$$\|y_{\mathcal{R}}\|_{L_2} \le
  \frac{1}{\sqrt{2\pi}} \sqrt{\sum_{i=1}^p \|R_i (s I - A)^{-1} B\|_{L_F}^2} \cdot
  \|u\|_{L_2}^2.$$ -/
theorem timeL2Norm_bilinOutput_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (bilinOutput A B Rvec u) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt (∑ i : p,
          freqLFNormSq (fun s ↦ (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) *
        timeL2Norm u ^ 2 := by
  have h2pi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hsum : 0 ≤ ∑ i : p,
      freqLFNormSq (fun s ↦ (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s) :=
    Finset.sum_nonneg fun _ _ ↦ freqLFNormSq_nonneg _
  rw [timeL2Norm_def]
  calc Real.sqrt (timeL2NormSq (bilinOutput A B Rvec u))
      ≤ Real.sqrt (((2 * Real.pi)⁻¹ * ∑ i : p,
          freqLFNormSq (fun s ↦ (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) *
          timeL2Norm u ^ 4) := Real.sqrt_le_sqrt (timeL2NormSq_bilinOutput_le hA B Rvec hu)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.sqrt (∑ i : p,
            freqLFNormSq (fun s ↦ (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) *
          timeL2Norm u ^ 2 := by
        rw [Real.sqrt_mul (mul_nonneg h2pi hsum), Real.sqrt_mul h2pi, Real.sqrt_inv,
          show timeL2Norm u ^ 4 = (timeL2Norm u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

/-- LTI $\mathcal{H}_2$ norm (Remark 5, `Hil26.tex:369-371`):
$\|\Sigma_{\mathrm{LTI}}(A, B, C)\|_{\mathcal{H}_2} =
\frac{1}{\sqrt{2\pi}} \|C (s I - A)^{-1} B\|_{L_F(i\mathbb{R})}$. -/
noncomputable def ltiH2Norm {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    freqLFNorm (fun s ↦ C.map Complex.ofReal * stateTransferMat A B s)

/-- Definitional expansion of `ltiH2Norm`. -/
theorem ltiH2Norm_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    ltiH2Norm A B C =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        freqLFNorm (fun s ↦ C.map Complex.ofReal * stateTransferMat A B s) := by rfl

/-- Nonnegativity of `ltiH2Norm`. -/
@[simp]
theorem ltiH2Norm_nonneg {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    0 ≤ ltiH2Norm A B C :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (freqLFNorm_nonneg _)

/-- **Remark 5 (`Hil26.tex:369-371`)**: for a single-output bilinear system (`Unique p`), the gain
constant in Theorem 3 (`thm:onlyR`, `Hil26.tex:332-338`) coincides with the $\mathcal{H}_2$ norm
of the LTI system $(A, B, R)$, where $R = \mathrm{vtf}(\mathcal{R}_0)$:
$$\|y_{\mathcal{R}}\|_{L_2} \le
  \|\Sigma_{\mathrm{LTI}}(A, B, R)\|_{\mathcal{H}_2} \|u\|_{L_2}^2.$$ -/
theorem timeL2Norm_bilinOutput_le_ltiH2Norm_of_unique {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [Unique p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (bilinOutput A B Rvec u) ≤
      ltiH2Norm A B (vtf (Rvec default)) * timeL2Norm u ^ 2 := by
  simpa only [Fintype.sum_unique, ← freqLFNorm_def, ← ltiH2Norm_def] using
    timeL2Norm_bilinOutput_le hA B Rvec hu

/-! ### Section 5: Quadratic Throughput (`sec:throughput`, `Hil26.tex:373-420`) -/

private lemma continuous_thruMap {m p : Type*} [Fintype m] (Pvec : Matrix p (m × m) ℝ) :
    Continuous (fun v : m → ℝ ↦ Pvec *ᵥ vecKronecker v v) := by
  rw [show (fun v : m → ℝ ↦ Pvec *ᵥ vecKronecker v v) =
      fun v i ↦ ∑ jk : m × m, Pvec i jk * (v jk.1 * v jk.2) from
    funext fun v ↦ funext fun i ↦ by simp [Matrix.mulVec, dotProduct, vecKronecker_apply]]
  exact continuous_pi fun i ↦ continuous_sum_finset Finset.univ fun jk _ ↦
    continuous_const.mul ((continuous_apply jk.1).mul (continuous_apply jk.2))

/-- Square-integrability (`MemTimeL2`) of the pure quadratic throughput output `thruOutput Pvec u`
for $u \in L_2([0, \infty), \mathbb{R}^m) \cap L_\infty([0, \infty), \mathbb{R}^m)$ (Section 5,
`sec:throughput`, `\eqref{eq:onlyP}`, `Hil26.tex:373-400`). -/
theorem thruOutput_memTimeL2 {m p : Type*} [Fintype m] [Fintype p]
    (Pvec : Matrix p (m × m) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (huInf : MemTimeLinf u) :
    MemTimeL2 (thruOutput Pvec u) := by
  have hmeas : AEStronglyMeasurable (thruOutput Pvec u) volume := by
    rw [show thruOutput Pvec u = (fun v : m → ℝ ↦ Pvec *ᵥ vecKronecker v v) ∘ u from
      funext fun t ↦ thruOutput_def Pvec u t]
    exact (continuous_thruMap Pvec).comp_aestronglyMeasurable hu.aestronglyMeasurable
  rw [memTimeL2_iff]
  refine ⟨fun t ht ↦ ?_, hmeas, ?_⟩
  · rw [thruOutput_def, hu.causal t ht]
    have h0 : vecKronecker (0 : m → ℝ) (0 : m → ℝ) = 0 := by ext jk; simp
    rw [h0, Matrix.mulVec_zero]
  · refine (hu.integrableOn.const_mul (spectralNorm Pvec ^ 2 * timeLinfNorm u ^ 2)).mono'
      ((continuous_vecNormSq (ι := p) (𝕜 := ℝ)).comp_aestronglyMeasurable hmeas.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _), thruOutput_def]
    have hut : vecNormSq (u t) ≤ timeLinfNorm u ^ 2 := by
      rw [← sq_vecNorm]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) (huInf.vecNorm_le_timeLinfNorm ht) 2
    calc vecNormSq (Pvec *ᵥ vecKronecker (u t) (u t))
        ≤ spectralNorm Pvec ^ 2 * (vecNormSq (u t) * vecNormSq (u t)) := by
          rw [← vecNormSq_vecKronecker]
          exact vecNormSq_mulVec_le_sq_spectralNorm_mul_vecNormSq _ _
      _ ≤ (spectralNorm Pvec ^ 2 * timeLinfNorm u ^ 2) * vecNormSq (u t) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hut (vecNormSq_nonneg _)) (sq_nonneg _)

/-- **Pure quadratic throughput squared $L_4$ bound** (Section 5, `sec:throughput`,
`Hil26.tex:383-388`): for any measurable signal $u$ with
$\int_0^\infty \|u(t)\|_2^4\,\mathrm{d}t < \infty$,
$$\|y_{\mathcal{P}}\|_{L_2}^2 \le \|\mathcal{P}\|_2^2 \int_0^\infty \|u(t)\|_2^4\,\mathrm{d}t.$$ -/
theorem timeL2NormSq_thruOutput_le_integral_pow_four {m p : Type*} [Fintype m] [Fintype p]
    (Pvec : Matrix p (m × m) ℝ) {u : ℝ → m → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu4 : IntegrableOn (fun t : ℝ ↦ vecNorm (u t) ^ 4) (Set.Ici 0) volume) :
    timeL2NormSq (thruOutput Pvec u) ≤
      spectralNorm Pvec ^ 2 * ∫ t in Set.Ici (0 : ℝ), vecNorm (u t) ^ 4 := by
  have hmeas_y : AEStronglyMeasurable (thruOutput Pvec u) volume := by
    rw [show thruOutput Pvec u = (fun v : m → ℝ ↦ Pvec *ᵥ vecKronecker v v) ∘ u from
      funext fun t ↦ thruOutput_def Pvec u t]
    exact (continuous_thruMap Pvec).comp_aestronglyMeasurable hu_meas
  have hpt : ∀ t : ℝ, vecNormSq (thruOutput Pvec u t) ≤ spectralNorm Pvec ^ 2 * vecNorm (u t) ^ 4 :=
    fun t ↦ by
      rw [thruOutput_def]
      calc vecNormSq (Pvec *ᵥ vecKronecker (u t) (u t))
          ≤ spectralNorm Pvec ^ 2 * (vecNormSq (u t) * vecNormSq (u t)) := by
            rw [← vecNormSq_vecKronecker]
            exact vecNormSq_mulVec_le_sq_spectralNorm_mul_vecNormSq _ _
        _ = spectralNorm Pvec ^ 2 * vecNorm (u t) ^ 4 := by rw [← sq_vecNorm (u t)]; ring
  have hy_int : IntegrableOn (fun t : ℝ ↦ vecNormSq (thruOutput Pvec u t)) (Set.Ici 0) volume :=
    (hu4.const_mul (spectralNorm Pvec ^ 2)).mono'
      ((continuous_vecNormSq (ι := p) (𝕜 := ℝ)).comp_aestronglyMeasurable hmeas_y.restrict)
      (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]; exact hpt t)
  rw [timeL2NormSq_def, ← integral_const_mul]
  exact integral_mono hy_int (hu4.const_mul _) hpt

/-- **Pure quadratic throughput $L_4$ gain bound** (Section 5, `sec:throughput`,
`Hil26.tex:396-399`):
$\|y_{\mathcal{P}}\|_{L_2} \le \|\mathcal{P}\|_2 \|u\|_{L_4}^2$. -/
theorem timeL2Norm_thruOutput_le_timeL4Norm_sq {m p : Type*} [Fintype m] [Fintype p]
    (Pvec : Matrix p (m × m) ℝ) {u : ℝ → m → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu4 : IntegrableOn (fun t : ℝ ↦ vecNorm (u t) ^ 4) (Set.Ici 0) volume) :
    timeL2Norm (thruOutput Pvec u) ≤ spectralNorm Pvec * timeL4Norm u ^ 2 := by
  have hsq := timeL2NormSq_thruOutput_le_integral_pow_four Pvec hu_meas hu4
  have h4eq : (∫ t in Set.Ici (0 : ℝ), vecNorm (u t) ^ 4) = timeL4NormPow4 u := by
    rw [timeL4NormPow4_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [← sq_vecNorm (u t)]; ring
  rw [h4eq] at hsq
  rw [timeL2Norm_def, sq_timeL4Norm, ← Real.sqrt_sq (spectralNorm_nonneg Pvec),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- **Pure quadratic throughput $L_2 \cap L_\infty$ gain bound** (Section 5, `sec:throughput`,
`Hil26.tex:396-399`): for
$u \in L_2([0, \infty), \mathbb{R}^m) \cap L_\infty([0, \infty), \mathbb{R}^m)$,
$$\|y_{\mathcal{P}}\|_{L_2} \le \|\mathcal{P}\|_2 \|u\|_{L_2} \|u\|_{L_\infty}.$$ -/
theorem timeL2Norm_thruOutput_le {m p : Type*} [Fintype m] [Fintype p]
    (Pvec : Matrix p (m × m) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (huInf : MemTimeLinf u) :
    timeL2Norm (thruOutput Pvec u) ≤ spectralNorm Pvec * timeL2Norm u * timeLinfNorm u := by
  have hu4 : IntegrableOn (fun t : ℝ ↦ vecNorm (u t) ^ 4) (Set.Ici 0) volume := by
    refine (hu.integrableOn.const_mul (timeLinfNorm u ^ 2)).mono'
      (((continuous_vecNorm (ι := m) (𝕜 := ℝ)).pow 4).comp_aestronglyMeasurable
        hu.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (by positivity),
      show vecNorm (u t) ^ 4 = vecNorm (u t) ^ 2 * vecNormSq (u t) by rw [← sq_vecNorm]; ring]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (vecNorm_nonneg _) (huInf.vecNorm_le_timeLinfNorm ht) 2)
      (vecNormSq_nonneg _)
  have h4le : timeL4Norm u ^ 2 ≤ timeL2Norm u * timeLinfNorm u := by
    have hpow4 : timeL4NormPow4 u ≤ timeL2NormSq u * timeLinfNorm u ^ 2 := by
      rw [timeL4NormPow4_def, timeL2NormSq_def, ← integral_mul_const]
      refine integral_mono_ae (hu4.congr_fun (fun t _ ↦ by rw [← sq_vecNorm]; ring)
        measurableSet_Ici) (hu.integrableOn.mul_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [sq, ← sq_vecNorm (u t)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (vecNorm_nonneg _) (huInf.vecNorm_le_timeLinfNorm ht) 2) (sq_nonneg _)
    rw [sq_timeL4Norm, timeL2Norm_def, ← Real.sqrt_sq huInf.timeLinfNorm_nonneg,
      ← Real.sqrt_mul (timeL2NormSq_nonneg u)]
    exact Real.sqrt_le_sqrt hpow4
  calc timeL2Norm (thruOutput Pvec u)
      ≤ spectralNorm Pvec * timeL4Norm u ^ 2 :=
        timeL2Norm_thruOutput_le_timeL4Norm_sq Pvec hu.aestronglyMeasurable hu4
    _ ≤ spectralNorm Pvec * (timeL2Norm u * timeLinfNorm u) :=
        mul_le_mul_of_nonneg_left h4le (spectralNorm_nonneg _)
    _ = spectralNorm Pvec * timeL2Norm u * timeLinfNorm u := by ring

/-- **Counterexample to $L_2$-to-$L_2$ boundedness for quadratic throughput** (Section 5,
`sec:throughput`, `Hil26.tex:388-396`): there exists a causal input
$u \in L_2([0, \infty), \mathbb{R})$ (namely $u(t) = t^{-1/3} \mathbf{1}_{(0, 1]}(t)$) whose
quadratic throughput output $y_{\mathcal{P}}(t) = u(t)^2$ is not in $L_2([0, \infty))$. -/
theorem exists_memTimeL2_not_memTimeL2_thruOutput :
    ∃ u : ℝ → Fin 1 → ℝ, MemTimeL2 u ∧
      ¬ MemTimeL2 (thruOutput (Matrix.of fun (_ : Fin 1) (_ : Fin 1 × Fin 1) ↦ (1 : ℝ)) u) := by
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ if 0 < t ∧ t ≤ 1 then t ^ (-(1 : ℝ) / 3) else 0
  refine ⟨u, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable u volume := by
      have hm_ind : Measurable (Set.indicator (Set.Ioc (0 : ℝ) 1)
          (fun t : ℝ ↦ fun _ : Fin 1 ↦ t ^ (-(1 : ℝ) / 3))) :=
        (measurable_pi_iff.mpr fun _ ↦ measurable_id.pow_const _).indicator measurableSet_Ioc
      refine hm_ind.aestronglyMeasurable.congr (.of_forall fun t ↦ ?_)
      ext i
      by_cases ht : 0 < t ∧ t ≤ 1
      · simp [Set.mem_Ioc, u, ht]
      · simp [u, ht]
    have hint : IntegrableOn (fun t : ℝ ↦ vecNormSq (u t)) (Set.Ici 0) volume := by
      have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 : ℝ) / 3)) (Set.Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      rw [← integrable_indicator_iff measurableSet_Ioc] at hIoc
      refine hIoc.integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ici
      by_cases ht : 0 < t ∧ t ≤ 1
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ht), vecNormSq_def,
          Finset.univ_unique, Finset.sum_singleton]
        simp only [u, ht.1, ht.2, and_self, ↓reduceIte,
          Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul ht.1.le]
        norm_num
      · simp [vecNormSq_def, Finset.univ_unique, u, ht]
    rw [memTimeL2_iff]
    exact ⟨fun t ht ↦ funext fun _ ↦ by simp [u, not_lt.mpr ht.le], hmeas, hint⟩
  · intro hmem
    have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ (-(4 : ℝ) / 3)) (Set.Ioc 0 1) volume := by
      have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ici 0 := fun _ h ↦ h.1.le
      refine (hmem.integrableOn.mono_set hsub).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      have hval : thruOutput (Matrix.of fun (_ : Fin 1) (_ : Fin 1 × Fin 1) ↦ (1 : ℝ)) u t default =
          t ^ (-(2 : ℝ) / 3) := by
        simp only [thruOutput_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, one_mul,
          vecKronecker_apply, u, ht.1, ht.2, and_self, ↓reduceIte, ← Real.rpow_add ht.1]
        norm_num
      dsimp only
      rw [vecNormSq_def, Finset.univ_unique, Finset.sum_singleton, hval,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul ht.1.le]
      norm_num
    set M : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(4 : ℝ) / 3)
    have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _
    set a : ℝ := M + 2
    have ha0 : 0 < a := by linarith
    set ε : ℝ := a⁻¹ ^ (3 : ℕ)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := pow_le_one₀ (inv_nonneg.mpr ha0.le) (inv_le_one_of_one_le₀ (by linarith))
    have hmono : (∫ t in Set.Ioc ε 1, t ^ (-(4 : ℝ) / 3)) ≤ M :=
      setIntegral_mono_set hIoc
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact Real.rpow_nonneg ht.1.le _)
        (.of_forall fun t ht ↦ ⟨hε0.trans ht.1, ht.2⟩)
    have heval : (∫ t in Set.Ioc ε 1, t ^ (-(4 : ℝ) / 3)) = 3 * (a - 1) := by
      have h0not : (0 : ℝ) ∉ Set.uIcc ε 1 := by
        rw [Set.uIcc_of_le hε1]; intro h0; linarith [h0.1]
      rw [← intervalIntegral.integral_of_le hε1,
        integral_rpow (r := -(4 : ℝ) / 3) (Or.inr ⟨by norm_num, h0not⟩)]
      have hpow : ε ^ (-(4 : ℝ) / 3 + 1) = a := by
        have hεeq : ε = a⁻¹ ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast a⁻¹ 3).symm
        rw [show -(4 : ℝ) / 3 + 1 = -(1 : ℝ) / 3 by norm_num, hεeq,
          ← Real.rpow_mul (inv_nonneg.mpr ha0.le)]
        norm_num; rw [Real.rpow_neg_one, inv_inv]
      rw [Real.one_rpow, hpow]; ring
    linarith

/-- Square-integrability (`MemTimeL2`) of the combined bilinear and quadratic throughput output
`bilinThruOutput A B Rvec Pvec u` for Hurwitz $A$ and
$u \in L_2([0, \infty), \mathbb{R}^m) \cap L_\infty([0, \infty), \mathbb{R}^m)$ (Section 5,
`sec:throughput`, `\eqref{eq:PR}`, `Hil26.tex:401-420`). -/
theorem bilinThruOutput_memTimeL2 {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ) (Pvec : Matrix p (m × m) ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (huInf : MemTimeLinf u) :
    MemTimeL2 (bilinThruOutput A B Rvec Pvec u) := by
  rw [show bilinThruOutput A B Rvec Pvec u = bilinOutput A B Rvec u + thruOutput Pvec u from
    funext fun t ↦ bilinThruOutput_def A B Rvec Pvec u t]
  exact (bilinOutput_memTimeL2 hA B Rvec hu).add (thruOutput_memTimeL2 Pvec hu huInf)

/-- **Combined bilinear and quadratic throughput $\mathcal{H}_\infty$ gain bound** (Section 5,
`sec:throughput`, `\eqref{eq:PR}`, `Hil26.tex:401-420`): for Hurwitz $A$ and
$u \in L_2([0, \infty), \mathbb{R}^m) \cap L_\infty([0, \infty), \mathbb{R}^m)$,
$$\|y_{\mathcal{R}, \mathcal{P}}\|_{L_2} \le
  \sqrt{\sum_{i=1}^p \|\Sigma_{\mathrm{LTI}}(A, B, R_i, P_i)\|_{\mathcal{H}_\infty}^2} \cdot
  \|u\|_{L_2} \|u\|_{L_\infty}.$$ -/
theorem timeL2Norm_bilinThruOutput_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ) (Pvec : Matrix p (m × m) ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (huInf : MemTimeLinf u) :
    timeL2Norm (bilinThruOutput A B Rvec Pvec u) ≤
      Real.sqrt (∑ i : p, ltiHinfNorm A B (vtf (Rvec i)) (vtf (Pvec i)) ^ 2) *
        timeL2Norm u * timeLinfNorm u := by
  have hy := bilinThruOutput_memTimeL2 hA B Rvec Pvec hu huInf
  have hlin_mem : ∀ i : p,
      MemTimeL2 (linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u) :=
    fun i ↦ linOutput_memTimeL2 hA B (vtf (Rvec i)) (vtf (Pvec i)) hu
  have hcoord : ∀ (t : ℝ) (i : p),
      bilinThruOutput A B Rvec Pvec u t i =
        u t ⬝ᵥ linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u t := fun t i ↦ by
    rw [bilinThruOutput_def, Pi.add_apply, bilinOutput_apply_eq_dotProduct,
      thruOutput_apply_eq_dotProduct, linOutput_def, dotProduct_add]
  have hsq : timeL2NormSq (bilinThruOutput A B Rvec Pvec u) ≤
      (∑ i : p, ltiHinfNorm A B (vtf (Rvec i)) (vtf (Pvec i)) ^ 2) *
        timeL2NormSq u * timeLinfNorm u ^ 2 := by
    have hsum_int : IntegrableOn (fun t : ℝ ↦
        timeLinfNorm u ^ 2 * ∑ i : p,
          vecNormSq (linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u t)) (Set.Ici 0) volume :=
      (integrable_sum_finset Finset.univ fun i _ ↦ (hlin_mem i).integrableOn).const_mul _
    calc timeL2NormSq (bilinThruOutput A B Rvec Pvec u)
        = ∫ t in Set.Ici (0 : ℝ), vecNormSq (bilinThruOutput A B Rvec Pvec u t) :=
          timeL2NormSq_def _
      _ ≤ ∫ t in Set.Ici (0 : ℝ), timeLinfNorm u ^ 2 *
            ∑ i : p, vecNormSq (linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u t) := by
          refine integral_mono_ae hy.integrableOn hsum_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          have hut : vecNormSq (u t) ≤ timeLinfNorm u ^ 2 := by
            rw [← sq_vecNorm]
            exact pow_le_pow_left₀ (vecNorm_nonneg _) (huInf.vecNorm_le_timeLinfNorm ht) 2
          calc vecNormSq (bilinThruOutput A B Rvec Pvec u t)
              = ∑ i : p, ‖u t ⬝ᵥ linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u t‖ ^ 2 := by
                rw [vecNormSq_def]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord t i]
            _ ≤ ∑ i : p, vecNormSq (u t) *
                  vecNormSq (linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u t) :=
                Finset.sum_le_sum fun i _ ↦ sq_norm_dotProduct_le_vecNormSq_mul_vecNormSq _ _
            _ = vecNormSq (u t) *
                  ∑ i : p, vecNormSq (linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u t) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ timeLinfNorm u ^ 2 *
                  ∑ i : p, vecNormSq (linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u t) :=
                mul_le_mul_of_nonneg_right hut (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)
      _ = timeLinfNorm u ^ 2 *
            ∑ i : p, timeL2NormSq (linOutput A B (vtf (Rvec i)) (vtf (Pvec i)) u) := by
          rw [integral_const_mul,
            integral_sum_finset Finset.univ fun i _ ↦ (hlin_mem i).integrableOn]
          simp_rw [← timeL2NormSq_def]
      _ ≤ timeLinfNorm u ^ 2 *
            ∑ i : p, (ltiHinfNorm A B (vtf (Rvec i)) (vtf (Pvec i)) * timeL2Norm u) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
          rw [← sq_timeL2Norm]
          exact pow_le_pow_left₀ (timeL2Norm_nonneg _)
            (timeL2Norm_linOutput_le_ltiHinfNorm hA B (vtf (Rvec i)) (vtf (Pvec i)) hu) 2
      _ = (∑ i : p, ltiHinfNorm A B (vtf (Rvec i)) (vtf (Pvec i)) ^ 2) *
            timeL2NormSq u * timeLinfNorm u ^ 2 := by
          simp_rw [mul_pow, sq_timeL2Norm, ← Finset.sum_mul]; ring
  have hsum0 : 0 ≤ ∑ i : p, ltiHinfNorm A B (vtf (Rvec i)) (vtf (Pvec i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [timeL2Norm_def]
  calc Real.sqrt (timeL2NormSq (bilinThruOutput A B Rvec Pvec u))
      ≤ Real.sqrt ((∑ i : p, ltiHinfNorm A B (vtf (Rvec i)) (vtf (Pvec i)) ^ 2) *
          timeL2NormSq u * timeLinfNorm u ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i : p, ltiHinfNorm A B (vtf (Rvec i)) (vtf (Pvec i)) ^ 2) *
          timeL2Norm u * timeLinfNorm u := by
        rw [Real.sqrt_mul (mul_nonneg hsum0 (timeL2NormSq_nonneg u)), Real.sqrt_mul hsum0,
          ← timeL2Norm_def, Real.sqrt_sq huInf.timeLinfNorm_nonneg]

end Papers.arxiv_2607_00552
