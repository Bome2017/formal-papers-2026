module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27718.CoxScoreKernel
public import Papers.arxiv_2603_27718.CoxScoreUStat
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Cox Observed Information Kernel Bounds

Internal kernel measurability, tail Markov bound, and deterministic `U`-statistic/Riemann error
decomposition for observed Cox partial-likelihood information convergence in Section 7
(`secSynthetic`, `examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716; note
line 711 prints product index `l` with `\mathscr{R}_j`) of H. S. Battey and N. Reid, *Induced
replication and the assessment of models* (`arXiv:2603.27718v3`).
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

section ObservedInfoKernelHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

lemma measurable_eval₂_asymp {α : Type*} [MeasurableSpace α] {b : ℕ}
    {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) (i j : Fin b) :
    Measurable (fun X : Fin b → α ↦ f (X i) (X j)) :=
  show Measurable (Function.uncurry f ∘ fun X : Fin b → α ↦ (X i, X j)) from
    hf.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

lemma integral_pi_update_zero_asymp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {b : ℕ} {S : Set α} (hS : ∀ᵐ p ∂ν, p ∈ S) {g : (Fin b → α) → ℝ}
    (hg_int : Integrable g (Measure.pi fun _ : Fin b ↦ ν)) (k : Fin b)
    (hzero : ∀ X : Fin b → α, (∀ j, X j ∈ S) → ∫ y : α, g (Function.update X k y) ∂ν = 0) :
    ∫ X : Fin b → α, g X ∂(Measure.pi fun _ : Fin b ↦ ν) = 0 := by
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin b ↦ ν) k hg_int]
  exact integral_eq_zero_of_ae ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ hzero X hX)

lemma integrable_finset_sum_asymp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_asymp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_asymp s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma abs_var_sub_var_le {S0 S1 S2 s0 s1 s2 c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hs0 : c ≤ s0) (hS0 : 0 < S0) (hS1 : |S1 / S0| ≤ M) (hs1 : |s1 / s0| ≤ M)
    (hS2 : |S2 / S0| ≤ M ^ 2) (hs2 : |s2 / s0| ≤ M ^ 2) :
    |(S2 / S0 - (S1 / S0) ^ 2) - (s2 / s0 - (s1 / s0) ^ 2)| ≤
      ((8 * M ^ 2 + 4 * M + 2) / c) * (|S0 - s0| + |S1 - s1| + |S2 - s2|) := by
  have hs0_pos : 0 < s0 := hc.trans_le hs0
  by_cases hbig : c / 2 ≤ S0
  · have hdiv2 : |S2 / S0 - s2 / s0| ≤ (2 / c) * (|S2 - s2| + M ^ 2 * |S0 - s0|) := by
      have heq : S2 / S0 - s2 / s0 = ((S2 - s2) - (s2 / s0) * (S0 - s0)) / S0 := by
        field_simp [hS0.ne', hs0_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos hS0]
      have hnum : |(S2 - s2) - (s2 / s0) * (S0 - s0)| ≤ |S2 - s2| + M ^ 2 * |S0 - s0| :=
        (abs_sub _ _).trans (add_le_add_right
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _))) _)
      exact (div_le_div₀ (by positivity) hnum (by positivity) hbig).trans_eq
        (by field_simp [hc.ne'])
    have hdiv1 : |S1 / S0 - s1 / s0| ≤ (2 / c) * (|S1 - s1| + M * |S0 - s0|) := by
      have heq : S1 / S0 - s1 / s0 = ((S1 - s1) - (s1 / s0) * (S0 - s0)) / S0 := by
        field_simp [hS0.ne', hs0_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos hS0]
      have hnum : |(S1 - s1) - (s1 / s0) * (S0 - s0)| ≤ |S1 - s1| + M * |S0 - s0| :=
        (abs_sub _ _).trans (add_le_add_right
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _))) _)
      exact (div_le_div₀ (by positivity) hnum (by positivity) hbig).trans_eq
        (by field_simp [hc.ne'])
    have hsq1 : |(S1 / S0) ^ 2 - (s1 / s0) ^ 2| ≤ 2 * M * |S1 / S0 - s1 / s0| := by
      rw [sq_sub_sq, abs_mul]
      have hadd : |S1 / S0 + s1 / s0| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (S1 / S0 - s1 / s0)]
    have htri : |(S2 / S0 - (S1 / S0) ^ 2) - (s2 / s0 - (s1 / s0) ^ 2)| ≤
        |S2 / S0 - s2 / s0| + |(S1 / S0) ^ 2 - (s1 / s0) ^ 2| := by
      rw [show (S2 / S0 - (S1 / S0) ^ 2) - (s2 / s0 - (s1 / s0) ^ 2) =
        (S2 / S0 - s2 / s0) - ((S1 / S0) ^ 2 - (s1 / s0) ^ 2) by ring]
      exact abs_sub _ _
    have hstep1 : |S2 / S0 - s2 / s0| + |(S1 / S0) ^ 2 - (s1 / s0) ^ 2| ≤
        (2 / c) * (|S2 - s2| + M ^ 2 * |S0 - s0|) +
          2 * M * ((2 / c) * (|S1 - s1| + M * |S0 - s0|)) :=
      add_le_add hdiv2 (hsq1.trans (mul_le_mul_of_nonneg_left hdiv1 (by positivity)))
    have hstep2 : (2 / c) * (|S2 - s2| + M ^ 2 * |S0 - s0|) +
        2 * M * ((2 / c) * (|S1 - s1| + M * |S0 - s0|)) ≤
        ((8 * M ^ 2 + 4 * M + 2) / c) * (|S0 - s0| + |S1 - s1| + |S2 - s2|) := by
      have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
      have h1 : (2 / c) * (|S2 - s2| + M ^ 2 * |S0 - s0|) +
          2 * M * ((2 / c) * (|S1 - s1| + M * |S0 - s0|)) =
          c⁻¹ * ((6 * M ^ 2) * |S0 - s0| + (4 * M) * |S1 - s1| + 2 * |S2 - s2|) := by
        field_simp [hc.ne']; ring
      have h2 : ((8 * M ^ 2 + 4 * M + 2) / c) * (|S0 - s0| + |S1 - s1| + |S2 - s2|) =
          c⁻¹ * ((8 * M ^ 2 + 4 * M + 2) * (|S0 - s0| + |S1 - s1| + |S2 - s2|)) := by
        field_simp [hc.ne']
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ hc_inv
      nlinarith [abs_nonneg (S0 - s0), abs_nonneg (S1 - s1), abs_nonneg (S2 - s2), sq_nonneg M]
    exact htri.trans (hstep1.trans hstep2)
  · push Not at hbig
    have hdev : c / 2 ≤ |S0 - s0| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    have h1 : |(S1 / S0) ^ 2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS1 2
    have h2 : |(s1 / s0) ^ 2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
    have hbdd : |(S2 / S0 - (S1 / S0) ^ 2) - (s2 / s0 - (s1 / s0) ^ 2)| ≤ 4 * M ^ 2 := by
      have a1 := abs_sub (S2 / S0 - (S1 / S0) ^ 2) (s2 / s0 - (s1 / s0) ^ 2)
      have a2 := abs_sub (S2 / S0) ((S1 / S0) ^ 2)
      have a3 := abs_sub (s2 / s0) ((s1 / s0) ^ 2)
      linarith
    have h1_le : 1 ≤ (2 / c) * |S0 - s0| := by
      rw [div_mul_eq_mul_div, one_le_div hc]; linarith
    calc |(S2 / S0 - (S1 / S0) ^ 2) - (s2 / s0 - (s1 / s0) ^ 2)|
        ≤ 4 * M ^ 2 * ((2 / c) * |S0 - s0|) := by nlinarith [sq_nonneg M]
      _ = (8 * M ^ 2 / c) * |S0 - s0| := by ring
      _ ≤ ((8 * M ^ 2 + 4 * M + 2) / c) * (|S0 - s0| + |S1 - s1| + |S2 - s2|) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hc.le) ?_ (abs_nonneg _)
            (by positivity)
          linarith [abs_nonneg (S1 - s1), abs_nonneg (S2 - s2)]

private lemma coxWeightedInfo_eq_sub_sq {b : ℕ} (r w : Fin b → ℝ) (hr : ∀ j, 0 < r j)
    (e : Fin b → ℝ) (i : Fin b) :
    let S0 := (b : ℝ)⁻¹ * ∑ j : Fin b, if e i ≤ e j then r j else 0
    let S1 := (b : ℝ)⁻¹ * ∑ j : Fin b, if e i ≤ e j then r j * w j else 0
    let S2 := (b : ℝ)⁻¹ * ∑ j : Fin b, if e i ≤ e j then r j * (w j) ^ 2 else 0
    (1 ≤ b) →
    (∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
        (∑ j ∈ coxRiskSet e i, r j) = S2 / S0 - (S1 / S0) ^ 2 := by
  intro S0 S1 S2 hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < ∑ j ∈ coxRiskSet e i, r j :=
    Finset.sum_pos (fun j _ ↦ hr j) ⟨i, by simp [mem_coxRiskSet_iff]⟩
  have hf : ∀ g : Fin b → ℝ,
      (∑ j : Fin b, if e i ≤ e j then g j else 0) = ∑ j ∈ coxRiskSet e i, g j := fun g ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
  have hS0 : S0 = (b : ℝ)⁻¹ * ∑ j ∈ coxRiskSet e i, r j := congrArg _ (hf r)
  have hS1 : S1 = (b : ℝ)⁻¹ * ∑ j ∈ coxRiskSet e i, r j * w j :=
    congrArg _ (hf fun j ↦ r j * w j)
  have hS2 : S2 = (b : ℝ)⁻¹ * ∑ j ∈ coxRiskSet e i, r j * (w j) ^ 2 :=
    congrArg _ (hf fun j ↦ r j * (w j) ^ 2)
  rw [hS0, hS1, hS2, mul_div_mul_left _ _ (inv_ne_zero hb_pos.ne'),
    mul_div_mul_left _ _ (inv_ne_zero hb_pos.ne'), coxWeightedMean_apply]
  set D := ∑ j ∈ coxRiskSet e i, r j
  set A := ∑ j ∈ coxRiskSet e i, r j * w j
  have hexp : ∑ j ∈ coxRiskSet e i, r j * (w j - A / D) ^ 2 =
      (∑ j ∈ coxRiskSet e i, r j * (w j) ^ 2) - 2 * (A / D) * A + (A / D) ^ 2 * D := by
    have hterm : ∀ j, r j * (w j - A / D) ^ 2 =
        r j * (w j) ^ 2 - 2 * (A / D) * (r j * w j) + (A / D) ^ 2 * r j := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [A, D]
  rw [hexp]; field_simp [hden_pos.ne']; ring

lemma measurable_coxWeightedInfo_pi (n : ℕ) (β_star v : E)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun X : Fin n → ℝ × E ↦
      coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v) f
        (fun k ↦ (X k).1)) := by
  have heq : (fun X : Fin n → ℝ × E ↦
      coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v) f
        (fun k ↦ (X k).1)) =
      fun X ↦ ∑ i : Fin n, f (X i).1 ^ 2 *
        ((∑ j : Fin n, if (X i).1 ≤ (X j).1 then
            coxRelativeRisk β_star (X j).2 * (inner ℝ (X j).2 v -
              (∑ k : Fin n, if (X i).1 ≤ (X k).1 then
                  coxRelativeRisk β_star (X k).2 * inner ℝ (X k).2 v else 0) /
                (∑ k : Fin n, if (X i).1 ≤ (X k).1 then
                  coxRelativeRisk β_star (X k).2 else 0)) ^ 2 else 0) /
          (∑ j : Fin n, if (X i).1 ≤ (X j).1 then coxRelativeRisk β_star (X j).2 else 0)) := by
    ext X; rw [coxWeightedInfo_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hf_eq : ∀ g : Fin n → ℝ,
        ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i, g j =
          ∑ j : Fin n, if (X i).1 ≤ (X j).1 then g j else 0 := fun g ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
    rw [coxWeightedMean_apply]
    simp_rw [hf_eq]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have he_i : Measurable (fun X : Fin n → ℝ × E ↦ (X i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have hS0 : Measurable (fun X : Fin n → ℝ × E ↦
      ∑ k : Fin n, if (X i).1 ≤ (X k).1 then coxRelativeRisk β_star (X k).2 else 0) :=
    Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (measurableSet_le he_i (measurable_fst.comp (measurable_pi_apply k)))
        (measurable_coxRelativeRisk_score.comp (measurable_snd.comp (measurable_pi_apply k)))
        measurable_const
  have hS1 : Measurable (fun X : Fin n → ℝ × E ↦
      ∑ k : Fin n, if (X i).1 ≤ (X k).1 then
        coxRelativeRisk β_star (X k).2 * inner ℝ (X k).2 v else 0) :=
    Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (measurableSet_le he_i (measurable_fst.comp (measurable_pi_apply k)))
        ((measurable_coxRelativeRisk_score.comp (measurable_snd.comp (measurable_pi_apply k))).mul
          ((continuous_id.inner continuous_const).measurable.comp
            (measurable_snd.comp (measurable_pi_apply k)))) measurable_const
  refine ((hf.comp he_i).pow_const 2).mul ((Finset.measurable_sum _ fun j _ ↦ ?_).div hS0)
  exact Measurable.ite (measurableSet_le he_i (measurable_fst.comp (measurable_pi_apply j)))
    ((measurable_coxRelativeRisk_score.comp (measurable_snd.comp (measurable_pi_apply j))).mul
      ((((continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp (measurable_pi_apply j))).sub (hS1.div hS0)).pow_const 2))
    measurable_const

lemma integral_coxRiskKDev_eq_zero {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ q : ℝ × E, ((if x ≤ q.1 then coxRelativeRisk β_star q.2 * (inner ℝ v q.2) ^ k else 0) -
        ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z *
          (inner ℝ v z) ^ k ∂μ_Z)
      ∂((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) = 0 := by
  let f : ℝ × E → ℝ := fun q ↦
    if x ≤ q.1 then coxRelativeRisk β_star q.2 * (inner ℝ v q.2) ^ k else 0
  have hf_meas : Measurable f := Measurable.ite (measurableSet_le measurable_const measurable_fst)
    ((measurable_coxRelativeRisk_score.comp measurable_snd).mul
      (((continuous_const.inner continuous_id).measurable.comp measurable_snd).pow_const k))
    measurable_const
  have hf_int : Integrable f ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable
      (Real.exp (‖β_star‖ * C) * (‖v‖ * max C 0) ^ k)
      ((ae_pos_and_norm_le_coxExpSwap hC β_star).mono fun ⟨_, z⟩ ⟨_, hz⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [f]; split_ifs
    · rw [abs_mul, abs_of_pos (coxRelativeRisk_pos β_star z), abs_pow]
      exact mul_le_mul (coxRelativeRisk_le_exp_of_norm_le β_star z hz)
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v z).trans
          (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v))) k)
        (by positivity) (Real.exp_pos _).le
    · rw [abs_zero]; positivity
  rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_coxExpSwap β_star hf_meas hf_int]
  have hinner : ∀ z : E, ∫ e : ℝ, f (e, z) ∂(expMeasure (coxRelativeRisk β_star z)) =
      Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z *
        (inner ℝ v z) ^ k := fun z ↦ by
    have hr := coxRelativeRisk_pos β_star z
    have _ := isProbabilityMeasure_expMeasure hr
    have _ := nullSingletonClass_expMeasure (coxRelativeRisk β_star z)
    have heq : (fun e : ℝ ↦ f (e, z)) =
        (Ici x).indicator (fun _ ↦ coxRelativeRisk β_star z * (inner ℝ v z) ^ k) := by
      ext e; dsimp only [f]; by_cases h : x ≤ e <;> simp [h]
    rw [heq, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_expMeasure hr x,
      ite_eq_left_iff.mpr fun hn ↦ absurd hx hn, mul_assoc]
  simp_rw [hinner]; exact sub_self _

lemma tail_prob_le_of_coxPH {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {β_star v : E} {C τ ε η : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C)
    (hτ_pos : 0 < τ) (hε : 0 < ε)
    (htail_lt : 4 * (‖v‖ * C) ^ 2 * Real.exp (-(Real.exp (-(‖β_star‖ * C)) * τ)) / (ε / 3) <
      η / 3)
    {b : ℕ} (hb1 : 1 ≤ b) :
    let ν : Measure (ℝ × E) := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
    let tail_b : (Fin b → ℝ × E) → ℝ := fun X ↦
      (b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) ((Ioi τ).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)
    (Measure.pi fun _ : Fin b ↦ ν).real {X | ε / 3 ≤ |tail_b X|} < η / 3 := by
  intro ν tail_b
  set r₀ : ℝ := Real.exp (-(‖β_star‖ * C))
  set M : ℝ := ‖v‖ * C
  have hM_nn : 0 ≤ M := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : Set (ℝ × E) := {p | 0 < p.1 ∧ ‖p.2‖ ≤ C}
  have hS_ae : ∀ᵐ p ∂ν, p ∈ S := ae_pos_and_norm_le_coxExpSwap hC β_star
  let P_b : Measure (Fin b → ℝ × E) := Measure.pi fun _ ↦ ν
  have htail_meas : Measurable tail_b :=
    (measurable_coxWeightedInfo_pi b β_star v
      (measurable_const.indicator measurableSet_Ioi)).const_mul _
  have htail_int : Integrable (fun X ↦ |tail_b X|) P_b := by
    refine Integrable.of_bound htail_meas.norm.aestronglyMeasurable (4 * M ^ 2)
      ((ae_pi_mem_of_ae hS_ae b).mono fun X hX ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    dsimp only [tail_b]
    have hf1 : ∀ x : ℝ, |(Ioi τ).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ Ioi τ <;> simp [hx]
    have hw : ∀ i : Fin b, |inner ℝ (X i).2 v| ≤ M := fun i ↦ by
      rw [real_inner_comm]
      exact (abs_real_inner_le_norm v (X i).2).trans
        (mul_le_mul_of_nonneg_left (hX i).2 (norm_nonneg v))
    have hnn : 0 ≤ coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) ((Ioi τ).indicator (fun _ ↦ (1 : ℝ)))
        (fun k ↦ (X k).1) := by
      rw [coxWeightedInfo_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
        (div_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (coxRelativeRisk_pos _ _).le (sq_nonneg _))
          (Finset.sum_nonneg fun j _ ↦ (coxRelativeRisk_pos _ _).le))
    have hle : coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) ((Ioi τ).indicator (fun _ ↦ (1 : ℝ)))
        (fun k ↦ (X k).1) ≤ (b : ℝ) * (4 * M ^ 2) := by
      rw [coxWeightedInfo_apply]
      calc ∑ i : Fin b, (((Ioi τ).indicator (fun _ ↦ (1 : ℝ)) (X i).1) ^ 2 *
            ((∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i, coxRelativeRisk β_star (X j).2 *
              (inner ℝ (X j).2 v - coxWeightedMean (fun k ↦ coxRelativeRisk β_star (X k).2)
                (fun k ↦ inner ℝ (X k).2 v) (fun k ↦ (X k).1) i) ^ 2) /
              (∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i, coxRelativeRisk β_star (X j).2)))
          ≤ ∑ _i : Fin b, (1 : ℝ) ^ 2 * (4 * M ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (div_nonneg
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (coxRelativeRisk_pos _ _).le (sq_nonneg _))
              (Finset.sum_nonneg fun j _ ↦ (coxRelativeRisk_pos _ _).le)) (by positivity)
            · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf1 _) 2
            · have hden_pos : 0 < ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
                  coxRelativeRisk β_star (X j).2 :=
                Finset.sum_pos (fun j _ ↦ coxRelativeRisk_pos _ _)
                  ⟨i, mem_coxRiskSet_iff.mpr le_rfl⟩
              rw [div_le_iff₀ hden_pos]
              have hmean : |coxWeightedMean (fun k ↦ coxRelativeRisk β_star (X k).2)
                  (fun k ↦ inner ℝ (X k).2 v) (fun k ↦ (X k).1) i| ≤ M := by
                rw [coxWeightedMean_apply, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
                calc |∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
                      coxRelativeRisk β_star (X j).2 * inner ℝ (X j).2 v|
                    ≤ ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
                        |coxRelativeRisk β_star (X j).2 * inner ℝ (X j).2 v| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
                        coxRelativeRisk β_star (X j).2 * M :=
                      Finset.sum_le_sum fun j _ ↦ by
                        rw [abs_mul, abs_of_pos (coxRelativeRisk_pos _ _)]
                        exact mul_le_mul_of_nonneg_left (hw j) (coxRelativeRisk_pos _ _).le
                  _ = M * ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
                        coxRelativeRisk β_star (X j).2 := by
                      rw [← Finset.sum_mul, mul_comm]
              calc ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i, coxRelativeRisk β_star (X j).2 *
                    (inner ℝ (X j).2 v - coxWeightedMean (fun k ↦ coxRelativeRisk β_star (X k).2)
                      (fun k ↦ inner ℝ (X k).2 v) (fun k ↦ (X k).1) i) ^ 2
                  ≤ ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
                      coxRelativeRisk β_star (X j).2 * (4 * M ^ 2) :=
                    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
                      rw [← sq_abs]
                      exact (pow_le_pow_left₀ (abs_nonneg _)
                        ((abs_sub _ _).trans (add_le_add (hw j) hmean)) 2).trans_eq
                        (by ring)) (coxRelativeRisk_pos _ _).le
                _ = 4 * M ^ 2 * ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
                      coxRelativeRisk β_star (X j).2 := by
                    rw [← Finset.sum_mul, mul_comm]
        _ = (b : ℝ) * (4 * M ^ 2) := by simp
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb_pos), abs_of_nonneg hnn]
    calc (b : ℝ)⁻¹ * _ ≤ (b : ℝ)⁻¹ * ((b : ℝ) * (4 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hb_pos.le)
      _ = 4 * M ^ 2 := by field_simp [hb_pos.ne']
  have hint_tail : ∫ X, |tail_b X| ∂P_b ≤ 4 * M ^ 2 * Real.exp (-(r₀ * τ)) := by
    let φ : (Fin b → E) × (Fin b → ℝ) → (Fin b → ℝ × E) := fun p i ↦ (p.2 i, p.1 i)
    have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply i).comp measurable_fst)
    have hP_eq : P_b = ((Measure.pi fun _ : Fin b ↦ μ_Z) ⊗ₘ coxExpPiKernel b β_star).map φ :=
      pi_coxExpKernel_eq_map b μ_Z β_star
    have hcomp_int : Integrable (fun q ↦ |tail_b (φ q)|)
        ((Measure.pi fun _ : Fin b ↦ μ_Z) ⊗ₘ coxExpPiKernel b β_star) :=
      (integrable_map_measure htail_meas.norm.aestronglyMeasurable hφ.aemeasurable).mp
        (hP_eq ▸ htail_int)
    have hmap_eq : (∫ X, |tail_b X| ∂P_b) =
        ∫ x, ∫ e, |tail_b (φ (x, e))| ∂(coxExpPiKernel b β_star x)
          ∂(Measure.pi fun _ : Fin b ↦ μ_Z) := by
      have h1 : (∫ X, |tail_b X| ∂P_b) = ∫ X, ‖tail_b X‖ ∂P_b :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).symm)
      rw [h1, hP_eq, integral_map hφ.aemeasurable htail_meas.norm.aestronglyMeasurable]
      have h2 : (∫ q, ‖tail_b (φ q)‖ ∂((Measure.pi fun _ : Fin b ↦ μ_Z) ⊗ₘ
          coxExpPiKernel b β_star)) =
          ∫ q, |tail_b (φ q)| ∂((Measure.pi fun _ : Fin b ↦ μ_Z) ⊗ₘ
          coxExpPiKernel b β_star) :=
        integral_congr_ae (Filter.Eventually.of_forall fun q ↦ Real.norm_eq_abs _)
      rw [h2, Measure.integral_compProd hcomp_int]
    rw [hmap_eq]
    have hint_inner : ∀ᵐ z ∂(Measure.pi fun _ : Fin b ↦ μ_Z),
        (∫ e : Fin b → ℝ, |tail_b (φ (z, e))| ∂(coxExpPiKernel b β_star z)) ≤
          4 * M ^ 2 * Real.exp (-(r₀ * τ)) := by
      filter_upwards [ae_pi_mem_of_ae (S := {z : E | ‖z‖ ≤ C}) hC b] with z hz
      rw [coxExpPiKernel_apply]
      have hw : ∀ i : Fin b, |inner ℝ (z i) v| ≤ M := fun i ↦ by
        rw [real_inner_comm]
        exact (abs_real_inner_le_norm v (z i)).trans
          (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg v))
      have hae_nn : (fun e : Fin b → ℝ ↦ |tail_b (φ (z, e))|) =
          fun e : Fin b → ℝ ↦ (b : ℝ)⁻¹ *
            coxWeightedInfo (fun i ↦ coxRelativeRisk β_star (z i))
              (fun i ↦ inner ℝ (z i) v) ((Ioi τ).indicator (fun _ ↦ (1 : ℝ))) e := by
        ext e; dsimp only [tail_b, φ]
        have hnn : 0 ≤ coxWeightedInfo (fun i ↦ coxRelativeRisk β_star (z i))
            (fun i ↦ inner ℝ (z i) v) ((Ioi τ).indicator (fun _ ↦ (1 : ℝ))) e := by
          rw [coxWeightedInfo_apply]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
            (div_nonneg (Finset.sum_nonneg fun j _ ↦
              mul_nonneg (coxRelativeRisk_pos _ _).le (sq_nonneg _))
              (Finset.sum_nonneg fun j _ ↦ (coxRelativeRisk_pos _ _).le))
        rw [abs_mul, abs_of_pos (inv_pos.mpr hb_pos), abs_of_nonneg hnn]
      rw [hae_nn, integral_const_mul]
      calc (b : ℝ)⁻¹ * ∫ e, coxWeightedInfo (fun i ↦ coxRelativeRisk β_star (z i))
              (fun i ↦ inner ℝ (z i) v) ((Ioi τ).indicator (fun _ ↦ (1 : ℝ))) e
              ∂(Measure.pi fun i ↦ expMeasure (coxRelativeRisk β_star (z i)))
          ≤ (b : ℝ)⁻¹ * (4 * M ^ 2 * ∑ i : Fin b, Real.exp (-(coxRelativeRisk β_star (z i) * τ))) :=
            mul_le_mul_of_nonneg_left (integral_coxWeightedInfo_indicator_Ioi_le
              (fun i ↦ coxRelativeRisk β_star (z i)) (fun i ↦ inner ℝ (z i) v)
              (fun i ↦ coxRelativeRisk_pos β_star (z i)) hw hτ_pos.le)
              (inv_nonneg.mpr hb_pos.le)
        _ ≤ (b : ℝ)⁻¹ * (4 * M ^ 2 * ∑ _i : Fin b, Real.exp (-(r₀ * τ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ by
            rw [Real.exp_le_exp]
            linarith [mul_le_mul_of_nonneg_right
              (exp_neg_le_coxRelativeRisk_of_norm_le β_star (z i) (hz i)) hτ_pos.le])
          (by positivity)) (inv_nonneg.mpr hb_pos.le)
        _ = 4 * M ^ 2 * Real.exp (-(r₀ * τ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hb_pos.ne']
    have hconst_int : Integrable (fun _ : Fin b → E ↦ 4 * M ^ 2 * Real.exp (-(r₀ * τ)))
        (Measure.pi fun _ : Fin b ↦ μ_Z) := integrable_const _
    have hconst_val : (∫ _ : Fin b → E, 4 * M ^ 2 * Real.exp (-(r₀ * τ))
        ∂(Measure.pi fun _ : Fin b ↦ μ_Z)) = 4 * M ^ 2 * Real.exp (-(r₀ * τ)) := by
      rw [integral_const, probReal_univ, one_smul]
    exact (integral_mono_ae hcomp_int.integral_compProd hconst_int hint_inner).trans_eq hconst_val
  have hmark : ε / 3 * P_b.real {x | ε / 3 ≤ |tail_b x|} ≤ 4 * M ^ 2 * Real.exp (-(r₀ * τ)) :=
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun X ↦ abs_nonneg (tail_b X))
      htail_int (ε / 3)).trans hint_tail
  have hdiv : P_b.real {x | ε / 3 ≤ |tail_b x|} ≤ (4 * M ^ 2 * Real.exp (-(r₀ * τ))) / (ε / 3) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mpr (by linarith)
  exact hdiv.trans_lt htail_lt

lemma err_le_of_coxPH {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {β_star v : E} {C τ K_lip : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C)
    (_hτ_pos : 0 < τ) (hc_pos : 0 < Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) *
      Real.exp (-(‖β_star‖ * C)))
    (hK_eq : K_lip = (8 * (‖v‖ * C) ^ 2 + 4 * (‖v‖ * C) + 2) /
      (Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C))))
    {b : ℕ} (hb1 : 1 ≤ b) {X : Fin b → ℝ × E}
    (hX : ∀ i : Fin b, X i ∈ {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C}) :
    let g_k : ℕ → ℝ × E → ℝ × E → ℝ := fun k p q ↦
      if 0 ≤ p.1 ∧ p.1 ≤ τ then
        (if p.1 ≤ q.1 then coxRelativeRisk β_star q.2 * (inner ℝ v q.2) ^ k else 0) -
          ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * p.1)) *
            coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z
      else 0
    let D_k : ℕ → (Fin b → ℝ × E) → Fin b → ℝ := fun k Y i ↦
      (b : ℝ)⁻¹ * ∑ j : Fin b, g_k k (Y i) (Y j)
    let Q_err : (Fin b → ℝ × E) → ℝ := fun Y ↦
      K_lip * (b : ℝ)⁻¹ * ∑ i : Fin b, (|D_k 0 Y i| + |D_k 1 Y i| + |D_k 2 Y i|)
    let g_fn : ℝ → ℝ := fun x ↦
      if 0 ≤ x ∧ x ≤ τ then
        coxAsympRiskTwo μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x -
          (coxAsympRiskOne μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x) ^ 2
      else 0
    let I_τ : ℝ := ∫ x in Ioc (0 : ℝ) τ, (coxAsympRiskTwo μ_Z β_star β_star v x -
      (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)
    let L_err : (Fin b → ℝ × E) → ℝ := fun Y ↦ |(b : ℝ)⁻¹ * ∑ i : Fin b, g_fn (Y i).1 - I_τ|
    let err_b : (Fin b → ℝ × E) → ℝ := fun Y ↦
      |(b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (Y k).2)
          (fun k ↦ inner ℝ (Y k).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
          (fun k ↦ (Y k).1) - I_τ|
    err_b X ≤ Q_err X + L_err X := by
  intro g_k D_k Q_err g_fn I_τ L_err err_b
  set M : ℝ := ‖v‖ * C
  have hM_nn : 0 ≤ M := by positivity
  have hK_nn : 0 ≤ K_lip := by rw [hK_eq]; positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : Fin b → ℝ := fun j ↦ coxRelativeRisk β_star (X j).2
  let w : Fin b → ℝ := fun j ↦ inner ℝ (X j).2 v
  let e : Fin b → ℝ := fun j ↦ (X j).1
  have hr_pos : ∀ j : Fin b, 0 < r j := fun j ↦ coxRelativeRisk_pos β_star (X j).2
  have hw_le : ∀ j : Fin b, |w j| ≤ M := fun j ↦ by
    dsimp only [w, M]; rw [real_inner_comm]
    exact (abs_real_inner_le_norm v (X j).2).trans
      (mul_le_mul_of_nonneg_left (hX j).2 (norm_nonneg v))
  have hterm : ∀ i : Fin b,
      |(Icc (0 : ℝ) τ).indicator (fun _ ↦ (1 : ℝ)) (e i) ^ 2 *
          ((∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
            (∑ j ∈ coxRiskSet e i, r j)) - g_fn (e i)| ≤
        K_lip * (|D_k 0 X i| + |D_k 1 X i| + |D_k 2 X i|) := fun i ↦ by
    by_cases hi : 0 ≤ e i ∧ e i ≤ τ
    · have hi_mem : e i ∈ Icc (0 : ℝ) τ := ⟨hi.1, hi.2⟩
      simp only [indicator_of_mem hi_mem, one_pow, one_mul, g_fn, hi, and_self, ↓reduceIte]
      rw [coxWeightedInfo_eq_sub_sq r w hr_pos e i hb1]
      set S0 := (b : ℝ)⁻¹ * ∑ j : Fin b, if e i ≤ e j then r j else 0
      set S1 := (b : ℝ)⁻¹ * ∑ j : Fin b, if e i ≤ e j then r j * w j else 0
      set S2 := (b : ℝ)⁻¹ * ∑ j : Fin b, if e i ≤ e j then r j * (w j) ^ 2 else 0
      set s0 := coxAsympRiskZero μ_Z β_star β_star (e i)
      set s1 := coxAsympRiskOne μ_Z β_star β_star v (e i)
      set s2 := coxAsympRiskTwo μ_Z β_star β_star v (e i)
      have hs0_ge : Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C)) ≤ s0 :=
        (coxAsympRiskZero_bounds hC β_star hi.1 hi.2).1
      have hS0_pos : 0 < S0 := mul_pos (inv_pos.mpr hb_pos) (Finset.sum_pos' (fun j _ ↦ by
        split_ifs; exacts [(hr_pos j).le, le_rfl]) ⟨i, Finset.mem_univ i, by simp [hr_pos i]⟩)
      have hS1_le : |S1 / S0| ≤ M := by
        have hden : 0 < ∑ j ∈ coxRiskSet e i, r j :=
          Finset.sum_pos (fun j _ ↦ hr_pos j) ⟨i, by simp [mem_coxRiskSet_iff]⟩
        have hf : ∀ g : Fin b → ℝ,
            (∑ j : Fin b, if e i ≤ e j then g j else 0) = ∑ j ∈ coxRiskSet e i, g j := fun g ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
        have h1 : S1 / S0 = coxWeightedMean r w e i := by
          dsimp only [S1, S0]; rw [hf r, hf (fun j ↦ r j * w j),
            mul_div_mul_left _ _ (inv_ne_zero hb_pos.ne'), coxWeightedMean_apply]
        rw [h1]
        exact coxWeightedMean_abs_le (fun j ↦ (hX j).2) β_star v i (e := e)
      have hs1_le : |s1 / s0| ≤ M := by
        have h1 : s1 / s0 = coxAsympMean μ_Z β_star β_star v (e i) := by
          rw [coxAsympMean_def]
        rw [h1]; exact coxAsympMean_abs_le hC_nn hC β_star β_star v hi.1
      have hS2_le : |S2 / S0| ≤ M ^ 2 := by
        have hden : 0 < ∑ j : Fin b, if e i ≤ e j then r j else 0 :=
          Finset.sum_pos' (fun j _ ↦ by split_ifs; exacts [(hr_pos j).le, le_rfl])
            ⟨i, Finset.mem_univ i, by simp [hr_pos i]⟩
        have hnum_nn : 0 ≤ ∑ j : Fin b, if e i ≤ e j then r j * (w j) ^ 2 else 0 :=
          Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [mul_nonneg (hr_pos j).le (sq_nonneg _),
            le_rfl]
        have heq : S2 / S0 = (∑ j : Fin b, if e i ≤ e j then r j * (w j) ^ 2 else 0) /
            (∑ j : Fin b, if e i ≤ e j then r j else 0) :=
          mul_div_mul_left _ _ (inv_ne_zero hb_pos.ne')
        rw [heq, abs_of_nonneg (div_nonneg hnum_nn hden.le), div_le_iff₀ hden]
        calc ∑ j : Fin b, (if e i ≤ e j then r j * (w j) ^ 2 else 0)
            ≤ ∑ j : Fin b, (if e i ≤ e j then r j * M ^ 2 else 0) :=
              Finset.sum_le_sum fun j _ ↦ by
                split_ifs
                · exact mul_le_mul_of_nonneg_left
                    ((sq_abs (w j)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hw_le j) 2)
                      (hr_pos j).le
                · exact le_rfl
          _ = M ^ 2 * ∑ j : Fin b, (if e i ≤ e j then r j else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
      have hs2_le : |s2 / s0| ≤ M ^ 2 := by
        have hs0_pos : 0 < s0 := hc_pos.trans_le hs0_ge
        have hs2_nn : 0 ≤ s2 := by
          dsimp only [s2]; rw [coxAsympRiskTwo_def]
          exact integral_nonneg fun z ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (coxRelativeRisk_pos _ _).le) (sq_nonneg _)
        rw [abs_of_nonneg (div_nonneg hs2_nn hs0_pos.le), div_le_iff₀ hs0_pos]
        dsimp only [s2, s0]; rw [coxAsympRiskTwo_def, coxAsympRiskZero_def, ← integral_const_mul]
        have hm2 : Measurable (fun z : E ↦
            Real.exp (-(coxRelativeRisk β_star z * e i)) * coxRelativeRisk β_star z *
              inner ℝ v z ^ 2) :=
          ((Real.continuous_exp.measurable.comp
            ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
            measurable_coxRelativeRisk_score).mul
            ((continuous_const.inner continuous_id).measurable.pow_const 2)
        have hint2 : Integrable (fun z : E ↦
            Real.exp (-(coxRelativeRisk β_star z * e i)) * coxRelativeRisk β_star z *
              inner ℝ v z ^ 2) μ_Z := by
          refine Integrable.of_bound hm2.aestronglyMeasurable
            (Real.exp (‖β_star‖ * C) * M ^ 2) (hC.mono fun z hz ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (mul_pos (Real.exp_pos _) (coxRelativeRisk_pos β_star z)), abs_pow]
          have hexp1 : Real.exp (-(coxRelativeRisk β_star z * e i)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos _ _).le hi.1))
          exact mul_le_mul ((mul_le_of_le_one_left (coxRelativeRisk_pos _ _).le hexp1).trans
            (coxRelativeRisk_le_exp_of_norm_le β_star z hz))
            (pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v z).trans
              (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) 2) (by positivity) (Real.exp_pos _).le
        refine integral_mono_ae hint2
          ((integrable_coxExpWeight hC β_star β_star hi.1).const_mul (M ^ 2)) ?_
        filter_upwards [hC] with z hz
        have h1 : inner ℝ v z ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v z).trans
            (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) 2
        calc Real.exp (-(coxRelativeRisk β_star z * e i)) * coxRelativeRisk β_star z *
              inner ℝ v z ^ 2
            ≤ Real.exp (-(coxRelativeRisk β_star z * e i)) * coxRelativeRisk β_star z * M ^ 2 :=
              mul_le_mul_of_nonneg_left h1
                (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos _ _).le)
          _ = M ^ 2 * (Real.exp (-(coxRelativeRisk β_star z * e i)) * coxRelativeRisk β_star z) :=
              by ring
      have hvar := abs_var_sub_var_le hc_pos hM_nn hs0_ge hS0_pos hS1_le hs1_le hS2_le hs2_le
      rw [← hK_eq] at hvar
      have hi' : 0 ≤ (X i).1 ∧ (X i).1 ≤ τ := hi
      have hd0 : D_k 0 X i = S0 - s0 := by
        dsimp only [D_k, g_k, S0, s0, e, r]
        simp only [hi', and_self, ↓reduceIte, pow_zero, mul_one, coxAsympRiskZero_def]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
      have hd1 : D_k 1 X i = S1 - s1 := by
        dsimp only [D_k, g_k, S1, s1, e, r, w]
        simp only [hi', and_self, ↓reduceIte, pow_one, coxAsympRiskOne_def]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          split_ifs
          · rw [real_inner_comm (X j).2 v]
          · rfl
      have hd2 : D_k 2 X i = S2 - s2 := by
        dsimp only [D_k, g_k, S2, s2, e, r, w]
        simp only [hi', and_self, ↓reduceIte, coxAsympRiskTwo_def]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [real_inner_comm (X j).2 v]
        · rfl
      rwa [hd0, hd1, hd2]
    · have hi_not : e i ∉ Icc (0 : ℝ) τ := fun hm ↦ hi ⟨hm.1, hm.2⟩
      simp only [indicator_of_notMem hi_not, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, g_fn, hi, ↓reduceIte, sub_self, abs_zero]
      exact mul_nonneg hK_nn (by positivity)
  have hdiff_le : |(b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
      (fun k ↦ inner ℝ (X k).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
      (fun k ↦ (X k).1) - (b : ℝ)⁻¹ * ∑ i : Fin b, g_fn (X i).1| ≤ Q_err X := by
    calc |(b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
            (fun k ↦ inner ℝ (X k).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
            (fun k ↦ (X k).1) - (b : ℝ)⁻¹ * ∑ i : Fin b, g_fn (X i).1|
        = (b : ℝ)⁻¹ * |∑ i : Fin b,
            ((Icc (0 : ℝ) τ).indicator (fun _ ↦ (1 : ℝ)) (e i) ^ 2 *
              ((∑ j ∈ coxRiskSet e i, r j * (w j - coxWeightedMean r w e i) ^ 2) /
                (∑ j ∈ coxRiskSet e i, r j)) - g_fn (e i))| := by
            rw [coxWeightedInfo_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hb_pos),
              ← Finset.sum_sub_distrib]
      _ ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, K_lip * (|D_k 0 X i| + |D_k 1 X i| + |D_k 2 X i|) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ hterm i)) (inv_nonneg.mpr hb_pos.le)
      _ = Q_err X := by
            dsimp only [Q_err]; rw [← Finset.mul_sum]; ring
  dsimp only [err_b, L_err]
  set A := (b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
    (fun k ↦ inner ℝ (X k).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)
  set B := (b : ℝ)⁻¹ * ∑ i : Fin b, g_fn (X i).1
  have htri : |A - I_τ| ≤ |A - B| + |B - I_τ| := by
    rw [show A - I_τ = (A - B) + (B - I_τ) by ring]; exact abs_add_le _ _
  linarith

end ObservedInfoKernelHelpers
end Papers.arxiv_2603_27718
