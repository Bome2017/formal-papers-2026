module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.Symmetrization
public import PaperLib.Probability.Martingale.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Forward Martingale Concentration for Symmetrized Leave-One-Out Scores (`arXiv:2608.06363v1`)

Formalization of Lemma `lem:forward` (`\eqref{eq:forward-bound}`, lines 758–771) and its proof
(`\eqref{eq:forward-variance}`, `\eqref{eq:forward-mgf}`, `\eqref{eq:forward-prechoice}`, lines
1040–1118) from Section 3.2 of `main.tex` (`arXiv:2608.06363v1`), via
`MeasureTheory.Supermartingale.integral_freedmanProcess_le_one`.

- `Papers.arxiv_2608_06363.measureReal_sum_scoreRisk_sub_le`: forward martingale concentration
  bound (`\Cref{lem:forward}`, `\eqref{eq:forward-bound}`).

Source discrepancies: None.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2608_06363

public section

section ForwardMartingaleSetup

private def forwardPrefixFiltration {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {k : ℕ} (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := MeasurableSpace.comap
    (fun ω (i : Fin (min n (2 * k))) ↦ Z ⟨i.1, by omega⟩ ω) inferInstance
  mono' m n hmn := by
    let proj : (Fin (min n (2 * k)) → 𝒳 × ℤˣ) → (Fin (min m (2 * k)) → 𝒳 × ℤˣ) :=
      fun f (i : Fin (min m (2 * k))) ↦ f ⟨i.1, by omega⟩
    have hproj : Measurable proj := measurable_pi_iff.mpr fun (i : Fin (min m (2 * k))) ↦ by
      let idx : Fin (min n (2 * k)) := ⟨i.1, by omega⟩; exact measurable_pi_apply idx
    dsimp only
    rw [show (fun ω (i : Fin (min m (2 * k))) ↦ Z ⟨i.1, by omega⟩ ω) =
      proj ∘ (fun ω (i : Fin (min n (2 * k))) ↦ Z ⟨i.1, by omega⟩ ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' n := (measurable_pi_iff.mpr fun (i : Fin (min n (2 * k))) ↦ hZ_meas ⟨i.1, by omega⟩).comap_le

private lemma measurable_samplePrefix2k_filtration {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] {k : ℕ}
    (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i)) (r : Fin k) :
    Measurable[forwardPrefixFiltration Z hZ_meas (k + r.1)]
      (fun ω ↦ samplePrefix2k r (fun i ↦ Z i ω)) := by
  let proj : (Fin (min (k + r.1) (2 * k)) → 𝒳 × ℤˣ) → (Fin (k + r.1) → 𝒳 × ℤˣ) :=
    fun f (j : Fin (k + r.1)) ↦ f ⟨j.1, by have := r.isLt; omega⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun (j : Fin (k + r.1)) ↦
    measurable_pi_apply (⟨j.1, by have := r.isLt; omega⟩ : Fin (min (k + r.1) (2 * k)))
  have heq' : (fun ω ↦ samplePrefix2k r (fun i ↦ Z i ω)) =
      proj ∘ (fun ω (i : Fin (min (k + r.1) (2 * k))) ↦ Z ⟨i.1, by omega⟩ ω) := by
    funext ω j
    rw [samplePrefix2k_apply]
    exact congrArg (fun (idx : Fin (2 * k)) ↦ Z idx ω) (Fin.ext (val_prefixIdx2k r j))
  rw [heq']
  exact hproj.comp (comap_measurable _)

private lemma indep_heldOut_forwardPrefixFiltration {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (r : Fin k) :
    Indep (MeasurableSpace.comap (Z (heldOutIdx2k r)) inferInstance)
      (forwardPrefixFiltration Z hZ_meas (k + r.1)) μ := by
  let S : Set (Fin (2 * k)) := {i : Fin (2 * k) | i.1 < k + r.1}
  have hdisj : Disjoint ({heldOutIdx2k r} : Set (Fin (2 * k))) S := by
    rw [Set.disjoint_singleton_left]
    change ¬ (heldOutIdx2k r).1 < k + r.1
    rw [val_heldOutIdx2k]; omega
  have hle_right : forwardPrefixFiltration Z hZ_meas (k + r.1) ≤
      TauCeti.Probability.blockSigma Z S :=
    (by
      rw [@measurable_pi_iff Ω _ _ (TauCeti.Probability.blockSigma Z S)]
      exact fun i ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S)
        (by change i.1 < k + r.1; omega) :
      @Measurable Ω (Fin (min (k + r.1) (2 * k)) → 𝒳 × ℤˣ)
        (TauCeti.Probability.blockSigma Z S) inferInstance _).comap_le
  exact indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep hZ_meas hdisj)
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
      (Set.mem_singleton _)).comap_le hle_right

private lemma scoreRisk_symmLooScore_mem_Icc {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {t : ℕ} (S : Fin t → 𝒳 × ℤˣ) :
    scoreRisk P (symmLooScore d ℋ S) ∈ Set.Icc (0 : ℝ) 1 := by
  have heq : symmLooScore d ℋ (t := t) S =
      Function.uncurry (symmLooScore d ℋ (t := t)) ∘ fun x : 𝒳 ↦ (S, x) := rfl
  have hm_q : Measurable (symmLooScore d ℋ (t := t) S) := by
    rw [heq]; exact (measurable_uncurry_symmLooScore d hℋ_meas htr t).comp
      (measurable_const.prodMk measurable_id)
  exact ⟨scoreRisk_nonneg P _, scoreRisk_le_one P hm_q (symmLooScore_mem_Icc d ℋ S)⟩

private lemma measurable_scoreRisk_symmLooScore {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (t : ℕ) :
    Measurable (fun S : Fin t → 𝒳 × ℤˣ ↦ scoreRisk P (symmLooScore d ℋ S)) :=
  measurable_scoreRisk_comp P (symmLooScore d ℋ (t := t))
    (measurable_uncurry_symmLooScore d hℋ_meas htr t)

private lemma half_abs_sub_unit_mem_Icc {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (y : ℤˣ) :
    |a - ((y : ℤ) : ℝ)| / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by norm_num), abs_le]
  rcases Int.units_eq_one_or y with hz | hz <;> simp only [hz] <;>
    constructor <;> norm_num <;> linarith

private def stepExcessLoss {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {t : ℕ}
    (h : 𝒳 → ℤˣ) (p : (Fin t → 𝒳 × ℤˣ) × (𝒳 × ℤˣ)) : ℝ :=
  |symmLooScore d ℋ p.1 p.2.1 - ((p.2.2 : ℤ) : ℝ)| / 2 -
    (if h p.2.1 ≠ p.2.2 then (1 : ℝ) else 0)

private lemma seqExcessLoss_eq_stepExcessLoss {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ))
    {k : ℕ} (r : Fin k) (Z : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    seqExcessLoss d ℋ r Z h = stepExcessLoss d ℋ h (samplePrefix2k r Z, Z (heldOutIdx2k r)) := by
  rw [seqExcessLoss_def]; rfl

private lemma measurable_unitsIntCast_real : Measurable (fun y : ℤˣ ↦ ((y : ℤ) : ℝ)) := by
  rw [show (fun y : ℤˣ ↦ ((y : ℤ) : ℝ)) = fun y ↦ if y = 1 then (1 : ℝ) else -1 from
    funext fun y ↦ by rcases Int.units_eq_one_or y with rfl | rfl <;> norm_num]
  exact Measurable.ite ((measurable_units_int_iff (id : ℤˣ → ℤˣ)).mp measurable_id)
    measurable_const measurable_const

private lemma measurable_stepExcessLoss {𝒳 : Type*} [MeasurableSpace 𝒳] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (t : ℕ) {h : 𝒳 → ℤˣ} (hh : Measurable h) :
    Measurable (stepExcessLoss d ℋ (t := t) h) := by
  have hscore : Measurable (fun p : (Fin t → 𝒳 × ℤˣ) × (𝒳 × ℤˣ) ↦
      Function.uncurry (symmLooScore d ℋ (t := t)) (p.1, p.2.1)) :=
    (measurable_uncurry_symmLooScore d hℋ_meas htr t).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact ((continuous_abs.measurable.comp
      (hscore.sub (measurable_unitsIntCast_real.comp
        (measurable_snd.comp measurable_snd)))).div_const 2).sub
    (Measurable.ite (measurableSet_units_int_ne (hh.comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd)) measurable_const measurable_const)

private lemma stepExcessLoss_mem_Icc {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {t : ℕ}
    (h : 𝒳 → ℤˣ) (p : (Fin t → 𝒳 × ℤˣ) × (𝒳 × ℤˣ)) :
    stepExcessLoss d ℋ h p ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [stepExcessLoss]
  have hq := symmLooScore_mem_Icc d ℋ p.1 p.2.1
  have habs := half_abs_sub_unit_mem_Icc hq.1 hq.2 p.2.2
  split_ifs <;> constructor <;> linarith [habs.1, habs.2]

private lemma integrable_half_abs_and_ind {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {t : ℕ} (S : Fin t → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh : Measurable h) :
    Integrable (fun z : 𝒳 × ℤˣ ↦ |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| / 2) P ∧
      Integrable (fun z : 𝒳 × ℤˣ ↦ if h z.1 ≠ z.2 then (1 : ℝ) else 0) P := by
  have hm_step : Measurable (fun z : 𝒳 × ℤˣ ↦ stepExcessLoss d ℋ h (S, z)) :=
    (measurable_stepExcessLoss d hℋ_meas htr t hh).comp (measurable_const.prodMk measurable_id)
  have hm_ind : Measurable (fun z : 𝒳 × ℤˣ ↦ if h z.1 ≠ z.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_units_int_ne (hh.comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  have hm_abs : Measurable (fun z : 𝒳 × ℤˣ ↦ |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| / 2) := by
    rw [show (fun z : 𝒳 × ℤˣ ↦ |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| / 2) =
      fun z ↦ stepExcessLoss d ℋ h (S, z) + (if h z.1 ≠ z.2 then (1 : ℝ) else 0) from
      funext fun _ ↦ by dsimp only [stepExcessLoss]; ring]
    exact hm_step.add hm_ind
  refine ⟨Integrable.of_bound hm_abs.aestronglyMeasurable 1 (ae_of_all P fun z ↦ ?_),
    Integrable.of_bound hm_ind.aestronglyMeasurable 1
      (ae_of_all P fun z ↦ by split_ifs <;> norm_num)⟩
  have hq := symmLooScore_mem_Icc d ℋ S z.1
  have habs := half_abs_sub_unit_mem_Icc hq.1 hq.2 z.2
  rw [Real.norm_eq_abs, abs_of_nonneg habs.1]; exact habs.2

private lemma integral_stepExcessLoss {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {t : ℕ} (S : Fin t → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh : Measurable h) :
    ∫ z : 𝒳 × ℤˣ, stepExcessLoss d ℋ h (S, z) ∂P =
      scoreRisk P (symmLooScore d ℋ S) - binaryRisk P h := by
  obtain ⟨hint_abs, hint_ind⟩ := integrable_half_abs_and_ind P d hℋ_meas htr S hh
  have hsub : ∀ z : 𝒳 × ℤˣ, stepExcessLoss d ℋ h (S, z) =
      |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| / 2 -
        (if h z.1 ≠ z.2 then (1 : ℝ) else 0) := fun _ ↦ rfl
  simp_rw [hsub]; rw [integral_sub hint_abs hint_ind, ← binaryRisk_eq_integral P hh]
  congr 1
  simp_rw [show ∀ z : 𝒳 × ℤˣ, |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| / 2 =
    (1 / 2 : ℝ) * |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| from fun _ ↦ by ring]
  rw [integral_const_mul, scoreRisk_def]

private lemma integral_sq_sub_mean_le_add {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {t : ℕ} (S : Fin t → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh : Measurable h) :
    ∫ z : 𝒳 × ℤˣ,
      ((scoreRisk P (symmLooScore d ℋ S) - binaryRisk P h) -
        stepExcessLoss d ℋ h (S, z)) ^ 2 ∂P ≤
      (scoreRisk P (symmLooScore d ℋ S) - binaryRisk P h) + 2 * binaryRisk P h := by
  let a : (𝒳 × ℤˣ) → ℝ := fun z ↦ |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| / 2
  let b : (𝒳 × ℤˣ) → ℝ := fun z ↦ if h z.1 ≠ z.2 then (1 : ℝ) else 0
  let D : (𝒳 × ℤˣ) → ℝ := fun z ↦ stepExcessLoss d ℋ h (S, z)
  let m : ℝ := scoreRisk P (symmLooScore d ℋ S) - binaryRisk P h
  obtain ⟨hint_a, hint_b⟩ := integrable_half_abs_and_ind P d hℋ_meas htr S hh
  have hm_D : Measurable D :=
    (measurable_stepExcessLoss d hℋ_meas htr t hh).comp (measurable_const.prodMk measurable_id)
  have hint_D : Integrable D P := Integrable.of_bound hm_D.aestronglyMeasurable 1
    (ae_of_all P fun z ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact stepExcessLoss_mem_Icc d ℋ h (S, z))
  have hint_D2 : Integrable (fun z ↦ D z ^ 2) P :=
    Integrable.of_bound (hm_D.pow_const 2).aestronglyMeasurable 1 (ae_of_all P fun z ↦ by
      have hDz := stepExcessLoss_mem_Icc d ℋ h (S, z)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hDz.1, hDz.2])
  have hvar : ∫ z, (m - D z) ^ 2 ∂P ≤ ∫ z, D z ^ 2 ∂P := by
    have hsub_int : Integrable (fun z ↦ D z ^ 2 - 2 * m * D z) P :=
      hint_D2.sub (hint_D.const_mul (2 * m))
    rw [show (fun z ↦ (m - D z) ^ 2) = fun z ↦ (D z ^ 2 - 2 * m * D z) + m ^ 2 from
        funext fun _ ↦ by ring,
      integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hint_D2 (hint_D.const_mul (2 * m)), integral_const_mul,
      integral_stepExcessLoss P d hℋ_meas htr S hh, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg m]
  have hpt_sq : ∀ z, D z ^ 2 ≤ a z + b z := fun z ↦ by
    have hq := symmLooScore_mem_Icc d ℋ S z.1
    have habs := half_abs_sub_unit_mem_Icc hq.1 hq.2 z.2
    change (a z - b z) ^ 2 ≤ a z + b z
    dsimp only [a, b]; split_ifs <;> nlinarith [habs.1, habs.2]
  have hint_a_eq : ∫ z, a z ∂P = scoreRisk P (symmLooScore d ℋ S) := by
    simp_rw [show ∀ z, a z = (1 / 2 : ℝ) * |symmLooScore d ℋ S z.1 - ((z.2 : ℤ) : ℝ)| from
      fun _ ↦ by dsimp only [a]; ring]
    rw [integral_const_mul, scoreRisk_def]
  calc
    ∫ z, (m - D z) ^ 2 ∂P ≤ ∫ z, D z ^ 2 ∂P := hvar
    _ ≤ ∫ z, (a z + b z) ∂P := integral_mono hint_D2 (hint_a.add hint_b) hpt_sq
    _ = ∫ z, a z ∂P + ∫ z, b z ∂P := integral_add hint_a hint_b
    _ = m + 2 * binaryRisk P h := by
        rw [hint_a_eq, (binaryRisk_eq_integral P hh).symm]; dsimp only [m]; ring

private lemma sum_range_two_mul_shift {k : ℕ} (f : ℕ → ℝ) (hf0 : ∀ m < k, f m = 0) :
    ∑ m ∈ Finset.range (2 * k), f m = ∑ r : Fin k, f (k + r.1) := by
  have hsplit : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (2 * k)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_range] at hm1; simp only [Finset.mem_Ico] at hm2; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_eq_zero fun m hm ↦ hf0 m (Finset.mem_range.mp hm), zero_add]
  refine Finset.sum_bij (fun m hm ↦ (⟨m - k, by
      simp only [Finset.mem_Ico] at hm; omega⟩ : Fin k)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Ico] at hm₁ hm₂
    have hval := congrArg Fin.val heq; dsimp only at hval; omega
  · intro r _
    exact ⟨k + r.1, Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩, Fin.ext (by simp)⟩
  · intro m hm; simp only [Finset.mem_Ico] at hm; dsimp only
    exact congrArg f (by omega)

private def forwardStep {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (h : 𝒳 → ℤˣ) (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (n : ℕ) (ω : Ω) : ℝ :=
  if hn : k ≤ n ∧ n < 2 * k then
    let r : Fin k := ⟨n - k, by omega⟩
    (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) -
      seqExcessLoss d ℋ r (fun i ↦ Z i ω) h
  else 0

private lemma forwardStep_add {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (h : 𝒳 → ℤˣ) (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (r : Fin k) (ω : Ω) :
    forwardStep P d ℋ h Z (k + r.1) ω =
      (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) -
        seqExcessLoss d ℋ r (fun i ↦ Z i ω) h := by
  have hk_lt : k + r.1 < 2 * k := by have := r.isLt; omega
  dsimp only [forwardStep]
  split_ifs with hcond
  · exact congrArg (fun r' : Fin k ↦
      (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r' (fun i ↦ Z i ω))) - binaryRisk P h) -
        seqExcessLoss d ℋ r' (fun i ↦ Z i ω) h) (Fin.ext (by simp))
  · exact absurd ⟨Nat.le_add_right k r.1, hk_lt⟩ hcond

private def forwardMartingale {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (h : 𝒳 → ℤˣ) (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range n, forwardStep P d ℋ h Z m ω

private lemma forwardMartingale_two_mul {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) (k : ℕ)
    (h : 𝒳 → ℤˣ) (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (ω : Ω) :
    forwardMartingale P d ℋ h Z (2 * k) ω =
      (∑ r : Fin k,
        (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h)) -
      (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i ω) h) := by
  rw [forwardMartingale, ← Finset.sum_sub_distrib, sum_range_two_mul_shift _ fun m hm ↦ by
    dsimp only [forwardStep]; exact dite_eq_right fun h' ↦ absurd h' (by omega)]
  exact Finset.sum_congr rfl fun r _ ↦ forwardStep_add P d ℋ h Z r ω

private lemma abs_forwardStep_le_two {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {k : ℕ} (h : 𝒳 → ℤˣ) (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (n : ℕ) (ω : Ω) :
    |forwardStep P d ℋ h Z n ω| ≤ 2 := by
  dsimp only [forwardStep]
  split_ifs with hn
  · set r : Fin k := ⟨n - k, by omega⟩
    have hq := scoreRisk_symmLooScore_mem_Icc P d hℋ_meas htr (samplePrefix2k r (fun i ↦ Z i ω))
    have hh0 := binaryRisk_nonneg P h; have hh1 := binaryRisk_le_one P h
    have hΔ := seqExcessLoss_mem_Icc d ℋ r (fun i ↦ Z i ω) h
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2, hΔ.1, hΔ.2]
  · norm_num

private lemma stronglyAdapted_forwardMartingale {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (d : ℕ) {ℋ : Set (𝒳 → ℤˣ)}
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {k : ℕ} {h : 𝒳 → ℤˣ} (hh : Measurable h)
    (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i)) :
    StronglyAdapted (forwardPrefixFiltration Z hZ_meas) (forwardMartingale P d ℋ h Z) := by
  let ℱ := forwardPrefixFiltration Z hZ_meas
  intro n
  induction n with
  | zero =>
    rw [show forwardMartingale P d ℋ h Z 0 = 0 by ext ω; simp [forwardMartingale]]
    exact stronglyMeasurable_zero
  | succ n ih =>
    rw [show forwardMartingale P d ℋ h Z (n + 1) =
        forwardMartingale P d ℋ h Z n + forwardStep P d ℋ h Z n from
      funext fun ω ↦ by simp [forwardMartingale, Finset.sum_range_succ]]
    refine (ih.mono (ℱ.mono (Nat.le_succ n))).add ?_
    by_cases hn : k ≤ n ∧ n < 2 * k
    · set r : Fin k := ⟨n - k, by omega⟩
      have hn_eq : k + r.1 = n := by dsimp only [r]; omega
      let Xr : Ω → (Fin (k + r.1) → 𝒳 × ℤˣ) := fun ω ↦ samplePrefix2k r (fun i ↦ Z i ω)
      let riskTerm : Ω → ℝ := fun ω ↦ scoreRisk P (symmLooScore d ℋ (Xr ω)) - binaryRisk P h
      let Δr : Ω → ℝ := fun ω ↦ stepExcessLoss d ℋ h (Xr ω, Z (heldOutIdx2k r) ω)
      have hstep_eq : forwardStep P d ℋ h Z n = riskTerm - Δr := by
        rw [congrArg (forwardStep P d ℋ h Z) hn_eq.symm]
        refine funext fun ω ↦ ?_
        rw [forwardStep_add, seqExcessLoss_eq_stepExcessLoss]; rfl
      rw [hstep_eq]
      have hpref : Measurable[ℱ (n + 1)] Xr := by
        have hm0 : Measurable[ℱ n] Xr := by
          rw [← congrArg ℱ hn_eq]; exact measurable_samplePrefix2k_filtration Z hZ_meas r
        exact hm0.mono (ℱ.mono (Nat.le_succ n)) le_rfl
      have hheld : Measurable[ℱ (n + 1)] (Z (heldOutIdx2k r)) := by
        let proj : (Fin (min (n + 1) (2 * k)) → 𝒳 × ℤˣ) → 𝒳 × ℤˣ :=
          fun f ↦ f ⟨k + r.1, by omega⟩
        have hproj : Measurable proj := by
          let idx : Fin (min (n + 1) (2 * k)) := ⟨k + r.1, by omega⟩
          exact measurable_pi_apply idx
        have heq_held' : Z (heldOutIdx2k r) =
            proj ∘ (fun ω (i : Fin (min (n + 1) (2 * k))) ↦ Z ⟨i.1, by omega⟩ ω) := by
          funext ω
          exact congrArg (fun idx ↦ Z idx ω) (Fin.ext (val_heldOutIdx2k r))
        rw [heq_held']
        exact hproj.comp (comap_measurable _)
      have hrisk : Measurable[ℱ (n + 1)] riskTerm :=
        ((measurable_scoreRisk_symmLooScore P d hℋ_meas htr (k + r.1)).comp hpref).sub
          measurable_const
      have hstep : Measurable[ℱ (n + 1)] Δr :=
        (measurable_stepExcessLoss d hℋ_meas htr (k + r.1) hh).comp (hpref.prodMk hheld)
      exact (hrisk.sub hstep).stronglyMeasurable
    · rw [show forwardStep P d ℋ h Z n = 0 from
        funext fun ω ↦ by dsimp only [forwardStep]; exact dite_eq_right fun h' ↦ absurd h' hn]
      exact stronglyMeasurable_zero

private lemma memLp_forwardMartingale {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (d : ℕ) {ℋ : Set (𝒳 → ℤˣ)}
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {k : ℕ} {h : 𝒳 → ℤˣ} (hh : Measurable h)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i)) (n : ℕ) :
    MemLp (forwardMartingale P d ℋ h Z n) 2 μ := by
  let ℱ := forwardPrefixFiltration Z hZ_meas
  refine MemLp.of_bound
    ((stronglyAdapted_forwardMartingale P d hℋ_meas htr hh Z hZ_meas n).mono
      (ℱ.le n)).aestronglyMeasurable ((n : ℝ) * 2) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, forwardMartingale]
  calc
    |∑ m ∈ Finset.range n, forwardStep P d ℋ h Z m ω|
        ≤ ∑ m ∈ Finset.range n, |forwardStep P d ℋ h Z m ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range n, (2 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ abs_forwardStep_le_two P d hℋ_meas htr h Z m ω
    _ = (n : ℝ) * 2 := by simp

private lemma condExp_forwardStep_and_sq {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (d : ℕ) {ℋ : Set (𝒳 → ℤˣ)}
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {k : ℕ} {h : 𝒳 → ℤˣ} (hh : Measurable h)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, μ.map (Z i) = P) (r : Fin k) :
    let ℱ := forwardPrefixFiltration Z hZ_meas
    let ξ : Ω → ℝ := fun ω ↦
      (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) -
        seqExcessLoss d ℋ r (fun i ↦ Z i ω) h
    μ[ξ | ℱ (k + r.1)] =ᵐ[μ] 0 ∧
      μ[fun ω ↦ ξ ω ^ 2 | ℱ (k + r.1)] ≤ᵐ[μ]
        fun ω ↦
          (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) +
            2 * binaryRisk P h := by
  intro ℱ ξ
  let Xr : Ω → (Fin (k + r.1) → 𝒳 × ℤˣ) := fun ω ↦ samplePrefix2k r (fun i ↦ Z i ω)
  let Yr : Ω → 𝒳 × ℤˣ := Z (heldOutIdx2k r)
  have hXr : Measurable[ℱ (k + r.1)] Xr := measurable_samplePrefix2k_filtration Z hZ_meas r
  have hYr : Measurable Yr := hZ_meas (heldOutIdx2k r)
  have hindep : Indep (MeasurableSpace.comap Yr inferInstance) (ℱ (k + r.1)) μ :=
    indep_heldOut_forwardPrefixFiltration hZ_meas hZ_indep r
  have hlaw : μ.map Yr = P := hZ_law (heldOutIdx2k r)
  let riskTerm : Ω → ℝ := fun ω ↦ scoreRisk P (symmLooScore d ℋ (Xr ω)) - binaryRisk P h
  let Δr : Ω → ℝ := fun ω ↦ stepExcessLoss d ℋ h (Xr ω, Yr ω)
  have hξ_eq : ξ = riskTerm - Δr := funext fun ω ↦ by
    dsimp only [ξ, riskTerm, Δr, Xr, Yr]; rw [seqExcessLoss_eq_stepExcessLoss]; rfl
  have hrisk_meas : Measurable[ℱ (k + r.1)] riskTerm :=
    ((measurable_scoreRisk_symmLooScore P d hℋ_meas htr (k + r.1)).comp hXr).sub measurable_const
  have hrisk_bdd : ∀ ω, |riskTerm ω| ≤ 2 := fun ω ↦ by
    have hq := scoreRisk_symmLooScore_mem_Icc P d hℋ_meas htr (Xr ω)
    have hh0 := binaryRisk_nonneg P h; have hh1 := binaryRisk_le_one P h
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
  have hrisk_int : Integrable riskTerm μ :=
    Integrable.of_bound (hrisk_meas.mono (ℱ.le (k + r.1)) le_rfl).aestronglyMeasurable
      2 (ae_of_all μ hrisk_bdd)
  have hf1_meas : Measurable (stepExcessLoss d ℋ (t := k + r.1) h) :=
    measurable_stepExcessLoss d hℋ_meas htr (k + r.1) hh
  have hΔ_meas : Measurable Δr :=
    hf1_meas.comp ((hXr.mono (ℱ.le (k + r.1)) le_rfl).prodMk hYr)
  have hΔ_int : Integrable Δr μ := Integrable.of_bound hΔ_meas.aestronglyMeasurable 1
    (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs, abs_le]; exact stepExcessLoss_mem_Icc d ℋ h _)
  have hcond_Δ : μ[Δr | ℱ (k + r.1)] =ᵐ[μ] riskTerm := by
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le (k + r.1)) hXr hYr hindep hf1_meas.stronglyMeasurable hΔ_int
    filter_upwards [hce] with ω hω
    rw [hω, hlaw]; exact integral_stepExcessLoss P d hℋ_meas htr (Xr ω) hh
  have hcond_risk : μ[riskTerm | ℱ (k + r.1)] = riskTerm :=
    condExp_of_stronglyMeasurable (ℱ.le (k + r.1)) hrisk_meas.stronglyMeasurable hrisk_int
  refine ⟨?_, ?_⟩
  · rw [hξ_eq]
    filter_upwards [condExp_sub hrisk_int hΔ_int (ℱ (k + r.1)), hcond_Δ] with ω hsub hΔω
    rw [hsub, Pi.sub_apply, hcond_risk, hΔω, sub_self]; rfl
  · let f2 : (Fin (k + r.1) → 𝒳 × ℤˣ) × (𝒳 × ℤˣ) → ℝ := fun p ↦
      ((scoreRisk P (symmLooScore d ℋ p.1) - binaryRisk P h) -
        stepExcessLoss d ℋ (t := k + r.1) h p) ^ 2
    have hf2_meas : Measurable f2 :=
      (((measurable_scoreRisk_symmLooScore P d hℋ_meas htr (k + r.1)).comp measurable_fst).sub
        measurable_const |>.sub hf1_meas).pow_const 2
    have hξ2_eq : (fun ω ↦ ξ ω ^ 2) = fun ω ↦ f2 (Xr ω, Yr ω) := funext fun ω ↦ by
      rw [hξ_eq]; rfl
    have hξ2_int : Integrable (fun ω ↦ f2 (Xr ω, Yr ω)) μ := by
      refine Integrable.of_bound ((hrisk_meas.mono (ℱ.le (k + r.1)) le_rfl).sub
        hΔ_meas |>.pow_const 2).aestronglyMeasurable 9 (ae_of_all μ fun ω ↦ ?_)
      have h1 := hrisk_bdd ω
      have h2 : -1 ≤ Δr ω ∧ Δr ω ≤ 1 := stepExcessLoss_mem_Icc d ℋ h (Xr ω, Yr ω)
      have habs : |riskTerm ω - Δr ω| ≤ 3 := by
        rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      change ‖(riskTerm ω - Δr ω) ^ 2‖ ≤ 9
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (riskTerm ω - Δr ω)]
    rw [hξ2_eq]
    have hce2 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le (k + r.1)) hXr hYr hindep hf2_meas.stronglyMeasurable hξ2_int
    filter_upwards [hce2] with ω hω
    rw [hω, hlaw]; exact integral_sq_sub_mean_le_add P d hℋ_meas htr (Xr ω) hh

private lemma supermartingale_and_quadVar_forwardMartingale {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (d : ℕ) {ℋ : Set (𝒳 → ℤˣ)}
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {k : ℕ} {h : 𝒳 → ℤˣ} (hh : Measurable h)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, μ.map (Z i) = P) :
    let ℱ := forwardPrefixFiltration Z hZ_meas
    let M := forwardMartingale P d ℋ h Z
    Supermartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, predictableQuadVariation M ℱ μ (2 * k) ω ≤
        (∑ r : Fin k,
          (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h)) +
          2 * (k : ℝ) * binaryRisk P h := by
  intro ℱ M
  have hadp := stronglyAdapted_forwardMartingale P d hℋ_meas htr hh Z hZ_meas
  have hint : ∀ n, Integrable (M n) μ :=
    fun n ↦ (memLp_forwardMartingale P d hℋ_meas htr hh Z hZ_meas n).integrable one_le_two
  have hstep_props : ∀ r : Fin k,
      μ[forwardStep P d ℋ h Z (k + r.1) | ℱ (k + r.1)] =ᵐ[μ] 0 ∧
        μ[fun ω ↦ ‖forwardStep P d ℋ h Z (k + r.1) ω‖ ^ 2 | ℱ (k + r.1)] ≤ᵐ[μ]
          fun ω ↦
            (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) +
              2 * binaryRisk P h := by
    intro r
    rw [funext (forwardStep_add P d ℋ h Z r), show (fun ω ↦
        ‖(scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) -
          seqExcessLoss d ℋ r (fun i ↦ Z i ω) h‖ ^ 2) =
        fun ω ↦ ((scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) -
          binaryRisk P h) - seqExcessLoss d ℋ r (fun i ↦ Z i ω) h) ^ 2 from
      funext fun _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
    exact condExp_forwardStep_and_sq P d hℋ_meas htr hh Z hZ_meas hZ_indep hZ_law r
  refine ⟨supermartingale_nat hadp hint fun n ↦ ?_, ?_⟩
  · have hce_sub : μ[M (n + 1) - M n | ℱ n] =ᵐ[μ] 0 := by
      rw [show M (n + 1) - M n = forwardStep P d ℋ h Z n from
        funext fun ω ↦ by simp [M, forwardMartingale, Finset.sum_range_succ]]
      by_cases hn : k ≤ n ∧ n < 2 * k
      · set r : Fin k := ⟨n - k, by omega⟩
        rw [← (show k + r.1 = n by dsimp only [r]; omega)]; exact (hstep_props r).1
      · rw [show forwardStep P d ℋ h Z n = 0 from
          funext fun ω ↦ by dsimp only [forwardStep]; exact dite_eq_right fun h' ↦ absurd h' hn,
          condExp_zero]
    have hMn_ce : μ[M n | ℱ n] = M n :=
      condExp_of_stronglyMeasurable (ℱ.le n) (hadp n) (hint n)
    filter_upwards [condExp_sub (hint (n + 1)) (hint n) (ℱ n), hce_sub] with ω h1 h2
    have h1' : μ[M (n + 1) - M n | ℱ n] ω = μ[M (n + 1) | ℱ n] ω - μ[M n | ℱ n] ω := h1
    rw [h1', hMn_ce, Pi.zero_apply] at h2; linarith
  · filter_upwards [ae_all_iff.mpr fun r ↦ (hstep_props r).2] with ω hω
    have hpqv : predictableQuadVariation M ℱ μ (2 * k) ω =
        ∑ n ∈ Finset.range (2 * k),
          μ[fun ω' ↦ ‖forwardStep P d ℋ h Z n ω'‖ ^ 2 | ℱ n] ω := by
      rw [predictableQuadVariation_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show (fun ω' ↦ ‖M (n + 1) ω' - M n ω'‖ ^ 2) =
        fun ω' ↦ ‖forwardStep P d ℋ h Z n ω'‖ ^ 2 from
        funext fun ω' ↦ by simp [M, forwardMartingale, Finset.sum_range_succ]]
    rw [hpqv, sum_range_two_mul_shift _ fun n hn ↦ by
      rw [show (fun ω' ↦ ‖forwardStep P d ℋ h Z n ω'‖ ^ 2) = 0 from
        funext fun ω' ↦ by
          dsimp only [forwardStep]; rw [dite_eq_right fun h' ↦ absurd h' (by omega)]; norm_num,
        condExp_zero, Pi.zero_apply]]
    calc
      ∑ r : Fin k, μ[fun ω' ↦ ‖forwardStep P d ℋ h Z (k + r.1) ω'‖ ^ 2 | ℱ (k + r.1)] ω
          ≤ ∑ r : Fin k,
              ((scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) -
                binaryRisk P h) + 2 * binaryRisk P h) := Finset.sum_le_sum fun r _ ↦ hω r
      _ = (∑ r : Fin k,
            (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h)) +
            2 * (k : ℝ) * binaryRisk P h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring

end ForwardMartingaleSetup

section ForwardConcentration

private lemma forward_algebra_step {A B L k' logInvDelta lam : ℝ}
    (hk' : 0 < k') (hL : 0 ≤ L) (hlog : 0 ≤ logInvDelta)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hmgf : A - B ≤ (lam / (2 * (1 - 2 * lam / 3))) * (A + 2 * k' * L) + logInvDelta / lam) :
    k'⁻¹ * A ≤ 2 * k'⁻¹ * max B 0 + 3 * lam * L + 2 * logInvDelta / (lam * k') := by
  set c : ℝ := lam / (2 * (1 - 2 * lam / 3))
  have hden_pos : 0 < 2 * (1 - 2 * lam / 3) := by linarith
  have hc_le_half : c ≤ 1 / 2 := by
    dsimp only [c]; rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
  have hc_le_three_quarters : c ≤ (3 / 4) * lam := by
    dsimp only [c]; rw [div_le_iff₀ hden_pos]; nlinarith
  have h1mc_ge : 1 / 2 ≤ 1 - c := by linarith
  have hcL : c * (2 * k' * L) ≤ (3 / 2) * lam * k' * L :=
    (mul_le_mul_of_nonneg_right hc_le_three_quarters (by positivity)).trans_eq (by ring)
  let R : ℝ := max B 0 + (3 / 2) * lam * k' * L + logInvDelta / lam
  have hR_nn : 0 ≤ R := by
    dsimp only [R]; have := le_max_right B 0; have : 0 ≤ (3 / 2) * lam * k' * L := by positivity
    have : 0 ≤ logInvDelta / lam := div_nonneg hlog hlam0.le; linarith
  have hlin : (1 - c) * A ≤ R := by have := le_max_left B 0; dsimp only [R]; linarith
  have hA_le : A ≤ 2 * R := by
    have hmul : (1 / 2) * A ≤ R := by
      by_cases hA : 0 ≤ A
      · exact (mul_le_mul_of_nonneg_right h1mc_ge hA).trans hlin
      · push Not at hA; linarith
    linarith
  calc
    k'⁻¹ * A ≤ k'⁻¹ * (2 * R) := mul_le_mul_of_nonneg_left hA_le (inv_nonneg.mpr hk'.le)
    _ = 2 * k'⁻¹ * max B 0 + 3 * lam * L + 2 * logInvDelta / (lam * k') := by
        dsimp only [R]; field_simp [hk'.ne', hlam0.ne']

private lemma forward_param_opt {L k' logInvDelta : ℝ}
    (hL : 0 ≤ L) (hk' : 0 < k') (hlog1 : 1 ≤ logInvDelta) :
    let lam : ℝ := if 0 < L then min (1 / 2) (√(logInvDelta / (k' * L))) else 1 / 2
    0 < lam ∧ lam ≤ 1 / 2 ∧
      3 * lam * L + 2 * logInvDelta / (lam * k') ≤
        5 * √(L * logInvDelta / k') + 10 * logInvDelta / k' := by
  intro lam
  have hlog_pos : 0 < logInvDelta := by linarith
  have hsqrt_nn : 0 ≤ 5 * √(L * logInvDelta / k') := by positivity
  have h10_nn : 0 ≤ 10 * logInvDelta / k' := by positivity
  by_cases hL_pos : 0 < L
  · have hlam_eq : lam = min (1 / 2) (√(logInvDelta / (k' * L))) := by simp [lam, hL_pos]
    have hrad_pos : 0 < logInvDelta / (k' * L) := div_pos hlog_pos (mul_pos hk' hL_pos)
    have hsqrt_pos : 0 < √(logInvDelta / (k' * L)) := Real.sqrt_pos.mpr hrad_pos
    have hlam_pos : 0 < lam := by rw [hlam_eq]; exact lt_min (by norm_num) hsqrt_pos
    have hlam_le : lam ≤ 1 / 2 := by rw [hlam_eq]; exact min_le_left _ _
    refine ⟨hlam_pos, hlam_le, ?_⟩
    by_cases hcase : √(logInvDelta / (k' * L)) ≤ 1 / 2
    · have hlam_sqrt : lam = √(logInvDelta / (k' * L)) := by rw [hlam_eq]; exact min_eq_right hcase
      have hterm1 : lam * L = √(L * logInvDelta / k') := by
        calc
          lam * L = √(logInvDelta / (k' * L)) * √(L ^ 2) := by rw [hlam_sqrt, Real.sqrt_sq hL]
          _ = √((logInvDelta / (k' * L)) * L ^ 2) := (Real.sqrt_mul hrad_pos.le _).symm
          _ = √(L * logInvDelta / k') := by congr 1; field_simp [hk'.ne', hL_pos.ne']
      have hterm2 : logInvDelta / (lam * k') = √(L * logInvDelta / k') := by
        rw [← Real.sqrt_sq (div_nonneg hlog_pos.le (mul_nonneg hlam_pos.le hk'.le))]
        congr 1; rw [div_pow, mul_pow, hlam_sqrt, Real.sq_sqrt hrad_pos.le]
        field_simp [hk'.ne', hL_pos.ne']
      have h2 : 2 * logInvDelta / (lam * k') = 2 * √(L * logInvDelta / k') := by
        rw [← hterm2]; ring
      linarith
    · push Not at hcase
      have hlam_half : lam = 1 / 2 := by rw [hlam_eq]; exact min_eq_left hcase.le
      have hsq_lt : (1 / 2 : ℝ) ^ 2 < logInvDelta / (k' * L) := by
        rw [← Real.sq_sqrt hrad_pos.le]
        exact sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num), abs_of_pos hsqrt_pos]; exact hcase)
      have hL_le : L ≤ 4 * logInvDelta / k' := by
        have hmul := (lt_div_iff₀ (mul_pos hk' hL_pos)).mp hsq_lt; rw [le_div_iff₀ hk']; linarith
      rw [hlam_half]
      have hsimp : 3 * (1 / 2 : ℝ) * L + 2 * logInvDelta / ((1 / 2 : ℝ) * k') =
          (3 / 2) * L + 4 * logInvDelta / k' := by field_simp [hk'.ne']; ring
      have h10_split : 10 * logInvDelta / k' =
          (3 / 2) * (4 * logInvDelta / k') + 4 * logInvDelta / k' := by ring
      linarith
  · have hL_eq : L = 0 := le_antisymm (not_lt.mp hL_pos) hL
    have hlam_half : lam = 1 / 2 := by simp [lam, hL_pos]
    rw [hlam_half, hL_eq]
    refine ⟨by norm_num, le_rfl, ?_⟩
    have hsimp : 3 * (1 / 2 : ℝ) * 0 + 2 * logInvDelta / ((1 / 2 : ℝ) * k') =
        4 * logInvDelta / k' := by field_simp [hk'.ne']; ring
    have h4_10 : 4 * logInvDelta / k' + 6 * logInvDelta / k' = 10 * logInvDelta / k' := by ring
    have h6_nn : 0 ≤ 6 * logInvDelta / k' := by positivity
    have h0_nn : 0 ≤ 5 * √((0 : ℝ) * logInvDelta / k') := by positivity
    linarith

/-- **Forward martingale concentration bound (`\Cref{lem:forward}`, `\eqref{eq:forward-bound}`)**:
for an i.i.d. sample $Z_1, \ldots, Z_{2k} \sim P$, a measurable binary class $\mathcal{H}$ with
countable trace, a measurable hypothesis $h$, and confidence $0 < \delta \le 1/3$, with probability
at least $1 - \delta$, $k^{-1} \sum_{t=k}^{2k-1} (L(q_t) - L(h)) \le
2 k^{-1} \max(\sum_{m=k+1}^{2k} \Delta_{m, h}, 0) + 5\sqrt{L(h)\log(1/\delta)/k}
+ 10\log(1/\delta)/k$. -/
theorem measureReal_sum_scoreRisk_sub_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    (d : ℕ) {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h)
    (htr : HasCountableTrace ℋ)
    {k : ℕ} (hk : 1 ≤ k) {h : 𝒳 → ℤˣ} (hh : Measurable h)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, μ.map (Z i) = P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    1 - δ ≤ μ.real {ω |
      (k : ℝ)⁻¹ * ∑ r : Fin k,
        (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) ≤
        2 * (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i ω) h) 0 +
          5 * √(binaryRisk P h * Real.log (1 / δ) / k) +
          10 * Real.log (1 / δ) / k} := by
  let ℱ := forwardPrefixFiltration Z hZ_meas
  let M := forwardMartingale P d ℋ h Z
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog1 : 1 ≤ Real.log (1 / δ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  let lam : ℝ := if 0 < binaryRisk P h then
    min (1 / 2) (√(Real.log (1 / δ) / ((k : ℝ) * binaryRisk P h))) else 1 / 2
  obtain ⟨hlam_pos, hlam_le_half, hopt⟩ := forward_param_opt (binaryRisk_nonneg P h) hk_pos hlog1
  have hlam2_lt3 : lam * 2 < 3 := by linarith
  obtain ⟨hM_super, hV_ae⟩ :=
    supermartingale_and_quadVar_forwardMartingale P d hℋ_meas htr hh Z hZ_meas hZ_indep hZ_law
  have hM0 : M 0 =ᵐ[μ] 0 := ae_of_all μ fun ω ↦ by simp [M, forwardMartingale]
  have hL2 := memLp_forwardMartingale P d hℋ_meas htr hh Z hZ_meas (μ := μ)
  have hb_inc : ∀ n, ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ≤ 2 := fun n ↦ ae_of_all μ fun ω ↦ by
    rw [show M (n + 1) ω - M n ω = forwardStep P d ℋ h Z n ω by
      simp [M, forwardMartingale, Finset.sum_range_succ]]
    exact (le_abs_self _).trans (abs_forwardStep_le_two P d hℋ_meas htr h Z n ω)
  have hZ_super := hM_super.freedmanProcess hM0 hL2 zero_le_two hb_inc hlam_pos.le hlam2_lt3
  let E_bad : Set Ω := {ω | δ⁻¹ ≤ freedmanProcess M ℱ μ 2 lam (2 * k) ω}
  let E_null : Set Ω := {ω | ¬ (predictableQuadVariation M ℱ μ (2 * k) ω ≤
    (∑ r : Fin k,
      (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h)) +
      2 * (k : ℝ) * binaryRisk P h)}
  have hE_bad_meas : MeasurableSet E_bad := measurableSet_le measurable_const
    ((hZ_super.stronglyMeasurable (2 * k)).measurable.mono (ℱ.le (2 * k)) le_rfl)
  have hE_null_meas : MeasurableSet E_null := by
    have hm_rhs : Measurable (fun ω ↦
        (∑ r : Fin k,
          (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h)) +
          2 * (k : ℝ) * binaryRisk P h) := by
      refine (Finset.measurable_sum Finset.univ fun r _ ↦ ?_).add measurable_const
      exact ((measurable_scoreRisk_symmLooScore P d hℋ_meas htr (k + r.1)).comp
        ((measurable_samplePrefix2k_filtration Z hZ_meas r).mono (ℱ.le (k + r.1)) le_rfl)).sub
        measurable_const
    exact (measurableSet_le
      ((stronglyAdapted_predictableQuadVariation M ℱ μ (2 * k)).measurable.mono
        (ℱ.le (2 * k)) le_rfl) hm_rhs).compl
  have hmarkov : μ.real E_bad ≤ δ := by
    have hmul := (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (freedmanProcess_nonneg M ℱ μ 2 lam (2 * k)))
      (hZ_super.integrable (2 * k)) δ⁻¹).trans
      (hM_super.integral_freedmanProcess_le_one hM0 hL2 zero_le_two hb_inc
        hlam_pos.le hlam2_lt3 (2 * k))
    have hcancel : δ * (δ⁻¹ * μ.real E_bad) = μ.real E_bad := by
      rw [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul]
    nlinarith
  have hunion_le : μ.real (E_bad ∪ E_null) ≤ δ := by
    have h0 : μ E_null = 0 := ae_iff.mp hV_ae
    have hnull_real : μ.real E_null = 0 := by simp [Measure.real, h0]
    exact (measureReal_union_le E_bad E_null).trans (by linarith)
  have hsub : (E_bad ∪ E_null)ᶜ ⊆ {ω |
      (k : ℝ)⁻¹ * ∑ r : Fin k,
        (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h) ≤
        2 * (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i ω) h) 0 +
          5 * √(binaryRisk P h * Real.log (1 / δ) / k) +
          10 * Real.log (1 / δ) / k} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, E_bad, E_null, Set.mem_ofPred_eq,
      not_le] at hω ⊢
    obtain ⟨hω_exp, hω_V⟩ := hω
    set A : ℝ := ∑ r : Fin k,
      (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i ω))) - binaryRisk P h)
    set B : ℝ := ∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i ω) h
    have hω_V' : predictableQuadVariation M ℱ μ (2 * k) ω ≤ A + 2 * (k : ℝ) * binaryRisk P h :=
      not_lt.mp hω_V
    rw [freedmanProcess_def] at hω_exp
    have hexp_lt : lam * M (2 * k) ω -
        freedmanCumulant 2 lam * predictableQuadVariation M ℱ μ (2 * k) ω < Real.log (1 / δ) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by positivity), one_div]; exact hω_exp
    have hψ_V : freedmanCumulant 2 lam * predictableQuadVariation M ℱ μ (2 * k) ω ≤
        freedmanCumulant 2 lam * (A + 2 * (k : ℝ) * binaryRisk P h) :=
      mul_le_mul_of_nonneg_left hω_V' (freedmanCumulant_nonneg hlam2_lt3)
    have hM2k : M (2 * k) ω = A - B := forwardMartingale_two_mul P d ℋ k h Z ω
    rw [hM2k] at hexp_lt
    have hlam_pos' : 0 < lam := hlam_pos
    have hmgf : A - B ≤
        (lam / (2 * (1 - 2 * lam / 3))) * (A + 2 * (k : ℝ) * binaryRisk P h) +
          Real.log (1 / δ) / lam := by
      refine (mul_le_mul_iff_of_pos_left hlam_pos').mp ?_
      have hident : lam *
          ((lam / (2 * (1 - 2 * lam / 3))) * (A + 2 * (k : ℝ) * binaryRisk P h) +
            Real.log (1 / δ) / lam) =
          freedmanCumulant 2 lam * (A + 2 * (k : ℝ) * binaryRisk P h) + Real.log (1 / δ) := by
        rw [freedmanCumulant_def, mul_add, mul_div_cancel₀ _ hlam_pos.ne']; congr 1; ring
      linarith
    exact (forward_algebra_step hk_pos (binaryRisk_nonneg P h)
      (by linarith : 0 ≤ Real.log (1 / δ)) hlam_pos hlam_le_half hmgf).trans (by linarith [hopt])
  have hcompl : μ.real (E_bad ∪ E_null) + μ.real (E_bad ∪ E_null)ᶜ = 1 :=
    (measureReal_add_measureReal_compl (hE_bad_meas.union hE_null_meas)).trans probReal_univ
  exact (by linarith : 1 - δ ≤ μ.real (E_bad ∪ E_null)ᶜ).trans (measureReal_mono hsub)
end ForwardConcentration
end
end Papers.arxiv_2608_06363
