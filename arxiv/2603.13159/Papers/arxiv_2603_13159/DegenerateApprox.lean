module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.DegenerateVertices

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Pareto.Basic

/-! # L¹ Approximation of the Conditional Isolated-Vertex Fraction

Proves the asymptotic `L^1` accuracy of the incomplete-gamma approximation `r0Approx α S_n` for
`𝔼[r_0 | W]` from Supplementary Information Section IV (`app:rzerouno`, eqs. `(S21)`–`(S24)`) of
Catanzaro–van der Hofstad–Garlaschelli (`arXiv:2603.13159`).

## Source correspondence

* Supplementary Information Section IV (`\label{app:rzerouno}`, eqs. `(S21)`–`(S24)`) in
  `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped ENNReal NNReal Topology Function
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

private noncomputable def exclWeight (n : ℕ) (α : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  msmScale n α * ∑ j ∈ Finset.univ.erase i, w j

private noncomputable def exclWeight₂ (n : ℕ) (α : ℝ) (w : Fin n → ℝ) (i k : Fin n) : ℝ :=
  msmScale n α * ∑ j ∈ (Finset.univ.erase i).erase k, w j

private noncomputable def zTerm (n : ℕ) (α : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (-(w i * exclWeight n α w i)) - r0Kernel α (exclWeight n α w i)

private noncomputable def yTerm (n : ℕ) (α : ℝ) (w : Fin n → ℝ) (i k : Fin n) : ℝ :=
  Real.exp (-(w i * exclWeight₂ n α w i k)) - r0Kernel α (exclWeight₂ n α w i k)

private lemma measurable_exclWeight (n : ℕ) (α : ℝ) (i : Fin n) :
    Measurable fun w : Fin n → ℝ ↦ exclWeight n α w i := by
  dsimp only [exclWeight]
  fun_prop

private lemma measurable_exclWeight₂ (n : ℕ) (α : ℝ) (i k : Fin n) :
    Measurable fun w : Fin n → ℝ ↦ exclWeight₂ n α w i k := by
  dsimp only [exclWeight₂]
  fun_prop

private lemma msmScale_mul_rpow_quarter (n : ℕ) {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (msmScale n α * x) ^ (α / 4) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * x ^ (α / 4) := by
  rw [msmScale_def, Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hx,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 2; field_simp [hα.ne']

private lemma abs_exp_sub_r0Kernel_le_two {α x s : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    |Real.exp (-(x * s)) - r0Kernel α s| ≤ 2 := by
  have h1 : |Real.exp (-(x * s))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hs))
  have h2 : |r0Kernel α s| ≤ 1 := by
    rw [abs_of_nonneg (r0Kernel_nonneg hα)]; exact r0Kernel_le_one hα hs
  linarith [abs_sub (Real.exp (-(x * s))) (r0Kernel α s)]

private lemma integrable_pi_coord_rpow {n : ℕ} {α q : ℝ} (hα : 0 < α) (hq : q < α) (i : Fin n) :
    Integrable (fun w : Fin n → ℝ ↦ (w i) ^ q)
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have h1 : Integrable (fun x : ℝ ↦ x ^ q)
      (Measure.map (fun w : Fin n → ℝ ↦ w i) (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α)) := by
    rw [(measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure 1 α) i).map_eq]
    exact (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hα q).mpr hq
  exact h1.comp_aemeasurable (measurable_pi_apply i).aemeasurable

private lemma integral_pi_coord_rpow {n : ℕ} {α q : ℝ} (hα : 0 < α) (hq : q < α) (i : Fin n) :
    ∫ w : Fin n → ℝ, (w i) ^ q ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) =
      α / (α - q) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hmp : MeasurePreserving (fun f : Fin n → ℝ ↦ f i)
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) (paretoMeasure 1 α) :=
    measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure 1 α) i
  have him : ∫ w : Fin n → ℝ, (w i) ^ q ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) =
      ∫ x : ℝ, x ^ q ∂Measure.map (fun f : Fin n → ℝ ↦ f i)
        (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) :=
    (integral_map (μ := Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α)
      (φ := fun f : Fin n → ℝ ↦ f i) (f := fun x : ℝ ↦ x ^ q)
      (measurable_pi_apply i).aemeasurable
      (measurable_id.pow_const q).aestronglyMeasurable).symm
  rw [him, hmp.map_eq, TauCeti.Probability.integral_rpow_paretoMeasure zero_lt_one hα hq,
    one_rpow, mul_one]

private lemma integrable_pi_prod_two_rpow {n : ℕ} {α q : ℝ} (hα : 0 < α) (hq : q < α)
    {i k : Fin n} (hik : i ≠ k) :
    Integrable (fun w : Fin n → ℝ ↦ (w i) ^ q * (w k) ^ q)
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hind : IndepFun (fun w : Fin n → ℝ ↦ (w i) ^ q) (fun w : Fin n → ℝ ↦ (w k) ^ q)
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) :=
    ((iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hik).comp
      (measurable_id.pow_const q) (measurable_id.pow_const q)
  exact hind.integrable_mul (integrable_pi_coord_rpow hα hq i) (integrable_pi_coord_rpow hα hq k)

private lemma integral_pi_prod_two_rpow {n : ℕ} {α q : ℝ} (hα : 0 < α) (hq : q < α)
    {i k : Fin n} (hik : i ≠ k) :
    ∫ w : Fin n → ℝ, (w i) ^ q * (w k) ^ q ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) =
      (α / (α - q)) ^ 2 := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hind : IndepFun (fun w : Fin n → ℝ ↦ (w i) ^ q) (fun w : Fin n → ℝ ↦ (w k) ^ q)
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) :=
    ((iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hik).comp
      (measurable_id.pow_const q) (measurable_id.pow_const q)
  rw [hind.integral_fun_mul_eq_mul_integral
    (integrable_pi_coord_rpow hα hq i).aestronglyMeasurable
    (integrable_pi_coord_rpow hα hq k).aestronglyMeasurable,
    integral_pi_coord_rpow hα hq i, integral_pi_coord_rpow hα hq k, sq]

private lemma integrable_r0Approx {n : ℕ} {α : ℝ} (hα : 0 < α)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    Integrable (fun w ↦ r0Approx α (f w)) (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hm_u : Measurable (upperIncompleteGamma (-α)) := by
    have heq : upperIncompleteGamma (-α) =
        fun s : ℝ ↦ ∫ t : ℝ, (Ioi s).indicator (fun t ↦ t ^ (-α - 1) * Real.exp (-t)) t := by
      ext s; rw [upperIncompleteGamma_def, integral_indicator measurableSet_Ioi]
    rw [heq]
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioi p.1} :=
      measurableSet_lt measurable_fst measurable_snd
    have hF : Measurable fun p : ℝ × ℝ ↦
        (Ioi p.1).indicator (fun t ↦ t ^ (-α - 1) * Real.exp (-t)) p.2 := by
      simp only [indicator_apply]; exact Measurable.ite hS (by fun_prop) measurable_const
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun w ↦ r0Approx α (f w)) :=
    (measurable_const.mul (hf.pow_const α)).mul (hm_u.comp hf)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  by_cases hfw : 0 < f w
  · rw [r0Approx_eq_pareto_laplace hfw]
    change -1 ≤ r0Kernel α (f w) ∧ r0Kernel α (f w) ≤ 1
    exact ⟨by linarith [r0Kernel_nonneg hα (s := f w)], r0Kernel_le_one hα hfw.le⟩
  · push Not at hfw
    rcases hfw.eq_or_lt with h0 | hneg
    · simp [r0Approx_def, h0, Real.zero_rpow hα.ne']
    · have hun : upperIncompleteGamma (-α) (f w) = 0 := by
        rw [upperIncompleteGamma_def]
        refine integral_undef fun (hint : Integrable
            (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-t)) (volume.restrict (Ioi (f w)))) ↦ ?_
        have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-t)) (Ioi (f w)) := hint
        apply TauCeti.not_intervalIntegrable_rpow_mul_exp_neg
          (by linarith : -α - 1 ≤ -1) (by linarith : 0 < -f w)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ -f w)]
        exact hint_on.mono_set fun t ht ↦ lt_of_lt_of_le (by linarith) ht.1.le
      simp [r0Approx_def, hun]

private lemma integrable_condIsolatedFraction (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (condIsolatedFraction n α) (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hm_f : Measurable fun w : Fin n → ℝ ↦
      (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.exp (-(msmScale n α * w i * ∑ j ∈ Finset.univ.erase i, w j)) := by fun_prop
  have hall : ∀ᵐ w : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α),
      ∀ i : Fin n, 1 ≤ w i := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure 1 α) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  have hae : (fun w : Fin n → ℝ ↦
      (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.exp (-(msmScale n α * w i * ∑ j ∈ Finset.univ.erase i, w j))) =ᵐ[
      Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α] condIsolatedFraction n α := by
    filter_upwards [hall] with w hw
    rw [condIsolatedFraction_def, condIsolatedFraction_eq fun i ↦ zero_le_one.trans (hw i)]
  refine (Integrable.of_bound hm_f.aestronglyMeasurable 1 ?_).congr hae
  filter_upwards [hall] with w hw
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Real.norm_eq_abs, abs_le]
    have hnonneg : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.exp (-(msmScale n α * w i * ∑ j ∈ Finset.univ.erase i, w j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    refine ⟨by linarith, ?_⟩
    calc (1 / (n : ℝ)) * ∑ i : Fin n,
          Real.exp (-(msmScale n α * w i * ∑ j ∈ Finset.univ.erase i, w j))
        ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
            (mul_nonneg (msmScale_nonneg n α) (zero_le_one.trans (hw i)))
            (Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hw j))))
      _ = 1 := by simp [hn_pos.ne']

private lemma integral_r0Kernel_eq_pareto {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    ∫ x : ℝ, (Real.exp (-(x * s)) - r0Kernel α s) ∂(paretoMeasure 1 α) = 0 := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (-(x * s))) (paretoMeasure 1 α) := by
    have heq : (fun x : ℝ ↦ Real.exp (-(x * s))) = fun x : ℝ ↦ Real.exp ((-s) * x) := by
      ext x; ring_nf
    rw [heq]
    exact TauCeti.Probability.integrable_exp_mul_id_paretoMeasure_of_nonpos
      zero_lt_one hα (neg_nonpos.mpr hs)
  rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα.le, sub_eq_zero]
  have heq_int : ∫ x : ℝ, paretoPDFReal 1 α x • Real.exp (-(x * s)) =
      ∫ u in Ioi (1 : ℝ), Real.exp (-(s * u)) * paretoPDFReal 1 α u := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with u hu1
    by_cases hu : 1 < u
    · simp [hu, smul_eq_mul, mul_comm]
    · have hlt : ¬ 1 ≤ u := fun hle ↦ hu1 (le_antisymm (not_lt.mp hu) hle)
      simp [hu, paretoPDFReal, hlt]
  rw [heq_int, ← r0Kernel_def]

private lemma integral_yTerm_mul_yTerm_eq_zero {m : ℕ} {α : ℝ} (hα : 0 < α)
    {i k : Fin (m + 3)} (hik : i ≠ k) :
    ∫ w : Fin (m + 3) → ℝ, yTerm (m + 3) α w i k * yTerm (m + 3) α w k i
      ∂(Measure.pi fun _ : Fin (m + 3) ↦ paretoMeasure 1 α) = 0 := by
  let μ₁ := paretoMeasure 1 α
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let μRest := Measure.pi (fun _ : Fin (m + 2) ↦ μ₁)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 3) ↦ ℝ) i).symm
  have hmp : MeasurePreserving e
      (μ₁.prod μRest) (Measure.pi fun _ : Fin (m + 3) ↦ μ₁) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 3) ↦ μ₁) i).symm
  have hall_w : ∀ᵐ w : Fin (m + 3) → ℝ ∂(Measure.pi fun _ : Fin (m + 3) ↦ μ₁),
      ∀ j : Fin (m + 3), 1 ≤ w j := by
    rw [ae_all_iff]; intro j
    exact (measurePreserving_eval (fun _ : Fin (m + 3) ↦ μ₁) j).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  have hm_y1 : Measurable fun w : Fin (m + 3) → ℝ ↦ yTerm (m + 3) α w i k := by
    dsimp only [yTerm]
    exact (Real.continuous_exp.measurable.comp
      (((measurable_pi_apply i).mul (measurable_exclWeight₂ _ α i k)).neg)).sub
      ((measurable_r0Kernel α).comp (measurable_exclWeight₂ _ α i k))
  have hm_y2 : Measurable fun w : Fin (m + 3) → ℝ ↦ yTerm (m + 3) α w k i := by
    dsimp only [yTerm]
    exact (Real.continuous_exp.measurable.comp
      (((measurable_pi_apply k).mul (measurable_exclWeight₂ _ α k i)).neg)).sub
      ((measurable_r0Kernel α).comp (measurable_exclWeight₂ _ α k i))
  have hint_w : Integrable (fun w : Fin (m + 3) → ℝ ↦
      yTerm (m + 3) α w i k * yTerm (m + 3) α w k i)
      (Measure.pi fun _ : Fin (m + 3) ↦ μ₁) := by
    refine Integrable.of_bound (hm_y1.mul hm_y2).aestronglyMeasurable 4 ?_
    filter_upwards [hall_w] with w hw
    have hbnd : ∀ a b : Fin (m + 3), |yTerm (m + 3) α w a b| ≤ 2 := fun a b ↦
      abs_exp_sub_r0Kernel_le_two hα (zero_le_one.trans (hw a))
        (mul_nonneg (msmScale_nonneg _ _) (Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hw j)))
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (yTerm (m + 3) α w i k),
      abs_nonneg (yTerm (m + 3) α w k i), hbnd i k, hbnd k i]
  have hint_prod : Integrable (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
      yTerm (m + 3) α (e p) i k * yTerm (m + 3) α (e p) k i) (μ₁.prod μRest) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_w
  rw [← hmp.integral_comp' (g := fun w : Fin (m + 3) → ℝ ↦
      yTerm (m + 3) α w i k * yTerm (m + 3) α w k i),
    integral_prod_symm _ hint_prod]
  simp_rw [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  have hae_y : ∀ᵐ y : Fin (m + 2) → ℝ ∂μRest, ∀ a : Fin (m + 2), 1 ≤ y a := by
    rw [ae_all_iff]; intro a
    exact (measurePreserving_eval (fun _ : Fin (m + 2) ↦ μ₁) a).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_y] with y hy
  let s₁ := exclWeight₂ (m + 3) α (i.insertNth 1 y) i k
  let c₂ := yTerm (m + 3) α (i.insertNth 1 y) k i
  have hs₁_nonneg : 0 ≤ s₁ := mul_nonneg (msmScale_nonneg _ _)
    (Finset.sum_nonneg fun j _ ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij.symm
        simpa using zero_le_one.trans (hy a))
  have hexcl1 : ∀ x : ℝ, exclWeight₂ (m + 3) α (i.insertNth x y) i k = s₁ := by
    intro x; dsimp only [s₁, exclWeight₂]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨a, rfl⟩ :=
      Fin.exists_succAbove_eq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
    simp
  have hyk : ∀ x : ℝ, yTerm (m + 3) α (i.insertNth x y) k i = c₂ := by
    intro x; dsimp only [c₂, yTerm]
    have hk_eq :
        (i.insertNth (α := fun _ ↦ ℝ) x y) k = (i.insertNth (α := fun _ ↦ ℝ) 1 y) k := by
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hik.symm; simp
    have hexcl2 : exclWeight₂ (m + 3) α (i.insertNth x y) k i =
        exclWeight₂ (m + 3) α (i.insertNth 1 y) k i := by
      dsimp only [exclWeight₂]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
      simp
    rw [hk_eq, hexcl2]
  have hfun_x : (fun x : ℝ ↦
      yTerm (m + 3) α (i.insertNth x y) i k *
        yTerm (m + 3) α (i.insertNth x y) k i) =
      fun x : ℝ ↦ (Real.exp (-(x * s₁)) - r0Kernel α s₁) * c₂ := by
    ext x; rw [hyk x]; dsimp only [yTerm]; rw [Fin.insertNth_apply_same, hexcl1 x]
  rw [hfun_x, integral_mul_const, integral_r0Kernel_eq_pareto hα hs₁_nonneg, zero_mul,
    Pi.zero_apply]

/-- Asymptotic `L^1` accuracy of the incomplete-gamma approximation `r_0 ≈ α S_n^α Γ(-α, S_n)`
(`\label{r0-approximation}`, eqs. `(S21)`–`(S24)`): the expected absolute difference between
`𝔼[r_0 | W]` and `r0Approx α S_n` tends to `0` as `n → ∞`. -/
theorem tendsto_r0_approx_diff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
      ∫ w, |condIsolatedFraction n α w - r0Approx α (rescaledTotalWeight n α w)|
        ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α))
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  let M₁ : ℝ := α / (α - α / 4)
  let M₂ : ℝ := α / (α - α / 2)
  let C : ℝ := 4 * M₂ + 8 + Real.sqrt (4 + 8 * (M₁ ^ 2 + 2 * M₁))
  have hM1_nn : 0 ≤ M₁ := div_nonneg hα0.le (by linarith)
  have hM2_nn : 0 ≤ M₂ := div_nonneg hα0.le (by linarith)
  have hM1_le : M₁ ≤ 2 := by
    dsimp only [M₁]; rw [div_le_iff₀ (by linarith : 0 < α - α / 4)]; linarith
  have hM2_le : M₂ ≤ 2 := by
    dsimp only [M₂]; rw [div_le_iff₀ (by linarith : 0 < α - α / 2)]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with n hn3
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let N := m + 3
  let μ := Measure.pi (fun _ : Fin N ↦ paretoMeasure 1 α)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hall : ∀ᵐ w : Fin N → ℝ ∂μ, ∀ i : Fin N, 1 ≤ w i := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin N ↦ paretoMeasure 1 α) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  let zAvg : (Fin N → ℝ) → ℝ := fun w ↦ (1 / (N : ℝ)) * ∑ i : Fin N, zTerm N α w i
  let err₁ : (Fin N → ℝ) → ℝ := fun w ↦
    (1 / (N : ℝ)) * ∑ i : Fin N, ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2) +
      (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)))
  have hpt : ∀ᵐ w : Fin N → ℝ ∂μ,
      |condIsolatedFraction N α w - r0Approx α (rescaledTotalWeight N α w)| ≤
        err₁ w + |zAvg w| := by
    filter_upwards [hall] with w hw
    have hw0 : ∀ i : Fin N, 0 ≤ w i := fun i ↦ zero_le_one.trans (hw i)
    have hS_pos : 0 < rescaledTotalWeight N α w := by
      rw [rescaledTotalWeight_def]; refine mul_pos (msmScale_pos (by omega) α) ?_
      have hsum_ge : (N : ℝ) ≤ ∑ j : Fin N, w j := by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hw j
      linarith
    have hexcl_pos : ∀ i : Fin N, 0 < exclWeight N α w i := by
      intro i; dsimp only [exclWeight]; refine mul_pos (msmScale_pos (by omega) α) ?_
      have hcard : 2 ≤ (Finset.univ.erase i).card := by simp [N]
      have hsum_ge : ((Finset.univ.erase i).card : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, w j := by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hw j
      have hcardR : (2 : ℝ) ≤ ((Finset.univ.erase i).card : ℝ) := by exact_mod_cast hcard
      linarith
    have hcond : condIsolatedFraction N α w =
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (-(w i * exclWeight N α w i)) := by
      rw [condIsolatedFraction_def, condIsolatedFraction_eq hw0]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [exclWeight]; ring_nf
    have hsplit_w : ∀ i : Fin N,
        rescaledTotalWeight N α w = exclWeight N α w i + msmScale N α * w i := by
      intro i
      rw [rescaledTotalWeight_def]
      dsimp only [exclWeight]
      rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]; ring
    have hdiff_eq : condIsolatedFraction N α w - r0Approx α (rescaledTotalWeight N α w) =
        ((1 / (N : ℝ)) * ∑ i : Fin N,
          (r0Kernel α (exclWeight N α w i) - r0Kernel α (rescaledTotalWeight N α w))) +
        zAvg w := by
      rw [hcond, r0Approx_eq_pareto_laplace hS_pos]; dsimp only [zAvg, zTerm]
      change _ - r0Kernel α (rescaledTotalWeight N α w) = _
      have h1 : (1 / (N : ℝ)) * ∑ _i : Fin N, r0Kernel α (rescaledTotalWeight N α w) =
          r0Kernel α (rescaledTotalWeight N α w) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']
      nth_rw 1 [← h1]
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_add_distrib]
      have hsum : ∑ i : Fin N,
          ((r0Kernel α (exclWeight N α w i) - r0Kernel α (rescaledTotalWeight N α w)) +
            (Real.exp (-(w i * exclWeight N α w i)) - r0Kernel α (exclWeight N α w i))) =
          ∑ i : Fin N, (Real.exp (-(w i * exclWeight N α w i)) -
            r0Kernel α (rescaledTotalWeight N α w)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum]
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
    have hle_ex : exclWeight N α w i ≤ rescaledTotalWeight N α w := by
      rw [hsplit_w i]; linarith [mul_nonneg (msmScale_nonneg N α) (hw0 i)]
    obtain ⟨hnonneg_k, hle_k⟩ := r0Kernel_sub_le hα0 hα1 (hexcl_pos i).le hle_ex
    rw [abs_of_nonneg hnonneg_k]
    have hsub_s : rescaledTotalWeight N α w - exclWeight N α w i = msmScale N α * w i := by
      linarith [hsplit_w i]
    rw [hsub_s, msmScale_mul_rpow_quarter N hα0 (hw0 i)] at hle_k
    have hpow_le : (w i) ^ (α / 4) ≤ (w i) ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le (hw i) (by linarith)
    have hmul_le : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) ≤
        (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2) :=
      mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hpos3 : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith
  have hz_ae_bnd : ∀ᵐ w ∂μ, ∀ i : Fin N, |zTerm N α w i| ≤ 2 := by
    filter_upwards [hall] with w hw i
    exact abs_exp_sub_r0Kernel_le_two hα0 (zero_le_one.trans (hw i))
      (mul_nonneg (msmScale_nonneg N α) (Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hw j)))
  have hint_err_i : ∀ i : Fin N, Integrable (fun w : Fin N → ℝ ↦
      (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2) +
        (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) μ := by
    intro i
    have hi1 : Integrable (fun w : Fin N → ℝ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2)) μ :=
      (integrable_pi_coord_rpow hα0 (by linarith) i).const_mul _
    have hi2 : Integrable (fun w : Fin N → ℝ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)) μ :=
      (integrable_pi_coord_rpow hα0 (by linarith) i).const_mul _
    have hi12 : Integrable (fun w : Fin N → ℝ ↦
        (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2) +
          (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)) μ := hi1.add hi2
    exact hi12.add (integrable_const _)
  have hint_err : Integrable err₁ μ :=
    (integrable_finsetSum _ fun i _ ↦ hint_err_i i).const_mul _
  have hint_z : Integrable zAvg μ := by
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
    have hm_z : Measurable (fun w : Fin N → ℝ ↦ zTerm N α w i) := by
      dsimp only [zTerm]
      exact (Real.continuous_exp.measurable.comp
        (((measurable_pi_apply i).mul (measurable_exclWeight N α i)).neg)).sub
        ((measurable_r0Kernel α).comp (measurable_exclWeight N α i))
    refine Integrable.of_bound hm_z.aestronglyMeasurable 2 ?_
    filter_upwards [hz_ae_bnd] with w hw; rw [Real.norm_eq_abs]; exact hw i
  have hint_lhs : Integrable
      (fun w ↦ |condIsolatedFraction N α w - r0Approx α (rescaledTotalWeight N α w)|) μ :=
    ((integrable_condIsolatedFraction N hα0).sub
      (integrable_r0Approx hα0 (rescaledTotalWeight N α) (measurable_rescaledTotalWeight N α))).abs
  have herr_int : ∫ w, err₁ w ∂μ = (M₂ + M₁ + 2) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [err₁]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_err_i i]
    have hterm : ∀ i : Fin N,
        ∫ w, ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2) +
          (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) ∂μ =
          (M₂ + M₁ + 2) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      intro i
      have hi1 : Integrable (fun w : Fin N → ℝ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2)) μ :=
        (integrable_pi_coord_rpow hα0 (by linarith) i).const_mul _
      have hi2 : Integrable (fun w : Fin N → ℝ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)) μ :=
        (integrable_pi_coord_rpow hα0 (by linarith) i).const_mul _
      have hi12 : Integrable (fun w : Fin N → ℝ ↦
          (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 2) +
            (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)) μ := hi1.add hi2
      rw [integral_add hi12 (integrable_const _), integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_pi_coord_rpow hα0 (by linarith) i, integral_pi_coord_rpow hα0 (by linarith) i]
      dsimp only [M₁, M₂]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hz_sq_bound : ∫ w, |zAvg w| ∂μ ≤
      Real.sqrt (4 + 8 * (M₁ ^ 2 + 2 * M₁)) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have hint_zsq : Integrable (fun w ↦ zAvg w ^ 2) μ := by
      refine Integrable.of_bound (hint_z.aestronglyMeasurable.pow 2) 4 ?_
      filter_upwards [hz_ae_bnd] with w hw
      have habs : |zAvg w| ≤ 2 := by
        dsimp only [zAvg]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
        calc (1 / (N : ℝ)) * |∑ i : Fin N, zTerm N α w i|
            ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |zTerm N α w i| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hw i) (by positivity)
          _ = 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hN_pos.ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (zAvg w), sq_abs (zAvg w)]
    have hcauchy : (∫ w, |zAvg w| ∂μ) ^ 2 ≤ ∫ w, zAvg w ^ 2 ∂μ := by
      let c := ∫ w, |zAvg w| ∂μ
      have hnn : 0 ≤ ∫ w, (|zAvg w| - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun w ↦ (|zAvg w| - c) ^ 2) =
          fun w ↦ (zAvg w ^ 2 - 2 * c * |zAvg w|) + c ^ 2 := by
        ext w; simp only [sub_sq, sq_abs]; ring
      have hint_2c : Integrable (fun w ↦ 2 * c * |zAvg w|) μ := hint_z.abs.const_mul (2 * c)
      have hint_sub : Integrable (fun w ↦ zAvg w ^ 2 - 2 * c * |zAvg w|) μ :=
        hint_zsq.sub hint_2c
      rw [hexp, integral_add hint_sub (integrable_const _),
        integral_sub hint_zsq hint_2c,
        integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      dsimp only [c] at hnn ⊢; nlinarith
    have hm_z_all : ∀ i : Fin N, Measurable fun w : Fin N → ℝ ↦ zTerm N α w i := by
      intro i; dsimp only [zTerm]
      exact (Real.continuous_exp.measurable.comp
        (((measurable_pi_apply i).mul (measurable_exclWeight N α i)).neg)).sub
        ((measurable_r0Kernel α).comp (measurable_exclWeight N α i))
    have hint_prod_all : ∀ (i k : Fin N), Integrable (fun w ↦ zTerm N α w i * zTerm N α w k) μ := by
      intro i k
      refine Integrable.of_bound ((hm_z_all i).mul (hm_z_all k)).aestronglyMeasurable 4 ?_
      filter_upwards [hz_ae_bnd] with w hw
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (zTerm N α w i), abs_nonneg (zTerm N α w k), hw i, hw k]
    have hint_diag : ∀ i : Fin N, Integrable (fun w ↦ zTerm N α w i ^ 2) μ := by
      intro i
      simpa [sq] using hint_prod_all i i
    have hoff_diag : ∀ (i : Fin N), ∀ k ∈ Finset.univ.erase i,
        ∫ w, zTerm N α w i * zTerm N α w k ∂μ ≤
          8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      intro i k hk
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      let B : (Fin N → ℝ) → ℝ := fun w ↦
        4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4) +
        4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4) +
        4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)
      have hae_diff : ∀ᵐ w ∂μ,
          zTerm N α w i * zTerm N α w k ≤
            yTerm N α w i k * yTerm N α w k i + B w := by
        filter_upwards [hall, hz_ae_bnd] with w hw hz
        have hw0 : ∀ j : Fin N, 0 ≤ w j := fun j ↦ zero_le_one.trans (hw j)
        have hstep : ∀ (a b : Fin N), a ≠ b →
            |zTerm N α w a - yTerm N α w a b| ≤
              (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w a) ^ (α / 4) * (w b) ^ (α / 4) +
                2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w b) ^ (α / 4) := by
          intro a b hab
          have hsp : exclWeight N α w a = exclWeight₂ N α w a b + msmScale N α * w b := by
            dsimp only [exclWeight, exclWeight₂]
            rw [← Finset.add_sum_erase (Finset.univ.erase a) w
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]; ring
          have hs2_nn : 0 ≤ exclWeight₂ N α w a b :=
            mul_nonneg (msmScale_nonneg N α) (Finset.sum_nonneg fun j _ ↦ hw0 j)
          have hle_s : exclWeight₂ N α w a b ≤ exclWeight N α w a := by
            rw [hsp]; linarith [mul_nonneg (msmScale_nonneg N α) (hw0 b)]
          dsimp only [zTerm, yTerm]
          have hrearr : (Real.exp (-(w a * exclWeight N α w a)) -
                r0Kernel α (exclWeight N α w a)) -
              (Real.exp (-(w a * exclWeight₂ N α w a b)) -
                r0Kernel α (exclWeight₂ N α w a b)) =
              (r0Kernel α (exclWeight₂ N α w a b) - r0Kernel α (exclWeight N α w a)) -
              (Real.exp (-(w a * exclWeight₂ N α w a b)) -
                Real.exp (-(w a * exclWeight N α w a))) := by ring
          rw [hrearr]
          have h1 : |Real.exp (-(w a * exclWeight₂ N α w a b)) -
              Real.exp (-(w a * exclWeight N α w a))| ≤
              (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w a) ^ (α / 4) * (w b) ^ (α / 4) := by
            have hnn : 0 ≤ Real.exp (-(w a * exclWeight₂ N α w a b)) -
                Real.exp (-(w a * exclWeight N α w a)) := by
              have := Real.exp_le_exp.mpr
                (neg_le_neg (mul_le_mul_of_nonneg_left hle_s (hw0 a)))
              linarith
            rw [abs_of_nonneg hnn]
            have hb1 := exp_neg_sub_exp_neg_le_rpow (mul_nonneg (hw0 a) hs2_nn)
              (mul_le_mul_of_nonneg_left hle_s (hw0 a))
              (by linarith : 0 < α / 4) (by linarith : α / 4 ≤ 1)
            have hdiff_ab : w a * exclWeight N α w a - w a * exclWeight₂ N α w a b =
                msmScale N α * (w a * w b) := by rw [hsp]; ring
            rw [hdiff_ab, msmScale_mul_rpow_quarter N hα0
              (mul_nonneg (hw0 a) (hw0 b)), Real.mul_rpow (hw0 a) (hw0 b)] at hb1
            linarith
          have h2 : |r0Kernel α (exclWeight₂ N α w a b) - r0Kernel α (exclWeight N α w a)| ≤
              2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w b) ^ (α / 4) := by
            obtain ⟨hnn, hle⟩ := r0Kernel_sub_le hα0 hα1 hs2_nn hle_s
            rw [abs_of_nonneg hnn]
            have hdiff_s : exclWeight N α w a - exclWeight₂ N α w a b = msmScale N α * w b := by
              linarith [hsp]
            rw [hdiff_s, msmScale_mul_rpow_quarter N hα0 (hw0 b)] at hle
            linarith
          calc |(r0Kernel α (exclWeight₂ N α w a b) - r0Kernel α (exclWeight N α w a)) -
                (Real.exp (-(w a * exclWeight₂ N α w a b)) -
                  Real.exp (-(w a * exclWeight N α w a)))|
              ≤ |r0Kernel α (exclWeight₂ N α w a b) - r0Kernel α (exclWeight N α w a)| +
                |Real.exp (-(w a * exclWeight₂ N α w a b)) -
                  Real.exp (-(w a * exclWeight N α w a))| := abs_sub _ _
            _ ≤ _ := by linarith
        have hy_bnd : |yTerm N α w i k| ≤ 2 :=
          abs_exp_sub_r0Kernel_le_two hα0 (hw0 i)
            (mul_nonneg (msmScale_nonneg N α) (Finset.sum_nonneg fun j _ ↦ hw0 j))
        have hid : zTerm N α w i * zTerm N α w k - yTerm N α w i k * yTerm N α w k i =
            (zTerm N α w i - yTerm N α w i k) * zTerm N α w k +
              yTerm N α w i k * (zTerm N α w k - yTerm N α w k i) := by ring
        have habs_diff : |zTerm N α w i * zTerm N α w k - yTerm N α w i k * yTerm N α w k i| ≤
            B w := by
          rw [hid]
          have hrhs1_nn : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4) +
              2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4) :=
            add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
              (Real.rpow_nonneg (hw0 i) _)) (Real.rpow_nonneg (hw0 k) _))
              (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _))
                (Real.rpow_nonneg (hw0 k) _))
          calc |(zTerm N α w i - yTerm N α w i k) * zTerm N α w k +
                yTerm N α w i k * (zTerm N α w k - yTerm N α w k i)|
              ≤ |zTerm N α w i - yTerm N α w i k| * |zTerm N α w k| +
                |yTerm N α w i k| * |zTerm N α w k - yTerm N α w k i| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4) +
                  2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4)) * 2 +
                2 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4) * (w i) ^ (α / 4) +
                  2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)) :=
                add_le_add
                  (mul_le_mul (hstep i k hik) (hz k) (abs_nonneg _) (hrhs1_nn.trans' le_rfl))
                  (mul_le_mul hy_bnd (hstep k i hik.symm) (abs_nonneg _) zero_le_two)
            _ = B w := by dsimp only [B]; ring
        linarith [(abs_le.mp habs_diff).2]
      have hq : α / 4 < α := by linarith
      have hint_B1 : Integrable (fun w ↦
          4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4)) μ := by
        have heq : (fun w : Fin N → ℝ ↦
            4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4)) =
            fun w ↦ (4 * (N : ℝ) ^ (-(1 / 4 : ℝ))) * ((w i) ^ (α / 4) * (w k) ^ (α / 4)) := by
          ext w; ring
        rw [heq]
        exact (integrable_pi_prod_two_rpow hα0 hq hik).const_mul _
      have hint_B2 : Integrable (fun w ↦ 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4)) μ :=
        (integrable_pi_coord_rpow hα0 hq k).const_mul _
      have hint_B3 : Integrable (fun w ↦ 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)) μ :=
        (integrable_pi_coord_rpow hα0 hq i).const_mul _
      have hint_B : Integrable B μ := (hint_B1.add hint_B2).add hint_B3
      have hint_yy : Integrable (fun w ↦ yTerm N α w i k * yTerm N α w k i) μ := by
        have hm_y1 : Measurable fun w : Fin N → ℝ ↦ yTerm N α w i k := by
          dsimp only [yTerm]
          exact (Real.continuous_exp.measurable.comp
            (((measurable_pi_apply i).mul (measurable_exclWeight₂ N α i k)).neg)).sub
            ((measurable_r0Kernel α).comp (measurable_exclWeight₂ N α i k))
        have hm_y2 : Measurable fun w : Fin N → ℝ ↦ yTerm N α w k i := by
          dsimp only [yTerm]
          exact (Real.continuous_exp.measurable.comp
            (((measurable_pi_apply k).mul (measurable_exclWeight₂ N α k i)).neg)).sub
            ((measurable_r0Kernel α).comp (measurable_exclWeight₂ N α k i))
        refine Integrable.of_bound (hm_y1.mul hm_y2).aestronglyMeasurable 4 ?_
        filter_upwards [hall] with w hw
        have hbnd : ∀ a b : Fin N, |yTerm N α w a b| ≤ 2 := fun a b ↦
          abs_exp_sub_r0Kernel_le_two hα0 (zero_le_one.trans (hw a))
            (mul_nonneg (msmScale_nonneg N α)
              (Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hw j)))
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (yTerm N α w i k), abs_nonneg (yTerm N α w k i), hbnd i k, hbnd k i]
      calc ∫ w, zTerm N α w i * zTerm N α w k ∂μ
          ≤ ∫ w, (yTerm N α w i k * yTerm N α w k i + B w) ∂μ :=
            integral_mono_ae (hint_prod_all i k) (hint_yy.add hint_B) hae_diff
        _ = (∫ w, yTerm N α w i k * yTerm N α w k i ∂μ) + ∫ w, B w ∂μ :=
            integral_add hint_yy hint_B
        _ = 0 + (4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ ^ 2 +
              4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ + 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁) := by
            rw [integral_yTerm_mul_yTerm_eq_zero hα0 hik]
            have hB_int : ∫ w, B w ∂μ = 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ ^ 2 +
                4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ + 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ := by
              have hint_B12 : Integrable (fun w : Fin N → ℝ ↦
                  4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4) +
                  4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4)) μ := hint_B1.add hint_B2
              change ∫ w, ((4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4) +
                4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4)) +
                4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4)) ∂μ = _
              rw [integral_add hint_B12 hint_B3, integral_add hint_B1 hint_B2]
              have hi1 : ∫ w, 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4) ∂μ =
                  4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ ^ 2 := by
                have heq1 : (fun w : Fin N → ℝ ↦
                    4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) * (w k) ^ (α / 4)) =
                    fun w ↦ (4 * (N : ℝ) ^ (-(1 / 4 : ℝ))) *
                      ((w i) ^ (α / 4) * (w k) ^ (α / 4)) := by
                  ext w; ring
                rw [heq1, integral_const_mul, integral_pi_prod_two_rpow hα0 hq hik]
              have hi2 : ∫ w, 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w k) ^ (α / 4) ∂μ =
                  4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ := by
                rw [integral_const_mul, integral_pi_coord_rpow hα0 hq k]
              have hi3 : ∫ w, 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (w i) ^ (α / 4) ∂μ =
                  4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * M₁ := by
                rw [integral_const_mul, integral_pi_coord_rpow hα0 hq i]
              rw [hi1, hi2, hi3]
            rw [hB_int]
        _ ≤ 8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
            have hpos_p : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
            nlinarith
    have hdiag : ∀ i : Fin N, ∫ w, zTerm N α w i ^ 2 ∂μ ≤ 4 := by
      intro i
      calc ∫ w, zTerm N α w i ^ 2 ∂μ
          ≤ ∫ _w : Fin N → ℝ, (4 : ℝ) ∂μ := by
            refine integral_mono_ae (hint_diag i) (integrable_const 4) ?_
            filter_upwards [hz_ae_bnd] with w hw
            have := hw i; rw [abs_le] at this; nlinarith
        _ = 4 := by simp
    have hsq_exp : ∫ w, zAvg w ^ 2 ∂μ ≤
        (4 + 8 * (M₁ ^ 2 + 2 * M₁)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hfun : (fun w ↦ zAvg w ^ 2) =
          fun w ↦ ((1 / (N : ℝ)) ^ 2) * ∑ i : Fin N,
            (zTerm N α w i ^ 2 + ∑ k ∈ Finset.univ.erase i, zTerm N α w i * zTerm N α w k) := by
        ext w; dsimp only [zAvg]; rw [mul_pow, sq (∑ i : Fin N, zTerm N α w i), Finset.sum_mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ zTerm N α w i * zTerm N α w k)
          (Finset.mem_univ i), sq]
      have hint_sum_k : ∀ i : Fin N, Integrable (fun w ↦
          ∑ k ∈ Finset.univ.erase i, zTerm N α w i * zTerm N α w k) μ := fun i ↦
        integrable_finsetSum _ fun k _ ↦ hint_prod_all i k
      have hint_row : ∀ i : Fin N, Integrable (fun w ↦ zTerm N α w i ^ 2 +
          ∑ k ∈ Finset.univ.erase i, zTerm N α w i * zTerm N α w k) μ := fun i ↦
        (hint_diag i).add (hint_sum_k i)
      rw [hfun, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_row i]
      have hterm_i : ∀ i : Fin N,
          ∫ w, (zTerm N α w i ^ 2 +
            ∑ k ∈ Finset.univ.erase i, zTerm N α w i * zTerm N α w k) ∂μ ≤
            4 + (N : ℝ) * (8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
        intro i
        rw [integral_add (hint_diag i) (hint_sum_k i),
          integral_finsetSum _ fun k _ ↦ hint_prod_all i k]
        have hsum_k : ∑ k ∈ Finset.univ.erase i, ∫ w, zTerm N α w i * zTerm N α w k ∂μ ≤
            (N : ℝ) * (8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
          calc ∑ k ∈ Finset.univ.erase i, ∫ w, zTerm N α w i * zTerm N α w k ∂μ
              ≤ ∑ _k ∈ Finset.univ.erase i,
                  (8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ))) :=
                Finset.sum_le_sum (hoff_diag i)
            _ ≤ (N : ℝ) * (8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Nat.sub_le N 1
        linarith [hdiag i]
      calc ((1 / (N : ℝ)) ^ 2) * ∑ i : Fin N,
            ∫ w, (zTerm N α w i ^ 2 +
              ∑ k ∈ Finset.univ.erase i, zTerm N α w i * zTerm N α w k) ∂μ
          ≤ ((1 / (N : ℝ)) ^ 2) * ∑ _i : Fin N,
              (4 + (N : ℝ) * (8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i) (sq_nonneg _)
        _ = 4 * (N : ℝ)⁻¹ + 8 * (M₁ ^ 2 + 2 * M₁) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
        _ ≤ (4 + 8 * (M₁ ^ 2 + 2 * M₁)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
            have hinv_le : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
            linarith
    have hsqrt := Real.sqrt_le_sqrt (hcauchy.trans hsq_exp)
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
    conv_rhs at hsqrt => rhs; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
    convert hsqrt using 3; norm_num
  have hp_le : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  calc ∫ w, |condIsolatedFraction N α w - r0Approx α (rescaledTotalWeight N α w)| ∂μ
      ≤ ∫ w, (err₁ w + |zAvg w|) ∂μ :=
        integral_mono_ae hint_lhs (hint_err.add hint_z.abs) hpt
    _ = (∫ w, err₁ w ∂μ) + ∫ w, |zAvg w| ∂μ := integral_add hint_err hint_z.abs
    _ ≤ (M₂ + M₁ + 2) * (N : ℝ) ^ (-(1 / 4 : ℝ)) +
          Real.sqrt (4 + 8 * (M₁ ^ 2 + 2 * M₁)) * (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
        add_le_add herr_int.le hz_sq_bound
    _ ≤ (M₂ + M₁ + 2) * (N : ℝ) ^ (-(1 / 8 : ℝ)) +
          Real.sqrt (4 + 8 * (M₁ ^ 2 + 2 * M₁)) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by gcongr
    _ ≤ C * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
        dsimp only [C]
        have hpos8 : 0 ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        nlinarith

end Papers.arxiv_2603_13159
