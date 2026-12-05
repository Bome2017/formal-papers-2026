module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.Estimators

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Monte Carlo Estimator Measurability, Expectations, and Tail Bounds

This module proves joint measurability, bounded differences, exact unbiasedness (`mcEstEmp`,
`mcSplitEmp`), and the conditional/Fubini upper-tail bound (`mcEstEmp_upper_tail`,
`randomizedSampleLaw_mcEstEmp_upper_tail`) for the Monte Carlo blurred TV estimators of
`arXiv:2602.05862v3`.

## Main declarations

- `Papers.«arxiv-2602.05862».measurable_mcEstEmp_pair`,
  `Papers.«arxiv-2602.05862».measurable_mcSplitEmp`,
  `Papers.«arxiv-2602.05862».measurable_mcSplitEmp_pair`,
  `Papers.«arxiv-2602.05862».measurable_mcSplitEmp_pair_snd`
- `Papers.«arxiv-2602.05862».mcPairDist_bounds`, `Papers.«arxiv-2602.05862».mcPairDist_coord_bd`
- `Papers.«arxiv-2602.05862».integral_mcEstEmp_eq`,
  `Papers.«arxiv-2602.05862».integral_mcSplitEmp_eq`
- `Papers.«arxiv-2602.05862».mcEstEmp_upper_tail`,
  `Papers.«arxiv-2602.05862».randomizedSampleLaw_mcEstEmp_upper_tail`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - Section~\ref{sec:monte_carlo_approximation} (`main.tex:402-430`) and
    Appendix~\ref{app:proof_of_monte_carlo_confidence_bounds} (`main.tex:1271-1359`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section MonteCarloHelpers

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma measurable_prod_finite {X κ Y : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    [Finite κ] [MeasurableSingletonClass κ] [MeasurableSpace Y] {f : X × κ → Y}
    (hf : ∀ c : κ, Measurable fun x ↦ f (x, c)) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ c : κ, ((fun x ↦ f (x, c)) ⁻¹' s) ×ˢ ({c} : Set κ) := by
    ext ⟨x, c⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun c ↦ ((hf c) hs).prod (measurableSet_singleton c)

private lemma measurable_blurredDensity_emp {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {x : Ω → Fin n → Euc d} (hx : Measurable x) {u : Ω → Euc d} (hu : Measurable u)
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun ω ↦ blurredDensity (empMeasure (x ω)) ψ h (u ω) := by
  have hk := isKernel_scaledKernel hψ hh
  have heq : (fun ω ↦ blurredDensity (empMeasure (x ω)) ψ h (u ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (u ω - x ω i) := by
    ext ω; exact blurredDensity_empMeasure (x ω) ψ h (u ω)
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact hk.measurable.comp (hu.sub ((measurable_pi_apply i).comp hx))

private lemma measurable_ratioDensity_emp {Ω : Type*} [MeasurableSpace Ω] {d n m : ℕ}
    {x : Ω → Fin n → Euc d} (hx : Measurable x) {y : Ω → Fin m → Euc d} (hy : Measurable y)
    {u : Ω → Euc d} (hu : Measurable u) {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun ω ↦ ratioDensity (empMeasure (x ω)) (empMeasure (y ω)) ψ h (u ω) := by
  have hp := measurable_blurredDensity_emp hx hu hψ hh
  have hq := measurable_blurredDensity_emp hy hu hψ hh
  simp_rw [ratioDensity_def]
  refine Measurable.ite (measurableSet_eq_fun (hp.add hq) measurable_const) measurable_const ?_
  exact (continuous_abs.measurable.comp (hp.sub hq)).div ((hp.add hq).div_const 2)

/-- Joint measurability of `mcEstEmp` in the two-sample pair `(x, y)` and Monte Carlo block `u`. -/
theorem measurable_mcEstEmp_pair {d n m B : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d))) × McBlockU n m B d ↦
      mcEstEmp ψ h q.1.1 q.1.2 q.2 := by
  have heq : (fun q : ((Fin n → Euc d) × (Fin m → Euc d)) × McBlockU n m B d ↦
      mcEstEmp ψ h q.1.1 q.1.2 q.2) =
      fun q ↦ (2 * (B : ℝ))⁻¹ * ∑ k : Fin B, ratioDensity (empMeasure q.1.1) (empMeasure q.1.2)
        ψ h ((if (q.2 k).1.1 then q.1.1 (q.2 k).1.2.1 else q.1.2 (q.2 k).1.2.2) +
          h • (q.2 k).2) := by
    ext q; simp only [mcEstEmp_def, mcPairDist_def]
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  refine measurable_ratioDensity_emp (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) ?_ hψ hh
  have h1 : Measurable fun q : ((Fin n → Euc d) × (Fin m → Euc d)) × McBlockU n m B d ↦
      if (q.2 k).1.1 then q.1.1 (q.2 k).1.2.1 else q.1.2 (q.2 k).1.2.2 := by
    have hidx : Measurable (fun p : ((Fin n → Euc d) × (Fin m → Euc d)) ×
        (Bool × Fin n × Fin m) ↦ if p.2.1 then p.1.1 p.2.2.1 else p.1.2 p.2.2.2) := by
      refine measurable_prod_finite fun c ↦ ?_
      rcases c with ⟨b, i, j⟩
      cases b
      · exact (measurable_pi_apply j).comp measurable_snd
      · exact (measurable_pi_apply i).comp measurable_fst
    exact hidx.comp (measurable_fst.prodMk
      (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)))
  have h2 : Measurable fun q : ((Fin n → Euc d) × (Fin m → Euc d)) × McBlockU n m B d ↦
      h • (q.2 k).2 :=
    (continuous_const_smul h).measurable.comp
      (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))
  exact h1.add h2

/-- Joint measurability of `mcSplitEmp` in the sample `x` and block `u`. -/
theorem measurable_mcSplitEmp {d n B : ℕ} (hn : 1 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × McBlockS n B d ↦
      mcSplitEmp hn ψ h q.1 q.2 := by
  have heq : (fun q : (Fin n → Euc d) × McBlockS n B d ↦ mcSplitEmp hn ψ h q.1 q.2) =
      fun q ↦ (2 * (B : ℝ))⁻¹ * ∑ k : Fin B, ratioDensity
        (empMeasure (fun i : Fin (n / 2) ↦
          q.1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩))
        (empMeasure (fun j : Fin (n - n / 2) ↦
          q.1 ⟨n / 2 + j.1, by have := j.2; have := Nat.div_le_self n 2; omega⟩))
        ψ h ((if (q.2 k).1.1 then q.1 ⟨min (q.2 k).1.2.1.1 (n - 1), by omega⟩
          else q.1 ⟨min (n / 2 + (q.2 k).1.2.2.1) (n - 1), by omega⟩) + h • (q.2 k).2) := by
    ext q; simp only [mcSplitEmp_def, mcPairDist_def, splitEmpMeasure1_def, splitEmpMeasure2_def]
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have hx1 : Measurable fun q : (Fin n → Euc d) × McBlockS n B d ↦
      fun i : Fin (n / 2) ↦ q.1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩ :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_fst
  have hx2 : Measurable fun q : (Fin n → Euc d) × McBlockS n B d ↦
      fun j : Fin (n - n / 2) ↦
        q.1 ⟨n / 2 + j.1, by have := j.2; have := Nat.div_le_self n 2; omega⟩ :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp measurable_fst
  refine measurable_ratioDensity_emp hx1 hx2 ?_ hψ hh
  have h1 : Measurable fun q : (Fin n → Euc d) × McBlockS n B d ↦
      if (q.2 k).1.1 then q.1 ⟨min (q.2 k).1.2.1.1 (n - 1), by omega⟩
      else q.1 ⟨min (n / 2 + (q.2 k).1.2.2.1) (n - 1), by omega⟩ := by
    have hidx : Measurable (fun p : (Fin n → Euc d) ×
        (Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1)) ↦
        if p.2.1 then p.1 ⟨min p.2.2.1.1 (n - 1), by omega⟩
        else p.1 ⟨min (n / 2 + p.2.2.2.1) (n - 1), by omega⟩) := by
      refine measurable_prod_finite fun c ↦ ?_
      rcases c with ⟨b, i, j⟩
      cases b
      · exact measurable_pi_apply (⟨min (n / 2 + j.1) (n - 1), by omega⟩ : Fin n)
      · exact measurable_pi_apply (⟨min i.1 (n - 1), by omega⟩ : Fin n)
    exact hidx.comp (measurable_fst.prodMk
      (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)))
  have h2 : Measurable fun q : (Fin n → Euc d) × McBlockS n B d ↦ h • (q.2 k).2 :=
    (continuous_const_smul h).measurable.comp
      (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))
  exact h1.add h2

/-- Joint measurability of `mcSplitEmp` in the first sample of `(x, y)` and block `u`. -/
theorem measurable_mcSplitEmp_pair {d n m B : ℕ} (hn : 1 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d))) × McBlockS n B d ↦
      mcSplitEmp hn ψ h q.1.1 q.2 :=
  (measurable_mcSplitEmp hn hψ hh).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- Joint measurability of `mcSplitEmp` in the second sample of `(x, y)` and block `u`. -/
theorem measurable_mcSplitEmp_pair_snd {d n m B : ℕ} (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d))) × McBlockS m B d ↦
      mcSplitEmp hm ψ h q.1.2 q.2 :=
  (measurable_mcSplitEmp hm hψ hh).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- Range bounds `0 ≤ mcPairDist P Q ψ h w ξ ≤ 1`. -/
theorem mcPairDist_bounds {d B : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (w ξ : Fin B → EuclideanSpace ℝ (Fin d)) :
    0 ≤ mcPairDist P Q ψ h w ξ ∧ mcPairDist P Q ψ h w ξ ≤ 1 := by
  rw [mcPairDist_def]
  have h0 : 0 ≤ (2 * (B : ℝ))⁻¹ * ∑ k : Fin B, ratioDensity P Q ψ h (w k + h • ξ k) :=
    mul_nonneg (inv_nonneg.2 (by positivity))
      (Finset.sum_nonneg fun k _ ↦ ratioDensity_nonneg P Q hψ hh _)
  refine ⟨h0, ?_⟩
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (Nat.pos_of_ne_zero hB)
    calc (2 * (B : ℝ))⁻¹ * ∑ k : Fin B, ratioDensity P Q ψ h (w k + h • ξ k)
        ≤ (2 * (B : ℝ))⁻¹ * ∑ _k : Fin B, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ ratioDensity_le_two P Q hψ hh _) (by positivity)
      _ = (2 * (B : ℝ))⁻¹ * (2 * (B : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Single-block bounded-difference bound `B⁻¹` for `mcPairDist`. -/
theorem mcPairDist_coord_bd {d B : ℕ} (hB : 1 ≤ B) {β : Type*}
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (w ξ : β → EuclideanSpace ℝ (Fin d)) (u : Fin B → β) (k : Fin B) (v : β) :
    |mcPairDist P Q ψ h (fun j ↦ w (Function.update u k v j))
          (fun j ↦ ξ (Function.update u k v j)) -
        mcPairDist P Q ψ h (fun j ↦ w (u j)) (fun j ↦ ξ (u j))| ≤ (B : ℝ)⁻¹ := by
  rw [mcPairDist_def, mcPairDist_def, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [Function.update_of_ne hjk])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim),
    Function.update_self, abs_mul, abs_of_nonneg (inv_nonneg.2 (by positivity))]
  have ha0 := ratioDensity_nonneg P Q hψ hh (w v + h • ξ v)
  have ha2 := ratioDensity_le_two P Q hψ hh (w v + h • ξ v)
  have hb0 := ratioDensity_nonneg P Q hψ hh (w (u k) + h • ξ (u k))
  have hb2 := ratioDensity_le_two P Q hψ hh (w (u k) + h • ξ (u k))
  have habs : |ratioDensity P Q ψ h (w v + h • ξ v) -
      ratioDensity P Q ψ h (w (u k) + h • ξ (u k))| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 hB
  calc (2 * (B : ℝ))⁻¹ * |ratioDensity P Q ψ h (w v + h • ξ v) -
          ratioDensity P Q ψ h (w (u k) + h • ξ (u k))|
      ≤ (2 * (B : ℝ))⁻¹ * 2 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (B : ℝ)⁻¹ := by field_simp [hBpos.ne']

private lemma integral_mcPairDist_fintype {d B : ℕ} (hB : 1 ≤ B)
    {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (w₀ : κ → Euc d) (P Q : Measure (Euc d)) [SFinite P] [SFinite Q]
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    let μκ : Measure (κ × Euc d) := (uniformOn (univ : Set κ)).prod (kernelMeasure ψ)
    ∫ u : Fin B → κ × Euc d,
        mcPairDist P Q ψ h (fun k ↦ w₀ (u k).1) (fun k ↦ (u k).2) ∂Measure.pi (fun _ ↦ μκ) =
      (1 / 2 : ℝ) * ∫ z : Euc d,
        ((Fintype.card κ : ℝ)⁻¹ * ∑ c : κ, scaledKernel d ψ h (z - w₀ c)) *
          ratioDensity P Q ψ h z ∂volume := by
  dsimp only
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have : IsProbabilityMeasure (uniformOn (univ : Set κ)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨Classical.arbitrary κ, Set.mem_univ _⟩
  let μκ : Measure (κ × Euc d) := (uniformOn (univ : Set κ)).prod (kernelMeasure ψ)
  have hm_g : Measurable (ratioDensity P Q ψ h) := measurable_ratioDensity P Q hψ hh
  have hm_pair : Measurable fun p : κ × Euc d ↦
      ratioDensity P Q ψ h (w₀ p.1 + h • p.2) :=
    hm_g.comp (((measurable_of_finite w₀).comp measurable_fst).add
      ((continuous_const_smul h).measurable.comp measurable_snd))
  have hint_pair : Integrable (fun p : κ × Euc d ↦
      ratioDensity P Q ψ h (w₀ p.1 + h • p.2)) μκ :=
    Integrable.of_bound hm_pair.aestronglyMeasurable 2 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ratioDensity_nonneg P Q hψ hh _)]
      exact ratioDensity_le_two P Q hψ hh _)
  have hsingle (c : κ) : ∫ ξ : Euc d, ratioDensity P Q ψ h (w₀ c + h • ξ) ∂kernelMeasure ψ =
      ∫ z : Euc d, scaledKernel d ψ h (z - w₀ c) * ratioDensity P Q ψ h z ∂volume := by
    have hmap : (kernelMeasure ψ).map (fun ξ ↦ w₀ c + h • ξ) =
        Measure.dirac (w₀ c) ∗ scaledKernelMeasure ψ h := by
      rw [Measure.dirac_conv, scaledKernelMeasure_def,
        Measure.map_map (measurable_const_add (w₀ c)) (continuous_const_smul h).measurable]
      rfl
    have hwd : Measure.dirac (w₀ c) ∗ scaledKernelMeasure ψ h =
        volume.withDensity fun z ↦ ENNReal.ofReal (scaledKernel d ψ h (z - w₀ c)) := by
      rw [conv_scaledKernelMeasure_eq_withDensity (Measure.dirac (w₀ c)) hψ hh]
      congr 1; ext z
      have hsm : StronglyMeasurable fun x : Euc d ↦ scaledKernel d ψ h (z - x) :=
        ((isKernel_scaledKernel hψ hh).measurable.comp
          (measurable_const.sub measurable_id :
            Measurable fun x : Euc d ↦ z - x)).stronglyMeasurable
      rw [blurredDensity_def, integral_dirac' _ (w₀ c) hsm]
    have hmeas_add : Measurable fun ξ : Euc d ↦ w₀ c + h • ξ :=
      (measurable_const_add (w₀ c)).comp (continuous_const_smul h).measurable
    have hm_dens : Measurable fun z : Euc d ↦ ENNReal.ofReal (scaledKernel d ψ h (z - w₀ c)) :=
      ((isKernel_scaledKernel hψ hh).measurable.comp
        (measurable_id.sub measurable_const : Measurable fun z : Euc d ↦ z - w₀ c)).ennreal_ofReal
    rw [← integral_map hmeas_add.aemeasurable hm_g.aestronglyMeasurable, hmap, hwd,
      integral_withDensity_eq_integral_toReal_smul hm_dens (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top) (ratioDensity P Q ψ h)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal ((isKernel_scaledKernel hψ hh).nonneg _), smul_eq_mul]
  have hint_prod (c : κ) : Integrable (fun z : Euc d ↦
      scaledKernel d ψ h (z - w₀ c) * ratioDensity P Q ψ h z) volume := by
    have hk_int : Integrable (fun z : Euc d ↦ scaledKernel d ψ h (z - w₀ c)) volume := by
      have heq : (fun z : Euc d ↦ scaledKernel d ψ h (z - w₀ c)) =
          blurredDensity (Measure.dirac (w₀ c)) ψ h := by
        ext z
        have hsm : StronglyMeasurable fun x : Euc d ↦ scaledKernel d ψ h (z - x) :=
          ((isKernel_scaledKernel hψ hh).measurable.comp
            (measurable_const.sub measurable_id :
              Measurable fun x : Euc d ↦ z - x)).stronglyMeasurable
        rw [blurredDensity_def, integral_dirac' _ (w₀ c) hsm]
      rw [heq]; exact integrable_blurredDensity (Measure.dirac (w₀ c)) hψ hh
    have hcomm := hk_int.bdd_mul hm_g.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ratioDensity_nonneg P Q hψ hh z)]
      exact ratioDensity_le_two P Q hψ hh z)
    simpa only [mul_comm] using hcomm
  have h1 : ∫ p : κ × Euc d, ratioDensity P Q ψ h (w₀ p.1 + h • p.2) ∂μκ =
      ∫ z : Euc d, ((Fintype.card κ : ℝ)⁻¹ * ∑ c : κ, scaledKernel d ψ h (z - w₀ c)) *
        ratioDensity P Q ψ h z ∂volume := by
    rw [integral_prod _ hint_pair, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    simp_rw [hsingle, ← integral_finsetSum Finset.univ fun c _ ↦ hint_prod c,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hcoord (k : Fin B) : ∫ u : Fin B → κ × Euc d,
      ratioDensity P Q ψ h (w₀ (u k).1 + h • (u k).2) ∂Measure.pi (fun _ ↦ μκ) =
      ∫ p : κ × Euc d, ratioDensity P Q ψ h (w₀ p.1 + h • p.2) ∂μκ := by
    have hmp_eval : MeasurePreserving (fun u : Fin B → κ × Euc d ↦ u k)
        (Measure.pi fun _ ↦ μκ) μκ :=
      measurePreserving_eval (fun _ : Fin B ↦ μκ) k
    rw [← integral_map hmp_eval.measurable.aemeasurable hm_pair.aestronglyMeasurable,
      hmp_eval.map_eq]
  have hint_k (k : Fin B) : Integrable (fun u : Fin B → κ × Euc d ↦
      ratioDensity P Q ψ h (w₀ (u k).1 + h • (u k).2)) (Measure.pi (fun _ ↦ μκ)) :=
    Integrable.of_bound (hm_pair.comp (measurable_pi_apply k)).aestronglyMeasurable 2
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (ratioDensity_nonneg P Q hψ hh _)]
        exact ratioDensity_le_two P Q hψ hh _)
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp_rw [mcPairDist_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1]
  have hpref : (2 * (B : ℝ))⁻¹ * ((B : ℝ) *
      ∫ z : Euc d, ((Fintype.card κ : ℝ)⁻¹ * ∑ c : κ, scaledKernel d ψ h (z - w₀ c)) *
        ratioDensity P Q ψ h z ∂volume) =
      (1 / 2 : ℝ) * ∫ z : Euc d, ((Fintype.card κ : ℝ)⁻¹ * ∑ c : κ, scaledKernel d ψ h (z - w₀ c)) *
        ratioDensity P Q ψ h z ∂volume := by
    field_simp [hB0]
  exact hpref

/-- Unbiasedness of `mcEstEmp` over the `McBlockU` seed measure. -/
theorem integral_mcEstEmp_eq {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    let μU : Measure (McBlockU n m B d) :=
      Measure.pi fun _ ↦ (uniformOn (univ : Set (Bool × Fin n × Fin m))).prod (kernelMeasure ψ)
    ∫ u : McBlockU n m B d, mcEstEmp ψ h x y u ∂μU =
      blurredTvDist (empMeasure x) (empMeasure y) ψ h := by
  dsimp only
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have := isProbabilityMeasure_empMeasure hn x
  have := isProbabilityMeasure_empMeasure hm y
  let w₀ : Bool × Fin n × Fin m → Euc d := fun t ↦ if t.1 then x t.2.1 else y t.2.2
  have heq : (fun u : McBlockU n m B d ↦ mcEstEmp ψ h x y u) =
      fun u ↦ mcPairDist (empMeasure x) (empMeasure y) ψ h
        (fun k ↦ w₀ (u k).1) (fun k ↦ (u k).2) := by
    ext u; exact mcEstEmp_def ψ h x y u
  rw [heq, integral_mcPairDist_fintype hB w₀ (empMeasure x) (empMeasure y) hψ hh,
    blurredTvDist_eq_half_integral_abs_sub _ _ hψ hh]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum_w₀ : (Fintype.card (Bool × Fin n × Fin m) : ℝ)⁻¹ *
      ∑ c : Bool × Fin n × Fin m, scaledKernel d ψ h (z - w₀ c) =
      (blurredDensity (empMeasure x) ψ h z + blurredDensity (empMeasure y) ψ h z) / 2 := by
    have hcard : (Fintype.card (Bool × Fin n × Fin m) : ℝ) = 2 * (n : ℝ) * (m : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
    have hsum_split : ∑ c : Bool × Fin n × Fin m, scaledKernel d ψ h (z - w₀ c) =
        (m : ℝ) * (∑ i : Fin n, scaledKernel d ψ h (z - x i)) +
          (n : ℝ) * (∑ j : Fin m, scaledKernel d ψ h (z - y j)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [w₀, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum]
    rw [hcard, hsum_split, blurredDensity_empMeasure, blurredDensity_empMeasure]
    field_simp [hn0, hm0]
  rw [hsum_w₀, ratioDensity_def]
  split_ifs with hz0
  · have hpx : 0 ≤ blurredDensity (empMeasure x) ψ h z := blurredDensity_nonneg _ hψ hh z
    have hpy : 0 ≤ blurredDensity (empMeasure y) ψ h z := blurredDensity_nonneg _ hψ hh z
    have hx0 : blurredDensity (empMeasure x) ψ h z = 0 := by linarith
    have hy0 : blurredDensity (empMeasure y) ψ h z = 0 := by linarith
    simp [hx0, hy0]
  · have hpos : (blurredDensity (empMeasure x) ψ h z +
        blurredDensity (empMeasure y) ψ h z) / 2 ≠ 0 := fun h' ↦ hz0 (by linarith)
    field_simp [hpos]

/-- Unbiasedness of `mcSplitEmp` over the `McBlockS` seed measure for `n ≥ 2`. -/
theorem integral_mcSplitEmp_eq {d n B : ℕ} (hn1 : 1 ≤ n) (hn : 2 ≤ n) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let μS : Measure (McBlockS n B d) :=
      Measure.pi fun _ ↦
        (uniformOn (univ : Set (Bool × Fin (max (n / 2) 1) ×
          Fin (max (n - n / 2) 1)))).prod (kernelMeasure ψ)
    ∫ u : McBlockS n B d, mcSplitEmp hn1 ψ h x u ∂μS =
      blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h := by
  dsimp only
  have : NeZero (max (n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (n - n / 2) 1) := ⟨by omega⟩
  have := isProbabilityMeasure_splitEmpMeasure1 hn x
  have := isProbabilityMeasure_splitEmpMeasure2 hn x
  have h1 : 1 ≤ n / 2 := Nat.div_pos hn two_pos
  have h2 : 1 ≤ n - n / 2 := by omega
  let w₀ : Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1) → Euc d := fun t ↦
    if t.1 then x ⟨min t.2.1.1 (n - 1), by omega⟩
    else x ⟨min (n / 2 + t.2.2.1) (n - 1), by omega⟩
  have heq : (fun u : McBlockS n B d ↦ mcSplitEmp hn1 ψ h x u) =
      fun u ↦ mcPairDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h
        (fun k ↦ w₀ (u k).1) (fun k ↦ (u k).2) := by
    ext u; exact mcSplitEmp_def hn1 ψ h x u
  rw [heq, integral_mcPairDist_fintype hB w₀ (splitEmpMeasure1 x) (splitEmpMeasure2 x) hψ hh,
    blurredTvDist_eq_half_integral_abs_sub _ _ hψ hh]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hn1' : max (n / 2) 1 = n / 2 := max_eq_left h1
  have hn2' : max (n - n / 2) 1 = n - n / 2 := max_eq_left h2
  have hsum1 : ∑ i : Fin (max (n / 2) 1),
      scaledKernel d ψ h (z - x ⟨min i.1 (n - 1), by omega⟩) =
      ∑ i : Fin (n / 2),
        scaledKernel d ψ h (z - x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩) := by
    refine Fintype.sum_equiv (finCongr hn1') _ _ fun i ↦ ?_
    have hi : (⟨min i.1 (n - 1), by omega⟩ : Fin n) =
        ⟨(finCongr hn1' i).1, lt_of_lt_of_le (finCongr hn1' i).2 (Nat.div_le_self n 2)⟩ := by
      simp only [Fin.ext_iff, finCongr_apply, Fin.val_cast]
      have hi2 : i.1 < n / 2 := lt_of_lt_of_le i.2 hn1'.le
      have := Nat.div_le_self n 2
      omega
    rw [hi]
  have hsum2 : ∑ j : Fin (max (n - n / 2) 1),
      scaledKernel d ψ h (z - x ⟨min (n / 2 + j.1) (n - 1), by omega⟩) =
      ∑ j : Fin (n - n / 2), scaledKernel d ψ h (z - x ⟨n / 2 + j.1,
        by have := j.2; have := Nat.div_le_self n 2; omega⟩) := by
    refine Fintype.sum_equiv (finCongr hn2') _ _ fun j ↦ ?_
    have hj : (⟨min (n / 2 + j.1) (n - 1), by omega⟩ : Fin n) =
        ⟨n / 2 + (finCongr hn2' j).1, by
          have := (finCongr hn2' j).2; have := Nat.div_le_self n 2; omega⟩ := by
      simp only [Fin.ext_iff, finCongr_apply, Fin.val_cast]
      have hj2 : j.1 < n - n / 2 := lt_of_lt_of_le j.2 hn2'.le
      have := Nat.div_le_self n 2
      omega
    rw [hj]
  have hsum_w₀ : (Fintype.card (Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1)) : ℝ)⁻¹ *
      ∑ c : Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1),
        scaledKernel d ψ h (z - w₀ c) =
      (blurredDensity (splitEmpMeasure1 x) ψ h z +
        blurredDensity (splitEmpMeasure2 x) ψ h z) / 2 := by
    have hcard :
        (Fintype.card (Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1)) : ℝ) =
          2 * ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hn1', hn2']; ring
    have hsum_split : ∑ c : Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1),
        scaledKernel d ψ h (z - w₀ c) =
        ((n - n / 2 : ℕ) : ℝ) * (∑ i : Fin (n / 2),
          scaledKernel d ψ h (z - x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)) +
        ((n / 2 : ℕ) : ℝ) * (∑ j : Fin (n - n / 2),
          scaledKernel d ψ h (z - x ⟨n / 2 + j.1,
            by have := j.2; have := Nat.div_le_self n 2; omega⟩)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have ht : (∑ p : Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1),
          scaledKernel d ψ h (z - w₀ (true, p))) =
          ((n - n / 2 : ℕ) : ℝ) * ∑ i : Fin (n / 2),
            scaledKernel d ψ h (z - x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩) := by
        rw [Fintype.sum_prod_type]
        have hw_t (i : Fin (max (n / 2) 1)) (j : Fin (max (n - n / 2) 1)) :
            w₀ (true, (i, j)) = x ⟨min i.1 (n - 1), by omega⟩ := rfl
        simp_rw [hw_t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn2',
          ← Finset.mul_sum, hsum1]
      have hf : (∑ p : Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1),
          scaledKernel d ψ h (z - w₀ (false, p))) =
          ((n / 2 : ℕ) : ℝ) * ∑ j : Fin (n - n / 2),
            scaledKernel d ψ h (z - x ⟨n / 2 + j.1,
              by have := j.2; have := Nat.div_le_self n 2; omega⟩) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hw_f (j : Fin (max (n - n / 2) 1)) (i : Fin (max (n / 2) 1)) :
            w₀ (false, (i, j)) = x ⟨min (n / 2 + j.1) (n - 1), by omega⟩ := rfl
        simp_rw [hw_f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn1',
          ← Finset.mul_sum, hsum2]
      rw [ht, hf]
    have h10 : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h20 : ((n - n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hcard, hsum_split, splitEmpMeasure1_def, splitEmpMeasure2_def,
      blurredDensity_empMeasure, blurredDensity_empMeasure]
    field_simp [h10, h20]
  rw [hsum_w₀, ratioDensity_def]
  split_ifs with hz0
  · have hpx : 0 ≤ blurredDensity (splitEmpMeasure1 x) ψ h z := blurredDensity_nonneg _ hψ hh z
    have hpy : 0 ≤ blurredDensity (splitEmpMeasure2 x) ψ h z := blurredDensity_nonneg _ hψ hh z
    have hx0 : blurredDensity (splitEmpMeasure1 x) ψ h z = 0 := by linarith
    have hy0 : blurredDensity (splitEmpMeasure2 x) ψ h z = 0 := by linarith
    simp [hx0, hy0]
  · have hpos : (blurredDensity (splitEmpMeasure1 x) ψ h z +
        blurredDensity (splitEmpMeasure2 x) ψ h z) / 2 ≠ 0 := fun h' ↦ hz0 (by linarith)
    field_simp [hpos]

/-- Concentration of `mcEstEmp` around `blurredTvDist (empMeasure x) (empMeasure y)` on the unit
interval seed `ζ : I`. -/
theorem mcEstEmp_upper_tail {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h β : ℝ} (hh : 0 < h)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    1 - β ≤ (volume : Measure I).real
      {ζ | blurredTvDist (empMeasure x) (empMeasure y) ψ h ≤
        mcEstEmp ψ h x y (mcSeedDecode n m B hn hm hψ ζ).1 + mcEpsTerm B β} := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero (max (n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (n - n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m - m / 2) 1) := ⟨by omega⟩
  let mU : Measure ((Bool × Fin n × Fin m) × Euc d) :=
    (uniformOn (univ : Set (Bool × Fin n × Fin m))).prod (kernelMeasure ψ)
  let μU : Measure (McBlockU n m B d) := Measure.pi fun _ : Fin B ↦ mU
  let w₀ : Bool × Fin n × Fin m → Euc d := fun t ↦ if t.1 then x t.2.1 else y t.2.2
  let F : McBlockU n m B d → ℝ := fun u ↦ mcEstEmp ψ h x y u
  have hF_meas : Measurable F :=
    (measurable_mcEstEmp_pair hψ hh).comp
      ((measurable_const : Measurable fun _ : McBlockU n m B d ↦ (x, y)).prodMk measurable_id)
  have hbd : HasBoundedDifferences F (fun _ ↦ (B : ℝ)⁻¹) := by
    refine hasBoundedDifferences_iff_update.2 fun k u v ↦ ?_
    simp only [F, mcEstEmp_def]
    exact mcPairDist_coord_bd hB (empMeasure x) (empMeasure y) hψ hh
      (fun t : (Bool × Fin n × Fin m) × Euc d ↦ w₀ t.1) Prod.snd u k v
  have htail := hbd.measureReal_sub_integral_le_neg_le (fun _ : Fin B ↦ mU) hF_meas
    (mcEpsTerm_nonneg B β)
  have hsum : ∑ _k : Fin B, ((B : ℝ)⁻¹) ^ 2 = (B : ℝ)⁻¹ := by
    have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hB0]
  have hexp : Real.exp (-2 * mcEpsTerm B β ^ 2 / ∑ _k : Fin B, ((B : ℝ)⁻¹) ^ 2) = β := by
    have hB0 : (0 : ℝ) < B := Nat.cast_pos.2 hB
    have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ0).2 hβ1.le)
    have hsq : mcEpsTerm B β ^ 2 = Real.log (1 / β) / (2 * (B : ℝ)) := by
      rw [mcEpsTerm_def, Real.sq_sqrt (div_nonneg hlog (by positivity))]
    rw [hsum, hsq]
    have heq : -2 * (Real.log (1 / β) / (2 * (B : ℝ))) / (B : ℝ)⁻¹ = -Real.log (1 / β) := by
      field_simp [hB0.ne']
    rw [heq, Real.exp_neg, Real.exp_log (one_div_pos.2 hβ0), one_div, inv_inv]
  rw [hexp] at htail
  have hI : ∫ u : McBlockU n m B d, F u ∂μU = blurredTvDist (empMeasure x) (empMeasure y) ψ h :=
    integral_mcEstEmp_eq hn hm hB hψ hh x y
  have hmap_fst : (volume : Measure I).map (fun ζ ↦ (mcSeedDecode n m B hn hm hψ ζ).1) = μU := by
    change (volume : Measure I).map (Prod.fst ∘ mcSeedDecode n m B hn hm hψ) = μU
    rw [← Measure.map_map measurable_fst (measurable_mcSeedDecode n m B hn hm hψ),
      map_volume_mcSeedDecode, coe_mcSeedProbMeasure]
    exact Measure.fst_prod
  let T : Set (McBlockU n m B d) :=
    {u | blurredTvDist (empMeasure x) (empMeasure y) ψ h ≤ F u + mcEpsTerm B β}
  have hT_meas : MeasurableSet T := measurableSet_le measurable_const (hF_meas.add measurable_const)
  have hcompl_sub : Tᶜ ⊆ {u | F u - ∫ y, F y ∂μU ≤ -mcEpsTerm B β} := fun u hu ↦ by
    simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hu ⊢
    linarith [hI]
  have hcompl_le : μU.real Tᶜ ≤ β := (measureReal_mono hcompl_sub).trans htail
  rw [measureReal_compl hT_meas, probReal_univ] at hcompl_le
  have hpre : ((fun ζ ↦ (mcSeedDecode n m B hn hm hψ ζ).1) ⁻¹' T) =
      {ζ | blurredTvDist (empMeasure x) (empMeasure y) ψ h ≤
        mcEstEmp ψ h x y (mcSeedDecode n m B hn hm hψ ζ).1 + mcEpsTerm B β} := rfl
  have hmp_fst : MeasurePreserving (fun ζ ↦ (mcSeedDecode n m B hn hm hψ ζ).1)
      (volume : Measure I) μU :=
    ⟨measurable_fst.comp (measurable_mcSeedDecode n m B hn hm hψ), hmap_fst⟩
  rw [← hpre, hmp_fst.measureReal_preimage hT_meas.nullMeasurableSet]
  linarith

/-- Two-sample Fubini lift of `mcEstEmp_upper_tail` to `randomizedSampleLaw n m P Q`. -/
theorem randomizedSampleLaw_mcEstEmp_upper_tail {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hB : 1 ≤ B) (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h β : ℝ} (hh : 0 < h)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 - β ≤ (randomizedSampleLaw n m P Q).real
      {z | blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h ≤
        mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 + mcEpsTerm B β} := by
  let S : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    {z | blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h ≤
      mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 + mcEpsTerm B β}
  have hmc_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 :=
    (measurable_mcEstEmp_pair hψ hh).comp
      (measurable_fst.prodMk (measurable_fst.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd)))
  have hS_meas : MeasurableSet S := measurableSet_le
    ((measurable_blurredTvDist_emp hn hm hψ hh).comp measurable_fst)
    (hmc_meas.add measurable_const)
  have hpt (p : (Fin n → Euc d) × (Fin m → Euc d)) :
      ENNReal.ofReal (1 - β) ≤ (volume : Measure I) ((Prod.mk p) ⁻¹' S) := by
    have h0 := mcEstEmp_upper_tail hn hm hB hψ hh hβ0 hβ1 p.1 p.2
    rw [measureReal_def] at h0
    exact (ENNReal.ofReal_le_ofReal h0).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hS_enn : ENNReal.ofReal (1 - β) ≤ randomizedSampleLaw n m P Q S := by
    rw [randomizedSampleLaw_def, Measure.prod_apply hS_meas]
    calc ENNReal.ofReal (1 - β)
        = ∫⁻ _p, ENNReal.ofReal (1 - β) ∂twoSampleLaw n m P Q := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ p, (volume : Measure I) ((Prod.mk p) ⁻¹' S) ∂twoSampleLaw n m P Q :=
          lintegral_mono hpt
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hS_enn
  rw [ENNReal.toReal_ofReal (sub_nonneg.2 hβ1.le), ← measureReal_def] at hreal
  exact hreal

end MonteCarloHelpers

end Papers.arxiv_2602_05862
