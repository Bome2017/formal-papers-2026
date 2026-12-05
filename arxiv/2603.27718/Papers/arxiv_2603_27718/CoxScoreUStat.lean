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
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Degenerate U-Statistic Decomposition for the Truncated Cox Partial-Likelihood Score

This module proves `L²` concentration bounds for empirical risk-set averages and degenerate
U-statistics under `Measure.pi`, establishing convergence in probability of the scaled difference
between the truncated Cox partial-likelihood score on `[0, τ]` and its i.i.d. martingale sum
(Section 7, `secSynthetic`, `examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716;
note line 711 prints product index `l` with `\mathscr{R}_j`) of H. S. Battey and N. Reid,
*Induced replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».ae_pi_mem_of_ae`, `integrable_and_integral_sq_avg_le`:
  `O(1 / b)` second-moment bound for centered empirical risk-set averages under product measures.
* `Papers.«arxiv-2603.27718».tendstoInMeasure_coxWeightedScore_Icc_sub_martingale`: convergence in
  probability of the truncated Cox score minus its i.i.d. martingale sum as `b → ∞`.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

section CoxScoreUStat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_eval₂ {α : Type*} [MeasurableSpace α] {b : ℕ}
    {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) (i j : Fin b) :
    Measurable (fun X : Fin b → α ↦ f (X i) (X j)) :=
  show Measurable (Function.uncurry f ∘ fun X : Fin b → α ↦ (X i, X j)) from
    hf.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

lemma ae_pi_mem_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {S : Set α} (hS : ∀ᵐ p ∂ν, p ∈ S) (b : ℕ) :
    ∀ᵐ X : Fin b → α ∂(Measure.pi fun _ : Fin b ↦ ν), ∀ i : Fin b, X i ∈ S :=
  ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin b ↦ ν) i).quasiMeasurePreserving.ae hS

private lemma integral_pi_update_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {b : ℕ} {S : Set α} (hS : ∀ᵐ p ∂ν, p ∈ S) {g : (Fin b → α) → ℝ}
    (hg_int : Integrable g (Measure.pi fun _ : Fin b ↦ ν)) (k : Fin b)
    (hzero : ∀ X : Fin b → α, (∀ j, X j ∈ S) → ∫ y : α, g (Function.update X k y) ∂ν = 0) :
    ∫ X : Fin b → α, g X ∂(Measure.pi fun _ : Fin b ↦ ν) = 0 := by
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin b ↦ ν) k hg_int]
  exact integral_eq_zero_of_ae ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ hzero X hX)

private lemma integral_sq_sum_erase_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {b : ℕ} {S : Set α} (hS : ∀ᵐ p ∂ν, p ∈ S)
    {f : α → α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hmeas : Measurable (Function.uncurry f))
    (hbdd : ∀ p ∈ S, ∀ q ∈ S, |f p q| ≤ M) (hzero : ∀ p ∈ S, ∫ q, f p q ∂ν = 0) (i : Fin b) :
    ∫ X : Fin b → α, (∑ j ∈ Finset.univ.erase i, f (X i) (X j)) ^ 2
        ∂(Measure.pi fun _ : Fin b ↦ ν) ≤ (b : ℝ) * M ^ 2 := by
  let P_b := Measure.pi fun _ : Fin b ↦ ν
  have hf_int : ∀ j k : Fin b, Integrable (fun X : Fin b → α ↦ f (X i) (X j) * f (X i) (X k))
      P_b := fun j k ↦
    Integrable.of_bound ((measurable_eval₂ hmeas i j).mul
      (measurable_eval₂ hmeas i k)).aestronglyMeasurable (M ^ 2)
      ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hbdd _ (hX i) _ (hX j)) (hbdd _ (hX i) _ (hX k)) (abs_nonneg _) hM)
  have hexp : (fun X : Fin b → α ↦ (∑ j ∈ Finset.univ.erase i, f (X i) (X j)) ^ 2) = fun X ↦
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, f (X i) (X j) * f (X i) (X k) := by
    ext X; rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finset_sum_local _ fun j _ ↦
    integrable_finset_sum_local _ fun k _ ↦ hf_int j k]
  calc ∑ j ∈ Finset.univ.erase i,
        ∫ X, (∑ k ∈ Finset.univ.erase i, f (X i) (X j) * f (X i) (X k)) ∂P_b
      = ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          ∫ X, f (X i) (X j) * f (X i) (X k) ∂P_b :=
        Finset.sum_congr rfl fun j _ ↦ integral_finset_sum_local _ fun k _ ↦ hf_int j k
    _ ≤ ∑ _j ∈ Finset.univ.erase i, M ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hdiag : ∑ k ∈ Finset.univ.erase i, ∫ X, f (X i) (X j) * f (X i) (X k) ∂P_b =
            ∫ X, f (X i) (X j) * f (X i) (X j) ∂P_b := by
          refine Finset.sum_eq_single j (fun k hk hkj ↦ ?_) (fun hnot ↦ absurd hj hnot)
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          refine integral_pi_update_zero hS (hf_int j k) k fun X hX ↦ ?_
          have hupd : (fun y : α ↦ f (Function.update X k y i) (Function.update X k y j) *
              f (Function.update X k y i) (Function.update X k y k)) =
              fun y ↦ f (X i) (X j) * f (X i) y := by
            ext y; rw [Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm,
              Function.update_self]
          rw [hupd, integral_const_mul, hzero (X i) (hX i), mul_zero]
        rw [hdiag]
        have hmono : ∫ X, f (X i) (X j) * f (X i) (X j) ∂P_b ≤ ∫ _X : Fin b → α, M ^ 2 ∂P_b := by
          refine integral_mono_ae (hf_int j j) (integrable_const (M ^ 2))
            ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ ?_)
          change f (X i) (X j) * f (X i) (X j) ≤ M ^ 2
          have hle : |f (X i) (X j)| * |f (X i) (X j)| ≤ M * M :=
            mul_le_mul (hbdd _ (hX i) _ (hX j)) (hbdd _ (hX i) _ (hX j)) (abs_nonneg _) hM
          exact (le_abs_self _).trans ((abs_mul (f (X i) (X j)) (f (X i) (X j))).trans_le
            (hle.trans_eq (sq M).symm))
        refine hmono.trans_eq ?_
        dsimp only [P_b]; simp
    _ ≤ (b : ℝ) * M ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin b)) (sq_nonneg M)

lemma integrable_and_integral_sq_avg_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 1 ≤ b) {S : Set α} (hS : ∀ᵐ p ∂ν, p ∈ S)
    {f : α → α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hmeas : Measurable (Function.uncurry f))
    (hbdd : ∀ p ∈ S, ∀ q ∈ S, |f p q| ≤ M) (hzero : ∀ p ∈ S, ∫ q, f p q ∂ν = 0) (i : Fin b) :
    Integrable (fun X : Fin b → α ↦ ((b : ℝ)⁻¹ * ∑ j : Fin b, f (X i) (X j)) ^ 2)
        (Measure.pi fun _ : Fin b ↦ ν) ∧
      ∫ X : Fin b → α, ((b : ℝ)⁻¹ * ∑ j : Fin b, f (X i) (X j)) ^ 2
          ∂(Measure.pi fun _ : Fin b ↦ ν) ≤ 4 * M ^ 2 / (b : ℝ) := by
  let P_b := Measure.pi fun _ : Fin b ↦ ν
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_sum : ∀ s : Finset (Fin b), Measurable (fun X : Fin b → α ↦ ∑ j ∈ s, f (X i) (X j)) :=
    fun s ↦ Finset.measurable_sum s fun j _ ↦ measurable_eval₂ hmeas i j
  have hint_avg : Integrable (fun X : Fin b → α ↦ ((b : ℝ)⁻¹ * ∑ j : Fin b, f (X i) (X j)) ^ 2)
      P_b := by
    refine Integrable.of_bound (((hm_sum Finset.univ).const_mul _).pow_const 2).aestronglyMeasurable
      (M ^ 2) ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
    calc (b : ℝ)⁻¹ * |∑ j : Fin b, f (X i) (X j)|
        ≤ (b : ℝ)⁻¹ * ∑ _j : Fin b, M := mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            hbdd _ (hX i) _ (hX j))) (inv_nonneg.mpr hb_pos.le)
      _ = M := by simp [hb_pos.ne']
  have hint_er : Integrable (fun X : Fin b → α ↦ (∑ j ∈ Finset.univ.erase i, f (X i) (X j)) ^ 2)
      P_b := by
    refine Integrable.of_bound ((hm_sum (Finset.univ.erase i)).pow_const 2).aestronglyMeasurable
      (((b : ℝ) * M) ^ 2) ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |∑ j ∈ Finset.univ.erase i, f (X i) (X j)|
        ≤ ∑ _j ∈ Finset.univ.erase i, M := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ hbdd _ (hX i) _ (hX j))
      _ ≤ (b : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin b)) hM
  refine ⟨hint_avg, ?_⟩
  have hle : ∫ X, ((b : ℝ)⁻¹ * ∑ j : Fin b, f (X i) (X j)) ^ 2 ∂P_b ≤
      ∫ X, 2 * (b : ℝ)⁻¹ ^ 2 * (M ^ 2 + (∑ j ∈ Finset.univ.erase i, f (X i) (X j)) ^ 2) ∂P_b := by
    refine integral_mono_ae hint_avg (((integrable_const (M ^ 2)).add hint_er).const_mul _)
      ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ ?_)
    change ((b : ℝ)⁻¹ * ∑ j ∈ Finset.univ, f (X i) (X j)) ^ 2 ≤
      2 * (b : ℝ)⁻¹ ^ 2 * (M ^ 2 + (∑ j ∈ Finset.univ.erase i, f (X i) (X j)) ^ 2)
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f (X i) (X j)) (Finset.mem_univ i), mul_pow]
    have hsq1 : (f (X i) (X i)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd _ (hX i) _ (hX i)) 2
    nlinarith [sq_nonneg (f (X i) (X i) - ∑ j ∈ Finset.univ.erase i, f (X i) (X j)),
      sq_nonneg ((b : ℝ)⁻¹)]
  have h1 : ∫ X, ((b : ℝ)⁻¹ * ∑ j : Fin b, f (X i) (X j)) ^ 2 ∂P_b ≤
      2 * (b : ℝ)⁻¹ ^ 2 * (M ^ 2 + ∫ X, (∑ j ∈ Finset.univ.erase i, f (X i) (X j)) ^ 2 ∂P_b) := by
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_add (integrable_const _) hint_er]
    dsimp only [P_b]; simp
  have h2 : 2 * (b : ℝ)⁻¹ ^ 2 *
      (M ^ 2 + ∫ X, (∑ j ∈ Finset.univ.erase i, f (X i) (X j)) ^ 2 ∂P_b) ≤
      2 * (b : ℝ)⁻¹ ^ 2 * (M ^ 2 + (b : ℝ) * M ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add_right
      (integral_sq_sum_erase_le hS hM hmeas hbdd hzero i) _) (by positivity)
  have h3 : 2 * (b : ℝ)⁻¹ ^ 2 * (M ^ 2 + (b : ℝ) * M ^ 2) ≤ 4 * M ^ 2 / (b : ℝ) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
    have hmul : M ^ 2 + (b : ℝ) * M ^ 2 ≤ 2 * (b : ℝ) * M ^ 2 := by nlinarith [sq_nonneg M]
    refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq ?_
    field_simp [hb_pos.ne']; ring
  exact h1.trans (h2.trans h3)

private lemma integral_sq_degenerateUStat_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {b : ℕ} {S : Set α} (hS : ∀ᵐ p ∂ν, p ∈ S)
    {W : α → α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hmeas : Measurable (Function.uncurry W))
    (hbdd : ∀ p ∈ S, ∀ q ∈ S, |W p q| ≤ M)
    (hzero_r : ∀ p ∈ S, ∫ q, W p q ∂ν = 0) (hzero_l : ∀ q ∈ S, ∫ p, W p q ∂ν = 0) :
    ∫ X : Fin b → α,
      (∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W (X i) (X j)) ^ 2
        ∂(Measure.pi fun _ : Fin b ↦ ν) ≤ 2 * (b : ℝ) ^ 2 * M ^ 2 := by
  let P_b := Measure.pi fun _ : Fin b ↦ ν
  let pairs : Finset (Fin b × Fin b) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hsum_eq : ∀ X : Fin b → α,
      (∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W (X i) (X j)) =
        ∑ p ∈ pairs, W (X p.1) (X p.2) := fun X ↦ by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  have hprod_int : ∀ p q : Fin b × Fin b,
      Integrable (fun X : Fin b → α ↦ W (X p.1) (X p.2) * W (X q.1) (X q.2)) P_b := fun p q ↦
    Integrable.of_bound ((measurable_eval₂ hmeas p.1 p.2).mul
      (measurable_eval₂ hmeas q.1 q.2)).aestronglyMeasurable (M ^ 2)
      ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hbdd _ (hX p.1) _ (hX p.2)) (hbdd _ (hX q.1) _ (hX q.2))
          (abs_nonneg _) hM)
  have hexp : (fun X : Fin b → α ↦
      (∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W (X i) (X j)) ^ 2) =
      fun X ↦ ∑ p ∈ pairs, ∑ q ∈ pairs, W (X p.1) (X p.2) * W (X q.1) (X q.2) := by
    ext X; rw [hsum_eq X, sq, Finset.sum_mul_sum]
  rw [hexp, integral_finset_sum_local _ fun p _ ↦
    integrable_finset_sum_local _ fun q _ ↦ hprod_int p q]
  have houter : ∑ p ∈ pairs, ∫ X, (∑ q ∈ pairs, W (X p.1) (X p.2) * W (X q.1) (X q.2)) ∂P_b ≤
      ∑ _p ∈ pairs, (2 * M ^ 2) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hrestrict : ∑ q ∈ pairs, ∫ X, W (X p.1) (X p.2) * W (X q.1) (X q.2) ∂P_b =
        ∑ q ∈ pairs ∩ {p, p.swap}, ∫ X, W (X p.1) (X p.2) * W (X q.1) (X q.2) ∂P_b := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun q hq hqnot ↦ ?_
      have hne1 : q ≠ p := fun h ↦ hqnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      have hne2 : q ≠ p.swap := fun h ↦ hqnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      by_cases h1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
      · refine integral_pi_update_zero hS (hprod_int p q) p.1 fun X hX ↦ ?_
        have hupd : (fun y : α ↦ W (Function.update X p.1 y p.1) (Function.update X p.1 y p.2) *
            W (Function.update X p.1 y q.1) (Function.update X p.1 y q.2)) =
            fun y ↦ W y (X p.2) * W (X q.1) (X q.2) := by
          ext y; rw [Function.update_self, Function.update_of_ne hp_ne.symm,
            Function.update_of_ne h1.1.symm, Function.update_of_ne h1.2.symm]
        rw [hupd, integral_mul_const, hzero_l (X p.2) (hX p.2), zero_mul]
      · have h2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
          push Not at h1
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · exact if h11 : p.1 = q.1 then hp_ne (h11.trans heq.symm)
              else hne2 (Prod.ext heq.symm (h1 h11).symm)
          · exact if h11 : p.1 = q.1 then hne1 (Prod.ext h11.symm heq.symm)
              else hp_ne ((h1 h11).trans heq.symm)
        refine integral_pi_update_zero hS (hprod_int p q) p.2 fun X hX ↦ ?_
        have hupd : (fun y : α ↦ W (Function.update X p.2 y p.1) (Function.update X p.2 y p.2) *
            W (Function.update X p.2 y q.1) (Function.update X p.2 y q.2)) =
            fun y ↦ W (X p.1) y * W (X q.1) (X q.2) := by
          ext y; rw [Function.update_of_ne hp_ne, Function.update_self,
            Function.update_of_ne h2.1.symm, Function.update_of_ne h2.2.symm]
        rw [hupd, integral_mul_const, hzero_r (X p.1) (hX p.1), zero_mul]
    rw [integral_finset_sum_local _ fun q _ ↦ hprod_int p q, hrestrict]
    have hsum_pq : ∑ q ∈ pairs ∩ {p, p.swap}, ∫ X, W (X p.1) (X p.2) * W (X q.1) (X q.2) ∂P_b ≤
        ∑ _q ∈ pairs ∩ {p, p.swap}, M ^ 2 := Finset.sum_le_sum fun q _ ↦ by
      have hmono : ∫ X, W (X p.1) (X p.2) * W (X q.1) (X q.2) ∂P_b ≤
          ∫ _X : Fin b → α, M ^ 2 ∂P_b := by
        refine integral_mono_ae (hprod_int p q) (integrable_const (M ^ 2))
          ((ae_pi_mem_of_ae hS b).mono fun X hX ↦ ?_)
        change W (X p.1) (X p.2) * W (X q.1) (X q.2) ≤ M ^ 2
        have hle : |W (X p.1) (X p.2)| * |W (X q.1) (X q.2)| ≤ M * M :=
          mul_le_mul (hbdd _ (hX p.1) _ (hX p.2)) (hbdd _ (hX q.1) _ (hX q.2)) (abs_nonneg _) hM
        exact (le_abs_self _).trans ((abs_mul (W (X p.1) (X p.2)) (W (X q.1) (X q.2))).trans_le
          (hle.trans_eq (sq M).symm))
      refine hmono.trans_eq ?_
      dsimp only [P_b]; simp
    refine hsum_pq.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((pairs ∩ {p, p.swap}).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
  refine houter.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (pairs.card : ℝ) ≤ (b : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_le_univ pairs).trans_eq (by simp [sq])
  calc (pairs.card : ℝ) * (2 * M ^ 2) ≤ (b : ℝ) ^ 2 * (2 * M ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (b : ℝ) ^ 2 * M ^ 2 := by ring

private lemma abs_div_sub_div_le_sq {a s0 S0 c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hs0 : c ≤ s0) (hS0 : 0 < S0) (hdiff : |a / s0 - a / S0| ≤ B) :
    |a / s0 - a / S0| ≤ ((1 + 4 * B) / c ^ 2) * (a ^ 2 + (S0 - s0) ^ 2) := by
  have hs0_pos : 0 < s0 := hc.trans_le hs0
  by_cases hbig : c / 2 ≤ S0
  · have heq : a / s0 - a / S0 = a * (S0 - s0) / (s0 * S0) := by field_simp [hs0_pos.ne', hS0.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hs0_pos hS0)]
    have hden : c ^ 2 / 2 ≤ s0 * S0 := by
      have := mul_le_mul hs0 hbig (by positivity) hs0_pos.le; linarith [sq c]
    have ham : 2 * (|a| * |S0 - s0|) ≤ a ^ 2 + (S0 - s0) ^ 2 := by
      nlinarith [sq_nonneg (|a| - |S0 - s0|), sq_abs a, sq_abs (S0 - s0)]
    have h1 : |a| * |S0 - s0| / (s0 * S0) ≤ (1 / c ^ 2) * (a ^ 2 + (S0 - s0) ^ 2) := by
      rw [div_le_iff₀ (mul_pos hs0_pos hS0)]
      have h2 := mul_le_mul_of_nonneg_left hden
        (show 0 ≤ (1 / c ^ 2) * (a ^ 2 + (S0 - s0) ^ 2) by positivity)
      have h3 : (1 / c ^ 2) * (a ^ 2 + (S0 - s0) ^ 2) * (c ^ 2 / 2) =
        (a ^ 2 + (S0 - s0) ^ 2) / 2 := by
        field_simp [hc.ne']
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg c)) (by positivity))
  · push Not at hbig
    have hdev : c / 2 ≤ |S0 - s0| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    have hsq : c ^ 2 / 4 ≤ (S0 - s0) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
        c / 2) hdev 2; rw [sq_abs] at this; linarith
    have h1 : 1 ≤ (4 / c ^ 2) * (S0 - s0) ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hc)]; linarith
    calc |a / s0 - a / S0| ≤ B * 1 := by linarith
      _ ≤ B * ((4 / c ^ 2) * (S0 - s0) ^ 2) := mul_le_mul_of_nonneg_left h1 hB
      _ = (4 * B / c ^ 2) * (S0 - s0) ^ 2 := by ring
      _ ≤ ((1 + 4 * B) / c ^ 2) * (a ^ 2 + (S0 - s0) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) (sq_nonneg c))
            (le_add_of_nonneg_left (sq_nonneg a)) (sq_nonneg _) (by positivity)

/-! ### Kernel marginals and truncated Cox score martingale approximation -/

private lemma integral_coxCompensator_eq_zero {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) (v : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ q : ℝ × E, coxCompensator (μ.map Prod.snd) β_star v τ q
      ∂(((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap) = 0 := by
  let μ_Z := μ.map Prod.snd
  have _ : IsProbabilityMeasure μ_Z := isProb_snd_of_isCoxPHLaw hph
  obtain ⟨C, hC_nn, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  let ν := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
  let m_ext : ℝ → ℝ := fun x ↦ coxAsympMean μ_Z β_star β_star v (max x 0)
  have hm_cont := continuous_coxAsympMean_max hC β_star β_star v
  let f₁ : ℝ × E → ℝ := fun q ↦ if 0 ≤ q.1 ∧ q.1 ≤ τ then inner ℝ v q.2 - m_ext q.1 else 0
  have hf1_meas : Measurable f₁ :=
    Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
      (((continuous_const.inner continuous_id).measurable.comp measurable_snd).sub
        (hm_cont.measurable.comp measurable_fst)) measurable_const
  have hf1_int : Integrable f₁ ν := by
    refine Integrable.of_bound hf1_meas.aestronglyMeasurable (2 * (‖v‖ * C))
      ((ae_pos_and_norm_le_coxExpSwap hC β_star).mono fun ⟨e, z⟩ ⟨_, hz⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [f₁]; split_ifs with h
    · have hin := (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
      have hm := coxAsympMean_abs_le hC_nn hC β_star β_star v h.1
      dsimp only [m_ext]; rw [max_eq_left h.1]
      linarith [abs_sub (inner ℝ v z) (coxAsympMean μ_Z β_star β_star v e)]
    · rw [abs_zero]; positivity
  have hmart_int : Integrable (coxMartingaleTerm μ_Z β_star v τ) ν :=
    Integrable.of_bound (measurable_coxMartingaleTerm hC β_star v τ).aestronglyMeasurable
      ((1 + τ * Real.exp (‖β_star‖ * C)) * (2 * (‖v‖ * C)))
      ((ae_pos_and_norm_le_coxExpSwap hC β_star).mono fun ⟨_, _⟩ ⟨_, hz⟩ ↦ by
        rw [Real.norm_eq_abs]; exact coxMartingaleTerm_abs_le hC_nn hC β_star v hτ hz)
  have hg_eq : coxCompensator μ_Z β_star v τ =
    fun q ↦ f₁ q - coxMartingaleTerm μ_Z β_star v τ q := by
    ext ⟨e, z⟩; dsimp only [f₁, m_ext]; rw [coxMartingaleTerm_def, coxCompensator_def]
    split_ifs with h
    · rw [max_eq_left h.1]; ring
    · ring
  rw [hg_eq, integral_sub hf1_int hmart_int, integral_coxMartingaleTerm_eq_zero hph v hτ, sub_zero,
    integral_coxExpSwap β_star hf1_meas hf1_int]
  have hinner : ∀ z : E, ∫ e : ℝ, f₁ (e, z) ∂(expMeasure (coxRelativeRisk β_star z)) =
      ∫ x in Ioc (0 : ℝ) τ, coxRelativeRisk β_star z *
        Real.exp (-(coxRelativeRisk β_star z * x)) * (inner ℝ v z - m_ext x) := fun z ↦ by
    rw [integral_expMeasure_eq_integral_Ioi (coxRelativeRisk_pos β_star z)]
    have hinter : Ioi (0 : ℝ) ∩ Iic τ = Ioc (0 : ℝ) τ := rfl
    rw [← hinter, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun e he ↦ ?_
    dsimp only [f₁]; by_cases hle : e ≤ τ <;> simp [he.le, hle]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hF_int := integrable_coxExpProd_Ioc hC β_star (a := τ) (M := 2 * (‖v‖ * C))
    (h := fun z x ↦ inner ℝ v z - m_ext x)
    (((continuous_const.inner continuous_id).measurable.comp measurable_fst).sub
      (hm_cont.measurable.comp measurable_snd))
    fun z hz x hx ↦ by
      have hin := (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
      have hm := coxAsympMean_abs_le hC_nn hC β_star β_star v hx.1.le
      dsimp only [m_ext]; rw [max_eq_left hx.1.le]
      linarith [abs_sub (inner ℝ v z) (coxAsympMean μ_Z β_star β_star v x)]
  rw [integral_integral_swap hF_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hsplit : (fun z : E ↦ coxRelativeRisk β_star z * Real.exp (-(coxRelativeRisk β_star z * x)) *
      (inner ℝ v z - m_ext x)) = fun z ↦
      Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z * inner ℝ v z -
        m_ext x * (Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z) := by
    ext z; ring
  rw [hsplit, integral_sub (integrable_coxExpWeight_mul_inner hC β_star β_star v hx.1.le)
    ((integrable_coxExpWeight hC β_star β_star hx.1.le).const_mul (m_ext x)), integral_const_mul,
    ← coxAsympRiskOne_def, ← coxAsympRiskZero_def]
  dsimp only [m_ext]; rw [max_eq_left hx.1.le, coxAsympMean_def]
  exact sub_eq_zero.mpr ((div_mul_cancel₀ _
    (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx.1.le).2.ne').symm)

private lemma integral_coxKernelDiv_eq_compensator {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) {τ : ℝ} (_hτ : 0 ≤ τ)
    {q : ℝ × E} (hq2 : ‖q.2‖ ≤ C) :
    ∫ p : ℝ × E,
      coxCenteredRiskKernel μ_Z β_star v τ p.1 q / coxAsympRiskZero μ_Z β_star β_star p.1
      ∂((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) = coxCompensator μ_Z β_star v τ q := by
  let m_ext : ℝ → ℝ := fun x ↦ coxAsympMean μ_Z β_star β_star v (max x 0)
  let s0_ext : ℝ → ℝ := fun x ↦ coxAsympRiskZero μ_Z β_star β_star (max x 0)
  have hm_cont := continuous_coxAsympMean_max hC β_star β_star v
  have hs0_cont : Continuous s0_ext :=
    (continuous_coxAsympRiskZero hC β_star β_star).comp_continuous
      (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  set c_τ : ℝ := Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C))
  have hc_pos : 0 < c_τ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  let Kq : ℝ × E → ℝ := fun p ↦
    coxCenteredRiskKernel μ_Z β_star v τ p.1 q / coxAsympRiskZero μ_Z β_star β_star p.1
  have hKq_meas : Measurable Kq := by
    have heq : Kq = fun p : ℝ × E ↦ coxCenteredRiskKernel μ_Z β_star v τ p.1 q / s0_ext p.1 := by
      ext ⟨x, z⟩; dsimp only [Kq, s0_ext]; rw [coxCenteredRiskKernel_def]; split_ifs with h
      · simp [max_eq_left h.1]
      · simp
    rw [heq]
    exact ((measurable_coxCenteredRiskKernel hC β_star v τ).comp
      (measurable_fst.prodMk measurable_const)).div (hs0_cont.measurable.comp measurable_fst)
  have hKq_int : Integrable Kq ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) := by
    refine Integrable.of_bound hKq_meas.aestronglyMeasurable
      (Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C)) / c_τ) (Filter.Eventually.of_forall fun ⟨x,
        _⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Kq]
    by_cases hx : 0 ≤ x ∧ x ≤ τ ∧ x ≤ q.1
    · rw [abs_div, abs_of_pos (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx.1).2]
      exact div_le_div₀ (by positivity) (coxCenteredRiskKernel_abs_le hC_nn hC β_star v τ x hq2)
        hc_pos (coxAsympRiskZero_bounds hC β_star hx.1 hx.2.1).1
    · have h0 : coxCenteredRiskKernel μ_Z β_star v τ x q = 0 := by
        rw [coxCenteredRiskKernel_def]; simp [hx]
      rw [h0, zero_div, abs_zero]; positivity
  rw [integral_coxExpSwap β_star hKq_meas hKq_int]
  have hinner : ∀ z : E, ∫ x : ℝ, Kq (x, z) ∂(expMeasure (coxRelativeRisk β_star z)) =
      ∫ x in Ioc (0 : ℝ) (min q.1 τ), coxRelativeRisk β_star z *
        Real.exp (-(coxRelativeRisk β_star z * x)) *
        (coxRelativeRisk β_star q.2 * (inner ℝ v q.2 - m_ext x) / s0_ext x) := fun z ↦ by
    rw [integral_expMeasure_eq_integral_Ioi (coxRelativeRisk_pos β_star z)]
    have hinter : Ioi (0 : ℝ) ∩ Iic (min q.1 τ) = Ioc (0 : ℝ) (min q.1 τ) := rfl
    rw [← hinter, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp only [Kq, m_ext, s0_ext]; rw [coxCenteredRiskKernel_def]
    by_cases hle : x ≤ min q.1 τ
    · have hle' := le_min_iff.mp hle; simp [hx.le, hle'.1, hle'.2, hle]
    · have hnot : ¬ (0 ≤ x ∧ x ≤ τ ∧ x ≤ q.1) := fun h ↦ hle (le_min h.2.2 h.2.1)
      simp [hle, hnot]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hG_int := integrable_coxExpProd_Ioc hC β_star (a := min q.1 τ)
    (M := Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C)) / c_τ)
    (h := fun _ x ↦ coxRelativeRisk β_star q.2 * (inner ℝ v q.2 - m_ext x) / s0_ext x)
    ((measurable_const.mul (measurable_const.sub (hm_cont.measurable.comp measurable_snd))).div
      (hs0_cont.measurable.comp measurable_snd))
    fun _ _ x hx ↦ by
      dsimp only [m_ext, s0_ext]; rw [max_eq_left hx.1.le, abs_div,
        abs_of_pos (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx.1.le).2, abs_mul,
        abs_of_pos (coxRelativeRisk_pos β_star q.2)]
      refine div_le_div₀ (by positivity) ?_ hc_pos
        (coxAsympRiskZero_bounds hC β_star hx.1.le (hx.2.trans (min_le_right q.1 τ))).1
      have hin :=
        (abs_real_inner_le_norm v q.2).trans (mul_le_mul_of_nonneg_left hq2 (norm_nonneg v))
      have hm := coxAsympMean_abs_le hC_nn hC β_star β_star v hx.1.le
      exact mul_le_mul (coxRelativeRisk_le_exp_of_norm_le β_star q.2 hq2)
        (by linarith [abs_sub (inner ℝ v q.2) (coxAsympMean μ_Z β_star β_star v x)])
        (abs_nonneg _) (Real.exp_pos _).le
  rw [integral_integral_swap hG_int, coxCompensator_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have heq : (fun z : E ↦ coxRelativeRisk β_star z * Real.exp (-(coxRelativeRisk β_star z * x)) *
      (coxRelativeRisk β_star q.2 * (inner ℝ v q.2 - m_ext x) / s0_ext x)) = fun z ↦
      (Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z) *
        (coxRelativeRisk β_star q.2 * (inner ℝ v q.2 - m_ext x) / s0_ext x) := by ext z; ring
  rw [heq, integral_mul_const, ← coxAsympRiskZero_def]
  dsimp only [m_ext, s0_ext]; rw [max_eq_left hx.1.le]
  exact mul_div_cancel₀ _ (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx.1.le).2.ne'

private lemma integral_coxRiskZeroDev_eq_zero {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star : E) {x : ℝ} (hx : 0 ≤ x) :
    ∫ q : ℝ × E, ((if x ≤ q.1 then coxRelativeRisk β_star q.2 else 0) -
        coxAsympRiskZero μ_Z β_star β_star x)
      ∂((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) = 0 := by
  let f : ℝ × E → ℝ := fun q ↦ if x ≤ q.1 then coxRelativeRisk β_star q.2 else 0
  have hf_meas : Measurable f := Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (measurable_coxRelativeRisk_score.comp measurable_snd) measurable_const
  have hf_int : Integrable f ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (Real.exp (‖β_star‖ * C))
      ((ae_pos_and_norm_le_coxExpSwap hC β_star).mono fun ⟨_, z⟩ ⟨_, hz⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [f]; split_ifs
    · rw [abs_of_pos (coxRelativeRisk_pos β_star z)]
      exact coxRelativeRisk_le_exp_of_norm_le β_star z hz
    · rw [abs_zero]; exact (Real.exp_pos _).le
  rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_coxExpSwap β_star hf_meas hf_int]
  have hinner : ∀ z : E, ∫ e : ℝ, f (e, z) ∂(expMeasure (coxRelativeRisk β_star z)) =
      Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z := fun z ↦ by
    have hr := coxRelativeRisk_pos β_star z
    have _ := isProbabilityMeasure_expMeasure hr
    have _ := nullSingletonClass_expMeasure (coxRelativeRisk β_star z)
    have heq : (fun e : ℝ ↦ f (e, z)) = (Ici x).indicator (fun _ ↦ coxRelativeRisk β_star z) := by
      ext e; dsimp only [f]; by_cases h : x ≤ e <;> simp [h]
    rw [heq, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_expMeasure hr x,
      ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
  simp_rw [hinner]; rw [coxAsympRiskZero_def, sub_self]

/-- Convergence in probability to `0` of the scaled difference between the truncated Cox score on
`[0, τ]` and its i.i.d. martingale sum `∑ i, coxMartingaleTerm ... τ (X i)` as `b → ∞`. -/
theorem tendstoInMeasure_coxWeightedScore_Icc_sub_martingale
    {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) (v : E) {τ : ℝ} (hτ : 0 < τ) :
    let μ_Z := μ.map Prod.snd
    let ν : Measure (ℝ × E) := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun b : ℕ ↦
        (Measure.pi fun _ : Fin b ↦ ν).real {X : Fin b → ℝ × E | ε ≤
          |(√(b : ℝ))⁻¹ *
            (coxWeightedScore (fun i ↦ coxRelativeRisk β_star (X i).2)
                (fun i ↦ inner ℝ (X i).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
                (fun i ↦ (X i).1) -
              ∑ i : Fin b, coxMartingaleTerm μ_Z β_star v τ (X i))|})
        atTop (𝓝 0) := by
  intro μ_Z ν ε hε
  have _ : IsProbabilityMeasure μ_Z := isProb_snd_of_isCoxPHLaw hph
  obtain ⟨C, hC_nn, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  let S : Set (ℝ × E) := {p | 0 < p.1 ∧ ‖p.2‖ ≤ C}
  have hS_ae : ∀ᵐ p ∂ν, p ∈ S := ae_pos_and_norm_le_coxExpSwap hC β_star
  set c_τ : ℝ := Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C))
  have hc_pos : 0 < c_τ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  let K_τ : ℝ × E → ℝ × E → ℝ := fun p q ↦
    coxCenteredRiskKernel μ_Z β_star v τ p.1 q / coxAsympRiskZero μ_Z β_star β_star p.1
  let W_τ : ℝ × E → ℝ × E → ℝ := fun p q ↦ coxCompensator μ_Z β_star v τ q - K_τ p q
  let f_1 : ℝ × E → ℝ × E → ℝ := fun p q ↦ coxCenteredRiskKernel μ_Z β_star v τ p.1 q
  let f_0 : ℝ × E → ℝ × E → ℝ := fun p q ↦
    if 0 ≤ p.1 ∧ p.1 ≤ τ then
      (if p.1 ≤ q.1 then coxRelativeRisk β_star q.2 else 0) -
        coxAsympRiskZero μ_Z β_star β_star p.1
    else 0
  let s0_ext : ℝ → ℝ := fun x ↦ coxAsympRiskZero μ_Z β_star β_star (max x 0)
  have hs0_cont : Continuous s0_ext :=
    (continuous_coxAsympRiskZero hC β_star β_star).comp_continuous
      (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hf1_meas : Measurable (Function.uncurry f_1) :=
    (measurable_coxCenteredRiskKernel hC β_star v τ).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hK_meas : Measurable (Function.uncurry K_τ) := by
    have heq : Function.uncurry K_τ =
      fun pq : (ℝ × E) × (ℝ × E) ↦ f_1 pq.1 pq.2 / s0_ext pq.1.1 := by
      ext ⟨⟨x, _⟩, q⟩; dsimp only [Function.uncurry, K_τ, f_1, s0_ext]
      rw [coxCenteredRiskKernel_def]
      split_ifs with h
      · simp [max_eq_left h.1]
      · simp
    rw [heq]; exact hf1_meas.div (hs0_cont.measurable.comp (measurable_fst.comp measurable_fst))
  have hW_meas : Measurable (Function.uncurry W_τ) :=
    ((measurable_coxCompensator hC β_star v τ).comp measurable_snd).sub hK_meas
  have hf0_meas : Measurable (Function.uncurry f_0) := by
    have heq : Function.uncurry f_0 = fun pq : (ℝ × E) × (ℝ × E) ↦
        if 0 ≤ pq.1.1 ∧ pq.1.1 ≤ τ then
          (if pq.1.1 ≤ pq.2.1 then coxRelativeRisk β_star pq.2.2 else 0) - s0_ext pq.1.1
        else 0 := by
      ext ⟨⟨x, _⟩, q⟩; dsimp only [Function.uncurry, f_0, s0_ext]
      by_cases h : 0 ≤ x ∧ x ≤ τ
      · simp only [h, and_self, ↓reduceIte, max_eq_left h.1]
      · simp [h]
    rw [heq]
    exact Measurable.ite
      ((measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const))
      ((Measurable.ite
        (measurableSet_le (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
        (measurable_coxRelativeRisk_score.comp (measurable_snd.comp measurable_snd))
        measurable_const).sub (hs0_cont.measurable.comp (measurable_fst.comp measurable_fst)))
      measurable_const
  set M_1 : ℝ := Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C))
  set M_0 : ℝ := 2 * Real.exp (‖β_star‖ * C)
  set M_W : ℝ := (τ + c_τ⁻¹) * M_1
  have hM1_nn : 0 ≤ M_1 := by positivity
  have hM0_nn : 0 ≤ M_0 := by positivity
  have hMW_nn : 0 ≤ M_W := by positivity
  have hK_bdd : ∀ p ∈ S, ∀ q ∈ S, |K_τ p q| ≤ c_τ⁻¹ * M_1 := fun p _ q hq ↦ by
    dsimp only [K_τ]; by_cases hx : 0 ≤ p.1 ∧ p.1 ≤ τ ∧ p.1 ≤ q.1
    · rw [abs_div, abs_of_pos (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx.1).2,
        div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ hc_pos (coxAsympRiskZero_bounds hC β_star hx.1 hx.2.1).1)
        (coxCenteredRiskKernel_abs_le hC_nn hC β_star v τ p.1 hq.2) (abs_nonneg _) (by positivity)
    · have h0 : coxCenteredRiskKernel μ_Z β_star v τ p.1 q = 0 := by
        rw [coxCenteredRiskKernel_def]; simp [hx]
      rw [h0, zero_div, abs_zero]; positivity
  have hW_bdd : ∀ p ∈ S, ∀ q ∈ S, |W_τ p q| ≤ M_W := fun p hp q hq ↦ by
    calc |coxCompensator μ_Z β_star v τ q - K_τ p q|
        ≤ τ * M_1 + c_τ⁻¹ * M_1 := (abs_sub _ _).trans
          (add_le_add (coxCompensator_abs_le hC_nn hC β_star v hτ.le hq.2) (hK_bdd p hp q hq))
      _ = M_W := by dsimp only [M_W]; ring
  have hf0_bdd : ∀ p ∈ S, ∀ q ∈ S, |f_0 p q| ≤ M_0 := fun p _ q hq ↦ by
    dsimp only [f_0]; split_ifs with h1 h2
    · have := coxRelativeRisk_le_exp_of_norm_le β_star q.2 hq.2
      have := (coxAsympRiskZero_bounds hC β_star h1.1 h1.2).2
      have := (coxRelativeRisk_pos β_star q.2).le
      have := (coxAsympRiskZero_pos_of_nonneg hC β_star β_star h1.1).2.le
      rw [abs_le]; constructor <;> linarith
    · rw [zero_sub, abs_neg, abs_of_pos (coxAsympRiskZero_pos_of_nonneg hC β_star β_star h1.1).2]
      linarith [(coxAsympRiskZero_bounds hC β_star h1.1 h1.2).2, Real.exp_pos (‖β_star‖ * C)]
    · rw [abs_zero]; positivity
  have hW_zero_r : ∀ p ∈ S, ∫ q, W_τ p q ∂ν = 0 := fun p hp ↦ by
    have hg_int : Integrable (coxCompensator μ_Z β_star v τ) ν :=
      Integrable.of_bound (measurable_coxCompensator hC β_star v τ).aestronglyMeasurable (τ * M_1)
        (hS_ae.mono fun q hq ↦ by
          rw [Real.norm_eq_abs]; exact coxCompensator_abs_le hC_nn hC β_star v hτ.le hq.2)
    have hK_int : Integrable (K_τ p) ν :=
      Integrable.of_bound
        (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (c_τ⁻¹ * M_1) (hS_ae.mono fun q hq ↦ by rw [Real.norm_eq_abs]; exact hK_bdd p hp q hq)
    change ∫ q, (coxCompensator μ_Z β_star v τ q - K_τ p q) ∂ν = 0
    rw [integral_sub hg_int hK_int, integral_coxCompensator_eq_zero hph v hτ.le]
    dsimp only [K_τ]
    rw [integral_div, integral_coxCenteredRiskKernel_eq_zero hC β_star v τ p.1, zero_div, sub_zero]
  have hW_zero_l : ∀ q ∈ S, ∫ p, W_τ p q ∂ν = 0 := fun q hq ↦ by
    have hK_int : Integrable (fun p ↦ K_τ p q) ν :=
      Integrable.of_bound
        (hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (c_τ⁻¹ * M_1) (hS_ae.mono fun p hp ↦ by rw [Real.norm_eq_abs]; exact hK_bdd p hp q hq)
    change ∫ p, (coxCompensator μ_Z β_star v τ q - K_τ p q) ∂ν = 0
    rw [integral_sub (integrable_const _) hK_int, integral_const, probReal_univ, one_smul,
      integral_coxKernelDiv_eq_compensator hC_nn hC β_star v hτ.le hq.2, sub_self]
  have hf0_zero : ∀ p ∈ S, ∫ q, f_0 p q ∂ν = 0 := fun p _ ↦ by
    dsimp only [f_0]; by_cases h : 0 ≤ p.1 ∧ p.1 ≤ τ
    · simp only [h, and_self, ↓reduceIte]; exact integral_coxRiskZeroDev_eq_zero hC β_star h.1
    · simp [h]
  set B_diff : ℝ := M_1 / c_τ + 2 * (‖v‖ * C)
  set C_rem : ℝ := (1 + 4 * B_diff) / c_τ ^ 2
  have hCrem_nn : 0 ≤ C_rem := by positivity
  let bound : ℕ → ℝ := fun b ↦
    (2 * M_W ^ 2 / (b : ℝ)) / (ε / 3) ^ 2 +
      (C_rem * (4 * (M_1 ^ 2 + M_0 ^ 2)) / √(b : ℝ)) / (ε / 3)
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℕ ↦ (2 * M_W ^ 2 / (ε / 3) ^ 2) * ((b : ℝ))⁻¹) atTop (𝓝 0) := by
      have hmul := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (2 * M_W ^ 2 / (ε / 3) ^ 2)
      rwa [mul_zero] at hmul
    have h2 : Tendsto (fun b : ℕ ↦ (C_rem * (4 * (M_1 ^ 2 + M_0 ^ 2)) / (ε / 3)) * (√(b : ℝ))⁻¹)
        atTop (𝓝 0) := by
      have hmul := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
        (C_rem * (4 * (M_1 ^ 2 + M_0 ^ 2)) / (ε / 3))
      rwa [mul_zero] at hmul
    have heq : bound = fun b : ℕ ↦
        (2 * M_W ^ 2 / (ε / 3) ^ 2) * ((b : ℝ))⁻¹ +
        (C_rem * (4 * (M_1 ^ 2 + M_0 ^ 2)) / (ε / 3)) * (√(b : ℝ))⁻¹ := by
      ext b; dsimp only [bound]; ring
    rw [heq]; simpa using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_lim
  have hM_lim : Tendsto (fun b : ℕ ↦ M_W / √(b : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun b : ℕ ↦ M_W * (√(b : ℝ))⁻¹) atTop (𝓝 0) := by
      rw [← mul_zero M_W]
      exact (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul M_W
    simpa only [div_eq_mul_inv] using h0
  filter_upwards [(eventually_ge_atTop 1).and (hM_lim.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))] with b ⟨hb1, hdiag_lt⟩
  let P_b := Measure.pi fun _ : Fin b ↦ ν
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsb_pos : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hb_pos
  let U_b : (Fin b → ℝ × E) → ℝ := fun X ↦
    (√(b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W_τ (X i) (X j))
  let Nhat : (Fin b → ℝ × E) → Fin b → ℝ := fun X i ↦ (b : ℝ)⁻¹ * ∑ j : Fin b, f_1 (X i) (X j)
  let Shat0_dev : (Fin b → ℝ × E) → Fin b → ℝ := fun X i ↦ (b : ℝ)⁻¹ * ∑ j : Fin b, f_0 (X i) (X j)
  let Q_b : (Fin b → ℝ × E) → ℝ := fun X ↦
    (√(b : ℝ))⁻¹ * C_rem * ∑ i : Fin b, ((Nhat X i) ^ 2 + (Shat0_dev X i) ^ 2)
  have hsub_ae : ∀ᵐ X ∂P_b,
      ε ≤ |(√(b : ℝ))⁻¹ *
        (coxWeightedScore (fun i ↦ coxRelativeRisk β_star (X i).2)
            (fun i ↦ inner ℝ (X i).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
            (fun i ↦ (X i).1) -
          ∑ i : Fin b, coxMartingaleTerm μ_Z β_star v τ (X i))| →
      ε / 3 ≤ |U_b X| ∨ ε / 3 ≤ Q_b X := by
    filter_upwards [ae_pi_mem_of_ae hS_ae b] with X hX hge
    let r : Fin b → ℝ := fun i ↦ coxRelativeRisk β_star (X i).2
    let w : Fin b → ℝ := fun i ↦ inner ℝ (X i).2 v
    let e : Fin b → ℝ := fun i ↦ (X i).1
    let Shat0 : Fin b → ℝ := fun i ↦ (b : ℝ)⁻¹ * ∑ j : Fin b, if e i ≤ e j then r j else 0
    have hShat_pos : ∀ i : Fin b, 0 < Shat0 i := fun i ↦
      mul_pos (inv_pos.mpr hb_pos) (Finset.sum_pos' (fun j _ ↦ by
        split_ifs
        · exact (coxRelativeRisk_pos β_star (X j).2).le
        · exact le_rfl) ⟨i, Finset.mem_univ i, by simp [r, coxRelativeRisk_pos]⟩)
    have hmean_sub : ∀ i : Fin b, 0 ≤ e i ∧ e i ≤ τ →
        coxWeightedMean r w e i - coxAsympMean μ_Z β_star β_star v (e i) =
          Nhat X i / Shat0 i := fun i hi ↦ by
      rw [coxWeightedMean_apply]
      have hS_pos : 0 < ∑ j ∈ coxRiskSet e i, r j :=
        Finset.sum_pos (fun j _ ↦ coxRelativeRisk_pos β_star (X j).2)
          ⟨i, by simp [mem_coxRiskSet_iff]⟩
      have hShat_eq : Shat0 i = (b : ℝ)⁻¹ * ∑ j ∈ coxRiskSet e i, r j := by
        dsimp only [Shat0]; congr 1; rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
      have hNhat_eq : Nhat X i = (b : ℝ)⁻¹ * ∑ j ∈ coxRiskSet e i,
          r j * (w j - coxAsympMean μ_Z β_star β_star v (e i)) := by
        dsimp only [Nhat, f_1, r, w, e]; congr 1
        simp_rw [coxCenteredRiskKernel_def]
        have h1 : (∑ j : Fin b, if 0 ≤ (X i).1 ∧ (X i).1 ≤ τ ∧ (X i).1 ≤ (X j).1 then
            coxRelativeRisk β_star (X j).2 *
              (inner ℝ v (X j).2 - coxAsympMean μ_Z β_star β_star v (X i).1) else 0) =
            ∑ j : Fin b, if (X i).1 ≤ (X j).1 then coxRelativeRisk β_star (X j).2 *
              (inner ℝ (X j).2 v - coxAsympMean μ_Z β_star β_star v (X i).1) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hi1 : 0 ≤ (X i).1 := hi.1
            have hi2 : (X i).1 ≤ τ := hi.2
            simp [hi1, hi2, real_inner_comm v (X j).2]
        rw [h1, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
      rw [hNhat_eq, hShat_eq, mul_div_mul_left _ _ (inv_ne_zero hb_pos.ne')]
      have hlin : ∑ j ∈ coxRiskSet e i, r j * (w j - coxAsympMean μ_Z β_star β_star v (e i)) =
          (∑ j ∈ coxRiskSet e i, r j * w j) -
            coxAsympMean μ_Z β_star β_star v (e i) * ∑ j ∈ coxRiskSet e i, r j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin, sub_div, mul_div_cancel_right₀ _ hS_pos.ne']
    have hdecomp :
        coxWeightedScore r w ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1)) e -
          ∑ i : Fin b, coxMartingaleTerm μ_Z β_star v τ (X i) =
        (b : ℝ)⁻¹ * ∑ i : Fin b, W_τ (X i) (X i) +
          (b : ℝ)⁻¹ * ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W_τ (X i) (X j) +
          ∑ i : Fin b, (if 0 ≤ e i ∧ e i ≤ τ then
            Nhat X i / coxAsympRiskZero μ_Z β_star β_star (e i) - Nhat X i / Shat0 i else 0) := by
      have hlhs : coxWeightedScore r w ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1)) e -
          ∑ i : Fin b, coxMartingaleTerm μ_Z β_star v τ (X i) =
          (∑ i : Fin b, coxCompensator μ_Z β_star v τ (X i)) -
            ∑ i : Fin b, (if 0 ≤ e i ∧ e i ≤ τ then Nhat X i / Shat0 i else 0) := by
        rw [coxWeightedScore_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coxMartingaleTerm_def, coxCompensator_def]; dsimp only [w, e]
        rw [real_inner_comm (X i).2 v]
        by_cases hi : 0 ≤ (X i).1 ∧ (X i).1 ≤ τ
        · simp only [hi, and_self, ↓reduceIte, mem_Icc, indicator_of_mem, one_mul]
          linarith [hmean_sub i hi]
        · simp [hi, mem_Icc]
      have hK_sum : (b : ℝ)⁻¹ * ∑ i : Fin b, ∑ j : Fin b, K_τ (X i) (X j) =
          ∑ i : Fin b, (if 0 ≤ e i ∧ e i ≤ τ then
            Nhat X i / coxAsympRiskZero μ_Z β_star β_star (e i) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 0 ≤ e i ∧ e i ≤ τ
        · simp only [hi, and_self, ↓reduceIte, K_τ, Nhat, f_1, e]
          rw [← Finset.sum_div, mul_div_assoc]
        · simp only [hi, ↓reduceIte, K_τ, e]
          simp_rw [coxCenteredRiskKernel_def]
          have h0 : ∀ j : Fin b, (if 0 ≤ (X i).1 ∧ (X i).1 ≤ τ ∧ (X i).1 ≤ (X j).1 then
              coxRelativeRisk β_star (X j).2 *
                (inner ℝ v (X j).2 - coxAsympMean μ_Z β_star β_star v (X i).1) else 0) /
              coxAsympRiskZero μ_Z β_star β_star (X i).1 = 0 := fun j ↦ by
            have hnot : ¬ (0 ≤ (X i).1 ∧ (X i).1 ≤ τ ∧ (X i).1 ≤ (X j).1) := fun h ↦ hi ⟨h.1, h.2.1⟩
            simp [hnot]
          simp only [h0, Finset.sum_const_zero, mul_zero]
      have hsplit_W : (b : ℝ)⁻¹ * ∑ i : Fin b, W_τ (X i) (X i) +
          (b : ℝ)⁻¹ * ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W_τ (X i) (X j) =
          (∑ j : Fin b, coxCompensator μ_Z β_star v τ (X j)) -
            (b : ℝ)⁻¹ * ∑ i : Fin b, ∑ j : Fin b, K_τ (X i) (X j) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        have h1 : ∑ i : Fin b, (W_τ (X i) (X i) + ∑ j ∈ Finset.univ.erase i, W_τ (X i) (X j)) =
            ∑ i : Fin b, ∑ j : Fin b, W_τ (X i) (X j) :=
          Finset.sum_congr rfl fun i _ ↦
            Finset.add_sum_erase Finset.univ (fun j ↦ W_τ (X i) (X j)) (Finset.mem_univ i)
        have h2 : ∑ i : Fin b, ∑ j : Fin b, W_τ (X i) (X j) =
            (∑ i : Fin b, ∑ j : Fin b, coxCompensator μ_Z β_star v τ (X j)) -
              ∑ i : Fin b, ∑ j : Fin b, K_τ (X i) (X j) := by
          dsimp only [W_τ]
          have hsub : ∀ i : Fin b, ∑ j : Fin b, (coxCompensator μ_Z β_star v τ (X j) -
              K_τ (X i) (X j)) = (∑ j : Fin b, coxCompensator μ_Z β_star v τ (X j)) -
              ∑ j : Fin b, K_τ (X i) (X j) := fun i ↦ Finset.sum_sub_distrib _ _
          simp_rw [hsub]
          exact Finset.sum_sub_distrib
            (fun (_ : Fin b) ↦ ∑ j : Fin b, coxCompensator μ_Z β_star v τ (X j))
            (fun i : Fin b ↦ ∑ j : Fin b, K_τ (X i) (X j))
        rw [h1, h2, mul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
      have hR : ∑ i : Fin b, (if 0 ≤ e i ∧ e i ≤ τ then
          Nhat X i / coxAsympRiskZero μ_Z β_star β_star (e i) - Nhat X i / Shat0 i else 0) =
          (∑ i : Fin b, if 0 ≤ e i ∧ e i ≤ τ then
            Nhat X i / coxAsympRiskZero μ_Z β_star β_star (e i) else 0) -
          (∑ i : Fin b, if 0 ≤ e i ∧ e i ≤ τ then Nhat X i / Shat0 i else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : 0 ≤ e i ∧ e i ≤ τ <;> simp [hi]
      rw [hlhs, hsplit_W, hK_sum, hR]; ring
    have hdiag_le : |(√(b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * ∑ i : Fin b, W_τ (X i) (X i))| ≤
      M_W / √(b : ℝ) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsb_pos), abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
      have hsum_le : |∑ i : Fin b, W_τ (X i) (X i)| ≤ (b : ℝ) * M_W :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          hW_bdd _ (hX i) _ (hX i)).trans_eq (by simp))
      calc (√(b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * |∑ i : Fin b, W_τ (X i) (X i)|)
          ≤ (√(b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * ((b : ℝ) * M_W)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hb_pos.le))
              (inv_nonneg.mpr hsb_pos.le)
        _ = M_W / √(b : ℝ) := by field_simp [hb_pos.ne', hsb_pos.ne']
    have hrem_le : |(√(b : ℝ))⁻¹ * ∑ i : Fin b, (if 0 ≤ e i ∧ e i ≤ τ then
        Nhat X i / coxAsympRiskZero μ_Z β_star β_star (e i) - Nhat X i / Shat0 i else 0)| ≤
        Q_b X := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsb_pos)]
      dsimp only [Q_b]; rw [mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr hsb_pos.le)
      by_cases hi : 0 ≤ e i ∧ e i ≤ τ
      · simp only [hi, and_self, ↓reduceIte]
        have hs0_ge := (coxAsympRiskZero_bounds hC β_star hi.1 hi.2).1
        have hN_le : |Nhat X i| ≤ M_1 := by
          dsimp only [Nhat, f_1]; rw [abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
          calc (b : ℝ)⁻¹ * |∑ j : Fin b, coxCenteredRiskKernel μ_Z β_star v τ (X i).1 (X j)|
              ≤ (b : ℝ)⁻¹ * ∑ _j : Fin b, M_1 := mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                  coxCenteredRiskKernel_abs_le hC_nn hC β_star v τ (X i).1 (hX j).2))
                (inv_nonneg.mpr hb_pos.le)
            _ = M_1 := by simp [hb_pos.ne']
        have hratio_le : |Nhat X i / Shat0 i| ≤ 2 * (‖v‖ * C) := by
          rw [← hmean_sub i hi]
          have h1 := coxWeightedMean_abs_le (fun j ↦ (hX j).2) β_star v i (e := e)
          have h2 := coxAsympMean_abs_le hC_nn hC β_star β_star v hi.1
          linarith [abs_sub (coxWeightedMean r w e i) (coxAsympMean μ_Z β_star β_star v (e i))]
        have hdiff_bdd : |Nhat X i / coxAsympRiskZero μ_Z β_star β_star (e i) -
          Nhat X i / Shat0 i| ≤
            B_diff := by
          refine (abs_sub _ _).trans (add_le_add ?_ hratio_le)
          rw [abs_div, abs_of_pos (hc_pos.trans_le hs0_ge)]
          exact div_le_div₀ hM1_nn hN_le hc_pos hs0_ge
        have hdev_eq : Shat0_dev X i = Shat0 i - coxAsympRiskZero μ_Z β_star β_star (e i) := by
          dsimp only [Shat0_dev, Shat0, f_0, r, e]
          have hi1 : 0 ≤ (X i).1 := hi.1
          have hi2 : (X i).1 ≤ τ := hi.2
          simp only [hi1, hi2, and_self, ↓reduceIte]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
        rw [hdev_eq]
        exact abs_div_sub_div_le_sq hc_pos (by positivity) hs0_ge (hShat_pos i) hdiff_bdd
      · simp only [hi, ↓reduceIte, abs_zero]; positivity
    have htot : |(√(b : ℝ))⁻¹ * (coxWeightedScore r w ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1)) e -
          ∑ i : Fin b, coxMartingaleTerm μ_Z β_star v τ (X i))| ≤
        M_W / √(b : ℝ) + |U_b X| + Q_b X := by
      rw [hdecomp, mul_add, mul_add]
      have h1 := abs_add_le
        ((√(b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * ∑ i : Fin b, W_τ (X i) (X i)) + U_b X)
        ((√(b : ℝ))⁻¹ * ∑ i : Fin b, (if 0 ≤ e i ∧ e i ≤ τ then
          Nhat X i / coxAsympRiskZero μ_Z β_star β_star (e i) - Nhat X i / Shat0 i else 0))
      have h2 := abs_add_le ((√(b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * ∑ i : Fin b, W_τ (X i) (X i))) (U_b X)
      linarith
    by_contra hnot; push Not at hnot; linarith
  have hprob_le : P_b.real {X | ε ≤ |(√(b : ℝ))⁻¹ *
        (coxWeightedScore (fun i ↦ coxRelativeRisk β_star (X i).2)
            (fun i ↦ inner ℝ (X i).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
            (fun i ↦ (X i).1) -
          ∑ i : Fin b, coxMartingaleTerm μ_Z β_star v τ (X i))|} ≤
      P_b.real {X | ε / 3 ≤ |U_b X|} + P_b.real {X | ε / 3 ≤ Q_b X} := by
    have hle : P_b {X | ε ≤ |(√(b : ℝ))⁻¹ *
        (coxWeightedScore (fun i ↦ coxRelativeRisk β_star (X i).2)
            (fun i ↦ inner ℝ (X i).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
            (fun i ↦ (X i).1) -
          ∑ i : Fin b, coxMartingaleTerm μ_Z β_star v τ (X i))|} ≤
        P_b ({X | ε / 3 ≤ |U_b X|} ∪ {X | ε / 3 ≤ Q_b X}) :=
      measure_mono_ae (hsub_ae.mono fun X hX hmem ↦ hX hmem)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans (measureReal_union_le _ _)
  have hU_prob : P_b.real {X | ε / 3 ≤ |U_b X|} ≤ (2 * M_W ^ 2 / (b : ℝ)) / (ε / 3) ^ 2 := by
    have hU_meas : Measurable U_b := measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_eval₂ hW_meas i j))
    have hU_sq_int : Integrable (fun X ↦ ‖U_b X‖ ^ 2) P_b := by
      refine Integrable.of_bound (hU_meas.norm.pow_const 2).aestronglyMeasurable
        (((√(b : ℝ))⁻¹ * ((b : ℝ)⁻¹ * ((b : ℝ) * (b : ℝ) * M_W))) ^ 2)
        ((ae_pi_mem_of_ae hS_ae b).mono fun X hX ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      dsimp only [U_b]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsb_pos), abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb_pos.le))
        (inv_nonneg.mpr hsb_pos.le)
      calc |∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W_τ (X i) (X j)|
          ≤ ∑ _i : Fin b, ((b : ℝ) * M_W) := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun j _ ↦ hW_bdd _ (hX i) _ (hX j)).trans (by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin b))
                  hMW_nn)))
        _ = (b : ℝ) * (b : ℝ) * M_W := by simp [mul_assoc]
    have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hU_sq_int
      (by positivity : (0 : ℝ) < ε / 3)
    have hint_U : ∫ X, ‖U_b X‖ ^ 2 ∂P_b ≤ 2 * M_W ^ 2 / (b : ℝ) := by
      have heq : (fun X ↦ ‖U_b X‖ ^ 2) = fun X ↦
          ((b : ℝ)⁻¹ ^ 3) * (∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W_τ (X i) (X j)) ^ 2 := by
        ext X; dsimp only [U_b]; rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, inv_pow,
          Real.sq_sqrt hb_pos.le, ← mul_assoc]; ring
      rw [heq, integral_const_mul]
      calc ((b : ℝ)⁻¹ ^ 3) * ∫ X, (∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, W_τ (X i) (X j)) ^ 2 ∂P_b
          ≤ ((b : ℝ)⁻¹ ^ 3) * (2 * (b : ℝ) ^ 2 * M_W ^ 2) := mul_le_mul_of_nonneg_left
            (integral_sq_degenerateUStat_le hS_ae hMW_nn hW_meas hW_bdd hW_zero_r hW_zero_l)
            (by positivity)
        _ = 2 * M_W ^ 2 / (b : ℝ) := by field_simp [hb_pos.ne']
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal
      (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))] at hr
    exact hr.trans (div_le_div_of_nonneg_right hint_U (sq_nonneg _))
  have hQ_prob : P_b.real {X | ε / 3 ≤ Q_b X} ≤
      (C_rem * (4 * (M_1 ^ 2 + M_0 ^ 2)) / √(b : ℝ)) / (ε / 3) := by
    have hN_res := fun i : Fin b ↦ integrable_and_integral_sq_avg_le hb1 hS_ae hM1_nn hf1_meas
      (fun p _ q hq ↦ coxCenteredRiskKernel_abs_le hC_nn hC β_star v τ p.1 hq.2)
      (fun p _ ↦ integral_coxCenteredRiskKernel_eq_zero hC β_star v τ p.1) i
    have hS0_res := fun i : Fin b ↦
      integrable_and_integral_sq_avg_le hb1 hS_ae hM0_nn hf0_meas hf0_bdd hf0_zero i
    have hterm_int : ∀ i : Fin b, Integrable (fun X ↦ (Nhat X i) ^ 2 + (Shat0_dev X i) ^ 2) P_b :=
      fun i ↦ (hN_res i).1.add (hS0_res i).1
    have hQ_int : Integrable Q_b P_b :=
      (integrable_finset_sum_local _ fun i _ ↦ hterm_int i).const_mul _
    have hint_Q : ∫ X, Q_b X ∂P_b ≤ C_rem * (4 * (M_1 ^ 2 + M_0 ^ 2)) / √(b : ℝ) := by
      dsimp only [Q_b]
      rw [integral_const_mul, integral_finset_sum_local _ fun i _ ↦ hterm_int i]
      calc (√(b : ℝ))⁻¹ * C_rem * ∑ i : Fin b, ∫ X, ((Nhat X i) ^ 2 + (Shat0_dev X i) ^ 2) ∂P_b
          ≤ (√(b : ℝ))⁻¹ * C_rem * ∑ _i : Fin b, (4 * M_1 ^ 2 / (b : ℝ) + 4 * M_0 ^ 2 / (b : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              rw [integral_add (hN_res i).1 (hS0_res i).1]
              exact add_le_add (hN_res i).2 (hS0_res i).2) (by positivity)
        _ = C_rem * (4 * (M_1 ^ 2 + M_0 ^ 2)) / √(b : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hb_pos.ne', hsb_pos.ne']
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun X ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)) hQ_int (ε / 3)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε / 3), mul_comm]
    exact hmark.trans hint_Q
  exact hprob_le.trans (add_le_add hU_prob hQ_prob)

end CoxScoreUStat

end Papers.arxiv_2603_27718
