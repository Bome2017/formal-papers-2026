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

public import Papers.arxiv_2601_11797.Appendix

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Least-Squares Estimator Achievability for Noisy QGT (`arXiv:2601.11797v2`)

This module formalizes the least-squares estimator (LSE) achievability results for the additive
Gaussian noise model and the noisy Z-channel model from Section 3 (`sec:maintheorems`) and
Section 4 (`sec:proofs`) of Li–Sangwan–Li–Mazumdar (*The Noisy Quantitative Group Testing
Problem*, `arXiv:2601.11797v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_11797.measurable_prod_lseMinimizer`: joint measurability of the canonical
  tie-breaking LSE decoder `lseMinimizer` in `(A, y)`.
* `Papers.arxiv_2601_11797.gaussian_qgt_lse_achievability`,
  `Papers.arxiv_2601_11797.gaussian_qgt_lse_achievability_lseMinimizer`: exact-recovery
  achievability `m = O(k log(n / k) / log(1 + k / σ²))` for additive Gaussian QGT (`C = 8`).
* `Papers.arxiv_2601_11797.zchannel_qgt_lse_achievability`,
  `Papers.arxiv_2601_11797.zchannel_qgt_lse_achievability_rpow`,
  `Papers.arxiv_2601_11797.zchannel_qgt_lse_achievability_lseMinimizer`: exact-recovery
  achievability `m = O(k log(n / k) / log(1 + 2 * zChannelCp p))` for noisy Z-channel QGT.

## Source correspondence

* Section 3 (`thm:gaussianQGT`, item 1, `main.tex:362-369`), §4.2.1 (`main.tex:522-683`):
  `gaussian_qgt_lse_achievability`, `gaussian_qgt_lse_achievability_lseMinimizer`.
* Section 3 (`thm:ZchannelQGT`, item 1, `main.tex:386-395`), §4.3.1 (`main.tex:837-927`):
  `zchannel_qgt_lse_achievability`, `zchannel_qgt_lse_achievability_rpow`,
  `zchannel_qgt_lse_achievability_lseMinimizer`.

## Source notes

* In `main.tex:903`, the Z-channel single-row bound omits the `t = 0` term from the discrete
  Gaussian sum bound, yielding a factor `e / √π > 1` when `C_p` is small; we instead establish an
  unconditional single-row exponential decay bound via the Paley–Zygmund inequality
  (`paley_zygmund_ge`) on `d(r)²`.
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real Filter
open scoped Matrix NNReal Topology

section MeasurabilityAndFubini

private lemma measurable_prod_lseObjective {m n : ℕ} (c : ℝ) (D : Finset (Fin n)) :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ lseObjective c p.1 p.2 D) := by
  simp only [lseObjective_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have h1 : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have h2 : Measurable
      (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ c * (p.1 *ᵥ supportVec D) i) := by
    simp only [mulVec_supportVec_apply]
    exact measurable_const.mul (Finset.measurable_sum D fun _ _ ↦
      Matrix.measurable_apply.comp measurable_fst)
  exact (h1.sub h2).pow_const 2

/-- Joint measurability of `lseMinimizer` in `(A, y)`. -/
theorem measurable_prod_lseMinimizer (m n k : ℕ) (c : ℝ) :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      lseMinimizer m n k c p.1 p.2) := by
  classical
  let ord : List (Finset (Fin n)) :=
    (List.finRange (Fintype.card (Finset (Fin n)))).map
      (Fintype.equivFin (Finset (Fin n))).symm
  let pred : Finset (Fin n) → (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) → Bool := fun D p ↦
    decide (D ∈ sparseSubsets n k ∧
      ∀ D' ∈ sparseSubsets n k, lseObjective c p.1 p.2 D ≤ lseObjective c p.1 p.2 D')
  have hpred : ∀ D, Measurable (pred D) := fun D ↦ by
    have htrue_set : {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) | pred D p = true} =
        if D ∈ sparseSubsets n k then
          ⋂ D' ∈ sparseSubsets n k,
            {p | lseObjective c p.1 p.2 D ≤ lseObjective c p.1 p.2 D'}
        else ∅ := by
      by_cases hD : D ∈ sparseSubsets n k <;> simp only [hD, ↓reduceIte] <;> ext p <;>
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, pred,
          decide_eq_true_eq, not_and]
      · exact ⟨fun h _ h' ↦ h.2 _ h', fun h ↦ ⟨hD, h⟩⟩
      · exact fun hD' ↦ False.elim (hD hD')
    have hmeas_true :
        MeasurableSet {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) | pred D p = true} := by
      rw [htrue_set]; split_ifs
      · exact Finset.measurableSet_biInter _ fun D' _ ↦
          measurableSet_le (measurable_prod_lseObjective c D) (measurable_prod_lseObjective c D')
      · exact MeasurableSet.empty
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have hset : pred D ⁻¹' ({false} : Set Bool) =
          ({p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) | pred D p = true})ᶜ := by ext p; simp
      rw [hset]; exact hmeas_true.compl
    · simpa [Set.preimage] using hmeas_true
  have hcomp :
      (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ lseMinimizer m n k c p.1 p.2) =
        (fun (P : Finset (Fin n) → Bool) ↦ (ord.find? fun D ↦ P D).getD ∅) ∘
          fun p D ↦ pred D p := by
    ext p; simp only [Function.comp_apply, pred, ord, lseMinimizer_def]
  rw [hcomp]
  exact Measurable.of_discrete.comp (Measurable.of_eval hpred)

private lemma integrable_probReal_set {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {s : Set (α × Ω)} (hs : MeasurableSet s) :
    Integrable (fun x ↦ ν.real (Prod.mk x ⁻¹' s)) μ :=
  Integrable.of_bound ((measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable) 1
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma measureReal_prod_apply_eq_integral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := by
  have hint := integrable_probReal_set μ ν hs
  have hnn : 0 ≤ ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := integral_nonneg fun _ ↦ measureReal_nonneg
  have hof : ENNReal.ofReal (∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ) = (μ.prod ν) s := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      Measure.prod_apply hs]
    exact lintegral_congr fun x ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  rw [measureReal_def, ← hof, ENNReal.toReal_ofReal hnn]

private lemma integrable_pair_tail {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} (c : ℝ)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (obs : Matrix (Fin m) (Fin n) ℝ → Ω → Finset (Fin n) → Fin m → ℝ)
    (D D' : Finset (Fin n))
    (hobs_meas : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × Ω ↦ obs p.1 p.2 D)) :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦
      ν.real {ω | lseObjective c A (obs A ω D) D' ≤ lseObjective c A (obs A ω D) D})
      (bernoulliMatrixMeasure m n) :=
  integrable_probReal_set _ ν (measurableSet_le
    ((measurable_prod_lseObjective c D').comp (measurable_fst.prodMk hobs_meas))
    ((measurable_prod_lseObjective c D).comp (measurable_fst.prodMk hobs_meas)))

private lemma integrable_prod_row_le_one {m n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g) (hg01 : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ∏ i : Fin m, g (A i))
      (bernoulliMatrixMeasure m n) := by
  have hm : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ∏ i : Fin m, g (A i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      hg_meas.comp (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun A ↦ ?_)
  have h01 : 0 ≤ ∏ i : Fin m, g (A i) ∧ ∏ i : Fin m, g (A i) ≤ 1 :=
    Finset.prod_induction _ (fun x ↦ 0 ≤ x ∧ x ≤ 1)
      (fun x y hx hy ↦ ⟨mul_nonneg hx.1 hy.1,
        (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa using hy.2)⟩)
      ⟨zero_le_one, le_rfl⟩ (fun i _ ↦ hg01 (A i))
  rw [Real.norm_of_nonneg h01.1]
  exact h01.2

private lemma lse_error_prod_le_sum {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ} (c : ℝ)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (obs : Matrix (Fin m) (Fin n) ℝ → Ω → Finset (Fin n) → Fin m → ℝ)
    (dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → Finset (Fin n))
    (hdec_meas : Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ dec q.1 q.2))
    (hdec_lse : ∀ A, IsLSEMinimizer m n k c A (dec A))
    {D : Finset (Fin n)} (hD : D ∈ sparseSubsets n k)
    (hobs_meas : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × Ω ↦ obs p.1 p.2 D)) :
    ((bernoulliMatrixMeasure m n).prod ν).real
        {p | dec p.1 (obs p.1 p.2 D) ≠ D} ≤
      ∑ D' ∈ (sparseSubsets n k).erase D,
        ∫ A, ν.real {ω | lseObjective c A (obs A ω D) D' ≤ lseObjective c A (obs A ω D) D}
          ∂bernoulliMatrixMeasure m n := by
  have herr_meas : MeasurableSet
      {p : Matrix (Fin m) (Fin n) ℝ × Ω | dec p.1 (obs p.1 p.2 D) ≠ D} :=
    (hdec_meas.comp (measurable_fst.prodMk hobs_meas))
      (MeasurableSet.compl (measurableSet_singleton D))
  rw [measureReal_prod_apply_eq_integral (bernoulliMatrixMeasure m n) ν herr_meas]
  have hle_pt : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      ν.real (Prod.mk A ⁻¹' {p | dec p.1 (obs p.1 p.2 D) ≠ D}) ≤
        ∑ D' ∈ (sparseSubsets n k).erase D,
          ν.real {ω | lseObjective c A (obs A ω D) D' ≤ lseObjective c A (obs A ω D) D} := by
    intro A
    have hsub : Prod.mk A ⁻¹' {p | dec p.1 (obs p.1 p.2 D) ≠ D} ⊆
        ⋃ D' ∈ (sparseSubsets n k).erase D,
          {ω | lseObjective c A (obs A ω D) D' ≤ lseObjective c A (obs A ω D) D} := by
      intro ω hω
      obtain ⟨D', hD'mem, hD'ne, hD'le⟩ := (hdec_lse A).exists_le_of_ne hD hω
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hD'ne, hD'mem⟩) hD'le
    exact (measureReal_mono hsub (measure_ne_top ν _)).trans (measureReal_biUnion_finset_le _ _)
  have hint_pt : ∀ D' ∈ (sparseSubsets n k).erase D,
      Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦
        ν.real {ω | lseObjective c A (obs A ω D) D' ≤ lseObjective c A (obs A ω D) D})
        (bernoulliMatrixMeasure m n) := fun D' _ ↦
    integrable_pair_tail c ν obs D D' hobs_meas
  calc ∫ A, ν.real (Prod.mk A ⁻¹' {p | dec p.1 (obs p.1 p.2 D) ≠ D}) ∂bernoulliMatrixMeasure m n
      ≤ ∫ A, ∑ D' ∈ (sparseSubsets n k).erase D,
          ν.real {ω | lseObjective c A (obs A ω D) D' ≤ lseObjective c A (obs A ω D) D}
            ∂bernoulliMatrixMeasure m n :=
        integral_mono (integrable_probReal_set _ ν herr_meas) (integrable_finsetSum _ hint_pt)
          hle_pt
    _ = ∑ D' ∈ (sparseSubsets n k).erase D,
          ∫ A, ν.real {ω | lseObjective c A (obs A ω D) D' ≤ lseObjective c A (obs A ω D) D}
            ∂bernoulliMatrixMeasure m n :=
        integral_finsetSum _ hint_pt

private lemma iSup_mem_finset_nonneg {α : Type*} [Finite α] [Nonempty α] (s : Finset α)
    {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ⨆ x ∈ s, f x := by
  classical
  let x₀ : α := Classical.arbitrary α
  refine le_trans ?_ (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) x₀)
  by_cases hx₀ : x₀ ∈ s <;> simp [hx₀, hf]

private lemma iSup_mem_finset_le {α : Type*} (s : Finset α) {f : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x ∈ s, f x ≤ B) : ⨆ x ∈ s, f x ≤ B := by
  by_cases hne : Nonempty α
  · refine ciSup_le fun x ↦ ?_; by_cases hx : x ∈ s <;> simp [hx, hB, hf]
  · have : IsEmpty α := not_nonempty_iff.mp hne; simp [hB]

end MeasurabilityAndFubini

section SupportCounting

private lemma card_sdiff_pos_of_mem_erase {n k : ℕ} {D D' : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hD' : D' ∈ (sparseSubsets n k).erase D) :
    1 ≤ (D' \ D).card := by
  by_contra h0
  have hc0 : (D' \ D).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hc0
  exact (Finset.mem_erase.mp hD').1 (Finset.eq_of_subset_of_card_le hc0 (by
    rw [mem_sparseSubsets_iff.mp hD, mem_sparseSubsets_iff.mp (Finset.mem_erase.mp hD').2]))

private lemma sum_Icc_sq_inv_le {n k : ℕ} {g : ℕ → ℝ} (hkn : k ≤ n) (hn : (0 : ℝ) < n)
    (hg : ∀ l ∈ Finset.Icc 1 k, g l ≤ (n : ℝ)⁻¹ ^ 2) :
    ∑ l ∈ Finset.Icc 1 k, g l ≤ (n : ℝ)⁻¹ := by
  calc ∑ l ∈ Finset.Icc 1 k, g l
      ≤ ∑ _l ∈ Finset.Icc 1 k, (n : ℝ)⁻¹ ^ 2 := Finset.sum_le_sum hg
    _ = (k : ℝ) * (n : ℝ)⁻¹ ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (n : ℝ)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (sq_nonneg _)
    _ = (n : ℝ)⁻¹ := by field_simp [hn.ne']

private lemma card_sparseSubsets_sdiff_eq_le {n k l : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hl : 1 ≤ l) :
    ((((sparseSubsets n k).erase D).filter (fun D' ↦ (D' \ D).card = l)).card : ℝ) ≤
      (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ^ l := by
  classical
  have hDc : D.card = k := mem_sparseSubsets_iff.mp hD
  have hnat : (((sparseSubsets n k).erase D).filter (fun D' ↦ (D' \ D).card = l)).card ≤
      k.choose l * (n - k).choose l := by
    have hcard_prod : (D.powersetCard l ×ˢ (Finset.univ \ D).powersetCard l).card =
        k.choose l * (n - k).choose l := by
      simp [Finset.card_product, Finset.card_powersetCard, Finset.card_sdiff,
        Finset.subset_univ, hDc]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn (fun D' ↦ (D \ D', D' \ D)) (fun D' hD' ↦ ?_) ?_
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_erase,
        mem_sparseSubsets_iff] at hD'
      have hsdiff : (D \ D').card = l := by
        rw [← card_sdiff_eq_of_mem_sparseSubsets hD (mem_sparseSubsets_iff.mpr hD'.1.2), hD'.2]
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hsdiff⟩,
        Finset.mem_powersetCard.mpr
          ⟨fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩,
            hD'.2⟩⟩
    · intro D₁ _ D₂ _ heq
      have hrecon : ∀ T : Finset (Fin n), T = (D \ (D \ T)) ∪ (T \ D) := fun T ↦ by
        ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have h1 : D \ D₁ = D \ D₂ := (Prod.ext_iff.mp heq).1
      have h2 : D₁ \ D = D₂ \ D := (Prod.ext_iff.mp heq).2
      rw [hrecon D₁, hrecon D₂, h1, h2]
  have hreal : ((((sparseSubsets n k).erase D).filter (fun D' ↦ (D' \ D).card = l)).card : ℝ) ≤
      (k.choose l : ℝ) * (n.choose l : ℝ) :=
    (by exact_mod_cast hnat : _ ≤ (k.choose l : ℝ) * ((n - k).choose l : ℝ)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose l (Nat.sub_le n k))
        (Nat.cast_nonneg _))
  calc ((((sparseSubsets n k).erase D).filter (fun D' ↦ (D' \ D).card = l)).card : ℝ)
      ≤ (k.choose l : ℝ) * (n.choose l : ℝ) := hreal
    _ ≤ (Real.exp 1 * k / l) ^ l * (Real.exp 1 * n / l) ^ l :=
        mul_le_mul (lemma_N_choose_M k hl) (lemma_N_choose_M n hl)
          (Nat.cast_nonneg _) (by positivity)
    _ = (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ^ l := by
        rw [← mul_pow]; congr 1
        have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        calc (Real.exp 1 * k / l) * (Real.exp 1 * n / l)
            = (Real.exp 1 * Real.exp 1) * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2 := by ring
          _ = Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2 := by rw [hexp2]

private lemma mul_log_exp_sq_mul_div_sq_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) {x : ℝ}
    (hx1 : 1 ≤ x) (hxk : x ≤ k) :
    x * Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / x ^ 2) ≤
      (k : ℝ) * Real.log (Real.exp 2 * (n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkn_real : (k : ℝ) < n := by exact_mod_cast hkn
  let K : ℝ := Real.exp 2 * (k : ℝ) * (n : ℝ)
  have hK_pos : 0 < K := by positivity
  let f : ℝ → ℝ := fun t ↦ t * Real.log (K / t ^ 2)
  let f' : ℝ → ℝ := fun t ↦ Real.log ((k : ℝ) * (n : ℝ) / t ^ 2)
  have hcont : ContinuousOn f (Set.Icc (1 : ℝ) k) :=
    continuousOn_id.mul (ContinuousOn.log
      (continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1]))
      fun t ht ↦ (div_pos hK_pos (sq_pos_of_pos (by linarith [ht.1]))).ne')
  have hderiv : ∀ t ∈ interior (Set.Icc (1 : ℝ) k),
      HasDerivWithinAt f (f' t) (interior (Set.Icc (1 : ℝ) k)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hK_div : HasDerivAt (fun u ↦ K / u ^ 2) (-(2 * K) / t ^ 3) t := by
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      refine ((hasDerivAt_const t K).div hpow (pow_ne_zero 2 ht_pos.ne')).congr_deriv ?_
      field_simp [ht_pos.ne']; ring
    have hlog_div : HasDerivAt (fun u ↦ Real.log (K / u ^ 2)) (-2 / t) t := by
      refine (hK_div.log (div_pos hK_pos (sq_pos_of_pos ht_pos)).ne').congr_deriv ?_
      field_simp [ht_pos.ne', hK_pos.ne']
    have hval : 1 * Real.log (K / t ^ 2) + t * (-2 / t) = f' t := by
      have hK_eq : K / t ^ 2 = Real.exp 2 * ((k : ℝ) * (n : ℝ) / t ^ 2) := by
        dsimp [K]; ring
      rw [hK_eq, Real.log_mul (Real.exp_pos 2).ne'
        (div_pos (mul_pos hk_pos hn_pos) (sq_pos_of_pos ht_pos)).ne', Real.log_exp]
      dsimp [f']; field_simp [ht_pos.ne']; ring
    exact (((hasDerivAt_id t).mul hlog_div).congr_deriv hval).hasDerivWithinAt
  have hf'_nonneg : ∀ t ∈ interior (Set.Icc (1 : ℝ) k), 0 ≤ f' t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact (Real.log_pos ((one_lt_div (sq_pos_of_pos ht_pos)).mpr (by nlinarith [ht.1, ht.2]))).le
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 (k : ℝ)) hcont hderiv hf'_nonneg
    ⟨hx1, hxk⟩ (Set.right_mem_Icc.mpr (by exact_mod_cast hk)) hxk
  have hfk : f (k : ℝ) = (k : ℝ) * Real.log (Real.exp 2 * (n : ℝ) / (k : ℝ)) := by
    dsimp [f, K]; congr 2; field_simp [hk_pos.ne']
  simpa [f, K, hfk] using hle

private lemma sum_sdiff_card_fiber_le {n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {P : Finset (Fin n) → ℝ} {f : ℕ → ℝ}
    (hf_nn : ∀ l, 0 ≤ f l) (hP : ∀ D' ∈ (sparseSubsets n k).erase D, P D' ≤ f (D' \ D).card) :
    ∑ D' ∈ (sparseSubsets n k).erase D, P D' ≤
      ∑ l ∈ Finset.Icc 1 k, (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ^ l * f l := by
  classical
  have hmaps : ∀ D' ∈ (sparseSubsets n k).erase D, (D' \ D).card ∈ Finset.Icc 1 k :=
    fun D' hD' ↦ Finset.mem_Icc.mpr ⟨card_sdiff_pos_of_mem_erase hD hD',
      (Finset.card_le_card Finset.sdiff_subset).trans_eq
        (mem_sparseSubsets_iff.mp (Finset.mem_erase.mp hD').2)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  calc ∑ D' ∈ ((sparseSubsets n k).erase D).filter (fun D' ↦ (D' \ D).card = l), P D'
      ≤ ∑ _D' ∈ ((sparseSubsets n k).erase D).filter (fun D' ↦ (D' \ D).card = l), f l :=
        Finset.sum_le_sum fun D' hD' ↦ by
          have hmem := Finset.mem_filter.mp hD'
          exact (hP D' hmem.1).trans_eq (congrArg f hmem.2)
    _ = ((((sparseSubsets n k).erase D).filter (fun D' ↦ (D' \ D).card = l)).card : ℝ) * f l := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ^ l * f l :=
        mul_le_mul_of_nonneg_right (card_sparseSubsets_sdiff_eq_le hD (Finset.mem_Icc.mp hl).1)
          (hf_nn l)

private lemma natFloor_rpow_le (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Nat.floor ((n : ℝ) ^ θ) ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hθ.1.ne']
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hrpow := Real.rpow_le_rpow_of_exponent_le hn1 hθ.2.le
    rw [Real.rpow_one] at hrpow
    exact Nat.floor_le_of_le hrpow

private lemma tendsto_natFloor_rpow_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ (Nat.floor ((n : ℝ) ^ θ) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards with n
  change (n : ℝ) ^ θ + -1 ≤ (Nat.floor ((n : ℝ) ^ θ) : ℝ)
  linarith [Nat.sub_one_lt_floor ((n : ℝ) ^ θ)]

end SupportCounting

section GaussianLSE

private lemma gaussian_cond_tail_le {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (D D' : Finset (Fin n)) :
    (gaussianNoiseMeasure m σ).real
        {N | lseObjective 1 A (gaussianObs A N D) D' ≤
          lseObjective 1 A (gaussianObs A N D) D} ≤
      Real.exp (-(∑ i : Fin m,
        ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) ^ 2) / (8 * σ ^ 2)) := by
  let b : Fin m → ℝ := fun i ↦ (A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i
  have hset : {N : Fin m → ℝ | lseObjective 1 A (gaussianObs A N D) D' ≤
        lseObjective 1 A (gaussianObs A N D) D} =
      {N : Fin m → ℝ | ∑ i : Fin m, (b i) ^ 2 ≤ ∑ i : Fin m, (2 * b i) * N i} := by
    ext N
    simp only [Set.mem_ofPred_eq, lseObjective_le_iff, gaussianObs_apply]
    have hlhs : (1 : ℝ) ^ 2 * ∑ i : Fin m, (b i) ^ 2 = ∑ i : Fin m, (b i) ^ 2 := by ring
    have hrhs :
        2 * (1 : ℝ) * ∑ i : Fin m, b i * (∑ j ∈ D, A i j + N i - 1 * (A *ᵥ supportVec D) i) =
          ∑ i : Fin m, (2 * b i) * N i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_supportVec_apply]; ring
    change (1 : ℝ) ^ 2 * ∑ i, (b i) ^ 2 ≤ _ ↔ _
    rw [hlhs, hrhs]
  rw [hset]
  let X : Fin m → (Fin m → ℝ) → ℝ := fun i N ↦ (2 * b i) * N i
  let c : Fin m → ℝ≥0 := fun i ↦ ⟨(2 * b i) ^ 2, sq_nonneg _⟩ * Real.toNNReal (σ ^ 2)
  have hindep : iIndepFun X (gaussianNoiseMeasure m σ) :=
    (iIndepFun_gaussianNoiseMeasure σ).comp (fun i x ↦ (2 * b i) * x)
      fun _ ↦ measurable_const.mul measurable_id
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (X i) (c i) (gaussianNoiseMeasure m σ) := fun i _ ↦
    (hasSubgaussianMGF_eval_gaussianNoiseMeasure σ i).const_mul (2 * b i)
  have hε : 0 ≤ ∑ i : Fin m, (b i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG hε
  change (gaussianNoiseMeasure m σ).real {N | ∑ i, (b i) ^ 2 ≤ ∑ i, (2 * b i) * N i} ≤ _ at htail
  refine htail.trans_eq ?_
  have hc_sum : 2 * (↑(∑ i : Fin m, c i) : ℝ) = 8 * σ ^ 2 * ∑ i : Fin m, (b i) ^ 2 := by
    have hterm : ∀ i : Fin m, (c i : ℝ) = 4 * σ ^ 2 * (b i) ^ 2 := fun i ↦ by
      change (2 * b i) ^ 2 * (Real.toNNReal (σ ^ 2) : ℝ) = _
      rw [Real.coe_toNNReal _ (sq_nonneg σ)]; ring
    push_cast; simp_rw [hterm, ← Finset.mul_sum]; ring
  change Real.exp (-(∑ i, (b i) ^ 2) ^ 2 / (2 * (↑(∑ i, c i) : ℝ))) =
    Real.exp (-(∑ i, (b i) ^ 2) / (8 * σ ^ 2))
  rw [hc_sum]
  by_cases hS0 : ∑ i : Fin m, (b i) ^ 2 = 0
  · rw [hS0]; norm_num
  · congr 1; field_simp [hS0, hσ.ne']

private lemma gaussian_row_bound_small {n l : ℕ} (hl : 1 ≤ l) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (h1 : S₁.card = l) (h2 : S₂.card = l) {σ : ℝ} (hσ : 0 < σ) :
    ∫ r : Fin n → ℝ,
        Real.exp (-(((∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j) ^ 2) / (8 * σ ^ 2))
        ∂rowBernoulliMeasure n halfUnitInterval ≤
      (1 + Real.exp (-1 / (8 * σ ^ 2))) / 2 := by
  rw [integral_rowBernoulliMeasure_sub hdisj h1 h2 (fun x ↦ Real.exp (-x ^ 2 / (8 * σ ^ 2)))]
  let w : ℤ → ℝ := fun t ↦ (4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) (l + t.natAbs) : ℝ)
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(l : ℤ)) l := Finset.mem_Icc.mpr (by omega)
  have hw_total : ∑ t ∈ Finset.Icc (-(l : ℤ)) l, w t = 1 := by
    have hint := integral_rowBernoulliMeasure_sub hdisj h1 h2 (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hint
    exact hint.symm
  have hw_sum : ∑ t ∈ (Finset.Icc (-(l : ℤ)) l).erase 0, w t = 1 - w 0 := by
    have hs := Finset.add_sum_erase (Finset.Icc (-(l : ℤ)) l) w hmem0; linarith
  have hsplit :
      ∑ t ∈ Finset.Icc (-(l : ℤ)) l, w t * Real.exp (-((t : ℝ) ^ 2) / (8 * σ ^ 2)) =
        w 0 + ∑ t ∈ (Finset.Icc (-(l : ℤ)) l).erase 0,
          w t * Real.exp (-((t : ℝ) ^ 2) / (8 * σ ^ 2)) := by
    rw [← Finset.add_sum_erase _ _ hmem0]; simp
  have hrest_le :
      ∑ t ∈ (Finset.Icc (-(l : ℤ)) l).erase 0,
          w t * Real.exp (-((t : ℝ) ^ 2) / (8 * σ ^ 2)) ≤
        (1 - w 0) * Real.exp (-1 / (8 * σ ^ 2)) := by
    calc ∑ t ∈ (Finset.Icc (-(l : ℤ)) l).erase 0,
          w t * Real.exp (-((t : ℝ) ^ 2) / (8 * σ ^ 2))
        ≤ ∑ t ∈ (Finset.Icc (-(l : ℤ)) l).erase 0, w t * Real.exp (-1 / (8 * σ ^ 2)) := by
          refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by positivity)
          have htsq : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
            have h1z : (1 : ℤ) ≤ t ^ 2 := by
              rcases lt_or_gt_of_ne (Finset.mem_erase.mp ht).1 with hlt | hgt <;> nlinarith
            exact_mod_cast h1z
          exact div_le_div_of_nonneg_right (neg_le_neg htsq) (by positivity)
      _ = (1 - w 0) * Real.exp (-1 / (8 * σ ^ 2)) := by rw [← Finset.sum_mul, hw_sum]
  have hw0 : w 0 ≤ 1 / 2 := by simpa [w] using centralBinom_mul_inv_four_pow_le_half hl
  have hexp_le : Real.exp (-1 / (8 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hgoal : w 0 + (1 - w 0) * Real.exp (-1 / (8 * σ ^ 2)) ≤
      (1 + Real.exp (-1 / (8 * σ ^ 2))) / 2 := by nlinarith
  exact (hsplit.le.trans (add_le_add le_rfl hrest_le)).trans hgoal

private lemma gaussian_row_bound_large {n l : ℕ} (hl : 1 ≤ l) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (h1 : S₁.card = l) (h2 : S₂.card = l) {σ : ℝ} (hσ : 0 < σ) :
    ∫ r : Fin n → ℝ,
        Real.exp (-(((∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j) ^ 2) / (8 * σ ^ 2))
        ∂rowBernoulliMeasure n halfUnitInterval ≤
      (Real.exp 1 / (Real.pi * Real.sqrt 2)) * (1 + Real.sqrt (8 * Real.pi * σ ^ 2)) /
        Real.sqrt l := by
  rw [integral_rowBernoulliMeasure_sub hdisj h1 h2 (fun x ↦ Real.exp (-x ^ 2 / (8 * σ ^ 2)))]
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let α : ℝ := 1 / (8 * σ ^ 2) + 1 / (2 * (l : ℝ))
  have hα : 0 < α := by positivity
  have hterm :
      ∑ t ∈ Finset.Icc (-(l : ℤ)) l,
          ((4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) (l + t.natAbs) : ℝ)) *
            Real.exp (-((t : ℝ) ^ 2) / (8 * σ ^ 2)) ≤
        (Real.exp 1 / (Real.pi * Real.sqrt (2 * l))) *
          ∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htl : t.natAbs ≤ l := by simp only [Finset.mem_Icc] at ht; omega
    have hle := mul_le_mul_of_nonneg_right (lemma_exp_int hl htl)
      (Real.exp_pos (-((t : ℝ) ^ 2) / (8 * σ ^ 2))).le
    refine hle.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [α]; ring
  have hsqrt_le : Real.sqrt (Real.pi / α) ≤ Real.sqrt (8 * Real.pi * σ ^ 2) := by
    refine Real.sqrt_le_sqrt ((div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (le_add_of_nonneg_right (by positivity))).trans_eq ?_)
    rw [div_div_eq_mul_div, div_one]; ring
  have hcomb := mul_le_mul_of_nonneg_left
    ((sum_exp_neg_mul_sq_Icc_le hα l).trans (add_le_add le_rfl hsqrt_le))
    (by positivity : 0 ≤ Real.exp 1 / (Real.pi * Real.sqrt (2 * l)))
  refine (hterm.trans hcomb).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num)]; ring

private lemma integral_prod_rows_bernoulliMatrixMeasure {m n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ, ∏ i : Fin m, g (A i) ∂bernoulliMatrixMeasure m n =
      (∫ r : Fin n → ℝ, g r ∂rowBernoulliMeasure n halfUnitInterval) ^ m := by
  have hrow_meas : ∀ i : Fin m, Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i) :=
    fun i ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  have hindep : iIndepFun (fun i (A : Matrix (Fin m) (Fin n) ℝ) ↦ A i)
      (bernoulliMatrixMeasure m n) := by
    rw [bernoulliMatrixMeasure_def]; exact iIndepFun_rows_matrixBernoulliMeasure halfUnitInterval
  have hfac := hindep.integral_fun_prod_comp (f := fun _ ↦ g)
    (fun i ↦ (hrow_meas i).aemeasurable) (fun _ ↦ hg_meas.aestronglyMeasurable)
  have hrow_eq : ∀ i : Fin m,
      ∫ A : Matrix (Fin m) (Fin n) ℝ, g (A i) ∂bernoulliMatrixMeasure m n =
        ∫ r, g r ∂rowBernoulliMeasure n halfUnitInterval := fun i ↦ by
    have hlaw : HasLaw (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i)
        (rowBernoulliMeasure n halfUnitInterval) (bernoulliMatrixMeasure m n) := by
      rw [bernoulliMatrixMeasure_def]; exact hasLaw_row_matrixBernoulliMeasure halfUnitInterval i
    rw [← hlaw.map_eq, integral_map (hrow_meas i).aemeasurable hg_meas.aestronglyMeasurable]
  rw [hfac, Finset.prod_congr rfl fun i _ ↦ hrow_eq i, Finset.prod_const, Finset.card_fin]

private lemma gaussian_pair_integral_le {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (D D' : Finset (Fin n)) :
    ∫ A, (gaussianNoiseMeasure m σ).real
          {N | lseObjective 1 A (gaussianObs A N D) D' ≤
            lseObjective 1 A (gaussianObs A N D) D}
        ∂bernoulliMatrixMeasure m n ≤
      (∫ r : Fin n → ℝ,
          Real.exp (-(((∑ j ∈ D' \ D, r j) - ∑ j ∈ D \ D', r j) ^ 2) / (8 * σ ^ 2))
          ∂rowBernoulliMeasure n halfUnitInterval) ^ m := by
  let g : (Fin n → ℝ) → ℝ := fun r ↦
    Real.exp (-(((∑ j ∈ D' \ D, r j) - ∑ j ∈ D \ D', r j) ^ 2) / (8 * σ ^ 2))
  have hg_meas : Measurable g := Real.measurable_exp.comp
    ((((Finset.measurable_sum (D' \ D) fun j _ ↦ measurable_pi_apply j).sub
      (Finset.measurable_sum (D \ D') fun j _ ↦ measurable_pi_apply j)).pow_const 2).neg.div_const
      _)
  have hint_lhs := integrable_pair_tail 1 (gaussianNoiseMeasure m σ) gaussianObs D D'
    (measurable_gaussianObs D)
  have hint_rhs := integrable_prod_row_le_one (m := m) g hg_meas fun r ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))⟩
  have hpt : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      (gaussianNoiseMeasure m σ).real
          {N | lseObjective 1 A (gaussianObs A N D) D' ≤
            lseObjective 1 A (gaussianObs A N D) D} ≤
        ∏ i : Fin m, g (A i) := fun A ↦ by
    refine (gaussian_cond_tail_le hσ A D D').trans_eq ?_
    have hsum_eq : ∑ i : Fin m, ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) ^ 2 =
        ∑ i : Fin m, ((∑ j ∈ D' \ D, A i j) - ∑ j ∈ D \ D', A i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_supportVec_sub_apply]
    rw [hsum_eq, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ by dsimp [g]; rw [neg_div]
  exact (integral_mono hint_lhs hint_rhs hpt).trans_eq
    (integral_prod_rows_bernoulliMatrixMeasure g hg_meas)

private lemma gaussian_case1_term_le {θ q : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hq_pos : 0 < q) (hlogq_neg : Real.log q < 0)
    {n k m l : ℕ} (hl1 : 1 ≤ l) (hk1 : 1 ≤ k) (hkn : k < n)
    (hl_sqrt : (l : ℝ) ≤ Real.sqrt k) (hn_exp : Real.exp 2 ≤ n)
    (hk_half : (1 / 2 : ℝ) * (n : ℝ) ^ θ ≤ k)
    (hqtr : (20 / θ) ≤ ((20 / 3) * ((1 - θ) / θ) * (-Real.log q)) *
      Real.sqrt (1 / 2) * (n : ℝ) ^ (θ / 4))
    (hm_lin : (20 / 3) * ((1 - θ) / θ) * (k : ℝ) ≤ m) :
    (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ^ l * q ^ m ≤ (n : ℝ)⁻¹ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hbase_pos : 0 < Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2 := by positivity
  have hterm_pos := mul_pos (pow_pos hbase_pos l) (pow_pos hq_pos m)
  rw [← Real.log_le_log_iff hterm_pos (pow_pos (inv_pos.mpr hn_pos) 2),
    Real.log_mul (pow_pos hbase_pos _).ne' (pow_pos hq_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]
  have hlog_exp_n : 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hn_exp
  have hkn_real : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
  have hlog_base : Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ≤
      3 * Real.log (n : ℝ) := by
    have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hl1)
    have hdiv_le : Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2 ≤ Real.exp 2 * (n : ℝ) ^ 2 := by
      calc Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2
          ≤ Real.exp 2 * (k : ℝ) * (n : ℝ) := div_le_self (by positivity) hl_ge1
        _ ≤ Real.exp 2 * (n : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkn_real (Real.exp_pos 2).le)
              hn_pos.le
        _ = Real.exp 2 * (n : ℝ) ^ 2 := by ring
    calc Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2)
        ≤ Real.log (Real.exp 2 * (n : ℝ) ^ 2) := Real.log_le_log hbase_pos hdiv_le
      _ = 2 + 2 * Real.log (n : ℝ) := by
          rw [Real.log_mul (Real.exp_pos 2).ne' (pow_ne_zero 2 hn_pos.ne'),
            Real.log_exp, Real.log_pow]; ring
      _ ≤ 3 * Real.log (n : ℝ) := by linarith
  have hpos_part : (l : ℝ) * Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) +
      2 * Real.log (n : ℝ) ≤ 5 * Real.sqrt k * Real.log (n : ℝ) := by
    have hsqk1 : 1 ≤ Real.sqrt k := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
    have h1 := mul_le_mul_of_nonneg_left hlog_base hl_pos.le
    have h2 := mul_le_mul_of_nonneg_right hl_sqrt (by linarith : 0 ≤ 3 * Real.log (n : ℝ))
    nlinarith [hlog_exp_n]
  let c₁ : ℝ := (20 / 3) * ((1 - θ) / θ) * (-Real.log q)
  have hc₁_pos : 0 < c₁ :=
    mul_pos (mul_pos (by norm_num) (div_pos (sub_pos.mpr hθ.2) hθ.1)) (neg_pos.mpr hlogq_neg)
  have hlogn_qtr : (θ / 4) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (θ / 4) := by
    rw [← Real.log_rpow hn_pos _]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (θ / 4))]
  have hsqrt_k_lb : Real.sqrt (1 / 2) * (n : ℝ) ^ (θ / 4) * (n : ℝ) ^ (θ / 4) ≤ Real.sqrt k := by
    have hmul_rpow : (n : ℝ) ^ (θ / 4) * (n : ℝ) ^ (θ / 4) = (n : ℝ) ^ (θ / 2) := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    have hsqrt_rpow : Real.sqrt ((n : ℝ) ^ θ) = (n : ℝ) ^ (θ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; ring_nf
    calc Real.sqrt (1 / 2) * (n : ℝ) ^ (θ / 4) * (n : ℝ) ^ (θ / 4)
        = Real.sqrt (1 / 2) * Real.sqrt ((n : ℝ) ^ θ) := by rw [mul_assoc, hmul_rpow, hsqrt_rpow]
      _ = Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) ^ θ) :=
          (Real.sqrt_mul (by norm_num) ((n : ℝ) ^ θ)).symm
      _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk_half
  have h5_le : 5 * Real.log (n : ℝ) ≤ c₁ * Real.sqrt k := by
    have hdiv : Real.log (n : ℝ) ≤ (4 / θ) * (n : ℝ) ^ (θ / 4) := by
      have hmul : (θ / 4) * Real.log (n : ℝ) ≤ (θ / 4) * ((4 / θ) * (n : ℝ) ^ (θ / 4)) :=
        hlogn_qtr.trans_eq (by field_simp [hθ.1.ne'])
      exact le_of_mul_le_mul_left hmul (div_pos hθ.1 (by norm_num))
    have hlog_bd : 5 * Real.log (n : ℝ) ≤ (20 / θ) * (n : ℝ) ^ (θ / 4) :=
      (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq (by ring)
    have hqtr_bd : (20 / θ) * (n : ℝ) ^ (θ / 4) ≤
        c₁ * (Real.sqrt (1 / 2) * (n : ℝ) ^ (θ / 4) * (n : ℝ) ^ (θ / 4)) := by
      calc (20 / θ) * (n : ℝ) ^ (θ / 4)
          ≤ (c₁ * Real.sqrt (1 / 2) * (n : ℝ) ^ (θ / 4)) * (n : ℝ) ^ (θ / 4) :=
            mul_le_mul_of_nonneg_right hqtr (Real.rpow_pos_of_pos hn_pos _).le
        _ = c₁ * (Real.sqrt (1 / 2) * (n : ℝ) ^ (θ / 4) * (n : ℝ) ^ (θ / 4)) := by ring
    exact hlog_bd.trans (hqtr_bd.trans (mul_le_mul_of_nonneg_left hsqrt_k_lb hc₁_pos.le))
  have h5_mul : 5 * Real.sqrt k * Real.log (n : ℝ) ≤ c₁ * (k : ℝ) := by
    calc 5 * Real.sqrt k * Real.log (n : ℝ)
        = Real.sqrt k * (5 * Real.log (n : ℝ)) := by ring
      _ ≤ Real.sqrt k * (c₁ * Real.sqrt k) := mul_le_mul_of_nonneg_left h5_le (Real.sqrt_nonneg _)
      _ = c₁ * (Real.sqrt k * Real.sqrt k) := by ring
      _ = c₁ * (k : ℝ) := by rw [Real.mul_self_sqrt hk_pos.le]
  have hm_neg : c₁ * (k : ℝ) ≤ (m : ℝ) * (-Real.log q) := by
    exact (le_of_eq (by dsimp [c₁]; ring)).trans
      (mul_le_mul_of_nonneg_right hm_lin (neg_pos.mpr hlogq_neg).le)
  linarith

private lemma gaussian_case2_term_le {θ Cσ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hCσ_pos : 0 < Cσ)
    {n k m l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (hk1 : 1 ≤ k) (hkn : k < n)
    (hnot_le : Real.sqrt k < l) (hdiv_ge20 : 20 ≤ Real.log ((n : ℝ) / k))
    (hlog_div_ge_theta : (1 - θ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / k))
    (hCσ_log : Real.log Cσ ≤ (1 / 20) * Real.log (k : ℝ))
    (hk_60 : 60 / (1 - θ) ≤ (k : ℝ)) (hlogk_pos : 0 < Real.log (k : ℝ))
    (hm_lb : (20 / 3) * (k : ℝ) * Real.log ((n : ℝ) / k) / Real.log (k : ℝ) ≤ m) :
    (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ^ l * (Cσ / Real.sqrt l) ^ m ≤
      (n : ℝ)⁻¹ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hbase_pos : 0 < Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2 := by positivity
  have hC_pos : 0 < Cσ / Real.sqrt l := div_pos hCσ_pos (Real.sqrt_pos.mpr hl_pos)
  have hterm_pos := mul_pos (pow_pos hbase_pos l) (pow_pos hC_pos m)
  rw [← Real.log_le_log_iff hterm_pos (pow_pos (inv_pos.mpr hn_pos) 2),
    Real.log_mul (pow_pos hbase_pos _).ne' (pow_pos hC_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]
  have hsq_lt : (k : ℝ) < (l : ℝ) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hnot_le (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hk_pos.le] at hsq
  have hlog_sqrt_l : (1 / 4 : ℝ) * Real.log (k : ℝ) ≤ Real.log (Real.sqrt l) := by
    have hlog_lt := Real.log_lt_log hk_pos hsq_lt
    have hsqrt_sq : (l : ℝ) = Real.sqrt l ^ 2 := (Real.sq_sqrt hl_pos.le).symm
    have hlog_eq : Real.log ((l : ℝ) ^ 2) = 4 * Real.log (Real.sqrt l) := by
      calc Real.log ((l : ℝ) ^ 2) = Real.log ((Real.sqrt l ^ 2) ^ 2) := by rw [← hsqrt_sq]
        _ = 4 * Real.log (Real.sqrt l) := by rw [Real.log_pow, Real.log_pow]; ring
    linarith
  have hlog_neg_term : Real.log (Cσ / Real.sqrt l) ≤ -(1 / 5) * Real.log (k : ℝ) := by
    rw [Real.log_div hCσ_pos.ne' (Real.sqrt_pos.mpr hl_pos).ne']; linarith
  have hm_neg_term :
      (m : ℝ) * Real.log (Cσ / Real.sqrt l) ≤ -(4 / 3) * ((k : ℝ) * Real.log ((n : ℝ) / k)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_neg_term (Nat.cast_nonneg m)
    have h2 := mul_le_mul_of_nonneg_right hm_lb
      (by positivity : 0 ≤ (1 / 5 : ℝ) * Real.log (k : ℝ))
    have h3 : (20 / 3) * (k : ℝ) * Real.log ((n : ℝ) / k) / Real.log (k : ℝ) *
        ((1 / 5) * Real.log (k : ℝ)) = (4 / 3) * ((k : ℝ) * Real.log ((n : ℝ) / k)) := by
      field_simp [hlogk_pos.ne']; ring
    linarith
  have hl_pos_term : (l : ℝ) * Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ≤
      (11 / 10) * ((k : ℝ) * Real.log ((n : ℝ) / k)) := by
    have hmono := mul_log_exp_sq_mul_div_sq_le (x := (l : ℝ)) hk1 hkn
      (by exact_mod_cast hl1) (by exact_mod_cast hlk)
    have hexp2_n : Real.log (Real.exp 2 * (n : ℝ) / k) = 2 + Real.log ((n : ℝ) / k) := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos 2).ne' (div_pos hn_pos hk_pos).ne',
        Real.log_exp]
    rw [hexp2_n] at hmono
    calc (l : ℝ) * Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2)
        ≤ (k : ℝ) * (2 + Real.log ((n : ℝ) / k)) := hmono
      _ ≤ (k : ℝ) * ((1 / 10 : ℝ) * Real.log ((n : ℝ) / k) + Real.log ((n : ℝ) / k)) :=
          mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
      _ = (11 / 10) * ((k : ℝ) * Real.log ((n : ℝ) / k)) := by ring
  have hdiff_neg : 2 * Real.log (n : ℝ) ≤ (7 / 30 : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / k)) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h1θ_pos := sub_pos.mpr hθ.2
    have hmul := mul_le_mul_of_nonneg_right hk_60 (mul_nonneg h1θ_pos.le (Real.log_nonneg hn1))
    have h60 : 60 / (1 - θ) * ((1 - θ) * Real.log (n : ℝ)) = 60 * Real.log (n : ℝ) := by
      field_simp [h1θ_pos.ne']
    rw [h60] at hmul
    have hprod := mul_le_mul_of_nonneg_left hlog_div_ge_theta hk_pos.le
    linarith [Real.log_nonneg hn1]
  linarith

/-- **Additive Gaussian QGT LSE achievability (`thm:gaussianQGT` item 1, `main.tex:362-369`)**:
for $k_n = \lfloor n^\theta \rfloor$ ($\theta \in (0, 1)$), fixed noise $\sigma > 0$, any test
schedule $m_n \ge 8 k_n \log(n / k_n) / \log(1 + k_n / \sigma^2)$, and any jointly measurable
sequence of LSE decoders, the worst-case recovery error probability vanishes as $n \to \infty$. -/
theorem gaussian_qgt_lse_achievability {θ σ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    {m : ℕ → ℕ}
    (hm : ∀ᶠ n : ℕ in atTop,
      8 * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
        Real.log (1 + (Nat.floor ((n : ℝ) ^ θ) : ℝ) / σ ^ 2)) ≤ (m n : ℝ))
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec_meas : ∀ n, Measurable
      (fun q : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n q.1 q.2))
    (hdec_lse : ∀ n A, IsLSEMinimizer (m n) n (Nat.floor ((n : ℝ) ^ θ)) 1 A (dec n A)) :
    Tendsto (fun n ↦
      ⨆ D ∈ sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)),
        ((bernoulliMatrixMeasure (m n) n).prod (gaussianNoiseMeasure (m n) σ)).real
          {p | dec n p.1 (gaussianObs p.1 p.2 D) ≠ D}) atTop (𝓝 0) := by
  let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ θ)
  let q : ℝ := (1 + Real.exp (-1 / (8 * σ ^ 2))) / 2
  have hq_pos : 0 < q := by positivity
  have hexp_lt1 : Real.exp (-1 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
  let Cσ : ℝ := (Real.exp 1 / (Real.pi * Real.sqrt 2)) * (1 + Real.sqrt (8 * Real.pi * σ ^ 2))
  have hCσ_pos : 0 < Cσ := by positivity
  have hk_atTop := tendsto_natFloor_rpow_atTop hθ.1
  have hlog_k_atTop := Real.tendsto_log_atTop.comp hk_atTop
  have hrp_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hθ.2)).comp tendsto_natCast_atTop_atTop
  have hdiv_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - θ) ≤ (n : ℝ) / k n := by
    filter_upwards [eventually_ge_atTop 1, hk_atTop.eventually_ge_atTop 1] with n hn1 hk1
    have hn_pos : (0 : ℝ) < n := by positivity
    calc (n : ℝ) ^ (1 - θ) = (n : ℝ) / (n : ℝ) ^ θ := by rw [Real.rpow_sub hn_pos, Real.rpow_one]
      _ ≤ (n : ℝ) / k n := div_le_div_of_nonneg_left hn_pos.le (by positivity)
          (Nat.floor_le (by positivity))
  have hdiv_atTop := tendsto_atTop_mono' atTop hdiv_ge hrp_sub
  let c₁ : ℝ := (20 / 3) * ((1 - θ) / θ) * (-Real.log q)
  have hc₁_pos : 0 < c₁ := by
    have h1θ := sub_pos.mpr hθ.2; have hθ_pos := hθ.1; have hneg := neg_pos.mpr hlogq_neg
    positivity
  have hrp_qtr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (θ / 4)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos hθ.1 (by norm_num))).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in atTop,
      ⨆ D ∈ sparseSubsets n (k n),
        ((bernoulliMatrixMeasure (m n) n).prod (gaussianNoiseMeasure (m n) σ)).real
          {p | dec n p.1 (gaussianObs p.1 p.2 D) ≠ D} ≤ (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 2, hk_atTop.eventually_ge_atTop 2,
      hdiv_atTop.eventually_ge_atTop (Real.exp 20),
      eventually_ge_atTop (Nat.ceil (Real.exp 2)),
      hlog_k_atTop.eventually_ge_atTop (5 * Real.log (1 + 1 / σ ^ 2)),
      hlog_k_atTop.eventually_ge_atTop (20 * Real.log Cσ),
      hk_atTop.eventually_ge_atTop (60 / (1 - θ)),
      hrp_qtr.eventually_ge_atTop ((20 / θ) / (c₁ * Real.sqrt (1 / 2))),
      hm] with
      n hn2 hk2 hdiv_exp hn_exp hM_log hCσ_log hk_60 hqtr hm_n
    simp only [Function.comp_apply] at hM_log hCσ_log
    have hn_pos : (0 : ℝ) < n := by positivity
    have hk_ge2 : 2 ≤ k n := by exact_mod_cast hk2
    have hk_ge1 : 1 ≤ k n := by omega
    have hk_pos : (0 : ℝ) < k n := by positivity
    have hdiv_gt1 : 1 < (n : ℝ) / k n := by
      have : 1 < Real.exp 20 := Real.one_lt_exp_iff.mpr (by norm_num); linarith
    have hk_lt : k n < n := by exact_mod_cast (one_lt_div hk_pos).mp hdiv_gt1
    have hlogk_pos : 0 < Real.log (k n : ℝ) := Real.log_pos (by linarith)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hlog_div_ge20 : 20 ≤ Real.log ((n : ℝ) / k n) := by
      calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
        _ ≤ Real.log ((n : ℝ) / k n) := Real.log_le_log (Real.exp_pos 20) hdiv_exp
    have hfl : (k n : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (by positivity)
    have hlog_div_ge_theta : (1 - θ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / k n) := by
      rw [← Real.log_rpow hn_pos (1 - θ)]
      exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _)
        (by rw [Real.rpow_sub hn_pos, Real.rpow_one]
            exact div_le_div_of_nonneg_left hn_pos.le hk_pos hfl)
    have hden_pos : 0 < Real.log (1 + (k n : ℝ) / σ ^ 2) :=
      Real.log_pos (lt_add_of_pos_right 1 (by positivity))
    have hden_ub : Real.log (1 + (k n : ℝ) / σ ^ 2) ≤ (6 / 5) * Real.log (k n : ℝ) := by
      have h1 : 1 + (k n : ℝ) / σ ^ 2 ≤ (1 + 1 / σ ^ 2) * (k n : ℝ) := by
        have hk1_r : (1 : ℝ) ≤ k n := by exact_mod_cast hk_ge1
        have heq : (1 + 1 / σ ^ 2) * (k n : ℝ) = (k n : ℝ) + (k n : ℝ) / σ ^ 2 := by ring
        linarith
      have h2 : Real.log (1 + (k n : ℝ) / σ ^ 2) ≤
          Real.log (1 + 1 / σ ^ 2) + Real.log (k n : ℝ) := by
        rw [← Real.log_mul (by positivity) hk_pos.ne']; exact Real.log_le_log (by positivity) h1
      linarith
    have hm_lb : (20 / 3) * (k n : ℝ) * Real.log ((n : ℝ) / k n) / Real.log (k n : ℝ) ≤
        (m n : ℝ) := by
      have hdiv1 : (k n : ℝ) * Real.log ((n : ℝ) / k n) / ((6 / 5) * Real.log (k n : ℝ)) ≤
          (k n : ℝ) * Real.log ((n : ℝ) / k n) / Real.log (1 + (k n : ℝ) / σ ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hk_pos.le (by linarith)) hden_pos hden_ub
      have hmul := (mul_le_mul_of_nonneg_left hdiv1 (by norm_num : (0 : ℝ) ≤ 8)).trans hm_n
      exact le_trans (le_of_eq (by ring)) hmul
    have hm_lin : (20 / 3) * ((1 - θ) / θ) * (k n : ℝ) ≤ (m n : ℝ) := by
      have hlogk_ub : Real.log (k n : ℝ) ≤ θ * Real.log (n : ℝ) := by
        rw [← Real.log_rpow hn_pos θ]; exact Real.log_le_log hk_pos hfl
      have h1 : (20 / 3) * ((1 - θ) / θ) * (k n : ℝ) =
          (20 / 3) * (k n : ℝ) * ((1 - θ) * Real.log (n : ℝ)) / (θ * Real.log (n : ℝ)) := by
        field_simp [hθ.1.ne', hlogn_pos.ne']
      rw [h1]
      exact le_trans (div_le_div₀ (by have := hθ.2; positivity)
        (mul_le_mul_of_nonneg_left hlog_div_ge_theta (by positivity)) hlogk_pos hlogk_ub) hm_lb
    have hk_half : (1 / 2 : ℝ) * (n : ℝ) ^ θ ≤ k n := by
      have hlt : (n : ℝ) ^ θ - 1 < k n := Nat.sub_one_lt_floor ((n : ℝ) ^ θ)
      have hrp_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ θ := le_trans (by linarith) (by linarith : (k n : ℝ) ≤ _)
      linarith
    have hqtr_bd : (20 / θ) ≤ c₁ * Real.sqrt (1 / 2) * (n : ℝ) ^ (θ / 4) := by
      have hc_pos := mul_pos hc₁_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))
      rwa [div_le_iff₀ hc_pos, mul_comm _ (c₁ * Real.sqrt (1 / 2))] at hqtr
    refine iSup_mem_finset_le _ (by positivity) fun D hD ↦ ?_
    have herr_sum := lse_error_prod_le_sum 1 (gaussianNoiseMeasure (m n) σ)
      gaussianObs (dec n) (hdec_meas n) (hdec_lse n) hD (measurable_gaussianObs D)
    have hfiber := sum_sdiff_card_fiber_le hD (f := fun l ↦
        if l ≤ Nat.floor (Real.sqrt (k n)) then q ^ (m n) else (Cσ / Real.sqrt l) ^ (m n))
      (fun _ ↦ by split_ifs <;> positivity)
      (fun D' hD' ↦ by
        have hD'mem := (Finset.mem_erase.mp hD').2
        have hl1 := card_sdiff_pos_of_mem_erase hD hD'
        have hdisj : Disjoint (D' \ D) (D \ D') :=
          disjoint_sdiff_self_right.mono_left fun _ hx ↦ (Finset.mem_sdiff.mp hx).1
        have hcard2 := (card_sdiff_eq_of_mem_sparseSubsets hD hD'mem).symm
        have hpair := gaussian_pair_integral_le (m := m n) hσ D D'
        split_ifs
        · exact hpair.trans (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (gaussian_row_bound_small hl1 hdisj rfl hcard2 hσ) (m n))
        · exact hpair.trans (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (gaussian_row_bound_large hl1 hdisj rfl hcard2 hσ) (m n)))
    refine herr_sum.trans (hfiber.trans (sum_Icc_sq_inv_le hk_lt.le hn_pos fun l hl ↦ ?_))
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    by_cases hcase : l ≤ Nat.floor (Real.sqrt (k n))
    · simp only [hcase, ↓reduceIte]
      exact gaussian_case1_term_le hθ hq_pos hlogq_neg hl1 hk_ge1 hk_lt
        ((Nat.cast_le.mpr hcase).trans (Nat.floor_le (Real.sqrt_nonneg _)))
        (Nat.ceil_le.mp hn_exp) hk_half hqtr_bd hm_lin
    · simp only [hcase, ↓reduceIte]
      exact gaussian_case2_term_le hθ hCσ_pos hl1 hlk hk_ge1 hk_lt
        (not_le.mp fun hle ↦ hcase (Nat.le_floor hle)) hlog_div_ge20 hlog_div_ge_theta
        (by linarith) hk_60 hlogk_pos hm_lb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_ hbound
  filter_upwards with n
  exact iSup_mem_finset_nonneg _ fun _ _ ↦ measureReal_nonneg

/-- Concrete specialization of `gaussian_qgt_lse_achievability` to the canonical measurable LSE
decoder `lseMinimizer`, establishing non-vacuity of the additive Gaussian achievability bound. -/
theorem gaussian_qgt_lse_achievability_lseMinimizer {θ σ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : 0 < σ) :
    let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ θ)
    let m : ℕ → ℕ := fun n ↦
      Nat.ceil (8 * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
        Real.log (1 + (k n : ℝ) / σ ^ 2)))
    Tendsto (fun n ↦
      ⨆ D ∈ sparseSubsets n (k n),
        ((bernoulliMatrixMeasure (m n) n).prod (gaussianNoiseMeasure (m n) σ)).real
          {p | lseMinimizer (m n) n (k n) 1 p.1 (gaussianObs p.1 p.2 D) ≠ D})
      atTop (𝓝 0) :=
  gaussian_qgt_lse_achievability hθ hσ
    (Eventually.of_forall fun _ ↦ Nat.le_ceil _)
    (fun n ↦ measurable_prod_lseMinimizer _ n _ 1)
    (fun n A ↦ isLSEMinimizer_lseMinimizer (natFloor_rpow_le n hθ) 1 A)

end GaussianLSE

section ZChannelLSE

private lemma zchannel_cond_tail_le {m n k : ℕ} (hk : 1 ≤ k) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) {D : Finset (Fin n)} (hD : D ∈ sparseSubsets n k)
    (D' : Finset (Fin n)) :
    (zChannelNoiseMeasure m n p).real
        {Z | lseObjective (1 - (p : ℝ)) A (zChannelObs A Z D) D' ≤
          lseObjective (1 - (p : ℝ)) A (zChannelObs A Z D) D} ≤
      Real.exp (-zChannelCp (p : ℝ) / (4 * (k : ℝ)) *
        ∑ i : Fin m, ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) ^ 2) := by
  let c : ℝ := 1 - (p : ℝ)
  have hc_pos : 0 < c := sub_pos.mpr hp1
  let b : Fin m → ℝ := fun i ↦ (A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i
  let Y : Fin m × Fin n → Matrix (Fin m) (Fin n) ℝ → ℝ := fun e Z ↦
    (2 * c * b e.1 * A e.1 e.2) * (Z e.1 e.2 - c)
  have hset : {Z : Matrix (Fin m) (Fin n) ℝ |
        lseObjective c A (zChannelObs A Z D) D' ≤
          lseObjective c A (zChannelObs A Z D) D} =
      {Z | c ^ 2 * ∑ i, (b i) ^ 2 ≤ ∑ e ∈ (Finset.univ : Finset (Fin m)) ×ˢ D, Y e Z} := by
    ext Z
    simp only [Set.mem_ofPred_eq, lseObjective_le_iff]
    have hdiff : ∀ i : Fin m, zChannelObs A Z D i - c * (A *ᵥ supportVec D) i =
        ∑ j ∈ D, A i j * (Z i j - c) := fun i ↦ by
      rw [zChannelObs_apply, mulVec_supportVec_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs : 2 * c * ∑ i : Fin m, b i * (zChannelObs A Z D i - c * (A *ᵥ supportVec D) i) =
        ∑ e ∈ (Finset.univ : Finset (Fin m)) ×ˢ D, Y e Z := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiff, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [Y]; ring
    change c ^ 2 * ∑ i, (b i) ^ 2 ≤ _ ↔ _
    rw [hrhs]
  rw [hset]
  have hindep : iIndepFun Y (zChannelNoiseMeasure m n p) := by
    have he : iIndepFun
        (fun (e : Fin m × Fin n) (Z : Matrix (Fin m) (Fin n) ℝ) ↦ Z e.1 e.2)
        (zChannelNoiseMeasure m n p) := by
      rw [zChannelNoiseMeasure_def]
      exact iIndepFun_entries_matrixBernoulliMeasure (unitInterval.symm p)
    exact he.comp (fun e x ↦ (2 * c * b e.1 * A e.1 e.2) * (x - c))
      fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)
  let v₀ : ℝ≥0 := Real.toNNReal (2 * kearnsSaulConst (p : ℝ))
  let v : Fin m × Fin n → ℝ≥0 := fun e ↦ ⟨(2 * c * b e.1 * A e.1 e.2) ^ 2, sq_nonneg _⟩ * v₀
  have h1p0 : 0 < (unitInterval.symm p : ℝ) := by rw [unitInterval.coe_symm_eq]; linarith
  have h1p1 : (unitInterval.symm p : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
  have hks_pos : 0 < kearnsSaulConst (p : ℝ) := kearnsSaulConst_pos ⟨hp0, hp1⟩
  have hbase_sg : ∀ e : Fin m × Fin n,
      HasSubgaussianMGF (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z e.1 e.2 - c) v₀
        (zChannelNoiseMeasure m n p) := fun e ↦ by
    have hlaw : HasLaw (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z e.1 e.2)
        (bernoulliMeasure (1 : ℝ) 0 (unitInterval.symm p)) (zChannelNoiseMeasure m n p) := by
      rw [zChannelNoiseMeasure_def]
      exact hasLaw_entry_matrixBernoulliMeasure (unitInterval.symm p) e.1 e.2
    have hsg0 := hasSubgaussianMGF_sub_bernoulliMeasure h1p0 h1p1
    rw [unitInterval.coe_symm_eq, kearnsSaulConst_one_sub] at hsg0
    convert HasSubgaussianMGF.of_map hlaw.aemeasurable (hlaw.map_eq ▸ hsg0) using 1
    ext Z; simp [c]
  have hsubG : ∀ e ∈ (Finset.univ : Finset (Fin m)) ×ˢ D,
      HasSubgaussianMGF (Y e) (v e) (zChannelNoiseMeasure m n p) := fun e _ ↦
    (hbase_sg e).const_mul (2 * c * b e.1 * A e.1 e.2)
  have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
  let v_bound : ℝ := 8 * c ^ 2 * kearnsSaulConst (p : ℝ) * (k : ℝ) * ∑ i : Fin m, (b i) ^ 2
  have hv_nn : 0 ≤ v_bound := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let v_upper : ℝ≥0 := Real.toNNReal v_bound
  have hv_coe : (v_upper : ℝ) = v_bound := Real.coe_toNNReal _ hv_nn
  have hv_le : ((∑ e ∈ (Finset.univ : Finset (Fin m)) ×ˢ D, v e : ℝ≥0) : ℝ) ≤ (v_upper : ℝ) := by
    rw [hv_coe]
    have hA_sq : ∀ i j, (A i j) ^ 2 ≤ 1 := fun i j ↦ by
      rcases (isBinaryMatrix_iff A).mp hA i j with h | h <;> simp [h]
    have hv_term : ∀ e : Fin m × Fin n, (v e : ℝ) =
        8 * c ^ 2 * kearnsSaulConst (p : ℝ) * (b e.1) ^ 2 * (A e.1 e.2) ^ 2 := fun e ↦ by
      change (2 * c * b e.1 * A e.1 e.2) ^ 2 * (v₀ : ℝ) = _
      dsimp [v₀]; rw [max_eq_left (by positivity)]; ring
    push_cast; simp_rw [hv_term]
    rw [Finset.sum_product]
    calc ∑ i : Fin m, ∑ j ∈ D,
          8 * c ^ 2 * kearnsSaulConst (p : ℝ) * (b i) ^ 2 * (A i j) ^ 2
        ≤ ∑ i : Fin m, 8 * c ^ 2 * kearnsSaulConst (p : ℝ) * (k : ℝ) * (b i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc ∑ j ∈ D, 8 * c ^ 2 * kearnsSaulConst (p : ℝ) * (b i) ^ 2 * (A i j) ^ 2
              ≤ ∑ _j ∈ D, 8 * c ^ 2 * kearnsSaulConst (p : ℝ) * (b i) ^ 2 * 1 :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hA_sq i j) (by positivity)
            _ = 8 * c ^ 2 * kearnsSaulConst (p : ℝ) * (k : ℝ) * (b i) ^ 2 := by
                rw [Finset.sum_const, mem_sparseSubsets_iff.mp hD, nsmul_eq_mul]; ring
      _ = v_bound := by dsimp [v_bound]; rw [← Finset.mul_sum]
  have hsum_upper : HasSubgaussianMGF
      (fun Z ↦ ∑ e ∈ (Finset.univ : Finset (Fin m)) ×ˢ D, Y e Z)
      v_upper (zChannelNoiseMeasure m n p) :=
    { integrable_exp_mul := hsum_sg.integrable_exp_mul
      mgf_le := fun t ↦ (hsum_sg.mgf_le t).trans (Real.exp_le_exp.mpr (by
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t; gcongr)) }
  have hε : 0 ≤ c ^ 2 * ∑ i : Fin m, (b i) ^ 2 :=
    mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htail := hsum_upper.measure_ge_le hε
  change (zChannelNoiseMeasure m n p).real
      {Z | c ^ 2 * ∑ i, (b i) ^ 2 ≤ ∑ e ∈ (Finset.univ : Finset (Fin m)) ×ˢ D, Y e Z} ≤ _
    at htail
  refine htail.trans_eq ?_
  change Real.exp (-(c ^ 2 * ∑ i, (b i) ^ 2) ^ 2 / (2 * (v_upper : ℝ))) =
    Real.exp (-zChannelCp (p : ℝ) / (4 * (k : ℝ)) * ∑ i, (b i) ^ 2)
  rw [hv_coe]
  by_cases hS0 : ∑ i : Fin m, (b i) ^ 2 = 0
  · dsimp [v_bound]; rw [hS0]; norm_num
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsub_ne : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hc_eq : c = 1 - (p : ℝ) := rfl
    rw [zChannelCp_def]; congr 1; dsimp [v_bound]; rw [hc_eq]
    field_simp [hsub_ne, hks_pos.ne', hk_pos.ne', hS0]; ring

private lemma row_diff_moments {n l : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (h1 : S₁.card = l) (h2 : S₂.card = l) :
    ∫ r : Fin n → ℝ, ((∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j) ^ 2
        ∂rowBernoulliMeasure n halfUnitInterval = (l : ℝ) / 2 ∧
      ∫ r : Fin n → ℝ, ((∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j) ^ 4
        ∂rowBernoulliMeasure n halfUnitInterval ≤ 3 * (l : ℝ) ^ 2 / 4 := by
  let μ := rowBernoulliMeasure n halfUnitInterval
  let w : Fin n → ℝ := fun j ↦ if j ∈ S₁ then 1 else if j ∈ S₂ then -1 else 0
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun j r ↦ w j * (r j - 1 / 2)
  have hd_eq : ∀ r : Fin n → ℝ, (∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j = ∑ j ∈ S₁ ∪ S₂, Y j r := by
    intro r; rw [Finset.sum_union hdisj]
    have ht1 : ∀ j ∈ S₁, Y j r = r j - 1 / 2 := fun j hj ↦ by simp [Y, w, hj]
    have ht2 : ∀ j ∈ S₂, Y j r = -(r j - 1 / 2) := fun j hj ↦ by
      have hj1 : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj
      simp [Y, w, hj1, hj]
    have hs1 : ∑ j ∈ S₁, Y j r = (∑ j ∈ S₁, r j) - (l : ℝ) / 2 := by
      rw [Finset.sum_congr rfl ht1, Finset.sum_sub_distrib, Finset.sum_const, h1, nsmul_eq_mul]
      ring
    have hs2 : ∑ j ∈ S₂, Y j r = (l : ℝ) / 2 - ∑ j ∈ S₂, r j := by
      rw [Finset.sum_congr rfl ht2, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, h2, nsmul_eq_mul]
      ring
    rw [hs1, hs2]; ring
  have hY_meas : ∀ j : Fin n, Measurable (Y j) := fun j ↦
    measurable_const.mul ((measurable_pi_apply j).sub measurable_const)
  have hindep : iIndepFun Y μ := by
    have hpi : iIndepFun (fun (j : Fin n) (r : Fin n → ℝ) ↦ r j) μ := by
      rw [show μ = Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 halfUnitInterval from
        rowBernoulliMeasure_def n halfUnitInterval]
      exact iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hpi.comp (fun j x ↦ w j * (x - 1 / 2))
      fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)
  have hint_phi : ∀ (j : Fin n) (φ : ℝ → ℝ), Measurable φ →
      ∫ r, φ (r j) ∂μ = 1 / 2 * φ 1 + 1 / 2 * φ 0 := fun j φ hφ ↦ by
    have hlaw : HasLaw (fun r : Fin n → ℝ ↦ r j)
        (bernoulliMeasure (1 : ℝ) 0 halfUnitInterval) μ := by
      rw [show μ = Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 halfUnitInterval from
        rowBernoulliMeasure_def n halfUnitInterval]
      exact (measurePreserving_eval
        (fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 halfUnitInterval) j).hasLaw
    rw [← integral_map (measurable_pi_apply j).aemeasurable hφ.aestronglyMeasurable,
      hlaw.map_eq, integral_bernoulliMeasure]
    rw [coe_halfUnitInterval, smul_eq_mul, smul_eq_mul]; ring
  have hY_mean : ∀ j, ∫ r, Y j r ∂μ = 0 := fun j ↦ by
    have h := hint_phi j (fun x ↦ w j * (x - 1 / 2))
      (measurable_const.mul (measurable_id.sub measurable_const))
    dsimp [Y] at h ⊢; linarith
  have hY_sq : ∀ j, ∫ r, (Y j r) ^ 2 ∂μ = (w j) ^ 2 / 4 := fun j ↦ by
    have h := hint_phi j (fun x ↦ (w j * (x - 1 / 2)) ^ 2)
      ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const 2)
    dsimp [Y] at h ⊢; linarith
  have hY_pow4 : ∀ j, ∫ r, (Y j r) ^ 4 ∂μ = (w j) ^ 4 / 16 := fun j ↦ by
    have h := hint_phi j (fun x ↦ (w j * (x - 1 / 2)) ^ 4)
      ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const 4)
    dsimp [Y] at h ⊢; linarith
  have hw_sq_le : ∀ j, (w j) ^ 2 ≤ 1 := fun j ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_pow4_le : ∀ j, (w j) ^ 4 ≤ 1 := fun j ↦ by dsimp [w]; split_ifs <;> norm_num
  let Z : Finset (Fin n) → (Fin n → ℝ) → ℝ := fun T r ↦ ∑ j ∈ T, Y j r
  have hint_mu : ∀ φ : (Fin n → ℝ) → ℝ, Integrable φ μ :=
    integrable_rowBernoulliMeasure n halfUnitInterval
  have hZ_ind : ∀ T : Finset (Fin n),
      ∫ r, Z T r ∂μ = 0 ∧
      ∫ r, (Z T r) ^ 2 ∂μ = (∑ j ∈ T, (w j) ^ 2) / 4 ∧
      ∫ r, (Z T r) ^ 4 ∂μ ≤ (T.card : ℝ) ^ 2 * (3 / 16) := by
    intro T; induction T using Finset.induction_on with
    | empty => simp [Z]
    | @insert j T hj ih =>
      have hZT_meas : Measurable (Z T) := Finset.measurable_sum T fun i _ ↦ hY_meas i
      have hind_jT : Y j ⟂ᵢ[μ] Z T := by
        convert (hindep.indepFun_finsetSum_of_notMem hY_meas hj).symm
        ext r; simp [Z]
      have hcross : ∀ (f g : ℝ → ℝ), Measurable f → Measurable g →
          ∫ r, f (Y j r) * g (Z T r) ∂μ = (∫ r, f (Y j r) ∂μ) * ∫ r, g (Z T r) ∂μ :=
        fun f g hf hg ↦ (hind_jT.comp hf hg).integral_fun_mul_eq_mul_integral
          (hf.comp (hY_meas j)).aestronglyMeasurable (hg.comp hZT_meas).aestronglyMeasurable
      have hZ_eq : ∀ r, Z (insert j T) r = Y j r + Z T r := fun r ↦ Finset.sum_insert hj
      have hmean_ins : ∫ r, Z (insert j T) r ∂μ = 0 := by
        simp_rw [hZ_eq]; rw [integral_add (hint_mu _) (hint_mu _), hY_mean j, ih.1, add_zero]
      have hsq_exp : ∀ r, (Z (insert j T) r) ^ 2 =
          (Y j r) ^ 2 + 2 * (Y j r * Z T r) + (Z T r) ^ 2 := fun r ↦ by rw [hZ_eq r]; ring
      have hsq_ins : ∫ r, (Z (insert j T) r) ^ 2 ∂μ = (∑ i ∈ insert j T, (w i) ^ 2) / 4 := by
        simp_rw [hsq_exp]
        have hc11 := hcross id id measurable_id measurable_id
        simp only [id_eq] at hc11
        rw [integral_add (hint_mu _) (hint_mu _), integral_add (hint_mu _) (hint_mu _),
          integral_const_mul, hc11, hY_mean j, ih.1, mul_zero, hY_sq j, ih.2.1,
          Finset.sum_insert hj]
        ring
      have hpow4_exp : ∀ r, (Z (insert j T) r) ^ 4 =
          ((Y j r) ^ 4 + 4 * ((Y j r) ^ 3 * Z T r)) +
            ((6 * ((Y j r) ^ 2 * (Z T r) ^ 2) + 4 * (Y j r * (Z T r) ^ 3)) + (Z T r) ^ 4) :=
        fun r ↦ by rw [hZ_eq r]; ring
      have hpow4_ins : ∫ r, (Z (insert j T) r) ^ 4 ∂μ ≤
          ((insert j T).card : ℝ) ^ 2 * (3 / 16) := by
        have ha4 : ∫ r, (Z (insert j T) r) ^ 4 ∂μ =
            (∫ r, (Y j r) ^ 4 ∂μ) + 4 * (∫ r, (Y j r) ^ 3 * Z T r ∂μ) +
              6 * (∫ r, (Y j r) ^ 2 * (Z T r) ^ 2 ∂μ) +
              4 * (∫ r, Y j r * (Z T r) ^ 3 ∂μ) + (∫ r, (Z T r) ^ 4 ∂μ) := by
          simp_rw [hpow4_exp]
          rw [integral_add (hint_mu _) (hint_mu _), integral_add (hint_mu _) (hint_mu _),
            integral_add (hint_mu _) (hint_mu _), integral_add (hint_mu _) (hint_mu _),
            integral_const_mul, integral_const_mul, integral_const_mul]
          ring
        have hc31 := hcross (· ^ 3) id (measurable_id.pow_const 3) measurable_id
        have hc22 :=
          hcross (· ^ 2) (· ^ 2) (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hc13 := hcross id (· ^ 3) measurable_id (measurable_id.pow_const 3)
        simp only [id_eq] at hc31 hc22 hc13
        rw [ih.1, mul_zero] at hc31; rw [hY_mean j, zero_mul] at hc13
        rw [hY_sq j, ih.2.1] at hc22
        have hw_sum_le : ∑ i ∈ T, (w i) ^ 2 ≤ (T.card : ℝ) := by
          calc ∑ i ∈ T, (w i) ^ 2 ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw_sq_le i
            _ = T.card := by simp
        have hcross_bd : 6 * ((w j) ^ 2 / 4 * ((∑ i ∈ T, (w i) ^ 2) / 4)) ≤
            6 * ((1 / 4) * ((T.card : ℝ) / 4)) := by
          have h1 : (w j) ^ 2 / 4 ≤ 1 / 4 := by linarith [hw_sq_le j]
          have h2 : (∑ i ∈ T, (w i) ^ 2) / 4 ≤ (T.card : ℝ) / 4 := by linarith
          have hnn1 : 0 ≤ (w j) ^ 2 / 4 := by positivity
          have hnn2 : 0 ≤ (∑ i ∈ T, (w i) ^ 2) / 4 :=
            div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
          nlinarith
        have h4_bd : (w j) ^ 4 / 16 ≤ 1 / 16 := by linarith [hw_pow4_le j]
        rw [Finset.card_insert_of_notMem hj]; push_cast
        have hub : ∫ r, (Z (insert j T) r) ^ 4 ∂μ ≤
            (1 / 16 : ℝ) + 6 * ((1 / 4) * ((T.card : ℝ) / 4)) + (T.card : ℝ) ^ 2 * (3 / 16) := by
          rw [ha4, hc31, hc13, hc22, hY_pow4 j]
          linarith [ih.2.2]
        nlinarith
      exact ⟨hmean_ins, hsq_ins, hpow4_ins⟩
  have hT := hZ_ind (S₁ ∪ S₂)
  have hcard_u : (S₁ ∪ S₂).card = 2 * l := by
    rw [Finset.card_union_of_disjoint hdisj, h1, h2]; ring
  have hw_u : ∑ j ∈ S₁ ∪ S₂, (w j) ^ 2 = 2 * (l : ℝ) := by
    have hw1 : ∀ j ∈ S₁, (w j) ^ 2 = 1 := fun j hj ↦ by simp [w, hj]
    have hw2 : ∀ j ∈ S₂, (w j) ^ 2 = 1 := fun j hj ↦ by
      have hj1 : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj
      simp [w, hj1, hj]
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl hw1, Finset.sum_congr rfl hw2,
      Finset.sum_const, Finset.sum_const, h1, h2, nsmul_eq_mul]
    ring
  have h2_eq := hT.2.1; have h4_le := hT.2.2
  rw [hw_u] at h2_eq; rw [hcard_u] at h4_le; push_cast at h4_le
  simp_rw [hd_eq]; exact ⟨h2_eq.trans (by ring), h4_le.trans (by linarith)⟩

private lemma zchannel_row_prob_ge {n l : ℕ} (hl : 1 ≤ l) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (h1 : S₁.card = l) (h2 : S₂.card = l) :
    (1 / 12 : ℝ) ≤ (rowBernoulliMeasure n halfUnitInterval).real
      {r : Fin n → ℝ | (l : ℝ) / 4 ≤ ((∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j) ^ 2} := by
  let μ := rowBernoulliMeasure n halfUnitInterval
  let d : (Fin n → ℝ) → ℝ := fun r ↦ (∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j
  have hd_meas : Measurable d :=
    (Finset.measurable_sum S₁ fun j _ ↦ measurable_pi_apply j).sub
      (Finset.measurable_sum S₂ fun j _ ↦ measurable_pi_apply j)
  have hd_sq_lp : MemLp (fun r ↦ (d r) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hd_meas.pow_const 2).aestronglyMeasurable).mpr
      (integrable_rowBernoulliMeasure n halfUnitInterval _)
  have hmom := row_diff_moments hdisj h1 h2
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hpz := paley_zygmund_ge hd_sq_lp (ae_of_all _ fun r ↦ sq_nonneg (d r))
    (by dsimp [d]; rw [hmom.1]; positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hmean : (1 / 2 : ℝ) * ∫ r, (d r) ^ 2 ∂μ = (l : ℝ) / 4 := by
    dsimp [d]; rw [hmom.1]; ring
  have h4_eq : ∫ r, ((d r) ^ 2) ^ 2 ∂μ = ∫ r, (d r) ^ 4 ∂μ := by congr 1; ext r; ring
  have h4_pos : 0 < ∫ r, ((d r) ^ 2) ^ 2 ∂μ :=
    integral_sq_pos_of_integral_pos hd_sq_lp (by dsimp [d]; rw [hmom.1]; positivity)
  have hlhs : (1 / 12 : ℝ) ≤
      (1 - 1 / 2 : ℝ) ^ 2 * (∫ r, (d r) ^ 2 ∂μ) ^ 2 / ∫ r, ((d r) ^ 2) ^ 2 ∂μ := by
    rw [hmom.1, h4_eq]
    calc (1 / 12 : ℝ) = (1 - 1 / 2 : ℝ) ^ 2 * ((l : ℝ) / 2) ^ 2 / (3 * (l : ℝ) ^ 2 / 4) := by
          field_simp [hl_pos.ne']; ring
      _ ≤ (1 - 1 / 2 : ℝ) ^ 2 * ((l : ℝ) / 2) ^ 2 / ∫ r, (d r) ^ 4 ∂μ :=
          div_le_div_of_nonneg_left (by positivity) (h4_eq ▸ h4_pos) hmom.2
  rw [hmean] at hpz; exact hlhs.trans hpz

private lemma zchannel_row_bound {n k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂) (h1 : S₁.card = l) (h2 : S₂.card = l) :
    ∫ r : Fin n → ℝ,
        Real.exp (-zChannelCp (p : ℝ) / (4 * (k : ℝ)) *
          ((∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j) ^ 2)
        ∂rowBernoulliMeasure n halfUnitInterval ≤
      Real.exp (-(zChannelCp (p : ℝ) / (12 * (16 + zChannelCp (p : ℝ)))) * (l : ℝ) / k) := by
  let μ := rowBernoulliMeasure n halfUnitInterval
  let d : (Fin n → ℝ) → ℝ := fun r ↦ (∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j
  let α : ℝ := zChannelCp (p : ℝ) / (4 * (k : ℝ))
  have hcp_pos : 0 < zChannelCp (p : ℝ) := zChannelCp_pos ⟨hp0, hp1⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hl.trans hlk)
  have hα_pos : 0 < α := by positivity
  let E : Set (Fin n → ℝ) := {r | (l : ℝ) / 4 ≤ (d r) ^ 2}
  have hd_meas : Measurable d :=
    (Finset.measurable_sum S₁ fun j _ ↦ measurable_pi_apply j).sub
      (Finset.measurable_sum S₂ fun j _ ↦ measurable_pi_apply j)
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hd_meas.pow_const 2)
  let c₀ : ℝ := 1 - Real.exp (-α * ((l : ℝ) / 4))
  have hc₀_nn : 0 ≤ c₀ := by
    have : Real.exp (-α * ((l : ℝ) / 4)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; nlinarith [hα_pos])
    linarith
  have hpt : ∀ r : Fin n → ℝ,
      Real.exp (-α * (d r) ^ 2) ≤ 1 - c₀ * E.indicator (fun _ ↦ (1 : ℝ)) r := by
    intro r; by_cases hr : r ∈ E
    · have hle : -α * (d r) ^ 2 ≤ -α * ((l : ℝ) / 4) := by
        have hmem : (l : ℝ) / 4 ≤ (d r) ^ 2 := hr; nlinarith [hα_pos]
      simp only [Set.indicator_of_mem hr, mul_one, c₀]
      linarith [Real.exp_le_exp.mpr hle]
    · simp only [Set.indicator_of_notMem hr, mul_zero, sub_zero]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) (sq_nonneg _))
  have hint_mono : ∫ r, Real.exp (-α * (d r) ^ 2) ∂μ ≤
      ∫ r, 1 - c₀ * E.indicator (fun _ ↦ (1 : ℝ)) r ∂μ :=
    integral_mono (integrable_rowBernoulliMeasure n halfUnitInterval _)
      ((integrable_const (1 : ℝ)).sub
        (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul c₀))
      hpt
  have hint_rhs : ∫ r, 1 - c₀ * E.indicator (fun _ ↦ (1 : ℝ)) r ∂μ = 1 - c₀ * μ.real E := by
    rw [integral_sub (integrable_const 1) (((integrable_const 1).indicator hE_meas).const_mul c₀),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hind : ∫ a, E.indicator (fun _ ↦ (1 : ℝ)) a ∂μ = μ.real E := by
      simpa only [Pi.one_def] using integral_indicator_one hE_meas
    rw [hind]
  have hprob : (1 / 12 : ℝ) ≤ μ.real E := zchannel_row_prob_ge hl hdisj h1 h2
  have hstep1 : ∫ r, Real.exp (-α * (d r) ^ 2) ∂μ ≤ 1 - c₀ / 12 := by
    have hmul := mul_le_mul_of_nonneg_left hprob hc₀_nn
    linarith
  let x : ℝ := α * ((l : ℝ) / 4)
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hx_le : x ≤ zChannelCp (p : ℝ) / 16 := by
    have hlk_r : (l : ℝ) ≤ k := by exact_mod_cast hlk
    calc x = (zChannelCp (p : ℝ) / 16) * ((l : ℝ) / (k : ℝ)) := by dsimp [x, α]; ring
      _ ≤ (zChannelCp (p : ℝ) / 16) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hk_pos).mpr hlk_r) (by positivity)
      _ = zChannelCp (p : ℝ) / 16 := mul_one _
  have hden_ne : (16 + zChannelCp (p : ℝ)) ≠ 0 := by positivity
  have hc₀_lb : (zChannelCp (p : ℝ) / (16 + zChannelCp (p : ℝ))) * ((l : ℝ) / k) ≤ c₀ := by
    have hexp_inv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
    have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [(by positivity : 0 < 1 + x).ne']; ring
    have hc₀_eq : c₀ = 1 - Real.exp (-x) := by dsimp [c₀, x]; rw [neg_mul]
    have h1x_lb : x / (1 + x) ≤ c₀ := by rw [hc₀_eq]; linarith
    have hx_eq : x = (zChannelCp (p : ℝ) / 16) * ((l : ℝ) / k) := by dsimp [x, α]; ring
    calc (zChannelCp (p : ℝ) / (16 + zChannelCp (p : ℝ))) * ((l : ℝ) / k)
        = x / ((16 + zChannelCp (p : ℝ)) / 16) := by
            rw [hx_eq]; field_simp [hden_ne, hk_pos.ne']
      _ ≤ x / (1 + x) := div_le_div_of_nonneg_left hx_nn (by positivity) (by linarith)
      _ ≤ c₀ := h1x_lb
  have harith : 1 - c₀ / 12 ≤
      1 - (zChannelCp (p : ℝ) / (12 * (16 + zChannelCp (p : ℝ)))) * ((l : ℝ) / k) := by
    have h1 : 1 - c₀ / 12 ≤
        1 - ((zChannelCp (p : ℝ) / (16 + zChannelCp (p : ℝ))) * ((l : ℝ) / k)) / 12 := by
      linarith [hc₀_lb]
    exact h1.trans_eq (by field_simp [hden_ne, hk_pos.ne'])
  have hfinal := (hstep1.trans harith).trans
    (one_sub_le_exp_neg ((zChannelCp (p : ℝ) / (12 * (16 + zChannelCp (p : ℝ)))) * ((l : ℝ) / k)))
  simpa [μ, d, α, neg_div] using hfinal.trans_eq (congrArg Real.exp (by ring))

private lemma zchannel_pair_integral_le {m n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {D D' : Finset (Fin n)} (hD : D ∈ sparseSubsets n k) (hD' : D' ∈ sparseSubsets n k)
    (hcard : (D' \ D).card = l) :
    ∫ A, (zChannelNoiseMeasure m n p).real
          {Z | lseObjective (1 - (p : ℝ)) A (zChannelObs A Z D) D' ≤
            lseObjective (1 - (p : ℝ)) A (zChannelObs A Z D) D}
        ∂bernoulliMatrixMeasure m n ≤
      (Real.exp (-(zChannelCp (p : ℝ) / (12 * (16 + zChannelCp (p : ℝ)))) *
        (l : ℝ) / k)) ^ m := by
  let g : (Fin n → ℝ) → ℝ := fun r ↦
    Real.exp (-zChannelCp (p : ℝ) / (4 * (k : ℝ)) *
      ((∑ j ∈ D' \ D, r j) - ∑ j ∈ D \ D', r j) ^ 2)
  have hcp_pos : 0 < zChannelCp (p : ℝ) := zChannelCp_pos ⟨hp0, hp1⟩
  have hg_meas : Measurable g := Real.measurable_exp.comp (measurable_const.mul
    (((Finset.measurable_sum (D' \ D) fun j _ ↦ measurable_pi_apply j).sub
      (Finset.measurable_sum (D \ D') fun j _ ↦ measurable_pi_apply j)).pow_const 2))
  have hint_lhs := integrable_pair_tail (1 - (p : ℝ)) (zChannelNoiseMeasure m n p) zChannelObs
    D D' (measurable_zChannelObs D)
  have hint_rhs := integrable_prod_row_le_one (m := m) g hg_meas fun r ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcp_pos.le) (by positivity))
      (sq_nonneg _))⟩
  have hae_bin : ∀ᵐ A ∂bernoulliMatrixMeasure m n, IsBinaryMatrix A := by
    rw [bernoulliMatrixMeasure_def]
    exact ae_isBinaryMatrix_matrixBernoulliMeasure halfUnitInterval
  have hpt : ∀ᵐ A ∂bernoulliMatrixMeasure m n,
      (zChannelNoiseMeasure m n p).real
          {Z | lseObjective (1 - (p : ℝ)) A (zChannelObs A Z D) D' ≤
            lseObjective (1 - (p : ℝ)) A (zChannelObs A Z D) D} ≤
        ∏ i : Fin m, g (A i) := by
    filter_upwards [hae_bin] with A hA
    refine (zchannel_cond_tail_le hk hp0 hp1 hA hD D').trans_eq ?_
    have hsum_eq : ∑ i : Fin m, ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) ^ 2 =
        ∑ i : Fin m, ((∑ j ∈ D' \ D, A i j) - ∑ j ∈ D \ D', A i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_supportVec_sub_apply]
    rw [hsum_eq, Finset.mul_sum, Real.exp_sum]
  have hmono := (integral_mono_ae hint_lhs hint_rhs hpt).trans_eq
    (integral_prod_rows_bernoulliMatrixMeasure g hg_meas)
  have hdisj : Disjoint (D' \ D) (D \ D') :=
    disjoint_sdiff_self_right.mono_left fun _ hx ↦ (Finset.mem_sdiff.mp hx).1
  have hcard2 : (D \ D').card = l := by
    rw [← card_sdiff_eq_of_mem_sparseSubsets hD hD', hcard]
  exact hmono.trans (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (zchannel_row_bound hl hlk hp0 hp1 hdisj hcard hcard2) m)

private lemma zchannel_term_le {cp : ℝ} (hcp : 0 < cp)
    {n k m l : ℕ} (hl1 : 1 ≤ l) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn_exp : Real.exp 2 ≤ n)
    (hm_lin : (5 / cp) * (k : ℝ) * Real.log (n : ℝ) ≤ m) :
    (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ^ l *
        (Real.exp (-cp * (l : ℝ) / k)) ^ m ≤ (n : ℝ)⁻¹ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 2) hn_exp
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hbase_pos : 0 < Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2 := by positivity
  have hexp_pos : 0 < Real.exp (-cp * (l : ℝ) / k) := Real.exp_pos _
  have hterm_pos := mul_pos (pow_pos hbase_pos l) (pow_pos hexp_pos m)
  rw [← Real.log_le_log_iff hterm_pos (pow_pos (inv_pos.mpr hn_pos) 2),
    Real.log_mul (pow_pos hbase_pos _).ne' (pow_pos hexp_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp, Real.log_inv]
  have hlog_exp_n : 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hn_exp
  have hkn_real : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hlog_base : Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) ≤
      2 + 2 * Real.log (n : ℝ) := by
    have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hl1)
    have hle_num : Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2 ≤ Real.exp 2 * (n : ℝ) ^ 2 := by
      calc Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2
          ≤ Real.exp 2 * (k : ℝ) * (n : ℝ) := div_le_self (by positivity) hl_ge1
        _ ≤ Real.exp 2 * (n : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkn_real (Real.exp_pos 2).le)
              hn_pos.le
        _ = Real.exp 2 * (n : ℝ) ^ 2 := by ring
    calc Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2)
        ≤ Real.log (Real.exp 2 * (n : ℝ) ^ 2) := Real.log_le_log hbase_pos hle_num
      _ = 2 + 2 * Real.log (n : ℝ) := by
          rw [Real.log_mul (Real.exp_pos 2).ne' (pow_ne_zero 2 hn_pos.ne'),
            Real.log_exp, Real.log_pow]; ring
  have hm_neg : 5 * (l : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) * (cp * (l : ℝ) / k) := by
    have h1 := mul_le_mul_of_nonneg_right hm_lin (by positivity : 0 ≤ cp * (l : ℝ) / k)
    have h2 : (5 / cp * (k : ℝ) * Real.log (n : ℝ)) * (cp * (l : ℝ) / k) =
        5 * (l : ℝ) * Real.log (n : ℝ) := by field_simp [hcp.ne', hk_pos.ne']
    linarith
  have h1 : (l : ℝ) * Real.log (Real.exp 2 * (k : ℝ) * (n : ℝ) / (l : ℝ) ^ 2) +
      (m : ℝ) * (-cp * (l : ℝ) / k) ≤ (l : ℝ) * (2 - 3 * Real.log (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_base hl_pos.le
    have heq : (m : ℝ) * (-cp * (l : ℝ) / k) = -((m : ℝ) * (cp * (l : ℝ) / k)) := by ring
    linarith
  have hl_ge1_r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have h2 : (l : ℝ) * (2 - 3 * Real.log (n : ℝ)) ≤ -2 * Real.log (n : ℝ) := by
    have ha : (l : ℝ) * (2 - 3 * Real.log (n : ℝ)) ≤ (l : ℝ) * (-2 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hl_pos.le
    exact ha.trans ((mul_le_mul_of_nonpos_right hl_ge1_r (by linarith)).trans_eq (one_mul _))
  linarith

/-- **Noisy Z-channel QGT LSE achievability (`thm:ZchannelQGT` item 1, `main.tex:386-395`)**:
for false-negative probability $p \in (0, 1)$, sublinear sparsity $1 \le k_n \le n^\theta$
($\theta \in (0, 1)$), any test-count schedule $m_n \ge C k_n \log(n / k_n) / \log(1 + 2 C_p)$,
and any jointly measurable sequence of LSE decoders, the worst-case recovery error probability
vanishes as $n \to \infty$. -/
theorem zchannel_qgt_lse_achievability {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ (n : ℝ) ^ θ) :
    ∃ C > 0, ∀ {m : ℕ → ℕ},
      (∀ᶠ n : ℕ in atTop,
        C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) / Real.log (1 + 2 * zChannelCp (p : ℝ))) ≤
          (m n : ℝ)) →
      ∀ {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)},
        (∀ n, Measurable
          (fun q : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n q.1 q.2)) →
        (∀ᶠ n : ℕ in atTop, ∀ A,
          IsLSEMinimizer (m n) n (k n) (1 - (p : ℝ)) A (dec n A)) →
        Tendsto (fun n ↦
          ⨆ D ∈ sparseSubsets n (k n),
            ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p)).real
              {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D}) atTop (𝓝 0) := by
  let cp : ℝ := zChannelCp (p : ℝ) / (12 * (16 + zChannelCp (p : ℝ)))
  have hcp_pos_0 : 0 < zChannelCp (p : ℝ) := zChannelCp_pos ⟨hp0, hp1⟩
  have hcp_pos : 0 < cp := by dsimp [cp]; positivity
  have hden_pos : 0 < Real.log (1 + 2 * zChannelCp (p : ℝ)) := Real.log_pos (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  let C : ℝ := 5 * Real.log (1 + 2 * zChannelCp (p : ℝ)) / ((1 - θ) * cp)
  refine ⟨C, by dsimp [C]; positivity, fun {m} hm {dec} hdec_meas hdec_lse ↦ ?_⟩
  have hrp_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop h1θ_pos).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in atTop,
      ⨆ D ∈ sparseSubsets n (k n),
        ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p)).real
          {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D} ≤ (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 2)),
      hrp_sub.eventually_gt_atTop 1, hk, hm, hdec_lse] with
      n hn_exp hrp_gt1 ⟨hk1, hkrp⟩ hm_n hlse_n
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 2) (Nat.ceil_le.mp hn_exp)
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hnrp_lt : (n : ℝ) ^ θ < n := by
      have hmul : (n : ℝ) ^ θ * (n : ℝ) ^ (1 - θ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; simp
      have hpos_r : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hn_pos θ
      nlinarith
    have hk_le_n : k n ≤ n := by exact_mod_cast (hkrp.trans hnrp_lt.le)
    have hdiv_ge : (n : ℝ) ^ (1 - θ) ≤ (n : ℝ) / k n := by
      calc (n : ℝ) ^ (1 - θ)
          = (n : ℝ) / (n : ℝ) ^ θ := by rw [Real.rpow_sub hn_pos, Real.rpow_one]
        _ ≤ (n : ℝ) / k n := div_le_div_of_nonneg_left hn_pos.le hk_pos hkrp
    have hlog_div : (1 - θ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / k n) := by
      rw [← Real.log_rpow hn_pos (1 - θ)]
      exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hdiv_ge
    have hm_lin : (5 / cp) * (k n : ℝ) * Real.log (n : ℝ) ≤ (m n : ℝ) := by
      have h1 : (5 / cp) * (k n : ℝ) * Real.log (n : ℝ) =
          C * ((k n : ℝ) * ((1 - θ) * Real.log (n : ℝ)) /
            Real.log (1 + 2 * zChannelCp (p : ℝ))) := by
        dsimp [C]; field_simp [hden_pos.ne', h1θ_pos.ne', hcp_pos.ne']
      have h2 : C * ((k n : ℝ) * ((1 - θ) * Real.log (n : ℝ)) /
            Real.log (1 + 2 * zChannelCp (p : ℝ))) ≤
          C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
            Real.log (1 + 2 * zChannelCp (p : ℝ))) := by gcongr
      exact (h1.symm ▸ h2).trans hm_n
    refine iSup_mem_finset_le _ (by positivity) fun D hD ↦ ?_
    have herr_sum := lse_error_prod_le_sum (1 - (p : ℝ)) (zChannelNoiseMeasure (m n) n p)
      zChannelObs (dec n) (hdec_meas n) hlse_n hD (measurable_zChannelObs D)
    have hfiber := sum_sdiff_card_fiber_le hD
      (f := fun l ↦ (Real.exp (-cp * (l : ℝ) / k n)) ^ (m n))
      (fun _ ↦ pow_nonneg (Real.exp_pos _).le _)
      (fun D' hD' ↦ by
        have hD'mem := (Finset.mem_erase.mp hD').2
        have hlk : (D' \ D).card ≤ k n :=
          (Finset.card_le_card Finset.sdiff_subset).trans_eq (mem_sparseSubsets_iff.mp hD'mem)
        exact zchannel_pair_integral_le hk1 (card_sdiff_pos_of_mem_erase hD hD')
          hlk hp0 hp1 hD hD'mem rfl)
    refine herr_sum.trans (hfiber.trans (sum_Icc_sq_inv_le hk_le_n hn_pos fun l hl ↦ ?_))
    exact zchannel_term_le hcp_pos (Finset.mem_Icc.mp hl).1 hk1 hk_le_n
      (Nat.ceil_le.mp hn_exp) hm_lin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_ hbound
  filter_upwards with n
  exact iSup_mem_finset_nonneg _ fun _ _ ↦ measureReal_nonneg

/-- Specialization of `zchannel_qgt_lse_achievability` to `k n = Nat.floor ((n : ℝ) ^ θ)`. -/
theorem zchannel_qgt_lse_achievability_rpow {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ {m : ℕ → ℕ},
      (∀ᶠ n : ℕ in atTop,
        C * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
          Real.log (1 + 2 * zChannelCp (p : ℝ))) ≤ (m n : ℝ)) →
      ∀ {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)},
        (∀ n, Measurable
          (fun q : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n q.1 q.2)) →
        (∀ n A, IsLSEMinimizer (m n) n (Nat.floor ((n : ℝ) ^ θ)) (1 - (p : ℝ)) A (dec n A)) →
        Tendsto (fun n ↦
          ⨆ D ∈ sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)),
            ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p)).real
              {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D}) atTop (𝓝 0) := by
  have hk_ev : ∀ᶠ n : ℕ in atTop,
      1 ≤ Nat.floor ((n : ℝ) ^ θ) ∧ (Nat.floor ((n : ℝ) ^ θ) : ℝ) ≤ (n : ℝ) ^ θ := by
    filter_upwards [(tendsto_natFloor_rpow_atTop hθ.1).eventually_ge_atTop 1] with n hn
    exact ⟨by exact_mod_cast hn, Nat.floor_le (by positivity)⟩
  obtain ⟨C, hC, hach⟩ := zchannel_qgt_lse_achievability hp0 hp1 hθ hk_ev
  exact ⟨C, hC, fun {m} hm {dec} hdec_meas hdec_lse ↦
    hach hm hdec_meas (Eventually.of_forall hdec_lse)⟩

/-- Concrete specialization of `zchannel_qgt_lse_achievability_rpow` to the canonical measurable
LSE decoder `lseMinimizer`, establishing non-vacuity of the Z-channel achievability bound. -/
theorem zchannel_qgt_lse_achievability_lseMinimizer {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0,
      let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ θ)
      let m : ℕ → ℕ := fun n ↦
        Nat.ceil (C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log (1 + 2 * zChannelCp (p : ℝ))))
      Tendsto (fun n ↦
        ⨆ D ∈ sparseSubsets n (k n),
          ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p)).real
            {q | lseMinimizer (m n) n (k n) (1 - (p : ℝ)) q.1 (zChannelObs q.1 q.2 D) ≠ D})
        atTop (𝓝 0) := by
  obtain ⟨C, hC, hach⟩ := zchannel_qgt_lse_achievability_rpow hp0 hp1 hθ
  exact ⟨C, hC, hach (Eventually.of_forall fun _ ↦ Nat.le_ceil _)
    (fun n ↦ measurable_prod_lseMinimizer _ n _ (1 - (p : ℝ)))
    (fun n A ↦ isLSEMinimizer_lseMinimizer (natFloor_rpow_le n hθ) (1 - (p : ℝ)) A)⟩

end ZChannelLSE

end Papers.arxiv_2601_11797
