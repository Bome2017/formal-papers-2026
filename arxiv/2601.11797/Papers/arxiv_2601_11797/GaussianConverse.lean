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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2601_11797.Appendix
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Additive Gaussian QGT Converse and Bernoulli Design Inverse Moment (`arXiv:2601.11797v2`)

This module formalizes the information-theoretic converse bounds for additive Gaussian noisy QGT
and the Bernoulli design inverse-moment verification from `arXiv:2601.11797v2`, together with
shared uniform sparse-subset infrastructure used by `ZChannelConverse`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_11797.gaussian_qgt_converse_nonasymp`,
  `Papers.arxiv_2601_11797.gaussian_qgt_converse_of_tendsto`,
  `Papers.arxiv_2601_11797.gaussian_qgt_converse`,
  `Papers.arxiv_2601_11797.gaussian_qgt_table1_factor_two_discrepancy`,
  `Papers.arxiv_2601_11797.gaussian_qgt_table1_one_plus_delta_impossible`: non-asymptotic Fano–KL
  converse, asymptotic lower bound $m = \Omega(k \log(n/k) / \log(1 + k/\sigma^2))$, and
  refutation of the `(1 + o(1))` prefactor in Table 1 (`thm:gaussianQGT` item 2, §4.2.2).
* `Papers.arxiv_2601_11797.bernoulli_design_inv_max_bound`,
  `Papers.arxiv_2601_11797.bernoulliMatrixMeasure_inv_max_bound`,
  `Papers.arxiv_2601_11797.bernoulliMatrixMeasure_joint_inv_max_bound`: exact $\le 5/k$
  inverse-moment verification for i.i.d. $\mathrm{Ber}(1/2)$ designs (`thm:ZchannelQGT` item 2).

## Source correspondence

* Section 3 & Section 4.2.2 (`thm:gaussianQGT` item 2, `main.tex:370-371`, `684-752`):
  `gaussian_qgt_converse_nonasymp`, `gaussian_qgt_converse_of_tendsto`, `gaussian_qgt_converse`.
* Table 1 & Section 4.2.1 (`main.tex:150, 629, 639, 681` vs `749`):
  `gaussian_qgt_table1_factor_two_discrepancy`, `gaussian_qgt_table1_one_plus_delta_impossible`.
* Section 3 & Section 4.3.2 (`thm:ZchannelQGT` item 2, `main.tex:400`, `990-995`):
  `bernoulli_design_inv_max_bound`, `bernoulliMatrixMeasure_inv_max_bound`,
  `bernoulliMatrixMeasure_joint_inv_max_bound`.
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real InformationTheory Filter
open scoped ENNReal NNReal Matrix Topology

section GaussianConverse

/-- Subtype of `k`-sparse subsets of `Fin n`. -/
abbrev SparseSub (n k : ℕ) := {D : Finset (Fin n) // D ∈ sparseSubsets n k}

/-- Cardinality of `SparseSub n k` equals `n.choose k`. -/
lemma card_sparseSub (n k : ℕ) : Fintype.card (SparseSub n k) = n.choose k := by
  rw [Fintype.card_coe, card_sparseSubsets]

/-- `SparseSub n k` is nonempty whenever `k ≤ n`. -/
lemma nonempty_sparseSub {n k : ℕ} (hk : k ≤ n) : Nonempty (SparseSub n k) :=
  let ⟨D, hD⟩ := sparseSubsets_nonempty_iff.mpr hk; ⟨⟨D, hD⟩⟩

/-- Uniform probability measure on `SparseSub n k`. -/
noncomputable def unifSparseSub (n k : ℕ) : Measure (SparseSub n k) := uniformOn Set.univ

/-- `unifSparseSub n k` is a probability measure whenever `k ≤ n`. -/
lemma isProb_unifSparseSub {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (unifSparseSub n k) := by
  have _ := nonempty_sparseSub hk; dsimp [unifSparseSub]; infer_instance

/-- Pushforward of a probability measure along an a.e.-measurable map is a probability measure. -/
lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

/-- Any function out of a finite measurable space with measurable singletons is measurable. -/
lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Pushing `unifSparseSub n k` forward by `Subtype.val` yields `uniformOn (sparseSubsets n k)`. -/
lemma map_val_unifSparseSub (n k : ℕ) :
    (unifSparseSub n k).map Subtype.val =
      uniformOn (sparseSubsets n k : Set (Finset (Fin n))) := by
  let emb : SparseSub n k ↪ Finset (Fin n) := Function.Embedding.subtype _
  have hmap := Function.Embedding.map_uniformOn_finset emb Finset.univ
  have himg : (Finset.univ : Finset (SparseSub n k)).map emb = sparseSubsets n k := by
    ext D; simp [emb]
  simp only [Finset.coe_univ, himg] at hmap; simpa [unifSparseSub, emb] using hmap

/-- Expectation over `uniformOn (sparseSubsets n k)` as a finite sum over `SparseSub n k`. -/
lemma integral_unifSparseSub {n k : ℕ} (hk : k ≤ n) (f : Finset (Fin n) → ℝ) :
    ∫ D : Finset (Fin n), f D ∂(uniformOn (sparseSubsets n k : Set (Finset (Fin n)))) =
      ∑ D : SparseSub n k, (unifSparseSub n k).real {D} * f D.1 := by
  have _ := isProb_unifSparseSub hk
  have him := integral_map (μ := unifSparseSub n k) (measurable_of_finite Subtype.val).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable (f := f))
  rw [map_val_unifSparseSub] at him
  rw [him, integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]

/-- The Shannon entropy of the first projection of `(unifSparseSub n k).prod μ` is
`Real.log (n.choose k)`. -/
lemma shannonEntropyRVReal_fst_unifSparseSub {n k : ℕ} {β : Type*} [MeasurableSpace β]
    (hk : k ≤ n) (μ : Measure β) [IsProbabilityMeasure μ] :
    shannonEntropyRVReal (Prod.fst : SparseSub n k × β → SparseSub n k)
      ((unifSparseSub n k).prod μ) = Real.log (n.choose k : ℝ) := by
  have _ := isProb_unifSparseSub hk
  rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff _).2 fun x ↦ by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    dsimp [unifSparseSub]; rw [uniformOn_univ, Measure.count_singleton, one_div], card_sparseSub]

/-- Measurability of the recovery-error event `{dec A (obs A N D) ≠ D}`. -/
lemma measurableSet_obs_ne {m n : ℕ} {N : Type*} [MeasurableSpace N]
    (obs : Matrix (Fin m) (Fin n) ℝ → N → Finset (Fin n) → Fin m → ℝ)
    (hobs : ∀ S, Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × N ↦ obs q.1 q.2 S))
    {dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → Finset (Fin n)}
    (hdec : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ dec p.1 p.2)) :
    MeasurableSet {p : Finset (Fin n) × (Matrix (Fin m) (Fin n) ℝ × N) |
      dec p.2.1 (obs p.2.1 p.2.2 p.1) ≠ p.1} := by
  have hm1 : Measurable (fun p : Finset (Fin n) × (Matrix (Fin m) (Fin n) ℝ × N) ↦
      (p.2.1, obs p.2.1 p.2.2 p.1)) :=
    (measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun i ↦ by
      rw [show (fun p : Finset (Fin n) × (Matrix (Fin m) (Fin n) ℝ × N) ↦
          obs p.2.1 p.2.2 p.1 i) = fun p ↦ ∑ S : Finset (Fin n),
          if p.1 = S then obs p.2.1 p.2.2 S i else 0 by funext p; simp]
      exact Finset.measurable_sum Finset.univ fun S _ ↦ Measurable.ite
        (measurable_fst (measurableSet_singleton S))
        ((measurable_pi_apply i).comp ((hobs S).comp measurable_snd)) measurable_const)
  exact (measurable_fst.prodMk (hdec.comp hm1))
    (MeasurableSet.of_discrete (s := {z : Finset (Fin n) × Finset (Fin n) | z.2 ≠ z.1}))

private noncomputable def rowSupp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Finset (Fin n) := @Finset.filter (Fin n) (fun j ↦ A i j = 1) (Classical.decPred _) Finset.univ

private lemma mulVec_supportVec_eq_card_inter {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (D : Finset (Fin n)) (i : Fin m) :
    (A *ᵥ supportVec D) i = ((D ∩ rowSupp A i).card : ℝ) := by
  classical
  rw [mulVec_supportVec_apply, ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (isBinaryMatrix_iff A).mp hA i j with h | h <;> simp [h]

/-- Under `unifSparseSub n k`, the overlap cardinality `(D.1 ∩ T).card` follows the cast
hypergeometric law with parameters `(n, T.card, k)`. -/
lemma card_inter_unifSparseSub_hasLaw {n k : ℕ} (T : Finset (Fin n)) :
    HasLaw (fun D : SparseSub n k ↦ ((D.1 ∩ T).card : ℝ))
      ((TauCeti.Probability.hypergeometricMeasure n T.card k).map (Nat.cast : ℕ → ℝ))
      (unifSparseSub n k) := by
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  rw [show (fun D : SparseSub n k ↦ ((D.1 ∩ T).card : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun D : Finset (Fin n) ↦ (D ∩ T).card) ∘ Subtype.val from rfl,
    ← Measure.map_map Measurable.of_discrete (measurable_of_finite _),
    ← Measure.map_map Measurable.of_discrete (measurable_of_finite _), map_val_unifSparseSub,
    sparseSubsets_def]
  exact congrArg (Measure.map (Nat.cast : ℕ → ℝ)) (by simpa [Finset.card_univ, Fintype.card_fin]
    using Finset.map_card_inter_uniformOn_powersetCard Finset.univ T k)

private lemma rowInnerProd_hasLaw_hypergeometric {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (i : Fin m) :
    HasLaw (fun D : SparseSub n k ↦ (A *ᵥ supportVec D.1) i)
      ((TauCeti.Probability.hypergeometricMeasure n (rowSupp A i).card k).map (Nat.cast : ℕ → ℝ))
      (unifSparseSub n k) := by
  rw [show (fun D : SparseSub n k ↦ (A *ᵥ supportVec D.1) i) =
      fun D ↦ ((D.1 ∩ rowSupp A i).card : ℝ) from
    funext fun D ↦ mulVec_supportVec_eq_card_inter hA D.1 i]
  exact card_inter_unifSparseSub_hasLaw (rowSupp A i)

private lemma variance_rowInnerProd_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (hk : 1 ≤ k) (hkn : k < n) (i : Fin m) :
    Var[fun D : SparseSub n k ↦ (A *ᵥ supportVec D.1) i; unifSparseSub n k] ≤ (k : ℝ) / 4 := by
  have hw : (rowSupp A i).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (rowSupp A i)
  rw [(rowInnerProd_hasLaw_hypergeometric (k := k) hA i).variance_eq,
    TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hw hkn.le]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hq : (((rowSupp A i).card : ℝ) / n) * (1 - ((rowSupp A i).card : ℝ) / n) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (((rowSupp A i).card : ℝ) / n - 1 / 2)]
  rw [mul_assoc (k : ℝ)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity))
    ((div_le_one hn1).mpr (sub_le_sub_left (Nat.one_le_cast.mpr hk) _))
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn.le)) hn1.le)
    (by positivity)).trans_eq (by ring)

private lemma gaussian_compProd_eq_map {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    let μ_D := unifSparseSub n k
    let κ : Kernel (SparseSub n k) (Fin m → ℝ) := Kernel.mk (fun D ↦ Measure.pi fun i : Fin m ↦
      gaussianReal ((A *ᵥ supportVec D.1) i) (Real.toNNReal (σ ^ 2))) (measurable_of_finite _)
    (μ_D.prod (gaussianNoiseMeasure m σ)).map
        (fun p : SparseSub n k × (Fin m → ℝ) ↦ (p.1, gaussianObs A p.2 p.1.1)) = μ_D ⊗ₘ κ := by
  intro μ_D κ; have _ : IsMarkovKernel κ := ⟨fun D ↦ by dsimp [κ]; infer_instance⟩
  have hf : Measurable (fun p : SparseSub n k × (Fin m → ℝ) ↦ (p.1, gaussianObs A p.2 p.1.1)) :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ by
      simp only [gaussianObs_apply]
      exact ((measurable_of_finite (fun D : SparseSub n k ↦ ∑ j ∈ D.1, A i j)).comp
        measurable_fst).add ((measurable_pi_apply i).comp measurable_snd))
  ext E hE; rw [Measure.map_apply hf hE, Measure.prod_apply (hf hE), Measure.compProd_apply hE]
  refine lintegral_congr fun D ↦ ?_
  have hfib : (gaussianNoiseMeasure m σ).map (fun N ↦ gaussianObs A N D.1) = κ D := by
    rw [show (fun N : Fin m → ℝ ↦ gaussianObs A N D.1) = fun N i ↦ ((A *ᵥ supportVec D.1) i) +
      N i from funext fun _ ↦ funext fun _ ↦ by rw [gaussianObs_def, Pi.add_apply],
      gaussianNoiseMeasure_def, Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    dsimp [κ]; congr 1; funext i; rw [gaussianReal_map_const_add, zero_add]
  rw [← hfib, Measure.map_apply (Measurable.of_eval fun i ↦ by
    simp only [gaussianObs_apply]; exact measurable_const.add (measurable_pi_apply i))
    (measurable_prodMk_left hE)]; rfl

private lemma mutualInfoRV_gaussian_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (hk : 1 ≤ k) (hkn : k < n) {σ : ℝ} (hσ : 0 < σ) :
    let P := (unifSparseSub n k).prod (gaussianNoiseMeasure m σ)
    mutualInfoRV (Prod.fst : SparseSub n k × (Fin m → ℝ) → SparseSub n k)
      (fun p ↦ gaussianObs A p.2 p.1.1) P ≠ ∞ ∧
    (mutualInfoRV (Prod.fst : SparseSub n k × (Fin m → ℝ) → SparseSub n k)
      (fun p ↦ gaussianObs A p.2 p.1.1) P).toReal ≤
      (m : ℝ) / 2 * Real.log (1 + (k : ℝ) / (4 * σ ^ 2)) := by
  intro P; have _ := isProb_unifSparseSub hkn.le
  let μ_D := unifSparseSub n k; let vσ := Real.toNNReal (σ ^ 2)
  let κ : Kernel (SparseSub n k) (Fin m → ℝ) := Kernel.mk (fun D ↦ Measure.pi fun i : Fin m ↦
    gaussianReal ((A *ᵥ supportVec D.1) i) vσ) (measurable_of_finite _)
  have _ : IsMarkovKernel κ := ⟨fun D ↦ by dsimp [κ]; infer_instance⟩
  let mV : Fin m → ℝ := fun i ↦ ∫ D : SparseSub n k, (A *ᵥ supportVec D.1) i ∂μ_D
  let varV : Fin m → ℝ := fun i ↦ Var[fun D : SparseSub n k ↦ (A *ᵥ supportVec D.1) i; μ_D]
  let vV : Fin m → ℝ≥0 := fun i ↦ Real.toNNReal (varV i + σ ^ 2)
  let ν : Measure (Fin m → ℝ) := Measure.pi fun i : Fin m ↦ gaussianReal (mV i) (vV i)
  have _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hvσ : vσ ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hvpos : ∀ i : Fin m, 0 < varV i + σ ^ 2 := fun i ↦ by
    linarith [variance_nonneg (fun D : SparseSub n k ↦ (A *ᵥ supportVec D.1) i) μ_D,
      sq_pos_of_pos hσ]
  have hvne : ∀ i : Fin m, vV i ≠ 0 := fun i ↦ (Real.toNNReal_pos.mpr (hvpos i)).ne'
  have hmi_eq : mutualInfoRV Prod.fst (fun p ↦ gaussianObs A p.2 p.1.1) P =
      channelMutualInfo μ_D κ := by
    rw [mutualInfoRV_def, channelMutualInfo_def]; congr 1; exact gaussian_compProd_eq_map A σ
  have hlin_eq :
      ∫⁻ D, klDiv (κ D) ν ∂μ_D = ENNReal.ofReal (∫ D, (klDiv (κ D) ν).toReal ∂μ_D) := by
    rw [show (fun D ↦ klDiv (κ D) ν) = fun D ↦ ENNReal.ofReal (klDiv (κ D) ν).toReal from
      funext fun D ↦ (ENNReal.ofReal_toReal (klDiv_pi_gaussianReal_ne_top _ mV (fun _ ↦ hvσ)
        hvne)).symm]
    exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).symm
  have hle_enn : mutualInfoRV Prod.fst (fun p ↦ gaussianObs A p.2 p.1.1) P ≤
      ENNReal.ofReal (∫ D, (klDiv (κ D) ν).toReal ∂μ_D) :=
    hmi_eq ▸ hlin_eq ▸ channelMutualInfo_le_lintegral_klDiv μ_D κ ν
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_enn, ?_⟩
  have hmi_le :=
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) hle_enn
  have hint_f : ∫ D, (klDiv (κ D) ν).toReal ∂μ_D =
      ∑ i : Fin m, 2⁻¹ * Real.log (1 + varV i / σ ^ 2) := by
    rw [show (fun D : SparseSub n k ↦ (klDiv (κ D) ν).toReal) = fun D ↦ 2⁻¹ * ∑ i : Fin m,
        (Real.log ((vV i : ℝ) / (vσ : ℝ)) + ((vσ : ℝ) + ((A *ᵥ supportVec D.1) i - mV i) ^ 2) /
          (vV i : ℝ) - 1) from
      funext fun D ↦ toReal_klDiv_pi_gaussianReal _ mV (fun _ ↦ hvσ) hvne,
      integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : ∫ D : SparseSub n k, ((A *ᵥ supportVec D.1) i - mV i) ^ 2 ∂μ_D = varV i := by
      simpa [varV, mV, centralMoment, Pi.pow_apply] using
        centralMoment_two_eq_variance (measurable_of_finite _).aemeasurable
    rw [integral_sub Integrable.of_finite (integrable_const _),
      integral_add (integrable_const _) Integrable.of_finite, integral_div,
      integral_add (integrable_const _) Integrable.of_finite]
    simp only [vσ, vV, integral_const, probReal_univ, smul_eq_mul, one_mul, hsq,
      Real.coe_toNNReal _ (sq_nonneg σ), Real.coe_toNNReal _ (hvpos i).le]
    rw [show (varV i + σ ^ 2) / σ ^ 2 = 1 + varV i / σ ^ 2 by
        field_simp [(sq_pos_of_pos hσ).ne']; ring,
      show (σ ^ 2 + varV i) / (varV i + σ ^ 2) = 1 by field_simp [(hvpos i).ne']; ring]; ring
  calc (mutualInfoRV Prod.fst (fun p ↦ gaussianObs A p.2 p.1.1) P).toReal
      ≤ ∫ D, (klDiv (κ D) ν).toReal ∂μ_D := hmi_le
    _ = ∑ i : Fin m, 2⁻¹ * Real.log (1 + varV i / σ ^ 2) := hint_f
    _ ≤ ∑ _i : Fin m, 2⁻¹ * Real.log (1 + (k : ℝ) / (4 * σ ^ 2)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Real.log_le_log (by
          have := variance_nonneg (fun D : SparseSub n k ↦ (A *ᵥ supportVec D.1) i) μ_D
          positivity) (by
          rw [show (k : ℝ) / (4 * σ ^ 2) = ((k : ℝ) / 4) / σ ^ 2 by ring]
          gcongr; exact variance_rowInnerProd_le hA hk hkn i)) (by norm_num)
    _ = (m : ℝ) / 2 * Real.log (1 + (k : ℝ) / (4 * σ ^ 2)) := by simp; ring

private lemma gaussian_converse_fixed_matrix {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (hk : 1 ≤ k) (hkn : k < n) {σ : ℝ} (hσ : 0 < σ)
    {dec : (Fin m → ℝ) → Finset (Fin n)} (hdec : Measurable dec) :
    let μ_D := unifSparseSub n k
    Real.log (n.choose k : ℝ) - (m : ℝ) / 2 * Real.log (1 + (k : ℝ) / (4 * σ ^ 2)) ≤
      Real.log 2 + (μ_D.prod (gaussianNoiseMeasure m σ)).real
        {p | dec (gaussianObs A p.2 p.1.1) ≠ p.1.1} * Real.log ((n.choose k : ℝ) - 1) := by
  intro μ_D; have _ := isProb_unifSparseSub hkn.le; have _ := nonempty_sparseSub hkn.le
  let P := μ_D.prod (gaussianNoiseMeasure m σ)
  let Y : SparseSub n k × (Fin m → ℝ) → (Fin m → ℝ) := fun p ↦ gaussianObs A p.2 p.1.1
  let D₀ := Classical.arbitrary (SparseSub n k)
  let gHat : (Fin m → ℝ) → SparseSub n k :=
    fun y ↦ if h : dec y ∈ sparseSubsets n k then ⟨dec y, h⟩ else D₀
  have hgHat : Measurable gHat := (measurable_of_finite fun S : Finset (Fin n) ↦
    if h : S ∈ sparseSubsets n k then (⟨S, h⟩ : SparseSub n k) else D₀).comp hdec
  have hY : Measurable Y := Measurable.of_eval fun i ↦ by
    simp only [Y, gaussianObs_apply]
    exact ((measurable_of_finite (fun D : SparseSub n k ↦ ∑ j ∈ D.1, A i j)).comp
      measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
  have hcard2 : 2 ≤ Fintype.card (SparseSub n k) := by
    rw [card_sparseSub, ← card_sparseSubsets]; exact two_le_card_sparseSubsets hk hkn
  have hH := shannonEntropyRVReal_fst_unifSparseSub hkn.le (gaussianNoiseMeasure m σ)
  have hMI := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (U := Prod.fst) (V := gHat ∘ Y)
    (P := P) measurable_fst.aemeasurable (hgHat.comp hY).aemeasurable
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error hcard2 (U := Prod.fst) (V := gHat ∘ Y)
    (P := P) measurable_fst.aemeasurable (hgHat.comp hY).aemeasurable (gHat := id) measurable_id
  rw [card_sparseSub] at hfano; dsimp only [Function.comp_apply, id_eq] at hfano
  obtain ⟨hne_top, hmi_le⟩ := mutualInfoRV_gaussian_le (m := m) (n := n) (k := k) hA hk hkn hσ
  have hdpi : (mutualInfoRV Prod.fst (gHat ∘ Y) P).toReal ≤
      (m : ℝ) / 2 * Real.log (1 + (k : ℝ) / (4 * σ ^ 2)) :=
    (ENNReal.toReal_mono hne_top (mutualInfoRV_comp_le (X := Prod.fst) (Y := Y) (P := P)
      (f := id) (g := gHat) measurable_fst.aemeasurable hY.aemeasurable
      measurable_id hgHat)).trans hmi_le
  have herr_le : P.real {p | gHat (Y p) ≠ p.1} ≤ P.real {p | dec (Y p) ≠ p.1.1} :=
    measureReal_mono fun p hp heq ↦ hp <| by
      dsimp only [Set.mem_ofPred_eq, gHat] at *; rw [heq, dite_eq_left p.1.2]
  have hlog_nn : 0 ≤ Real.log ((n.choose k : ℝ) - 1) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ n.choose k := by exact_mod_cast (card_sparseSub n k ▸ hcard2)
    linarith)
  linarith only [hH, hMI, hfano, hdpi, mul_le_mul_of_nonneg_right herr_le hlog_nn]

private lemma prod_map_perm_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ_D : Measure β) (μ_A : Measure α) (μ_N : Measure γ)
    [IsProbabilityMeasure μ_D] [IsProbabilityMeasure μ_A] [IsProbabilityMeasure μ_N]
    (f : β → δ) (hf : Measurable f) :
    (μ_A.prod (μ_D.prod μ_N)).map (fun q ↦ (f q.2.1, (q.1, q.2.2))) =
      (μ_D.map f).prod (μ_A.prod μ_N) := by
  have _ := isProb_map (μ := μ_D) hf.aemeasurable
  have hg : Measurable (fun q : α × (β × γ) ↦ (f q.2.1, (q.1, q.2.2))) :=
    (hf.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hg (hs.prod ht), Measure.prod_apply (hg (hs.prod ht))]
  have hinner : ∀ a : α, (μ_D.prod μ_N)
      (Prod.mk a ⁻¹' ((fun q : α × (β × γ) ↦ (f q.2.1, (q.1, q.2.2))) ⁻¹' (s ×ˢ t))) =
      (μ_D.map f) s * μ_N (Prod.mk a ⁻¹' t) := fun a ↦ by
    rw [Measure.prod_apply (measurable_prodMk_left (hg (hs.prod ht)))]
    have hfib : ∀ b : β, μ_N (Prod.mk b ⁻¹' (Prod.mk a ⁻¹'
        ((fun q : α × (β × γ) ↦ (f q.2.1, (q.1, q.2.2))) ⁻¹' (s ×ˢ t)))) =
        (f ⁻¹' s).indicator (fun _ ↦ μ_N (Prod.mk a ⁻¹' t)) b := fun b ↦ by
      by_cases hb : f b ∈ s
      · simp only [Set.mem_preimage, hb, Set.indicator_of_mem]; congr 1; ext c; simp [hb]
      · simp only [Set.mem_preimage, hb, not_false_eq_true, Set.indicator_of_notMem]
        rw [show Prod.mk b ⁻¹' (Prod.mk a ⁻¹'
            ((fun q : α × (β × γ) ↦ (f q.2.1, (q.1, q.2.2))) ⁻¹' (s ×ˢ t))) = ∅ by
          ext c; simp [hb], measure_empty]
    simp_rw [hfib, lintegral_indicator (hf hs), lintegral_const, Measure.restrict_apply_univ,
      Measure.map_apply hf hs, mul_comm]
  simp_rw [hinner, lintegral_const_mul _ (measurable_measure_prodMk_left ht),
    ← Measure.prod_apply ht]

/-- **Non-asymptotic additive Gaussian QGT converse**:
for any $1 \le k < n$, noise level $\sigma > 0$, random binary matrix distribution $\mu_A$, and
measurable decoder, the recovery error probability under a uniform $k$-sparse support prior
satisfies Fano's mutual-information lower bound
$\log \binom{n}{k} - \frac{m}{2}\log(1 + \frac{k}{4\sigma^2})
\le \log 2 + P_e \log(\binom{n}{k}-1)$. -/
theorem gaussian_qgt_converse_nonasymp {m n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {σ : ℝ}
    (hσ : 0 < σ) {μ_A : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsProbabilityMeasure μ_A]
    (hA : ∀ᵐ A ∂μ_A, IsBinaryMatrix A)
    {dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → Finset (Fin n)}
    (hdec : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ dec p.1 p.2)) :
    let μ_D : Measure (Finset (Fin n)) := uniformOn (sparseSubsets n k : Set (Finset (Fin n)))
    let err : ℝ := (μ_D.prod (μ_A.prod (gaussianNoiseMeasure m σ))).real
      {p | dec p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1}
    Real.log (n.choose k : ℝ) - (m : ℝ) / 2 * Real.log (1 + (k : ℝ) / (4 * σ ^ 2)) ≤
      Real.log 2 + err * Real.log ((n.choose k : ℝ) - 1) := by
  intro μ_D err; have _ := isProb_unifSparseSub hkn.le
  let ν := (unifSparseSub n k).prod (gaussianNoiseMeasure m σ)
  let E : Set (Matrix (Fin m) (Fin n) ℝ × (SparseSub n k × (Fin m → ℝ))) :=
    {q | dec q.1 (gaussianObs q.1 q.2.2 q.2.1.1) ≠ q.2.1.1}
  have hm : Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × (SparseSub n k × (Fin m → ℝ)) ↦
      (q.2.1.1, (q.1, q.2.2))) :=
    ((measurable_of_finite Subtype.val).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hE : MeasurableSet E :=
    hm (measurableSet_obs_ne (fun A N S ↦ gaussianObs A N S) measurable_gaussianObs hdec)
  have hperm := prod_map_perm_eq (unifSparseSub n k) μ_A (gaussianNoiseMeasure m σ) Subtype.val
    (measurable_of_finite _)
  rw [map_val_unifSparseSub] at hperm
  have herr_eq : err = (μ_A.prod ν).real E := by
    dsimp only [err, μ_D, ν]
    rw [← hperm, Measure.real, Measure.real, Measure.map_apply hm
      (measurableSet_obs_ne (fun A N S ↦ gaussianObs A N S) measurable_gaussianObs hdec)]; rfl
  let f : Matrix (Fin m) (Fin n) ℝ → ℝ := fun A ↦ ν.real (Prod.mk A ⁻¹' E)
  have hf_int : Integrable f μ_A := Integrable.of_bound
    ((measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable) 1
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hf_eq : ∫ A, f A ∂μ_A = (μ_A.prod ν).real E := by
    have hof := ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun _ ↦ measureReal_nonneg)
    rw [show ∫⁻ A, ENNReal.ofReal (f A) ∂μ_A = (μ_A.prod ν) E by
      rw [Measure.prod_apply hE]
      exact lintegral_congr fun A ↦ ENNReal.ofReal_toReal (measure_ne_top ν _)] at hof
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
      congrArg ENNReal.toReal hof]; rfl
  have hmono := integral_mono_ae
    (f := fun _ : Matrix (Fin m) (Fin n) ℝ ↦
      Real.log (n.choose k : ℝ) - (m : ℝ) / 2 * Real.log (1 + (k : ℝ) / (4 * σ ^ 2)))
    (g := fun A : Matrix (Fin m) (Fin n) ℝ ↦ Real.log 2 + f A * Real.log ((n.choose k : ℝ) - 1))
    (integrable_const _) ((integrable_const _).add (hf_int.mul_const _))
    (by filter_upwards [hA] with A hAb
        exact gaussian_converse_fixed_matrix hAb hk hkn hσ
          (hdec.comp ((measurable_const (a := A)).prodMk measurable_id)))
  rwa [integral_const, probReal_univ, one_smul, integral_add (integrable_const _)
    (hf_int.mul_const _), integral_const, probReal_univ, one_smul, integral_mul_const,
    hf_eq, ← herr_eq] at hmono

/-- Elementary Fano rearrangement when `err ≤ 1 / 4` and `4 log 2 ≤ k log(n / k)`. -/
lemma fano_err_quarter_le {n k : ℕ} {err rhs : ℝ} (hk1 : 1 ≤ k) (hkn : k < n)
    (herr_nn : 0 ≤ err) (herr_n : err ≤ 1 / 4)
    (hbig : 4 * Real.log 2 ≤ (k : ℝ) * Real.log ((n : ℝ) / k))
    (hfa : Real.log (n.choose k : ℝ) - rhs ≤
      Real.log 2 + err * Real.log ((n.choose k : ℝ) - 1)) :
    (1 / 2 : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / k)) ≤ rhs := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans (hk1.trans_lt hkn))
  have hpow := Real.div_pow_le_choose hk1 hkn.le
  have hchoose_lb : (k : ℝ) * Real.log ((n : ℝ) / k) ≤ Real.log (n.choose k : ℝ) := by
    rwa [← Real.log_le_log_iff (pow_pos (div_pos hn_pos hk_pos) _)
      (lt_of_lt_of_le (pow_pos (div_pos hn_pos hk_pos) _) hpow), Real.log_pow] at hpow
  have hchoose_ge2 : (2 : ℝ) ≤ n.choose k := by
    exact_mod_cast (by rw [← card_sparseSubsets]; exact two_le_card_sparseSubsets hk1 hkn)
  have hmul : err * Real.log ((n.choose k : ℝ) - 1) ≤ (1 / 4 : ℝ) * Real.log (n.choose k : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) herr_nn).trans
      (mul_le_mul_of_nonneg_right herr_n (Real.log_pos (by linarith)).le)
  linarith [mul_le_mul_of_nonneg_left hchoose_lb (by norm_num : (0 : ℝ) ≤ 3 / 4)]

/-- Asymptotic properties of `k n = ⌊n ^ θ⌋` for `θ ∈ (0, 1)`. -/
lemma pow_floor_asymptotics {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ θ)
    (∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ (1 / 2 : ℝ) * n) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) * Real.log ((n : ℝ) / k n)) atTop atTop := by
  intro k
  have hrpow := (tendsto_rpow_atTop hθ.1).comp tendsto_natCast_atTop_atTop
  have hsub := (tendsto_rpow_atTop (sub_pos.mpr hθ.2)).comp tendsto_natCast_atTop_atTop
  have hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k n := by
    filter_upwards [hrpow.eventually_ge_atTop 1] with n hn
    exact (Nat.le_floor_iff (by positivity)).mpr (by simpa using hn)
  have hk_half : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ (1 / 2 : ℝ) * n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hsub.eventually_ge_atTop 2] with n hn1 hn2
    dsimp only [Function.comp_apply] at hn2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hmul : (n : ℝ) ^ θ * (n : ℝ) ^ (1 - θ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    have : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hn_pos θ
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log ((n : ℝ) / k n) := by
    filter_upwards [hk1, eventually_ge_atTop (1 : ℕ), hsub.eventually_ge_atTop (Real.exp 1)]
      with n h1 hn1 hexp
    dsimp only [Function.comp_apply] at hexp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr h1
    have h1' : (n : ℝ) ^ (1 - θ) ≤ (n : ℝ) / k n := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hn_pos.le hk_pos (Nat.floor_le (by positivity))
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith))
  have hk_top : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp hrpow
  refine ⟨hk1.and hk_half, hk_top, tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ (k n : ℝ)) ?_
    (tendsto_natCast_atTop_atTop.comp hk_top)⟩
  filter_upwards [hk1, hlog1] with n _ hlog; exact le_mul_of_one_le_right (by positivity) hlog

/-- **Asymptotic additive Gaussian QGT converse for general sublinear/moderate regimes**:
whenever `1 ≤ k n < n` eventually, `k n * log (n / k n) → ∞`, and the recovery error vanishes
under arbitrary random binary test matrices, any measurable decoder requires
`m n = Ω(k n * log (n / k n) / log (1 + k n / σ^2))`. -/
theorem gaussian_qgt_converse_of_tendsto {k m : ℕ → ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hk_lt : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n < n)
    (hgrow : Tendsto (fun n ↦ (k n : ℝ) * Real.log ((n : ℝ) / k n)) atTop atTop)
    {μ_A : ∀ n, Measure (Matrix (Fin (m n)) (Fin n) ℝ)} [∀ n, IsProbabilityMeasure (μ_A n)]
    (hA : ∀ n, ∀ᵐ A ∂(μ_A n), IsBinaryMatrix A)
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec : ∀ n, Measurable
      (fun p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n p.1 p.2))
    (herr : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
        ((μ_A n).prod (gaussianNoiseMeasure (m n) σ))).real
        {p | dec n p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1}) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) / Real.log (1 + (k n : ℝ) / σ ^ 2)) ≤
        (m n : ℝ) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hk_lt, herr.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hgrow.eventually_ge_atTop (4 * Real.log 2)] with n ⟨hk1, hkn⟩ herr_n hbig
  have hstep2 := fano_err_quarter_le hk1 hkn measureReal_nonneg herr_n hbig
    (gaussian_qgt_converse_nonasymp hk1 hkn hσ (hA n) (hdec n))
  have hlog_noise :
      Real.log (1 + (k n : ℝ) / (4 * σ ^ 2)) ≤ Real.log (1 + (k n : ℝ) / σ ^ 2) :=
    Real.log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (sq_pos_of_pos hσ) (by nlinarith [sq_pos_of_pos hσ])) 1)
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hden_pos : 0 < Real.log (1 + (k n : ℝ) / σ ^ 2) :=
    Real.log_pos (by linarith [show 0 < (k n : ℝ) / σ ^ 2 by positivity])
  have hmain : (1 / 2 : ℝ) * ((k n : ℝ) * Real.log ((n : ℝ) / k n)) ≤
      (m n : ℝ) * Real.log (1 + (k n : ℝ) / σ ^ 2) := by
    have : 0 ≤ (m n : ℝ) * Real.log (1 + (k n : ℝ) / σ ^ 2) :=
      mul_nonneg (by positivity) hden_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hlog_noise (by positivity : 0 ≤ (m n : ℝ) / 2)]
  rw [show (1 / 2 : ℝ) * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
      Real.log (1 + (k n : ℝ) / σ ^ 2)) = ((1 / 2 : ℝ) * ((k n : ℝ) * Real.log ((n : ℝ) / k n))) /
      Real.log (1 + (k n : ℝ) / σ ^ 2) by ring]
  exact (div_le_iff₀ hden_pos).mpr hmain

/-- **Asymptotic additive Gaussian QGT converse**:
for $k_n = \lfloor n^\theta \rfloor$ ($\theta \in (0, 1)$), fixed noise variance $\sigma^2 > 0$,
and any sequence of random binary test matrices and measurable decoders achieving vanishing error
probability, $m_n = \Omega\!\left(\frac{k_n \log(n/k_n)}{\log(1 + k_n/\sigma^2)}\right)$. -/
theorem gaussian_qgt_converse {θ σ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    {m : ℕ → ℕ} {μ_A : ∀ n, Measure (Matrix (Fin (m n)) (Fin n) ℝ)}
    [∀ n, IsProbabilityMeasure (μ_A n)]
    (hA : ∀ n, ∀ᵐ A ∂(μ_A n), IsBinaryMatrix A)
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec : ∀ n, Measurable
      (fun p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n p.1 p.2))
    (herr : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)) : Set (Finset (Fin n)))).prod
        ((μ_A n).prod (gaussianNoiseMeasure (m n) σ))).real
        {p | dec n p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1}) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      C * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
        Real.log (1 + (Nat.floor ((n : ℝ) ^ θ) : ℝ) / σ ^ 2)) ≤ (m n : ℝ) := by
  obtain ⟨hk_half, _, hgrow⟩ := pow_floor_asymptotics hθ
  refine gaussian_qgt_converse_of_tendsto hσ ?_ hgrow hA hdec herr
  filter_upwards [hk_half] with n ⟨h1, h2⟩
  have h1r : (1 : ℝ) ≤ Nat.floor ((n : ℝ) ^ θ) := by exact_mod_cast h1
  exact ⟨h1, Nat.cast_lt.mp (lt_of_le_of_lt h2 (by linarith))⟩

/-- **Refutation of the `(1 + o(1))` threshold constant in Table 1 (`main.tex:150`) and
`main.tex:639, 681`**:
for $k_n = \lfloor n^\theta \rfloor$ ($\theta \in (0, 1)$), noise level $\sigma > 0$, and any
random binary test matrix distribution $\mu_A$ and measurable decoder achieving vanishing error,
any upper bound $m_n \le (2 - \varepsilon) \frac{k_n \log(n / k_n)}{\log(1 + k_n / \sigma^2)}$
($\varepsilon > 0$) fails eventually. Thus Table 1's $(1 + o(1))$ prefactor is unattainable by any
decoder, including the LSE decoder. -/
theorem gaussian_qgt_table1_factor_two_discrepancy {θ σ ε : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hε : 0 < ε)
    {m : ℕ → ℕ} {μ_A : ∀ n, Measure (Matrix (Fin (m n)) (Fin n) ℝ)}
    [∀ n, IsProbabilityMeasure (μ_A n)]
    (hA : ∀ n, ∀ᵐ A ∂(μ_A n), IsBinaryMatrix A)
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec : ∀ n, Measurable
      (fun p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n p.1 p.2))
    (herr : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)) : Set (Finset (Fin n)))).prod
        ((μ_A n).prod (gaussianNoiseMeasure (m n) σ))).real
        {p | dec n p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1}) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      (2 - ε) * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
        Real.log (1 + (Nat.floor ((n : ℝ) ^ θ) : ℝ) / σ ^ 2)) < (m n : ℝ) := by
  let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ θ)
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'le : ε' ≤ ε := min_le_left ε 1
  obtain ⟨hk_half, _, hgrow⟩ := pow_floor_asymptotics hθ
  have hrp_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hθ.2)).comp tendsto_natCast_atTop_atTop
  have hdiv_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - θ) ≤ (n : ℝ) / k n := by
    filter_upwards [eventually_ge_atTop 1, hk_half] with n hn1 ⟨hk1, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    calc (n : ℝ) ^ (1 - θ) = (n : ℝ) / (n : ℝ) ^ θ := by rw [Real.rpow_sub hn_pos, Real.rpow_one]
      _ ≤ (n : ℝ) / k n := div_le_div_of_nonneg_left hn_pos.le hk_pos (Nat.floor_le (by positivity))
  have hdiv_atTop := tendsto_atTop_mono' atTop hdiv_ge hrp_sub
  filter_upwards [hk_half, hdiv_atTop.eventually_ge_atTop (Real.exp 1),
    hgrow.eventually_gt_atTop ((4 / ε') * Real.log 2),
    herr.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ε' / 8))]
    with n ⟨hk1, hk_le⟩ hdiv_exp hbig herr_n
  change (k n : ℝ) ≤ (1 / 2 : ℝ) * n at hk_le
  change (4 / ε') * Real.log 2 < (k n : ℝ) * Real.log ((n : ℝ) / k n) at hbig
  change ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
      ((μ_A n).prod (gaussianNoiseMeasure (m n) σ))).real
      {p | dec n p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1} ≤ ε' / 8 at herr_n
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := by linarith only [hk_pos, hk_le]
  have hkn : k n < n := Nat.cast_lt.mp (lt_of_le_of_lt hk_le (by linarith only [hn_pos]))
  have hlog_div : 1 ≤ Real.log ((n : ℝ) / k n) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hdiv_exp
  have hden_pos : 0 < Real.log (1 + (k n : ℝ) / σ ^ 2) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hT_nonneg : 0 ≤ (k n : ℝ) * Real.log ((n : ℝ) / k n) /
      Real.log (1 + (k n : ℝ) / σ ^ 2) :=
    div_nonneg (mul_nonneg hk_pos.le (zero_le_one.trans hlog_div)) hden_pos.le
  have h2e : 2 - ε ≤ 2 - ε' := by linarith only [hε'le]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2e hT_nonneg) ?_
  by_contra! hm_le
  change (m n : ℝ) ≤ (2 - ε') * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
    Real.log (1 + (k n : ℝ) / σ ^ 2)) at hm_le
  have hfa := gaussian_qgt_converse_nonasymp hk1 hkn hσ (hA n) (hdec n)
  have hpow := Real.div_pow_le_choose hk1 hkn.le
  have hchoose_lb : (k n : ℝ) * Real.log ((n : ℝ) / k n) ≤ Real.log (n.choose (k n) : ℝ) := by
    rwa [← Real.log_le_log_iff (pow_pos (div_pos hn_pos hk_pos) _)
      (lt_of_lt_of_le (pow_pos (div_pos hn_pos hk_pos) _) hpow), Real.log_pow] at hpow
  have hchoose_ub_nat := lemma_N_choose_M n hk1
  have hchoose_ge2 : (2 : ℝ) ≤ n.choose (k n) := by
    exact_mod_cast (by rw [← card_sparseSubsets]; exact two_le_card_sparseSubsets hk1 hkn)
  have hchoose_ub : Real.log ((n.choose (k n) : ℝ) - 1) ≤
      2 * ((k n : ℝ) * Real.log ((n : ℝ) / k n)) := by
    have hlog_ch : Real.log (n.choose (k n) : ℝ) ≤
        (k n : ℝ) * (1 + Real.log ((n : ℝ) / k n)) := by
      have h1 := Real.log_le_log (by linarith only [hchoose_ge2]) hchoose_ub_nat
      rw [Real.log_pow, Real.log_div (by positivity) hk_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp] at h1
      rw [Real.log_div hn_pos.ne' hk_pos.ne']; linarith only [h1]
    have hlog_sub : Real.log ((n.choose (k n) : ℝ) - 1) ≤ Real.log (n.choose (k n) : ℝ) :=
      Real.log_le_log (by linarith only [hchoose_ge2]) (by linarith only)
    nlinarith only [hlog_sub, hlog_ch, hlog_div, hk_pos]
  have hlog_noise :
      Real.log (1 + (k n : ℝ) / (4 * σ ^ 2)) ≤ Real.log (1 + (k n : ℝ) / σ ^ 2) :=
    Real.log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (sq_pos_of_pos hσ) (by nlinarith [sq_pos_of_pos hσ])) 1)
  have hm_term : (m n : ℝ) / 2 * Real.log (1 + (k n : ℝ) / (4 * σ ^ 2)) ≤
      (1 - ε' / 2) * ((k n : ℝ) * Real.log ((n : ℝ) / k n)) := by
    have h1 : (m n : ℝ) / 2 * Real.log (1 + (k n : ℝ) / (4 * σ ^ 2)) ≤
        (m n : ℝ) / 2 * Real.log (1 + (k n : ℝ) / σ ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_noise (by positivity)
    have h2 : (m n : ℝ) / 2 * Real.log (1 + (k n : ℝ) / σ ^ 2) ≤
        ((2 - ε') * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log (1 + (k n : ℝ) / σ ^ 2))) / 2 * Real.log (1 + (k n : ℝ) / σ ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_le (by norm_num)) hden_pos.le
    have h3 : ((2 - ε') * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log (1 + (k n : ℝ) / σ ^ 2))) / 2 * Real.log (1 + (k n : ℝ) / σ ^ 2) =
        (1 - ε' / 2) * ((k n : ℝ) * Real.log ((n : ℝ) / k n)) := by
      calc ((2 - ε') * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
              Real.log (1 + (k n : ℝ) / σ ^ 2))) / 2 * Real.log (1 + (k n : ℝ) / σ ^ 2)
          = (1 - ε' / 2) * (((k n : ℝ) * Real.log ((n : ℝ) / k n)) *
              (Real.log (1 + (k n : ℝ) / σ ^ 2) / Real.log (1 + (k n : ℝ) / σ ^ 2))) := by ring
        _ = _ := by rw [div_self hden_pos.ne', mul_one]
    linarith only [h1, h2, h3]
  have herr_term : ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
        ((μ_A n).prod (gaussianNoiseMeasure (m n) σ))).real
        {p | dec n p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1} *
        Real.log ((n.choose (k n) : ℝ) - 1) ≤
      (ε' / 4) * ((k n : ℝ) * Real.log ((n : ℝ) / k n)) :=
    (mul_le_mul herr_n hchoose_ub (Real.log_nonneg (by linarith only [hchoose_ge2]))
      (by positivity)).trans_eq (by ring)
  have hlog2_lt : Real.log 2 < (ε' / 4) * ((k n : ℝ) * Real.log ((n : ℝ) / k n)) := by
    have hmul := mul_lt_mul_of_pos_left hbig (by positivity : 0 < ε' / 4)
    have hid : (ε' / 4) * ((4 / ε') * Real.log 2) = Real.log 2 := by
      field_simp [hε'0.ne']
    linarith only [hmul, hid]
  nlinarith only [hfa, hchoose_lb, hm_term, herr_term, hlog2_lt]

/-- Corollary of `gaussian_qgt_table1_factor_two_discrepancy`: for any `δ < 1`, no binary
matrix design and measurable decoder can achieve vanishing error with at most
`(1 + δ) * k_n * log(n / k_n) / log(1 + k_n / σ²)` tests. -/
theorem gaussian_qgt_table1_one_plus_delta_impossible {θ σ δ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hδ : δ < 1)
    {m : ℕ → ℕ} {μ_A : ∀ n, Measure (Matrix (Fin (m n)) (Fin n) ℝ)}
    [∀ n, IsProbabilityMeasure (μ_A n)]
    (hA : ∀ n, ∀ᵐ A ∂(μ_A n), IsBinaryMatrix A)
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec : ∀ n, Measurable
      (fun p : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n p.1 p.2))
    (hm : ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) ≤ (1 + δ) * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) *
        Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
        Real.log (1 + (Nat.floor ((n : ℝ) ^ θ) : ℝ) / σ ^ 2))) :
    ¬ Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)) : Set (Finset (Fin n)))).prod
        ((μ_A n).prod (gaussianNoiseMeasure (m n) σ))).real
        {p | dec n p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1}) atTop (𝓝 0) := by
  intro herr
  obtain ⟨n, h1, h2⟩ := ((gaussian_qgt_table1_factor_two_discrepancy hθ hσ
    (sub_pos.mpr hδ) hA hdec herr).and hm).exists
  have h1' : (1 + δ) * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) *
      Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
      Real.log (1 + (Nat.floor ((n : ℝ) ^ θ) : ℝ) / σ ^ 2)) < (m n : ℝ) := by
    linarith only [h1, show (2 - (1 - δ)) = 1 + δ by ring]
  linarith only [h1', h2]

end GaussianConverse

section BernoulliInverseMoment

/-- Converting a real `{0, 1}` Bernoulli random variable to a natural-number `Ber(1, 0, p)`
random variable via the indicator of `{1}`. -/
lemma hasLaw_nat_bernoulli_of_real (p : unitInterval) :
    HasLaw (fun x : ℝ ↦ if x = 1 then (1 : ℕ) else 0) Ber((1 : ℕ), 0, p)
      (bernoulliMeasure (1 : ℝ) 0 p) := by
  classical
  have hm : Measurable (fun x : ℝ ↦ if x = 1 then (1 : ℕ) else 0) :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  refine ⟨hm.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, bernoulliMeasure_apply p (hm hs), bernoulliMeasure_apply p hs]
  by_cases h1 : (1 : ℕ) ∈ s <;> by_cases h0 : (0 : ℕ) ∈ s <;> simp [h1, h0]

private lemma row_sum_hasLaw_binomial {n : ℕ} (p : unitInterval) (S : Finset (Fin n)) :
    HasLaw (fun r : Fin n → ℝ ↦ ∑ j ∈ S, if r j = 1 then (1 : ℕ) else 0)
      Bin(S.card, p) (rowBernoulliMeasure n p) := by
  let f : ℝ → ℕ := fun x ↦ if x = 1 then 1 else 0
  have hm : Measurable f :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  have hindep := ((rowBernoulliMeasure_def n p).symm ▸
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ f) (fun _ ↦ hm)).precomp
      (Subtype.val_injective : Function.Injective (Subtype.val : S → Fin n))
  have hX : ∀ j : S, HasLaw (fun r ↦ f (r j.1)) Ber((1 : ℕ), 0, p) (rowBernoulliMeasure n p) :=
    fun j ↦ (hasLaw_nat_bernoulli_of_real p).comp ((rowBernoulliMeasure_def n p).symm ▸
      (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p) j.1).hasLaw)
  have hlaw := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  dsimp only [Function.comp_apply, id_eq] at hlaw
  rwa [Fintype.card_coe, show (fun ω : Fin n → ℝ ↦ ∑ j : S, f (ω j.1)) =
      fun r ↦ ∑ j ∈ S, if r j = 1 then 1 else 0 from
    funext fun r ↦ Finset.sum_coe_sort S fun j ↦ f (r j)] at hlaw

private lemma ae_rowBernoulliMeasure_zero_one (n : ℕ) (p : unitInterval) :
    ∀ᵐ r ∂rowBernoulliMeasure n p, ∀ j : Fin n, r j = 0 ∨ r j = 1 := by
  refine ae_all_iff.mpr fun j ↦ ?_
  have heval : HasLaw (fun r : Fin n → ℝ ↦ r j) (bernoulliMeasure (1 : ℝ) 0 p)
      (rowBernoulliMeasure n p) := (rowBernoulliMeasure_def n p).symm ▸
    (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p) j).hasLaw
  have hae : ∀ᵐ x ∂bernoulliMeasure (1 : ℝ) 0 p, x = 0 ∨ x = 1 := by
    rw [ae_iff, show {x : ℝ | ¬ (x = 0 ∨ x = 1)} = ({0, 1} : Set ℝ)ᶜ by ext x; simp [not_or],
      measure_compl (by simp) (measure_ne_top _ _), measure_univ,
      bernoulliMeasure_apply_of_mem_of_mem p (by simp) (by simp) (by simp), tsub_self]
  exact (ae_map_iff heval.aemeasurable
    ((measurableSet_singleton 0).union (measurableSet_singleton 1))).mp (heval.map_eq.symm ▸ hae)

/-- **Bernoulli design inverse-moment bound**:
for any $1 \le k$ and any $k$-sparse subset $D \in \binom{[n]}{k}$, the expected inverse capped
overlap under a symmetric i.i.d. $\mathrm{Ber}(1/2)$ test row satisfies
$\mathbb{E}[1 / \max\{\sum_{j \in D} r_j, 1\}] \le 5 / k$. -/
theorem bernoulli_design_inv_max_bound {n k : ℕ} (hk : 1 ≤ k) {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) :
    ∫ r : Fin n → ℝ, (max (∑ j ∈ D, r j) 1)⁻¹ ∂rowBernoulliMeasure n halfUnitInterval ≤
      5 / (k : ℝ) := by
  have hlaw := row_sum_hasLaw_binomial halfUnitInterval D
  rw [mem_sparseSubsets_iff.mp hD] at hlaw
  have hae : ∀ᵐ r ∂rowBernoulliMeasure n halfUnitInterval, (max (∑ j ∈ D, r j) 1)⁻¹ =
      (max (((∑ j ∈ D, if r j = 1 then (1 : ℕ) else 0 : ℕ) : ℝ)) 1)⁻¹ := by
    filter_upwards [ae_rowBernoulliMeasure_zero_one n halfUnitInterval] with r hr
    congr 2; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rcases hr j with h | h <;> simp [h]
  have him := integral_map hlaw.aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable (f := fun u : ℕ ↦ (max (u : ℝ) 1)⁻¹))
  rw [hlaw.map_eq] at him
  rw [integral_congr_ae hae, ← him, integral_binomial, ← Nat.range_succ_eq_Iic]
  have hwt : ∀ u ∈ Finset.range (k + 1), ((k.choose u : ℝ) * (halfUnitInterval : ℝ) ^ u *
        (1 - (halfUnitInterval : ℝ)) ^ (k - u)) • (max (u : ℝ) 1)⁻¹ =
      (2 : ℝ)⁻¹ ^ k * ((k.choose u : ℝ) * (max (u : ℝ) 1)⁻¹) := fun u hu ↦ by
    have hhalf : (halfUnitInterval : ℝ) = 2⁻¹ := by rw [coe_halfUnitInterval]; norm_num
    have hpow : (2 : ℝ)⁻¹ ^ u * (2 : ℝ)⁻¹ ^ (k - u) = (2 : ℝ)⁻¹ ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]
    rw [smul_eq_mul, hhalf, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
    calc (k.choose u : ℝ) * 2⁻¹ ^ u * 2⁻¹ ^ (k - u) * (max (u : ℝ) 1)⁻¹
        = (2⁻¹ ^ u * 2⁻¹ ^ (k - u)) * ((k.choose u : ℝ) * (max (u : ℝ) 1)⁻¹) := by ring
      _ = _ := by rw [hpow]
  rw [Finset.sum_congr rfl hwt, ← Finset.mul_sum, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, max_eq_right zero_le_one,
    inv_one, mul_one, mul_add]
  have h0_le : (2 : ℝ)⁻¹ ^ k ≤ 1 / (k : ℝ) := by
    rw [inv_pow, one_div, inv_le_inv₀ (by positivity) (by exact_mod_cast hk)]
    exact_mod_cast Nat.lt_two_pow_self.le
  have hsum1 : ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * (max (((j + 1 : ℕ) : ℝ)) 1)⁻¹ ≤
      (2 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.range k, ((k + 1).choose (j + 2) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hinv : (((j + 1 : ℕ) : ℝ))⁻¹ ≤ 2 / ((j : ℝ) + 2) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hj2]; push_cast; linarith
    have hch : (k.choose (j + 1) : ℝ) * ((k : ℝ) + 1) =
        ((k + 1).choose (j + 2) : ℝ) * ((j : ℝ) + 2) := by
      have h' : ((k + 1 : ℕ) : ℝ) * (k.choose (j + 1) : ℝ) =
          ((k + 1).choose (j + 2) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq k (j + 1)
      push_cast at h'; linarith
    rw [max_eq_left hj1]
    exact (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)).trans_eq <| by
      rw [show (k.choose (j + 1) : ℝ) * (2 / ((j : ℝ) + 2)) = (2 / ((k : ℝ) + 1)) *
          (((k.choose (j + 1) : ℝ) * ((k : ℝ) + 1)) / ((j : ℝ) + 2)) by
        field_simp [hj2.ne', (by positivity : (k : ℝ) + 1 ≠ 0)], hch,
        mul_div_cancel_right₀ _ hj2.ne']
  have hsum2 : ∑ j ∈ Finset.range k, ((k + 1).choose (j + 2) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have hsplit := Finset.sum_range_add (fun m ↦ (k + 1).choose m) 2 k
    rw [show 2 + k = k + 2 by omega, Nat.sum_range_choose (k + 1)] at hsplit
    exact_mod_cast (show ∑ j ∈ Finset.range k, (k + 1).choose (j + 2) ≤ 2 ^ (k + 1) by
      simp_rw [add_comm 2] at hsplit; omega)
  have hprod_le : (2 : ℝ)⁻¹ ^ k * ((2 / ((k : ℝ) + 1)) * (2 : ℝ) ^ (k + 1)) ≤ 4 / (k : ℝ) := by
    rw [show (2 : ℝ)⁻¹ ^ k * ((2 / ((k : ℝ) + 1)) * (2 : ℝ) ^ (k + 1)) = 4 / ((k : ℝ) + 1) by
      rw [inv_pow, pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hk) (by linarith)
  have htail := (mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hsum2
    (by positivity))) (by positivity)).trans hprod_le
  linarith [h0_le, htail, show (4 : ℝ) / k + 1 / k = 5 / k by ring]

/-- Matrix-row form of `bernoulli_design_inv_max_bound` under `bernoulliMatrixMeasure m n`. -/
theorem bernoulliMatrixMeasure_inv_max_bound {m n k : ℕ} (hk : 1 ≤ k) {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (i : Fin m) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ, (max ((A *ᵥ supportVec D) i) 1)⁻¹
        ∂bernoulliMatrixMeasure m n ≤ 5 / (k : ℝ) := by
  have hlaw := hasLaw_row_matrixBernoulliMeasure (m := m) (n := n) halfUnitInterval i
  rw [← bernoulliMatrixMeasure_def] at hlaw
  have hc : Continuous (fun r : Fin n → ℝ ↦ (max (∑ j ∈ D, r j) (1 : ℝ))⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun r ↦
      (lt_of_lt_of_le zero_lt_one (le_max_right (∑ j ∈ D, r j) (1 : ℝ))).ne'
  have him := integral_map hlaw.aemeasurable hc.aestronglyMeasurable
  rw [hlaw.map_eq] at him
  rw [show (fun A : Matrix (Fin m) (Fin n) ℝ ↦ (max ((A *ᵥ supportVec D) i) 1)⁻¹) =
    fun A ↦ (max (∑ j ∈ D, A i j) 1)⁻¹ from funext fun _ ↦ by simp [mulVec_supportVec_apply],
    ← him]
  exact bernoulli_design_inv_max_bound hk hD

/-- Joint expectation over both random `Ber(1/2)` matrix and uniform `k`-sparse support `D` of
the inverse capped overlap `(max ((A *ᵥ supportVec D) i) 1)⁻¹` is at most `5 / k`. -/
theorem bernoulliMatrixMeasure_joint_inv_max_bound {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin m) :
    let μ_D : Measure (Finset (Fin n)) := uniformOn (sparseSubsets n k : Set (Finset (Fin n)))
    ∫ A : Matrix (Fin m) (Fin n) ℝ,
      ∫ D : Finset (Fin n), (max ((A *ᵥ supportVec D) i) 1)⁻¹ ∂μ_D
        ∂bernoulliMatrixMeasure m n ≤ 5 / (k : ℝ) := by
  intro μ_D; have _ := isProb_unifSparseSub hkn
  let f : SparseSub n k → Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun D A ↦ (max ((A *ᵥ supportVec D.1) i) 1)⁻¹
  have hf_int : ∀ D : SparseSub n k, Integrable (f D) (bernoulliMatrixMeasure m n) := fun D ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by
      simp only [f, mulVec_supportVec_apply]; exact Continuous.inv₀ (by fun_prop) fun _ ↦
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')) 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (le_max_right _ _))
  simp_rw [show ∀ A, ∫ D : Finset (Fin n), (max ((A *ᵥ supportVec D) i) 1)⁻¹ ∂μ_D =
      ∑ D : SparseSub n k, (unifSparseSub n k).real {D} * f D A from
    fun _ ↦ integral_unifSparseSub hkn _]
  rw [integral_finsetSum Finset.univ (fun D _ ↦ (hf_int D).const_mul _)]
  simp_rw [integral_const_mul]
  calc ∑ D : SparseSub n k, (unifSparseSub n k).real {D} *
        ∫ A : Matrix (Fin m) (Fin n) ℝ, f D A ∂bernoulliMatrixMeasure m n
      ≤ ∑ D : SparseSub n k, (unifSparseSub n k).real {D} * (5 / (k : ℝ)) :=
        Finset.sum_le_sum fun D _ ↦ mul_le_mul_of_nonneg_left
          (bernoulliMatrixMeasure_inv_max_bound hk D.2 i) measureReal_nonneg
    _ = 5 / (k : ℝ) := by
        rw [← Finset.sum_mul, show ∑ D : SparseSub n k, (unifSparseSub n k).real {D} = 1 by
          simp [probReal_univ], one_mul]

end BernoulliInverseMoment

end Papers.arxiv_2601_11797
