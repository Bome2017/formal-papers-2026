module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Basic
public import PaperLib.InformationTheory.KullbackLeibler.InnerProductBinary
public import PaperLib.InformationTheory.KullbackLeibler.EtaTauPair
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Optimal Boolean Functions for KL Divergence on Correlated Sources

Formalization of Sections 3.1–3.3 (`\section{KL-Divergence Setting}`) of Jun Chen, Shun Watanabe,
and Lei Yu, *On The Most Discriminative Boolean Functions for Correlated Sources*
(`arXiv:2607.28162v1`), on canonical `BooleanFunction` and `InformationTheory` carriers.
## Main declarations
- `klDiv_realOutputJointMeasure_self_of_isLevelK`,
  `toReal_klDiv_realOutputJointMeasure_self_of_isLevelK`: level-$k$ KL divergence identity.
- `innerProductBinaryKL_le_fin`, `toReal_innerProductBinaryKL_le_fin`,
  `klDiv_unbiased_le_min_weighted`, `klDiv_unbiased_le`, `toReal_klDiv_unbiased_le`,
  `klDiv_unbiased_le_jointConvexity`, `klDiv_unbiased_le_of_jointConvexity`: unbiased optimality.
- `etaTauPairKL_le_half`, `toReal_etaTauPairKL_le_half`, `klDiv_biased_self_le`,
  `toReal_klDiv_biased_self_le`, `klDiv_biased_neg_le`, `toReal_klDiv_biased_neg_le`,
  `signedEtaTauMeasure`, `klDiv_signedEtaTauMeasure_half_lt_of_neg_left`,
  `klDiv_signedEtaTauMeasure_half_lt_of_neg_right`, `klDiv_biased_same_mean_nonneg_corr_le`.
- `localOptKernel`, `parallelComp_localOptKernel_comp_realOutputJointMeasure`,
  `klDiv_le_self_of_isLevelK`, `toReal_klDiv_le_self_of_isLevelK`: level-$k$ local optimality.
## Source correspondence
`Most-Discriminative-Function.tex`, Section 3:
`\eqref{eq:divergence-level-k}`, Lemma 1, Theorem 1, Remark 1
(`\eqref{eq:joint-convexity-bound}`), Lemma 2, Theorem 2, Remarks 2–3, and
Theorem 3.
## Formalization Notes
None.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_28162
open MeasureTheory ProbabilityTheory Real Set BooleanFunction InformationTheory
open scoped BigOperators BooleanFunction ENNReal NNReal ProbabilityTheory unitInterval
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)
/-! ### Level-$k$ KL Divergence Identity and Shared Convexity Helpers -/
section LevelKAndHelpers
private lemma pow_mem_Icc_of_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (k : ℕ) :
    ρ ^ k ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ))
private lemma pow_mem_Ioo_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    ρ ^ k ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr hρ) hk.ne')
/-- For $\rho \in [-1, 1]$ and $k \in \mathbb{N}$, $(1 + \rho^k) / 2 \in [0, 1]$. -/
lemma half_one_add_pow_mem_unitInterval {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (k : ℕ) :
    (1 + ρ ^ k) / 2 ∈ unitInterval := half_one_add_mem_unitInterval (pow_mem_Icc_of_mem_Icc hρ k)
/-- Inclusion $[0, 1) \subseteq [-1, 1]$ for nonnegative correlation parameters. -/
lemma mem_Icc_of_mem_Ico {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) : ρ ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hρ.1], hρ.2.le⟩
/-- Exact KL divergence identity for $(f, f)$ when $f$ is Boolean-valued of level $k \ge 1$. -/
theorem klDiv_realOutputJointMeasure_self_of_isLevelK {n k : ℕ} (hk : 0 < k) {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hfk : IsLevelK k f) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Icc (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure f f ρ₀ hρ₀) (realOutputJointMeasure f f ρ₁ hρ₁) =
      binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₁ k⟩ := by
  rw [klDiv_realOutputJointMeasure_eq_of_isLevelK hk hf hf hfk hfk ρ₀ ρ₁ hρ₀ hρ₁]
  congr 1 <;> apply Subtype.ext <;> simp [cubeInner_self_of_isBoolValued hf]
/-- Real-valued KL divergence identity for $(f, f)$ for Boolean-valued level-$k$ $f$ ($k \ge 1$). -/
theorem toReal_klDiv_realOutputJointMeasure_self_of_isLevelK {n k : ℕ} (hk : 0 < k) {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hfk : IsLevelK k f) (ρ₀ ρ₁ : ℝ)
    (hρ₀ : ρ₀ ∈ Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Icc (-1 : ℝ) 1) :
    (klDiv (realOutputJointMeasure f f ρ₀ hρ₀) (realOutputJointMeasure f f ρ₁ hρ₁)).toReal =
      (binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₁ k⟩).toReal := by
  rw [klDiv_realOutputJointMeasure_self_of_isLevelK hk hf hfk ρ₀ ρ₁ hρ₀ hρ₁]
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply, ih]
private lemma measure_singleton_eq_ofReal_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (x : α) : μ {x} = ENNReal.ofReal (μ.real {x}) :=
  (ENNReal.ofReal_toReal (measure_ne_top μ {x})).symm
private lemma convex_sum_mem_unitInterval {ι : Type*} {s : Finset ι} {w : ι → ℝ≥0}
    (hw : ∑ i ∈ s, w i = 1) (p : ι → unitInterval) :
    ∑ i ∈ s, (w i : ℝ) * (p i : ℝ) ∈ unitInterval := by
  have hwr : ∑ i ∈ s, (w i : ℝ) = 1 := by rw [← NNReal.coe_sum, hw, NNReal.coe_one]
  exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (w i).2 (p i).2.1,
    (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (w i).2 (p i).2.2).trans_eq hwr⟩
private lemma binaryKL_finset_sum_le {ι : Type*} {s : Finset ι} {w : ι → ℝ≥0}
    (hw : ∑ i ∈ s, w i = 1) (p q : ι → unitInterval) :
    binaryKL ⟨∑ i ∈ s, (w i : ℝ) * (p i : ℝ), convex_sum_mem_unitInterval hw p⟩
        ⟨∑ i ∈ s, (w i : ℝ) * (q i : ℝ), convex_sum_mem_unitInterval hw q⟩ ≤
      ∑ i ∈ s, (w i : ℝ≥0∞) * binaryKL (p i) (q i) := by
  have hwr : ∑ i ∈ s, (w i : ℝ) = 1 := by rw [← NNReal.coe_sum, hw, NNReal.coe_one]
  have hb (r : ι → unitInterval) : ∑ i ∈ s, w i • bernoulliMeasure true false (r i) =
      bernoulliMeasure true false
        ⟨∑ i ∈ s, (w i : ℝ) * (r i : ℝ), convex_sum_mem_unitInterval hw r⟩ := by
    simp only [bernoulliMeasure_def, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 2 <;> apply NNReal.eq <;> rw [NNReal.coe_sum]
    · rfl
    · change ∑ i ∈ s, (w i : ℝ) * (1 - (r i : ℝ)) = 1 - ∑ i ∈ s, (w i : ℝ) * (r i : ℝ)
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwr]
  rw [binaryKL_def, ← hb p, ← hb q]
  exact (klDiv_finset_sum_le hw).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [binaryKL_def])
private lemma abs_sum_signed_pow_le_one {n : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∑ S ∈ Finset.univ.filter Finset.Nonempty, |c S| ≤ 1) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    |∑ S ∈ Finset.univ.filter Finset.Nonempty, c S * ρ ^ S.card| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ ↦ ?_).trans hc)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ))
private lemma binaryKL_signed_sum_le {n : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∑ S ∈ Finset.univ.filter Finset.Nonempty, |c S| ≤ 1)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Icc (-1 : ℝ) 1) :
    let s : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
    binaryKL ⟨(1 + ∑ S ∈ s, c S * ρ₀ ^ S.card) / 2,
        half_one_add_mem_unitInterval (abs_le.mp (abs_sum_signed_pow_le_one hc hρ₀))⟩
      ⟨(1 + ∑ S ∈ s, c S * ρ₁ ^ S.card) / 2,
        half_one_add_mem_unitInterval (abs_le.mp (abs_sum_signed_pow_le_one hc hρ₁))⟩ ≤
      ∑ S ∈ s, ENNReal.ofReal |c S| *
        binaryKL ⟨(1 + ρ₀ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₀ S.card⟩
          ⟨(1 + ρ₁ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₁ S.card⟩ := by
  classical intro s
  let α (S : Finset (Fin n)) : ℝ := if S = ∅ then 1 - ∑ T ∈ s, |c T| else |c S|
  let β (S : Finset (Fin n)) : ℝ := if 0 ≤ c S then 1 else -1
  let w (S : Finset (Fin n)) : ℝ≥0 :=
    ⟨α S, by dsimp [α]; split_ifs <;> [exact sub_nonneg.mpr hc; exact abs_nonneg _]⟩
  have hw_coe (S : Finset (Fin n)) : (w S : ℝ) = α S := rfl
  have herase : (Finset.univ : Finset (Finset (Fin n))).erase ∅ = s := by
    ext S; simp [s, Finset.nonempty_iff_ne_empty]
  have hw : ∑ S : Finset (Fin n), w S = 1 := NNReal.eq (by
    rw [NNReal.coe_sum, NNReal.coe_one]; simp_rw [hw_coe]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))), herase,
      Finset.sum_congr rfl fun S hS ↦ show α S = |c S| by
        simp [α, (Finset.mem_filter.mp hS).2.ne_empty]]; simp [α])
  have hβ_mem (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) (S : Finset (Fin n)) :
      (1 + β S * ρ ^ S.card) / 2 ∈ unitInterval := by
    refine half_one_add_mem_unitInterval (abs_le.mp ?_)
    have hβ1 : |β S| = 1 := by dsimp [β]; split_ifs <;> norm_num
    rw [abs_mul, hβ1, one_mul, abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ)
  let p (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) (S : Finset (Fin n)) : unitInterval :=
    if S = ∅ then ⟨1 / 2, by norm_num⟩ else ⟨(1 + β S * ρ ^ S.card) / 2, hβ_mem ρ hρ S⟩
  have hp_sum (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
      ∑ S : Finset (Fin n), (w S : ℝ) * (p ρ hρ S : ℝ) = (1 + ∑ S ∈ s, c S * ρ ^ S.card) / 2 := by
    have hmul_β (S : Finset (Fin n)) : |c S| * β S = c S := by
      dsimp [β]; split_ifs with h0 <;>
        [rw [abs_of_nonneg h0, mul_one]; (rw [abs_of_neg (lt_of_not_ge h0)]; ring)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))), herase]
    have hrest : ∑ S ∈ s, (w S : ℝ) * (p ρ hρ S : ℝ) =
        ∑ S ∈ s, (|c S| / 2 + c S * ρ ^ S.card / 2) := Finset.sum_congr rfl fun S hS ↦ by
      have hne : S ≠ ∅ := (Finset.mem_filter.mp hS).2.ne_empty
      rw [hw_coe]; dsimp only [α, p]; rw [ite_eq_right hne, ite_eq_right hne]
      change |c S| * ((1 + β S * ρ ^ S.card) / 2) = _
      linear_combination (ρ ^ S.card / 2) * hmul_β S
    rw [hrest, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hw_coe]
    dsimp only [α, p]; rw [ite_eq_left rfl, ite_eq_left rfl]
    change (1 - ∑ T ∈ s, |c T|) * (1 / 2) + _ = _; ring
  refine (le_of_eq ?_).trans ((binaryKL_finset_sum_le hw (p ρ₀ hρ₀) (p ρ₁ hρ₁)).trans_eq ?_)
  · congr 1; exacts [Subtype.ext (hp_sum ρ₀ hρ₀).symm, Subtype.ext (hp_sum ρ₁ hρ₁).symm]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))), herase,
      show (w ∅ : ℝ≥0∞) * binaryKL (p ρ₀ hρ₀ ∅) (p ρ₁ hρ₁ ∅) = 0 by simp [p, binaryKL_self],
      zero_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hne : S ≠ ∅ := (Finset.mem_filter.mp hS).2.ne_empty
    rw [show (w S : ℝ≥0∞) = ENNReal.ofReal |c S| by
      rw [← ENNReal.ofReal_coe_nnreal, hw_coe]; simp [α, hne]]; congr 1
    by_cases h0 : 0 ≤ c S
    · have hp_eq (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) : p ρ hρ S =
          ⟨(1 + ρ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ S.card⟩ := by
        dsimp only [p]; rw [ite_eq_right hne]; exact Subtype.ext (by simp [β, h0])
      rw [hp_eq ρ₀ hρ₀, hp_eq ρ₁ hρ₁]
    · have hp_eq (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) : p ρ hρ S = unitInterval.symm
          ⟨(1 + ρ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ S.card⟩ := by
        dsimp only [p]; rw [ite_eq_right hne]
        exact Subtype.ext (by simp [β, h0, unitInterval.coe_symm_eq]; ring)
      rw [hp_eq ρ₀ hρ₀, hp_eq ρ₁ hρ₁, binaryKL_symm]
private lemma sum_mul_binaryKL_le_sSup {n : ℕ} {w : Finset (Fin n) → ℝ}
    (hw_nn : ∀ S ∈ Finset.univ.filter Finset.Nonempty, 0 ≤ w S)
    (hw_le : ∑ S ∈ Finset.univ.filter Finset.Nonempty, w S ≤ 1)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Icc (-1 : ℝ) 1) :
    ∑ S ∈ Finset.univ.filter Finset.Nonempty, ENNReal.ofReal (w S) *
        binaryKL ⟨(1 + ρ₀ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₀ S.card⟩
          ⟨(1 + ρ₁ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₁ S.card⟩ ≤
      sSup ((fun k : ℕ ↦ binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₁ k⟩) '' Icc 1 n) := by
  set M := sSup ((fun k : ℕ ↦ binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₀ k⟩
    ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₁ k⟩) '' Icc 1 n)
  refine (Finset.sum_le_sum (g := fun S ↦ ENNReal.ofReal (w S) * M) fun S hS ↦ ?_).trans ?_
  · gcongr; exact le_sSup ⟨S.card, ⟨(Finset.mem_filter.mp hS).2.card_pos,
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩, rfl⟩
  · rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw_nn]
    simpa using mul_le_mul_left (ENNReal.ofReal_le_ofReal hw_le) M
private lemma toReal_le_sSup_binaryKL_of_le {n : ℕ} {μ ν : Measure (ℝ × ℝ)} {ρ₀ ρ₁ : ℝ}
    (hρ₀ : ρ₀ ∈ Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1)
    (hle : klDiv μ ν ≤ sSup ((fun k : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₀ k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₁) k⟩) ''
        Icc 1 n)) :
    (klDiv μ ν).toReal ≤ sSup ((fun k : ℕ ↦ (binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₀ k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₁) k⟩).toReal) ''
        Icc 1 n) := by
  let F (k : ℕ) : ℝ≥0∞ := binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval hρ₀ k⟩
    ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₁) k⟩
  let G (k : ℕ) : ℝ := (F k).toReal; change (klDiv μ ν).toReal ≤ sSup (G '' Icc 1 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : Icc (1 : ℕ) 0 = ∅ := Icc_eq_empty (by norm_num)
    rw [show klDiv μ ν = 0 by simpa [hemp] using hle, hemp]; simp [Real.sSup_empty]
  · let J : Finset ℕ := Finset.Icc 1 n
    have hJne : J.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hF_sup : sSup (F '' Icc 1 n) = J.sup' hJne F := by
      rw [← Finset.coe_Icc, ← J.sup'_eq_csSup_image hJne F]
    have hG_sup : sSup (G '' Icc 1 n) = J.sup' hJne G := by
      rw [← Finset.coe_Icc, ← J.sup'_eq_csSup_image hJne G]
    have hfin (k : ℕ) (hk : k ∈ J) : F k ≠ ∞ := by
      have hq := half_one_add_mem_Ioo (pow_mem_Ioo_of_mem_Ioo hρ₁ (Finset.mem_Icc.mp hk).1)
      exact binaryKL_ne_top_of_pos_of_lt_one _ hq.1 hq.2
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hJne F
    have hto : (sSup (F '' Icc 1 n)).toReal = sSup (G '' Icc 1 n) := by
      rw [hF_sup, hG_sup, hk₀_eq]; exact le_antisymm (Finset.le_sup' G hk₀)
        (Finset.sup'_le hJne G fun k hk ↦
          ENNReal.toReal_mono (hfin k₀ hk₀) (hk₀_eq ▸ Finset.le_sup' F hk))
    exact hto ▸ ENNReal.toReal_mono (by rw [hF_sup, hk₀_eq]; exact hfin k₀ hk₀) hle
private lemma sum_nonempty_fourierCoeff_sq {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    ∑ S ∈ Finset.univ.filter Finset.Nonempty, fourierCoeff f S ^ 2 = 1 - fourierCoeff f ∅ ^ 2 :=
  (cubeVar_eq_sum_fourierCoeff_sq f).symm.trans (by rw [hf.cubeVar_eq, fourierCoeff_empty])
private lemma sum_abs_fourierCoeff_mul_le {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    ∑ S ∈ Finset.univ.filter Finset.Nonempty, |fourierCoeff f S * fourierCoeff g S| ≤
      sqrt (1 - fourierCoeff f ∅ ^ 2) * sqrt (1 - fourierCoeff g ∅ ^ 2) := by
  refine (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans
    ((Real.sum_mul_le_sqrt_mul_sqrt _ (fun S ↦ |fourierCoeff f S|)
      (fun S ↦ |fourierCoeff g S|)).trans_eq ?_)
  simp_rw [sq_abs]; rw [sum_nonempty_fourierCoeff_sq hf, sum_nonempty_fourierCoeff_sq hg]
end LevelKAndHelpers

/-! ### Inner-Product Relative Entropy Inequality and Unbiased Optimality -/
section UnbiasedOptimality
/-- For unit vectors $a, b \in \mathbb{R}^m$ and $\mu, \nu \in (-1, 1)^m$, the binary KL divergence
between $(1 + \sum_i a_i b_i \mu_i) / 2$ and $(1 + \sum_i a_i b_i \nu_i) / 2$ is at most the
minimum of the $a_i^2$- and $b_i^2$-weighted coordinate binary KL divergences. -/
theorem innerProductBinaryKL_le_fin {m : ℕ} {a b μ ν : Fin m → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hb : ∑ i, b i ^ 2 = 1) (hμ : ∀ i, μ i ∈ Ioo (-1 : ℝ) 1) (hν : ∀ i, ν i ∈ Ioo (-1 : ℝ) 1) :
    binaryKL ⟨(1 + ∑ i, a i * b i * μ i) / 2,
        Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hμ)⟩
      ⟨(1 + ∑ i, a i * b i * ν i) / 2,
        Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hν)⟩ ≤
      min (∑ i, ENNReal.ofReal (a i ^ 2) *
          binaryKL ⟨(1 + μ i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩)
        (∑ i, ENNReal.ofReal (b i ^ 2) *
          binaryKL ⟨(1 + μ i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩) :=
  InformationTheory.innerProductBinaryKL_le ha hb hμ hν
/-- Real-valued inner-product binary relative entropy inequality on $\mathbb{R}^m$. -/
theorem toReal_innerProductBinaryKL_le_fin {m : ℕ} {a b μ ν : Fin m → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hb : ∑ i, b i ^ 2 = 1) (hμ : ∀ i, μ i ∈ Ioo (-1 : ℝ) 1) (hν : ∀ i, ν i ∈ Ioo (-1 : ℝ) 1) :
    (binaryKL ⟨(1 + ∑ i, a i * b i * μ i) / 2,
        Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hμ)⟩
      ⟨(1 + ∑ i, a i * b i * ν i) / 2,
        Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hν)⟩).toReal ≤
      min (∑ i, a i ^ 2 *
          (binaryKL ⟨(1 + μ i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩).toReal)
        (∑ i, b i ^ 2 *
          (binaryKL ⟨(1 + μ i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩).toReal) :=
  InformationTheory.toReal_innerProductBinaryKL_le ha hb hμ hν
private lemma cubeInner_noiseOp_eq_sum_nonempty_of_unbiased {n : ℕ} {f g : Ω[n] → ℝ}
    (hf0 : fourierCoeff f ∅ = 0) (ρ : ℝ) : cubeInner f (noiseOp ρ g) =
      ∑ S ∈ Finset.univ.filter Finset.Nonempty, fourierCoeff f S * fourierCoeff g S * ρ ^ S.card :=
  by
    have hcc := crossCorrCoeff_eq_sum f g ρ; rw [crossCorrCoeff_def, hf0, zero_mul, sub_zero] at hcc
    exact (show cubeInner f (noiseOp ρ g) = _ by linarith).trans
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Minimum weighted Fourier relative-entropy bound for unbiased Boolean-valued $f, g$. -/
theorem klDiv_unbiased_le_min_weighted {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0) :
    let hρ₀' := Ioo_subset_Icc_self hρ₀; let hρ₁' := Ioo_subset_Icc_self hρ₁
    let s : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
    klDiv (realOutputJointMeasure f g ρ₀ hρ₀') (realOutputJointMeasure f g ρ₁ hρ₁') ≤
      min (∑ S ∈ s, ENNReal.ofReal (fourierCoeff f S ^ 2) *
          binaryKL ⟨(1 + ρ₀ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₀' S.card⟩
            ⟨(1 + ρ₁ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₁' S.card⟩)
        (∑ S ∈ s, ENNReal.ofReal (fourierCoeff g S ^ 2) *
          binaryKL ⟨(1 + ρ₀ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₀' S.card⟩
            ⟨(1 + ρ₁ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₁' S.card⟩) := by
  intro hρ₀' hρ₁' s
  let a : ↥s → ℝ := fun S ↦ fourierCoeff f S.1; let b : ↥s → ℝ := fun S ↦ fourierCoeff g S.1
  let μ : ↥s → ℝ := fun S ↦ ρ₀ ^ S.1.card; let ν : ↥s → ℝ := fun S ↦ ρ₁ ^ S.1.card
  have ha : ∑ i : ↥s, a i ^ 2 = 1 := by
    rw [Finset.sum_coe_sort s (fun S ↦ fourierCoeff f S ^ 2), sum_nonempty_fourierCoeff_sq hf,
      hf0]; norm_num
  have hb : ∑ i : ↥s, b i ^ 2 = 1 := by
    rw [Finset.sum_coe_sort s (fun S ↦ fourierCoeff g S ^ 2), sum_nonempty_fourierCoeff_sq hg,
      hg0]; norm_num
  have hμ (i : ↥s) : μ i ∈ Ioo (-1 : ℝ) 1 :=
    pow_mem_Ioo_of_mem_Ioo hρ₀ (Finset.mem_filter.mp i.2).2.card_pos
  have hν (i : ↥s) : ν i ∈ Ioo (-1 : ℝ) 1 :=
    pow_mem_Ioo_of_mem_Ioo hρ₁ (Finset.mem_filter.mp i.2).2.card_pos
  rw [klDiv_realOutputJointMeasure_eq_of_unbiased hf hg hf0 hg0 ρ₀ ρ₁ hρ₀' hρ₁']
  refine (le_of_eq ?_).trans ((InformationTheory.innerProductBinaryKL_le ha hb hμ hν).trans_eq ?_)
  · congr 1 <;> refine Subtype.ext ?_ <;>
      simp only [cubeInner_noiseOp_eq_sum_nonempty_of_unbiased hf0, a, b, μ, ν] <;>
      exact congrArg (fun x ↦ (1 + x) / 2) (Finset.sum_coe_sort s _).symm
  · let B (S : Finset (Fin n)) :=
      binaryKL ⟨(1 + ρ₀ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₀' S.card⟩
        ⟨(1 + ρ₁ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₁' S.card⟩
    congr 1; exacts [Finset.sum_coe_sort s fun S ↦ ENNReal.ofReal (fourierCoeff f S ^ 2) * B S,
      Finset.sum_coe_sort s fun S ↦ ENNReal.ofReal (fourierCoeff g S ^ 2) * B S]
/-- Level-$k$ KL divergence upper bound for unbiased Boolean-valued $f, g$ on $(-1, 1)$. -/
theorem klDiv_unbiased_le {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0) :
    klDiv (realOutputJointMeasure f g ρ₀ (Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Ioo_subset_Icc_self hρ₁)) ≤ sSup ((fun k : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₁) k⟩) ''
        Icc 1 n) := by
  have hsum : ∑ S ∈ Finset.univ.filter Finset.Nonempty, fourierCoeff f S ^ 2 ≤ 1 := by
    rw [sum_nonempty_fourierCoeff_sq hf, hf0]; norm_num
  exact ((klDiv_unbiased_le_min_weighted hρ₀ hρ₁ hf hg hf0 hg0).trans (min_le_left _ _)).trans
    (sum_mul_binaryKL_le_sSup (fun _ _ ↦ sq_nonneg _) hsum
      (Ioo_subset_Icc_self hρ₀) (Ioo_subset_Icc_self hρ₁))
/-- Real-valued level-$k$ KL divergence upper bound for unbiased Boolean-valued $f, g$. -/
theorem toReal_klDiv_unbiased_le {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0) :
    (klDiv (realOutputJointMeasure f g ρ₀ (Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Ioo_subset_Icc_self hρ₁))).toReal ≤ sSup ((fun k : ℕ ↦
      (binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₁) k⟩).toReal) ''
        Icc 1 n) :=
  toReal_le_sSup_binaryKL_of_le (Ioo_subset_Icc_self hρ₀) hρ₁
    (klDiv_unbiased_le hρ₀ hρ₁ hf hg hf0 hg0)

/-- Signed joint-convexity upper bound for unbiased Boolean-valued $f, g$ on $(-1, 1)$, weighted by
$|\widehat{f}(S)\,\widehat{g}(S)|$. -/
theorem klDiv_unbiased_le_jointConvexity {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0) :
    let hρ₀' := Ioo_subset_Icc_self hρ₀; let hρ₁' := Ioo_subset_Icc_self hρ₁
    klDiv (realOutputJointMeasure f g ρ₀ hρ₀') (realOutputJointMeasure f g ρ₁ hρ₁') ≤
      ∑ S ∈ Finset.univ.filter Finset.Nonempty,
        ENNReal.ofReal |fourierCoeff f S * fourierCoeff g S| *
          binaryKL ⟨(1 + ρ₀ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₀' S.card⟩
            ⟨(1 + ρ₁ ^ S.card) / 2, half_one_add_pow_mem_unitInterval hρ₁' S.card⟩ := by
  intro hρ₀' hρ₁'
  have hc : ∑ S ∈ Finset.univ.filter Finset.Nonempty, |fourierCoeff f S * fourierCoeff g S| ≤ 1 :=
    by simpa [hf0, hg0] using sum_abs_fourierCoeff_mul_le hf hg
  rw [klDiv_realOutputJointMeasure_eq_of_unbiased hf hg hf0 hg0 ρ₀ ρ₁ hρ₀' hρ₁']
  refine (le_of_eq ?_).trans (binaryKL_signed_sum_le hc hρ₀' hρ₁')
  congr 1 <;> apply Subtype.ext <;> simp only [cubeInner_noiseOp_eq_sum_nonempty_of_unbiased hf0]
/-- Second proof of `klDiv_unbiased_le` directly from `klDiv_unbiased_le_jointConvexity`. -/
theorem klDiv_unbiased_le_of_jointConvexity {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0) :
    klDiv (realOutputJointMeasure f g ρ₀ (Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Ioo_subset_Icc_self hρ₁)) ≤ sSup ((fun k : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (Ioo_subset_Icc_self hρ₁) k⟩) ''
        Icc 1 n) := by
  have hc : ∑ S ∈ Finset.univ.filter Finset.Nonempty, |fourierCoeff f S * fourierCoeff g S| ≤ 1 :=
    by simpa [hf0, hg0] using sum_abs_fourierCoeff_mul_le hf hg
  exact (klDiv_unbiased_le_jointConvexity hρ₀ hρ₁ hf hg hf0 hg0).trans
    (sum_mul_binaryKL_le_sSup (fun _ _ ↦ abs_nonneg _) hc
      (Ioo_subset_Icc_self hρ₀) (Ioo_subset_Icc_self hρ₁))
end UnbiasedOptimality

/-! ### Biased $(\eta, \tau)$-Pair Reduction, Optimality, and Counterexamples -/
section BiasedOptimality
/-- Midpoint reduction for $(\eta, \tau)$-pairs ($\tau_0, \tau_1 \in [0, 1)$, $\eta \le 1 / 2$). -/
theorem etaTauPairKL_le_half {τ₀ τ₁ : unitInterval} (hτ₀ : (τ₀ : ℝ) < 1) (hτ₁ : (τ₁ : ℝ) < 1)
    {η : unitInterval} (hη : (η : ℝ) ≤ 1 / 2) :
    klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁) ≤
      klDiv (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₀)
        (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₁) := etaTauPairKL_le hτ₀ hτ₁ hη
/-- Real-valued midpoint reduction for $(\eta, \tau)$-pairs ($\tau_0, \tau_1 < 1$). -/
theorem toReal_etaTauPairKL_le_half {τ₀ τ₁ : unitInterval} (hτ₀ : (τ₀ : ℝ) < 1)
    (hτ₁ : (τ₁ : ℝ) < 1) {η : unitInterval} (hη : (η : ℝ) ≤ 1 / 2) :
    (klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁)).toReal ≤
      (klDiv (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₀)
        (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₁)).toReal := toReal_etaTauPairKL_le hτ₀ hτ₁ hη

/-- Extension of the $(\eta, \tau)$-pair distribution on $\mathrm{Bool} \times \mathrm{Bool}$ to
general real parameters $(\eta, \tau) \in \mathbb{R}^2$ (including $\tau < 0$). -/
def signedEtaTauMeasure (η τ : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal ((1 - η) ^ 2 + η * (1 - η) * τ) • Measure.dirac (true, true) +
    ENNReal.ofReal (η * (1 - η) * (1 - τ)) • Measure.dirac (true, false) +
    ENNReal.ofReal (η * (1 - η) * (1 - τ)) • Measure.dirac (false, true) +
    ENNReal.ofReal (η ^ 2 + η * (1 - η) * τ) • Measure.dirac (false, false)
/-- Definitional unfolding of `signedEtaTauMeasure`. -/
lemma signedEtaTauMeasure_def (η τ : ℝ) : signedEtaTauMeasure η τ =
    ENNReal.ofReal ((1 - η) ^ 2 + η * (1 - η) * τ) • Measure.dirac (true, true) +
      ENNReal.ofReal (η * (1 - η) * (1 - τ)) • Measure.dirac (true, false) +
      ENNReal.ofReal (η * (1 - η) * (1 - τ)) • Measure.dirac (false, true) +
      ENNReal.ofReal (η ^ 2 + η * (1 - η) * τ) • Measure.dirac (false, false) := rfl
/-- On $[0, 1]^2$, `signedEtaTauMeasure` agrees with `InformationTheory.etaTauPairMeasure`. -/
@[simp, grind =] theorem signedEtaTauMeasure_coe_eq (η τ : unitInterval) :
    signedEtaTauMeasure (η : ℝ) (τ : ℝ) = etaTauPairMeasure η τ := by
  refine Measure.ext_of_singleton fun b ↦ ?_; rw [signedEtaTauMeasure_def, etaTauPairMeasure_def,
    PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [etaTauPairPMF_true_true, etaTauPairPMF_true_false,
    etaTauPairPMF_false_true, etaTauPairPMF_false_false]
private lemma marginalNeg_mem_unitInterval {n : ℕ} {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    marginalNeg f ∈ unitInterval := by
  have hsq : fourierCoeff f ∅ ^ 2 ≤ 1 := by
    linarith [sum_nonempty_fourierCoeff_sq hf,
      Finset.sum_nonneg (s := Finset.univ.filter Finset.Nonempty) fun S _ ↦
        sq_nonneg (fourierCoeff f S)]
  obtain ⟨h1, h2⟩ := abs_le.mp (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq)
  rw [marginalNeg_def, fourierCoeff_empty]; exact ⟨by linarith, by linarith⟩
private lemma realOutputJointMeasure_eq_of_var_zero {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (hvar : 1 - fourierCoeff f ∅ ^ 2 = 0)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Icc (-1 : ℝ) 1) :
    realOutputJointMeasure f g ρ₀ hρ₀ = realOutputJointMeasure f g ρ₁ hρ₁ := by
  have hsum0 := (sum_nonempty_fourierCoeff_sq hf).trans hvar
  have hfS0 (S : Finset (Fin n)) (hS : S ∈ Finset.univ.filter Finset.Nonempty) :
      fourierCoeff f S = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 S hS)
  have hcc (ρ : ℝ) : crossCorrCoeff f g ρ = 0 := by
    rw [crossCorrCoeff_eq_sum, Finset.sum_eq_zero fun S hS ↦ by rw [hfS0 S hS]; ring, zero_div]
  have hpt (u v : Bool) : realOutputJointMeasure f g ρ₀ hρ₀ {(σ u, σ v)} =
      realOutputJointMeasure f g ρ₁ hρ₁ {(σ u, σ v)} := by
    rw [measure_singleton_eq_ofReal_real, measure_singleton_eq_ofReal_real,
      realOutputJointMeasure_real_singleton_boolSign hf hg ρ₀ hρ₀ u v,
      realOutputJointMeasure_real_singleton_boolSign hf hg ρ₁ hρ₁ u v, hcc ρ₀, hcc ρ₁]
  have h00 := hpt false false; have h01 := hpt false true
  have h10 := hpt true false; have h11 := hpt true true
  simp only [boolSign_false, boolSign_true] at h00 h01 h10 h11
  rw [realOutputJointMeasure_eq_four_dirac hf hg ρ₀ hρ₀,
    realOutputJointMeasure_eq_four_dirac hf hg ρ₁ hρ₁, h00, h01, h10, h11]
private lemma corr_ratio_lt_one {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (hmean : fourierCoeff f ∅ = fourierCoeff g ∅)
    (hvar_pos : 0 < 1 - fourierCoeff f ∅ ^ 2) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    (∑ S ∈ Finset.univ.filter Finset.Nonempty, fourierCoeff f S * fourierCoeff g S * ρ ^ S.card) /
      (1 - fourierCoeff f ∅ ^ 2) < 1 := by
  let s : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty; rw [div_lt_one hvar_pos]
  have hcs := sum_abs_fourierCoeff_mul_le hf hg; rw [← hmean, Real.mul_self_sqrt hvar_pos.le] at hcs
  have hle : ∑ S ∈ s, fourierCoeff f S * fourierCoeff g S * ρ ^ S.card ≤
      ∑ S ∈ s, |fourierCoeff f S * fourierCoeff g S| * ρ ^ S.card :=
    Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hρ.1 _)
  by_cases hall : ∀ S ∈ s, |fourierCoeff f S * fourierCoeff g S| = 0
  · linarith [Finset.sum_eq_zero (s := s) (f := fun S ↦ |fourierCoeff f S * fourierCoeff g S| *
      ρ ^ S.card) fun S hS ↦ by rw [hall S hS, zero_mul]]
  · push Not at hall; obtain ⟨S₀, hS₀, hne⟩ := hall
    have hpos : 0 < |fourierCoeff f S₀ * fourierCoeff g S₀| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have hpow_lt : ρ ^ S₀.card < 1 :=
      pow_lt_one₀ hρ.1 hρ.2 (Finset.mem_filter.mp hS₀).2.card_pos.ne'
    have hlt_sum : ∑ S ∈ s, |fourierCoeff f S * fourierCoeff g S| * ρ ^ S.card <
        ∑ S ∈ s, |fourierCoeff f S * fourierCoeff g S| :=
      Finset.sum_lt_sum (fun S _ ↦ mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ hρ.1 hρ.2.le)) ⟨S₀, hS₀, mul_lt_of_lt_one_right hpos hpow_lt⟩
    linarith
private lemma realOutputJointMeasure_eq_map_etaTauPairMeasure {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (hmean : fourierCoeff f ∅ = fourierCoeff g ∅)
    (hvar_pos : 0 < 1 - fourierCoeff f ∅ ^ 2) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (τ : unitInterval)
    (hτ : (τ : ℝ) = (∑ S ∈ Finset.univ.filter Finset.Nonempty,
      fourierCoeff f S * fourierCoeff g S * ρ ^ S.card) / (1 - fourierCoeff f ∅ ^ 2)) :
    realOutputJointMeasure f g ρ hρ =
      (etaTauPairMeasure ⟨marginalNeg f, marginalNeg_mem_unitInterval hf⟩ τ).map
        (fun b : Bool × Bool ↦ (σ (!b.1), σ (!b.2))) := by
  let η : unitInterval := ⟨marginalNeg f, marginalNeg_mem_unitInterval hf⟩
  let φ : Bool × Bool → ℝ × ℝ := fun b ↦ (σ (!b.1), σ (!b.2))
  have hφ : Measurable φ := measurable_of_finite φ
  have hcc : crossCorrCoeff f g ρ = (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ) := by
    rw [crossCorrCoeff_eq_sum, hτ, show (η : ℝ) * (1 - (η : ℝ)) = (1 - fourierCoeff f ∅ ^ 2) / 4 by
      change marginalNeg f * (1 - marginalNeg f) = _; rw [marginalNeg_def]; ring,
      Finset.sum_congr rfl fun S _ ↦ show ρ ^ S.card * fourierCoeff f S * fourierCoeff g S =
        fourierCoeff f S * fourierCoeff g S * ρ ^ S.card by ring]; field_simp [hvar_pos.ne']
  have hpos_eq : marginalPos f = 1 - (η : ℝ) := by
    change marginalPos f = 1 - marginalNeg f; rw [marginalPos_def, marginalNeg_def]; ring
  have hg_neg : marginalNeg g = (η : ℝ) := by simp [η, marginalNeg_def, hmean]
  have hg_pos : marginalPos g = 1 - (η : ℝ) := by
    rw [marginalPos_def, ← hmean, ← marginalPos_def, hpos_eq]
  have hpt (u v : Bool) : (realOutputJointMeasure f g ρ hρ) {(σ u, σ v)} =
      ENNReal.ofReal ((if u then (η : ℝ) else 1 - (η : ℝ)) * (if v then (η : ℝ) else 1 - (η : ℝ)) +
        σ u * σ v * ((η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ))) := by
    rw [measure_singleton_eq_ofReal_real,
      realOutputJointMeasure_real_singleton_boolSign hf hg ρ hρ u v, hpos_eq, hg_neg, hg_pos, hcc]
  have h00 := hpt false false; have h01 := hpt false true
  have h10 := hpt true false; have h11 := hpt true true
  simp only [boolSign_false, boolSign_true, Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
  rw [← signedEtaTauMeasure_coe_eq η τ, signedEtaTauMeasure_def,
    realOutputJointMeasure_eq_four_dirac hf hg ρ hρ, h00, h01, h10, h11]
  set e : ℝ := (η : ℝ); set t : ℝ := (τ : ℝ)
  rw [show (1 - e) * (1 - e) + 1 * 1 * (e * (1 - e) * t) = (1 - e) ^ 2 + e * (1 - e) * t by ring,
    show (1 - e) * e + 1 * -1 * (e * (1 - e) * t) = e * (1 - e) * (1 - t) by ring,
    show e * (1 - e) + -1 * 1 * (e * (1 - e) * t) = e * (1 - e) * (1 - t) by ring,
    show e * e + -1 * -1 * (e * (1 - e) * t) = e ^ 2 + e * (1 - e) * t by ring]
  simp only [Measure.map_add _ _ hφ, Measure.map_smul _ hφ.aemeasurable, Measure.map_dirac' hφ, φ,
    Bool.not_true, Bool.not_false, boolSign_false, boolSign_true]
/-- For $\rho_0, \rho_1 \in [0, 1)$ and Boolean-valued $f, g$ with $\widehat{f}(\emptyset) =
\widehat{g}(\emptyset)$ and nonnegative non-constant Fourier cross-correlations at $\rho_0, \rho_1$,
$D(P_{f(X^n) g(Y^n), \rho_0} \| P_{f(X^n) g(Y^n), \rho_1}) \le
\sup_{1 \le k \le n} d_{\mathrm{bin}}((1 + \rho_0^k)/2 \| (1 + \rho_1^k)/2)$. -/
theorem klDiv_biased_same_mean_nonneg_corr_le {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ico (0 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ico (0 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hmean : fourierCoeff f ∅ = fourierCoeff g ∅)
    (hcorr₀ : 0 ≤ ∑ S ∈ Finset.univ.filter Finset.Nonempty,
      fourierCoeff f S * fourierCoeff g S * ρ₀ ^ S.card)
    (hcorr₁ : 0 ≤ ∑ S ∈ Finset.univ.filter Finset.Nonempty,
      fourierCoeff f S * fourierCoeff g S * ρ₁ ^ S.card) :
    klDiv (realOutputJointMeasure f g ρ₀ (mem_Icc_of_mem_Ico hρ₀))
      (realOutputJointMeasure f g ρ₁ (mem_Icc_of_mem_Ico hρ₁)) ≤ sSup ((fun k : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₁) k⟩) ''
        Icc 1 n) := by
  wlog hη_half : marginalNeg f ≤ 1 / 2 generalizing f g
  · have hneg_bv {h : Ω[n] → ℝ} (hh : IsBoolValued h) : IsBoolValued (fun x ↦ -h x) := fun x ↦
      (hh x).elim (fun hx ↦ Or.inr (by simp [hx])) (fun hx ↦ Or.inl (by simp [hx]))
    have hη_half' : marginalNeg (fun x ↦ -f x) ≤ 1 / 2 := by
      rw [marginalNeg_def, fourierCoeff_neg]; rw [marginalNeg_def] at hη_half; linarith
    have hneg_map (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) : realOutputJointMeasure f g ρ hρ =
        (realOutputJointMeasure (fun x ↦ -f x) (fun y ↦ -g y) ρ hρ).map
          (Prod.map Neg.neg Neg.neg) := by
      symm; rw [realOutputJointMeasure_neg_neg, Measure.map_map
        (measurable_neg.prodMap measurable_neg) (measurable_neg.prodMap measurable_neg)]
      exact (congrArg (fun φ ↦ (realOutputJointMeasure f g ρ hρ).map φ)
        (by ext ⟨u, v⟩ <;> simp)).trans Measure.map_id
    rw [hneg_map ρ₀ (mem_Icc_of_mem_Ico hρ₀), hneg_map ρ₁ (mem_Icc_of_mem_Ico hρ₁)]
    exact (klDiv_map_le _ _ (measurable_neg.prodMap measurable_neg)).trans
      (this (hneg_bv hf) (hneg_bv hg) (by rw [fourierCoeff_neg, fourierCoeff_neg, hmean])
        (by simpa only [fourierCoeff_neg, neg_mul_neg] using hcorr₀)
        (by simpa only [fourierCoeff_neg, neg_mul_neg] using hcorr₁) hη_half')
  have hρ₀' := mem_Icc_of_mem_Ico hρ₀; have hρ₁' := mem_Icc_of_mem_Ico hρ₁
  have hvar_nn : 0 ≤ 1 - fourierCoeff f ∅ ^ 2 := by
    rw [← sum_nonempty_fourierCoeff_sq hf]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hvar_nn.eq_or_lt with hvar0 | hvar_pos
  · rw [realOutputJointMeasure_eq_of_var_zero hf hg hvar0.symm hρ₀' hρ₁', klDiv_self]; exact bot_le
  · let s : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
    have hτ₀_lt := corr_ratio_lt_one hf hg hmean hvar_pos hρ₀
    have hτ₁_lt := corr_ratio_lt_one hf hg hmean hvar_pos hρ₁
    let τ₀ : unitInterval := ⟨(∑ S ∈ s, fourierCoeff f S * fourierCoeff g S * ρ₀ ^ S.card) /
      (1 - fourierCoeff f ∅ ^ 2), ⟨div_nonneg hcorr₀ hvar_pos.le, hτ₀_lt.le⟩⟩
    let τ₁ : unitInterval := ⟨(∑ S ∈ s, fourierCoeff f S * fourierCoeff g S * ρ₁ ^ S.card) /
      (1 - fourierCoeff f ∅ ^ 2), ⟨div_nonneg hcorr₁ hvar_pos.le, hτ₁_lt.le⟩⟩
    let c (S : Finset (Fin n)) : ℝ :=
      fourierCoeff f S * fourierCoeff g S / (1 - fourierCoeff f ∅ ^ 2)
    have hc : ∑ S ∈ s, |c S| ≤ 1 := by
      have hcs := sum_abs_fourierCoeff_mul_le hf hg
      rw [← hmean, Real.mul_self_sqrt hvar_pos.le, ← div_le_one hvar_pos, Finset.sum_div] at hcs
      exact (le_of_eq (Finset.sum_congr rfl fun S _ ↦ by
        dsimp [c]; rw [abs_div, abs_of_pos hvar_pos])).trans hcs
    have hτ_eq (ρ : ℝ) : (∑ S ∈ s, fourierCoeff f S * fourierCoeff g S * ρ ^ S.card) /
        (1 - fourierCoeff f ∅ ^ 2) = ∑ S ∈ s, c S * ρ ^ S.card := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun S _ ↦ by dsimp [c]; ring
    rw [realOutputJointMeasure_eq_map_etaTauPairMeasure hf hg hmean hvar_pos hρ₀' τ₀ rfl,
      realOutputJointMeasure_eq_map_etaTauPairMeasure hf hg hmean hvar_pos hρ₁' τ₁ rfl]
    refine (klDiv_map_le _ _ (measurable_of_finite _)).trans
      ((etaTauPairKL_le hτ₀_lt hτ₁_lt hη_half).trans ?_); rw [klDiv_etaTauPairMeasure_half τ₀ τ₁]
    refine (le_of_eq ?_).trans ((binaryKL_signed_sum_le hc hρ₀' hρ₁').trans
      (sum_mul_binaryKL_le_sSup (fun _ _ ↦ abs_nonneg _) hc hρ₀' hρ₁'))
    congr 1 <;> exact Subtype.ext (by dsimp only [τ₀, τ₁]; rw [hτ_eq])

/-- Level-$k$ KL divergence upper bound for $(f, f)$ across all Boolean-valued $f$ on $[0, 1)$. -/
theorem klDiv_biased_self_le {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ico (0 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ico (0 : ℝ) 1) {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    klDiv (realOutputJointMeasure f f ρ₀ (mem_Icc_of_mem_Ico hρ₀))
      (realOutputJointMeasure f f ρ₁ (mem_Icc_of_mem_Ico hρ₁)) ≤ sSup ((fun k : ℕ ↦ binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₁) k⟩) ''
        Icc 1 n) :=
  klDiv_biased_same_mean_nonneg_corr_le hρ₀ hρ₁ hf hf rfl
    (Finset.sum_nonneg fun S _ ↦ mul_nonneg (mul_self_nonneg _) (pow_nonneg hρ₀.1 S.card))
    (Finset.sum_nonneg fun S _ ↦ mul_nonneg (mul_self_nonneg _) (pow_nonneg hρ₁.1 S.card))
/-- Real-valued level-$k$ KL divergence upper bound for $(f, f)$ at $\rho_0, \rho_1 \in [0, 1)$. -/
theorem toReal_klDiv_biased_self_le {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ico (0 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ico (0 : ℝ) 1) {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    (klDiv (realOutputJointMeasure f f ρ₀ (mem_Icc_of_mem_Ico hρ₀))
      (realOutputJointMeasure f f ρ₁ (mem_Icc_of_mem_Ico hρ₁))).toReal ≤ sSup ((fun k : ℕ ↦
      (binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₁) k⟩).toReal) ''
        Icc 1 n) :=
  toReal_le_sSup_binaryKL_of_le (mem_Icc_of_mem_Ico hρ₀) ⟨by linarith [hρ₁.1], hρ₁.2⟩
    (klDiv_biased_self_le hρ₀ hρ₁ hf)

/-- Level-$k$ KL divergence upper bound for $(f, -f)$ across all Boolean-valued $f$ on $[0, 1)$. -/
theorem klDiv_biased_neg_le {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ico (0 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ico (0 : ℝ) 1) {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    klDiv (realOutputJointMeasure f (fun y ↦ -f y) ρ₀ (mem_Icc_of_mem_Ico hρ₀))
      (realOutputJointMeasure f (fun y ↦ -f y) ρ₁ (mem_Icc_of_mem_Ico hρ₁)) ≤ sSup ((fun k : ℕ ↦
      binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₁) k⟩) ''
        Icc 1 n) := by
  have hmap (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) : realOutputJointMeasure f (fun y ↦ -f y) ρ hρ =
      (realOutputJointMeasure f f ρ hρ).map (Prod.map id Neg.neg) := by
    rw [realOutputJointMeasure_def, realOutputJointMeasure_def,
      Measure.map_map (measurable_id.prodMap measurable_neg) (measurable_of_finite _)]; rfl
  rw [hmap ρ₀ (mem_Icc_of_mem_Ico hρ₀), hmap ρ₁ (mem_Icc_of_mem_Ico hρ₁)]
  exact (klDiv_map_le _ _ (measurable_id.prodMap measurable_neg)).trans
    (klDiv_biased_self_le hρ₀ hρ₁ hf)
/-- Real-valued level-$k$ KL divergence upper bound for $(f, -f)$ at $\rho_0, \rho_1 \in [0, 1)$. -/
theorem toReal_klDiv_biased_neg_le {n : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ico (0 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ico (0 : ℝ) 1) {f : Ω[n] → ℝ} (hf : IsBoolValued f) :
    (klDiv (realOutputJointMeasure f (fun y ↦ -f y) ρ₀ (mem_Icc_of_mem_Ico hρ₀))
      (realOutputJointMeasure f (fun y ↦ -f y) ρ₁ (mem_Icc_of_mem_Ico hρ₁))).toReal ≤
      sSup ((fun k : ℕ ↦ (binaryKL
      ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₀) k⟩
      ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval (mem_Icc_of_mem_Ico hρ₁) k⟩).toReal) ''
        Icc 1 n) :=
  toReal_le_sSup_binaryKL_of_le (mem_Icc_of_mem_Ico hρ₀) ⟨by linarith [hρ₁.1], hρ₁.2⟩
    (klDiv_biased_neg_le hρ₀ hρ₁ hf)

/-! #### Negative-Correlation Counterexamples for Signed $(\eta, \tau)$-Pair Measures -/
/-- Whenever the $(\eta, \tau)$-corner weights are nonnegative, `signedEtaTauMeasure η τ` is a
probability measure on $\mathrm{Bool} \times \mathrm{Bool}$. -/
theorem isProbabilityMeasure_signedEtaTauMeasure {η τ : ℝ}
    (htt : 0 ≤ (1 - η) ^ 2 + η * (1 - η) * τ) (htf : 0 ≤ η * (1 - η) * (1 - τ))
    (hff : 0 ≤ η ^ 2 + η * (1 - η) * τ) : IsProbabilityMeasure (signedEtaTauMeasure η τ) := by
  refine ⟨?_⟩; rw [signedEtaTauMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add htt htf, ← ENNReal.ofReal_add (add_nonneg htt htf) htf,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg htt htf) htf) hff,
    show (1 - η) ^ 2 + η * (1 - η) * τ + η * (1 - η) * (1 - τ) +
      η * (1 - η) * (1 - τ) + (η ^ 2 + η * (1 - η) * τ) = 1 by ring, ENNReal.ofReal_one]
private lemma klDiv_signedEtaTauMeasure_eq_of_pos {η τ₀ τ₁ : ℝ}
    (htt₀ : 0 ≤ (1 - η) ^ 2 + η * (1 - η) * τ₀ := by norm_num)
    (htf₀ : 0 ≤ η * (1 - η) * (1 - τ₀) := by norm_num)
    (hff₀ : 0 ≤ η ^ 2 + η * (1 - η) * τ₀ := by norm_num)
    (htt₁ : 0 < (1 - η) ^ 2 + η * (1 - η) * τ₁ := by norm_num)
    (htf₁ : 0 < η * (1 - η) * (1 - τ₁) := by norm_num)
    (hff₁ : 0 < η ^ 2 + η * (1 - η) * τ₁ := by norm_num) :
    klDiv (signedEtaTauMeasure η τ₀) (signedEtaTauMeasure η τ₁) = ENNReal.ofReal
      (((1 - η) ^ 2 + η * (1 - η) * τ₀) *
          log (((1 - η) ^ 2 + η * (1 - η) * τ₀) / ((1 - η) ^ 2 + η * (1 - η) * τ₁)) +
        2 * (η * (1 - η) * (1 - τ₀)) * log ((η * (1 - η) * (1 - τ₀)) / (η * (1 - η) * (1 - τ₁))) +
        (η ^ 2 + η * (1 - η) * τ₀) *
          log ((η ^ 2 + η * (1 - η) * τ₀) / (η ^ 2 + η * (1 - η) * τ₁))) := by
  have _ := isProbabilityMeasure_signedEtaTauMeasure htt₀ htf₀ hff₀
  have _ := isProbabilityMeasure_signedEtaTauMeasure htt₁.le htf₁.le hff₁.le
  have hν_ne : ∀ b : Bool × Bool, signedEtaTauMeasure η τ₁ {b} ≠ 0 := by
    rintro ⟨_ | _, _ | _⟩ <;> rw [signedEtaTauMeasure_def] <;> simp [htt₁, htf₁, hff₁]
  have hr (t : ℝ) (h1 : 0 ≤ (1 - η) ^ 2 + η * (1 - η) * t)
      (h2 : 0 ≤ η * (1 - η) * (1 - t)) (h3 : 0 ≤ η ^ 2 + η * (1 - η) * t) (u v : Bool) :
      (signedEtaTauMeasure η t).real {(u, v)} =
        if u then (if v then (1 - η) ^ 2 + η * (1 - η) * t else η * (1 - η) * (1 - t))
        else (if v then η * (1 - η) * (1 - t) else η ^ 2 + η * (1 - η) * t) := by
    rcases u with _ | _ <;> rcases v with _ | _ <;> rw [Measure.real, signedEtaTauMeasure_def] <;>
      simp [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h3]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ,
    Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool, hr τ₀ htt₀ htf₀ hff₀,
    hr τ₁ htt₁.le htf₁.le hff₁.le]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ring
private lemma sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) / a ≤ log (a / b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [show b / a = (a / b)⁻¹ from (inv_div a b).symm, Real.log_inv, inv_div] at h
  linarith [show 1 - b / a = (a - b) / a by field_simp [ha.ne']]
/-- Counterexample for $\tau_0 < 0$: at $(\eta, \tau_0, \tau_1) = (1/4, -1/4, 0)$, all four
distributions are probability measures, yet $D(P_{1/2, -1/4} \| P_{1/2, 0}) <
D(P_{1/4, -1/4} \| P_{1/4, 0})$. -/
theorem klDiv_signedEtaTauMeasure_half_lt_of_neg_left :
    IsProbabilityMeasure (signedEtaTauMeasure (1 / 4) (-1 / 4)) ∧
      IsProbabilityMeasure (signedEtaTauMeasure (1 / 4) 0) ∧
      IsProbabilityMeasure (signedEtaTauMeasure (1 / 2) (-1 / 4)) ∧
      IsProbabilityMeasure (signedEtaTauMeasure (1 / 2) 0) ∧
      klDiv (signedEtaTauMeasure (1 / 2) (-1 / 4)) (signedEtaTauMeasure (1 / 2) 0) <
        klDiv (signedEtaTauMeasure (1 / 4) (-1 / 4)) (signedEtaTauMeasure (1 / 4) 0) := by
  iterate 4 refine ⟨isProbabilityMeasure_signedEtaTauMeasure (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  rw [klDiv_signedEtaTauMeasure_eq_of_pos, klDiv_signedEtaTauMeasure_eq_of_pos]; norm_num only
  set v_half : ℝ := 3 / 16 * log (3 / 4) + 5 / 8 * log (5 / 4) + 3 / 16 * log (3 / 4)
  set v_quarter : ℝ := 33 / 64 * log (11 / 12) + 15 / 32 * log (5 / 4) + 1 / 64 * log (1 / 4)
  have hv_half_nn : 0 ≤ v_half := by
    dsimp [v_half]; linarith [sub_div_le_log_div (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 4), sub_div_le_log_div (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 4)]
  have hdiff_eq : 64 * (v_quarter - v_half) = 11 * log (1331 / 1215) + log (5 / 9) := by
    have h1 : log (1331 / 1215) = 3 * log (11 / 12) + 2 * log (4 / 3) + log (4 / 5) := by
      rw [show (1331 / 1215 : ℝ) = (11 / 12) ^ 3 * (4 / 3) ^ 2 * (4 / 5) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]; norm_num
    have h2 : log (5 / 9) = 2 * log (4 / 3) + log (5 / 4) + log (1 / 4) := by
      rw [show (5 / 9 : ℝ) = (4 / 3) ^ 2 * (5 / 4) * (1 / 4) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]; norm_num
    dsimp [v_quarter, v_half]; rw [h1, h2, show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num,
      show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv, Real.log_inv]; ring
  have hl_59 : -(7 / 10) ≤ log (5 / 9) := by
    have hp : log (5 / 9) = -(log (6 / 5) + log (3 / 2)) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv,
        show ((6 / 5 : ℝ) * (3 / 2))⁻¹ = 5 / 9 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hlt : v_half < v_quarter := by
    linarith [sub_div_le_log_div (by norm_num : (0 : ℝ) < 1331) (by norm_num : (0 : ℝ) < 1215)]
  exact (ENNReal.ofReal_lt_ofReal_iff (hv_half_nn.trans_lt hlt)).mpr hlt
/-- Violation of the midpoint $(\eta, \tau)$-pair inequality at $(1/4, -1/4, 0)$. -/
theorem not_klDiv_signedEtaTauMeasure_le_half_of_neg_left :
    ¬ klDiv (signedEtaTauMeasure (1 / 4) (-1 / 4)) (signedEtaTauMeasure (1 / 4) 0) ≤
        klDiv (signedEtaTauMeasure (1 / 2) (-1 / 4)) (signedEtaTauMeasure (1 / 2) 0) :=
  not_le_of_gt klDiv_signedEtaTauMeasure_half_lt_of_neg_left.2.2.2.2

/-- Counterexample for $\tau_1 < 0$: at $(\eta, \tau_0, \tau_1) = (1/4, 0, -1/4)$, all four
distributions are probability measures, yet $D(P_{1/2, 0} \| P_{1/2, -1/4}) <
D(P_{1/4, 0} \| P_{1/4, -1/4})$. -/
theorem klDiv_signedEtaTauMeasure_half_lt_of_neg_right :
    IsProbabilityMeasure (signedEtaTauMeasure (1 / 4) 0) ∧
      IsProbabilityMeasure (signedEtaTauMeasure (1 / 4) (-1 / 4)) ∧
      IsProbabilityMeasure (signedEtaTauMeasure (1 / 2) 0) ∧
      IsProbabilityMeasure (signedEtaTauMeasure (1 / 2) (-1 / 4)) ∧
      klDiv (signedEtaTauMeasure (1 / 2) 0) (signedEtaTauMeasure (1 / 2) (-1 / 4)) <
        klDiv (signedEtaTauMeasure (1 / 4) 0) (signedEtaTauMeasure (1 / 4) (-1 / 4)) := by
  iterate 4 refine ⟨isProbabilityMeasure_signedEtaTauMeasure (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  rw [klDiv_signedEtaTauMeasure_eq_of_pos, klDiv_signedEtaTauMeasure_eq_of_pos]; norm_num only
  set v_half : ℝ := 1 / 4 * log (4 / 3) + 1 / 2 * log (4 / 5) + 1 / 4 * log (4 / 3)
  set v_quarter : ℝ := 9 / 16 * log (12 / 11) + 3 / 8 * log (4 / 5) + 1 / 16 * log 4
  have hv_half_pos : 0 < v_half := by
    rw [show v_half = 1 / 2 * log (16 / 15) by dsimp [v_half]; rw [show (16 / 15 : ℝ) =
      (4 / 3) * (4 / 5) by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hdiff_eq : 64 * (v_quarter - v_half) =
      36 * log (12 / 11) + 8 * log (5 / 4) + 4 * log (81 / 64) - 16 * log (4 / 3) := by
    have hlog4 : log 4 = 4 * log (4 / 3) + log (81 / 64) := by
      rw [show (4 : ℝ) = (4 / 3) ^ 4 * (81 / 64) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    dsimp [v_quarter, v_half]
    rw [hlog4, show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]; ring
  have hlt : v_half < v_quarter := by
    linarith [sub_div_le_log_div (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 11),
      sub_div_le_log_div (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4),
      sub_div_le_log_div (by norm_num : (0 : ℝ) < 81) (by norm_num : (0 : ℝ) < 64),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  exact (ENNReal.ofReal_lt_ofReal_iff (hv_half_pos.trans hlt)).mpr hlt
/-- Violation of the midpoint $(\eta, \tau)$-pair inequality at $(1/4, 0, -1/4)$. -/
theorem not_klDiv_signedEtaTauMeasure_le_half_of_neg_right :
    ¬ klDiv (signedEtaTauMeasure (1 / 4) 0) (signedEtaTauMeasure (1 / 4) (-1 / 4)) ≤
        klDiv (signedEtaTauMeasure (1 / 2) 0) (signedEtaTauMeasure (1 / 2) (-1 / 4)) :=
  not_le_of_gt klDiv_signedEtaTauMeasure_half_lt_of_neg_right.2.2.2.2
end BiasedOptimality

/-! ### Local Optimality of Level-$k$ Boolean Functions -/
section LocalOptimality
/-- Level fiber $\mathcal{Y}_{f, z} := \{y \in \{0, 1\}^n : f(y) = z\}$ of $f$ at $z$. -/
def levelFiber {n : ℕ} (f : Ω[n] → ℝ) (z : ℝ) : Finset Ω[n] := by
  classical exact Finset.univ.filter (fun y ↦ f y = z)
/-- Definitional unfolding of `levelFiber`. -/
lemma levelFiber_def {n : ℕ} (f : Ω[n] → ℝ) (z : ℝ) :
    levelFiber f z = (by classical exact Finset.univ.filter (fun y ↦ f y = z)) := rfl
/-- Membership in `levelFiber f z` holds iff $f(y) = z$. -/
@[simp, grind =] lemma mem_levelFiber {n : ℕ} (f : Ω[n] → ℝ) (z : ℝ) (y : Ω[n]) :
    y ∈ levelFiber f z ↔ f y = z := by classical simp [levelFiber_def]

/-- Conditional transition Markov kernel $K(v \mid z)$ mapping $z \in \mathbb{R}$ to the uniform
pushforward of $g$ over $\mathcal{Y}_{f, z}$ when nonempty, and $\delta_1$ otherwise. -/
def localOptKernel {n : ℕ} (f g : Ω[n] → ℝ) : Kernel ℝ ℝ where
  toFun z := if (levelFiber f z).Nonempty then
      ((levelFiber f z).card : ℝ≥0∞)⁻¹ • ∑ y ∈ levelFiber f z, Measure.dirac (g y)
    else Measure.dirac 1
  measurable' := by
    classical refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hconst : ∀ (F : Finset ℝ) (φ : ℝ → ℝ≥0∞) (c : ℝ≥0∞),
        (∀ z, z ∉ F → φ z = c) → Measurable φ := fun F ↦ by
      induction F using Finset.induction with
      | empty => exact fun φ c hφ ↦
          (show φ = fun _ ↦ c from funext fun z ↦ hφ z (by simp)) ▸ measurable_const
      | insert a F _ ih =>
        intro φ c hφ
        have hφ' : Measurable (fun z ↦ if z = a then c else φ z) := ih _ c fun z hz ↦ by
          split_ifs with hza <;> [rfl; exact hφ z (by simp [hza, hz])]
        rw [show φ = fun z ↦ if z ∈ ({a} : Set ℝ) then φ a else (if z = a then c else φ z) from
          funext fun z ↦ by by_cases hza : z = a <;> simp [hza]]
        exact Measurable.ite (measurableSet_singleton a) measurable_const hφ'
    refine hconst (Finset.univ.image f) _ (Measure.dirac 1 s) fun z hz ↦ ?_
    simp [show ¬ (levelFiber f z).Nonempty from fun ⟨y, hy⟩ ↦
      hz (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, (mem_levelFiber f z y).mp hy⟩)]
/-- Definitional unfolding of `localOptKernel`. -/
lemma localOptKernel_def {n : ℕ} (f g : Ω[n] → ℝ) : localOptKernel f g =
    { toFun := fun z ↦ if (levelFiber f z).Nonempty then
          ((levelFiber f z).card : ℝ≥0∞)⁻¹ • ∑ y ∈ levelFiber f z, Measure.dirac (g y)
        else Measure.dirac 1
      measurable' := (localOptKernel f g).measurable } := rfl
/-- Pointwise evaluation of `localOptKernel f g` at $z \in \mathbb{R}$. -/
@[simp, grind =] lemma localOptKernel_apply {n : ℕ} (f g : Ω[n] → ℝ) (z : ℝ) :
    localOptKernel f g z = if (levelFiber f z).Nonempty then
        ((levelFiber f z).card : ℝ≥0∞)⁻¹ • ∑ y ∈ levelFiber f z, Measure.dirac (g y)
      else Measure.dirac 1 := rfl
/-- `localOptKernel f g` is a Markov kernel on $\mathbb{R}$. -/
instance instIsMarkovKernelLocalOptKernel {n : ℕ} (f g : Ω[n] → ℝ) :
    IsMarkovKernel (localOptKernel f g) := by
  refine ⟨fun z ↦ ⟨?_⟩⟩; rw [localOptKernel_apply]; split_ifs with hne
  · rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hne.card_pos.ne') (ENNReal.natCast_ne_top _)
  · simp
private lemma noiseOp_eq_pow_mul_of_isLevelK {n k : ℕ} {f : Ω[n] → ℝ}
    (hfk : IsLevelK k f) (ρ : ℝ) (y : Ω[n]) : noiseOp ρ f y = ρ ^ k * f y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [noiseOp_def, fourier_inversion f y, pow_zero, one_mul]; exact Finset.sum_congr rfl fun S _ ↦
      by by_cases h0 : S.card = 0 <;> [rw [h0]; rw [hfk S h0]] <;> ring
  · exact congrFun (hfk.noiseOp_eq_of_pos hk ρ) y
private lemma realOutputJointMeasure_real_singleton_eq_sum_oneFun {n : ℕ}
    (f g : Ω[n] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) (u v : Bool) :
    (realOutputJointMeasure f g ρ hρ).real {(σ u, σ v)} =
      ∑ y : Ω[n], if g y = σ v then (oneFunJointMeasure f ρ hρ).real {(σ u, y)} else 0 := by
  classical
  have hmap : realOutputJointMeasure f g ρ hρ = (oneFunJointMeasure f ρ hρ).map (Prod.map id g) :=
    by rw [realOutputJointMeasure_def, oneFunJointMeasure_def,
      Measure.map_map (measurable_id.prodMap (measurable_of_finite g)) (measurable_of_finite _)]
       rfl
  rw [hmap, map_measureReal_apply (measurable_id.prodMap (measurable_of_finite g))
    (measurableSet_singleton _), show Prod.map (id : ℝ → ℝ) g ⁻¹' {(σ u, σ v)} =
      ⋃ y ∈ Finset.univ.filter (fun y : Ω[n] ↦ g y = σ v), {(σ u, y)} by
      ext ⟨z, y⟩; simp [Prod.map_apply], measureReal_biUnion_finset
      (fun y₁ _ y₂ _ hne ↦ disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).2)
      (fun _ _ ↦ measurableSet_singleton _), ← Finset.sum_filter]
private lemma dirac_prod_finset_sum_dirac {n : ℕ} (a : ℝ) (F : Finset Ω[n]) (g : Ω[n] → ℝ) :
    (Measure.dirac a).prod (∑ y ∈ F, Measure.dirac (g y)) = ∑ y ∈ F, Measure.dirac (a, g y) := by
  classical rw [Measure.dirac_prod]; induction F using Finset.induction with
  | empty => simp
  | insert y F hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, Measure.map_add _ _ measurable_prodMk_left,
      Measure.map_dirac' measurable_prodMk_left, ih]

/-- Markov-chain factorization $(\mathrm{id} \parallel_k K_{f, g}) \circ_m P_{f(X^n) f(Y^n), \rho}
= P_{f(X^n) g(Y^n), \rho}$ for level-$k$ Boolean-valued $f$ and any Boolean-valued $g$. -/
theorem parallelComp_localOptKernel_comp_realOutputJointMeasure {n k : ℕ}
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hfk : IsLevelK k f) (hg : IsBoolValued g)
    (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (Kernel.id ∥ₖ localOptKernel f g) ∘ₘ realOutputJointMeasure f f ρ hρ =
      realOutputJointMeasure f g ρ hρ := by
  classical
  let c (u w : Bool) : ℝ := ((2 : ℝ) ^ n)⁻¹ * ((1 + σ u * (ρ ^ k * σ w)) / 2)
  have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
  have hc_nn (u w : Bool) : 0 ≤ c u w := by
    refine mul_nonneg (by positivity) ?_
    have hpow : |ρ ^ k| ≤ 1 := abs_le.mpr (pow_mem_Icc_of_mem_Icc hρ k)
    have hσ : |σ u * (ρ ^ k * σ w)| ≤ 1 := by
      rcases boolSign_eq_one_or_neg_one u with hu | hu <;>
        rcases boolSign_eq_one_or_neg_one w with hw | hw <;> rw [hu, hw] <;> simpa using hpow
    linarith [(abs_le.mp hσ).1]
  have hsum_dirac (h : Ω[n] → ℝ) (hh : IsBoolValued h) : realOutputJointMeasure f h ρ hρ =
      ∑ u : Bool, ∑ v : Bool,
        (realOutputJointMeasure f h ρ hρ) {(σ u, σ v)} • Measure.dirac (σ u, σ v) := by
    conv_lhs => rw [realOutputJointMeasure_eq_four_dirac hf hh ρ hρ]
    simp only [Fintype.sum_bool, boolSign_false, boolSign_true]; ac_rfl
  have hjoint (h : Ω[n] → ℝ) (u v : Bool) : (realOutputJointMeasure f h ρ hρ) {(σ u, σ v)} =
      ∑ w : Bool, ENNReal.ofReal (c u w) *
        ((Finset.univ.filter (fun y ↦ f y = σ w ∧ h y = σ v)).card : ℝ≥0∞) := by
    rw [measure_singleton_eq_ofReal_real,
      realOutputJointMeasure_real_singleton_eq_sum_oneFun f h ρ hρ u v]
    have hterm (y : Ω[n]) : (if h y = σ v then (oneFunJointMeasure f ρ hρ).real {(σ u, y)} else 0) =
        (if f y = 1 ∧ h y = σ v then c u false else 0) +
          (if f y = -1 ∧ h y = σ v then c u true else 0) := by
      rw [oneFunJointMeasure_real_singleton hf ρ hρ u y, Fintype.card_fin,
        noiseOp_eq_pow_mul_of_isLevelK hfk ρ y]
      rcases hf y with hy | hy <;> by_cases hhy : h y = σ v <;>
        simp [c, hy, hhy, boolSign_false, boolSign_true, h1m1, h1m1.symm]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm _ (c u _), Fintype.sum_bool, boolSign_false, boolSign_true]
    rw [ENNReal.ofReal_add (mul_nonneg (hc_nn u false) (Nat.cast_nonneg _))
      (mul_nonneg (hc_nn u true) (Nat.cast_nonneg _)), ENNReal.ofReal_mul (hc_nn u false),
      ENNReal.ofReal_mul (hc_nn u true), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact add_comm _ _
  have hself (u w : Bool) : (realOutputJointMeasure f f ρ hρ) {(σ u, σ w)} =
      ENNReal.ofReal (c u w) * ((levelFiber f (σ w)).card : ℝ≥0∞) := by
    have hdisj {a b : ℝ} (h : a ≠ b) (x : ℝ) : ¬(x = a ∧ x = b) := fun ⟨h1, h2⟩ ↦ h (h1 ▸ h2)
    rw [hjoint f u w, Fintype.sum_bool]; rcases w with _ | _ <;>
      simp [levelFiber_def, boolSign_false, boolSign_true, hdisj h1m1, hdisj h1m1.symm]
  have hpiece (u w : Bool) : (realOutputJointMeasure f f ρ hρ) {(σ u, σ w)} •
        ((Kernel.id ∥ₖ localOptKernel f g) (σ u, σ w)) = ∑ v : Bool, (ENNReal.ofReal (c u w) *
        ((Finset.univ.filter (fun y ↦ f y = σ w ∧ g y = σ v)).card : ℝ≥0∞)) •
          Measure.dirac (σ u, σ v) := by
    rw [hself u w, Kernel.parallelComp_apply, Kernel.id_apply]
    change _ • (Measure.dirac (σ u)).prod (localOptKernel f g (σ w)) = _; rw [localOptKernel_apply]
    have hsplit : (∑ y ∈ levelFiber f (σ w), Measure.dirac (σ u, g y)) = ∑ v : Bool,
        ((Finset.univ.filter (fun y ↦ f y = σ w ∧ g y = σ v)).card : ℝ≥0∞) •
          Measure.dirac (σ u, σ v) := by
      ext s _; rw [finset_sum_measure_apply, finset_sum_measure_apply]
      simp only [Fintype.sum_bool, boolSign_false, boolSign_true, smul_apply, smul_eq_mul]
      have hy : ∀ y ∈ levelFiber f (σ w), Measure.dirac (σ u, g y) s =
          (if g y = 1 then Measure.dirac (σ u, 1) s else 0) +
            (if g y = -1 then Measure.dirac (σ u, -1) s else 0) := fun y _ ↦ by
        rcases hg y with hgy | hgy <;> rw [hgy] <;> simp [h1m1, h1m1.symm]
      rw [Finset.sum_congr rfl hy, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        levelFiber_def, Finset.filter_filter, Finset.filter_filter, Finset.sum_const,
        Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; exact add_comm _ _
    split_ifs with hne
    · have hc0 : ((levelFiber f (σ w)).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
      rw [Measure.dirac_prod, Measure.map_smul _ measurable_prodMk_left.aemeasurable,
        ← Measure.dirac_prod, dirac_prod_finset_sum_dirac, smul_smul, mul_assoc,
        ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), mul_one, hsplit, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul]
    · have hemp : levelFiber f (σ w) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hsub0 (v : Bool) : Finset.univ.filter (fun y ↦ f y = σ w ∧ g y = σ v) = ∅ := by
        rw [← Finset.filter_filter, ← levelFiber_def, hemp]; simp
      simp [hemp, hsub0]
  rw [hsum_dirac f hf, hsum_dirac g hg]
  simp only [Fintype.sum_bool, Measure.comp_add, Measure.comp_smul,
    Measure.dirac_bind (Kernel.measurable _), hpiece, hjoint g]
  ext s _; simp only [add_apply, smul_apply, smul_eq_mul, add_mul]; ac_rfl

/-- Local optimality of level-$k$ Boolean-valued functions for $\rho_0, \rho_1 \in (-1, 1)$. -/
theorem klDiv_le_self_of_isLevelK {n k : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hfk : IsLevelK k f)
    (hg : IsBoolValued g) :
    klDiv (realOutputJointMeasure f g ρ₀ (Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Ioo_subset_Icc_self hρ₁)) ≤
      klDiv (realOutputJointMeasure f f ρ₀ (Ioo_subset_Icc_self hρ₀))
        (realOutputJointMeasure f f ρ₁ (Ioo_subset_Icc_self hρ₁)) := by
  rw [← parallelComp_localOptKernel_comp_realOutputJointMeasure hf hfk hg ρ₀
      (Ioo_subset_Icc_self hρ₀),
    ← parallelComp_localOptKernel_comp_realOutputJointMeasure hf hfk hg ρ₁
      (Ioo_subset_Icc_self hρ₁)]
  exact klDiv_comp_right_le _ _ (Kernel.id ∥ₖ localOptKernel f g)
/-- Real-valued local optimality of level-$k$ Boolean-valued functions on $(-1, 1)$. -/
theorem toReal_klDiv_le_self_of_isLevelK {n k : ℕ} {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Ioo (-1 : ℝ) 1) {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hfk : IsLevelK k f)
    (hg : IsBoolValued g) :
    (klDiv (realOutputJointMeasure f g ρ₀ (Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Ioo_subset_Icc_self hρ₁))).toReal ≤
      (klDiv (realOutputJointMeasure f f ρ₀ (Ioo_subset_Icc_self hρ₀))
        (realOutputJointMeasure f f ρ₁ (Ioo_subset_Icc_self hρ₁))).toReal := by
  have hfin : klDiv (realOutputJointMeasure f f ρ₀ (Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f f ρ₁ (Ioo_subset_Icc_self hρ₁)) ≠ ∞ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hvar0 : 1 - fourierCoeff f ∅ ^ 2 = 0 := by
        have h := sum_nonempty_fourierCoeff_sq hf
        have h0 : ∑ S ∈ Finset.univ.filter Finset.Nonempty, fourierCoeff f S ^ 2 = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by
            rw [hfk S (Finset.mem_filter.mp hS).2.card_pos.ne', zero_pow two_ne_zero]
        linarith
      rw [realOutputJointMeasure_eq_of_var_zero hf hf hvar0
        (Ioo_subset_Icc_self hρ₀) (Ioo_subset_Icc_self hρ₁), klDiv_self]; exact ENNReal.zero_ne_top
    · rw [klDiv_realOutputJointMeasure_self_of_isLevelK hk hf hfk ρ₀ ρ₁
        (Ioo_subset_Icc_self hρ₀) (Ioo_subset_Icc_self hρ₁)]
      have hq := half_one_add_mem_Ioo (pow_mem_Ioo_of_mem_Ioo hρ₁ hk)
      exact binaryKL_ne_top_of_pos_of_lt_one _ hq.1 hq.2
  exact ENNReal.toReal_mono hfin (klDiv_le_self_of_isLevelK hρ₀ hρ₁ hf hfk hg)
end LocalOptimality

end Papers.arxiv_2607_28162
