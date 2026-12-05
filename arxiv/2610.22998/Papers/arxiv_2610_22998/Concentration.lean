module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Kumar, Nandyala Hemachandra, "A Label
   Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution",
   arXiv:2610.22998 (v1), https://arxiv.org/abs/2610.22998. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22998.Defs
public import PaperLib.InformationTheory.Entropy.FannesAudenaert

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration of Noisy Neighborhood Label Distributions and Entropy Stability

High-probability concentration of the realized noisy neighborhood label distribution (NLD) around
its expectation and resulting Shannon-entropy stability bound for Kumar and Hemachandra,
"A Label Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution"
(`arXiv:2610.22998v1`).

## Main declarations

- **Scheffé variational $\ell^1$ lemmas**: `l1_eq_two_mul_sum_pos` and
  `exists_finset_sum_ge_half_l1`.
- **Bretagnolle–Huber–Carol concentration**: `bhc_subset_tail_le`, `bhc_l1_tail_bound`, and
  `bhc_l1_high_prob`.
- **Entropy concentration (`thm:hpb`)**: `hpb_entropy_bound` and the doubly-stochastic threshold
  corollary `doubly_stochastic_high_prob_entropy_ge`.
- **Joint non-vacuity witnesses**: `hpb_nonvacuity_witness` and
  `doubly_stochastic_gap_nonvacuity_witness`.

## Source correspondence

Read against `log_2026.tex` (`arXiv:2610.22998v1`):
- Section 3 (`thm:hpb`): `hpb_entropy_bound`.
- Appendix A.5 (`app:proof_hpb`, `eq:concentration`, `eq:fannes:aud`): `l1_eq_two_mul_sum_pos`,
  `exists_finset_sum_ge_half_l1`, `bhc_subset_tail_le`, `bhc_l1_tail_bound`, `bhc_l1_high_prob`,
  and `hpb_entropy_bound`.
- Appendix A.5 post-proof gap threshold (`eq:delta_def`): `doubly_stochastic_high_prob_entropy_ge`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open Finset Matrix MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_22998

section ScheffeL1

/-- Scheffé's variational $\ell^1$ identity: for probability vectors `p, q : Fin K → ℝ` and
`S = {i | q i ≤ p i}`, the $\ell^1$ distance equals `2 * ∑ i ∈ S, (p i - q i)`. -/
theorem l1_eq_two_mul_sum_pos {K : ℕ} {p q : Fin K → ℝ}
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (S : Finset (Fin K))
    (hS : ∀ i, i ∈ S ↔ q i ≤ p i) :
    ∑ i, |p i - q i| = 2 * ∑ i ∈ S, (p i - q i) := by
  have hdiff : ∑ i ∈ S, (p i - q i) + ∑ i ∈ Sᶜ, (p i - q i) = 0 := by
    rw [Finset.sum_add_sum_compl S, Finset.sum_sub_distrib, hp, hq, sub_self]
  have hpos : ∑ i ∈ S, |p i - q i| = ∑ i ∈ S, (p i - q i) :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (sub_nonneg.mpr ((hS i).mp hi))
  have hneg : ∑ i ∈ Sᶜ, |p i - q i| = -∑ i ∈ Sᶜ, (p i - q i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : p i < q i := not_le.mp fun hle ↦ (Finset.mem_compl.mp hi) ((hS i).mpr hle)
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  rw [← Finset.sum_add_sum_compl S (fun i ↦ |p i - q i|), hpos, hneg]
  linarith

/-- Variational $\ell^1$ lower bound: if `ε ≤ ∑ i, |p i - q i|` for probability vectors `p, q`,
then some subset `S : Finset (Fin K)` satisfies `ε / 2 ≤ ∑ i ∈ S, (p i - q i)`. -/
theorem exists_finset_sum_ge_half_l1 {K : ℕ} {p q : Fin K → ℝ}
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) {ε : ℝ}
    (hε : ε ≤ ∑ i, |p i - q i|) :
    ∃ S : Finset (Fin K), ε / 2 ≤ ∑ i ∈ S, (p i - q i) := by
  classical
  refine ⟨Finset.univ.filter fun i ↦ q i ≤ p i, ?_⟩
  have hl1 := l1_eq_two_mul_sum_pos hp hq (Finset.univ.filter fun i ↦ q i ≤ p i)
    fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  linarith

end ScheffeL1

section BretagnolleHuberCarol

private lemma sum_expectedNoisyNLDVec_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (y : V → Fin K)
    {v : V} (hv : 0 < G.degree v) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) :
    ∑ i : Fin K, expectedNoisyNLDVec G y Q₀ v i = 1 := by
  simp only [expectedNoisyNLDVec_def, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hQ₀, mul_one]
  exact sum_nldVec_eq_one G y hv

private lemma degree_mul_sum_nldVec_sub_expected_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (y ŷ : V → Fin K)
    {v : V} (hv : 0 < G.degree v) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (S : Finset (Fin K)) :
    (G.degree v : ℝ) *
        (∑ i ∈ S, nldVec G ŷ v i - ∑ i ∈ S, expectedNoisyNLDVec G y Q₀ v i) =
      ∑ u ∈ G.neighborFinset v,
        ((if ŷ u ∈ S then (1 : ℝ) else 0) - ∑ i ∈ S, Q₀ (y u) i) := by
  classical
  have hd : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
  have h1 : (G.degree v : ℝ) * ∑ i ∈ S, nldVec G ŷ v i =
      ∑ u ∈ G.neighborFinset v, (if ŷ u ∈ S then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ S, (G.degree v : ℝ) * nldVec G ŷ v i
        = ∑ i ∈ S, (classCount G ŷ v i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [nldVec_def, mul_div_cancel₀ _ hd]
      _ = ∑ i ∈ S, ∑ u ∈ G.neighborFinset v, (if ŷ u = i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [classCount_def, Finset.card_filter, Nat.cast_sum]
          simp [Nat.cast_ite]
      _ = ∑ u ∈ G.neighborFinset v, ∑ i ∈ S, (if ŷ u = i then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ u ∈ G.neighborFinset v, (if ŷ u ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : ŷ u ∈ S <;> simp [hu, eq_comm]
  have h2 : (G.degree v : ℝ) * ∑ i ∈ S, expectedNoisyNLDVec G y Q₀ v i =
      ∑ u ∈ G.neighborFinset v, ∑ i ∈ S, Q₀ (y u) i := by
    have hdeg_nld (j : Fin K) : (G.degree v : ℝ) * nldVec G y v j =
        ∑ u ∈ G.neighborFinset v, (if y u = j then (1 : ℝ) else 0) := by
      rw [nldVec_def, mul_div_cancel₀ _ hd, classCount_def, Finset.card_filter, Nat.cast_sum]
      simp [Nat.cast_ite]
    rw [Finset.mul_sum]
    calc ∑ i ∈ S, (G.degree v : ℝ) * expectedNoisyNLDVec G y Q₀ v i
        = ∑ i ∈ S, ∑ j : Fin K, ((G.degree v : ℝ) * nldVec G y v j) * Q₀ j i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [expectedNoisyNLDVec_def, Matrix.vecMul, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i ∈ S, ∑ j : Fin K,
            (∑ u ∈ G.neighborFinset v, (if y u = j then (1 : ℝ) else 0)) * Q₀ j i := by
          refine Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by rw [hdeg_nld j]
      _ = ∑ i ∈ S, ∑ u ∈ G.neighborFinset v,
            ∑ j : Fin K, (if y u = j then Q₀ j i else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = ∑ i ∈ S, ∑ u ∈ G.neighborFinset v, Q₀ (y u) i := by
          refine Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun u _ ↦ by simp
      _ = ∑ u ∈ G.neighborFinset v, ∑ i ∈ S, Q₀ (y u) i := Finset.sum_comm
  rw [mul_sub, h1, h2, Finset.sum_sub_distrib]

/-- Subset Hoeffding tail bound under `noisyLabelMeasure`: for any class subset `S`, the
probability that `∑ i ∈ S, (nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i)` exceeds `ε / 2`
is at most `Real.exp (-(G.degree v : ℝ) * ε ^ 2 / 2)`. -/
theorem bhc_subset_tail_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (y : V → Fin K)
    {v : V} (hv : 0 < G.degree v) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) (S : Finset (Fin K))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)).real
        {ŷ | ε / 2 ≤ ∑ i ∈ S, (nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i)} ≤
      Real.exp (-(G.degree v : ℝ) * ε ^ 2 / 2) := by
  classical
  let μ := noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)
  let f : V → Fin K → ℝ := fun u x ↦ (if x ∈ S then (1 : ℝ) else 0) - ∑ i ∈ S, Q₀ (y u) i
  have h_indep : iIndepFun (fun u ŷ ↦ f u (ŷ u)) μ := by
    change iIndepFun (fun u ŷ ↦ f u (ŷ u)) (noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀))
    rw [noisyLabelMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun u ↦ (measurable_of_finite (f u)).aemeasurable
  have h_int (u : V) :
      ∫ ŷ : V → Fin K, (if ŷ u ∈ S then (1 : ℝ) else 0) ∂μ = ∑ i ∈ S, Q₀ (y u) i := by
    have hsum : ∀ ŷ : V → Fin K,
        (if ŷ u ∈ S then (1 : ℝ) else 0) = ∑ i ∈ S, (if ŷ u = i then (1 : ℝ) else 0) :=
      fun ŷ ↦ by by_cases hu : ŷ u ∈ S <;> simp [hu, eq_comm]
    simp_rw [hsum]
    rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_eval_indicator_noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀) u i
  have h_subg (u : V) : HasSubgaussianMGF (fun ŷ : V → Fin K ↦ f u (ŷ u)) (1 / 4 : ℝ≥0) μ := by
    have hmeas : AEMeasurable (fun ŷ : V → Fin K ↦ if ŷ u ∈ S then (1 : ℝ) else 0) μ :=
      ((measurable_of_finite (fun x : Fin K ↦ if x ∈ S then (1 : ℝ) else 0)).comp
        (measurable_pi_apply u)).aemeasurable
    have hmem : ∀ᵐ ŷ ∂μ, (if ŷ u ∈ S then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all _ fun ŷ ↦ by split_ifs <;> norm_num
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeas hmem
    rw [h_int u] at hsg
    have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by ext; norm_num
    simpa only [hc] using hsg
  have h_hoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    h_indep (c := fun _ ↦ (1 / 4 : ℝ≥0)) (s := G.neighborFinset v)
    (fun u _ ↦ h_subg u) (ε := (G.degree v : ℝ) * (ε / 2))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hset : {ŷ : V → Fin K | ε / 2 ≤
        ∑ i ∈ S, (nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i)} =
      {ŷ : V → Fin K | (G.degree v : ℝ) * (ε / 2) ≤
        ∑ u ∈ G.neighborFinset v, f u (ŷ u)} := by
    ext ŷ
    simp only [Set.mem_ofPred_eq, f]
    have hd_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hv
    rw [Finset.sum_sub_distrib, ← mul_le_mul_iff_right₀ hd_pos,
      degree_mul_sum_nldVec_sub_expected_eq G y ŷ hv Q₀ S]
  have hexp : -((G.degree v : ℝ) * (ε / 2)) ^ 2 /
        (2 * (∑ _u ∈ G.neighborFinset v, (1 / 4 : ℝ≥0) : ℝ≥0)) =
      -(G.degree v : ℝ) * ε ^ 2 / 2 := by
    have hcard : (∑ _u ∈ G.neighborFinset v, (1 / 4 : ℝ≥0) : ℝ≥0) =
        (G.degree v : ℝ≥0) * (1 / 4) := by
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hcard]
    push_cast
    have hd : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
    field_simp
    ring
  change μ.real {ŷ | ε / 2 ≤ ∑ i ∈ S, (nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i)} ≤ _
  rw [hset, ← hexp]
  exact h_hoeff

/-- **Bretagnolle–Huber–Carol inequality (`eq:concentration`)**: for `0 ≤ ε` and `0 < G.degree v`,
the probability under `noisyLabelMeasure` that
`∑ i, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|`
is at least `ε` is bounded by `2 ^ K * Real.exp (-(G.degree v : ℝ) * ε ^ 2 / 2)`. -/
theorem bhc_l1_tail_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (y : V → Fin K)
    {v : V} (hv : 0 < G.degree v) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) {ε : ℝ} (hε : 0 ≤ ε) :
    (noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)).real
        {ŷ | ε ≤ ∑ i : Fin K, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|} ≤
      (2 : ℝ) ^ K * Real.exp (-(G.degree v : ℝ) * ε ^ 2 / 2) := by
  let μ := noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)
  let tail : Finset (Fin K) → Set (V → Fin K) := fun S ↦
    {ŷ | ε / 2 ≤ ∑ i ∈ S, (nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i)}
  have hsub : {ŷ : V → Fin K |
        ε ≤ ∑ i : Fin K, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin K))), tail S := by
    intro ŷ hŷ
    obtain ⟨S, hS⟩ := exists_finset_sum_ge_half_l1 (sum_nldVec_eq_one G ŷ hv)
      (sum_expectedNoisyNLDVec_eq_one G y hv Q₀ hQ₀) hŷ
    exact Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨Finset.mem_univ S, hS⟩⟩
  calc μ.real {ŷ | ε ≤ ∑ i : Fin K, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|}
      ≤ μ.real (⋃ S ∈ (Finset.univ : Finset (Finset (Fin K))), tail S) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ = (μ (⋃ S ∈ (Finset.univ : Finset (Finset (Fin K))), tail S)).toReal := rfl
    _ ≤ (∑ S : Finset (Fin K), μ (tail S)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun S _ ↦ measure_ne_top μ _) ?_
        exact measure_biUnion_finset_le _ _
    _ = ∑ S : Finset (Fin K), μ.real (tail S) :=
        ENNReal.toReal_sum fun S _ ↦ measure_ne_top μ _
    _ ≤ ∑ _S : Finset (Fin K), Real.exp (-(G.degree v : ℝ) * ε ^ 2 / 2) :=
        Finset.sum_le_sum fun S _ ↦ bhc_subset_tail_le G y hv Q₀ hQ₀ S hε
    _ = (2 : ℝ) ^ K * Real.exp (-(G.degree v : ℝ) * ε ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- High-probability $\ell^1$ concentration of the noisy NLD vector: for `δ ∈ Set.Ioo 0 1` and
`0 < G.degree v`, the $\ell^1$ deviation from `expectedNoisyNLDVec` is at most
`Real.sqrt (2 * (K * Real.log 2 + Real.log (1 / δ)) / G.degree v)` with probability at least
`1 - δ`. -/
theorem bhc_l1_high_prob {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (y : V → Fin K)
    {v : V} (hv : 0 < G.degree v) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)).real
        {ŷ | ∑ i : Fin K, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i| ≤
          Real.sqrt (2 * ((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (G.degree v : ℝ))} := by
  let μ := noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)
  let A : ℝ := (K : ℝ) * Real.log 2 + Real.log (1 / δ)
  let ε : ℝ := Real.sqrt (2 * A / (G.degree v : ℝ))
  have hd_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hv
  have hlog_inv : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    hlog_inv.le
  have hrad_nn : 0 ≤ 2 * A / (G.degree v : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) hA_nn) hd_pos.le
  have hε_sq : ε ^ 2 = 2 * A / (G.degree v : ℝ) := Real.sq_sqrt hrad_nn
  have hexp_eq : (2 : ℝ) ^ K * Real.exp (-(G.degree v : ℝ) * ε ^ 2 / 2) = δ := by
    have hpow : -(G.degree v : ℝ) * ε ^ 2 / 2 = -((K : ℝ) * Real.log 2) + Real.log δ := by
      rw [hε_sq]
      have hdiv : -(G.degree v : ℝ) * (2 * A / (G.degree v : ℝ)) / 2 = -A := by
        field_simp [hd_pos.ne']
      rw [hdiv]
      dsimp only [A]
      rw [one_div, Real.log_inv]
      ring
    have h2K : (2 : ℝ) ^ K * Real.exp (-((K : ℝ) * Real.log 2)) = 1 := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact mul_inv_cancel₀ (pow_ne_zero K (by norm_num))
    rw [hpow, Real.exp_add, Real.exp_log hδ.1, ← mul_assoc, h2K, one_mul]
  have htail := bhc_l1_tail_bound G y hv Q₀ hQ₀ (ε := ε) (Real.sqrt_nonneg _)
  change μ.real {ŷ | ε ≤ ∑ i : Fin K, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|} ≤ _
    at htail
  rw [hexp_eq] at htail
  have hcompl : 1 - μ.real {ŷ | ε ≤ ∑ i : Fin K,
        |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|} =
      μ.real {ŷ | ε ≤ ∑ i : Fin K,
        |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|}ᶜ := by
    rw [measureReal_compl ((Set.toFinite _).measurableSet), probReal_univ]
  have hsub : {ŷ : V → Fin K | ε ≤ ∑ i : Fin K,
        |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|}ᶜ ⊆
      {ŷ : V → Fin K | ∑ i : Fin K,
        |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i| ≤ ε} := by
    intro ŷ hŷ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hŷ ⊢
    exact le_of_lt (not_le.mp hŷ)
  calc 1 - δ ≤ 1 - μ.real {ŷ | ε ≤ ∑ i : Fin K,
          |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|} := sub_le_sub_left htail 1
    _ = μ.real {ŷ | ε ≤ ∑ i : Fin K,
          |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i|}ᶜ := hcompl
    _ ≤ μ.real {ŷ | ∑ i : Fin K,
          |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i| ≤ ε} :=
        measureReal_mono hsub (measure_ne_top μ _)

end BretagnolleHuberCarol

section EntropyConcentration

/-- **High-probability entropy stability (`thm:hpb`)**: for `2 ≤ K`, `0 < G.degree v`,
row-stochastic `Q₀`, and `δ ∈ Set.Ioo 0 1`, with probability at least `1 - δ` under
`noisyLabelMeasure`, the realized noisy NLD entropy satisfies
`|H(nldPMF G ŷ hv) - H(expectedNoisyNLDPMF G y hv Q₀ hQ₀)| ≤
Real.sqrt ((K * Real.log 2 + Real.log (1 / δ)) / (2 * G.degree v)) * Real.log (K - 1) +
Real.log 2`. -/
theorem hpb_entropy_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K)
    {v : V} (hv : 0 < G.degree v) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)).real
        {ŷ | |pmfShannonEntropyReal (nldPMF G ŷ hv) -
            pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q₀ hQ₀)| ≤
          Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
            Real.log ((K : ℝ) - 1) + Real.log 2} := by
  have hprob := bhc_l1_high_prob G y hv Q₀ hQ₀ hδ
  have hlogK_nn : 0 ≤ Real.log ((K : ℝ) - 1) := by
    refine Real.log_nonneg ?_
    have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  have hsub : {ŷ : V → Fin K |
        ∑ i : Fin K, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i| ≤
          Real.sqrt (2 * ((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (G.degree v : ℝ))} ⊆
      {ŷ : V → Fin K | |pmfShannonEntropyReal (nldPMF G ŷ hv) -
          pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q₀ hQ₀)| ≤
        Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
          Real.log ((K : ℝ) - 1) + Real.log 2} := by
    intro ŷ hŷ
    simp only [Set.mem_ofPred_eq] at hŷ ⊢
    have hfa := InformationTheory.abs_pmfShannonEntropyReal_sub_le_fannesAudenaert
      (nldPMF G ŷ hv) (expectedNoisyNLDPMF G y hv Q₀ hQ₀)
    rw [Fintype.card_fin] at hfa
    have htv_eq : pmfTVDist (nldPMF G ŷ hv) (expectedNoisyNLDPMF G y hv Q₀ hQ₀) =
        1 / 2 * ∑ i : Fin K, |nldVec G ŷ v i - expectedNoisyNLDVec G y Q₀ v i| := by
      rw [pmfTVDist_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nldPMF_toReal, expectedNoisyNLDPMF_toReal]
    have hhalf : 1 / 2 * Real.sqrt
          (2 * ((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (G.degree v : ℝ)) =
        Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) := by
      have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h12, ← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    have htv_le : pmfTVDist (nldPMF G ŷ hv) (expectedNoisyNLDPMF G y hv Q₀ hQ₀) ≤
        Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) := by
      rw [htv_eq, ← hhalf]
      exact mul_le_mul_of_nonneg_left hŷ (by norm_num)
    have hbin : Real.binEntropy
          (pmfTVDist (nldPMF G ŷ hv) (expectedNoisyNLDPMF G y hv Q₀ hQ₀)) ≤
        Real.log 2 := Real.binEntropy_le_log_two
    have hmul : pmfTVDist (nldPMF G ŷ hv) (expectedNoisyNLDPMF G y hv Q₀ hQ₀) *
          Real.log ((K : ℝ) - 1) ≤
        Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
          Real.log ((K : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right htv_le hlogK_nn
    linarith
  exact hprob.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Post-proof entropy threshold corollary (`eq:delta_def`): when `Q₀` is doubly stochastic and
the expected entropy gain `Δ_v = H(expectedNoisyNLDPMF G y hv Q₀ _) - H(nldPMF G y hv)` dominates
the error bound from `hpb_entropy_bound`, then `H(nldPMF G y hv) ≤ H(nldPMF G ŷ hv)` holds with
probability at least `1 - δ`. -/
theorem doubly_stochastic_high_prob_entropy_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K)
    {v : V} (hv : 0 < G.degree v) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (hQ₀ : Q₀ ∈ doublyStochastic ℝ (Fin K)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
          Real.log ((K : ℝ) - 1) + Real.log 2 ≤
        pmfShannonEntropyReal
            (expectedNoisyNLDPMF G y hv Q₀
              (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.1 hQ₀).1) -
          pmfShannonEntropyReal (nldPMF G y hv)) :
    1 - δ ≤ (noisyLabelMeasure y (fun _ ↦ Q₀)
        (fun _ ↦ (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.1 hQ₀).1)).real
        {ŷ | pmfShannonEntropyReal (nldPMF G y hv) ≤ pmfShannonEntropyReal (nldPMF G ŷ hv)} := by
  have hQ₀_row : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.1 hQ₀).1
  have hhpb := hpb_entropy_bound G hK y hv Q₀ hQ₀_row hδ
  have hsub : {ŷ : V → Fin K | |pmfShannonEntropyReal (nldPMF G ŷ hv) -
          pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q₀ hQ₀_row)| ≤
        Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
          Real.log ((K : ℝ) - 1) + Real.log 2} ⊆
      {ŷ : V → Fin K | pmfShannonEntropyReal (nldPMF G y hv) ≤
        pmfShannonEntropyReal (nldPMF G ŷ hv)} := by
    intro ŷ hŷ
    simp only [Set.mem_ofPred_eq] at hŷ ⊢
    have hlow : pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q₀ hQ₀_row) -
          pmfShannonEntropyReal (nldPMF G ŷ hv) ≤
        Real.sqrt (((K : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
          Real.log ((K : ℝ) - 1) + Real.log 2 :=
      (abs_sub_le_iff.mp hŷ).2
    linarith
  exact hhpb.trans (measureReal_mono hsub (measure_ne_top _ _))

end EntropyConcentration

section NonVacuity

/-- Concrete non-vacuity witness for `hpb_entropy_bound` on the complete graph `⊤` on `Fin 4`
with `K = 3` classes, non-constant labels, SLN noise `slnMatrix 3 (1 / 4)`, and `δ = 1 / 2`. -/
theorem hpb_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (y : Fin 4 → Fin 3)
      (v : Fin 4) (hv : 0 < G.degree v) (Q₀ : Matrix (Fin 3) (Fin 3) ℝ)
      (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin 3)) (δ : ℝ),
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 - δ ≤ (noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)).real
        {ŷ | |pmfShannonEntropyReal (nldPMF G ŷ hv) -
            pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q₀ hQ₀)| ≤
          Real.sqrt (((3 : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
            Real.log ((3 : ℝ) - 1) + Real.log 2} := by
  let G : SimpleGraph (Fin 4) := ⊤
  let y : Fin 4 → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have hv : 0 < G.degree 0 := by decide
  have hQ₀ : slnMatrix 3 (1 / 4) ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.1
      (slnMatrix_mem_doublyStochastic (by decide) (by norm_num))).1
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨G, inferInstance, y, 0, hv, slnMatrix 3 (1 / 4), hQ₀, 1 / 2, hδ,
    hpb_entropy_bound G (by decide) y hv (slnMatrix 3 (1 / 4)) hQ₀ hδ⟩

/-- Concrete joint non-vacuity witness for `doubly_stochastic_high_prob_entropy_ge` on `⊤` on
`Fin 21` with `K = 3`, uniform-output SLN `slnMatrix 3 (2 / 3)`, and `δ = 1 / 2`, where `Δ_v`
strictly exceeds the concentration error bound. -/
theorem doubly_stochastic_gap_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 21)) (_ : DecidableRel G.Adj) (y : Fin 21 → Fin 3)
      (v : Fin 21) (hv : 0 < G.degree v) (Q₀ : Matrix (Fin 3) (Fin 3) ℝ)
      (hQ₀ : Q₀ ∈ doublyStochastic ℝ (Fin 3)) (δ : ℝ),
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Real.sqrt (((3 : ℝ) * Real.log 2 + Real.log (1 / δ)) / (2 * (G.degree v : ℝ))) *
          Real.log ((3 : ℝ) - 1) + Real.log 2 ≤
        pmfShannonEntropyReal
            (expectedNoisyNLDPMF G y hv Q₀
              (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.1 hQ₀).1) -
          pmfShannonEntropyReal (nldPMF G y hv) ∧
      1 - δ ≤ (noisyLabelMeasure y (fun _ ↦ Q₀)
          (fun _ ↦ (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.1 hQ₀).1)).real
          {ŷ | pmfShannonEntropyReal (nldPMF G y hv) ≤ pmfShannonEntropyReal (nldPMF G ŷ hv)} := by
  let G : SimpleGraph (Fin 21) := ⊤
  let y : Fin 21 → Fin 3 := fun _ ↦ 0
  have hdeg : G.degree 0 = 20 := by decide
  have hv : 0 < G.degree 0 := by omega
  let Q₀ : Matrix (Fin 3) (Fin 3) ℝ := slnMatrix 3 (2 / 3)
  have hQ₀ : Q₀ ∈ doublyStochastic ℝ (Fin 3) :=
    slnMatrix_mem_doublyStochastic (by decide) (by norm_num)
  have hQ₀_row : Q₀ ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.1 hQ₀).1
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hclean_nld : ∀ i : Fin 3, nldVec G y 0 i = if i = 0 then 1 else 0 := fun i ↦ by
    rw [nldVec_def, classCount_def, hdeg]
    fin_cases i
    · have hc : #{u ∈ G.neighborFinset 0 | y u = 0} = 20 := by decide
      simp [hc]
    · have hc : #{u ∈ G.neighborFinset 0 | y u = 1} = 0 := by decide
      simp [hc]
    · have hc : #{u ∈ G.neighborFinset 0 | y u = 2} = 0 := by decide
      simp [hc]
  have hclean_ent : pmfShannonEntropyReal (nldPMF G y hv) = 0 := by
    rw [pmfShannonEntropyReal_nldPMF]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hclean_nld i]
    split_ifs <;> simp
  have hexp_nld : ∀ i : Fin 3, expectedNoisyNLDVec G y Q₀ 0 i = 1 / 3 := fun i ↦ by
    rw [expectedNoisyNLDVec_def, Matrix.vecMul, dotProduct]
    simp_rw [hclean_nld]
    fin_cases i <;> simp [Q₀, slnMatrix_apply] <;> norm_num
  have hexp_ent : pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q₀ hQ₀_row) = Real.log 3 := by
    rw [pmfShannonEntropyReal_def]
    have hterm : ∀ i : Fin 3,
        Real.negMulLog (expectedNoisyNLDPMF G y hv Q₀ hQ₀_row i).toReal =
          Real.log 3 / 3 := fun i ↦ by
      rw [expectedNoisyNLDPMF_toReal, hexp_nld i, Real.negMulLog, one_div, Real.log_inv]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hlog2 : Real.log 2 < 0.75 := by
    have hexp : (2 : ℝ) < Real.exp 0.75 := by
      have h1 := Real.add_one_le_exp (0.075 : ℝ)
      have hpow : (2 : ℝ) < (0.075 + 1 : ℝ) ^ 10 := by norm_num
      have hpow_le : (0.075 + 1 : ℝ) ^ 10 ≤ (Real.exp 0.075) ^ 10 := by gcongr
      rw [← Real.exp_nat_mul] at hpow_le
      norm_num at hpow_le
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hlog3 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < 3 := by
      have h1 := Real.add_one_le_exp (-1 / 6 : ℝ)
      have hinv : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        rw [show (-1 / 6 : ℝ) = -(1 / 6 : ℝ) by ring, Real.exp_neg] at h1
        have h1' : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6 : ℝ))⁻¹ := by linarith
        calc Real.exp (1 / 6 : ℝ)
            = ((Real.exp (1 / 6 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
          _ ≤ (5 / 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1'
          _ = 6 / 5 := by norm_num
      have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have herr_le : Real.sqrt
        (((3 : ℝ) * Real.log 2 + Real.log (1 / (1 / 2 : ℝ))) / (2 * (G.degree 0 : ℝ))) *
        Real.log ((3 : ℝ) - 1) + Real.log 2 ≤ Real.log 3 := by
    rw [hdeg]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdiv_le : ((3 : ℝ) * Real.log 2 + Real.log (1 / (1 / 2 : ℝ))) / (2 * (20 : ℝ)) ≤
        0.09 := by
      have h1 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
      rw [h1]
      linarith
    have hsqrt_le : Real.sqrt
          (((3 : ℝ) * Real.log 2 + Real.log (1 / (1 / 2 : ℝ))) / (2 * (20 : ℝ))) ≤ 0.3 := by
      calc Real.sqrt (((3 : ℝ) * Real.log 2 + Real.log (1 / (1 / 2 : ℝ))) / (2 * (20 : ℝ)))
          ≤ Real.sqrt 0.09 := Real.sqrt_le_sqrt hdiv_le
        _ = 0.3 := by rw [show (0.09 : ℝ) = 0.3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog2_sub : Real.log ((3 : ℝ) - 1) = Real.log 2 := by norm_num
    rw [hlog2_sub]
    nlinarith
  have hgap : Real.sqrt
        (((3 : ℝ) * Real.log 2 + Real.log (1 / (1 / 2 : ℝ))) / (2 * (G.degree 0 : ℝ))) *
        Real.log ((3 : ℝ) - 1) + Real.log 2 ≤
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q₀ hQ₀_row) -
        pmfShannonEntropyReal (nldPMF G y hv) := by
    rw [hexp_ent, hclean_ent, sub_zero]
    exact herr_le
  exact ⟨G, inferInstance, y, 0, hv, Q₀, hQ₀, 1 / 2, hδ, hgap,
    doubly_stochastic_high_prob_entropy_ge G (by decide) y hv Q₀ hQ₀ hδ hgap⟩

end NonVacuity

end Papers.arxiv_2610_22998
