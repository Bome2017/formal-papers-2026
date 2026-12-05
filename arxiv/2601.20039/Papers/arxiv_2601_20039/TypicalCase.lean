module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.TypicalVariance

import PaperLib.Probability.Distributions.HypergeometricBinomialTV
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Typical-Case Hypergraph Sampling and General Confinement Lower Bounds

Formalization of §3 (`thm:dist`, `thm:chernoff`, `cor:fraction`, `cor:thm0`,
`cor:conf_lowerbound_main`) and §1.3.1 (`cor:fraction-show`, `TH:worst_error_confine`) of
Vedat Levi Alev and Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*
(`arXiv:2601.20039`).

## Main declarations

- `typical_hypergeometric_convergence`, `typical_chernoff_bound`, `typical_fraction_bounds`,
  `typical_disjoint_prob_bound`, `typical_confinement_prob_bound`, `typical_behavior_showcase`:
  typical-case total-variation, Chernoff, disjointness, and confinement bounds.
- `choose_div_choose_eq_choose_sub`, `exists_subset_confinementProb_ge_general`,
  `isConfiner_lower_bound_general`, `exists_subset_confinementProb_ge_uniform`,
  `isConfiner_lower_bound_uniform`: general and uniform worst-case confinement lower bounds.

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{thm:dist}` (§3, §3.1): `typical_hypergeometric_convergence`.
- `\label{thm:chernoff}` (§3, §3.2): `typical_chernoff_bound`.
- `\label{cor:fraction}` (§3): `typical_fraction_bounds`.
- `\label{cor:thm0}` (§3): `typical_disjoint_prob_bound`, `typical_confinement_prob_bound`.
- `\label{cor:fraction-show}` (§1.3.1): `typical_behavior_showcase`.
- `\label{cor:conf_lowerbound_main}` (§3, §3.4) & `\label{TH:worst_error_confine}` (§1.3.1):
  `choose_div_choose_eq_choose_sub`, `exists_subset_confinementProb_ge_general`,
  `isConfiner_lower_bound_general`, `exists_subset_confinementProb_ge_uniform`,
  `isConfiner_lower_bound_uniform`.

## Formalization notes

Three statement discrepancies in `arXiv:2601.20039` are repaired here:
1. In `\label{thm:dist}` and `\label{thm:chernoff}`, `(D - 1) / |E|` is repaired to `D / |E|`
   (`\label{cor:fraction}` is unaffected).
2. In `\label{cor:thm0}` (and `\label{cor:fraction-show}`(iii)), since `|E| / D ≤ n`, the
   deviation threshold `n ^ (-(1 - α) / 2)` is repaired to `(|E| / D) ^ (-(1 - α) / 2)`
   (respectively `n ^ (-β * (1 - α) / 2)`).
3. In the uniform part of `\label{cor:conf_lowerbound_main}` and `\label{TH:worst_error_confine}`,
   `{n choose k}⁻¹ * {n - k choose ⌊p n⌋ - k}` is repaired to the exact hypergeometric confinement
   probability `{m choose k} / {n choose k} = {n - k choose m - k} / {n choose m}` (integral
   `m = p n`).
-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset ENNReal

noncomputable section

/-! ### Section 1: Typical hypergeometric convergence, Chernoff bound, and corollaries -/

section TypicalCaseTheorems

variable {V E : Type*}

private lemma typical_params {n k m : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1)
    (hm : (m : ℝ) = p * (n : ℝ)) (hn : 4 * (k : ℝ) ^ 2 ≤ (n : ℝ)) :
    (0 : ℝ) < (n : ℝ) ∧ m ≤ n ∧ k ≤ n ∧ 2 ≤ n ∧ (2 : ℝ) ≤ (n : ℝ) := by
  have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact ⟨by nlinarith, by exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by rw [hm]; nlinarith),
    by exact_mod_cast (show (k : ℝ) ≤ (n : ℝ) by nlinarith),
    by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by nlinarith), by nlinarith⟩

private lemma hitsLaw_real_singleton_eq_zero_of_gt [DecidableEq V] {H : MultiHypergraph V E}
    {k j : ℕ} (hunif : H.IsUniform k) (A : Finset V) (hjk : k < j) :
    (hitsLaw H A).real {j} = 0 := by
  rw [hitsLaw_real_singleton]
  have hempty : edgesWithHits H A j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    rcases mem_edgesWithHits.mp he with ⟨heE, hcard⟩
    have := (Finset.card_le_card (Finset.inter_subset_left (s₂ := A))).trans_eq (hunif e heE)
    omega
  simp [hempty]

private lemma measureReal_eq_sum_filter_range {ν : Measure ℕ} [IsFiniteMeasure ν] {k : ℕ}
    (hsupp : ∀ j : ℕ, k < j → ν.real {j} = 0) (P : ℕ → Prop) [DecidablePred P] :
    ν.real {j : ℕ | P j} = ∑ j ∈ (Finset.range (k + 1)).filter P, ν.real {j} := by
  have hsub : {j : ℕ | k < j ∧ P j} ⊆ ⋃ j ∈ ({j : ℕ | k < j} : Set ℕ), ({j} : Set ℕ) :=
    fun j ⟨hj, _⟩ ↦ Set.mem_biUnion hj rfl
  have hnull : ν {j : ℕ | k < j ∧ P j} = 0 :=
    measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable _)).mpr fun j hj ↦ by
      have h0 := hsupp j hj
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top ν {j}))
  have hunion : {j : ℕ | P j} =
      {j : ℕ | k < j ∧ P j} ∪ (((Finset.range (k + 1)).filter P : Finset ℕ) : Set ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun hP ↦ (lt_or_ge k j).imp (fun h ↦ ⟨h, hP⟩) (fun h ↦ ⟨h, hP⟩),
      fun h ↦ h.elim And.right And.right⟩
  have hmeas : ν {j : ℕ | P j} = ν (((Finset.range (k + 1)).filter P : Finset ℕ) : Set ℕ) := by
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
      (measure_mono Set.subset_union_right)
  rw [measureReal_def, hmeas, ← measureReal_def, ← sum_measureReal_singleton]

private lemma hn_pointwise_of_hn {n k r : ℕ} {p : ℝ} (hr : r ≤ k) (hp0 : 0 < p) (hp1 : p < 1)
    (hn : max (4 * (k : ℝ) ^ 2) (2 * (k : ℝ) / (p * (1 - p))) ≤ (n : ℝ)) :
    max (4 * (k : ℝ) ^ 2)
      (max (2 * (r : ℝ) / p) (2 * ((k - r : ℕ) : ℝ) / (1 - p))) ≤ (n : ℝ) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have h2 : 2 * (k : ℝ) / (p * (1 - p)) ≤ (n : ℝ) := (le_max_right _ _).trans hn
  refine max_le ((le_max_left _ _).trans hn) (max_le ?_ ?_)
  · exact ((div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.mul_le_mul_left 2 hr) hp0.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))).trans h2
  · exact ((div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le k r)) hq.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))).trans h2

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

private lemma card_edges_div_maxDeg_pos_and_le {H : MultiHypergraph V E} {k D : ℕ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) :
    0 < (D : ℝ) ∧ 0 < (#H.edges : ℝ) / (D : ℝ) ∧ (#H.edges : ℝ) / (D : ℝ) ≤ (#H.verts : ℝ) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < #(H.inc e₀))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have h1 : 1 ≤ H.degree v₀ :=
      H.degree_def v₀ ▸ Finset.card_pos.mpr ⟨e₀, MultiHypergraph.mem_incEdges_iff.mpr ⟨he₀, hv₀⟩⟩
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (h1.trans (hdeg v₀ (H.inc_subset_verts he₀ hv₀))))
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e₀, he₀⟩)
  have hhandshake : (#H.edges : ℝ) * (k : ℝ) ≤ (#H.verts : ℝ) * (D : ℝ) := by
    have h1 : ∑ e ∈ H.edges, (#(H.inc e) : ℝ) = (#H.edges : ℝ) * (k : ℝ) := by
      rw [Finset.sum_congr rfl fun e he ↦ by rw [hunif e he], Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ H.verts, (H.degree v : ℝ) ≤ (#H.verts : ℝ) * (D : ℝ) :=
      (Finset.sum_le_sum fun v hv ↦ Nat.cast_le.mpr (hdeg v hv)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h3 : (∑ v ∈ H.verts, (H.degree v : ℝ)) = ∑ e ∈ H.edges, (#(H.inc e) : ℝ) := by
      exact_mod_cast H.sum_degree_eq_sum_card_inc
    linarith
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact ⟨hD_pos, div_pos hE_pos hD_pos, (div_le_iff₀ hD_pos).mpr (by nlinarith)⟩

private lemma rpow_half_sq_mul_inv {x : ℝ} (hx : 0 < x) (α : ℝ) :
    (1 / (x ^ (-(1 - α) / 2)) ^ 2) * (1 / x) = x ^ (-α) := by
  have hsq : (x ^ (-(1 - α) / 2)) ^ 2 = x ^ (-(1 - α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; ring
  rw [hsq, one_div, ← Real.rpow_neg hx.le, neg_neg, one_div,
    ← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring

private lemma sum_hypgC_add_le (J : Finset ℕ) {k : ℕ} {p B n D E : ℝ}
    (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hn : 0 ≤ n) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∑ j ∈ J, (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) ≤ B) :
    ∑ j ∈ J, (hypgC k j p / n + hypgC' k j p * D / E) ≤
      2 * Real.exp 1 * (k : ℝ) * (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ)) * B ^ 2 / n +
        (13 / 10 : ℝ) * (k : ℝ) * B * D / E := by
  let b : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hb_nn : ∀ j ∈ J, 0 ≤ b j := fun j _ ↦ by simp only [b]; positivity
  have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcoeff_nn :
      0 ≤ 2 * Real.exp 1 * (k : ℝ) * (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ)) := by
    have : 0 ≤ ((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ) := by
      linarith [div_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (mul_pos hp0 (sub_pos.mpr hp1)).le]
    positivity
  have hC' : ∑ j ∈ J, hypgC' k j p ≤ (13 / 10 : ℝ) * (k : ℝ) * B := by
    rw [show ∑ j ∈ J, hypgC' k j p = (13 / 10 : ℝ) * (k : ℝ) * ∑ j ∈ J, b j by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hypgC'_def]; simp only [b]; ring]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hC : ∑ j ∈ J, hypgC k j p ≤
      2 * Real.exp 1 * (k : ℝ) * (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ)) * B ^ 2 := by
    rw [show ∑ j ∈ J, hypgC k j p =
        2 * Real.exp 1 * (k : ℝ) * (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ)) *
          ∑ j ∈ J, (b j) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hypgC_def]; simp only [b, mul_pow, ← pow_mul, mul_comm j 2, mul_comm (k - j) 2]; ring]
    exact mul_le_mul_of_nonneg_left ((sum_sq_le_sq_sum J hb_nn).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg hb_nn) hb 2)) hcoeff_nn
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
  exact add_le_add (div_le_div_of_nonneg_right hC hn)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hD) hE)

/-- **Typical Hypergeometric Convergence**: for a uniformly random `m`-element vertex subset `A`
(`m = p * |V|`) of a `k`-uniform multi-hypergraph with maximum degree at most `D`, the total
variation distance between `hitsLaw H A` and `hypergeometricMeasure |V| m k` exceeds `ε` with
probability at most `(1 / ε²) * (distA k p / |V| + (D / |E|) * distB k)` (repaired `D / |E|`). -/
theorem typical_hypergeometric_convergence [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m : ℕ} {p ε : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : max (4 * (k : ℝ) ^ 2) (2 * (k : ℝ) / (p * (1 - p))) ≤ (#H.verts : ℝ))
    (hε : 0 < ε) :
    (ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))).real
        {A | ε ≤ distTV (hitsLaw H A) (TauCeti.Probability.hypergeometricMeasure #H.verts m k)} ≤
      (1 / ε ^ 2) * (distA k p / (#H.verts : ℝ) + (D : ℝ) / (#H.edges : ℝ) * distB k) := by
  set μ : Measure (Finset V) :=
    ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))
  set Z : Measure ℕ := TauCeti.Probability.hypergeometricMeasure #H.verts m k
  obtain ⟨_, hm_le, hk_le, _, _⟩ := typical_params hk hp0 hp1 hm ((le_max_left _ _).trans hn)
  have : IsProbabilityMeasure Z :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le hk_le
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (H.verts.powersetCard m).finite_toSet
      (Finset.powersetCard_nonempty.mpr hm_le)
  let ε' : ℝ := 2 * ε / ((k : ℝ) + 1)
  have hε' : 0 < ε' := by positivity
  have hsub : {A : Finset V | ε ≤ distTV (hitsLaw H A) Z} ⊆
      ⋃ r ∈ Finset.range (k + 1), {A : Finset V | ε' ≤ |(hitsLaw H A).real {r} - Z.real {r}|} := by
    intro A hA
    have : IsProbabilityMeasure (hitsLaw H A) := isProbabilityMeasure_hitsLaw H A hE
    have htv : distTV (hitsLaw H A) Z =
        (1 / 2 : ℝ) * ∑ r ∈ Finset.range (k + 1), |(hitsLaw H A).real {r} - Z.real {r}| := by
      rw [distTV_eq_half_tsum]; congr 1
      refine tsum_eq_sum fun j hj ↦ ?_
      have hkj : k < j := by rw [Finset.mem_range] at hj; omega
      rw [hitsLaw_real_singleton_eq_zero_of_gt hunif A hkj,
        TauCeti.Probability.hypergeometricMeasure_real_singleton hm_le j,
        ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hkj)), sub_self, abs_zero]
    rw [Set.mem_ofPred_eq, htv] at hA; rw [Set.mem_iUnion₂]
    by_contra hnone; push Not at hnone; simp only [Set.mem_ofPred_eq, not_le] at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have heq : ((k + 1 : ℕ) : ℝ) * ε' = 2 * ε := by
      simp only [ε', Nat.cast_add, Nat.cast_one]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    linarith
  have hpoint : ∑ r ∈ Finset.range (k + 1), μ.real {A | ε' ≤ |(hitsLaw H A).real {r} - Z.real {r}|}
      ≤ (1 / ε' ^ 2) * ∑ r ∈ Finset.range (k + 1),
          (hypgC k r p / (#H.verts : ℝ) + hypgC' k r p * (D : ℝ) / (#H.edges : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact prob_abs_hitsLaw_sub_ge_le hE hunif hdeg hk hrk hp0 hp1 hm
      (hn_pointwise_of_hn hrk hp0 hp1 hn) hε'
  have hb_sum : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) ≤ 1 := by
    have h := add_pow p (1 - p) k; rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun r _ ↦ by ring).trans h.symm |>.le
  have hsum := sum_hypgC_add_le (Finset.range (k + 1)) hk hp0 hp1
    (Nat.cast_nonneg #H.verts) (Nat.cast_nonneg D) (Nat.cast_nonneg #H.edges) hb_sum
  refine ((measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans hpoint)).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  rw [distA_def, distB_def]; simp only [ε']
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hε.ne', hk1_ne]; ring

/-- **Typical Chernoff Bound**: for a uniformly random `m`-element vertex subset `A`
(`m = p * |V|`) of a `k`-uniform multi-hypergraph with maximum degree at most `D`, the event
`P[|N_H(A) - k p| ≥ k η] ≥ 2 exp(-2 k η²) + ε` occurs with probability at most
`(1 / ε²) * (chernoffA k p η / |V| + (D / |E|) * chernoffB k η)` (repaired `D / |E|`). -/
theorem typical_chernoff_bound [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m : ℕ} {p η ε : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : max (4 * (k : ℝ) ^ 2) (2 * (k : ℝ) / (p * (1 - p))) ≤ (#H.verts : ℝ))
    (hη : 0 ≤ η) (hε : 0 < ε) :
    (ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))).real
        {A | 2 * Real.exp (-2 * (k : ℝ) * η ^ 2) + ε ≤
          (hitsLaw H A).real {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - (k : ℝ) * p|}} ≤
      (1 / ε ^ 2) *
        (chernoffA k p η / (#H.verts : ℝ) + (D : ℝ) / (#H.edges : ℝ) * chernoffB k η) := by
  classical
  set μ : Measure (Finset V) :=
    ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))
  set Z : Measure ℕ := TauCeti.Probability.hypergeometricMeasure #H.verts m k
  let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
  let P : ℕ → Prop := fun j ↦ (k : ℝ) * η ≤ |(j : ℝ) - (k : ℝ) * p|
  let J : Finset ℕ := (Finset.range (k + 1)).filter P
  obtain ⟨hn_pos, hm_le, hk_le, _, _⟩ := typical_params hk hp0 hp1 hm ((le_max_left _ _).trans hn)
  have : IsProbabilityMeasure Z :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le hk_le
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (H.verts.powersetCard m).finite_toSet
      (Finset.powersetCard_nonempty.mpr hm_le)
  have hZ_tail : Z.real {j : ℕ | P j} ≤ 2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by
    have hp_div : (m : ℝ) / (#H.verts : ℝ) = p := by rw [hm, mul_div_cancel_right₀ _ hn_pos.ne']
    simpa only [P, hp_div] using
      PaperLib.ProbabilityTheory.hypergeometricMeasure_real_abs_sub_ge_le_exp hm_le hk_le hη
  let ε' : ℝ := ε / ((k : ℝ) + 1)
  have hε' : 0 < ε' := by positivity
  have hsub :
      {A : Finset V | 2 * Real.exp (-2 * (k : ℝ) * η ^ 2) + ε ≤ (hitsLaw H A).real {j | P j}} ⊆
        ⋃ j ∈ J, {A : Finset V | ε' ≤ |(hitsLaw H A).real {j} - Z.real {j}|} := by
    intro A hA
    have : IsProbabilityMeasure (hitsLaw H A) := isProbabilityMeasure_hitsLaw H A hE
    have hH_eq := measureReal_eq_sum_filter_range
      (fun j hj ↦ hitsLaw_real_singleton_eq_zero_of_gt hunif A hj) P
    have hZ_eq := measureReal_eq_sum_filter_range (ν := Z) (k := k) (fun j hj ↦ by
      rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hm_le j,
        ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hj))]) P
    have hdiff_ge : ε ≤ ∑ j ∈ J, |(hitsLaw H A).real {j} - Z.real {j}| := by
      have htri : ∑ j ∈ J, (hitsLaw H A).real {j} ≤
          (∑ j ∈ J, Z.real {j}) + ∑ j ∈ J, |(hitsLaw H A).real {j} - Z.real {j}| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ by
          linarith [le_abs_self ((hitsLaw H A).real {j} - Z.real {j})]
      rw [Set.mem_ofPred_eq, hH_eq] at hA; linarith [hZ_eq, hZ_tail]
    rw [Set.mem_iUnion₂]
    by_contra hnone; push Not at hnone; simp only [Set.mem_ofPred_eq, not_le] at hnone
    rcases J.eq_empty_or_nonempty with hJemp | hJne
    · rw [hJemp, Finset.sum_empty] at hdiff_ge; linarith
    · have hlt := Finset.sum_lt_sum_of_nonempty hJne hnone
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hJcard : (#J : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (Finset.card_range (k + 1))
      have hmul : (#J : ℝ) * ε' ≤ ε :=
        (mul_le_mul_of_nonneg_right hJcard hε'.le).trans_eq (mul_div_cancel₀ ε (by positivity))
      linarith
  have hpoint : ∑ j ∈ J, μ.real {A | ε' ≤ |(hitsLaw H A).real {j} - Z.real {j}|} ≤
      (1 / ε' ^ 2) * ∑ j ∈ J,
        (hypgC k j p / (#H.verts : ℝ) + hypgC' k j p * (D : ℝ) / (#H.edges : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    exact prob_abs_hitsLaw_sub_ge_le hE hunif hdeg hk hjk hp0 hp1 hm
      (hn_pointwise_of_hn hjk hp0 hp1 hn) hε'
  have hb_tail : ∑ j ∈ J, (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) ≤
      2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by
    have h := PaperLib.ProbabilityTheory.binomial_real_abs_sub_ge_le_exp k pI hη
    rw [measureReal_eq_sum_filter_range (ν := ProbabilityTheory.binomial k pI) (k := k)
      (fun j hj ↦ by
        rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt hj]; simp) P] at h
    simpa only [ProbabilityTheory.binomial_real_singleton, pI] using h
  have hsum := sum_hypgC_add_le J hk hp0 hp1
    (Nat.cast_nonneg #H.verts) (Nat.cast_nonneg D) (Nat.cast_nonneg #H.edges) hb_tail
  refine ((measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans hpoint)).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  rw [chernoffA_def, chernoffB_def, distA_def, distB_def]
  simp only [ε', mul_pow, ← Real.exp_nat_mul]
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((2 : ℕ) : ℝ) * (-2 * (k : ℝ) * η ^ 2) = -4 * (k : ℝ) * η ^ 2 by push_cast; ring]
  field_simp [hε.ne', hk1_ne]; ring

/-- **Typical Fraction Bounds** (corollary of typical hypergeometric convergence and typical
Chernoff bound): writing `nEff = |E| / D`, almost all `m`-element vertex subsets `A` satisfy both
the hypergeometric/binomial total-variation bounds and the exponential Chernoff tail bound. -/
theorem typical_fraction_bounds [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m : ℕ} {p α : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : max (4 * (k : ℝ) ^ 2) (2 * (k : ℝ) / (p * (1 - p))) ≤ (#H.verts : ℝ)) :
    let μ := ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))
    let nEff := (#H.edges : ℝ) / (D : ℝ)
    let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
    μ.real {A | ¬ (distTV (hitsLaw H A)
        (TauCeti.Probability.hypergeometricMeasure #H.verts m k) < nEff ^ (-(1 - α) / 2) ∧
      distTV (hitsLaw H A) (ProbabilityTheory.binomial k pI) <
        nEff ^ (-(1 - α) / 2) + ((k : ℝ) - 1) / ((#H.verts : ℝ) - 1))} ≤
      (distA k p + distB k) * nEff ^ (-α) ∧
    ∀ {η α' : ℝ}, 0 ≤ η → 0 ≤ α' →
      μ.real {A | ¬ ((hitsLaw H A).real {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * p|} ≤
          2 * Real.exp (-2 * (k : ℝ) * η ^ 2) +
            Real.exp (-(1 - α') * (k : ℝ) * η ^ 2 / 2) * nEff ^ (-(1 - α) / 2) ∧
        (hitsLaw H A).real {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * p|} ≤
          (2 + nEff ^ (-(1 - α) / 2)) * Real.exp (-(1 - α') * (k : ℝ) * η ^ 2 / 2))} ≤
        16 * (distA k p + distB k) * Real.exp (-α' * (k : ℝ) * η ^ 2) * nEff ^ (-α) := by
  intro μ nEff pI
  obtain ⟨_, hnEff_pos, hnEff_le_n⟩ := card_edges_div_maxDeg_pos_and_le hE hunif hdeg hk
  obtain ⟨hn_pos, hm_le, hk_le, hn2, _⟩ := typical_params hk hp0 hp1 hm ((le_max_left _ _).trans hn)
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (H.verts.powersetCard m).finite_toSet
      (Finset.powersetCard_nonempty.mpr hm_le)
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure #H.verts m k) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le hk_le
  have hdistA_nn : 0 ≤ distA k p := distA_nonneg hk hp0 hp1
  have hdistB_nn : 0 ≤ distB k := distB_nonneg k
  have hinv_le : (1 : ℝ) / (#H.verts : ℝ) ≤ 1 / nEff :=
    one_div_le_one_div_of_le hnEff_pos hnEff_le_n
  have hDE_eq : (D : ℝ) / (#H.edges : ℝ) = 1 / nEff := by simp only [nEff, one_div, inv_div]
  have hrpow_comb := rpow_half_sq_mul_inv hnEff_pos α
  constructor
  · set ε := nEff ^ (-(1 - α) / 2)
    have hε : 0 < ε := Real.rpow_pos_of_pos hnEff_pos _
    have hehm := distTV_hypergeometric_binomial_le hk hk_le hm_le hn2 pI
      (by simp only [pI, hm, mul_div_cancel_right₀ _ hn_pos.ne'])
    have hsub : {A : Finset V | ¬ (distTV (hitsLaw H A)
          (TauCeti.Probability.hypergeometricMeasure #H.verts m k) < ε ∧
        distTV (hitsLaw H A) (ProbabilityTheory.binomial k pI) <
          ε + ((k : ℝ) - 1) / ((#H.verts : ℝ) - 1))} ⊆
        {A : Finset V | ε ≤ distTV (hitsLaw H A)
          (TauCeti.Probability.hypergeometricMeasure #H.verts m k)} := fun A hA ↦ by
      by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
      exact hA ⟨hlt, (distTV_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le hlt hehm)⟩
    calc μ.real _
        ≤ (1 / ε ^ 2) * (distA k p / (#H.verts : ℝ) + (D : ℝ) / (#H.edges : ℝ) * distB k) :=
          (measureReal_mono hsub (measure_ne_top μ _)).trans
            (typical_hypergeometric_convergence hE hunif hdeg hk hp0 hp1 hm hn hε)
      _ ≤ (1 / ε ^ 2) * ((distA k p + distB k) * (1 / nEff)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hDE_eq, div_eq_mul_one_div]
          exact (add_le_add (mul_le_mul_of_nonneg_left hinv_le hdistA_nn) le_rfl).trans_eq (by ring)
      _ = (distA k p + distB k) * nEff ^ (-α) := by rw [← hrpow_comb]; ring
  · intro η α' hη hα'
    set ε := Real.exp (-(1 - α') * (k : ℝ) * η ^ 2 / 2) * nEff ^ (-(1 - α) / 2)
    have hε : 0 < ε := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hnEff_pos _)
    have hkη : 0 ≤ (k : ℝ) * η ^ 2 := by positivity
    have hexp_le : Real.exp (-2 * (k : ℝ) * η ^ 2) ≤
        Real.exp (-(1 - α') * (k : ℝ) * η ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hsub :
        {A : Finset V | ¬ ((hitsLaw H A).real {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * p|} ≤
            2 * Real.exp (-2 * (k : ℝ) * η ^ 2) + ε ∧
          (hitsLaw H A).real {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * p|} ≤
            (2 + nEff ^ (-(1 - α) / 2)) * Real.exp (-(1 - α') * (k : ℝ) * η ^ 2 / 2))} ⊆
        {A : Finset V | 2 * Real.exp (-2 * (k : ℝ) * η ^ 2) + ε ≤
          (hitsLaw H A).real {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - (k : ℝ) * p|}} := fun A hA ↦ by
      have : IsProbabilityMeasure (hitsLaw H A) := isProbabilityMeasure_hitsLaw H A hE
      by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hmono : {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * p|} ⊆
          {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - (k : ℝ) * p|} :=
        fun _ hj ↦ le_of_lt (Set.mem_ofPred.mp hj)
      have h1 := (measureReal_mono hmono (measure_ne_top (hitsLaw H A) _)).trans hlt.le
      exact hA ⟨h1, h1.trans ((add_le_add (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
        le_rfl).trans_eq (by simp only [ε]; ring))⟩
    have hε2 : 1 / ε ^ 2 =
        (1 / (nEff ^ (-(1 - α) / 2)) ^ 2) * Real.exp ((1 - α') * (k : ℝ) * η ^ 2) := by
      have hi : 1 / (Real.exp (-(1 - α') * (k : ℝ) * η ^ 2 / 2)) ^ 2 =
          Real.exp ((1 - α') * (k : ℝ) * η ^ 2) := by
        rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; congr 1; ring
      simp only [ε, mul_pow, one_div, mul_inv, ← one_div (Real.exp _ ^ 2), hi]; ring
    have he1 : Real.exp ((1 - α') * (k : ℝ) * η ^ 2) * Real.exp (-4 * (k : ℝ) * η ^ 2) ≤
        Real.exp (-α' * (k : ℝ) * η ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have he2 : Real.exp ((1 - α') * (k : ℝ) * η ^ 2) * Real.exp (-2 * (k : ℝ) * η ^ 2) ≤
        Real.exp (-α' * (k : ℝ) * η ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc μ.real _
        ≤ (1 / ε ^ 2) *
            (chernoffA k p η / (#H.verts : ℝ) + (D : ℝ) / (#H.edges : ℝ) * chernoffB k η) :=
          (measureReal_mono hsub (measure_ne_top μ _)).trans
            (typical_chernoff_bound hE hunif hdeg hk hp0 hp1 hm hn hη hε)
      _ = (1 / (nEff ^ (-(1 - α) / 2)) ^ 2) *
            (16 * distA k p *
              (Real.exp ((1 - α') * (k : ℝ) * η ^ 2) * Real.exp (-4 * (k : ℝ) * η ^ 2)) *
              (1 / (#H.verts : ℝ)) +
            8 * distB k *
              (Real.exp ((1 - α') * (k : ℝ) * η ^ 2) * Real.exp (-2 * (k : ℝ) * η ^ 2)) *
              (1 / nEff)) := by rw [hε2, chernoffA_def, chernoffB_def, hDE_eq]; ring
      _ ≤ (1 / (nEff ^ (-(1 - α) / 2)) ^ 2) *
            (16 * distA k p * Real.exp (-α' * (k : ℝ) * η ^ 2) * (1 / nEff) +
              16 * distB k * Real.exp (-α' * (k : ℝ) * η ^ 2) * (1 / nEff)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) hinv_le
              (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left he2 (by positivity)).trans
                (by nlinarith [Real.exp_pos (-α' * (k : ℝ) * η ^ 2)])) (by positivity)
      _ = 16 * (distA k p + distB k) * Real.exp (-α' * (k : ℝ) * η ^ 2) * nEff ^ (-α) := by
          rw [← hrpow_comb]; ring

private lemma pow_mul_sq_le_div_exp_sq_log_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    x ^ k * (k : ℝ) ^ 2 ≤ 4 / (Real.exp 2 * (Real.log x) ^ 2) := by
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
  set u : ℝ := (k : ℝ) * (-Real.log x) / 2
  have hu_nn : 0 ≤ u := by have := neg_pos.mpr hlog_neg; positivity
  have h1 : u * Real.exp (-u) ≤ Real.exp (-1) :=
    (show u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) from
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u - 1)])
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
  have h2 : u ^ 2 * Real.exp (-2 * u) ≤ (Real.exp 2)⁻¹ := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ u * Real.exp (-u)) h1 2
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
    simpa [Real.exp_neg, show (2 : ℕ) * (-u) = -2 * u by ring,
      show (2 : ℕ) * (-1 : ℝ) = -(2 : ℝ) by ring] using hsq
  rw [show Real.exp (-2 * u) = x ^ k by
    rw [show -2 * u = (k : ℝ) * Real.log x by simp only [u]; ring,
      Real.exp_nat_mul, Real.exp_log hx0]] at h2
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 2) (sq_pos_of_neg hlog_neg))]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le
  rw [mul_inv_cancel₀ (Real.exp_pos 2).ne',
    show u ^ 2 = (k : ℝ) ^ 2 * (Real.log x) ^ 2 / 4 by simp only [u]; ring] at h3
  linarith

/-- **Typical Disjointness Probability Bound** (repaired threshold `nEff ^ (-(1 - α) / 2)`): for
almost all `m`-element vertex subsets `A` (`m = p * |V|`), the fraction of hyperedges disjoint from
`A` deviates from `(1 - p)^k` by less than `(|E| / D) ^ (-(1 - α) / 2)`. -/
theorem typical_disjoint_prob_bound [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m : ℕ} {p α : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : max (4 * (k : ℝ) ^ 2) (2 * (k : ℝ) / (p * (1 - p))) ≤ (#H.verts : ℝ))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let μ := ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))
    let nEff := (#H.edges : ℝ) / (D : ℝ)
    μ.real {A | nEff ^ (-(1 - α) / 2) ≤ |(hitsLaw H A).real {0} - (1 - p) ^ k|} ≤
      corThm0Const * (1 - p) ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / p ∧
    corThm0Const * (1 - p) ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / p ≤
      (4 * corThm0Const) / (Real.exp 2 * p * (Real.log (1 - p)) ^ 2) * nEff ^ (-α) := by
  intro μ nEff
  obtain ⟨_, hnEff_pos, hnEff_le_n⟩ := card_edges_div_maxDeg_pos_and_le hE hunif hdeg hk
  obtain ⟨hn_pos, hm_le, hk_le, hn2, _⟩ :=
    typical_params hk hp0 hp1 hm ((le_max_left _ _).trans hn)
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_4k2 : 4 * (k : ℝ) ^ 2 ≤ (#H.verts : ℝ) := (le_max_left _ _).trans hn
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (H.verts.powersetCard m).finite_toSet
      (Finset.powersetCard_nonempty.mpr hm_le)
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure #H.verts m k) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le hk_le
  set ε : ℝ := nEff ^ (-(1 - α) / 2)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hnEff_pos _
  let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hδ : |(TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {0} - (1 - p) ^ k| ≤
      (k : ℝ) / (#H.verts : ℝ) := by
    have habs := (abs_measureReal_sub_le_distTV
        (TauCeti.Probability.hypergeometricMeasure #H.verts m k) (ProbabilityTheory.binomial k pI)
        {0}).trans (distTV_hypergeometric_binomial_le hk hk_le hm_le hn2 pI
          (by simp only [pI, hm, mul_div_cancel_right₀ _ hn_pos.ne']))
    simp only [ProbabilityTheory.binomial_real_singleton, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, Nat.sub_zero, one_mul, pI] at habs
    refine habs.trans ?_; rw [div_le_div_iff₀ (by linarith) hn_pos]
    have : (k : ℝ) ≤ (#H.verts : ℝ) := Nat.cast_le.mpr hk_le; nlinarith
  have h2δ_le_ε : 2 * ((k : ℝ) / (#H.verts : ℝ)) ≤ ε := by
    have h1 : 2 * ((k : ℝ) / (#H.verts : ℝ)) ≤ (#H.verts : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsqrt : 2 * (k : ℝ) ≤ Real.sqrt (#H.verts : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
      have hrp : (#H.verts : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (#H.verts : ℝ) / (#H.verts : ℝ) := by
        rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, eq_div_iff hn_pos.ne',
          inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]
      rw [hrp, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hsqrt hn_pos.le
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [hα.1])).trans
      (Real.rpow_le_rpow_of_nonpos hnEff_pos hnEff_le_n (by linarith [hα.2])))
  have hsub : {A : Finset V | ε ≤ |(hitsLaw H A).real {0} - (1 - p) ^ k|} ⊆
      {A : Finset V | ε / 2 ≤ |(hitsLaw H A).real {0} -
        (TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {0}|} := fun A hA ↦ by
    rw [Set.mem_ofPred_eq] at hA ⊢
    linarith [abs_sub_le ((hitsLaw H A).real {0})
      ((TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {0}) ((1 - p) ^ k)]
  have hC0 : hypgC k 0 p / (#H.verts : ℝ) + hypgC' k 0 p * (D : ℝ) / (#H.edges : ℝ) ≤
      (10 * Real.exp 1 + 13 / 10) * (1 - p) ^ k * (k : ℝ) ^ 2 / (p * nEff) := by
    have hinv_le : (1 : ℝ) / (#H.verts : ℝ) ≤ 1 / nEff :=
      one_div_le_one_div_of_le hnEff_pos hnEff_le_n
    have hterm1 : hypgC k 0 p / (#H.verts : ℝ) ≤
        10 * Real.exp 1 * (1 - p) ^ k * (k : ℝ) ^ 2 / (p * nEff) := by
      have h1 : hypgC k 0 p ≤ 10 * Real.exp 1 * (1 - p) ^ k * (k : ℝ) ^ 2 / p := by
        rw [hypgC_def, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_zero, pow_zero,
          Nat.sub_zero, show (1 - p) ^ (2 * k) = (1 - p) ^ (2 * k - 1) * (1 - p) by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        have hrew : 2 * Real.exp 1 * 1 * 1 * ((1 - p) ^ (2 * k - 1) * (1 - p)) * (k : ℝ) *
              (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ)) =
            2 * Real.exp 1 * (1 - p) ^ (2 * k - 1) * (k : ℝ) *
              (((k : ℝ) - 1) + 4 * (k : ℝ) * p * (1 - p)) / p := by field_simp [hp0.ne', hq.ne']
        rw [hrew]; refine div_le_div_of_nonneg_right ?_ hp0.le
        have hq_pow : (1 - p) ^ (2 * k - 1) ≤ (1 - p) ^ k :=
          pow_le_pow_of_le_one hq.le (by linarith) (by omega)
        have hinner : ((k : ℝ) - 1) + 4 * (k : ℝ) * p * (1 - p) ≤ 5 * (k : ℝ) := by
          have : p * (1 - p) ≤ 1 := by nlinarith
          nlinarith
        have hinner_nn : 0 ≤ ((k : ℝ) - 1) + 4 * (k : ℝ) * p * (1 - p) := by
          have : 0 ≤ 4 * (k : ℝ) * p * (1 - p) := by positivity
          linarith
        exact (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (Nat.cast_nonneg k))
          hinner hinner_nn (by positivity)).trans_eq (by ring)
      exact ((div_le_div_of_nonneg_right h1 hn_pos.le).trans_eq (mul_one_div _ _).symm).trans
        ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq (by ring))
    have hterm2 : hypgC' k 0 p * (D : ℝ) / (#H.edges : ℝ) ≤
        (13 / 10 : ℝ) * (1 - p) ^ k * (k : ℝ) ^ 2 / (p * nEff) := by
      have hDE : (D : ℝ) / (#H.edges : ℝ) = 1 / nEff := by simp only [nEff, one_div, inv_div]
      rw [hypgC'_def, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        mul_one, mul_div_assoc, hDE]
      have h1 : (1 - p) ^ k * (13 / 10 : ℝ) * (k : ℝ) ≤
          (1 - p) ^ k * (13 / 10 : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have h2 := mul_le_mul h1 ((one_le_div hp0).mpr hp1.le) zero_le_one (by positivity)
      rw [mul_one] at h2
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
    exact (add_le_add hterm1 hterm2).trans_eq (by ring)
  have hconst : 4 * (10 * Real.exp 1 + 13 / 10) ≤ corThm0Const := by
    rw [corThm0Const_def]; linarith [Real.exp_one_lt_d9]
  constructor
  · calc μ.real {A | ε ≤ |(hitsLaw H A).real {0} - (1 - p) ^ k|}
        ≤ (1 / (ε / 2) ^ 2) *
            ((10 * Real.exp 1 + 13 / 10) * (1 - p) ^ k * (k : ℝ) ^ 2 / (p * nEff)) :=
          ((measureReal_mono hsub (measure_ne_top μ _)).trans
            (prob_abs_hitsLaw_sub_ge_le hE hunif hdeg hk (Nat.zero_le k) hp0 hp1 hm
              (hn_pointwise_of_hn (Nat.zero_le k) hp0 hp1 hn) (half_pos hε_pos))).trans
            (mul_le_mul_of_nonneg_left hC0 (by positivity))
      _ = (4 * (10 * Real.exp 1 + 13 / 10)) *
            ((1 - p) ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / p) := by
          rw [← rpow_half_sq_mul_inv hnEff_pos α]; simp only [ε]; ring
      _ ≤ corThm0Const * (1 - p) ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / p := by
          have hnn : 0 ≤ (1 - p) ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / p := by
            have := Real.rpow_nonneg hnEff_pos.le (-α); positivity
          simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_right hconst hnn
  · have hana := pow_mul_sq_le_div_exp_sq_log_sq hq (by linarith) k
    have hfac_nn : 0 ≤ corThm0Const * nEff ^ (-α) / p := by
      have := Real.rpow_nonneg hnEff_pos.le (-α); rw [corThm0Const_def]; positivity
    exact (by ring : corThm0Const * (1 - p) ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / p =
        ((1 - p) ^ k * (k : ℝ) ^ 2) * (corThm0Const * nEff ^ (-α) / p)).trans_le
      ((mul_le_mul_of_nonneg_right hana hfac_nn).trans_eq (by ring))

/-- **Typical Confinement Probability Bound** (repaired threshold `nEff ^ (-(1 - α) / 2)`): for
almost all `m`-element vertex subsets `A` (`m = p * |V|`), `confinementProb H A` deviates from
`p^k` by less than `(|E| / D) ^ (-(1 - α) / 2)`. -/
theorem typical_confinement_prob_bound [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m : ℕ} {p α : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : max (4 * (k : ℝ) ^ 2) (2 * (k : ℝ) / (p * (1 - p))) ≤ (#H.verts : ℝ))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let μ := ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))
    let nEff := (#H.edges : ℝ) / (D : ℝ)
    μ.real {A | nEff ^ (-(1 - α) / 2) ≤ |confinementProb H A - p ^ k|} ≤
      corThm0Const * p ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / (1 - p) ∧
    corThm0Const * p ^ k * (k : ℝ) ^ 2 * nEff ^ (-α) / (1 - p) ≤
      (4 * corThm0Const) / (Real.exp 2 * (1 - p) * (Real.log p) ^ 2) * nEff ^ (-α) := by
  classical
  intro μ nEff
  obtain ⟨_, hm_le, _, _, _⟩ := typical_params hk hp0 hp1 hm ((le_max_left _ _).trans hn)
  have hdisj := typical_disjoint_prob_bound hE hunif hdeg hk (sub_pos.mpr hp1) (by linarith)
    (show ((#H.verts - m : ℕ) : ℝ) = (1 - p) * (#H.verts : ℝ) by rw [Nat.cast_sub hm_le, hm]; ring)
    (by simpa only [sub_sub_cancel, mul_comm (1 - p) p] using hn) hα
  simp only [sub_sub_cancel] at hdisj
  have hcompl_prob : ∀ A : Finset V, confinementProb H A = (hitsLaw H (H.verts \ A)).real {0} := by
    intro A; rw [confinementProb_def, hitsLaw_real_singleton]
    have hset_eq : confinedEdges H A = edgesWithHits H (H.verts \ A) 0 := by
      ext e
      simp only [mem_confinedEdges, mem_edgesWithHits, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, Finset.mem_sdiff, Finset.subset_iff]
      exact and_congr_right fun he ↦
        ⟨fun hsub v ⟨hve, _, hvA⟩ ↦ hvA (hsub hve),
         fun h0 v hve ↦ by_contra fun hvA ↦ h0 v ⟨hve, H.inc_subset_verts he hve, hvA⟩⟩
    rw [hset_eq]
  have hmeas_eq :
      μ.real {A | nEff ^ (-(1 - α) / 2) ≤ |confinementProb H A - p ^ k|} =
        (ProbabilityTheory.uniformOn
          (H.verts.powersetCard (#H.verts - m) : Set (Finset V))).real
            {B | nEff ^ (-(1 - α) / 2) ≤ |(hitsLaw H B).real {0} - p ^ k|} := by
    rw [uniformOn_finset_real_eq_card_div, uniformOn_finset_real_eq_card_div,
      Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_symm hm_le]
    congr 1
    exact_mod_cast Finset.card_nbij' (fun A ↦ H.verts \ A) (fun B ↦ H.verts \ B)
      (fun A hA ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
          Set.mem_ofPred_eq] at hA ⊢
        refine ⟨⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hA.1.1, hA.1.2]⟩, ?_⟩
        simpa only [← hcompl_prob A] using hA.2)
      (fun B hB ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
          Set.mem_ofPred_eq] at hB ⊢
        refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff_of_subset hB.1.1, hB.1.2]; omega
        · rw [hcompl_prob (H.verts \ B), Finset.sdiff_sdiff_eq_self hB.1.1]; exact hB.2)
      (fun A hA ↦ Finset.sdiff_sdiff_eq_self
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1).1)
      (fun B hB ↦ Finset.sdiff_sdiff_eq_self
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).1).1)
  rw [hmeas_eq]; exact hdisj

private lemma distA_add_distB_le {k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) :
    distA k p + distB k ≤ 12 * ((k : ℝ) ^ 4 / (p * (1 - p))) := by
  have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hpq_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hk_sq : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have hinner : ((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ) ≤ 2 * (k : ℝ) / (p * (1 - p)) := by
    have h4k : 4 * (k : ℝ) ≤ (k : ℝ) / (p * (1 - p)) := (le_div_iff₀ hpq_pos).mpr (by nlinarith)
    have hk1 : ((k : ℝ) - 1) / (p * (1 - p)) ≤ (k : ℝ) / (p * (1 - p)) :=
      div_le_div_of_nonneg_right (by linarith) hpq_pos.le
    rw [two_mul, add_div]; linarith
  have hA : distA k p ≤ 4 * Real.exp 1 * ((k : ℝ) ^ 4 / (p * (1 - p))) := by
    rw [distA_def]
    have hnn : 0 ≤ ((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ) := by
      linarith [div_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) hpq_pos.le]
    have h1 := mul_le_mul_of_nonneg_left hk_sq (by positivity : 0 ≤ (Real.exp 1 / 2) * (k : ℝ))
    exact (mul_le_mul h1 hinner hnn (by positivity)).trans_eq (by ring)
  have hB : distB k ≤ (13 / 40 : ℝ) * ((k : ℝ) ^ 4 / (p * (1 - p))) := by
    rw [distB_def, mul_assoc]
    have hk3 : (k : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 4 := by
      have h3 : (k : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 3 :=
        (mul_le_mul_of_nonneg_left hk_sq (Nat.cast_nonneg k)).trans_eq (by ring)
      have h34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
        simpa [pow_succ] using mul_le_mul_of_nonneg_left h1k (pow_nonneg (Nat.cast_nonneg k) 3)
      linarith
    exact mul_le_mul_of_nonneg_left (hk3.trans ((le_div_iff₀ hpq_pos).mpr
      (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4]))) (by norm_num)
  have hconst : 4 * Real.exp 1 + 13 / 40 ≤ 12 := by linarith [Real.exp_one_lt_d9]
  exact ((add_le_add hA hB).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hconst (by positivity))

/-- **Typical-Case Showcase Theorem** (`cor:fraction-show`, with repaired threshold
`n ^ (-β * (1 - α) / 2)` in part (iii)): if `H` is `k`-uniform on `n ≥ 4 k² / (p (1 - p))`
vertices and every vertex belongs to at most an `n ^ (-β)`-fraction of the edges, then with
universal explicit constants `12`, `192`, and `corThm0Const = 114`, almost all `m`-element subsets
satisfy the binomial TV, Chernoff tail, and confinement bounds. -/
theorem typical_behavior_showcase [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k m : ℕ} {p β : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1)
    (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : 4 * (k : ℝ) ^ 2 / (p * (1 - p)) ≤ (#H.verts : ℝ))
    (hdeg : ∀ v ∈ H.verts, (H.degree v : ℝ) / (#H.edges : ℝ) ≤ (#H.verts : ℝ) ^ (-β)) :
    let μ := ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))
    let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
    (∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      μ.real {A | ¬ (distTV (hitsLaw H A) (ProbabilityTheory.binomial k pI) ≤
          (#H.verts : ℝ) ^ (-β * (1 - α) / 2) + ((k : ℝ) - 1) / ((#H.verts : ℝ) - 1))} ≤
        12 * ((k : ℝ) ^ 4 / (p * (1 - p))) * (#H.verts : ℝ) ^ (-α * β)) ∧
    (∀ {α α' η : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ α' → 0 ≤ η →
      μ.real {A | ¬ ((hitsLaw H A).real {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * p|} ≤
          2 * Real.exp (-2 * (k : ℝ) * η ^ 2) +
            Real.exp (-(1 - α') * (k : ℝ) * η ^ 2 / 2) * (#H.verts : ℝ) ^ (-β * (1 - α) / 2))} ≤
        192 * ((k : ℝ) ^ 4 / (p * (1 - p))) * Real.exp (-α' * (k : ℝ) * η ^ 2) *
          (#H.verts : ℝ) ^ (-α * β)) ∧
    (∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      μ.real {A | ¬ (|confinementProb H A - p ^ k| ≤ (#H.verts : ℝ) ^ (-β * (1 - α) / 2))} ≤
        corThm0Const * ((k : ℝ) ^ 2 / (1 - p)) * p ^ k * (#H.verts : ℝ) ^ (-α * β)) := by
  intro μ pI
  have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hpq_le1 : p * (1 - p) ≤ 1 := by nlinarith
  have hn_max : max (4 * (k : ℝ) ^ 2) (2 * (k : ℝ) / (p * (1 - p))) ≤ (#H.verts : ℝ) :=
    max_le (((le_div_iff₀ hpq_pos).mpr (by nlinarith)).trans hn)
      ((div_le_div_of_nonneg_right (by nlinarith) hpq_pos.le).trans hn)
  obtain ⟨hn_pos, hm_le, _, _, _⟩ := typical_params hk hp0 hp1 hm ((le_max_left _ _).trans hn_max)
  have hV_ne : H.verts.Nonempty := Finset.card_pos.mp (by exact_mod_cast hn_pos)
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (H.verts.powersetCard m).finite_toSet
      (Finset.powersetCard_nonempty.mpr hm_le)
  set D : ℕ := maxDegree H
  have hdegD : ∀ v ∈ H.verts, H.degree v ≤ D := fun _ hv ↦ degree_le_maxDegree hv
  obtain ⟨hD_pos, hnEff_pos, _⟩ := card_edges_div_maxDeg_pos_and_le hE hunif hdegD hk
  set nEff : ℝ := (#H.edges : ℝ) / (D : ℝ)
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hnβ_le_nEff : (#H.verts : ℝ) ^ β ≤ nEff := by
    obtain ⟨v_max, hv_max, hD_eq⟩ := Finset.exists_mem_eq_sup H.verts hV_ne H.degree
    have hfrac : (D : ℝ) / (#H.edges : ℝ) ≤ (#H.verts : ℝ) ^ (-β) := by
      simpa only [D, maxDegree_def, ← hD_eq] using hdeg v_max hv_max
    rw [Real.rpow_neg hn_pos.le] at hfrac
    simpa only [inv_inv, inv_div, nEff] using inv_anti₀ (div_pos hD_pos hE_pos) hfrac
  have hnb_pos : 0 < (#H.verts : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hthresh : ∀ {α : ℝ}, α ≤ 1 →
      nEff ^ (-(1 - α) / 2) ≤ (#H.verts : ℝ) ^ (-β * (1 - α) / 2) := fun {α} hα1 ↦
    (Real.rpow_le_rpow_of_nonpos hnb_pos hnβ_le_nEff (by linarith)).trans_eq
      (by rw [← Real.rpow_mul hn_pos.le]; congr 1; ring)
  have hexcept : ∀ {α : ℝ}, 0 ≤ α → nEff ^ (-α) ≤ (#H.verts : ℝ) ^ (-α * β) := fun {α} hα0 ↦
    (Real.rpow_le_rpow_of_nonpos hnb_pos hnβ_le_nEff (by linarith)).trans_eq
      (by rw [← Real.rpow_mul hn_pos.le]; congr 1; ring)
  have hAB := distA_add_distB_le hk hp0 hp1
  refine ⟨fun {α} hα ↦ ?_, fun {α α' η} hα hα' hη ↦ ?_, fun {α} hα ↦ ?_⟩
  · have htf := (typical_fraction_bounds hE hunif hdegD hk hp0 hp1 hm hn_max (α := α)).1
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (htf.trans
      (mul_le_mul hAB (hexcept hα.1) (Real.rpow_nonneg hnEff_pos.le _) (by positivity)))
    exact fun _ hA hgood ↦ hA (hgood.2.le.trans (add_le_add (hthresh hα.2) le_rfl))
  · have htf := (typical_fraction_bounds hE hunif hdegD hk hp0 hp1 hm hn_max (α := α)).2 hη hα'
    have h1 : 16 * (distA k p + distB k) * Real.exp (-α' * (k : ℝ) * η ^ 2) ≤
        192 * ((k : ℝ) ^ 4 / (p * (1 - p))) * Real.exp (-α' * (k : ℝ) * η ^ 2) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB (by norm_num))
        (Real.exp_pos _).le).trans_eq (by ring)
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (htf.trans
      (mul_le_mul h1 (hexcept hα.1) (Real.rpow_nonneg hnEff_pos.le _) (by positivity)))
    exact fun _ hA hgood ↦ hA (hgood.1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hthresh hα.2) (Real.exp_pos _).le)))
  · have htc := (typical_confinement_prob_bound hE hunif hdegD hk hp0 hp1 hm hn_max hα).1
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans ((htc.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hexcept hα.1)
        (by have := sub_pos.mpr hp1; rw [corThm0Const_def]; positivity)))
    intro _ hA
    rw [Set.mem_ofPred_eq] at hA ⊢
    push Not at hA
    exact (hthresh hα.2).trans hA.le

end TypicalCaseTheorems

/-! ### Section 2: Worst-case confinement probability lower bounds -/

section ConfinementLowerBounds

variable {V E : Type*}

/-- Exact binomial identity connecting the two forms of the complete-hypergraph confinement
probability: `{m choose k} / {n choose k} = {n - k choose m - k} / {n choose m}` for `k ≤ m ≤ n`. -/
theorem choose_div_choose_eq_choose_sub {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (m.choose k : ℝ) / (n.choose k : ℝ) = ((n - k).choose (m - k) : ℝ) / (n.choose m : ℝ) := by
  have h := congrArg (fun ν : Measure ℕ ↦ ν.real {k})
    (TauCeti.Probability.hypergeometricMeasure_comm n m k)
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hmn k,
    TauCeti.Probability.hypergeometricMeasure_real_singleton (hkm.trans hmn) k,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hkm hnot)] at h
  simpa only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
    one_mul] using h

private lemma convexOn_rpow_base {p : ℝ} (hp0 : 0 < p) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ p ^ x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.rpow_def_of_pos hp0]
  have hconv := convexOn_exp.2 (Set.mem_univ (Real.log p * x)) (Set.mem_univ (Real.log p * y))
    ha hb hab
  simp only [smul_eq_mul] at hconv
  convert hconv using 2; ring

private lemma exists_mem_ge_of_avg_ge {α : Type*} {s : Finset α} {f : α → ℝ} {c : ℝ}
    (hs : s.Nonempty) (havg : c ≤ (#s : ℝ)⁻¹ * ∑ a ∈ s, f a) : ∃ a ∈ s, c ≤ f a := by
  have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  by_contra hnone; push Not at hnone
  have hlt := Finset.sum_lt_sum_of_nonempty hs hnone
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hs_pos)
  rw [inv_mul_cancel_left₀ hs_pos.ne'] at hmul
  linarith

/-- **General Worst-Case Confinement Existence Lower Bound**: for every (possibly non-uniform)
multi-hypergraph `H` with at least one edge and `|V| ≥ 1 / (p (1 - p))` (`0 < p < 1`), there
exists a `⌊p |V|⌋`-element vertex subset `A ⊆ H.verts` with confinement probability at least
`p ^ (avgUniformity H) - 2 * avgUniformity H / |V|`. -/
theorem exists_subset_confinementProb_ge_general [DecidableEq V] {H : MultiHypergraph V E} {p : ℝ}
    (hE : H.edges.Nonempty) (hp0 : 0 < p) (hp1 : p < 1)
    (hn : 1 / (p * (1 - p)) ≤ (#H.verts : ℝ)) :
    ∃ A ∈ H.verts.powersetCard ⌊p * (#H.verts : ℝ)⌋₊,
      p ^ avgUniformity H - 2 * avgUniformity H / (#H.verts : ℝ) ≤ confinementProb H A := by
  set n : ℕ := #H.verts
  set m : ℕ := ⌊p * (n : ℝ)⌋₊
  set s : Finset (Finset V) := H.verts.powersetCard m
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) :=
    ((le_div_iff₀ hpq_pos).mpr (by nlinarith [sq_nonneg (p - 1 / 2)])).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (n : ℝ))
  have hm_le_real : (m : ℝ) ≤ p * (n : ℝ) := Nat.floor_le (by positivity)
  have hm_gt_real : p * (n : ℝ) - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (p * (n : ℝ))]
  have hm_le_n : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by nlinarith)
  set p' : ℝ := (m : ℝ) / (n : ℝ)
  have hp'_nn : 0 ≤ p' := by positivity
  have hp'_le_p : p' ≤ p := (div_le_iff₀ hn_pos).mpr hm_le_real
  have hp_sub_p' : p - p' ≤ 1 / (n : ℝ) := by
    have : (p - p') * (n : ℝ) = p * (n : ℝ) - (m : ℝ) := by simp only [p']; field_simp [hn_pos.ne']
    rw [le_div_iff₀ hn_pos]; linarith
  let p'I : unitInterval := ⟨p', hp'_nn, hp'_le_p.trans hp1.le⟩
  have hedge : ∀ e ∈ H.edges,
      p ^ (#(H.inc e) : ℝ) - 2 * (#(H.inc e) : ℝ) / (n : ℝ) ≤
        (#s : ℝ)⁻¹ * ∑ A ∈ s, (if H.inc e ⊆ A then (1 : ℝ) else 0) := by
    intro e he
    have hiff : ∀ A : Finset V, H.inc e ⊆ A ↔ #(A ∩ H.inc e) = #(H.inc e) := fun A ↦
      ⟨fun hsub ↦ by rw [Finset.inter_eq_right.mpr hsub],
       fun hcard ↦ (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard.ge) ▸
         Finset.inter_subset_left⟩
    have havg_e : (#s : ℝ)⁻¹ * ∑ A ∈ s, (if H.inc e ⊆ A then (1 : ℝ) else 0) =
        (TauCeti.Probability.hypergeometricMeasure n m #(H.inc e)).real {#(H.inc e)} := by
      rw [← avg_indicator_card_inter_eq H.verts (H.inc e) (H.inc_subset_verts he) m #(H.inc e)]
      congr 1; exact Finset.sum_congr rfl fun A _ ↦ by simp only [hiff A]
    rw [havg_e]; set j : ℕ := #(H.inc e)
    have hj_le : j ≤ n := Finset.card_le_card (H.inc_subset_verts he)
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · rw [hj0, TauCeti.Probability.hypergeometricMeasure_zero_sample hm_le_n]; simp
    · have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure n m j) :=
        TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le_n hj_le
      have habs := (abs_measureReal_sub_le_distTV
          (TauCeti.Probability.hypergeometricMeasure n m j)
          (ProbabilityTheory.binomial j p'I) {j}).trans
        (distTV_hypergeometric_binomial_le hj_pos hj_le hm_le_n hn2 p'I rfl)
      rw [ProbabilityTheory.binomial_real_self] at habs
      have hhyp_ge : p' ^ j - ((j : ℝ) - 1) / ((n : ℝ) - 1) ≤
          (TauCeti.Probability.hypergeometricMeasure n m j).real {j} := by
        have := (neg_le_abs _).trans habs; simp only [p'I] at this; linarith
      have hfrac : ((j : ℝ) - 1) / ((n : ℝ) - 1) ≤ (j : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hn_pos]
        have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le; nlinarith
      have hpow_diff : p ^ j - p' ^ j ≤ (j : ℝ) / (n : ℝ) := by
        have h1 := rpow_sub_rpow_le_mul_of_mem_Icc hp'_nn hp'_le_p hp1.le
          (Or.inl (by exact_mod_cast hj_pos : (1 : ℝ) ≤ (j : ℝ)))
        rw [Real.rpow_natCast, Real.rpow_natCast] at h1
        exact h1.trans
          ((mul_le_mul_of_nonneg_left hp_sub_p' (Nat.cast_nonneg j)).trans_eq (by ring))
      rw [Real.rpow_natCast]
      have : 2 * (j : ℝ) / (n : ℝ) = (j : ℝ) / (n : ℝ) + (j : ℝ) / (n : ℝ) := by ring
      linarith
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have havg_eq :
      (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges,
          (#s : ℝ)⁻¹ * ∑ A ∈ s, (if H.inc e ⊆ A then (1 : ℝ) else 0) =
        (#s : ℝ)⁻¹ * ∑ A ∈ s, confinementProb H A := by
    rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [confinementProb_def, div_eq_inv_mul, confinedEdges_def, Finset.card_filter]; push_cast; rfl
  have hsum_ge := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hedge)
    (inv_nonneg.mpr (Nat.cast_nonneg #H.edges))
  rw [havg_eq, Finset.sum_sub_distrib, mul_sub] at hsum_ge
  have hjensen : p ^ avgUniformity H ≤ (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, p ^ (#(H.inc e) : ℝ) := by
    have h := (convexOn_rpow_base hp0).map_sum_le (t := H.edges) (w := fun _ ↦ (#H.edges : ℝ)⁻¹)
      (p := fun e ↦ (#(H.inc e) : ℝ)) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hE_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    simpa only [avgUniformity_def, div_eq_inv_mul] using h
  have h2 : (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, 2 * (#(H.inc e) : ℝ) / (n : ℝ) =
      2 * avgUniformity H / (n : ℝ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, avgUniformity_def]; ring
  exact exists_mem_ge_of_avg_ge (Finset.powersetCard_nonempty.mpr hm_le_n) (by linarith)

/-- **General Worst-Case Confinement Lower Bound** (`cor:conf_lowerbound_main` &
`TH:worst_error_confine`, general part): every `(ε, p)`-confiner `H` on `|V| ≥ 1 / (p (1 - p))`
vertices with at least one edge satisfies
`ε ≥ p ^ (avgUniformity H) - 2 * avgUniformity H / |V|`. -/
theorem isConfiner_lower_bound_general [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hE : H.edges.Nonempty) (hp0 : 0 < p) (hp1 : p < 1)
    (hn : 1 / (p * (1 - p)) ≤ (#H.verts : ℝ)) (hconf : IsConfiner H ε p) :
    p ^ avgUniformity H - 2 * avgUniformity H / (#H.verts : ℝ) ≤ ε := by
  obtain ⟨A, hA, hlb⟩ := exists_subset_confinementProb_ge_general hE hp0 hp1 hn
  rw [Finset.mem_powersetCard] at hA
  exact hlb.trans (hconf A hA.1 hA.2)

/-- **Uniform Worst-Case Confinement Existence Lower Bound** (with repaired exact ratio
`{m choose k} / {n choose k}`): for a `k`-uniform multi-hypergraph `H` (`1 ≤ k`, `2 ≤ |V|`,
`H.edges.Nonempty`) and integral `m = p * |V|` (`p ∈ [0, 1]`), there exists an `m`-element vertex
subset `A ⊆ H.verts` with `p^k - (k - 1) / (|V| - 1) ≤ {m choose k} / {|V| choose k} ≤
confinementProb H A`. -/
theorem exists_subset_confinementProb_ge_uniform [DecidableEq V] {H : MultiHypergraph V E}
    {k m : ℕ} {p : ℝ} (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hk : 1 ≤ k)
    (hn2 : 2 ≤ #H.verts) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : (m : ℝ) = p * (#H.verts : ℝ)) :
    ∃ A ∈ H.verts.powersetCard m,
      p ^ k - ((k : ℝ) - 1) / ((#H.verts : ℝ) - 1) ≤
          (m.choose k : ℝ) / ((#H.verts).choose k : ℝ) ∧
        (m.choose k : ℝ) / ((#H.verts).choose k : ℝ) ≤ confinementProb H A := by
  let _ : MeasurableSpace (Finset V) := ⊤
  have : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  set s : Finset (Finset V) := H.verts.powersetCard m
  obtain ⟨e₀, he₀⟩ := hE
  have hk_le : k ≤ #H.verts := hunif e₀ he₀ ▸ Finset.card_le_card (H.inc_subset_verts he₀)
  have hn_pos : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : m ≤ #H.verts := by
    exact_mod_cast (show (m : ℝ) ≤ (#H.verts : ℝ) by rw [hm]; nlinarith)
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure #H.verts m k) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le hk_le
  have hhyp_eq : (TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {k} =
      (m.choose k : ℝ) / ((#H.verts).choose k : ℝ) := by
    rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hm_le k,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot)]; simp
  have hlb : p ^ k - ((k : ℝ) - 1) / ((#H.verts : ℝ) - 1) ≤
      (m.choose k : ℝ) / ((#H.verts).choose k : ℝ) := by
    have habs := (abs_measureReal_sub_le_distTV
        (TauCeti.Probability.hypergeometricMeasure #H.verts m k) (ProbabilityTheory.binomial k pI)
        {k}).trans (distTV_hypergeometric_binomial_le hk hk_le hm_le hn2 pI
        (by simp only [pI, hm, mul_div_cancel_right₀ _ hn_pos.ne']))
    rw [hhyp_eq, ProbabilityTheory.binomial_real_self] at habs
    have := (neg_le_abs _).trans habs; simp only [pI] at this; linarith
  have havg : (#s : ℝ)⁻¹ * ∑ A ∈ s, confinementProb H A =
      (m.choose k : ℝ) / ((#H.verts).choose k : ℝ) := by
    have hexp := expectation_edgesWithHits_div ⟨e₀, he₀⟩ hunif (m := m) k
    rw [hhyp_eq, Finset.integral_uniformOn_finset, smul_eq_mul] at hexp
    refine Eq.trans ?_ hexp
    congr 1; exact Finset.sum_congr rfl fun A _ ↦ by
      rw [confinementProb_def, edgesWithHits_eq_confinedEdges_of_isUniform hunif A]
  obtain ⟨A, hA, hA_ge⟩ := exists_mem_ge_of_avg_ge (Finset.powersetCard_nonempty.mpr hm_le) havg.ge
  exact ⟨A, hA, hlb, hA_ge⟩

/-- **Uniform Worst-Case Confinement Lower Bound** (`cor:conf_lowerbound_main` &
`TH:worst_error_confine`, uniform part, with repaired exact ratio `{m choose k} / {n choose k}`):
every `k`-uniform `(ε, p)`-confiner `H` (`1 ≤ k`, `2 ≤ |V|`, `H.edges.Nonempty`) with integral
`m = p * |V|` (`p ∈ [0, 1]`) satisfies `p^k - (k - 1) / (|V| - 1) ≤ {m choose k} / {|V| choose k}
≤ ε`. -/
theorem isConfiner_lower_bound_uniform [DecidableEq V] {H : MultiHypergraph V E} {k m : ℕ}
    {ε p : ℝ} (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hk : 1 ≤ k) (hn2 : 2 ≤ #H.verts)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : (m : ℝ) = p * (#H.verts : ℝ)) (hconf : IsConfiner H ε p) :
    p ^ k - ((k : ℝ) - 1) / ((#H.verts : ℝ) - 1) ≤
        (m.choose k : ℝ) / ((#H.verts).choose k : ℝ) ∧
      (m.choose k : ℝ) / ((#H.verts).choose k : ℝ) ≤ ε := by
  obtain ⟨A, hA, h1, h2⟩ := exists_subset_confinementProb_ge_uniform hE hunif hk hn2 hp0 hp1 hm
  rw [Finset.mem_powersetCard] at hA
  have hfl : ⌊p * (#H.verts : ℝ)⌋₊ = m := by rw [← hm, Nat.floor_natCast]
  exact ⟨h1, h2.trans (hconf A hA.1 (hfl.symm ▸ hA.2))⟩

end ConfinementLowerBounds

end

end Papers.arxiv_2601_20039
