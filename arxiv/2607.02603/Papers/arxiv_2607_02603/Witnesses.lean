module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Biondi, Mirco Tribastone, Max
   Tschaikowski, "Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs",
   arXiv:2607.02603, https://arxiv.org/abs/2607.02603. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02603.Background
public import Papers.arxiv_2607_02603.Batching
public import Papers.arxiv_2607_02603.ModularRoots
public import Papers.arxiv_2607_02603.RSC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module provides concrete, unconditional, non-degenerate intended-domain witnesses verifying
joint satisfiability of the hypotheses of all main definitions, lemmas, and theorems in
`Papers.arxiv_2607_02603` (`arXiv:2607.02603`).

## Main definitions

- `Papers.arxiv_2607_02603.sampleGraph`: 4-vertex loopless weighted directed graph whose coarsest
  stable coloring has 3 nontrivial blocks `{{0, 1}, {2}, {3}}`.
- `Papers.arxiv_2607_02603.sampleEdgePartition`: 2-batch edge partition of `sampleGraph` with
  nonempty inner-node sets `{0, 1}` and `{3}` and nonempty boundary node set `{2}`.
- `Papers.arxiv_2607_02603.denseSampleGraph`: 4-vertex weighted directed graph satisfying
  `n * log2Ceil n ≤ m` (`4 * 2 = 8 ≤ 12`).

## Main results

- `Papers.arxiv_2607_02603.witness_lemma_group`: joint non-vacuity witness for Appendix Lemma 1.
- `Papers.arxiv_2607_02603.witness_lemma_birthday_bound`: joint witness for Appendix Lemma 2.
- `Papers.arxiv_2607_02603.witness_rsc_and_batching`: joint non-degenerate witness for
  Definitions 1-5, Theorems 1 and 2 (including precision threshold `≤ 10⁻⁹`), and RBSC.
- `Papers.arxiv_2607_02603.witness_complexity_sparse_regime`: joint non-degenerate witness for
  the `O(nm)` and `O(n^2 m)` complexity bounds in Theorems 1 and 3.
-/

public section

namespace Papers.arxiv_2607_02603

open Cslib.SetPartition

/-- Concrete 4-vertex loopless weighted directed graph with twin nodes `0, 1` and asymmetric nodes
`2, 3`, whose coarsest stable coloring is `{{0, 1}, {2}, {3}}` (3 blocks). -/
def sampleGraph : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 2 => 2
    | 0, 3 => 1
    | 1, 2 => 2
    | 1, 3 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 3 => 3
    | 3, 2 => 4
    | _, _ => 0

/-- Nontrivial 2-batch edge partition of `sampleGraph` with inner sets `{0, 1}` and `{3}` and
boundary node `{2}`. -/
def sampleEdgePartition : EdgePartition sampleGraph where
  numBatches := 2
  batch := fun k ↦
    if k.val = 0 then {(0, 2), (0, 3), (1, 2), (1, 3), (2, 0)}
    else {(2, 1), (2, 3), (3, 2)}
  disjoint := fun k₁ k₂ hne ↦ by
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  cover := fun ⟨i, j⟩ ↦ by
    simp only [mem_edgeSet, Fin.exists_fin_two]
    fin_cases i <;> fin_cases j <;> decide

/-- Concrete 4-vertex weighted directed graph with `m = 12 ≥ 4 * 2 = n * log2Ceil n` edges. -/
def denseSampleGraph : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i.val < 2 then 2 else 3

private def twinColor (i : Fin 4) : ℕ :=
  if i.val ≤ 1 then 0 else i.val

private theorem sample_blockWeight_twin (i c : Fin 4) :
    blockWeight sampleGraph (Setoid.ker twinColor) i (Quotient.mk (Setoid.ker twinColor) c) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin 4 ↦ twinColor c = twinColor l), sampleGraph i l := by
  let : DecidableRel (Setoid.ker twinColor).r := fun x y ↦
    inferInstanceAs (Decidable (twinColor x = twinColor y))
  rw [blockWeight_mk_eq_sum_filter]
  rfl

private theorem sample_blockWeight_top (i c : Fin 4) :
    blockWeight sampleGraph ⊤ i (Quotient.mk ⊤ c) = ∑ l : Fin 4, sampleGraph i l := by
  let : DecidableRel (⊤ : Setoid (Fin 4)).r := fun _ _ ↦ isTrue trivial
  rw [blockWeight_mk_eq_sum_filter]
  simp

/-- Non-vacuity witness for Appendix Lemma 1 (`lemma_group`): `q = 64`, `k = 3`, `t = 2`,
`a = ![4, 12, 20]`, `coeffGcd a (2^64) = 2^2`. -/
theorem witness_lemma_group :
    ∃ (q k t : ℕ) (a : Fin k → ℤ),
      1 ≤ k ∧ 1 ≤ t ∧ coeffGcd a (2 ^ q) = 2 ^ t ∧
      Fintype.card { x : Fin k → ZMod (2 ^ q) // ∑ i : Fin k, (a i : ZMod (2 ^ q)) * x i = 0 } =
        2 ^ t * (2 ^ q) ^ (k - 1) := by
  let a : Fin 3 → ℤ := ![4, 12, 20]
  have hgcd : coeffGcd a (2 ^ 64) = 2 ^ 2 := by
    refine Nat.dvd_antisymm ?_ ?_
    · have h0 : (coeffGcd a (2 ^ 64) : ℤ) ∣ a 0 := coeffGcd_dvd_coeff a (2 ^ 64) 0
      exact Int.natCast_dvd_natCast.mp h0
    · refine dvd_coeffGcd_iff.mpr ⟨by norm_num, fun i ↦ ?_⟩
      fin_cases i <;> decide
  exact ⟨64, 3, 2, a, by norm_num, by norm_num, hgcd, lemma_group (by norm_num) a hgcd⟩

/-- Non-vacuity witness for Appendix Lemma 2 (`lemma_birthday_bound`): `q = 64`, `k = 1000`. -/
theorem witness_lemma_birthday_bound :
    ∃ (q k : ℕ), 64 ≤ q ∧ 1 ≤ k ∧ (k : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ) ∧
      (3 / 5 : ℝ) ≤ (wp (2 ^ q) k : ℝ) / ((2 ^ q : ℕ) : ℝ) ^ k := by
  have hk2 : ((1000 : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ 64 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  exact ⟨64, 1000, le_rfl, by norm_num, hk2, lemma_birthday_bound le_rfl (by norm_num) hk2⟩

/-- Joint non-degenerate witness for Definitions 1-5, Theorems 1 and 2 (both sharp and `≤ 10⁻⁹`
precision-threshold regimes), and Algorithm 2 (RBSC) on `sampleGraph` with `sampleEdgePartition`. -/
theorem witness_rsc_and_batching :
    ∃ (q : ℕ) (hcard : Fintype.card (Fin 4) ≤ 2 ^ q)
      (hout : ∀ i : Fin 4, ∃ j : Fin 4, sampleGraph i j ≠ 0),
      64 ≤ q ∧
      (Fintype.card (Fin 4) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) ∧
      (∀ i : Fin 4, ((∑ l : Fin 4, sampleGraph i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2)) ∧
      (∀ k : Fin sampleEdgePartition.numBatches, (innerNodes sampleEdgePartition k).Nonempty) ∧
      (boundaryNodes sampleEdgePartition).Nonempty ∧
      coarsestStableColoring sampleGraph ≠ ⊥ ∧
      coarsestStableColoring sampleGraph ≠ ⊤ ∧
      ((rscPMF sampleGraph q hcard ⊤).toOuterMeasure
        { K | K ≠ coarsestStableColoring sampleGraph }).toReal ≤ (10 : ℝ) ^ (-9 : ℤ) ∧
      ((batchedRoundPMF sampleGraph sampleEdgePartition hout q hcard).toOuterMeasure
        { H | ¬ IsStableColoring sampleGraph H }).toReal ≤ (10 : ℝ) ^ (-9 : ℤ) ∧
      IsStableColoring sampleGraph (rbscExact sampleGraph hout (M_b := 5) (by norm_num)).1 := by
  have hq : 64 ≤ 66 := by norm_num
  have hcard : Fintype.card (Fin 4) ≤ 2 ^ 66 := by norm_num
  have hout : ∀ i : Fin 4, ∃ j : Fin 4, sampleGraph i j ≠ 0 := by
    intro i
    fin_cases i
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  have hpow33 : (2 : ℝ) ^ ((66 : ℝ) / 2) = (2 ^ 33 : ℝ) := by
    have : ((66 : ℝ) / 2) = (33 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]
  have hn : (Fintype.card (Fin 4) : ℝ) ≤ (2 : ℝ) ^ ((66 : ℝ) / 2) := by
    rw [hpow33]; norm_num
  have hrow : ∀ i : Fin 4,
      ((∑ l : Fin 4, sampleGraph i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((66 : ℝ) / 2) := by
    intro i
    rw [hpow33]
    have hnat : ∑ l : Fin 4, sampleGraph i l ≤ 5 := by fin_cases i <;> decide
    have hcast : ((∑ l : Fin 4, sampleGraph i l : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hnat
    linarith [show (5 : ℝ) ≤ (2 ^ 33 : ℝ) by norm_num]
  have hin : ∀ k : Fin sampleEdgePartition.numBatches,
      (innerNodes sampleEdgePartition k).Nonempty := by
    intro k
    fin_cases k
    · refine ⟨0, (mem_innerNodes sampleEdgePartition ⟨0, by decide⟩ 0).mpr fun j hj ↦ ?_⟩
      fin_cases j <;> simp [sampleGraph, sampleEdgePartition] at hj ⊢
    · refine ⟨3, (mem_innerNodes sampleEdgePartition ⟨1, by decide⟩ 3).mpr fun j hj ↦ ?_⟩
      fin_cases j <;> simp [sampleGraph, sampleEdgePartition] at hj ⊢
  have hbd : (boundaryNodes sampleEdgePartition).Nonempty := by
    refine ⟨2, (mem_boundaryNodes sampleEdgePartition 2).mpr fun k hk ↦ ?_⟩
    have h := (mem_innerNodes sampleEdgePartition k 2).mp hk
    fin_cases k
    · have := h 1 (by decide); exact absurd this (by decide)
    · have := h 0 (by decide); exact absurd this (by decide)
  have hnot_bot : coarsestStableColoring sampleGraph ≠ ⊥ := by
    have htwin_st : IsStableColoring sampleGraph (Setoid.ker twinColor) := by
      rw [isStableColoring_iff]
      intro i j hij b
      refine Quotient.inductionOn b fun c ↦ ?_
      rw [sample_blockWeight_twin, sample_blockWeight_twin]
      have hij' : twinColor i = twinColor j := hij
      fin_cases i <;> fin_cases j <;> simp [twinColor] at hij'
      all_goals fin_cases c <;> decide
    have hle : Setoid.ker twinColor ≤ coarsestStableColoring sampleGraph := by
      rw [coarsestStableColoring_eq]
      exact le_coarsestStableColoringRefining sampleGraph le_top htwin_st
    intro hbot
    have h01 : coarsestStableColoring sampleGraph 0 1 :=
      hle (show twinColor 0 = twinColor 1 from by decide)
    rw [hbot] at h01
    have h01' : (0 : Fin 4) = 1 := h01
    exact absurd h01' (by decide)
  have hnot_top : coarsestStableColoring sampleGraph ≠ ⊤ := by
    intro htop
    have hst := isStableColoring_coarsestStableColoring sampleGraph
    rw [htop] at hst
    have h02 := (isStableColoring_iff sampleGraph ⊤).mp hst
      (show (⊤ : Setoid (Fin 4)) 0 2 from trivial) (Quotient.mk ⊤ 0)
    rw [sample_blockWeight_top, sample_blockWeight_top] at h02
    exact absurd h02 (by decide)
  have hprec :
      ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) * ((5 / 3 : ℝ) * (2 : ℝ) ^ (-((66 : ℝ) / 2))) ≤
        (10 : ℝ) ^ (-9 : ℤ) := by
    have hval : (2 : ℝ) ^ (-((66 : ℝ) / 2)) = ((2 ^ 33 : ℕ) : ℝ)⁻¹ := by
      rw [show -((66 : ℝ) / 2) = -((33 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hval]
    norm_num
  have hrsc : ((rscPMF sampleGraph 66 hcard ⊤).toOuterMeasure
      { K | K ≠ coarsestStableColoring sampleGraph }).toReal ≤ (10 : ℝ) ^ (-9 : ℤ) := by
    rw [coarsestStableColoring_eq]
    exact thm_rsc_error_prob_le_ten_neg_nine_of_precision sampleGraph hq hn hrow hcard hprec ⊤
  have hbatch := thm_batch_correct_prob_le_ten_neg_nine_of_precision sampleGraph
    sampleEdgePartition hout hq hn hrow hcard hprec
  have hrbsc := isStableColoring_rbscExact sampleGraph hout (M_b := 5) (by norm_num)
  exact ⟨66, hcard, hout, hq, hn, hrow, hin, hbd, hnot_bot, hnot_top, hrsc, hbatch, hrbsc⟩

/-- Joint non-degenerate witness for the `O(nm)` and `O(n^2 m)` complexity bounds in Theorems 1
and 3 (`denseSampleGraph` with `n = 4`, `m = 12 ≥ 4 * log2Ceil 4 = 8`). -/
theorem witness_complexity_sparse_regime :
    ∃ (hcard : Fintype.card (Fin 4) ≤ 2 ^ 64)
      (hout : ∀ i : Fin 4, ∃ j : Fin 4, denseSampleGraph i j ≠ 0),
      Fintype.card (Fin 4) * log2Ceil (Fintype.card (Fin 4)) ≤ nonzeroCount denseSampleGraph ∧
      rscExpectedTime denseSampleGraph 64 hcard ⊤ ≤
        7 * (Fintype.card (Fin 4) : ℝ) * (nonzeroCount denseSampleGraph : ℝ) ∧
      rbscExpectedTime denseSampleGraph hout 64 hcard (M_b := 4) (by norm_num) ≤
        13 * (Fintype.card (Fin 4) : ℝ) ^ 2 * (nonzeroCount denseSampleGraph : ℝ) ∧
      rbscSpace denseSampleGraph ≤ 6 * nonzeroCount denseSampleGraph := by
  have hcard : Fintype.card (Fin 4) ≤ 2 ^ 64 := by norm_num
  have hout : ∀ i : Fin 4, ∃ j : Fin 4, denseSampleGraph i j ≠ 0 := by
    intro i
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hn : (Fintype.card (Fin 4) : ℝ) ≤ (2 : ℝ) ^ ((64 : ℝ) / 2) := by
    have : ((64 : ℝ) / 2) = (32 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]
    norm_num
  have hnz : nonzeroCount denseSampleGraph = 12 := by
    rw [nonzeroCount_eq_card_filter]
    decide
  have hsparse :
      Fintype.card (Fin 4) * log2Ceil (Fintype.card (Fin 4)) ≤ nonzeroCount denseSampleGraph := by
    rw [hnz, Fintype.card_fin]
    have hlog : log2Ceil 4 ≤ 2 := log2Ceil_le_iff.mpr (by norm_num)
    omega
  exact ⟨hcard, hout, hsparse,
    thm_rsc_expected_time_le_nm denseSampleGraph le_rfl hn hcard hsparse ⊤,
    thm_rbsc_expected_time_le_n2m denseSampleGraph hout le_rfl hn hcard hsparse (M_b := 4)
      (by norm_num),
    thm_rbsc_space_le denseSampleGraph hout⟩

end Papers.arxiv_2607_02603
