module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Locally bipartite
   subgraphs via multicolor Ramsey numbers", arXiv:2608.02522v2, https://arxiv.org/abs/2608.02522v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.FractionalColoring.HallRatio
public import PaperLib.Combinatorics.GirthRamseyTheory.SubgraphGirthConjecture
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_02522.Defs

import PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring
import Papers.arxiv_2608_02522.AmenableParameters
import Papers.arxiv_2608_02522.RamseyLowerBound
import Papers.arxiv_2608_02522.VectorChromatic

/-!
# Locally Bipartite Subgraphs via $\chi$-Amenable Graph Parameters

This module establishes the general meta-theorem for $\chi$-amenable finite graph parameters and
derives the paper's main chromatic, infinite-chromatic, fractional-chromatic, Hall-ratio, and
strict-vector-chromatic subgraph theorems:

1. **Meta-theorem for $\chi$-amenable graph parameters**:
   `exists_subgraph_oddGirth_ge_of_isChiAmenable` proves in Lean with standard Lean axioms that for
   any $\chi$-amenable parameter `f`, odd integer `g ≥ 5`, and `ε > 0`, every sufficiently large
   `k` admits an iterated-exponential bound `exp^[(g - 3) / 2] (k ^ (3 + ε))` forcing any finite
   simple graph `G` with `f G ≥ exp^[(g - 3) / 2] (k ^ (3 + ε))` to contain a subgraph `G'` of
   extended odd girth at least `g` with `f G'.coe ≥ k`.
2. **Chromatic number main theorem, Mohar–Wu threshold resolution, and girth-`4` bound**:
   `exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge` and its spanning counterpart
   `exists_spanning_chromaticNumber_ge_and_eoddGirth_ge` specialize the meta-theorem to the
   chromatic number in Lean with standard Lean axioms, yielding the single-exponential triangle-free
   specializations `exists_triangleFree_subgraph_chromaticNumber_ge` and
   `exists_triangleFree_spanning_chromaticNumber_ge`, the pointwise-least odd-girth chromatic
   threshold function `exists_least_oddGirth_chromatic_threshold`, and the girth-`4` property
   `hasSubgraphGirthChromaticProperty_four` together with its single-exponential upper bound
   `exists_least_girth_four_threshold_le_exp` (improving Rödl's tower-type bound).
3. **Infinite graphs of infinite chromatic number**:
   `infinite_of_chromaticNumber_eq_top`,
   `exists_subgraph_chromaticNumber_eq_top_and_eoddGirth_ge`, and
   `exists_spanning_chromaticNumber_eq_top_and_eoddGirth_ge` prove in Lean with standard Lean
   axioms (via de Bruijn–Erdős compactness and an inductive sequence of pairwise vertex-disjoint
   finite high-chromatic subgraphs) that every simple graph with `chromaticNumber = ⊤` contains an
   infinite subgraph of infinite chromatic number and extended odd girth at least `g` for every odd
   `g ≥ 5`.
4. **Combined $\chi$-amenability and concrete parameter specializations**:
   `isChiAmenable_four_parameters` unites the $\chi$-amenability of `chromaticNumber`,
   `fractionalChromaticNumber`, `SimpleGraph.hallRatio`, and `strictVectorChromaticNumber`, and
   `exists_subgraph_fractionalChromaticNumber_ge_and_eoddGirth_ge`,
   `exists_subgraph_hallRatio_ge_and_eoddGirth_ge`, and
   `exists_subgraph_strictVectorChromaticNumber_ge_and_eoddGirth_ge` instantiate the meta-theorem
   for each parameter in Lean with standard Lean axioms (deducing the strict vector chromatic number
   case via `PaperLib.Analysis.Matrix.SpectralPartition.MultiwayPartition`).
5. **Non-degenerate intended-domain witnesses**:
   `exists_nondegenerate_finite_host_all_parameters`,
   `exists_nondegenerate_finite_host_and_subgraphs`, and `exists_nondegenerate_infinite_host`
   construct explicit non-bipartite finite and infinite host graphs of odd girth `3` satisfying all
   theorem hypotheses simultaneously.

## Main declarations

- **Meta-theorem**: `exists_subgraph_oddGirth_ge_of_isChiAmenable`.
- **Chromatic number, Mohar–Wu odd-girth thresholds, and girth `4`**:
  `exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge`,
  `exists_spanning_chromaticNumber_ge_and_eoddGirth_ge`,
  `exists_triangleFree_subgraph_chromaticNumber_ge`,
  `exists_triangleFree_spanning_chromaticNumber_ge`,
  `exists_least_oddGirth_chromatic_threshold`,
  `four_le_egirth_iff_five_le_eoddGirth`,
  `hasSubgraphGirthChromaticProperty_four`,
  `exists_least_girth_four_threshold_le_exp`.
- **Infinite-chromatic graphs**:
  `infinite_of_chromaticNumber_eq_top`,
  `exists_subgraph_chromaticNumber_eq_top_and_eoddGirth_ge`,
  `exists_spanning_chromaticNumber_eq_top_and_eoddGirth_ge`.
- **$\chi$-amenable parameters and specializations**:
  `isChiAmenable_four_parameters`,
  `exists_subgraph_fractionalChromaticNumber_ge_and_eoddGirth_ge`,
  `exists_subgraph_hallRatio_ge_and_eoddGirth_ge`,
  `exists_subgraph_strictVectorChromaticNumber_ge_and_eoddGirth_ge`.
- **Intended-domain witnesses**:
  `exists_nondegenerate_finite_host_all_parameters`,
  `exists_nondegenerate_finite_host_and_subgraphs`,
  `exists_nondegenerate_infinite_host`.

## Source correspondence

Corresponds to `general.tex`:
- Section 1 (`\label{con:erdhajnal}`, `\label{con:moharwu}`, `\label{thm:main}`,
  `\label{cor:infinite}`, `\label{thm:meta}`, `\label{thm:amenable}`, lines 180–222):
  `exists_subgraph_oddGirth_ge_of_isChiAmenable`,
  `exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge`,
  `exists_triangleFree_subgraph_chromaticNumber_ge`,
  `exists_least_oddGirth_chromatic_threshold`,
  `hasSubgraphGirthChromaticProperty_four`,
  `exists_least_girth_four_threshold_le_exp`,
  `exists_subgraph_chromaticNumber_eq_top_and_eoddGirth_ge`,
  `isChiAmenable_four_parameters`,
  `exists_subgraph_fractionalChromaticNumber_ge_and_eoddGirth_ge`,
  `exists_subgraph_hallRatio_ge_and_eoddGirth_ge`,
  `exists_subgraph_strictVectorChromaticNumber_ge_and_eoddGirth_ge`.
- Section 2 (`\label{sec:meta}`, `\label{def:amenability}`, proof of `\label{thm:meta}` on lines
  269–291): `exists_subgraph_oddGirth_ge_of_isChiAmenable`.
- Appendix A (`\label{app}`, proof of `\label{cor:infinite}` on lines 796–805):
  `infinite_of_chromaticNumber_eq_top`,
  `exists_subgraph_chromaticNumber_eq_top_and_eoddGirth_ge`,
  `exists_spanning_chromaticNumber_eq_top_and_eoddGirth_ge`.
-/

public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2608_02522

universe u

/-! ### 1. Meta-Theorem for $\chi$-Amenable Graph Parameters -/

section MetaTheorem

private lemma iteratedExp_mono (m : ℕ) : Monotone (Real.exp^[m]) := by
  induction m with
  | zero => exact fun _ _ h ↦ h
  | succ m ih =>
    intro x y hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Real.exp_le_exp.mpr (ih hxy)

private lemma self_le_iteratedExp (m : ℕ) (x : ℝ) : x ≤ Real.exp^[m] x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hexp := Real.add_one_le_exp (Real.exp^[m] x)
    linarith

private lemma zero_le_iteratedExp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.exp^[m] x :=
  hx.trans (self_le_iteratedExp m x)

private lemma sub_le_iteratedExp_sub (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v - u ≤ Real.exp^[m] v - Real.exp^[m] u := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha_nn : 0 ≤ Real.exp^[m] u := zero_le_iteratedExp m hu
    have hab : Real.exp^[m] u ≤ Real.exp^[m] v := iteratedExp_mono m huv
    have hexp_a : 1 ≤ Real.exp (Real.exp^[m] u) := Real.one_le_exp ha_nn
    have hexp_d : (Real.exp^[m] v - Real.exp^[m] u) + 1 ≤
        Real.exp (Real.exp^[m] v - Real.exp^[m] u) :=
      Real.add_one_le_exp _
    have hsplit : Real.exp (Real.exp^[m] v) =
        Real.exp (Real.exp^[m] u) * Real.exp (Real.exp^[m] v - Real.exp^[m] u) := by
      rw [← Real.exp_add]
      ring_nf
    have hstep : Real.exp^[m] v - Real.exp^[m] u ≤
        Real.exp (Real.exp^[m] v) - Real.exp (Real.exp^[m] u) := by
      rw [hsplit]
      nlinarith [ih]
    exact ih.trans hstep

private lemma three_mul_iteratedExp_le (q : ℕ) {u v : ℝ} (hu : 2 ≤ u) (huv : 3 * u ≤ v) :
    2 ≤ Real.exp^[q] u ∧ 3 * Real.exp^[q] u ≤ Real.exp^[q] v := by
  induction q with
  | zero => exact ⟨hu, huv⟩
  | succ q ih =>
    rcases ih with ⟨hA2, hAB⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hA_exp : 2 ≤ Real.exp (Real.exp^[q] u) := by
      linarith [Real.add_one_le_exp (Real.exp^[q] u)]
    have hdiff : 4 ≤ Real.exp^[q] v - Real.exp^[q] u := by linarith
    have hexp_diff : 3 ≤ Real.exp (Real.exp^[q] v - Real.exp^[q] u) := by
      linarith [Real.add_one_le_exp (Real.exp^[q] v - Real.exp^[q] u)]
    have hsplit : Real.exp (Real.exp^[q] v) =
        Real.exp (Real.exp^[q] v - Real.exp^[q] u) * Real.exp (Real.exp^[q] u) := by
      rw [← Real.exp_add]
      ring_nf
    refine ⟨hA_exp, ?_⟩
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hexp_diff (Real.exp_pos _).le

private lemma iteratedLog_ge_two_and_iteratedExp_inv (n : ℕ) {x : ℝ}
    (hx : Real.exp^[n] 2 ≤ x) :
    2 ≤ Real.log^[n] x ∧ Real.exp^[n] (Real.log^[n] x) = x := by
  induction n generalizing x with
  | zero => exact ⟨hx, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply' Real.exp n] at hx
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
    have hlog_ge : Real.exp^[n] 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
    obtain ⟨hge2, hinv⟩ := ih hlog_ge
    rw [Function.iterate_succ_apply Real.log n x, Function.iterate_succ_apply' Real.exp n]
    exact ⟨hge2, by rw [hinv, Real.exp_log hx_pos]⟩

private lemma exists_lt_oddCycleFamilyRamsey {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    ∃ K : ℕ, ℓ < oddCycleFamilyRamsey p K := by
  obtain ⟨K₁, hK₁⟩ := oddCycleFamilyRamsey_gt_iteratedLog_rpow hp (by norm_num : (0 : ℝ) < 1 / 6)
  let M : ℕ := max K₁ (max (ℓ + 1) (Nat.ceil (Real.exp^[p - 1] (Real.exp 6))))
  refine ⟨M, ?_⟩
  have hM_K₁ : K₁ ≤ M := le_max_left _ _
  have hM_ℓ : ℓ + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_exp : Real.exp^[p - 1] (Real.exp 6) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  have hlog_ge : Real.exp 6 ≤ Real.log^[p - 1] (M : ℝ) := by
    clear hK₁ hM_K₁ hM_ℓ
    have hgen : ∀ (n : ℕ) {y : ℝ}, Real.exp^[n] (Real.exp 6) ≤ y →
        Real.exp 6 ≤ Real.log^[n] y := by
      intro n
      induction n with
      | zero => exact fun h ↦ h
      | succ n ih =>
        intro y hy
        rw [Function.iterate_succ_apply' Real.exp n] at hy
        have hy_pos : 0 < y := (Real.exp_pos _).trans_le hy
        rw [Function.iterate_succ_apply Real.log n y]
        exact ih ((Real.le_log_iff_exp_le hy_pos).mpr hy)
    exact hgen (p - 1) hM_exp
  have hexp_eq : (1 / 3 - (1 / 6 : ℝ)) * (M : ℝ) = (M : ℝ) / 6 := by ring
  have hexp_nn : 0 ≤ (M : ℝ) / 6 := by positivity
  have hrpow_ge : Real.exp (M : ℝ) ≤
      (Real.log^[p - 1] (M : ℝ)) ^ ((1 / 3 - (1 / 6 : ℝ)) * (M : ℝ)) := by
    rw [hexp_eq]
    have h1 : Real.exp (M : ℝ) = (Real.exp 6) ^ ((M : ℝ) / 6) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 6), Real.log_exp]
      ring_nf
    rw [h1]
    exact Real.rpow_le_rpow (Real.exp_pos 6).le hlog_ge hexp_nn
  have hM_lt_exp : (ℓ : ℝ) < Real.exp (M : ℝ) := by
    have hℓ_M : (ℓ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM_ℓ
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hlt_real : (ℓ : ℝ) < (oddCycleFamilyRamsey p M : ℝ) :=
    (hM_lt_exp.trans_le hrpow_ge).trans (hK₁ M hM_K₁)
  exact Nat.cast_lt.mp hlt_real

private lemma factorial_mono {a b : ℕ} (hab : a ≤ b) : a.factorial ≤ b.factorial := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.factorial_succ]
    exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))

private lemma oddCycleFamilyRamsey_le_of_le_factorial {p M j : ℕ} (hp : 1 ≤ p) (hM2 : 2 ≤ M)
    (hj : j ≤ M) :
    oddCycleFamilyRamsey p j ≤ 3 * M.factorial := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [oddCycleFamilyRamsey_zero_colors hp]
    have hfac : 2 ≤ M.factorial := factorial_mono hM2
    omega
  · exact (oddCycleFamilyRamsey_le_three_mul_factorial hp hj_pos).trans
      (Nat.mul_le_mul_left 3 (factorial_mono hj))

private lemma m_lt_iteratedExp_half_of_ramsey_lt {p m k : ℕ} {C ε₀ : ℝ}
    (hC1 : 1 ≤ C) (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hm_exp : Real.exp^[p - 1] 2 ≤ (m : ℝ))
    (hm_C : Real.log (2 * C) / ((ε₀ / 100) * Real.log 2) ≤ (m : ℝ))
    (hm_inv : 1 / (ε₀ / 100) ≤ (m : ℝ))
    (hramsey :
      (Real.log^[p - 1] (m : ℝ)) ^ ((1 / 3 - ε₀ / 100) * (m : ℝ)) <
        2 * C * (k : ℝ) ^ (m + 1)) :
    (m : ℝ) < Real.exp^[p - 1] ((k : ℝ) ^ (3 + ε₀ / 2)) := by
  let δ : ℝ := ε₀ / 100
  have hδ_pos : 0 < δ := by positivity
  have hδ_bound : δ ≤ 1 / 200 := by dsimp [δ]; linarith
  obtain ⟨hbase2, hexp_inv⟩ := iteratedLog_ge_two_and_iteratedExp_inv (p - 1) hm_exp
  have hbase_pos : 0 < Real.log^[p - 1] (m : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hk2)
  have hlogk_pos : 0 < Real.log (k : ℝ) := hlog2_pos.trans_le hlogk_ge
  have hrpow_pos : 0 < (Real.log^[p - 1] (m : ℝ)) ^ ((1 / 3 - δ) * (m : ℝ)) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hlog_lt := Real.log_lt_log hrpow_pos hramsey
  rw [Real.log_rpow hbase_pos,
    Real.log_mul (by positivity : (2 * C) ≠ 0) (pow_pos hk_pos (m + 1)).ne',
    Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog_lt
  have hdiv_lt :
      (1 / 3 - δ) * Real.log (Real.log^[p - 1] (m : ℝ)) <
        Real.log (2 * C) / (m : ℝ) + (1 + 1 / (m : ℝ)) * Real.log (k : ℝ) := by
    have hdiv := (div_lt_div_iff_of_pos_right hm_pos).mpr hlog_lt
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    calc (1 / 3 - δ) * Real.log (Real.log^[p - 1] (m : ℝ))
        = (1 / 3 - δ) * (m : ℝ) * Real.log (Real.log^[p - 1] (m : ℝ)) / (m : ℝ) := by field_simp
      _ < (Real.log (2 * C) + ((m : ℝ) + 1) * Real.log (k : ℝ)) / (m : ℝ) := hdiv
      _ = Real.log (2 * C) / (m : ℝ) + (1 + 1 / (m : ℝ)) * Real.log (k : ℝ) := by field_simp
  have hterm1 : Real.log (2 * C) / (m : ℝ) ≤ δ * Real.log (k : ℝ) := by
    have h1 : Real.log (2 * C) ≤ (m : ℝ) * (δ * Real.log 2) :=
      (div_le_iff₀ (mul_pos hδ_pos hlog2_pos)).mp hm_C
    have h2 : Real.log (2 * C) / (m : ℝ) ≤ δ * Real.log 2 :=
      (div_le_iff₀ hm_pos).mpr (by linarith)
    exact h2.trans (mul_le_mul_of_nonneg_left hlogk_ge hδ_pos.le)
  have hterm2 : 1 / (m : ℝ) ≤ δ := by
    have h1 : 1 ≤ (m : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hm_inv
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  have hcomb :
      (1 / 3 - δ) * Real.log (Real.log^[p - 1] (m : ℝ)) <
        (1 + 2 * δ) * Real.log (k : ℝ) := by
    have hmul2 : (1 + 1 / (m : ℝ)) * Real.log (k : ℝ) ≤ (1 + δ) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogk_pos.le
    linarith
  have h13_pos : 0 < 1 / 3 - δ := by linarith
  have hcoef : 1 + 2 * δ ≤ (3 + ε₀ / 2) * (1 / 3 - δ) := by
    dsimp [δ]
    nlinarith
  have hlog2_lt : Real.log (Real.log^[p - 1] (m : ℝ)) < (3 + ε₀ / 2) * Real.log (k : ℝ) := by
    have hle_rhs : (1 + 2 * δ) * Real.log (k : ℝ) ≤
        ((3 + ε₀ / 2) * (1 / 3 - δ)) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hlogk_pos.le
    nlinarith [hcomb, hle_rhs]
  have hrpow_lt : Real.log^[p - 1] (m : ℝ) < (k : ℝ) ^ (3 + ε₀ / 2) := by
    rw [← Real.exp_log hbase_pos, Real.rpow_def_of_pos hk_pos, mul_comm (Real.log (k : ℝ))]
    exact Real.exp_lt_exp.mpr hlog2_lt
  rw [← hexp_inv]
  clear hramsey hlog_lt hdiv_lt hcomb hlog2_lt
  have hstrict : ∀ n : ℕ, StrictMono (Real.exp^[n]) := by
    intro n
    induction n with
    | zero => exact fun _ _ h ↦ h
    | succ n ih =>
      intro a b hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Real.exp_lt_exp.mpr (ih hab)
  exact hstrict (p - 1) hrpow_lt

private lemma two_add_mul_log_lt_rpow_base {k : ℕ} {ε₀ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2) (hk2 : 2 ≤ k)
    (hk_p1 : (4 + 32 / ε₀) ^ (4 / ε₀) < (k : ℝ)) :
    2 + 2 * (k : ℝ) ^ (3 + ε₀ / 2) * Real.log (2 * (k : ℝ) ^ (3 + ε₀ / 2)) <
      (k : ℝ) ^ (3 + ε₀) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  let X : ℝ := (k : ℝ) ^ (3 + ε₀ / 2)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hk_pos _
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogk_le : Real.log (k : ℝ) ≤ (4 / ε₀) * (k : ℝ) ^ (ε₀ / 4) := by
    have hz_pos : 0 < (k : ℝ) ^ (ε₀ / 4) := Real.rpow_pos_of_pos hk_pos _
    have hself : Real.log ((k : ℝ) ^ (ε₀ / 4)) ≤ (k : ℝ) ^ (ε₀ / 4) := Real.log_le_self hz_pos.le
    rw [Real.log_rpow hk_pos] at hself
    have hmul := mul_le_mul_of_nonneg_left hself (by positivity : 0 ≤ 4 / ε₀)
    have hcancel : (4 / ε₀) * (ε₀ / 4 * Real.log (k : ℝ)) = Real.log (k : ℝ) := by
      have hne : ε₀ ≠ 0 := hε₀_pos.ne'
      field_simp
    rwa [hcancel] at hmul
  have hk_q1 : 1 ≤ (k : ℝ) ^ (ε₀ / 4) :=
    (Real.one_rpow (ε₀ / 4)).symm.trans_le (Real.rpow_le_rpow zero_le_one hk1 (by positivity))
  have hlog2X : Real.log (2 * X) ≤ (1 + 16 / ε₀) * (k : ℝ) ^ (ε₀ / 4) := by
    rw [Real.log_mul two_ne_zero hX_pos.ne', show X = (k : ℝ) ^ (3 + ε₀ / 2) from rfl,
      Real.log_rpow hk_pos]
    have h3 : (3 + ε₀ / 2) * Real.log (k : ℝ) ≤ 4 * ((4 / ε₀) * (k : ℝ) ^ (ε₀ / 4)) := by
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
      nlinarith
    have hring : 1 * (k : ℝ) ^ (ε₀ / 4) + 4 * ((4 / ε₀) * (k : ℝ) ^ (ε₀ / 4)) =
        (1 + 16 / ε₀) * (k : ℝ) ^ (ε₀ / 4) := by ring
    linarith [mul_le_mul_of_nonneg_left hk_q1 zero_le_one]
  have hpow_split : X * (k : ℝ) ^ (ε₀ / 4) = (k : ℝ) ^ (3 + 3 * ε₀ / 4) := by
    change (k : ℝ) ^ (3 + ε₀ / 2) * (k : ℝ) ^ (ε₀ / 4) = (k : ℝ) ^ (3 + 3 * ε₀ / 4)
    rw [← Real.rpow_add hk_pos]
    congr 1; ring
  have hpow_ge1 : 1 ≤ (k : ℝ) ^ (3 + 3 * ε₀ / 4) :=
    (Real.one_rpow _).symm.trans_le (Real.rpow_le_rpow zero_le_one hk1 (by positivity))
  have hbound1 : 2 + 2 * X * Real.log (2 * X) ≤ (4 + 32 / ε₀) * (k : ℝ) ^ (3 + 3 * ε₀ / 4) := by
    have hmul : 2 * X * Real.log (2 * X) ≤
        2 * (1 + 16 / ε₀) * ((k : ℝ) ^ (3 + 3 * ε₀ / 4)) := by
      calc 2 * X * Real.log (2 * X)
          ≤ 2 * X * ((1 + 16 / ε₀) * (k : ℝ) ^ (ε₀ / 4)) :=
            mul_le_mul_of_nonneg_left hlog2X (by positivity)
        _ = 2 * (1 + 16 / ε₀) * (X * (k : ℝ) ^ (ε₀ / 4)) := by ring
        _ = 2 * (1 + 16 / ε₀) * ((k : ℝ) ^ (3 + 3 * ε₀ / 4)) := by rw [hpow_split]
    have h2_le : (2 : ℝ) ≤ 2 * (k : ℝ) ^ (3 + 3 * ε₀ / 4) := by linarith
    calc 2 + 2 * X * Real.log (2 * X)
        ≤ 2 * (k : ℝ) ^ (3 + 3 * ε₀ / 4) +
            2 * (1 + 16 / ε₀) * (k : ℝ) ^ (3 + 3 * ε₀ / 4) := add_le_add h2_le hmul
      _ = (4 + 32 / ε₀) * (k : ℝ) ^ (3 + 3 * ε₀ / 4) := by ring
  have hk_quarter_gt : 4 + 32 / ε₀ < (k : ℝ) ^ (ε₀ / 4) := by
    have hpos_base : 0 < 4 + 32 / ε₀ := by positivity
    have hlt := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hpos_base _).le hk_p1
      (by positivity : 0 < ε₀ / 4)
    have hexp1 : 4 / ε₀ * (ε₀ / 4) = 1 := by have := hε₀_pos.ne'; field_simp
    rwa [← Real.rpow_mul hpos_base.le, hexp1, Real.rpow_one] at hlt
  have hpow_full : (k : ℝ) ^ (ε₀ / 4) * (k : ℝ) ^ (3 + 3 * ε₀ / 4) = (k : ℝ) ^ (3 + ε₀) := by
    rw [← Real.rpow_add hk_pos]; congr 1; ring
  refine hbound1.trans_lt ?_
  rw [← hpow_full]
  exact mul_lt_mul_of_pos_right hk_quarter_gt (Real.rpow_pos_of_pos hk_pos _)

private lemma two_add_mul_log_lt_iteratedExp_succ (q : ℕ) {k : ℕ} {ε₀ : ℝ}
    (hε₀_pos : 0 < ε₀) (hk2 : 2 ≤ k) (hk_p2 : (3 : ℝ) ^ (2 / ε₀) < (k : ℝ)) :
    2 + 2 * Real.exp^[q + 1] ((k : ℝ) ^ (3 + ε₀ / 2)) *
        Real.log (2 * Real.exp^[q + 1] ((k : ℝ) ^ (3 + ε₀ / 2))) <
      Real.exp^[q + 1] ((k : ℝ) ^ (3 + ε₀)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  let u : ℝ := (k : ℝ) ^ (3 + ε₀ / 2)
  let v : ℝ := (k : ℝ) ^ (3 + ε₀)
  have hu_ge8 : 8 ≤ u := by
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (k : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow zero_le_two (by exact_mod_cast hk2) (by norm_num)
      _ ≤ u := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hk_half_gt : 3 < (k : ℝ) ^ (ε₀ / 2) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).le hk_p2
      (by positivity : 0 < ε₀ / 2)
    have hexp1 : 2 / ε₀ * (ε₀ / 2) = 1 := by have := hε₀_pos.ne'; field_simp
    rwa [← Real.rpow_mul (by norm_num), hexp1, Real.rpow_one] at hlt
  have huv : 3 * u ≤ v := by
    have hsplit : (k : ℝ) ^ (ε₀ / 2) * u = v := by
      dsimp [u, v]; rw [← Real.rpow_add hk_pos]; congr 1; ring
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_right hk_half_gt.le (by linarith)
  let A : ℝ := Real.exp^[q] u
  let B : ℝ := Real.exp^[q] v
  have hA_ge8 : 8 ≤ A := hu_ge8.trans (self_le_iteratedExp q u)
  obtain ⟨_, h3AB⟩ := three_mul_iteratedExp_le q (by linarith : 2 ≤ u) huv
  rw [Function.iterate_succ_apply' Real.exp q u, Function.iterate_succ_apply' Real.exp q v]
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2X : Real.log (2 * Real.exp A) ≤ 1 + A := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos A).ne', Real.log_exp]
    linarith
  have hexpA_ge1 : 1 ≤ Real.exp A := Real.one_le_exp (by linarith)
  have hlhs_le : 2 + 2 * Real.exp A * Real.log (2 * Real.exp A) ≤ (4 + 2 * A) * Real.exp A := by
    have hmul : 2 * Real.exp A * Real.log (2 * Real.exp A) ≤ 2 * Real.exp A * (1 + A) :=
      mul_le_mul_of_nonneg_left hlog2X (by positivity)
    nlinarith
  have hexp_diff_gt : 4 + 2 * A < Real.exp (B - A) := by
    have hexp2A : Real.exp (2 * A) ≤ Real.exp (B - A) := Real.exp_le_exp.mpr (by linarith)
    have hexp2A_sq : (A + 1) * (A + 1) ≤ Real.exp (2 * A) := by
      have h1 : A + 1 ≤ Real.exp A := Real.add_one_le_exp A
      have hsq : Real.exp (2 * A) = Real.exp A * Real.exp A := by rw [← Real.exp_add]; ring_nf
      rw [hsq]; nlinarith
    nlinarith
  have hB_split : Real.exp B = Real.exp (B - A) * Real.exp A := by rw [← Real.exp_add]; ring_nf
  rw [hB_split]
  exact hlhs_le.trans_lt (mul_lt_mul_of_pos_right hexp_diff_gt (Real.exp_pos A))

private lemma three_mul_pow_lt_iteratedExp {p m k : ℕ} {ε₀ : ℝ}
    (hp : 1 ≤ p) (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2) (hk2 : 2 ≤ k)
    (hk_p1 : (4 + 32 / ε₀) ^ (4 / ε₀) < (k : ℝ))
    (hk_p2 : (3 : ℝ) ^ (2 / ε₀) < (k : ℝ))
    (hm_lt : (m : ℝ) < Real.exp^[p - 1] ((k : ℝ) ^ (3 + ε₀ / 2))) :
    3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) < Real.exp^[p] ((k : ℝ) ^ (3 + ε₀)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  let X : ℝ := Real.exp^[p - 1] ((k : ℝ) ^ (3 + ε₀ / 2))
  have hu_ge8 : 8 ≤ (k : ℝ) ^ (3 + ε₀ / 2) := by
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (k : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow zero_le_two (by exact_mod_cast hk2) (by norm_num)
      _ ≤ (k : ℝ) ^ (3 + ε₀ / 2) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hX_ge8 : 8 ≤ X := hu_ge8.trans (self_le_iteratedExp (p - 1) _)
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * X := by rw [Nat.cast_add, Nat.cast_one]; linarith
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hlog3_le : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  suffices hlog_goal :
      Real.log 3 + ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) <
        Real.exp^[p - 1] ((k : ℝ) ^ (3 + ε₀)) by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, p = r + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hlog_goal ⊢
    rw [Function.iterate_succ_apply' Real.exp r]
    have hprod_pos : 0 < 3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by positivity
    rw [← Real.exp_log hprod_pos,
      Real.log_mul (by norm_num) (pow_pos hm1_pos (m + 1)).ne', Real.log_pow]
    exact Real.exp_lt_exp.mpr hlog_goal
  have hstep_m :
      Real.log 3 + ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤
        2 + 2 * X * Real.log (2 * X) := by
    have hmul : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * X * Real.log (2 * X) :=
      mul_le_mul hm1_le (Real.log_le_log hm1_pos hm1_le)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)) (by linarith)
    linarith
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, p = r + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at X hstep_m ⊢
  cases r with
  | zero => exact hstep_m.trans_lt (two_add_mul_log_lt_rpow_base hε₀_pos hε₀_half hk2 hk_p1)
  | succ q => exact hstep_m.trans_lt (two_add_mul_log_lt_iteratedExp_succ q hε₀_pos hk2 hk_p2)

private lemma prod_fin_le_pow {K : ℕ} {a : Fin K → ℝ} {b : ℝ}
    (ha : ∀ i : Fin K, 0 ≤ a i) (hab : ∀ i : Fin K, a i ≤ b) :
    (∏ i : Fin K, a i) ≤ b ^ K := by
  suffices h : 0 ≤ ∏ i : Fin K, a i ∧ (∏ i : Fin K, a i) ≤ b ^ K from h.2
  induction K with
  | zero => simp
  | succ n ih =>
    obtain ⟨hnn, hle⟩ := ih (fun j ↦ ha j.succ) (fun j ↦ hab j.succ)
    rw [Fin.prod_univ_succ, pow_succ']
    exact ⟨mul_nonneg (ha 0) hnn, mul_le_mul (hab 0) hle hnn ((ha 0).trans (hab 0))⟩

private def colorPullbackSpanning {W : Type u} {ℓ K : ℕ} (H : SimpleGraph W)
    (c : H.Coloring (Fin ℓ)) (C_edge : (⊤ : SimpleGraph (Fin ℓ)).EdgeLabeling (Fin K))
    (i : Fin K) : SimpleGraph W where
  Adj u v := H.Adj u v ∧ (C_edge.labelGraph i).Adj (c u) (c v)
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ H.ne_of_adj h1 rfl⟩

private lemma colorPullbackSpanning_iSup {W : Type u} {ℓ K : ℕ} (H : SimpleGraph W)
    (c : H.Coloring (Fin ℓ)) (C_edge : (⊤ : SimpleGraph (Fin ℓ)).EdgeLabeling (Fin K)) :
    (⨆ i : Fin K, colorPullbackSpanning H c C_edge i) = H := by
  apply le_antisymm (iSup_le fun _ _ _ h ↦ h.1)
  intro u v hadj
  have hne : (⊤ : SimpleGraph (Fin ℓ)).Adj (c u) (c v) := c.valid hadj
  let i₀ : Fin K := C_edge ⟨s(c u, c v), hne⟩
  have hadj_lbl : (C_edge.labelGraph i₀).Adj (c u) (c v) :=
    (SimpleGraph.EdgeLabeling.labelGraph_adj (c u) (c v)).mpr ⟨hne, rfl⟩
  exact le_iSup (colorPullbackSpanning H c C_edge) i₀ ⟨hadj, hadj_lbl⟩

private def liftSpanningToSubgraph {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
    (H : SimpleGraph G'.verts) (hH : H ≤ G'.coe) : G.Subgraph where
  verts := G'.verts
  Adj u v := ∃ (hu : u ∈ G'.verts) (hv : v ∈ G'.verts), H.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := fun ⟨_, _, h⟩ ↦ G'.adj_sub (hH h)
  edge_vert := fun ⟨hu, _, _⟩ ↦ hu
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩

private lemma liftSpanningToSubgraph_coe {V : Type u} {G : SimpleGraph V} (G' : G.Subgraph)
    (H : SimpleGraph G'.verts) (hH : H ≤ G'.coe) :
    (liftSpanningToSubgraph G' H hH).coe = H := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩

/-- **Meta-theorem for $\chi$-amenable graph parameters**: for any $\chi$-amenable finite graph
parameter `f`, odd integer `g ≥ 5`, and `ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`,
every finite simple graph `G` satisfying `exp^[(g - 3) / 2] (k ^ (3 + ε)) ≤ f G` contains a
subgraph `G'` with `k ≤ f G'.coe` and extended odd girth at least `g`. -/
theorem exists_subgraph_oddGirth_ge_of_isChiAmenable
    {f : ∀ {V : Type u} [Fintype V], SimpleGraph V → ℝ} (hf : IsChiAmenable.{u} f)
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ f G →
          ∃ G' : G.Subgraph,
            (∀ [Fintype G'.verts], (k : ℝ) ≤ f G'.coe) ∧
            (g : ℕ∞) ≤ G'.coe.eoddGirth := by
  obtain ⟨hf_nn, _, C, hC1, hC_sub⟩ := (isChiAmenable_def f).mp hf
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  let δ : ℝ := ε₀ / 100
  let p : ℕ := (g - 3) / 2
  have hp : 1 ≤ p := by dsimp [p]; omega
  obtain ⟨K_ramsey, hK_ramsey⟩ :=
    oddCycleFamilyRamsey_gt_iteratedLog_rpow hp (by positivity : 0 < δ)
  let M_min : ℕ :=
    max K_ramsey
      (max (Nat.ceil (Real.exp^[p - 1] 2))
        (max (Nat.ceil (Real.log (2 * C) / (δ * Real.log 2))) (max (Nat.ceil (1 / δ)) 2)))
  have hM_min_ge2 : 2 ≤ M_min :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let K₀ : ℕ :=
    max (3 * M_min.factorial)
      (max (Nat.ceil ((4 + 32 / ε₀) ^ (4 / ε₀)) + 1) (Nat.ceil ((3 : ℝ) ^ (2 / ε₀)) + 1))
  refine ⟨K₀, fun k hkK₀ {V} _ G hfG ↦ ?_⟩
  have hk_3fac : 3 * M_min.factorial ≤ k := (le_max_left _ _).trans hkK₀
  have hk2 : 2 ≤ k := by have : 2 ≤ M_min.factorial := factorial_mono hM_min_ge2; omega
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk_p1 : (4 + 32 / ε₀) ^ (4 / ε₀) < (k : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast
      (((le_max_left _ _).trans (le_max_right _ _)).trans hkK₀))
  have hk_p2 : (3 : ℝ) ^ (2 / ε₀) < (k : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast
      (((le_max_right _ _).trans (le_max_right _ _)).trans hkK₀))
  have hfG₀ : Real.exp^[p] ((k : ℝ) ^ (3 + ε₀)) ≤ f G :=
    (iteratedExp_mono p (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith))).trans hfG
  obtain ⟨G', hG'_spec⟩ := hC_sub G
  let instFin : Fintype G'.verts := Fintype.ofFinite G'.verts
  obtain ⟨hf_div, hchi_le⟩ := @hG'_spec instFin
  have hfG_le_Cf : f G ≤ C * @f G'.verts instFin G'.coe := by
    have h := (div_le_iff₀ (zero_lt_one.trans_le hC1)).mp hf_div; linarith
  have hk_le_fG : (k : ℝ) ≤ Real.exp^[p] ((k : ℝ) ^ (3 + ε₀)) :=
    ((Real.rpow_one (k : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith))).trans (self_le_iteratedExp p _)
  let ℓ : ℕ := Nat.ceil (C * @f G'.verts instFin G'.coe)
  have hCf_le_ℓ : C * @f G'.verts instFin G'.coe ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hCf_ge1 : 1 ≤ C * @f G'.verts instFin G'.coe :=
    (hk1.trans hk_le_fG).trans (hfG₀.trans hfG_le_Cf)
  have hℓ_lt_2Cf : (ℓ : ℝ) < 2 * C * @f G'.verts instFin G'.coe := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ C * @f G'.verts instFin G'.coe); linarith
  have hk_le_ℓ : k ≤ ℓ := Nat.cast_le.mp ((hk_le_fG.trans hfG₀).trans (hfG_le_Cf.trans hCf_le_ℓ))
  obtain ⟨c⟩ : G'.coe.Colorable ℓ := by
    let _ : Fintype G'.verts := instFin
    exact G'.coe.colorable_chromaticNumber_of_fintype.mono (Nat.cast_le.mp (hchi_le.trans hCf_le_ℓ))
  let K : ℕ := sInf {m : ℕ | ℓ < oddCycleFamilyRamsey p m}
  have hK_gt : ℓ < oddCycleFamilyRamsey p K :=
    Nat.sInf_mem (s := {m : ℕ | ℓ < oddCycleFamilyRamsey p m}) (exists_lt_oddCycleFamilyRamsey hp ℓ)
  have hM_lt_K : M_min < K := by
    by_contra! hle
    have := oddCycleFamilyRamsey_le_of_le_factorial hp hM_min_ge2 hle
    have := hk_3fac.trans hk_le_ℓ
    omega
  let m : ℕ := K - 1
  have hKm : K = m + 1 := by omega
  have hM_le_m : M_min ≤ m := by omega
  have hR_m_le_ℓ : oddCycleFamilyRamsey p m ≤ ℓ := by
    by_contra! hlt; have : K ≤ m := Nat.sInf_le hlt; omega
  obtain ⟨C_edge, hC_free⟩ :=
    (hasOddCycleFreeEdgeColoring_def p ℓ K).mp ((lt_oddCycleFamilyRamsey_iff hp).mp hK_gt)
  let G_span : Fin K → SimpleGraph G'.verts := colorPullbackSpanning G'.coe c C_edge
  have hG_span_oddGirth : ∀ i : Fin K, (g : ℕ∞) ≤ (G_span i).eoddGirth := fun i ↦
    ((isOddCycleFamilyFree_div_iff_le_eoddGirth hg5 hodd).mp (hC_free i)).trans
      (eoddGirth_le_of_hom ⟨c, fun h ↦ h.2⟩)
  by_cases hex : ∃ i : Fin K, (k : ℝ) ≤ @f G'.verts instFin (G_span i)
  · obtain ⟨i₀, hi₀⟩ := hex
    let H₀ : G.Subgraph := liftSpanningToSubgraph G' (G_span i₀) (fun _ _ h ↦ h.1)
    have hH₀_coe : H₀.coe = G_span i₀ :=
      liftSpanningToSubgraph_coe G' (G_span i₀) (fun _ _ h ↦ h.1)
    refine ⟨H₀, ?_, hH₀_coe.symm ▸ hG_span_oddGirth i₀⟩
    intro instFin'
    have hinst : instFin' = instFin := Subsingleton.elim instFin' instFin
    change (k : ℝ) ≤ @f G'.verts instFin' H₀.coe
    rwa [hinst, hH₀_coe]
  · exfalso
    push Not at hex
    have hf_le_pow : @f G'.verts instFin G'.coe ≤ (k : ℝ) ^ K := by
      let _ : Fintype G'.verts := instFin
      calc f G'.coe
          = f (⨆ i : Fin K, G_span i) := by rw [colorPullbackSpanning_iSup G'.coe c C_edge]
        _ ≤ ∏ i : Fin K, f (G_span i) := hf.iSup_fin_le_prod (by omega) G_span
        _ ≤ (k : ℝ) ^ K := prod_fin_le_pow (fun i ↦ hf_nn (G_span i)) (fun i ↦ (hex i).le)
    have hℓ_lt_pow : (ℓ : ℝ) < 2 * C * (k : ℝ) ^ (m + 1) := by
      rw [← hKm]
      exact hℓ_lt_2Cf.trans_le (mul_le_mul_of_nonneg_left hf_le_pow (by linarith))
    have hm_ramsey : K_ramsey ≤ m := (le_max_left _ _).trans hM_le_m
    have hm_exp : Real.exp^[p - 1] 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_m))
    have hm_C : Real.log (2 * C) / ((ε₀ / 100) * Real.log 2) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM_le_m))
    have hm_inv : 1 / (ε₀ / 100) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        (((le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hM_le_m))
    have hm1 : 1 ≤ m := by have := hM_min_ge2.trans hM_le_m; omega
    have hramsey_chain :
        (Real.log^[p - 1] (m : ℝ)) ^ ((1 / 3 - ε₀ / 100) * (m : ℝ)) < 2 * C * (k : ℝ) ^ (m + 1) :=
      ((hK_ramsey m hm_ramsey).trans_le (Nat.cast_le.mpr hR_m_le_ℓ)).trans hℓ_lt_pow
    have hm_lt : (m : ℝ) < Real.exp^[p - 1] ((k : ℝ) ^ (3 + ε₀ / 2)) :=
      m_lt_iteratedExp_half_of_ramsey_lt hC1 hε₀_pos hε₀_half hk2 hm1 hm_exp hm_C hm_inv
        hramsey_chain
    have hpow_lt : 3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) < Real.exp^[p] ((k : ℝ) ^ (3 + ε₀)) :=
      three_mul_pow_lt_iteratedExp hp hε₀_pos hε₀_half hk2 hk_p1 hk_p2 hm_lt
    have hR_K_le : (oddCycleFamilyRamsey p (m + 1) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      have h1 := oddCycleFamilyRamsey_le_three_mul_factorial hp (Nat.succ_pos m)
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 3 (Nat.factorial_le_pow (m + 1)))
    have hlow_lt : Real.exp^[p] ((k : ℝ) ^ (3 + ε₀)) < (oddCycleFamilyRamsey p (m + 1) : ℝ) := by
      rw [← hKm]
      exact (hfG₀.trans (hfG_le_Cf.trans hCf_le_ℓ)).trans_lt (Nat.cast_lt.mpr hK_gt)
    linarith

end MetaTheorem

/-! ### 2. Chromatic Number Main Theorem, Odd-Girth Thresholds, and Girth `4` -/

section ChromaticMain

private lemma chromaticNumber_ne_top_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) G.chromaticNumber_le_card

private lemma nat_le_chromaticNumber_toNat_of_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {N : ℕ} (h : (N : ℕ∞) ≤ G.chromaticNumber) :
    N ≤ G.chromaticNumber.toNat :=
  ENat.toNat_le_toNat h (chromaticNumber_ne_top_of_finite G)

private lemma eoddGirth_spanningCoe {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    H.spanningCoe.eoddGirth = H.coe.eoddGirth := by
  refine le_antisymm (eoddGirth_le_of_hom H.coeEmbeddingSpanningCoe.toHom) ?_
  rw [SimpleGraph.le_eoddGirth]
  intro a w hw hodd
  have hs : ∀ x ∈ w.support, x ∈ H.verts := fun x hx ↦ by
    rw [w.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil] at hx
    obtain ⟨e, he, hxe⟩ := hx
    exact H.mem_verts_of_mem_edge (H.edgeSet_spanningCoe ▸ w.edges_subset_edgeSet he) hxe
  have hcoe : H.spanningCoe.induce H.verts = H.coe := rfl
  let w' : H.coe.Walk ⟨a, hs a w.start_mem_support⟩ ⟨a, hs a w.end_mem_support⟩ :=
    hcoe ▸ w.induce H.verts hs
  have hmap : w'.map H.coeEmbeddingSpanningCoe.toHom = w := w.map_induce hs
  have hlen : w'.length = w.length :=
    (w'.length_map H.coeEmbeddingSpanningCoe.toHom).symm.trans
      (congrArg (fun p : H.spanningCoe.Walk a a ↦ p.length) hmap)
  exact hlen ▸ w'.eoddGirth_le_length_of_odd (hlen.symm ▸ hodd)

/-- **Iterated-exponential odd-girth subgraph theorem for chromatic number**: for every odd integer
`g ≥ 5` and `ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`, every finite simple graph
`G` with `exp^[(g - 3) / 2] (k ^ (3 + ε)) ≤ G.chromaticNumber.toNat` contains a subgraph `G'` of
chromatic number at least `k` and extended odd girth at least `g`. -/
theorem exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ (G.chromaticNumber.toNat : ℝ) →
          ∃ G' : G.Subgraph,
            (k : ℕ∞) ≤ G'.coe.chromaticNumber ∧ (g : ℕ∞) ≤ G'.coe.eoddGirth := by
  obtain ⟨K₀, hK₀⟩ :=
    exists_subgraph_oddGirth_ge_of_isChiAmenable isChiAmenable_chromaticNumber.{u} hg5 hodd hε
  refine ⟨K₀, fun k hk {V} _ G hχ ↦ ?_⟩
  obtain ⟨G', hG'_chi, hG'_girth⟩ := hK₀ k hk G hχ
  let instFin : Fintype G'.verts := Fintype.ofFinite G'.verts
  have hk_le : k ≤ G'.coe.chromaticNumber.toNat := Nat.cast_le.mp (@hG'_chi instFin)
  have hk_enat : (k : ℕ∞) ≤ G'.coe.chromaticNumber :=
    (ENat.natCast_le_natCast.mpr hk_le).trans G'.coe.chromaticNumber.natCast_toNat_le_self
  exact ⟨G', hk_enat, hG'_girth⟩

/-- **Spanning-subgraph odd-girth theorem for chromatic number**: for every odd integer `g ≥ 5` and
`ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`, every finite simple graph `G` with
`exp^[(g - 3) / 2] (k ^ (3 + ε)) ≤ G.chromaticNumber.toNat` contains a spanning subgraph `G' ≤ G`
of chromatic number at least `k` and extended odd girth at least `g`. -/
theorem exists_spanning_chromaticNumber_ge_and_eoddGirth_ge
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ (G.chromaticNumber.toNat : ℝ) →
          ∃ G' ≤ G, (k : ℕ∞) ≤ G'.chromaticNumber ∧ (g : ℕ∞) ≤ G'.eoddGirth := by
  obtain ⟨K₀, hK₀⟩ := exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge.{u} hg5 hodd hε
  refine ⟨K₀, fun k hk {V} _ G hχ ↦ ?_⟩
  obtain ⟨H, hH_chi, hH_girth⟩ := hK₀ k hk G hχ
  refine ⟨H.spanningCoe, H.spanningCoe_le,
    hH_chi.trans (SimpleGraph.chromaticNumber_mono_of_hom H.coeEmbeddingSpanningCoe.toHom), ?_⟩
  rwa [eoddGirth_spanningCoe H]

/-- **Single-exponential triangle-free subgraph theorem**: for every `ε > 0`, there exists `K₀ : ℕ`
such that for all `k ≥ K₀`, every finite simple graph `G` with
`exp (k ^ (3 + ε)) ≤ G.chromaticNumber.toNat` contains a triangle-free subgraph `G'` of chromatic
number at least `k`. -/
theorem exists_triangleFree_subgraph_chromaticNumber_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp ((k : ℝ) ^ (3 + ε)) ≤ (G.chromaticNumber.toNat : ℝ) →
          ∃ G' : G.Subgraph, (k : ℕ∞) ≤ G'.coe.chromaticNumber ∧ G'.coe.CliqueFree 3 := by
  obtain ⟨K₀, hK₀⟩ :=
    exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge.{u} (g := 5) (by decide) (by decide) hε
  refine ⟨K₀, fun k hk {V} _ G hχ ↦ ?_⟩
  obtain ⟨G', hG'_chi, hG'_girth⟩ := hK₀ k hk G hχ
  exact ⟨G', hG'_chi, SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth.mpr hG'_girth⟩

/-- **Spanning single-exponential triangle-free subgraph theorem**: for every `ε > 0`, there exists
`K₀ : ℕ` such that for all `k ≥ K₀`, every finite simple graph `G` with
`exp (k ^ (3 + ε)) ≤ G.chromaticNumber.toNat` contains a triangle-free spanning subgraph `G' ≤ G`
of chromatic number at least `k`. -/
theorem exists_triangleFree_spanning_chromaticNumber_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp ((k : ℝ) ^ (3 + ε)) ≤ (G.chromaticNumber.toNat : ℝ) →
          ∃ G' ≤ G, (k : ℕ∞) ≤ G'.chromaticNumber ∧ G'.CliqueFree 3 := by
  obtain ⟨K₀, hK₀⟩ :=
    exists_spanning_chromaticNumber_ge_and_eoddGirth_ge.{u} (g := 5) (by decide) (by decide) hε
  refine ⟨K₀, fun k hk {V} _ G hχ ↦ ?_⟩
  obtain ⟨G', hle, hG'_chi, hG'_girth⟩ := hK₀ k hk G hχ
  exact ⟨G', hle, hG'_chi, SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth.mpr hG'_girth⟩

/-- **Existence and iterated-exponential upper bound for the Mohar–Wu odd-girth chromatic
threshold**: for every odd integer `g ≥ 5`, there exists a pointwise-least function `h : ℕ → ℕ`
such that every finite simple graph of chromatic number at least `h k` contains a subgraph of
chromatic number at least `k` and extended odd girth at least `g`, and for every `ε > 0`,
eventually `(h k : ℝ) ≤ exp^[(g - 3) / 2] (k ^ (3 + ε))`. -/
theorem exists_least_oddGirth_chromatic_threshold {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) :
    ∃ h : ℕ → ℕ,
      (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
        (h k : ℕ∞) ≤ G.chromaticNumber →
          ∃ G' : G.Subgraph,
            (k : ℕ∞) ≤ G'.coe.chromaticNumber ∧ (g : ℕ∞) ≤ G'.coe.eoddGirth) ∧
      (∀ h' : ℕ → ℕ,
        (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
          (h' k : ℕ∞) ≤ G.chromaticNumber →
            ∃ G' : G.Subgraph,
              (k : ℕ∞) ≤ G'.coe.chromaticNumber ∧ (g : ℕ∞) ≤ G'.coe.eoddGirth) →
        ∀ k : ℕ, h k ≤ h' k) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
          (h k : ℝ) ≤ Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) := by
  let S : ℕ → Set ℕ := fun k ↦
    {N : ℕ | ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
        ∃ G' : G.Subgraph,
          (k : ℕ∞) ≤ G'.coe.chromaticNumber ∧ (g : ℕ∞) ≤ G'.coe.eoddGirth}
  obtain ⟨K₁, hK₁⟩ :=
    exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge.{0} hg5 hodd zero_lt_one
  have hS_ne : ∀ k : ℕ, (S k).Nonempty := fun k ↦ by
    let k' : ℕ := max k K₁
    let N : ℕ := Nat.ceil (Real.exp^[(g - 3) / 2] ((k' : ℝ) ^ (3 + (1 : ℝ))))
    refine ⟨N, fun {V} _ G hχ ↦ ?_⟩
    have hN_le : (N : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) :=
      Nat.cast_le.mpr (nat_le_chromaticNumber_toNat_of_le hχ)
    obtain ⟨G', hG'_chi, hG'_girth⟩ :=
      hK₁ k' (le_max_right k K₁) G ((Nat.le_ceil _).trans hN_le)
    exact ⟨G', (ENat.natCast_le_natCast.mpr (le_max_left k K₁)).trans hG'_chi, hG'_girth⟩
  let h : ℕ → ℕ := fun k ↦ sInf (S k)
  have hh_mem : ∀ k : ℕ, h k ∈ S k := fun k ↦ Nat.sInf_mem (hS_ne k)
  refine ⟨h, fun k {V} _ G hχ ↦ hh_mem k G hχ, fun h' hh' k ↦ Nat.sInf_le (hh' k),
    fun {ε} hε ↦ ?_⟩
  obtain ⟨K₂, hK₂⟩ :=
    exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge.{0} hg5 hodd (half_pos hε)
  let K₀ : ℕ := max K₂ (max (Nat.ceil ((2 : ℝ) ^ (2 / ε)) + 1) 2)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hk_K₂ : K₂ ≤ k := (le_max_left _ _).trans hk
  have hk_pow : (2 : ℝ) ^ (2 / ε) < (k : ℝ) := by
    have hc : Nat.ceil ((2 : ℝ) ^ (2 / ε)) + 1 ≤ k :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hc)
  have hk2 : 2 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := (k : ℝ) ^ (3 + ε / 2)
  let v : ℝ := (k : ℝ) ^ (3 + ε)
  let N_k : ℕ := Nat.ceil (Real.exp^[(g - 3) / 2] u)
  have hNk_mem : N_k ∈ S k := fun {V} _ G hχ ↦ by
    have hN_le : (N_k : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) :=
      Nat.cast_le.mpr (nat_le_chromaticNumber_toNat_of_le hχ)
    exact hK₂ k hk_K₂ G ((Nat.le_ceil _).trans hN_le)
  have hh_le_Nk : h k ≤ N_k := Nat.sInf_le hNk_mem
  have hu_ge1 : 1 ≤ u :=
    (Real.one_rpow _).symm.trans_le
      (Real.rpow_le_rpow zero_le_one (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity))
  have hk_half_gt2 : 2 < (k : ℝ) ^ (ε / 2) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_pos_of_pos zero_lt_two _).le hk_pow (half_pos hε)
    have hexp1 : 2 / ε * (ε / 2) = 1 := by
      have hne : ε ≠ 0 := hε.ne'
      field_simp
    rwa [← Real.rpow_mul zero_le_two, hexp1, Real.rpow_one] at hlt
  have h2u_le_v : 2 * u ≤ v := by
    have hsplit : (k : ℝ) ^ (ε / 2) * u = v := by
      dsimp [u, v]
      rw [← Real.rpow_add hk_pos]
      congr 1
      ring
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_right hk_half_gt2.le (by positivity)
  have hv_sub_u : 1 ≤ v - u := by linarith
  have hexp_gap : 1 ≤ Real.exp^[(g - 3) / 2] v - Real.exp^[(g - 3) / 2] u :=
    hv_sub_u.trans (sub_le_iteratedExp_sub ((g - 3) / 2) (by positivity) (by linarith))
  have hNk_lt : (N_k : ℝ) < Real.exp^[(g - 3) / 2] u + 1 :=
    Nat.ceil_lt_add_one (zero_le_iteratedExp ((g - 3) / 2) (by positivity))
  have hh_real : (h k : ℝ) ≤ (N_k : ℝ) := Nat.cast_le.mpr hh_le_Nk
  linarith

/-- Equivalence between extended girth at least `4` and extended odd girth at least `5`: both
characterize triangle-freeness of a simple graph `G`. -/
theorem four_le_egirth_iff_five_le_eoddGirth {V : Type*} {G : SimpleGraph V} :
    (4 : ℕ∞) ≤ G.egirth ↔ (5 : ℕ∞) ≤ G.eoddGirth := by
  constructor
  · intro h4
    rw [SimpleGraph.le_eoddGirth]
    intro a w hw hodd
    have h4w : 4 ≤ w.length := by exact_mod_cast h4.trans hw.egirth_le_length
    obtain ⟨m, hm⟩ := hodd
    have h5w : 5 ≤ w.length := by omega
    exact_mod_cast h5w
  · intro h5
    rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := fun h3eq ↦ by
      have hle3 : G.eoddGirth ≤ 3 := by
        simpa [h3eq] using hw.eoddGirth_le_length ⟨1, h3eq⟩
      have h53 : (5 : ℕ∞) ≤ 3 := h5.trans hle3
      exact absurd (by exact_mod_cast h53 : 5 ≤ 3) (by decide)
    have h4w : 4 ≤ w.length := by omega
    exact_mod_cast h4w

/-- **Subgraph girth–chromatic property at target girth `4`**: every `k : ℕ` admits a chromatic
threshold forcing a subgraph of chromatic number at least `k` and extended girth at least `4`. -/
theorem hasSubgraphGirthChromaticProperty_four :
    SimpleGraph.HasSubgraphGirthChromaticProperty 4 := by
  rw [SimpleGraph.hasSubgraphGirthChromaticProperty_def]
  obtain ⟨h, hh, _, _⟩ :=
    exists_least_oddGirth_chromatic_threshold (g := 5) (by decide) (by decide)
  intro k
  refine ⟨h k, fun {V} _ G hχ ↦ ?_⟩
  obtain ⟨H, hH_chi, hH_odd⟩ := hh k G hχ
  exact ⟨H, hH_chi, four_le_egirth_iff_five_le_eoddGirth.mpr hH_odd⟩

/-- **Single-exponential upper bound on the least girth-`4` chromatic threshold**: the pointwise
smallest threshold function `f : ℕ → ℕ` witnessing `SimpleGraph.HasSubgraphGirthChromaticProperty 4`
satisfies `k ≤ f k` for all `k` and `(f k : ℝ) ≤ exp (k ^ (3 + ε))` for all sufficiently large `k`
and every `ε > 0`. -/
theorem exists_least_girth_four_threshold_le_exp :
    ∃ f : ℕ → ℕ,
      (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
        (f k : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (4 : ℕ∞) ≤ H.coe.egirth) ∧
      (∀ h : ℕ → ℕ,
        (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
          (h k : ℕ∞) ≤ G.chromaticNumber →
            ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (4 : ℕ∞) ≤ H.coe.egirth) →
        ∀ k : ℕ, f k ≤ h k) ∧
      (∀ k : ℕ, k ≤ f k) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → (f k : ℝ) ≤ Real.exp ((k : ℝ) ^ (3 + ε)) := by
  obtain ⟨f, hf_prop, hf_min, hf_ge⟩ :=
    hasSubgraphGirthChromaticProperty_four.exists_least_threshold
  obtain ⟨h₅, hh₅_prop, _, hh₅_exp⟩ :=
    exists_least_oddGirth_chromatic_threshold (g := 5) (by decide) (by decide)
  have hf_le_h₅ : ∀ k : ℕ, f k ≤ h₅ k := hf_min h₅ fun k {V} _ G hχ ↦ by
    obtain ⟨H, hH_chi, hH_odd⟩ := hh₅_prop k G hχ
    exact ⟨H, hH_chi, four_le_egirth_iff_five_le_eoddGirth.mpr hH_odd⟩
  refine ⟨f, hf_prop, hf_min, hf_ge, fun {ε} hε ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := hh₅_exp hε
  exact ⟨K₀, fun k hk ↦ (Nat.cast_le.mpr (hf_le_h₅ k)).trans (hK₀ k hk)⟩

end ChromaticMain

/-! ### 3. Infinite-Chromatic Corollary -/

section InfiniteChromatic

/-- Any simple graph with infinite chromatic number (`G.chromaticNumber = ⊤`) must have an infinite
vertex type. -/
theorem infinite_of_chromaticNumber_eq_top {V : Type u} {G : SimpleGraph V}
    (hχ : G.chromaticNumber = ⊤) : Infinite V :=
  ⟨fun hfin ↦ by
    let _ : Finite V := hfin
    exact chromaticNumber_ne_top_of_finite G hχ⟩

private lemma not_colorable_induce_compl_of_chromaticNumber_eq_top {V : Type u}
    {G : SimpleGraph V} (hχ : G.chromaticNumber = ⊤) {U : Set V} (hU : U.Finite) (c : ℕ) :
    ¬ (G.induce Uᶜ).Colorable c := by
  classical
  rintro ⟨col_compl⟩
  let _ : Fintype U := hU.fintype
  let m : ℕ := Fintype.card U
  let eqvU : U ≃ Fin m := Fintype.equivFin U
  let colG : G.Coloring (Fin (m + c)) :=
    SimpleGraph.Coloring.mk
      (fun v ↦
        if hv : v ∈ U then Fin.castAdd c (eqvU ⟨v, hv⟩)
        else Fin.natAdd m (col_compl ⟨v, hv⟩))
      (fun {x y} hadj hEq ↦ by
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
        · simp only [hx, hy, ↓reduceDIte] at hEq
          have hsub : (⟨x, hx⟩ : U) = ⟨y, hy⟩ :=
            eqvU.injective (Fin.castAdd_injective m c hEq)
          exact G.ne_of_adj hadj (congrArg Subtype.val hsub)
        · simp only [hx, hy, ↓reduceDIte] at hEq
          have h1 := (eqvU ⟨x, hx⟩).isLt
          have hval := congrArg Fin.val hEq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · simp only [hx, hy, ↓reduceDIte] at hEq
          have h1 := (eqvU ⟨y, hy⟩).isLt
          have hval := congrArg Fin.val hEq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · simp only [hx, hy, ↓reduceDIte] at hEq
          have hval := congrArg Fin.val hEq
          simp only [Fin.val_natAdd] at hval
          have hcol_eq : col_compl ⟨x, hx⟩ = col_compl ⟨y, hy⟩ := Fin.ext (by omega)
          exact col_compl.valid (SimpleGraph.induce_adj.mpr hadj) hcol_eq)
  have hle : G.chromaticNumber ≤ ((m + c : ℕ) : ℕ∞) :=
    SimpleGraph.Colorable.chromaticNumber_le ⟨colG⟩
  rw [hχ] at hle
  exact ENat.natCast_ne_top (m + c) (top_le_iff.mp hle)

private lemma exists_disjoint_finite_subgraph_of_chromaticNumber_eq_top {V : Type u}
    (G : SimpleGraph V) (hχ : G.chromaticNumber = ⊤) {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g)
    {U : Set V} (hU : U.Finite) (i : ℕ) :
    ∃ H : G.Subgraph,
      H.verts.Finite ∧ Disjoint H.verts U ∧
        (i : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.eoddGirth := by
  obtain ⟨K₀, hmain⟩ :=
    exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge.{u} hg5 hodd zero_lt_one
  let k' : ℕ := max i K₀
  let N : ℕ := Nat.ceil (Real.exp^[(g - 3) / 2] ((k' : ℝ) ^ (3 + (1 : ℝ))))
  have hnc : ¬ (G.induce Uᶜ).Colorable N :=
    not_colorable_induce_compl_of_chromaticNumber_eq_top hχ hU N
  rw [SimpleGraph.colorable_iff_forall_finite_induce] at hnc
  push Not at hnc
  obtain ⟨S₀, hS₀_fin, hS₀_nc⟩ := hnc
  let _ : Fintype S₀ := hS₀_fin.fintype
  have hN_lt_chi : (N : ℕ∞) < ((G.induce Uᶜ).induce S₀).chromaticNumber := by
    by_contra! hle
    exact hS₀_nc (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
  have hN_le_toNat : (N : ℝ) ≤ (((G.induce Uᶜ).induce S₀).chromaticNumber.toNat : ℝ) :=
    Nat.cast_le.mpr (nat_le_chromaticNumber_toNat_of_le hN_lt_chi.le)
  obtain ⟨H₀, hH₀_chi, hH₀_girth⟩ :=
    hmain k' (le_max_right i K₀) ((G.induce Uᶜ).induce S₀) ((Nat.le_ceil _).trans hN_le_toNat)
  let emb : S₀ → V := fun x ↦ x.1.1
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let H : G.Subgraph :=
    { verts := emb '' H₀.verts
      Adj := fun u v ↦ ∃ x y : S₀, emb x = u ∧ emb y = v ∧ H₀.Adj x y
      adj_sub := by
        rintro _ _ ⟨x, y, rfl, rfl, hadj⟩
        exact H₀.adj_sub hadj
      edge_vert := by
        rintro _ _ ⟨x, _, rfl, _, hadj⟩
        exact ⟨x, H₀.edge_vert hadj, rfl⟩
      symm := ⟨by
        rintro _ _ ⟨x, y, rfl, rfl, hadj⟩
        exact ⟨y, x, rfl, rfl, hadj.symm⟩⟩ }
  let iso : H₀.coe ≃g H.coe :=
    { toEquiv := Equiv.Set.image emb H₀.verts hemb_inj
      map_rel_iff' := by
        intro a b
        change (∃ x y : S₀, emb x = emb a.1 ∧ emb y = emb b.1 ∧ H₀.Adj x y) ↔ H₀.Adj a.1 b.1
        refine ⟨fun ⟨x, y, hx, hy, hadj⟩ ↦ ?_, fun hadj ↦ ⟨a.1, b.1, rfl, rfl, hadj⟩⟩
        rwa [hemb_inj hx, hemb_inj hy] at hadj }
  have hH_fin : H.verts.Finite := (Set.toFinite H₀.verts).image emb
  have hH_disj : Disjoint H.verts U := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩
    exact x.1.2
  have hH_chi : (i : ℕ∞) ≤ H.coe.chromaticNumber := by
    calc (i : ℕ∞) ≤ (k' : ℕ∞) := ENat.natCast_le_natCast.mpr (le_max_left i K₀)
      _ ≤ H₀.coe.chromaticNumber := hH₀_chi
      _ = H.coe.chromaticNumber := SimpleGraph.chromaticNumber_congr iso
  have hH_girth : (g : ℕ∞) ≤ H.coe.eoddGirth := by
    rwa [← iso.eoddGirth_eq]
  exact ⟨H, hH_fin, hH_disj, hH_chi, hH_girth⟩

private noncomputable def disjointSubgraphStep {V : Type u}
    (G : SimpleGraph V) (hχ : G.chromaticNumber = ⊤) {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g)
    (i : ℕ) (prev : (j : ℕ) → j < i → {H : G.Subgraph // H.verts.Finite}) :
    {H : G.Subgraph // H.verts.Finite} :=
  let U : Set V := ⋃ j : Fin i, (prev j.val j.isLt).1.verts
  have hU : U.Finite := Set.finite_iUnion fun j : Fin i ↦ (prev j.val j.isLt).2
  let hex := exists_disjoint_finite_subgraph_of_chromaticNumber_eq_top G hχ hg5 hodd hU i
  ⟨hex.choose, hex.choose_spec.1⟩

private noncomputable def disjointSubgraphSeq {V : Type u}
    (G : SimpleGraph V) (hχ : G.chromaticNumber = ⊤) {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g)
    (i : ℕ) : G.Subgraph :=
  (Nat.lt_wfRel.wf.fix (disjointSubgraphStep G hχ hg5 hodd) i).1

private lemma disjointSubgraphSeq_spec {V : Type u}
    (G : SimpleGraph V) (hχ : G.chromaticNumber = ⊤) {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g)
    (i : ℕ) :
    (∀ j < i, Disjoint (disjointSubgraphSeq G hχ hg5 hodd i).verts
      (disjointSubgraphSeq G hχ hg5 hodd j).verts) ∧
    (i : ℕ∞) ≤ (disjointSubgraphSeq G hχ hg5 hodd i).coe.chromaticNumber ∧
    (g : ℕ∞) ≤ (disjointSubgraphSeq G hχ hg5 hodd i).coe.eoddGirth := by
  let F := disjointSubgraphStep G hχ hg5 hodd
  let seq := Nat.lt_wfRel.wf.fix F
  have hfix : seq i = F i (fun j _ ↦ seq j) := Nat.lt_wfRel.wf.fix_eq F i
  have hseq_eq : disjointSubgraphSeq G hχ hg5 hodd i = (F i (fun j _ ↦ seq j)).1 :=
    congrArg Subtype.val hfix
  let U : Set V := ⋃ j : Fin i, (seq j.val).1.verts
  have hU : U.Finite := Set.finite_iUnion fun j : Fin i ↦ (seq j.val).2
  have hex := exists_disjoint_finite_subgraph_of_chromaticNumber_eq_top G hχ hg5 hodd hU i
  have hF_val : (F i (fun j _ ↦ seq j)).1 = hex.choose := rfl
  rw [hseq_eq, hF_val]
  obtain ⟨_, hdisjU, hchi, hgirth⟩ := hex.choose_spec
  refine ⟨fun j hj ↦ ?_, hchi, hgirth⟩
  have hsub : (disjointSubgraphSeq G hχ hg5 hodd j).verts ⊆ U :=
    Set.subset_iUnion (fun k : Fin i ↦ (seq k.val).1.verts) ⟨j, hj⟩
  exact hdisjU.mono_right hsub

private lemma disjointSubgraphSeq_pairwise {V : Type u}
    (G : SimpleGraph V) (hχ : G.chromaticNumber = ⊤) {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (disjointSubgraphSeq G hχ hg5 hodd i).verts
      (disjointSubgraphSeq G hχ hg5 hodd j).verts := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact ((disjointSubgraphSeq_spec G hχ hg5 hodd j).1 i hlt).symm
  · exact (disjointSubgraphSeq_spec G hχ hg5 hodd i).1 j hgt

private lemma lift_walk_of_pairwise_disjoint {V : Type u} {G : SimpleGraph V}
    {H : ℕ → G.Subgraph}
    (hdisj : ∀ {i j : ℕ}, i ≠ j → Disjoint (H i).verts (H j).verts)
    (i₀ : ℕ) {u v : (⨆ i : ℕ, H i).verts}
    (w : (⨆ i : ℕ, H i).coe.Walk u v) (hu : u.1 ∈ (H i₀).verts) :
    ∃ (hv : v.1 ∈ (H i₀).verts) (w₀ : (H i₀).coe.Walk ⟨u.1, hu⟩ ⟨v.1, hv⟩),
      w₀.length = w.length := by
  induction w with
  | nil => exact ⟨hu, .nil, rfl⟩
  | @cons x y z hadj rest ih =>
    have hadj_sup : (⨆ i : ℕ, H i).Adj x.1 y.1 := hadj
    rw [SimpleGraph.Subgraph.iSup_adj] at hadj_sup
    obtain ⟨j, hadj_j⟩ := hadj_sup
    have hxj : x.1 ∈ (H j).verts := (H j).edge_vert hadj_j
    have hji₀ : j = i₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hxj hu
    subst j
    have hy₀ : y.1 ∈ (H i₀).verts := (H i₀).edge_vert hadj_j.symm
    have hadj_coe : (H i₀).coe.Adj ⟨x.1, hu⟩ ⟨y.1, hy₀⟩ := hadj_j
    obtain ⟨hz₀, rest₀, hlen⟩ := ih hy₀
    exact ⟨hz₀, .cons hadj_coe rest₀, by simp [hlen]⟩

/-- **Infinite-chromatic odd-girth subgraph corollary**: for every simple graph `G` with
`G.chromaticNumber = ⊤` and every odd integer `g ≥ 5`, `G` contains a subgraph `G'` on an infinite
vertex set satisfying `G'.coe.chromaticNumber = ⊤` and `(g : ℕ∞) ≤ G'.coe.eoddGirth`. -/
theorem exists_subgraph_chromaticNumber_eq_top_and_eoddGirth_ge
    {V : Type u} (G : SimpleGraph V) (hχ : G.chromaticNumber = ⊤)
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) :
    ∃ G' : G.Subgraph,
      Infinite G'.verts ∧ G'.coe.chromaticNumber = ⊤ ∧ (g : ℕ∞) ≤ G'.coe.eoddGirth := by
  let H : ℕ → G.Subgraph := disjointSubgraphSeq G hχ hg5 hodd
  let G' : G.Subgraph := ⨆ i : ℕ, H i
  have hG'_chi : G'.coe.chromaticNumber = ⊤ := by
    have hall : ∀ i : ℕ, (i : ℕ∞) ≤ G'.coe.chromaticNumber := fun i ↦ by
      let hom_i : (H i).coe →g G'.coe :=
        ⟨fun x ↦ ⟨x.1, SimpleGraph.Subgraph.verts_iSup ▸ Set.mem_iUnion.mpr ⟨i, x.2⟩⟩,
          fun hadj ↦ SimpleGraph.Subgraph.iSup_adj.mpr ⟨i, hadj⟩⟩
      exact ((disjointSubgraphSeq_spec G hχ hg5 hodd i).2.1).trans
        (SimpleGraph.chromaticNumber_mono_of_hom hom_i)
    cases h : G'.coe.chromaticNumber with
    | top => rfl
    | coe n =>
      have hle := hall (n + 1)
      rw [h] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
  have hG'_inf : Infinite G'.verts := infinite_of_chromaticNumber_eq_top hG'_chi
  have hG'_girth : (g : ℕ∞) ≤ G'.coe.eoddGirth := by
    rw [SimpleGraph.le_eoddGirth]
    intro a w _ hodd_w
    cases w with
    | nil => simp at hodd_w
    | @cons _ b _ hadj_ab rest =>
      have hadj_sup : (⨆ i : ℕ, H i).Adj a.1 b.1 := hadj_ab
      rw [SimpleGraph.Subgraph.iSup_adj] at hadj_sup
      obtain ⟨i₀, hadj₀⟩ := hadj_sup
      have ha₀ : a.1 ∈ (H i₀).verts := (H i₀).edge_vert hadj₀
      obtain ⟨ha₀', w₀, hlen⟩ :=
        lift_walk_of_pairwise_disjoint
          (fun hij ↦ disjointSubgraphSeq_pairwise G hχ hg5 hodd hij)
          i₀ (.cons hadj_ab rest) ha₀
      have hsub_eq : (⟨a.1, ha₀'⟩ : (H i₀).verts) = ⟨a.1, ha₀⟩ := rfl
      have hw₀_odd : Odd w₀.length := hlen.symm ▸ hodd_w
      have hle_i₀ : (g : ℕ∞) ≤ (H i₀).coe.eoddGirth :=
        (disjointSubgraphSeq_spec G hχ hg5 hodd i₀).2.2
      exact hle_i₀.trans ((w₀.eoddGirth_le_length_of_odd hw₀_odd).trans_eq (by simp [hlen]))
  exact ⟨G', hG'_inf, hG'_chi, hG'_girth⟩

/-- **Spanning infinite-chromatic odd-girth corollary**: for every simple graph `G` with
`G.chromaticNumber = ⊤` and every odd integer `g ≥ 5`, `G` contains a spanning subgraph `G' ≤ G`
with `G'.chromaticNumber = ⊤` and `(g : ℕ∞) ≤ G'.eoddGirth`. -/
theorem exists_spanning_chromaticNumber_eq_top_and_eoddGirth_ge
    {V : Type u} (G : SimpleGraph V) (hχ : G.chromaticNumber = ⊤)
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) :
    ∃ G' ≤ G, G'.chromaticNumber = ⊤ ∧ (g : ℕ∞) ≤ G'.eoddGirth := by
  obtain ⟨H, _, hH_chi, hH_girth⟩ :=
    exists_subgraph_chromaticNumber_eq_top_and_eoddGirth_ge G hχ hg5 hodd
  refine ⟨H.spanningCoe, H.spanningCoe_le, ?_, ?_⟩
  · refine top_le_iff.mp ?_
    rw [← hH_chi]
    exact SimpleGraph.chromaticNumber_mono_of_hom H.coeEmbeddingSpanningCoe.toHom
  · rwa [eoddGirth_spanningCoe H]

end InfiniteChromatic

/-! ### 4. Combined $\chi$-Amenability and Concrete Parameter Specializations -/

section ConcreteParameters

/-- **$\chi$-amenability of the four target graph parameters**: the chromatic number, fractional
chromatic number, Hall ratio, and strict vector chromatic number are all $\chi$-amenable finite
graph parameters. -/
theorem isChiAmenable_four_parameters :
    IsChiAmenable.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ (G.chromaticNumber.toNat : ℝ)) ∧
    IsChiAmenable.{u} (@SimpleGraph.fractionalChromaticNumber) ∧
    IsChiAmenable.{u} (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.hallRatio) ∧
    IsChiAmenable.{u} (@strictVectorChromaticNumber) :=
  ⟨isChiAmenable_chromaticNumber,
    isChiAmenable_fractionalChromaticNumber,
    isChiAmenable_hallRatio,
    isChiAmenable_strictVectorChromaticNumber⟩

/-- **Iterated-exponential odd-girth subgraph theorem for fractional chromatic number**: for every
odd integer `g ≥ 5` and `ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`, every finite
simple graph `G` with `exp^[(g - 3) / 2] (k ^ (3 + ε)) ≤ G.fractionalChromaticNumber` contains a
subgraph `G'` with `k ≤ G'.coe.fractionalChromaticNumber` and extended odd girth at least `g`. -/
theorem exists_subgraph_fractionalChromaticNumber_ge_and_eoddGirth_ge
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ G.fractionalChromaticNumber →
          ∃ G' : G.Subgraph,
            (∀ [Fintype G'.verts], (k : ℝ) ≤ G'.coe.fractionalChromaticNumber) ∧
            (g : ℕ∞) ≤ G'.coe.eoddGirth :=
  exists_subgraph_oddGirth_ge_of_isChiAmenable isChiAmenable_fractionalChromaticNumber.{u}
    hg5 hodd hε

/-- **Iterated-exponential odd-girth subgraph theorem for the Hall ratio**: for every odd integer
`g ≥ 5` and `ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`, every finite simple graph
`G` with `exp^[(g - 3) / 2] (k ^ (3 + ε)) ≤ G.hallRatio` contains a subgraph `G'` with
`k ≤ G'.coe.hallRatio` and extended odd girth at least `g`. -/
theorem exists_subgraph_hallRatio_ge_and_eoddGirth_ge
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ G.hallRatio →
          ∃ G' : G.Subgraph,
            (∀ [Fintype G'.verts], (k : ℝ) ≤ G'.coe.hallRatio) ∧
            (g : ℕ∞) ≤ G'.coe.eoddGirth :=
  exists_subgraph_oddGirth_ge_of_isChiAmenable isChiAmenable_hallRatio.{u} hg5 hodd hε

/-- **Iterated-exponential odd-girth subgraph theorem for the strict vector chromatic number**: for
every odd integer `g ≥ 5` and `ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`, every
finite simple graph `G` with `exp^[(g - 3) / 2] (k ^ (3 + ε)) ≤ strictVectorChromaticNumber G`
contains a subgraph `G'` with `k ≤ strictVectorChromaticNumber G'.coe` and extended odd girth at
least `g`. -/
theorem exists_subgraph_strictVectorChromaticNumber_ge_and_eoddGirth_ge
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ strictVectorChromaticNumber G →
          ∃ G' : G.Subgraph,
            (∀ [Fintype G'.verts], (k : ℝ) ≤ strictVectorChromaticNumber G'.coe) ∧
            (g : ℕ∞) ≤ G'.coe.eoddGirth :=
  exists_subgraph_oddGirth_ge_of_isChiAmenable isChiAmenable_strictVectorChromaticNumber.{u}
    hg5 hodd hε

end ConcreteParameters

/-! ### 5. Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Joint finite host non-vacuity across all four parameters**: for every `g : ℕ`, `ε : ℝ`, and
`k : ℕ`, there exists `N ≥ 4` such that the complete graph `G = ⊤ : SimpleGraph (Fin N)` is
non-bipartite of odd girth `3` and simultaneously satisfies the iterated-exponential lower bound
`exp^[(g - 3) / 2] (k ^ (3 + ε)) ≤ f G` for `chromaticNumber`, `fractionalChromaticNumber`,
`SimpleGraph.hallRatio`, and `strictVectorChromaticNumber`. -/
theorem exists_nondegenerate_finite_host_all_parameters (g : ℕ) (ε : ℝ) (k : ℕ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      4 ≤ N ∧
      G.eoddGirth = 3 ∧
      Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ (G.chromaticNumber.toNat : ℝ) ∧
      Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ G.fractionalChromaticNumber ∧
      Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ G.hallRatio ∧
      Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε)) ≤ strictVectorChromaticNumber G := by
  let B : ℝ := Real.exp^[(g - 3) / 2] ((k : ℝ) ^ (3 + ε))
  let N : ℕ := max 4 (Nat.ceil B)
  have hN4 : 4 ≤ N := le_max_left 4 _
  have hB_le_N : B ≤ (N : ℝ) :=
    (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right 4 _))
  refine ⟨N, ⊤, hN4, ?_, ?_, ?_, ?_, ?_⟩
  · refine SimpleGraph.eoddGirth_top ?_
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have h3N : 3 ≤ N := by omega
    exact_mod_cast h3N
  · rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast]
    exact hB_le_N
  · rw [SimpleGraph.fractionalChromaticNumber_top, Fintype.card_fin]
    exact hB_le_N
  · rw [SimpleGraph.hallRatio_top, Fintype.card_fin]
    exact hB_le_N
  · rw [strictVectorChromaticNumber_top, Fintype.card_fin]
    exact hB_le_N

/-- **End-to-end joint finite witness with extracted high-odd-girth subgraphs**: for every odd
`g ≥ 5` and `ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`, there exists a triangle-rich
finite host `G : SimpleGraph (Fin N)` (`N ≥ 4`, `G.eoddGirth = 3 < g`) satisfying all four
iterated-exponential hypotheses and admitting subgraphs of extended odd girth at least `g` on
which `chromaticNumber`, `fractionalChromaticNumber`, `SimpleGraph.hallRatio`, and
`strictVectorChromaticNumber` are at least `k`. -/
theorem exists_nondegenerate_finite_host_and_subgraphs
    {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
        4 ≤ N ∧ G.eoddGirth = 3 ∧
        (∃ H₁ : G.Subgraph, (k : ℕ∞) ≤ H₁.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H₁.coe.eoddGirth) ∧
        (∃ H₂ : G.Subgraph,
          (∀ [Fintype H₂.verts], (k : ℝ) ≤ H₂.coe.fractionalChromaticNumber) ∧
          (g : ℕ∞) ≤ H₂.coe.eoddGirth) ∧
        (∃ H₃ : G.Subgraph,
          (∀ [Fintype H₃.verts], (k : ℝ) ≤ H₃.coe.hallRatio) ∧
          (g : ℕ∞) ≤ H₃.coe.eoddGirth) ∧
        (∃ H₄ : G.Subgraph,
          (∀ [Fintype H₄.verts], (k : ℝ) ≤ strictVectorChromaticNumber H₄.coe) ∧
          (g : ℕ∞) ≤ H₄.coe.eoddGirth) := by
  obtain ⟨K₁, h₁⟩ := exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge.{0} hg5 hodd hε
  obtain ⟨K₂, h₂⟩ := exists_subgraph_fractionalChromaticNumber_ge_and_eoddGirth_ge.{0} hg5 hodd hε
  obtain ⟨K₃, h₃⟩ := exists_subgraph_hallRatio_ge_and_eoddGirth_ge.{0} hg5 hodd hε
  obtain ⟨K₄, h₄⟩ :=
    exists_subgraph_strictVectorChromaticNumber_ge_and_eoddGirth_ge.{0} hg5 hodd hε
  refine ⟨max (max K₁ K₂) (max K₃ K₄), fun k hk ↦ ?_⟩
  obtain ⟨N, G, hN4, hgirth, hb₁, hb₂, hb₃, hb₄⟩ :=
    exists_nondegenerate_finite_host_all_parameters g ε k
  exact ⟨N, G, hN4, hgirth,
    h₁ k (((le_max_left _ _).trans (le_max_left _ _)).trans hk) G hb₁,
    h₂ k (((le_max_right _ _).trans (le_max_left _ _)).trans hk) G hb₂,
    h₃ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk) G hb₃,
    h₄ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk) G hb₄⟩

private def infiniteDisjointCliquesGraph : SimpleGraph (Σ n : ℕ, Fin (n + 3)) where
  Adj x y := x.1 = y.1 ∧ x ≠ y
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩

/-- **Non-degenerate infinite-chromatic host witness**: on the countable disjoint-clique vertex
type `Σ n : ℕ, Fin (n + 3)`, there exists a simple graph `G` with `G.chromaticNumber = ⊤` and
`G.eoddGirth = 3`. -/
theorem exists_nondegenerate_infinite_host :
    ∃ G : SimpleGraph (Σ n : ℕ, Fin (n + 3)),
      G.chromaticNumber = ⊤ ∧ G.eoddGirth = 3 := by
  let G := infiniteDisjointCliquesGraph
  let cliqueHom : ∀ n : ℕ, (⊤ : SimpleGraph (Fin (n + 3))) →g G := fun n ↦
    ⟨fun i ↦ ⟨n, i⟩, fun hij ↦
      ⟨rfl, fun hEq ↦ hij (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)⟩⟩
  have hchi : G.chromaticNumber = ⊤ := by
    have hall : ∀ n : ℕ, ((n + 3 : ℕ) : ℕ∞) ≤ G.chromaticNumber := fun n ↦ by
      have htop : (⊤ : SimpleGraph (Fin (n + 3))).chromaticNumber = ((n + 3 : ℕ) : ℕ∞) := by
        rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]
      rw [← htop]
      exact SimpleGraph.chromaticNumber_mono_of_hom (cliqueHom n)
    cases h : G.chromaticNumber with
    | top => rfl
    | coe m =>
      have hle := hall m
      rw [h] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
  have hgirth : G.eoddGirth = 3 := by
    refine le_antisymm ?_ SimpleGraph.three_le_eoddGirth
    calc G.eoddGirth
        ≤ (⊤ : SimpleGraph (Fin 3)).eoddGirth := eoddGirth_le_of_hom (cliqueHom 0)
      _ = 3 := SimpleGraph.eoddGirth_top_fin_three
  exact ⟨G, hchi, hgirth⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_02522
