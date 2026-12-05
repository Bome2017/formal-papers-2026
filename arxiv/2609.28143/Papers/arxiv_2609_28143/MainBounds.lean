/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Vaidya, Jeff Chang, "Sharp Bounds for
   Kulli-Basava Indices of Graphs", arXiv:2609.28143, https://arxiv.org/abs/2609.28143. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.KulliBasava
public import Papers.arxiv_2609_28143.Preliminaries

import PaperLib.Combinatorics.TopologicalIndex.Parametric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Main Formulas and Bounds for Kulli-Basava Indices

This module formalizes Theorems 3.3 (`Theorem1`), 3.7 (`Theorem2`), and 3.10, together with
Corollaries 3.4 (`Cor1`), 3.6, 3.8, 3.9, and 3.11 (including all equality conditions) of
Sanju Vaidya and Jeff Chang, *Sharp Bounds for Kulli-Basava Indices of Graphs* (`arXiv:2609.28143`).
-/

public section

open Finset

namespace Papers.arxiv_2609_28143

section AlgebraicSumHelpers

/-- Auxiliary: expresses `∑ i ∈ Icc δ Δ, n_i * f(i)` by eliminating `n_δ` and `n_Δ` when `δ < Δ`,
giving the unified secant decomposition for both `Theorem1` part (1) and part (2). -/
private lemma sum_Icc_secant_decomp {δ Δ : ℕ} (hδΔ : δ < Δ) (cnt : ℕ → ℝ) (f : ℕ → ℝ)
    {N S : ℝ} (hN : ∑ i ∈ Icc δ Δ, cnt i = N)
    (hS : ∑ i ∈ Icc δ Δ, cnt i * (i : ℝ) = S) :
    ∑ i ∈ Icc δ Δ, cnt i * f i =
      N * f δ + (S - N * (δ : ℝ)) * ((f Δ - f δ) / ((Δ : ℝ) - (δ : ℝ))) +
        ∑ i ∈ Icc 1 (Δ - δ - 1),
          cnt (δ + i) *
            (f (δ + i) - f δ - (i : ℝ) * ((f Δ - f δ) / ((Δ : ℝ) - (δ : ℝ)))) := by
  have hΔδ_ne : (Δ : ℝ) - (δ : ℝ) ≠ 0 := by
    have : (δ : ℝ) < (Δ : ℝ) := Nat.cast_lt.mpr hδΔ
    linarith
  have hIcc_split : Icc δ Δ = insert δ (insert Δ (Icc (δ + 1) (Δ - 1))) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hδ_not : δ ∉ insert Δ (Icc (δ + 1) (Δ - 1)) := by
    simp only [mem_insert, mem_Icc]
    omega
  have hΔ_not : Δ ∉ Icc (δ + 1) (Δ - 1) := by
    simp only [mem_Icc]
    omega
  have hreindex : ∀ g : ℕ → ℝ,
      ∑ j ∈ Icc (δ + 1) (Δ - 1), g j = ∑ i ∈ Icc 1 (Δ - δ - 1), g (δ + i) := by
    intro g
    refine Finset.sum_nbij (fun j ↦ j - δ) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [mem_coe, mem_Icc] at hj₁ hj₂
      dsimp only at h
      omega
    · intro i hi
      rw [mem_coe, mem_Icc] at hi
      refine ⟨δ + i, ?_, by dsimp only; omega⟩
      rw [mem_coe, mem_Icc]
      omega
    · intro j hj
      rw [mem_Icc] at hj
      congr 1
      omega
  have hN_split : cnt δ + cnt Δ + ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) = N := by
    rw [← hN, hIcc_split, sum_insert hδ_not, sum_insert hΔ_not, ← add_assoc, hreindex]
  have hS_split : cnt δ * (δ : ℝ) + cnt Δ * (Δ : ℝ) +
      ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * ((δ + i : ℕ) : ℝ) = S := by
    rw [← hS, hIcc_split, sum_insert hδ_not, sum_insert hΔ_not, ← add_assoc, hreindex]
  have hcnt_Δ : cnt Δ * ((Δ : ℝ) - (δ : ℝ)) =
      S - N * (δ : ℝ) - ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * (i : ℝ) := by
    have hshift : ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * ((δ + i : ℕ) : ℝ) =
        (∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i)) * (δ : ℝ) +
          ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * (i : ℝ) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    nlinarith
  have hsum_f : ∑ i ∈ Icc δ Δ, cnt i * f i =
      cnt δ * f δ + cnt Δ * f Δ + ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * f (δ + i) := by
    rw [hIcc_split, sum_insert hδ_not, sum_insert hΔ_not, ← add_assoc, hreindex]
  rw [hsum_f]
  have hstep1 : cnt δ * f δ + cnt Δ * f Δ +
      ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * f (δ + i) =
      N * f δ + cnt Δ * (f Δ - f δ) +
        ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * (f (δ + i) - f δ) := by
    have hsub : ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * (f (δ + i) - f δ) =
        (∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * f (δ + i)) -
          (∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i)) * f δ := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [← hN_split, hsub]
    ring
  rw [hstep1]
  set s := (f Δ - f δ) / ((Δ : ℝ) - (δ : ℝ))
  have hmul_s : cnt Δ * (f Δ - f δ) =
      (S - N * (δ : ℝ) - ∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * (i : ℝ)) * s := by
    rw [← hcnt_Δ]
    dsimp only [s]
    field_simp [hΔδ_ne]
  have hrhs_sum : ∑ i ∈ Icc 1 (Δ - δ - 1),
      cnt (δ + i) * (f (δ + i) - f δ - (i : ℝ) * s) =
      (∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * (f (δ + i) - f δ)) -
        (∑ i ∈ Icc 1 (Δ - δ - 1), cnt (δ + i) * (i : ℝ)) * s := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Auxiliary: expresses `∑ i ∈ Icc δ Δ, n_i * f(i)` by eliminating `n_δ` and `n_{δ+1}` when
`δ ≤ Δ`, giving the unified decomposition for both `Theorem2` part (1) and part (2). -/
private lemma sum_Icc_step_decomp {δ Δ : ℕ} (hδΔ : δ ≤ Δ) (cnt : ℕ → ℝ) (f : ℕ → ℝ)
    {N S : ℝ} (hN : ∑ i ∈ Icc δ Δ, cnt i = N)
    (hS : ∑ i ∈ Icc δ Δ, cnt i * (i : ℝ) = S) :
    ∑ i ∈ Icc δ Δ, cnt i * f i =
      N * f δ + (S - N * (δ : ℝ)) * (f (δ + 1) - f δ) +
        ∑ i ∈ Icc 2 (Δ - δ),
          cnt (δ + i) * (f (δ + i) - f δ - (i : ℝ) * (f (δ + 1) - f δ)) := by
  have hreindex : ∀ g : ℕ → ℝ,
      ∑ j ∈ Icc (δ + 1) Δ, g j = ∑ i ∈ Icc 1 (Δ - δ), g (δ + i) := by
    intro g
    refine Finset.sum_nbij (fun j ↦ j - δ) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [mem_coe, mem_Icc] at hj₁ hj₂
      dsimp only at h
      omega
    · intro i hi
      rw [mem_coe, mem_Icc] at hi
      refine ⟨δ + i, ?_, by dsimp only; omega⟩
      rw [mem_coe, mem_Icc]
      omega
    · intro j hj
      rw [mem_Icc] at hj
      congr 1
      omega
  have hIcc_split : Icc δ Δ = insert δ (Icc (δ + 1) Δ) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hδ_not : δ ∉ Icc (δ + 1) Δ := by
    simp only [mem_Icc]
    omega
  have hN_split : cnt δ + ∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) = N := by
    rw [← hN, hIcc_split, sum_insert hδ_not, hreindex]
  have hS_split : cnt δ * (δ : ℝ) +
      ∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) * ((δ + i : ℕ) : ℝ) = S := by
    rw [← hS, hIcc_split, sum_insert hδ_not, hreindex]
  have hS_diff : ∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) * (i : ℝ) = S - N * (δ : ℝ) := by
    have hshift : ∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) * ((δ + i : ℕ) : ℝ) =
        (∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i)) * (δ : ℝ) +
          ∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) * (i : ℝ) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    nlinarith
  have hsum_f : ∑ i ∈ Icc δ Δ, cnt i * f i =
      N * f δ + ∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) * (f (δ + i) - f δ) := by
    rw [hIcc_split, sum_insert hδ_not, hreindex]
    have hsub : ∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) * (f (δ + i) - f δ) =
        (∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i) * f (δ + i)) -
          (∑ i ∈ Icc 1 (Δ - δ), cnt (δ + i)) * f δ := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [← hN_split, hsub]
    ring
  rw [hsum_f]
  rcases eq_or_lt_of_le hδΔ with rfl | hlt
  · simp only [Nat.sub_self] at hS_diff ⊢
    have h1 : Icc 1 0 = ∅ := rfl
    have h2 : Icc 2 0 = ∅ := rfl
    rw [h1] at hS_diff ⊢
    rw [h2]
    simp only [sum_empty] at hS_diff ⊢
    rw [← hS_diff]
    ring
  · have hIcc1 : Icc 1 (Δ - δ) = insert 1 (Icc 2 (Δ - δ)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have h1_not : (1 : ℕ) ∉ Icc 2 (Δ - δ) := by
      simp only [mem_Icc]
      omega
    rw [hIcc1, sum_insert h1_not] at hS_diff ⊢
    simp only [Nat.cast_one, mul_one] at hS_diff
    have hrhs_sum : ∑ i ∈ Icc 2 (Δ - δ),
        cnt (δ + i) * (f (δ + i) - f δ - (i : ℝ) * (f (δ + 1) - f δ)) =
        (∑ i ∈ Icc 2 (Δ - δ), cnt (δ + i) * (f (δ + i) - f δ)) -
          (∑ i ∈ Icc 2 (Δ - δ), cnt (δ + i) * (i : ℝ)) * (f (δ + 1) - f δ) := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [← hS_diff, hrhs_sum]
    ring

end AlgebraicSumHelpers

section Theorem1AndCorollaries

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem 3.3 (`Theorem1`), part (1) formula**:
For a connected graph $G$ with $n \ge 3$ vertices, $m$ edges, $\delta \neq \Delta$, and
$a \in \mathbb{R} \setminus \{0, 1\}$, letting $s_a = (\Delta^a - \delta^a) / (\Delta - \delta)$,
$$KB^a(G) = n\delta^a + (2M_1 - 4m - n\delta)s_a +
\sum_{i=1}^{\Delta-\delta-1} n_{\delta+i}\bigl[(\delta+i)^a - \delta^a - i s_a\bigr].$$ -/
theorem theorem1_part1 (_hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree) (a : ℝ) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s +
        ∑ i ∈ Icc 1 (Δ - δ - 1),
          (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
            (((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (i : ℝ) * s) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlt : G.minEdgeNeighborhoodDegree < G.maxEdgeNeighborhoodDegree :=
    lt_of_le_of_ne G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree hδΔ
  have hN : ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
      (G.edgeNeighborhoodDegreeCount i : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast G.sum_edgeNeighborhoodDegreeCount_eq_card
  have hS := G.sum_mul_edgeNeighborhoodDegreeCount_eq
  rw [G.generalKulliBasavaIndex_eq_sum_count a]
  exact sum_Icc_secant_decomp hlt (fun i ↦ (G.edgeNeighborhoodDegreeCount i : ℝ))
    (fun i ↦ (i : ℝ) ^ a) hN hS

/-- Auxiliary: in a connected graph on `n ≥ 3` vertices with `δ ≠ Δ`, we have `0 < δ < Δ`. -/
private lemma minEdgeNeighborhoodDegree_pos_and_lt_max (hconn : G.Connected)
    (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree) :
    0 < G.minEdgeNeighborhoodDegree ∧
      G.minEdgeNeighborhoodDegree < G.maxEdgeNeighborhoodDegree := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_minEdgeNeighborhoodDegree hn),
    lt_of_le_of_ne G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree hδΔ⟩

/-- **Theorem 3.3 (`Theorem1`), part (1) coefficient sign for $a < 0$ or $a > 1$**:
$(\delta + i)^a - \delta^a - i s_a \le 0$ for $1 \le i \le \Delta - \delta - 1$. -/
theorem theorem1_part1_coeff_le_zero (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree)
    {a : ℝ} (ha : a < 0 ∨ 1 < a) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    ((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (i : ℝ) * s ≤ 0 := by
  obtain ⟨hδ, hlt⟩ := minEdgeNeighborhoodDegree_pos_and_lt_max G hconn hn hδΔ
  exact lemma1_part1_le_zero hδ hlt hi1 hi2 ha

/-- **Theorem 3.3 (`Theorem1`), part (1) coefficient sign for $0 < a < 1$**:
$(\delta + i)^a - \delta^a - i s_a \ge 0$ for $1 \le i \le \Delta - \delta - 1$. -/
theorem theorem1_part1_coeff_nonneg (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree)
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    0 ≤ ((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (i : ℝ) * s := by
  obtain ⟨hδ, hlt⟩ := minEdgeNeighborhoodDegree_pos_and_lt_max G hconn hn hδΔ
  exact lemma1_part1_nonneg hδ hlt hi1 hi2 h0 h1

/-- **Theorem 3.3 (`Theorem1`), part (2) formula**:
For a connected graph $G$ with $n \ge 3$ vertices, $\delta \neq \Delta$, and $a > 1$,
$$\ln\bigl(KB^a\Pi(G)\bigr) = a \left[ n \ln \delta +
\frac{(2M_1 - 4m - n\delta)(\ln \Delta - \ln \delta)}{\Delta - \delta} +
\sum_{i=1}^{\Delta-\delta-1} n_{\delta+i}\left(\ln(\delta+i) - \ln\delta -
i\frac{\ln\Delta - \ln\delta}{\Delta - \delta}\right)\right].$$ -/
theorem theorem1_part2 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree)
    {a : ℝ} (_ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
    Real.log (G.generalMulKulliBasavaIndex a) =
      a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * sl +
        ∑ i ∈ Icc 1 (Δ - δ - 1),
          (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
            (Real.log ((δ + i : ℕ) : ℝ) - Real.log (δ : ℝ) - (i : ℝ) * sl)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpos : ∀ v : V, 0 < G.edgeNeighborhoodDegree v :=
    fun v ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_edgeNeighborhoodDegree hn v)
  have hlt : G.minEdgeNeighborhoodDegree < G.maxEdgeNeighborhoodDegree :=
    lt_of_le_of_ne G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree hδΔ
  have hN : ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
      (G.edgeNeighborhoodDegreeCount i : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast G.sum_edgeNeighborhoodDegreeCount_eq_card
  have hS := G.sum_mul_edgeNeighborhoodDegreeCount_eq
  rw [G.log_generalMulKulliBasavaIndex_eq_sum_count a hpos]
  congr 1
  exact sum_Icc_secant_decomp hlt (fun i ↦ (G.edgeNeighborhoodDegreeCount i : ℝ))
    (fun i ↦ Real.log (i : ℝ)) hN hS

/-- **Theorem 3.3 (`Theorem1`), part (2) coefficient nonnegativity**:
for $1 \le i \le \Delta - \delta - 1$,
$\ln(\delta + i) - \ln\delta - i \frac{\ln\Delta - \ln\delta}{\Delta - \delta} \ge 0$. -/
theorem theorem1_part2_coeff_nonneg (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    0 ≤ Real.log ((δ + i : ℕ) : ℝ) - Real.log (δ : ℝ) -
      (i : ℝ) * ((Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))) := by
  obtain ⟨hδ, hlt⟩ := minEdgeNeighborhoodDegree_pos_and_lt_max G hconn hn hδΔ
  exact lemma2_part1_nonneg hδ hlt hi1 hi2

/-- Auxiliary: residual-sum form of `theorem1_part1` for `Cor1`. -/
private lemma theorem1_part1_residual_eq (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree) (a : ℝ) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a -
      ((Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s) =
      ∑ i ∈ Icc 1 (Δ - δ - 1),
        (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
          (((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (i : ℝ) * s) := by
  have h := theorem1_part1 G hconn hn hδΔ a
  dsimp only at h ⊢
  linarith

/-- **Corollary 3.4 (`Cor1`), part (1)**:
If $a < 0$ or $a > 1$, then $KB^a(G) \le n\delta^a + (2M_1 - 4m - n\delta) s_a$. -/
theorem cor1_part1 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree)
    {a : ℝ} (ha : a < 0 ∨ 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a ≤
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s := by
  dsimp only
  rw [← sub_nonpos, theorem1_part1_residual_eq G hconn hn hδΔ a]
  exact sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (theorem1_part1_coeff_le_zero G hconn hn hδΔ ha (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)

/-- **Corollary 3.4 (`Cor1`), part (2)**:
If $0 < a < 1$, then $KB^a(G) \ge n\delta^a + (2M_1 - 4m - n\delta) s_a$. -/
theorem cor1_part2 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree)
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s ≤
      G.generalKulliBasavaIndex a := by
  dsimp only
  rw [← sub_nonneg, theorem1_part1_residual_eq G hconn hn hδΔ a]
  exact sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _)
    (theorem1_part1_coeff_nonneg G hconn hn hδΔ h0 h1 (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)

/-- **Corollary 3.4 (`Cor1`), part (3)**:
If $a > 1$, then
$\ln(KB^a\Pi(G)) \ge a[n\ln\delta + (2M_1 - 4m - n\delta) s_{\ln}]$,
where $s_{\ln} = (\ln\Delta - \ln\delta)/(\Delta - \delta)$. -/
theorem cor1_part3 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree)
    {a : ℝ} (ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
    a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * sl) ≤
      Real.log (G.generalMulKulliBasavaIndex a) := by
  have hform := theorem1_part2 G hconn hn hδΔ ha
  have hsum : 0 ≤ ∑ i ∈ Icc 1 (G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1),
      (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + i) : ℝ) *
        (Real.log ((G.minEdgeNeighborhoodDegree + i : ℕ) : ℝ) -
          Real.log (G.minEdgeNeighborhoodDegree : ℝ) -
          (i : ℝ) * ((Real.log (G.maxEdgeNeighborhoodDegree : ℝ) -
            Real.log (G.minEdgeNeighborhoodDegree : ℝ)) /
            ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)))) := by
    refine sum_nonneg fun i hi ↦ ?_
    rw [mem_Icc] at hi
    exact mul_nonneg (Nat.cast_nonneg _)
      (theorem1_part2_coeff_nonneg G hconn hn hδΔ hi.1 hi.2)
  dsimp only at hform ⊢
  nlinarith

/-- Auxiliary: if every vertex has edge neighborhood degree `δ` or `Δ`, then `n_{δ+i} = 0` for
`1 ≤ i ≤ Δ - δ - 1`. -/
private lemma edgeNeighborhoodDegreeCount_eq_zero_of_bidegree
    (hbi : ∀ v : V, G.edgeNeighborhoodDegree v = G.minEdgeNeighborhoodDegree ∨
      G.edgeNeighborhoodDegree v = G.maxEdgeNeighborhoodDegree)
    {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1) :
    G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + i) = 0 := by
  rw [G.edgeNeighborhoodDegreeCount_def, card_eq_zero, filter_eq_empty_iff]
  intro v _ hEq
  rcases hbi v with h | h <;> omega

/-- **Corollary 3.4 (`Cor1`), equality in parts (1) and (2)**:
equality holds whenever every vertex has edge neighborhood degree $\delta$ or $\Delta$. -/
theorem cor1_eq_of_bidegree (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree) (a : ℝ)
    (hbi : ∀ v : V, G.edgeNeighborhoodDegree v = G.minEdgeNeighborhoodDegree ∨
      G.edgeNeighborhoodDegree v = G.maxEdgeNeighborhoodDegree) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s := by
  dsimp only
  rw [← sub_eq_zero, theorem1_part1_residual_eq G hconn hn hδΔ a]
  exact sum_eq_zero fun i hi ↦ by
    rw [edgeNeighborhoodDegreeCount_eq_zero_of_bidegree G hbi (mem_Icc.mp hi).1
      (mem_Icc.mp hi).2, Nat.cast_zero, zero_mul]

/-- **Corollary 3.4 (`Cor1`), equality in part (3)**:
equality holds whenever every vertex has edge neighborhood degree $\delta$ or $\Delta$. -/
theorem cor1_part3_eq_of_bidegree (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree) {a : ℝ} (ha : 1 < a)
    (hbi : ∀ v : V, G.edgeNeighborhoodDegree v = G.minEdgeNeighborhoodDegree ∨
      G.edgeNeighborhoodDegree v = G.maxEdgeNeighborhoodDegree) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
    Real.log (G.generalMulKulliBasavaIndex a) =
      a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * sl) := by
  have hform := theorem1_part2 G hconn hn hδΔ ha
  have hzero : ∑ i ∈ Icc 1 (G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1),
      (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + i) : ℝ) *
        (Real.log ((G.minEdgeNeighborhoodDegree + i : ℕ) : ℝ) -
          Real.log (G.minEdgeNeighborhoodDegree : ℝ) -
          (i : ℝ) * ((Real.log (G.maxEdgeNeighborhoodDegree : ℝ) -
            Real.log (G.minEdgeNeighborhoodDegree : ℝ)) /
            ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)))) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [mem_Icc] at hi
    rw [edgeNeighborhoodDegreeCount_eq_zero_of_bidegree G hbi hi.1 hi.2, Nat.cast_zero, zero_mul]
  dsimp only at hform ⊢
  rw [hform, hzero, add_zero]

/-- **Corollary 3.6**:
For a triangle- and quadrangle-free connected graph $G$ with $n \ge 3$ vertices, $m$ edges,
$\delta \neq \Delta$, and $a > 1$,
$$KB^a(G) \le n\delta^a + \bigl(2n(n - 1) - 4m - n\delta\bigr) s_a.$$ -/
theorem cor_triangle_quadrangle_free_le (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (h3 : G.CliqueFree 3) (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree)
    {a : ℝ} (ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a ≤
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlt : G.minEdgeNeighborhoodDegree < G.maxEdgeNeighborhoodDegree :=
    lt_of_le_of_ne G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree hδΔ
  have hδ_pos : (0 : ℝ) < (G.minEdgeNeighborhoodDegree : ℝ) :=
    Nat.cast_pos.mpr
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_minEdgeNeighborhoodDegree hn))
  have hlt_r : (G.minEdgeNeighborhoodDegree : ℝ) < (G.maxEdgeNeighborhoodDegree : ℝ) :=
    Nat.cast_lt.mpr hlt
  have hs_pos : 0 < ((G.maxEdgeNeighborhoodDegree : ℝ) ^ a -
      (G.minEdgeNeighborhoodDegree : ℝ) ^ a) /
      ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)) := by
    apply div_pos
    · exact sub_pos.mpr (Real.rpow_lt_rpow hδ_pos.le hlt_r (by linarith))
    · linarith
  have hcor1 := cor1_part1 G hconn hn hδΔ (Or.inr ha)
  have hzhou := zhou_firstZagrebIndex_le G h3 h4
  dsimp only at hcor1 ⊢
  nlinarith

/-- Equality in **Corollary 3.6** is attained by every star graph on $n \ge 3$ vertices. -/
theorem cor_triangle_quadrangle_free_starGraph_eq [DecidableEq V] (r : V)
    (hn : 3 ≤ Fintype.card V) (a : ℝ) :
    let G := SimpleGraph.starGraph r
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s := by
  dsimp only
  have hconn : (SimpleGraph.starGraph r).Connected := SimpleGraph.connected_starGraph r
  have hδ : (SimpleGraph.starGraph r).minEdgeNeighborhoodDegree = Fintype.card V - 2 :=
    SimpleGraph.minEdgeNeighborhoodDegree_starGraph r hn
  have hΔ : (SimpleGraph.starGraph r).maxEdgeNeighborhoodDegree =
      (Fintype.card V - 1) * (Fintype.card V - 2) :=
    SimpleGraph.maxEdgeNeighborhoodDegree_starGraph r hn
  have hδΔ : (SimpleGraph.starGraph r).minEdgeNeighborhoodDegree ≠
      (SimpleGraph.starGraph r).maxEdgeNeighborhoodDegree := by
    rw [hδ, hΔ]
    intro heq
    have hpos : 0 < Fintype.card V - 2 := by omega
    have hmul : 1 * (Fintype.card V - 2) = (Fintype.card V - 1) * (Fintype.card V - 2) := by
      simpa using heq
    have := Nat.eq_of_mul_eq_mul_right hpos hmul
    omega
  have hbi : ∀ v : V,
      (SimpleGraph.starGraph r).edgeNeighborhoodDegree v =
        (SimpleGraph.starGraph r).minEdgeNeighborhoodDegree ∨
      (SimpleGraph.starGraph r).edgeNeighborhoodDegree v =
        (SimpleGraph.starGraph r).maxEdgeNeighborhoodDegree := by
    intro v
    by_cases hv : v = r
    · right
      rw [hv, hΔ, SimpleGraph.edgeNeighborhoodDegree_starGraph_center]
    · left
      rw [hδ, SimpleGraph.edgeNeighborhoodDegree_starGraph_of_ne_center hv]
  have hM1 : (SimpleGraph.starGraph r).firstZagrebIndex =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [SimpleGraph.firstZagrebIndex_starGraph r]
    have h1 : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  have heq := cor1_eq_of_bidegree (SimpleGraph.starGraph r) hconn hn hδΔ a hbi
  dsimp only at heq
  rw [heq, hM1]
  ring

end Theorem1AndCorollaries

section Theorem2AndCorollaries

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem 3.7 (`Theorem2`), part (1) formula**:
For a connected graph $G$ with $n \ge 3$ vertices, $m$ edges, and $a \in \mathbb{R}$,
$$KB^a(G) = n\delta^a + (2M_1 - 4m - n\delta)\bigl((\delta+1)^a - \delta^a\bigr) +
\sum_{i=2}^{\Delta-\delta} n_{\delta+i}\bigl[(\delta+i)^a - \delta^a -
i\bigl((\delta+1)^a - \delta^a\bigr)\bigr].$$ -/
theorem theorem2_part1 (_hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (a : ℝ) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) +
        ∑ i ∈ Icc 2 (Δ - δ),
          (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
            (((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a -
              (i : ℝ) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle : G.minEdgeNeighborhoodDegree ≤ G.maxEdgeNeighborhoodDegree :=
    G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree
  have hN : ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
      (G.edgeNeighborhoodDegreeCount i : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast G.sum_edgeNeighborhoodDegreeCount_eq_card
  have hS := G.sum_mul_edgeNeighborhoodDegreeCount_eq
  rw [G.generalKulliBasavaIndex_eq_sum_count a]
  exact sum_Icc_step_decomp hle (fun i ↦ (G.edgeNeighborhoodDegreeCount i : ℝ))
    (fun i ↦ (i : ℝ) ^ a) hN hS

/-- **Theorem 3.7 (`Theorem2`), part (1) coefficient sign for $a < 0$ or $a > 1$**. -/
theorem theorem2_part1_coeff_nonneg (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (ha : a < 0 ∨ 1 < a) {i : ℕ}
    (hi1 : 2 ≤ i) (hi2 : i ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree) :
    let δ := G.minEdgeNeighborhoodDegree
    0 ≤ ((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a -
      (i : ℝ) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) := by
  have hδ : 0 < G.minEdgeNeighborhoodDegree :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_minEdgeNeighborhoodDegree hn)
  have hlt : G.minEdgeNeighborhoodDegree < G.maxEdgeNeighborhoodDegree := by omega
  exact lemma1_part2_nonneg hδ hlt hi1 hi2 ha

/-- **Theorem 3.7 (`Theorem2`), part (1) coefficient sign for $0 < a < 1$**. -/
theorem theorem2_part1_coeff_le_zero (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {i : ℕ}
    (hi1 : 2 ≤ i) (hi2 : i ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree) :
    let δ := G.minEdgeNeighborhoodDegree
    ((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a -
      (i : ℝ) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) ≤ 0 := by
  have hδ : 0 < G.minEdgeNeighborhoodDegree :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_minEdgeNeighborhoodDegree hn)
  have hlt : G.minEdgeNeighborhoodDegree < G.maxEdgeNeighborhoodDegree := by omega
  exact lemma1_part2_le_zero hδ hlt hi1 hi2 h0 h1

/-- **Theorem 3.7 (`Theorem2`), part (2) formula**:
If $a > 1$, then
$$\ln\bigl(KB^a\Pi(G)\bigr) = a\left[n\ln\delta + (2M_1 - 4m - n\delta)(\ln(\delta+1) - \ln\delta)
+ \sum_{i=2}^{\Delta-\delta} n_{\delta+i}\bigl(\ln(\delta+i) - \ln\delta -
i(\ln(\delta+1) - \ln\delta)\bigr)\right].$$ -/
theorem theorem2_part2 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) {a : ℝ} (_ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    Real.log (G.generalMulKulliBasavaIndex a) =
      a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) *
          (Real.log ((δ + 1 : ℕ) : ℝ) - Real.log (δ : ℝ)) +
        ∑ i ∈ Icc 2 (Δ - δ),
          (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
            (Real.log ((δ + i : ℕ) : ℝ) - Real.log (δ : ℝ) -
              (i : ℝ) * (Real.log ((δ + 1 : ℕ) : ℝ) - Real.log (δ : ℝ)))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpos : ∀ v : V, 0 < G.edgeNeighborhoodDegree v :=
    fun v ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_edgeNeighborhoodDegree hn v)
  have hle : G.minEdgeNeighborhoodDegree ≤ G.maxEdgeNeighborhoodDegree :=
    G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree
  have hN : ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
      (G.edgeNeighborhoodDegreeCount i : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast G.sum_edgeNeighborhoodDegreeCount_eq_card
  have hS := G.sum_mul_edgeNeighborhoodDegreeCount_eq
  rw [G.log_generalMulKulliBasavaIndex_eq_sum_count a hpos]
  congr 1
  exact sum_Icc_step_decomp hle (fun i ↦ (G.edgeNeighborhoodDegreeCount i : ℝ))
    (fun i ↦ Real.log (i : ℝ)) hN hS

/-- **Theorem 3.7 (`Theorem2`), part (2) coefficient nonpositivity**. -/
theorem theorem2_part2_coeff_le_zero (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) {i : ℕ}
    (hi1 : 2 ≤ i) (hi2 : i ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree) :
    let δ := G.minEdgeNeighborhoodDegree
    Real.log ((δ + i : ℕ) : ℝ) - Real.log (δ : ℝ) -
      (i : ℝ) * (Real.log ((δ + 1 : ℕ) : ℝ) - Real.log (δ : ℝ)) ≤ 0 := by
  have hδ : 0 < G.minEdgeNeighborhoodDegree :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_minEdgeNeighborhoodDegree hn)
  have hlt : G.minEdgeNeighborhoodDegree < G.maxEdgeNeighborhoodDegree := by omega
  exact lemma2_part2_le_zero hδ hlt hi1 hi2

/-- **Corollary 3.8, part (1)**:
If $a < 0$ or $a > 1$, then
$KB^a(G) \ge n\delta^a + (2M_1 - 4m - n\delta)((\delta+1)^a - \delta^a)$. -/
theorem cor_theorem2_part1 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (ha : a < 0 ∨ 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) ≤
      G.generalKulliBasavaIndex a := by
  have hform := theorem2_part1 G hconn hn a
  have hsum : 0 ≤ ∑ i ∈ Icc 2 (G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree),
      (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + i) : ℝ) *
        (((G.minEdgeNeighborhoodDegree + i : ℕ) : ℝ) ^ a -
          (G.minEdgeNeighborhoodDegree : ℝ) ^ a -
          (i : ℝ) * (((G.minEdgeNeighborhoodDegree + 1 : ℕ) : ℝ) ^ a -
            (G.minEdgeNeighborhoodDegree : ℝ) ^ a)) := by
    refine sum_nonneg fun i hi ↦ ?_
    rw [mem_Icc] at hi
    exact mul_nonneg (Nat.cast_nonneg _)
      (theorem2_part1_coeff_nonneg G hconn hn ha hi.1 hi.2)
  dsimp only at hform ⊢
  linarith

/-- **Corollary 3.8, part (2)**:
If $0 < a < 1$, then
$KB^a(G) \le n\delta^a + (2M_1 - 4m - n\delta)((\delta+1)^a - \delta^a)$. -/
theorem cor_theorem2_part2 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    let δ := G.minEdgeNeighborhoodDegree
    G.generalKulliBasavaIndex a ≤
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) := by
  have hform := theorem2_part1 G hconn hn a
  have hsum : ∑ i ∈ Icc 2 (G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree),
      (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + i) : ℝ) *
        (((G.minEdgeNeighborhoodDegree + i : ℕ) : ℝ) ^ a -
          (G.minEdgeNeighborhoodDegree : ℝ) ^ a -
          (i : ℝ) * (((G.minEdgeNeighborhoodDegree + 1 : ℕ) : ℝ) ^ a -
            (G.minEdgeNeighborhoodDegree : ℝ) ^ a)) ≤ 0 := by
    refine sum_nonpos fun i hi ↦ ?_
    rw [mem_Icc] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (theorem2_part1_coeff_le_zero G hconn hn h0 h1 hi.1 hi.2)
  dsimp only at hform ⊢
  linarith

/-- **Corollary 3.8, part (3)**:
If $a > 1$, then
$\ln(KB^a\Pi(G)) \le a\bigl[n\ln\delta + (2M_1 - 4m - n\delta)(\ln(\delta+1) - \ln\delta)\bigr]$. -/
theorem cor_theorem2_part3 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    Real.log (G.generalMulKulliBasavaIndex a) ≤
      a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) *
          (Real.log ((δ + 1 : ℕ) : ℝ) - Real.log (δ : ℝ))) := by
  have hform := theorem2_part2 G hconn hn ha
  have hsum : ∑ i ∈ Icc 2 (G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree),
      (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + i) : ℝ) *
        (Real.log ((G.minEdgeNeighborhoodDegree + i : ℕ) : ℝ) -
          Real.log (G.minEdgeNeighborhoodDegree : ℝ) -
          (i : ℝ) * (Real.log ((G.minEdgeNeighborhoodDegree + 1 : ℕ) : ℝ) -
            Real.log (G.minEdgeNeighborhoodDegree : ℝ))) ≤ 0 := by
    refine sum_nonpos fun i hi ↦ ?_
    rw [mem_Icc] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (theorem2_part2_coeff_le_zero G hconn hn hi.1 hi.2)
  dsimp only at hform ⊢
  nlinarith

/-- **Corollary 3.8, equality in parts (1) and (2) for every regular graph**. -/
theorem cor_theorem2_eq_of_isRegular (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hreg : G.IsRegular) (a : ℝ) :
    let δ := G.minEdgeNeighborhoodDegree
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) := by
  have hform := theorem2_part1 G hconn hn a
  have hδΔ := hreg.minEdgeNeighborhoodDegree_eq_maxEdgeNeighborhoodDegree
  dsimp only at hform ⊢
  rw [← hδΔ, Nat.sub_self] at hform
  have hempty : Icc 2 0 = ∅ := rfl
  rw [hempty, sum_empty, add_zero] at hform
  exact hform

/-- **Corollary 3.8, equality in part (3) for every regular graph**. -/
theorem cor_theorem2_part3_eq_of_isRegular (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hreg : G.IsRegular) {a : ℝ} (ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    Real.log (G.generalMulKulliBasavaIndex a) =
      a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) *
          (Real.log ((δ + 1 : ℕ) : ℝ) - Real.log (δ : ℝ))) := by
  have hform := theorem2_part2 G hconn hn ha
  have hδΔ := hreg.minEdgeNeighborhoodDegree_eq_maxEdgeNeighborhoodDegree
  dsimp only at hform ⊢
  rw [← hδΔ, Nat.sub_self] at hform
  have hempty : Icc 2 0 = ∅ := rfl
  rw [hempty, sum_empty, add_zero] at hform
  exact hform

/-- **Corollary 3.9 (prescribed clique number lower bound)**:
For a connected graph $G$ with $n \ge 3$ vertices, $m$ edges, clique number $w$, minimum edge
neighborhood degree $\delta$, and $a > 1$,
$$KB^a(G) \ge n\delta^a + \left(4m(2n - 1) + 2n^3\left(\frac{1}{w^2} - 1\right) - n\delta\right)
\bigl((\delta + 1)^a - \delta^a\bigr).$$ -/
theorem cor_cliqueNum_ge (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (4 * (#G.edgeFinset : ℝ) * (2 * (Fintype.card V : ℝ) - 1) +
          2 * (Fintype.card V : ℝ) ^ 3 * (1 / (G.cliqueNum : ℝ) ^ 2 - 1) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) ≤
      G.generalKulliBasavaIndex a := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hδ_pos : (0 : ℝ) < (G.minEdgeNeighborhoodDegree : ℝ) :=
    Nat.cast_pos.mpr
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_minEdgeNeighborhoodDegree hn))
  have hstep_pos : 0 < ((G.minEdgeNeighborhoodDegree + 1 : ℕ) : ℝ) ^ a -
      (G.minEdgeNeighborhoodDegree : ℝ) ^ a := by
    apply sub_pos.mpr
    apply Real.rpow_lt_rpow hδ_pos.le
    · exact_mod_cast Nat.lt_succ_self G.minEdgeNeighborhoodDegree
    · linarith
  have hcor := cor_theorem2_part1 G hconn hn (Or.inr ha)
  have hfil := filipovski_firstZagrebIndex_ge G
  have halg : 4 * (#G.edgeFinset : ℝ) * (2 * (Fintype.card V : ℝ) - 1) +
      2 * (Fintype.card V : ℝ) ^ 3 * (1 / (G.cliqueNum : ℝ) ^ 2 - 1) =
      2 * (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3) -
      4 * (#G.edgeFinset : ℝ) := by ring
  dsimp only at hcor ⊢
  nlinarith

/-- Equality in **Corollary 3.9**: equality holds if $G$ is $k$-regular and
$w = n / (n - k)$. -/
theorem cor_cliqueNum_eq_of_isRegular (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hw : (G.cliqueNum : ℝ) = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (k : ℝ)))
    (a : ℝ) :
    let δ := G.minEdgeNeighborhoodDegree
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (4 * (#G.edgeFinset : ℝ) * (2 * (Fintype.card V : ℝ) - 1) +
          2 * (Fintype.card V : ℝ) ^ 3 * (1 / (G.cliqueNum : ℝ) ^ 2 - 1) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcor := cor_theorem2_eq_of_isRegular G hconn hn hreg.isRegular a
  have hM1 := (filipovski_firstZagrebIndex_eq_iff G).mpr ⟨k, hreg, hw⟩
  dsimp only at hcor ⊢
  rw [hcor, hM1]
  ring

end Theorem2AndCorollaries

section JensenAndTriangleFreeBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem 3.10, part (1)**:
For a connected graph $G$ with $n \ge 3$ vertices, $m$ edges, and $a < 0$ or $a > 1$,
$$KB^a(G) \ge n^{1 - a} (2M_1 - 4m)^a.$$ -/
theorem theorem_jensen_ge (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (ha : a < 0 ∨ 1 < a) :
    (Fintype.card V : ℝ) ^ (1 - a) * (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ)) ^ a ≤
      G.generalKulliBasavaIndex a := by
  have hn_pos : 0 < Fintype.card V := by omega
  have hn_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ (G.edgeNeighborhoodDegree (e i) : ℝ)
  have hx : ∀ i, x i ∈ Set.Ioi (0 : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (hconn.one_le_edgeNeighborhoodDegree hn (e i)))
  have hjen := jensen_strictConvex hn_pos (strictConvexOn_rpow_Ioi ha) hx
  have hsum_x : ∑ i : Fin (Fintype.card V), x i =
      2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
    rw [Fintype.sum_equiv e x (fun v ↦ (G.edgeNeighborhoodDegree v : ℝ)) (fun _ ↦ rfl)]
    exact G.sum_edgeNeighborhoodDegree_eq
  have hsum_fx : ∑ i : Fin (Fintype.card V), x i ^ a = G.generalKulliBasavaIndex a := by
    rw [G.generalKulliBasavaIndex_def]
    exact Fintype.sum_equiv e (fun i ↦ x i ^ a)
      (fun v ↦ (G.edgeNeighborhoodDegree v : ℝ) ^ a) (fun _ ↦ rfl)
  rw [hsum_x, hsum_fx] at hjen
  have hS_pos : 0 < 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
    rw [← hsum_x]
    exact sum_pos (fun i _ ↦ hx i) ⟨⟨0, hn_pos⟩, mem_univ _⟩
  rw [Real.div_rpow hS_pos.le hn_rpos.le, le_div_iff₀ hn_rpos] at hjen
  have hpow : (Fintype.card V : ℝ) ^ (1 - a) *
      (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ)) ^ a =
      (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ)) ^ a /
        (Fintype.card V : ℝ) ^ a * (Fintype.card V : ℝ) := by
    rw [Real.rpow_sub hn_rpos, Real.rpow_one]
    ring
  linarith

/-- **Theorem 3.10, part (2)**:
For a connected graph $G$ with $n \ge 3$ vertices, $m$ edges, and $0 < a < 1$,
$$KB^a(G) \le n^{1 - a} (2M_1 - 4m)^a.$$ -/
theorem theorem_jensen_le (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    G.generalKulliBasavaIndex a ≤
      (Fintype.card V : ℝ) ^ (1 - a) * (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ)) ^ a := by
  have hn_pos : 0 < Fintype.card V := by omega
  have hn_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ (G.edgeNeighborhoodDegree (e i) : ℝ)
  have hx : ∀ i, x i ∈ Set.Ioi (0 : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (hconn.one_le_edgeNeighborhoodDegree hn (e i)))
  have hjen := jensen_strictConcave hn_pos (strictConvexOn_neg_rpow_Ioi h0 h1) hx
  have hsum_x : ∑ i : Fin (Fintype.card V), x i =
      2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
    rw [Fintype.sum_equiv e x (fun v ↦ (G.edgeNeighborhoodDegree v : ℝ)) (fun _ ↦ rfl)]
    exact G.sum_edgeNeighborhoodDegree_eq
  have hsum_fx : ∑ i : Fin (Fintype.card V), x i ^ a = G.generalKulliBasavaIndex a := by
    rw [G.generalKulliBasavaIndex_def]
    exact Fintype.sum_equiv e (fun i ↦ x i ^ a)
      (fun v ↦ (G.edgeNeighborhoodDegree v : ℝ) ^ a) (fun _ ↦ rfl)
  rw [hsum_x, hsum_fx] at hjen
  have hS_pos : 0 < 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
    rw [← hsum_x]
    exact sum_pos (fun i _ ↦ hx i) ⟨⟨0, hn_pos⟩, mem_univ _⟩
  rw [Real.div_rpow hS_pos.le hn_rpos.le, div_le_iff₀ hn_rpos] at hjen
  have hpow : (Fintype.card V : ℝ) ^ (1 - a) *
      (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ)) ^ a =
      (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ)) ^ a /
        (Fintype.card V : ℝ) ^ a * (Fintype.card V : ℝ) := by
    rw [Real.rpow_sub hn_rpos, Real.rpow_one]
    ring
  linarith

/-- Equality in **Theorem 3.10**: equality holds if $S_e(v)$ is constant over all vertices $v$. -/
theorem theorem_jensen_eq_of_const (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hconst : ∀ u v : V, G.edgeNeighborhoodDegree u = G.edgeNeighborhoodDegree v) (a : ℝ) :
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) ^ (1 - a) * (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ)) ^ a := by
  have hn_pos : 0 < Fintype.card V := by omega
  have hn_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set c : ℝ := (G.edgeNeighborhoodDegree v₀ : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (hconn.one_le_edgeNeighborhoodDegree hn v₀))
  have hsum : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * c := by
    rw [← G.sum_edgeNeighborhoodDegree_eq]
    calc ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ)
        = ∑ _v : V, c := sum_congr rfl fun v _ ↦ by dsimp only [c]; exact_mod_cast hconst v v₀
      _ = (Fintype.card V : ℝ) * c := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hKB : G.generalKulliBasavaIndex a = (Fintype.card V : ℝ) * c ^ a := by
    rw [G.generalKulliBasavaIndex_def]
    calc ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ) ^ a
        = ∑ _v : V, c ^ a := sum_congr rfl fun v _ ↦ by
          have hv : (G.edgeNeighborhoodDegree v : ℝ) = c := by
            dsimp only [c]; exact_mod_cast hconst v v₀
          rw [hv]
      _ = (Fintype.card V : ℝ) * c ^ a := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [hKB, hsum, Real.mul_rpow hn_rpos.le hc_pos.le, ← mul_assoc, ← Real.rpow_add hn_rpos]
  simp

/-- **Corollary 3.11**:
For a triangle-free connected graph $G$ with $n \ge 3$ vertices, $m$ edges, minimum vertex degree
$d$, maximum vertex degree $D \neq d$, and $a > 1$,
$$KB^a(G) \le (n - 2)^a \left[ n d^a + (2m - nd)\frac{D^a - d^a}{D - d} \right].$$ -/
theorem cor_triangleFree_le (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (h3 : G.CliqueFree 3) (hdD : G.minDegree ≠ G.maxDegree) {a : ℝ} (ha : 1 < a) :
    G.generalKulliBasavaIndex a ≤
      ((Fintype.card V : ℝ) - 2) ^ a *
        ((Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ a +
          (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) * (G.minDegree : ℝ)) *
            (((G.maxDegree : ℝ) ^ a - (G.minDegree : ℝ) ^ a) /
              ((G.maxDegree : ℝ) - (G.minDegree : ℝ)))) := by
  classical
  have hsum_deg_le : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ Fintype.card V := by
    intro u v hadj
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hwu
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwv
      exact h3 {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, huw, hvw⟩)
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← card_union_of_disjoint hdisj]
    exact card_le_univ _
  have hSe_le : ∀ v : V, G.edgeNeighborhoodDegree v ≤ (Fintype.card V - 2) * G.degree v := by
    intro v
    rw [G.edgeNeighborhoodDegree_def]
    calc ∑ u ∈ G.neighborFinset v, (G.degree u + G.degree v - 2)
        ≤ ∑ _u ∈ G.neighborFinset v, (Fintype.card V - 2) := by
          refine sum_le_sum fun u hu ↦ ?_
          have := hsum_deg_le u v ((G.mem_neighborFinset v u).mp hu).symm
          omega
      _ = G.degree v * (Fintype.card V - 2) := by
          rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
      _ = (Fintype.card V - 2) * G.degree v := mul_comm _ _
  have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hKB_le : G.generalKulliBasavaIndex a ≤
      ((Fintype.card V : ℝ) - 2) ^ a * G.genZerothOrderRandicIndex a := by
    rw [G.generalKulliBasavaIndex_def, G.genZerothOrderRandicIndex_def,
      G.vertexDegreeFunctionIndex_def, mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    have hcast : (G.edgeNeighborhoodDegree v : ℝ) ≤
        ((Fintype.card V : ℝ) - 2) * (G.degree v : ℝ) := by
      have h2 : 2 ≤ Fintype.card V := by omega
      have hnat : ((G.edgeNeighborhoodDegree v : ℕ) : ℝ) ≤
          (((Fintype.card V - 2) * G.degree v : ℕ) : ℝ) := by exact_mod_cast hSe_le v
      rwa [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_ofNat] at hnat
    calc (G.edgeNeighborhoodDegree v : ℝ) ^ a
        ≤ (((Fintype.card V : ℝ) - 2) * (G.degree v : ℝ)) ^ a :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by linarith)
      _ = ((Fintype.card V : ℝ) - 2) ^ a * (G.degree v : ℝ) ^ a :=
          Real.mul_rpow hn2.le (Nat.cast_nonneg _)
  have hvc := genZerothOrderRandicIndex_le_secant G hconn hn hdD ha
  have hfac_nonneg : 0 ≤ ((Fintype.card V : ℝ) - 2) ^ a := Real.rpow_nonneg hn2.le a
  exact hKB_le.trans (mul_le_mul_of_nonneg_left hvc hfac_nonneg)

/-- Equality in **Corollary 3.11** is attained by every star graph on $n \ge 3$ vertices. -/
theorem cor_triangleFree_starGraph_eq [DecidableEq V] (r : V)
    (hn : 3 ≤ Fintype.card V) (a : ℝ) :
    let G := SimpleGraph.starGraph r
    G.generalKulliBasavaIndex a =
      ((Fintype.card V : ℝ) - 2) ^ a *
        ((Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ a +
          (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) * (G.minDegree : ℝ)) *
            (((G.maxDegree : ℝ) ^ a - (G.minDegree : ℝ) ^ a) /
              ((G.maxDegree : ℝ) - (G.minDegree : ℝ)))) := by
  dsimp only
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne r
  have hmin : (SimpleGraph.starGraph r).minDegree = 1 := by
    apply le_antisymm
    · calc (SimpleGraph.starGraph r).minDegree ≤ (SimpleGraph.starGraph r).degree v₀ :=
            (SimpleGraph.starGraph r).minDegree_le_degree v₀
        _ = 1 := SimpleGraph.degree_starGraph_of_ne_center hv₀
    · apply (SimpleGraph.starGraph r).le_minDegree_of_forall_le_degree
      intro u
      by_cases hur : u = r
      · rw [hur, SimpleGraph.degree_starGraph_center]; omega
      · rw [SimpleGraph.degree_starGraph_of_ne_center hur]
  have hmax : (SimpleGraph.starGraph r).maxDegree = Fintype.card V - 1 := by
    apply le_antisymm
    · apply (SimpleGraph.starGraph r).maxDegree_le_of_forall_degree_le
      intro u
      by_cases hur : u = r
      · rw [hur, SimpleGraph.degree_starGraph_center]
      · rw [SimpleGraph.degree_starGraph_of_ne_center hur]; omega
    · calc Fintype.card V - 1 = (SimpleGraph.starGraph r).degree r :=
            (SimpleGraph.degree_starGraph_center).symm
        _ ≤ (SimpleGraph.starGraph r).maxDegree :=
            (SimpleGraph.starGraph r).degree_le_maxDegree r
  have hm : 2 * (#(SimpleGraph.starGraph r).edgeFinset : ℝ) =
      2 * ((Fintype.card V : ℝ) - 1) := by
    have hsum : ∑ v : V, (SimpleGraph.starGraph r).degree v =
        2 * #(SimpleGraph.starGraph r).edgeFinset :=
      (SimpleGraph.starGraph r).sum_degrees_eq_twice_card_edges
    have hcalc : ∑ v : V, (SimpleGraph.starGraph r).degree v = 2 * (Fintype.card V - 1) := by
      rw [← add_sum_erase _ _ (mem_univ r), SimpleGraph.degree_starGraph_center]
      have hrest : ∑ v ∈ univ.erase r, (SimpleGraph.starGraph r).degree v = Fintype.card V - 1 := by
        calc ∑ v ∈ univ.erase r, (SimpleGraph.starGraph r).degree v
            = ∑ _v ∈ univ.erase r, 1 :=
              sum_congr rfl fun v hv ↦ SimpleGraph.degree_starGraph_of_ne_center (mem_erase.mp hv).1
          _ = #(univ.erase r) := by rw [sum_const, smul_eq_mul, mul_one]
          _ = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ r), card_univ]
      rw [hrest]
      omega
    have h1 : 1 ≤ Fintype.card V := by omega
    have hcast : (2 * (#(SimpleGraph.starGraph r).edgeFinset : ℝ)) =
        ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hsum.symm.trans hcalc
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at hcast
  have hKB : (SimpleGraph.starGraph r).generalKulliBasavaIndex a =
      ((Fintype.card V : ℝ) - 2) ^ a *
        (((Fintype.card V : ℝ) - 1) ^ a + ((Fintype.card V : ℝ) - 1)) := by
    have h1 : 1 ≤ Fintype.card V := by omega
    have h2 : 2 ≤ Fintype.card V := by omega
    have hn1_pos : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    have hn2_pos : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    rw [(SimpleGraph.starGraph r).generalKulliBasavaIndex_def, ← add_sum_erase _ _ (mem_univ r),
      SimpleGraph.edgeNeighborhoodDegree_starGraph_center]
    have hrest : ∑ v ∈ univ.erase r, ((SimpleGraph.starGraph r).edgeNeighborhoodDegree v : ℝ) ^ a =
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ a := by
      calc ∑ v ∈ univ.erase r, ((SimpleGraph.starGraph r).edgeNeighborhoodDegree v : ℝ) ^ a
          = ∑ _v ∈ univ.erase r, ((Fintype.card V : ℝ) - 2) ^ a := by
            refine sum_congr rfl fun v hv ↦ ?_
            rw [SimpleGraph.edgeNeighborhoodDegree_starGraph_of_ne_center (mem_erase.mp hv).1,
              Nat.cast_sub h2, Nat.cast_ofNat]
        _ = ((#(univ.erase r) : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 2) ^ a := by
            rw [sum_const, nsmul_eq_mul]
        _ = ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ a := by
            rw [card_erase_of_mem (mem_univ r), card_univ, Nat.cast_sub h1, Nat.cast_one]
    rw [hrest, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one, Nat.cast_ofNat,
      Real.mul_rpow hn1_pos hn2_pos]
    ring
  rw [hKB, hmin, hmax, hm]
  have h1 : 1 ≤ Fintype.card V := by omega
  have hD_ne : ((Fintype.card V : ℝ) - 1) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  rw [Nat.cast_sub h1, Nat.cast_one, Real.one_rpow]
  field_simp [hD_ne]
  ring

end JensenAndTriangleFreeBounds

end Papers.arxiv_2609_28143
