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
public import Papers.arxiv_2609_28143.MainBounds

/-!
# Modular Bounds and Extremal Examples (Theorem 3.12, Examples 3.5 and 3.13)

This module formalizes Theorem 3.12 (`Theorem3`, parts (1)--(5) and its equality characterization)
together with the two explicit extremal graphs from Example 3.5 (Figure 1, attaining Corollary 3.4)
and Example 3.13 (Figure 2, attaining Theorem 3.12) of Sanju Vaidya and Jeff Chang, *Sharp Bounds
for Kulli-Basava Indices of Graphs* (`arXiv:2609.28143`).
-/

public section

open Finset

namespace Papers.arxiv_2609_28143

section Theorem3ModularBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Auxiliary: the shifted count sum $\sum_{i=1}^{\Delta-\delta} i n_{\delta+i}$ equals
$2M_1 - 4m - n\delta$ in $\mathbb{R}$, hence in $\mathbb{N}$ equals $q(\Delta - \delta) + r$. -/
private lemma shifted_count_sum_nat_eq (hn : 3 ≤ Fintype.card V)
    {q r : ℕ} (hdiv : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (G.minEdgeNeighborhoodDegree : ℝ) =
      (q : ℝ) * ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)) +
        (r : ℝ)) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    ∑ i ∈ Icc 1 (Δ - δ), i * G.edgeNeighborhoodDegreeCount (δ + i) = q * (Δ - δ) + r := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle : G.minEdgeNeighborhoodDegree ≤ G.maxEdgeNeighborhoodDegree :=
    G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree
  set δ := G.minEdgeNeighborhoodDegree
  set Δ := G.maxEdgeNeighborhoodDegree
  have hN : ∑ i ∈ Icc δ Δ, (G.edgeNeighborhoodDegreeCount i : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast G.sum_edgeNeighborhoodDegreeCount_eq_card
  have hS := G.sum_mul_edgeNeighborhoodDegreeCount_eq
  have hIcc_split : Icc δ Δ = insert δ (Icc (δ + 1) Δ) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hδ_not : δ ∉ Icc (δ + 1) Δ := by simp only [mem_Icc]; omega
  have hreindex : ∀ g : ℕ → ℝ,
      ∑ j ∈ Icc (δ + 1) Δ, g j = ∑ i ∈ Icc 1 (Δ - δ), g (δ + i) := by
    intro g
    refine Finset.sum_nbij (fun j ↦ j - δ) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [mem_coe, mem_Icc] at hj₁ hj₂; dsimp only at h; omega
    · intro i hi; rw [mem_coe, mem_Icc] at hi
      exact ⟨δ + i, by rw [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj; rw [mem_Icc] at hj; congr 1; omega
  have hN_split : (G.edgeNeighborhoodDegreeCount δ : ℝ) +
      ∑ i ∈ Icc 1 (Δ - δ), (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) =
      (Fintype.card V : ℝ) := by
    rw [← hN, hIcc_split, sum_insert hδ_not, hreindex]
  have hS_split : (G.edgeNeighborhoodDegreeCount δ : ℝ) * (δ : ℝ) +
      ∑ i ∈ Icc 1 (Δ - δ), (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) * ((δ + i : ℕ) : ℝ) =
      2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
    rw [← hS, hIcc_split, sum_insert hδ_not, hreindex]
  have hreal : ∑ i ∈ Icc 1 (Δ - δ), (i : ℝ) * (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) =
      (q : ℝ) * ((Δ : ℝ) - (δ : ℝ)) + (r : ℝ) := by
    have hshift : ∑ i ∈ Icc 1 (Δ - δ),
        (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) * ((δ + i : ℕ) : ℝ) =
        (∑ i ∈ Icc 1 (Δ - δ), (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ)) * (δ : ℝ) +
          ∑ i ∈ Icc 1 (Δ - δ), (i : ℝ) * (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    nlinarith
  have hcast_eq : ((∑ i ∈ Icc 1 (Δ - δ), i * G.edgeNeighborhoodDegreeCount (δ + i) : ℕ) : ℝ) =
      ((q * (Δ - δ) + r : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]
    simpa only [Nat.cast_mul] using hreal
  exact Nat.cast_injective hcast_eq

/-- Auxiliary: splitting off the top term `i = Δ - δ` from the shifted count sum. -/
private lemma shifted_count_sum_split (hn : 3 ≤ Fintype.card V)
    (hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q r : ℕ} (hdiv : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (G.minEdgeNeighborhoodDegree : ℝ) =
      (q : ℝ) * ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)) +
        (r : ℝ)) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    (Δ - δ) * G.edgeNeighborhoodDegreeCount Δ +
      ∑ i ∈ Icc 1 (Δ - δ - 1), i * G.edgeNeighborhoodDegreeCount (δ + i) = q * (Δ - δ) + r := by
  set δ := G.minEdgeNeighborhoodDegree
  set Δ := G.maxEdgeNeighborhoodDegree
  have htot := shifted_count_sum_nat_eq G hn hdiv
  dsimp only at htot ⊢
  have hsplit : Icc 1 (Δ - δ) = insert (Δ - δ) (Icc 1 (Δ - δ - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hnot : (Δ - δ) ∉ Icc 1 (Δ - δ - 1) := by simp only [mem_Icc]; omega
  rw [hsplit, sum_insert hnot] at htot
  have hadd : δ + (Δ - δ) = Δ := by omega
  rwa [hadd] at htot

/-- **Theorem 3.12 (`Theorem3`), part (1)**:
If $\Delta - \delta \ge 2$, $2M_1 - 4m - n\delta = q(\Delta - \delta) + r$ with $q \ge 1$ and
$r = 0$, and $n_\Delta = q$, then every vertex of $G$ has edge neighborhood degree $\delta$ or
$\Delta$. -/
theorem theorem3_part1 (_hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q : ℕ} (_hq : 0 < q)
    (hdiv : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (G.minEdgeNeighborhoodDegree : ℝ) =
      (q : ℝ) * ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)))
    (hnΔ : G.edgeNeighborhoodDegreeCount G.maxEdgeNeighborhoodDegree = q) :
    ∀ v : V, G.edgeNeighborhoodDegree v = G.minEdgeNeighborhoodDegree ∨
      G.edgeNeighborhoodDegree v = G.maxEdgeNeighborhoodDegree := by
  set δ := G.minEdgeNeighborhoodDegree
  set Δ := G.maxEdgeNeighborhoodDegree
  have hdiv0 : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (δ : ℝ) = (q : ℝ) * ((Δ : ℝ) - (δ : ℝ)) + (0 : ℕ) := by
    simpa using hdiv
  have hsum := shifted_count_sum_split G hn hgap hdiv0
  dsimp only at hsum
  change (Δ - δ) * G.edgeNeighborhoodDegreeCount Δ +
      ∑ i ∈ Icc 1 (Δ - δ - 1), i * G.edgeNeighborhoodDegreeCount (δ + i) = q * (Δ - δ) + 0 at hsum
  rw [hnΔ, add_zero, mul_comm (Δ - δ) q] at hsum
  have hzero : ∑ i ∈ Icc 1 (Δ - δ - 1), i * G.edgeNeighborhoodDegreeCount (δ + i) = 0 := by omega
  intro v
  have hlo : δ ≤ G.edgeNeighborhoodDegree v := G.minEdgeNeighborhoodDegree_le v
  have hhi : G.edgeNeighborhoodDegree v ≤ Δ := G.le_maxEdgeNeighborhoodDegree v
  by_contra hnot
  push Not at hnot
  set i := G.edgeNeighborhoodDegree v - δ
  have hi_mem : i ∈ Icc 1 (Δ - δ - 1) := by rw [mem_Icc]; omega
  have hterm : i * G.edgeNeighborhoodDegreeCount (δ + i) = 0 :=
    (Finset.sum_eq_zero_iff.mp hzero) i hi_mem
  have hcnt_pos : 0 < G.edgeNeighborhoodDegreeCount (δ + i) := by
    rw [G.edgeNeighborhoodDegreeCount_def]
    exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, by omega⟩⟩
  have hi_pos : 0 < i := by omega
  have : 0 < i * G.edgeNeighborhoodDegreeCount (δ + i) := Nat.mul_pos hi_pos hcnt_pos
  omega

/-- **Theorem 3.12 (`Theorem3`), part (2)**:
If $\Delta - \delta \ge 2$, $2M_1 - 4m - n\delta = q(\Delta - \delta) + r$ with $q \ge 1$,
$1 \le r \le \Delta - \delta - 1$, and $n_\Delta = q$, then $n_i = 0$ for
$\delta + r + 1 \le i \le \Delta - 1$ and $n_{\delta + r} \le 1$. -/
theorem theorem3_part2 (_hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q r : ℕ} (_hq : 0 < q) (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)
    (hdiv : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (G.minEdgeNeighborhoodDegree : ℝ) =
      (q : ℝ) * ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)) +
        (r : ℝ))
    (hnΔ : G.edgeNeighborhoodDegreeCount G.maxEdgeNeighborhoodDegree = q) :
    (∀ i : ℕ, G.minEdgeNeighborhoodDegree + r + 1 ≤ i → i ≤ G.maxEdgeNeighborhoodDegree - 1 →
      G.edgeNeighborhoodDegreeCount i = 0) ∧
      G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) ≤ 1 := by
  set δ := G.minEdgeNeighborhoodDegree
  set Δ := G.maxEdgeNeighborhoodDegree
  have hsum := shifted_count_sum_split G hn hgap hdiv
  dsimp only at hsum
  change (Δ - δ) * G.edgeNeighborhoodDegreeCount Δ +
      ∑ j ∈ Icc 1 (Δ - δ - 1), j * G.edgeNeighborhoodDegreeCount (δ + j) = q * (Δ - δ) + r at hsum
  rw [hnΔ, mul_comm (Δ - δ) q] at hsum
  have hrem : ∑ j ∈ Icc 1 (Δ - δ - 1), j * G.edgeNeighborhoodDegreeCount (δ + j) = r := by omega
  constructor
  · intro i hi1 hi2
    set j := i - δ
    have hj_mem : j ∈ Icc 1 (Δ - δ - 1) := by rw [mem_Icc]; omega
    have hle := Finset.single_le_sum (f := fun k ↦ k * G.edgeNeighborhoodDegreeCount (δ + k))
      (fun _ _ ↦ Nat.zero_le _) hj_mem
    rw [hrem] at hle
    have hij : δ + j = i := by omega
    rw [hij] at hle
    by_contra hne
    have hpos : 1 ≤ G.edgeNeighborhoodDegreeCount i := Nat.pos_of_ne_zero hne
    have hgt : r < j * G.edgeNeighborhoodDegreeCount i := by
      have : r < j := by omega
      exact lt_of_lt_of_le this (Nat.le_mul_of_pos_right j hpos)
    omega
  · have hr_mem : r ∈ Icc 1 (Δ - δ - 1) := by rw [mem_Icc]; omega
    have hle := Finset.single_le_sum (f := fun k ↦ k * G.edgeNeighborhoodDegreeCount (δ + k))
      (fun _ _ ↦ Nat.zero_le _) hr_mem
    rw [hrem] at hle
    by_contra hgt
    have h2 : 2 ≤ G.edgeNeighborhoodDegreeCount (δ + r) := by omega
    have : 2 * r ≤ r * G.edgeNeighborhoodDegreeCount (δ + r) := by
      rw [mul_comm 2 r]
      exact Nat.mul_le_mul_left r h2
    omega

/-- Auxiliary: difference form of splitting the `i = r` term from `theorem1_part1`. -/
private lemma theorem1_part1_split_sub (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1) (a : ℝ) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a -
      ((Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s +
        (((δ + r : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (r : ℝ) * s)) =
      ((G.edgeNeighborhoodDegreeCount (δ + r) : ℝ) - 1) *
        (((δ + r : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (r : ℝ) * s) +
        ∑ i ∈ (Icc 1 (Δ - δ - 1)).erase r,
          (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
            (((δ + i : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (i : ℝ) * s) := by
  have hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree := by omega
  have hform := theorem1_part1 G hconn hn hδΔ a
  dsimp only at hform ⊢
  have hr_mem : r ∈ Icc 1 (G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1) := by
    rw [mem_Icc]
    omega
  rw [← add_sum_erase _ _ hr_mem] at hform
  linarith

/-- **Theorem 3.12 (`Theorem3`), part (3)**:
If $\Delta - \delta \ge 2$, $2M_1 - 4m - n\delta = q(\Delta - \delta) + r$ with
$1 \le r \le \Delta - \delta - 1$, $a < 0$ or $a > 1$, and $n_{\delta + r} \neq 0$, then
$$KB^a(G) \le n\delta^a + (2M_1 - 4m - n\delta) s_a + (\delta + r)^a - \delta^a - r s_a.$$ -/
theorem theorem3_part3 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (_hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q r : ℕ} (_hq : 0 < q) (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)
    (_hdiv : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (G.minEdgeNeighborhoodDegree : ℝ) =
      (q : ℝ) * ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)) +
        (r : ℝ))
    {a : ℝ} (ha : a < 0 ∨ 1 < a)
    (hnr : G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) ≠ 0) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a ≤
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s +
        (((δ + r : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (r : ℝ) * s) := by
  have hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree := by omega
  have hnr_sub : 0 ≤ (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hnr
    linarith
  dsimp only
  rw [← sub_nonpos, theorem1_part1_split_sub G hconn hn hr1 hr2 a]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hnr_sub
      (theorem1_part1_coeff_le_zero G hconn hn hδΔ ha hr1 hr2))
    (sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (theorem1_part1_coeff_le_zero G hconn hn hδΔ ha
        (mem_Icc.mp (mem_erase.mp hi).2).1 (mem_Icc.mp (mem_erase.mp hi).2).2))

/-- **Theorem 3.12 (`Theorem3`), part (4)**:
If $\Delta - \delta \ge 2$, $2M_1 - 4m - n\delta = q(\Delta - \delta) + r$ with
$1 \le r \le \Delta - \delta - 1$, $0 < a < 1$, and $n_{\delta + r} \neq 0$, then
$$KB^a(G) \ge n\delta^a + (2M_1 - 4m - n\delta) s_a + (\delta + r)^a - \delta^a - r s_a.$$ -/
theorem theorem3_part4 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (_hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q r : ℕ} (_hq : 0 < q) (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)
    (_hdiv : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (G.minEdgeNeighborhoodDegree : ℝ) =
      (q : ℝ) * ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)) +
        (r : ℝ))
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (hnr : G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) ≠ 0) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s +
        (((δ + r : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (r : ℝ) * s) ≤
      G.generalKulliBasavaIndex a := by
  have hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree := by omega
  have hnr_sub : 0 ≤ (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hnr
    linarith
  dsimp only
  rw [← sub_nonneg, theorem1_part1_split_sub G hconn hn hr1 hr2 a]
  exact add_nonneg
    (mul_nonneg hnr_sub (theorem1_part1_coeff_nonneg G hconn hn hδΔ h0 h1 hr1 hr2))
    (sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _)
      (theorem1_part1_coeff_nonneg G hconn hn hδΔ h0 h1
        (mem_Icc.mp (mem_erase.mp hi).2).1 (mem_Icc.mp (mem_erase.mp hi).2).2))

/-- **Theorem 3.12 (`Theorem3`), part (5)**:
If $\Delta - \delta \ge 2$, $2M_1 - 4m - n\delta = q(\Delta - \delta) + r$ with
$1 \le r \le \Delta - \delta - 1$, $a > 1$, and $n_{\delta + r} \neq 0$, then
$$\ln\bigl(KB^a\Pi(G)\bigr) \ge a\left[n\ln\delta + (2M_1 - 4m - n\delta)s_{\ln} +
\ln(\delta + r) - \ln\delta - r s_{\ln}\right],$$
where $s_{\ln} = (\ln\Delta - \ln\delta)/(\Delta - \delta)$. -/
theorem theorem3_part5 (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (_hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q r : ℕ} (_hq : 0 < q) (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)
    (_hdiv : 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
      (Fintype.card V : ℝ) * (G.minEdgeNeighborhoodDegree : ℝ) =
      (q : ℝ) * ((G.maxEdgeNeighborhoodDegree : ℝ) - (G.minEdgeNeighborhoodDegree : ℝ)) +
        (r : ℝ))
    {a : ℝ} (ha : 1 < a)
    (hnr : G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) ≠ 0) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
    a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * sl +
        Real.log ((δ + r : ℕ) : ℝ) - Real.log (δ : ℝ) - (r : ℝ) * sl) ≤
      Real.log (G.generalMulKulliBasavaIndex a) := by
  have hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree := by omega
  have hform := theorem1_part2 G hconn hn hδΔ ha
  dsimp only at hform ⊢
  set δ := G.minEdgeNeighborhoodDegree
  set Δ := G.maxEdgeNeighborhoodDegree
  set sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
  have hr_mem : r ∈ Icc 1 (Δ - δ - 1) := by rw [mem_Icc]; omega
  have hsum_ge : (G.edgeNeighborhoodDegreeCount (δ + r) : ℝ) *
        (Real.log ((δ + r : ℕ) : ℝ) - Real.log (δ : ℝ) - (r : ℝ) * sl) ≤
      ∑ i ∈ Icc 1 (Δ - δ - 1),
        (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
          (Real.log ((δ + i : ℕ) : ℝ) - Real.log (δ : ℝ) - (i : ℝ) * sl) := by
    rw [← add_sum_erase _ _ hr_mem]
    have hrest : 0 ≤ ∑ i ∈ (Icc 1 (Δ - δ - 1)).erase r,
        (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
          (Real.log ((δ + i : ℕ) : ℝ) - Real.log (δ : ℝ) - (i : ℝ) * sl) := by
      refine sum_nonneg fun i hi ↦ ?_
      have hi' := mem_Icc.mp (mem_erase.mp hi).2
      exact mul_nonneg (Nat.cast_nonneg _)
        (theorem1_part2_coeff_nonneg G hconn hn hδΔ hi'.1 hi'.2)
    linarith
  have hcoeff : 0 ≤ Real.log ((δ + r : ℕ) : ℝ) - Real.log (δ : ℝ) - (r : ℝ) * sl :=
    theorem1_part2_coeff_nonneg G hconn hn hδΔ hr1 hr2
  have hnr1 : (1 : ℝ) ≤ (G.edgeNeighborhoodDegreeCount (δ + r) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hnr
  have hmul : 1 * (Real.log ((δ + r : ℕ) : ℝ) - Real.log (δ : ℝ) - (r : ℝ) * sl) ≤
      (G.edgeNeighborhoodDegreeCount (δ + r) : ℝ) *
        (Real.log ((δ + r : ℕ) : ℝ) - Real.log (δ : ℝ) - (r : ℝ) * sl) := by
    nlinarith
  nlinarith

/-- Auxiliary: if `n_Δ = q`, `n_{δ+r} = 1`, and `n_δ = n - q - 1`, then `n_{δ+i} = 0` for all
`i ∈ Icc 1 (Δ - δ - 1)` with `i ≠ r`. -/
private lemma edgeNeighborhoodDegreeCount_eq_zero_of_tridegree
    {q r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)
    (hnΔ : G.edgeNeighborhoodDegreeCount G.maxEdgeNeighborhoodDegree = q)
    (hnr : G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) = 1)
    (hnδ : G.edgeNeighborhoodDegreeCount G.minEdgeNeighborhoodDegree = Fintype.card V - q - 1) :
    ∀ i ∈ (Icc 1 (G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)).erase r,
      G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + i) = 0 := by
  classical
  set δ := G.minEdgeNeighborhoodDegree
  set Δ := G.maxEdgeNeighborhoodDegree
  have hcard_tot := G.sum_edgeNeighborhoodDegreeCount_eq_card
  have hIcc_split : Icc δ Δ = insert δ (insert Δ (Icc (δ + 1) (Δ - 1))) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hδ_not : δ ∉ insert Δ (Icc (δ + 1) (Δ - 1)) := by
    simp only [mem_insert, mem_Icc]; omega
  have hΔ_not : Δ ∉ Icc (δ + 1) (Δ - 1) := by simp only [mem_Icc]; omega
  have hreindex : ∑ j ∈ Icc (δ + 1) (Δ - 1), G.edgeNeighborhoodDegreeCount j =
      ∑ i ∈ Icc 1 (Δ - δ - 1), G.edgeNeighborhoodDegreeCount (δ + i) := by
    refine Finset.sum_nbij (fun j ↦ j - δ) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [mem_coe, mem_Icc] at hj₁ hj₂; dsimp only at h; omega
    · intro i hi; rw [mem_coe, mem_Icc] at hi
      exact ⟨δ + i, by rw [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj; rw [mem_Icc] at hj; congr 1; omega
  have hr_mem : r ∈ Icc 1 (Δ - δ - 1) := by rw [mem_Icc]; omega
  have hdisj : Disjoint (univ.filter fun v : V ↦ G.edgeNeighborhoodDegree v = Δ)
      (univ.filter fun v : V ↦ G.edgeNeighborhoodDegree v = δ + r) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (mem_filter.mp hv1).2
    have h2 := (mem_filter.mp hv2).2
    omega
  have hq1_le : q + 1 ≤ Fintype.card V := by
    have hu := card_union_of_disjoint hdisj
    have hle := card_le_univ ((univ.filter fun v : V ↦ G.edgeNeighborhoodDegree v = Δ) ∪
      (univ.filter fun v : V ↦ G.edgeNeighborhoodDegree v = δ + r))
    rw [G.edgeNeighborhoodDegreeCount_def] at hnΔ hnr
    omega
  rw [hIcc_split, sum_insert hδ_not, sum_insert hΔ_not, hreindex,
    ← add_sum_erase _ _ hr_mem] at hcard_tot
  have hrest_zero : ∑ i ∈ (Icc 1 (Δ - δ - 1)).erase r,
      G.edgeNeighborhoodDegreeCount (δ + i) = 0 := by omega
  exact Finset.sum_eq_zero_iff.mp hrest_zero

/-- **Theorem 3.12 (`Theorem3`), equality in parts (3) and (4)**:
equality holds if $G$ has $q$ vertices of edge neighborhood degree $\Delta$, one vertex of edge
neighborhood degree $\delta + r$, and $n - q - 1$ vertices of edge neighborhood degree $\delta$. -/
theorem theorem3_parts34_eq (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (_hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)
    (hnΔ : G.edgeNeighborhoodDegreeCount G.maxEdgeNeighborhoodDegree = q)
    (hnr : G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) = 1)
    (hnδ : G.edgeNeighborhoodDegreeCount G.minEdgeNeighborhoodDegree = Fintype.card V - q - 1)
    (a : ℝ) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    G.generalKulliBasavaIndex a =
      (Fintype.card V : ℝ) * (δ : ℝ) ^ a +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * s +
        (((δ + r : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (r : ℝ) * s) := by
  have hrest_zero := edgeNeighborhoodDegreeCount_eq_zero_of_tridegree G hr1 hr2 hnΔ hnr hnδ
  dsimp only
  rw [← sub_eq_zero, theorem1_part1_split_sub G hconn hn hr1 hr2 a, hnr, Nat.cast_one, sub_self,
    zero_mul, zero_add]
  exact sum_eq_zero fun i hi ↦ by rw [hrest_zero i hi, Nat.cast_zero, zero_mul]

/-- **Theorem 3.12 (`Theorem3`), equality in part (5)**:
equality holds if $G$ has $q$ vertices of edge neighborhood degree $\Delta$, one vertex of edge
neighborhood degree $\delta + r$, and $n - q - 1$ vertices of edge neighborhood degree $\delta$. -/
theorem theorem3_part5_eq (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (_hgap : 2 ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree)
    {q r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ G.maxEdgeNeighborhoodDegree - G.minEdgeNeighborhoodDegree - 1)
    (hnΔ : G.edgeNeighborhoodDegreeCount G.maxEdgeNeighborhoodDegree = q)
    (hnr : G.edgeNeighborhoodDegreeCount (G.minEdgeNeighborhoodDegree + r) = 1)
    (hnδ : G.edgeNeighborhoodDegreeCount G.minEdgeNeighborhoodDegree = Fintype.card V - q - 1)
    {a : ℝ} (ha : 1 < a) :
    let δ := G.minEdgeNeighborhoodDegree
    let Δ := G.maxEdgeNeighborhoodDegree
    let sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
    Real.log (G.generalMulKulliBasavaIndex a) =
      a * ((Fintype.card V : ℝ) * Real.log (δ : ℝ) +
        (2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) -
          (Fintype.card V : ℝ) * (δ : ℝ)) * sl +
        Real.log ((δ + r : ℕ) : ℝ) - Real.log (δ : ℝ) - (r : ℝ) * sl) := by
  have hδΔ : G.minEdgeNeighborhoodDegree ≠ G.maxEdgeNeighborhoodDegree := by omega
  have hform := theorem1_part2 G hconn hn hδΔ ha
  dsimp only at hform ⊢
  set δ := G.minEdgeNeighborhoodDegree
  set Δ := G.maxEdgeNeighborhoodDegree
  set sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
  have hr_mem : r ∈ Icc 1 (Δ - δ - 1) := by rw [mem_Icc]; omega
  have hrest_zero := edgeNeighborhoodDegreeCount_eq_zero_of_tridegree G hr1 hr2 hnΔ hnr hnδ
  rw [← add_sum_erase _ _ hr_mem] at hform
  have hsum0 : ∑ i ∈ (Icc 1 (Δ - δ - 1)).erase r,
      (G.edgeNeighborhoodDegreeCount (δ + i) : ℝ) *
        (Real.log ((δ + i : ℕ) : ℝ) - Real.log (δ : ℝ) - (i : ℝ) * sl) = 0 :=
    sum_eq_zero fun i hi ↦ by rw [hrest_zero i hi, Nat.cast_zero, zero_mul]
  rw [hsum0, add_zero, hnr, Nat.cast_one, one_mul] at hform
  rw [hform]
  ring

end Theorem3ModularBounds

section ExtremalExamples

/-- Boolean adjacency predicate for the 12-vertex graph of **Example 3.5 (Figure 1)**:
a 4-cycle on vertices `0, 1, 2, 3` with two pendant leaves attached to each cycle vertex
(`4, 5` to `0`; `6, 7` to `1`; `8, 9` to `2`; `10, 11` to `3`). -/
@[expose] def fig1Adj (u v : Fin 12) : Bool :=
  (u.val == 0 && (v.val == 1 || v.val == 3 || v.val == 4 || v.val == 5)) ||
  (u.val == 1 && (v.val == 0 || v.val == 2 || v.val == 6 || v.val == 7)) ||
  (u.val == 2 && (v.val == 1 || v.val == 3 || v.val == 8 || v.val == 9)) ||
  (u.val == 3 && (v.val == 2 || v.val == 0 || v.val == 10 || v.val == 11)) ||
  ((u.val == 4 || u.val == 5) && v.val == 0) ||
  ((u.val == 6 || u.val == 7) && v.val == 1) ||
  ((u.val == 8 || u.val == 9) && v.val == 2) ||
  ((u.val == 10 || u.val == 11) && v.val == 3)

/-- The 12-vertex graph of **Example 3.5 (Figure 1)**. -/
@[expose] def fig1Graph : SimpleGraph (Fin 12) where
  Adj u v := fig1Adj u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 12, fig1Adj u v = true → fig1Adj v u = true := by decide
    exact fun u v ↦ h u v⟩
  loopless := ⟨by
    have h : ∀ u : Fin 12, fig1Adj u u ≠ true := by decide
    exact h⟩

/-- Decidability of adjacency in `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1Adj u v = true))

/-- Helper: every vertex of `fig1Graph` is reachable from `0`. -/
private lemma fig1Graph_reachable_zero (v : Fin 12) : fig1Graph.Reachable 0 v := by
  have h01 : fig1Graph.Adj 0 1 := by decide
  have h12 : fig1Graph.Adj 1 2 := by decide
  have h03 : fig1Graph.Adj 0 3 := by decide
  have h04 : fig1Graph.Adj 0 4 := by decide
  have h05 : fig1Graph.Adj 0 5 := by decide
  have h16 : fig1Graph.Adj 1 6 := by decide
  have h17 : fig1Graph.Adj 1 7 := by decide
  have h28 : fig1Graph.Adj 2 8 := by decide
  have h29 : fig1Graph.Adj 2 9 := by decide
  have h310 : fig1Graph.Adj 3 10 := by decide
  have h311 : fig1Graph.Adj 3 11 := by decide
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h03.reachable
  · exact h04.reachable
  · exact h05.reachable
  · exact h01.reachable.trans h16.reachable
  · exact h01.reachable.trans h17.reachable
  · exact (h01.reachable.trans h12.reachable).trans h28.reachable
  · exact (h01.reachable.trans h12.reachable).trans h29.reachable
  · exact h03.reachable.trans h310.reachable
  · exact h03.reachable.trans h311.reachable

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (fig1Graph_reachable_zero u).symm.trans (fig1Graph_reachable_zero v)

/-- Helper: vertex degree computation for `fig1Graph`. -/
private lemma fig1Graph_degree_eq (v : Fin 12) :
    fig1Graph.degree v = #(univ.filter fun u : Fin 12 ↦ fig1Adj v u = true) := by
  rw [← fig1Graph.card_neighborFinset_eq_degree, fig1Graph.neighborFinset_eq_filter]
  rfl

/-- Helper: edge neighborhood degree computation for `fig1Graph`. -/
private lemma fig1Graph_Se_eq (v : Fin 12) :
    fig1Graph.edgeNeighborhoodDegree v = if v.val < 4 then 18 else 3 := by
  rw [fig1Graph.edgeNeighborhoodDegree_def, fig1Graph.neighborFinset_eq_filter]
  simp_rw [fig1Graph_degree_eq]
  revert v
  decide

/-- **Example 3.5 (Figure 1) invariants**:
$n = 12$, $m = 12$, $\delta = 3$, $\Delta = 18$, $M_1 = 72$, and every vertex has edge
neighborhood degree $3$ or $18$. -/
theorem fig1Graph_invariants :
    Fintype.card (Fin 12) = 12 ∧
    #fig1Graph.edgeFinset = 12 ∧
    fig1Graph.minEdgeNeighborhoodDegree = 3 ∧
    fig1Graph.maxEdgeNeighborhoodDegree = 18 ∧
    fig1Graph.firstZagrebIndex = 72 ∧
    ∀ v : Fin 12,
      fig1Graph.edgeNeighborhoodDegree v = 3 ∨ fig1Graph.edgeNeighborhoodDegree v = 18 := by
  have hm : #fig1Graph.edgeFinset = 12 := by
    have hsum : ∑ v : Fin 12, fig1Graph.degree v = 2 * #fig1Graph.edgeFinset :=
      fig1Graph.sum_degrees_eq_twice_card_edges
    have h24 : ∑ v : Fin 12, fig1Graph.degree v = 24 := by
      simp_rw [fig1Graph_degree_eq]
      decide
    omega
  have hM1 : fig1Graph.firstZagrebIndex = 72 := by
    rw [fig1Graph.firstZagrebIndex_eq_sum_degree_sq]
    have hnat : ∑ v : Fin 12, fig1Graph.degree v ^ 2 = 72 := by
      simp_rw [fig1Graph_degree_eq]
      decide
    exact_mod_cast hnat
  have hbi : ∀ v : Fin 12,
      fig1Graph.edgeNeighborhoodDegree v = 3 ∨ fig1Graph.edgeNeighborhoodDegree v = 18 := by
    intro v
    rw [fig1Graph_Se_eq]
    split_ifs <;> simp
  have hmin : fig1Graph.minEdgeNeighborhoodDegree = 3 := by
    apply le_antisymm
    · calc fig1Graph.minEdgeNeighborhoodDegree
          ≤ fig1Graph.edgeNeighborhoodDegree 4 := fig1Graph.minEdgeNeighborhoodDegree_le 4
        _ = 3 := by rw [fig1Graph_Se_eq]; decide
    · apply fig1Graph.le_minEdgeNeighborhoodDegree_of_forall_le
      intro v
      rcases hbi v with h | h <;> omega
  have hmax : fig1Graph.maxEdgeNeighborhoodDegree = 18 := by
    apply le_antisymm
    · apply fig1Graph.maxEdgeNeighborhoodDegree_le_of_forall_le
      intro v
      rcases hbi v with h | h <;> omega
    · calc 18 = fig1Graph.edgeNeighborhoodDegree 0 := by rw [fig1Graph_Se_eq]; decide
        _ ≤ fig1Graph.maxEdgeNeighborhoodDegree := fig1Graph.le_maxEdgeNeighborhoodDegree 0
  exact ⟨Fintype.card_fin 12, hm, hmin, hmax, hM1, hbi⟩

/-- **Example 3.5 (Figure 1)** attains equality in Corollary 3.4 (`Cor1`) parts (1) and (2). -/
theorem fig1Graph_attains_cor1_parts12 (a : ℝ) :
    let δ := fig1Graph.minEdgeNeighborhoodDegree
    let Δ := fig1Graph.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    fig1Graph.generalKulliBasavaIndex a =
      (Fintype.card (Fin 12) : ℝ) * (δ : ℝ) ^ a +
        (2 * fig1Graph.firstZagrebIndex - 4 * (#fig1Graph.edgeFinset : ℝ) -
          (Fintype.card (Fin 12) : ℝ) * (δ : ℝ)) * s := by
  obtain ⟨hn, -, hmin, hmax, -, hbi⟩ := fig1Graph_invariants
  refine cor1_eq_of_bidegree fig1Graph fig1Graph_connected (by omega) (by omega) a ?_
  intro v
  rw [hmin, hmax]
  exact hbi v

/-- **Example 3.5 (Figure 1)** attains equality in Corollary 3.4 (`Cor1`) part (3). -/
theorem fig1Graph_attains_cor1_part3 {a : ℝ} (ha : 1 < a) :
    let δ := fig1Graph.minEdgeNeighborhoodDegree
    let Δ := fig1Graph.maxEdgeNeighborhoodDegree
    let sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
    Real.log (fig1Graph.generalMulKulliBasavaIndex a) =
      a * ((Fintype.card (Fin 12) : ℝ) * Real.log (δ : ℝ) +
        (2 * fig1Graph.firstZagrebIndex - 4 * (#fig1Graph.edgeFinset : ℝ) -
          (Fintype.card (Fin 12) : ℝ) * (δ : ℝ)) * sl) := by
  obtain ⟨hn, -, hmin, hmax, -, hbi⟩ := fig1Graph_invariants
  refine cor1_part3_eq_of_bidegree fig1Graph fig1Graph_connected (by omega) (by omega) ha ?_
  intro v
  rw [hmin, hmax]
  exact hbi v

/-- Boolean adjacency predicate for the 5-vertex house graph of **Example 3.13 (Figure 2)**:
a 4-cycle on `0, 1, 2, 3` with apex `4` adjacent to `0` and `1`. -/
@[expose] def fig2Adj (u v : Fin 5) : Bool :=
  (u.val == 0 && (v.val == 1 || v.val == 3 || v.val == 4)) ||
  (u.val == 1 && (v.val == 0 || v.val == 2 || v.val == 4)) ||
  (u.val == 2 && (v.val == 1 || v.val == 3)) ||
  (u.val == 3 && (v.val == 2 || v.val == 0)) ||
  (u.val == 4 && (v.val == 0 || v.val == 1))

/-- The 5-vertex house graph of **Example 3.13 (Figure 2)**. -/
@[expose] def fig2Graph : SimpleGraph (Fin 5) where
  Adj u v := fig2Adj u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 5, fig2Adj u v = true → fig2Adj v u = true := by decide
    exact fun u v ↦ h u v⟩
  loopless := ⟨by
    have h : ∀ u : Fin 5, fig2Adj u u ≠ true := by decide
    exact h⟩

/-- Decidability of adjacency in `fig2Graph`. -/
instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig2Adj u v = true))

/-- Helper: every vertex of `fig2Graph` is reachable from `0`. -/
private lemma fig2Graph_reachable_zero (v : Fin 5) : fig2Graph.Reachable 0 v := by
  have h01 : fig2Graph.Adj 0 1 := by decide
  have h12 : fig2Graph.Adj 1 2 := by decide
  have h03 : fig2Graph.Adj 0 3 := by decide
  have h04 : fig2Graph.Adj 0 4 := by decide
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h03.reachable
  · exact h04.reachable

/-- `fig2Graph` is connected. -/
theorem fig2Graph_connected : fig2Graph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (fig2Graph_reachable_zero u).symm.trans (fig2Graph_reachable_zero v)

/-- Helper: vertex degree computation for `fig2Graph`. -/
private lemma fig2Graph_degree_eq (v : Fin 5) :
    fig2Graph.degree v = #(univ.filter fun u : Fin 5 ↦ fig2Adj v u = true) := by
  rw [← fig2Graph.card_neighborFinset_eq_degree, fig2Graph.neighborFinset_eq_filter]
  rfl

/-- Helper: edge neighborhood degree computation for `fig2Graph`. -/
private lemma fig2Graph_Se_eq (v : Fin 5) :
    fig2Graph.edgeNeighborhoodDegree v =
      if v.val < 2 then 10 else if v.val = 4 then 6 else 5 := by
  rw [fig2Graph.edgeNeighborhoodDegree_def, fig2Graph.neighborFinset_eq_filter]
  simp_rw [fig2Graph_degree_eq]
  revert v
  decide

/-- **Example 3.13 (Figure 2) invariants**:
$n = 5$, $m = 6$, $\delta = 5$, $\Delta = 10$, $M_1 = 30$, $2M_1 - 4m - n\delta = 11 = 2(5) + 1$,
and $n_{10} = 2$, $n_6 = 1$, $n_5 = 2$. -/
theorem fig2Graph_invariants :
    Fintype.card (Fin 5) = 5 ∧
    #fig2Graph.edgeFinset = 6 ∧
    fig2Graph.minEdgeNeighborhoodDegree = 5 ∧
    fig2Graph.maxEdgeNeighborhoodDegree = 10 ∧
    fig2Graph.firstZagrebIndex = 30 ∧
    2 * fig2Graph.firstZagrebIndex - 4 * (#fig2Graph.edgeFinset : ℝ) -
      (Fintype.card (Fin 5) : ℝ) * (fig2Graph.minEdgeNeighborhoodDegree : ℝ) =
      2 * ((fig2Graph.maxEdgeNeighborhoodDegree : ℝ) -
        (fig2Graph.minEdgeNeighborhoodDegree : ℝ)) + 1 ∧
    fig2Graph.edgeNeighborhoodDegreeCount 10 = 2 ∧
    fig2Graph.edgeNeighborhoodDegreeCount 6 = 1 ∧
    fig2Graph.edgeNeighborhoodDegreeCount 5 = 2 := by
  have hm : #fig2Graph.edgeFinset = 6 := by
    have hsum : ∑ v : Fin 5, fig2Graph.degree v = 2 * #fig2Graph.edgeFinset :=
      fig2Graph.sum_degrees_eq_twice_card_edges
    have h12 : ∑ v : Fin 5, fig2Graph.degree v = 12 := by
      simp_rw [fig2Graph_degree_eq]
      decide
    omega
  have hM1 : fig2Graph.firstZagrebIndex = 30 := by
    rw [fig2Graph.firstZagrebIndex_eq_sum_degree_sq]
    have hnat : ∑ v : Fin 5, fig2Graph.degree v ^ 2 = 30 := by
      simp_rw [fig2Graph_degree_eq]
      decide
    exact_mod_cast hnat
  have hmin : fig2Graph.minEdgeNeighborhoodDegree = 5 := by
    apply le_antisymm
    · calc fig2Graph.minEdgeNeighborhoodDegree
          ≤ fig2Graph.edgeNeighborhoodDegree 2 := fig2Graph.minEdgeNeighborhoodDegree_le 2
        _ = 5 := by rw [fig2Graph_Se_eq]; decide
    · apply fig2Graph.le_minEdgeNeighborhoodDegree_of_forall_le
      intro v
      rw [fig2Graph_Se_eq]
      split_ifs <;> omega
  have hmax : fig2Graph.maxEdgeNeighborhoodDegree = 10 := by
    apply le_antisymm
    · apply fig2Graph.maxEdgeNeighborhoodDegree_le_of_forall_le
      intro v
      rw [fig2Graph_Se_eq]
      split_ifs <;> omega
    · calc 10 = fig2Graph.edgeNeighborhoodDegree 0 := by rw [fig2Graph_Se_eq]; decide
        _ ≤ fig2Graph.maxEdgeNeighborhoodDegree := fig2Graph.le_maxEdgeNeighborhoodDegree 0
  have hn10 : fig2Graph.edgeNeighborhoodDegreeCount 10 = 2 := by
    rw [fig2Graph.edgeNeighborhoodDegreeCount_def]
    simp_rw [fig2Graph_Se_eq]
    decide
  have hn6 : fig2Graph.edgeNeighborhoodDegreeCount 6 = 1 := by
    rw [fig2Graph.edgeNeighborhoodDegreeCount_def]
    simp_rw [fig2Graph_Se_eq]
    decide
  have hn5 : fig2Graph.edgeNeighborhoodDegreeCount 5 = 2 := by
    rw [fig2Graph.edgeNeighborhoodDegreeCount_def]
    simp_rw [fig2Graph_Se_eq]
    decide
  have hmod : 2 * fig2Graph.firstZagrebIndex - 4 * (#fig2Graph.edgeFinset : ℝ) -
      (Fintype.card (Fin 5) : ℝ) * (fig2Graph.minEdgeNeighborhoodDegree : ℝ) =
      2 * ((fig2Graph.maxEdgeNeighborhoodDegree : ℝ) -
        (fig2Graph.minEdgeNeighborhoodDegree : ℝ)) + 1 := by
    rw [hM1, hm, hmin, hmax, Fintype.card_fin]
    norm_num
  exact ⟨Fintype.card_fin 5, hm, hmin, hmax, hM1, hmod, hn10, hn6, hn5⟩

/-- **Example 3.13 (Figure 2)** attains equality in Theorem 3.12 (`Theorem3`) parts (3) and (4)
with $q = 2$ and $r = 1$. -/
theorem fig2Graph_attains_theorem3_parts34 (a : ℝ) :
    let δ := fig2Graph.minEdgeNeighborhoodDegree
    let Δ := fig2Graph.maxEdgeNeighborhoodDegree
    let s := ((Δ : ℝ) ^ a - (δ : ℝ) ^ a) / ((Δ : ℝ) - (δ : ℝ))
    fig2Graph.generalKulliBasavaIndex a =
      (Fintype.card (Fin 5) : ℝ) * (δ : ℝ) ^ a +
        (2 * fig2Graph.firstZagrebIndex - 4 * (#fig2Graph.edgeFinset : ℝ) -
          (Fintype.card (Fin 5) : ℝ) * (δ : ℝ)) * s +
        (((δ + 1 : ℕ) : ℝ) ^ a - (δ : ℝ) ^ a - (1 : ℝ) * s) := by
  obtain ⟨hn, -, hmin, hmax, -, -, hn10, hn6, hn5⟩ := fig2Graph_invariants
  have heq := theorem3_parts34_eq fig2Graph fig2Graph_connected (by omega) (by omega)
    (q := 2) (r := 1) (by omega) (by omega) (by rwa [hmax]) (by rwa [hmin])
    (by rw [hmin, hn]; exact hn5) a
  simpa only [Nat.cast_one] using heq

/-- **Example 3.13 (Figure 2)** attains equality in Theorem 3.12 (`Theorem3`) part (5)
with $q = 2$ and $r = 1$. -/
theorem fig2Graph_attains_theorem3_part5 {a : ℝ} (ha : 1 < a) :
    let δ := fig2Graph.minEdgeNeighborhoodDegree
    let Δ := fig2Graph.maxEdgeNeighborhoodDegree
    let sl := (Real.log (Δ : ℝ) - Real.log (δ : ℝ)) / ((Δ : ℝ) - (δ : ℝ))
    Real.log (fig2Graph.generalMulKulliBasavaIndex a) =
      a * ((Fintype.card (Fin 5) : ℝ) * Real.log (δ : ℝ) +
        (2 * fig2Graph.firstZagrebIndex - 4 * (#fig2Graph.edgeFinset : ℝ) -
          (Fintype.card (Fin 5) : ℝ) * (δ : ℝ)) * sl +
        Real.log ((δ + 1 : ℕ) : ℝ) - Real.log (δ : ℝ) - (1 : ℝ) * sl) := by
  obtain ⟨hn, -, hmin, hmax, -, -, hn10, hn6, hn5⟩ := fig2Graph_invariants
  have heq := theorem3_part5_eq fig2Graph fig2Graph_connected (by omega) (by omega)
    (q := 2) (r := 1) (by omega) (by omega) (by rwa [hmax]) (by rwa [hmin])
    (by rw [hmin, hn]; exact hn5) ha
  simpa only [Nat.cast_one] using heq

end ExtremalExamples

end Papers.arxiv_2609_28143
