/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gaussian elimination over `𝔽₂` and reduction parameters (Lemma 4.2)

This module provides:

* Polynomial-time Gaussian elimination over `𝔽₂` (`gaussElimRows`), transforming any binary
  generator matrix `G ∈ 𝔽₂^{r × m}` into a full-row-rank basis generating the same binary linear
  code `𝒞(G)`.
* Exact reduction parameters (`pow2Log`, `chooseK`, `redEps`) and **Lemma 4.2 (`lem:poly-v2`,
  `main.tex:446-512`)** bounding `k = O(m)` and `ε ≥ exp(-λ ln 2 / (λ - 1)² - 1 / (λ - 1)) = Ω(1)`,
  together with polynomial-time computability of the parameter functions.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Complexity Turing.MultiTapeTM Finset Matrix
open scoped BigOperators

/-! ### Part 1: Gaussian elimination over `𝔽₂` -/

/-- Pad or truncate a bit-list to exact length `m`. -/
def padBits (m : ℕ) (r : List Bool) : List Bool :=
  (List.range m).map fun j => r.getD j false

/-- Bitwise XOR of two bit-lists truncated/padded to length `m`. -/
def xorBits (m : ℕ) (a b : List Bool) : List Bool :=
  (List.range m).map fun j => xor (a.getD j false) (b.getD j false)

/-- One column elimination step of Gaussian elimination over `𝔽₂`. -/
def gaussStep (m : ℕ) (st : List (List Bool) × List (List Bool)) (c : ℕ) :
    List (List Bool) × List (List Bool) :=
  (st.2.find? fun r => r.getD c false).elim st fun p =>
    (st.1 ++ [p], st.2.map fun r => if r.getD c false then xorBits m r p else r)

/-- Polynomial-time Gaussian elimination over `𝔽₂` producing a full-row-rank basis for the row
space of `rows` in `𝔽₂^m`. -/
def gaussElimRows (m : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  ((List.range m).foldl (gaussStep m) ([], rows.map (padBits m))).1

/-- Convert a list of bit-lists to a binary matrix in `𝔽₂^{rows.length × m}`. -/
def rowsToMatrix (m : ℕ) (rows : List (List Bool)) : Matrix (Fin rows.length) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => boolToZMod2 ((rows.getD i.val []).getD j.val false)

theorem rowsToMatrix_apply (m : ℕ) (rows : List (List Bool)) (i : Fin rows.length) (j : Fin m) :
    rowsToMatrix m rows i j = boolToZMod2 ((rows.getD i.val []).getD j.val false) := by rfl

private def rowVec (m : ℕ) (r : List Bool) : Fin m → ZMod 2 :=
  fun j => boolToZMod2 (r.getD j.val false)

private theorem length_padBits (m : ℕ) (r : List Bool) : (padBits m r).length = m := by
  simp [padBits]

private theorem getD_padBits {m j : ℕ} (r : List Bool) (hj : j < m) :
    (padBits m r).getD j false = r.getD j false := by
  rw [padBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem length_xorBits (m : ℕ) (a b : List Bool) : (xorBits m a b).length = m := by
  simp [xorBits]

private theorem getD_xorBits {m j : ℕ} (a b : List Bool) (hj : j < m) :
    (xorBits m a b).getD j false = xor (a.getD j false) (b.getD j false) := by
  rw [xorBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem rowVec_padBits (m : ℕ) (r : List Bool) : rowVec m (padBits m r) = rowVec m r := by
  funext j
  simp only [rowVec, getD_padBits r j.isLt]

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    boolToZMod2_false, boolToZMod2_true, add_zero, zero_add]; decide

theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  cases a <;> cases b <;> simp_all [boolToZMod2_false, boolToZMod2_true]

theorem boolToZMod2_eq_zero_iff (a : Bool) : boolToZMod2 a = 0 ↔ a = false := by
  cases a <;> simp [boolToZMod2_false, boolToZMod2_true]

private theorem rowVec_xorBits (m : ℕ) (a b : List Bool) :
    rowVec m (xorBits m a b) = rowVec m a + rowVec m b := by
  funext j
  simp only [rowVec, Pi.add_apply, getD_xorBits a b j.isLt, boolToZMod2_xor]

private def GaussInv (m : ℕ) (rows : List (List Bool)) (c : ℕ)
    (st : List (List Bool) × List (List Bool)) : Prop :=
  (∀ r ∈ st.1, r.length = m) ∧
  (∀ r ∈ st.2, r.length = m) ∧
  st.1.length ≤ c ∧
  st.2.length = rows.length ∧
  (∀ r ∈ st.2, ∀ j < c, r.getD j false = false) ∧
  Submodule.span (ZMod 2) (rowVec m '' ({r | r ∈ st.1} ∪ {r | r ∈ st.2})) =
    Submodule.span (ZMod 2) (rowVec m '' {r | r ∈ rows}) ∧
  ∃ pivs : List ℕ, pivs.length = st.1.length ∧ pivs.Pairwise (· < ·) ∧ (∀ p ∈ pivs, p < c) ∧
    ∀ i : Fin st.1.length,
      (st.1.getD i.val []).getD (pivs.getD i.val 0) false = true ∧
      ∀ j < pivs.getD i.val 0, (st.1.getD i.val []).getD j false = false

private theorem gaussInv_zero (m : ℕ) (rows : List (List Bool)) :
    GaussInv m rows 0 ([], rows.map (padBits m)) := by
  refine ⟨by simp, ?_, by simp, by simp, fun _ _ _ hj => by omega, ?_, [], rfl, by simp,
    by simp, fun i => by exact Fin.elim0 i⟩
  · intro r hr
    obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
    exact length_padBits m r₀
  · congr 1
    ext v
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, List.not_mem_nil, false_or,
      List.mem_map]
    constructor
    · rintro ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
      exact ⟨r₀, hr₀, (rowVec_padBits m r₀).symm⟩
    · rintro ⟨r₀, hr₀, rfl⟩
      exact ⟨padBits m r₀, ⟨r₀, hr₀, rfl⟩, rowVec_padBits m r₀⟩

private theorem gaussInv_step {m c : ℕ} (hc : c < m) (rows : List (List Bool))
    {st : List (List Bool) × List (List Bool)} (h : GaussInv m rows c st) :
    GaussInv m rows (c + 1) (gaussStep m st c) := by
  obtain ⟨hblen, hrlen, hbc, hrc, hzero, hspan, pivs, hpivlen, hpair, hpivlt, hech⟩ := h
  unfold gaussStep
  cases hfind : st.2.find? fun r => r.getD c false with
  | none =>
    simp only [Option.elim_none]
    refine ⟨hblen, hrlen, by omega, hrc, fun r hr j hj => ?_, hspan, pivs, hpivlen, hpair,
      fun p hp => Nat.lt_succ_of_lt (hpivlt p hp), hech⟩
    by_cases hjc : j < c
    · exact hzero r hr j hjc
    · have hjeq : j = c := by omega
      subst hjeq
      have hff := List.find?_eq_none.mp hfind r hr
      exact Bool.eq_false_iff.mpr hff
  | some p =>
    simp only [Option.elim_some]
    have hp_mem : p ∈ st.2 := List.mem_of_find?_eq_some hfind
    have hp_c : p.getD c false = true :=
      List.find?_some (p := fun r : List Bool => r.getD c false) hfind
    have hp_len : p.length = m := hrlen p hp_mem
    refine ⟨?_, ?_, by simp; omega, by simp [hrc], ?_, ?_, pivs ++ [c], ?_, ?_, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hblen r hr
      · exact hp_len
    · intro r hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      split_ifs
      · exact length_xorBits m r₀ p
      · exact hrlen r₀ hr₀
    · intro r hr j hj
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      by_cases hjc : j < c
      · split_ifs
        · rw [getD_xorBits r₀ p (by omega), hzero r₀ hr₀ j hjc, hzero p hp_mem j hjc]; rfl
        · exact hzero r₀ hr₀ j hjc
      · have hjeq : j = c := by omega
        subst hjeq
        split_ifs with hrc'
        · rw [getD_xorBits r₀ p hc, hrc', hp_c]; rfl
        · exact Bool.eq_false_iff.mpr hrc'
    · rw [← hspan]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro v ⟨r, hr, rfl⟩
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
          List.mem_map] at hr
        rcases hr with (hr | rfl) | ⟨r₀, hr₀, rfl⟩
        · exact Submodule.subset_span ⟨r, Or.inl hr, rfl⟩
        · exact Submodule.subset_span ⟨r, Or.inr hp_mem, rfl⟩
        · split_ifs
          · rw [rowVec_xorBits]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨r₀, Or.inr hr₀, rfl⟩)
              (Submodule.subset_span ⟨p, Or.inr hp_mem, rfl⟩)
          · exact Submodule.subset_span ⟨r₀, Or.inr hr₀, rfl⟩
      · rw [Submodule.span_le]
        rintro v ⟨r, hr, rfl⟩
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hr
        rcases hr with hr | hr
        · exact Submodule.subset_span ⟨r, Or.inl (List.mem_append_left _ hr), rfl⟩
        · have hp_in : rowVec m p ∈ Submodule.span (ZMod 2)
              (rowVec m '' ({r | r ∈ st.1 ++ [p]} ∪
                {r | r ∈ st.2.map fun r => if r.getD c false = true then xorBits m r p else r})) :=
            Submodule.subset_span ⟨p, Or.inl (List.mem_append_right _ (List.mem_singleton_self _)),
              rfl⟩
          by_cases hrc' : r.getD c false = true
          · have hxr_in : rowVec m (xorBits m r p) ∈ Submodule.span (ZMod 2)
                (rowVec m '' ({r | r ∈ st.1 ++ [p]} ∪
                  {r | r ∈ st.2.map fun r =>
                    if r.getD c false = true then xorBits m r p else r})) :=
              Submodule.subset_span ⟨xorBits m r p,
                Or.inr (List.mem_map.mpr ⟨r, hr, by rw [ite_eq_left hrc']⟩), rfl⟩
            have heq : rowVec m r = rowVec m (xorBits m r p) + rowVec m p := by
              rw [rowVec_xorBits, add_assoc]
              funext j
              simp only [Pi.add_apply, zmod2_add_self, add_zero]
            rw [heq]
            exact Submodule.add_mem _ hxr_in hp_in
          · exact Submodule.subset_span ⟨r,
              Or.inr (List.mem_map.mpr ⟨r, hr, by rw [ite_eq_right hrc']⟩), rfl⟩
    · simp [hpivlen]
    · rw [List.pairwise_append]
      exact ⟨hpair, List.pairwise_singleton _ _, fun a ha b hb => by
        obtain rfl := List.mem_singleton.mp hb
        exact hpivlt a ha⟩
    · intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact Nat.lt_succ_of_lt (hpivlt q hq)
      · exact Nat.lt_succ_self q
    · intro i
      by_cases hi : i.val < st.1.length
      · have h1 : (st.1 ++ [p]).getD i.val [] = st.1.getD i.val [] := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        have h2 : (pivs ++ [c]).getD i.val 0 = pivs.getD i.val 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        rw [h1, h2]
        exact hech ⟨i.val, hi⟩
      · have hieq : i.val = st.1.length := by
          have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        have h1 : (st.1 ++ [p]).getD i.val [] = p := by
          rw [hieq, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        have h2 : (pivs ++ [c]).getD i.val 0 = c := by
          rw [hieq, ← hpivlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [h1, h2]
        exact ⟨hp_c, fun j hj => hzero p hp_mem j hj⟩

private theorem gaussInv_final (m : ℕ) (rows : List (List Bool)) :
    GaussInv m rows m ((List.range m).foldl (gaussStep m) ([], rows.map (padBits m))) := by
  suffices h : ∀ k ≤ m,
      GaussInv m rows k ((List.range k).foldl (gaussStep m) ([], rows.map (padBits m))) from
    h m le_rfl
  intro k hk
  induction k with
  | zero => simpa using gaussInv_zero m rows
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact gaussInv_step (by omega) rows (ih (by omega))

theorem gaussElimRows_row_length (m : ℕ) (rows : List (List Bool)) :
    ∀ r ∈ gaussElimRows m rows, r.length = m :=
  (gaussInv_final m rows).1

theorem gaussElimRows_length_le (m : ℕ) (rows : List (List Bool)) :
    (gaussElimRows m rows).length ≤ m :=
  (gaussInv_final m rows).2.2.1

/-- `gaussElimRows m rows` has full row rank over `𝔽₂`. -/
theorem gaussElimRows_fullRowRank (m : ℕ) (rows : List (List Bool))
    {x : Fin (gaussElimRows m rows).length → ZMod 2}
    (hx : x ᵥ* rowsToMatrix m (gaussElimRows m rows) = 0) : x = 0 := by
  obtain ⟨_, _, _, _, _, _, pivs, hpivlen, hpair, hpivlt, hech⟩ := gaussInv_final m rows
  change pivs.length = (gaussElimRows m rows).length at hpivlen
  change ∀ i : Fin (gaussElimRows m rows).length,
    ((gaussElimRows m rows).getD i.val []).getD (pivs.getD i.val 0) false = true ∧
      ∀ j < pivs.getD i.val 0, ((gaussElimRows m rows).getD i.val []).getD j false = false at hech
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < (gaussElimRows m rows).length, x ⟨k, hk⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i => hall i.val i.isLt)
  let k₀ := Nat.find hex
  obtain ⟨hk₀, hxk₀⟩ := Nat.find_spec hex
  have hlt_zero : ∀ i : Fin (gaussElimRows m rows).length, i.val < k₀ → x i = 0 := by
    intro i hi
    by_contra hnz
    exact Nat.find_min hex hi ⟨i.isLt, hnz⟩
  let p₀ := pivs.getD k₀ 0
  have hp₀_lt : p₀ < m := by
    have hk₀p : k₀ < pivs.length := by omega
    have hmem : p₀ ∈ pivs := by
      dsimp only [p₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₀p, Option.getD_some]
      exact List.getElem_mem hk₀p
    exact hpivlt p₀ hmem
  have hcol := congrFun hx ⟨p₀, hp₀_lt⟩
  simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, rowsToMatrix, Matrix.of_apply] at hcol
  rw [Finset.sum_eq_single ⟨k₀, hk₀⟩] at hcol
  · have h1 := (hech ⟨k₀, hk₀⟩).1
    rw [h1, boolToZMod2_true, mul_one] at hcol
    exact hxk₀ hcol
  · intro i _ hi
    by_cases hlt : i.val < k₀
    · rw [hlt_zero i hlt, zero_mul]
    · have hgt : k₀ < i.val := by
        have hne' : i.val ≠ k₀ := fun h => hi (Fin.ext h)
        omega
      have hp_lt : p₀ < pivs.getD i.val 0 := by
        have hk₀p : k₀ < pivs.length := by omega
        have hip : i.val < pivs.length := by omega
        have h1 : p₀ = pivs[k₀]'hk₀p := by
          dsimp only [p₀]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₀p, Option.getD_some]
        have h2 : pivs.getD i.val 0 = pivs[i.val]'hip := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip, Option.getD_some]
        rw [h1, h2]
        exact List.pairwise_iff_getElem.mp hpair k₀ i.val hk₀p hip hgt
      rw [(hech i).2 p₀ hp_lt, boolToZMod2_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `gaussElimRows` preserves the generated binary linear code `𝒞(G)`. -/
theorem gaussElimRows_code_eq (I : GapMWCInstance) (hrows : I.entries.length = I.rows) :
    (rowsToMatrix I.cols (gaussElimRows I.cols I.entries)).generatedBy = I.code := by
  obtain ⟨_, _, _, _, hzero, hspan, _⟩ := gaussInv_final I.cols I.entries
  have hgen_eq (ls : List (List Bool)) :
      (rowsToMatrix I.cols ls).generatedBy =
        Submodule.span (ZMod 2) (rowVec I.cols '' {r | r ∈ ls}) := by
    ext v
    rw [Matrix.generatedBy_def, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      have hvec : x ᵥ* rowsToMatrix I.cols ls =
          ∑ i : Fin ls.length, x i • rowVec I.cols (ls.getD i.val []) := by
        funext j
        simp only [Matrix.vecMul, dotProduct, rowsToMatrix, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, rowVec]
      rw [Matrix.vecMulLinear_apply, hvec]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨ls.getD i.val [], ?_, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      exact List.getElem_mem i.isLt
    · intro hv
      refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hv
      · rintro _ ⟨r, hr, rfl⟩
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hr
        refine ⟨Pi.single ⟨k, hk⟩ 1, ?_⟩
        funext j
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, rowsToMatrix,
          Matrix.of_apply, rowVec]
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin ls.length)]
        · have hrow : ls.getD k [] = r := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
          rw [Pi.single_eq_same, one_mul, hrow]
        · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rintro _ _ _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
        exact ⟨x₁ + x₂, by simp⟩
      · rintro a _ _ ⟨x, rfl⟩
        exact ⟨a • x, by simp⟩
  have hcode_I : I.code = (rowsToMatrix I.cols I.entries).generatedBy := by
    ext v
    simp only [GapMWCInstance.code_eq, Matrix.generatedBy_def, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun i => x ⟨i.val, by omega⟩, ?_⟩
      funext j
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, rowsToMatrix,
        GapMWCInstance.toMatrix_apply, Matrix.of_apply]
      exact Fintype.sum_equiv (finCongr hrows) _ _ fun i => rfl
    · rintro ⟨x, rfl⟩
      refine ⟨fun i => x ⟨i.val, by omega⟩, ?_⟩
      funext j
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, rowsToMatrix,
        GapMWCInstance.toMatrix_apply, Matrix.of_apply]
      exact (Fintype.sum_equiv (finCongr hrows) _ _ fun i => rfl).symm
  rw [hcode_I, hgen_eq, hgen_eq, ← hspan]
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono Set.subset_union_left)
  · rw [Submodule.span_le]
    rintro v ⟨r, hr, rfl⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hr
    rcases hr with hr | hr
    · exact Submodule.subset_span ⟨r, hr, rfl⟩
    · have h0 : rowVec I.cols r = 0 := funext fun j => by
        simp only [rowVec, Pi.zero_apply, hzero r hr j.val j.isLt, boolToZMod2_false]
      rw [h0]
      exact Submodule.zero_mem _

section GaussPolyTime

attribute [local irreducible] encUnary encBits encBool encPair encList encOption

private theorem polytime_padBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hrng : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1)
      (encPair encUnary encBits) (encList encUnary) :=
    (ComputableInPolyTime.fst encUnary encBits).trans ComputableInPolyTime.range
  have hbit : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encUnary encBits) encUnary) encBool :=
    (((ComputableInPolyTime.fst (encPair encUnary encBits) encUnary).trans
      (ComputableInPolyTime.snd encUnary encBits)).prod
      (ComputableInPolyTime.snd (encPair encUnary encBits) encUnary)).trans
      (ComputableInPolyTime.bitsGetD false)
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × List Bool) (j : ℕ) => p.2.getD j false) hrng hbit
  exact hmap.trans (bits_encList_polyTime encBool).2

private theorem polytime_xorBits :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => xorBits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  let encIn := encPair (encPair encUnary encBits) encBits
  have hrng : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => List.range p.1.1)
      encIn (encList encUnary) :=
    ((ComputableInPolyTime.fst (encPair encUnary encBits) encBits).trans
      (ComputableInPolyTime.fst encUnary encBits)).trans ComputableInPolyTime.range
  have hA : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.1.1.2)
      (encPair encIn encUnary) encBits :=
    ((ComputableInPolyTime.fst encIn encUnary).trans
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).trans
      (ComputableInPolyTime.snd encUnary encBits)
  have hB : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.1.2)
      (encPair encIn encUnary) encBits :=
    (ComputableInPolyTime.fst encIn encUnary).trans
      (ComputableInPolyTime.snd (encPair encUnary encBits) encBits)
  have hj : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.2)
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have hbitA := (hA.prod hj).trans (ComputableInPolyTime.bitsGetD false)
  have hbitB := (hB.prod hj).trans (ComputableInPolyTime.bitsGetD false)
  have hxor := (hbitA.prod hbitB).trans ComputableInPolyTime.bool_xor
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (p : (ℕ × List Bool) × List Bool) (j : ℕ) =>
      xor (p.1.2.getD j false) (p.2.getD j false)) hrng hxor
  exact hmap.trans (bits_encList_polyTime encBool).2

private theorem polytime_gaussStep :
    ComputableInPolyTime
      (fun p : (ℕ × (List (List Bool) × List (List Bool))) × ℕ => gaussStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encPair (encList encBits) (encList encBits))) encUnary)
      (encPair (encList encBits) (encList encBits)) := by
  let encSt := encPair (encList encBits) (encList encBits)
  let encIn := encPair (encPair encUnary encSt) encUnary
  have hm : ComputableInPolyTime
      (fun p : (ℕ × (List (List Bool) × List (List Bool))) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst (encPair encUnary encSt) encUnary).trans
      (ComputableInPolyTime.fst encUnary encSt)
  have hst : ComputableInPolyTime
      (fun p : (ℕ × (List (List Bool) × List (List Bool))) × ℕ => p.1.2) encIn encSt :=
    (ComputableInPolyTime.fst (encPair encUnary encSt) encUnary).trans
      (ComputableInPolyTime.snd encUnary encSt)
  have hrem : ComputableInPolyTime
      (fun p : (ℕ × (List (List Bool) × List (List Bool))) × ℕ => p.1.2.2)
      encIn (encList encBits) :=
    hst.trans (ComputableInPolyTime.snd (encList encBits) (encList encBits))
  have hc : ComputableInPolyTime
      (fun p : (ℕ × (List (List Bool) × List (List Bool))) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd (encPair encUnary encSt) encUnary
  have htest : ComputableInPolyTime
      (fun q : ((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool =>
        q.2.getD q.1.2 false)
      (encPair encIn encBits) encBool :=
    ((ComputableInPolyTime.snd encIn encBits).prod
      ((ComputableInPolyTime.fst encIn encBits).trans hc)).trans
      (ComputableInPolyTime.bitsGetD false)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : (ℕ × (List (List Bool) × List (List Bool))) × ℕ) (r : List Bool) =>
      r.getD p.2 false) hrem htest
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool =>
        (q.1.1.2.1 ++ [q.2],
          q.1.1.2.2.map fun r => if r.getD q.1.2 false then xorBits q.1.1.1 r q.2 else r))
      (encPair encIn encBits) encSt := by
    let encQ := encPair encIn encBits
    have hbasisQ : ComputableInPolyTime
        (fun q : ((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool => q.1.1.2.1)
        encQ (encList encBits) :=
      ((ComputableInPolyTime.fst encIn encBits).trans hst).trans
        (ComputableInPolyTime.fst (encList encBits) (encList encBits))
    have hpQ : ComputableInPolyTime
        (fun q : ((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool => q.2)
        encQ encBits :=
      ComputableInPolyTime.snd encIn encBits
    have hsingP : ComputableInPolyTime
        (fun q : ((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool => [q.2])
        encQ (encList encBits) :=
      (hpQ.prod (ComputableInPolyTime.const [])).trans (ComputableInPolyTime.cons encBits)
    have hnewBasis := ComputableInPolyTime.listAppend' hbasisQ hsingP
    have hremQ : ComputableInPolyTime
        (fun q : ((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool => q.1.1.2.2)
        encQ (encList encBits) :=
      (ComputableInPolyTime.fst encIn encBits).trans hrem
    have hrowStep : ComputableInPolyTime
        (fun z : (((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool) × List Bool =>
          if z.2.getD z.1.1.2 false then xorBits z.1.1.1.1 z.2 z.1.2 else z.2)
        (encPair encQ encBits) encBits := by
      have hcond : ComputableInPolyTime
          (fun z : (((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool) × List Bool =>
            z.2.getD z.1.1.2 false)
          (encPair encQ encBits) encBool :=
        ((ComputableInPolyTime.snd encQ encBits).prod
          (((ComputableInPolyTime.fst encQ encBits).trans
            (ComputableInPolyTime.fst encIn encBits)).trans hc)).trans
          (ComputableInPolyTime.bitsGetD false)
      have hmZ := ((ComputableInPolyTime.fst encQ encBits).trans
        (ComputableInPolyTime.fst encIn encBits)).trans hm
      have hrZ := ComputableInPolyTime.snd encQ encBits
      have hpZ := (ComputableInPolyTime.fst encQ encBits).trans hpQ
      have hxorZ := ((hmZ.prod hrZ).prod hpZ).trans polytime_xorBits
      exact ComputableInPolyTime.ite' hcond hxorZ hrZ
    have hnewRem := ComputableInPolyTime.mapWithInput
      (f := fun (q : ((ℕ × (List (List Bool) × List (List Bool))) × ℕ) × List Bool)
          (r : List Bool) =>
        if r.getD q.1.2 false then xorBits q.1.1.1 r q.2 else r) hremQ hrowStep
    exact hnewBasis.prod hnewRem
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (ℕ × (List (List Bool) × List (List Bool))) × ℕ) (piv : List Bool) =>
      (p.1.2.1 ++ [piv],
        p.1.2.2.map fun r => if r.getD p.2 false then xorBits p.1.1 r piv else r))
    hfind hst hbody).of_enc_eq fun p => congrArg encSt rfl

theorem computableInPolyTime_gaussElimRows :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gaussElimRows p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  let encIn := encPair encUnary (encList encBits)
  let encSt := encPair (encList encBits) (encList encBits)
  have hpar := ComputableInPolyTime.fst encUnary (encList encBits)
  have hlist := hpar.trans ComputableInPolyTime.range
  have hpadRows := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × List (List Bool)) (r : List Bool) => padBits p.1 r)
    (ComputableInPolyTime.snd encUnary (encList encBits))
    ((((ComputableInPolyTime.fst encIn encBits).trans hpar).prod
      (ComputableInPolyTime.snd encIn encBits)).trans polytime_padBits)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => (([] : List (List Bool)), p.2.map (padBits p.1)))
      encIn encSt :=
    (ComputableInPolyTime.const []).prod hpadRows
  let inv (x : ℕ × List (List Bool)) (consumed : List ℕ)
      (st : List (List Bool) × List (List Bool)) : Prop :=
    st.1.length ≤ consumed.length ∧ st.2.length = x.2.length ∧
      (∀ r ∈ st.1, r.length = x.1) ∧ (∀ r ∈ st.2, r.length = x.1)
  have hbase : ∀ x, inv x [] ([], x.2.map (padBits x.1)) := fun x =>
    ⟨le_rfl, by simp, by simp, fun r hr => by
      obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr; exact length_padBits x.1 r₀⟩
  have hpreserve : ∀ x consumed state value, consumed ++ [value] <+: List.range x.1 →
      inv x consumed state → inv x (consumed ++ [value]) (gaussStep x.1 state value) := by
    intro x consumed st c _ ⟨hb, hr, hblen, hrlen⟩
    unfold gaussStep
    cases hfind : st.2.find? fun r => r.getD c false with
    | none =>
      simp only [Option.elim_none]
      exact ⟨by simp; omega, hr, hblen, hrlen⟩
    | some p =>
      simp only [Option.elim_some]
      have hp_mem : p ∈ st.2 := List.mem_of_find?_eq_some hfind
      refine ⟨by simp; omega, by simp [hr], ?_, ?_⟩
      · intro r hr'
        simp only [List.mem_append, List.mem_singleton] at hr'
        rcases hr' with hr' | rfl
        · exact hblen r hr'
        · exact hrlen r hp_mem
      · intro r hr'
        obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
        split_ifs
        · exact length_xorBits x.1 r₀ p
        · exact hrlen r₀ hr₀
  let size (x : ℕ × List (List Bool)) : ℕ :=
    2 * (x.1 * (2 * x.1 + 1)) + 1 + x.2.length * (2 * x.1 + 1)
  have hsize : PolyBounded (fun x : ℕ × List (List Bool) => (encIn x).length) size := by
    refine ⟨fun n => 6 * (n + 1) ^ 2, Cslib.polynomiallyBounded_iff_le.mpr ⟨6, 2, fun _ => le_rfl⟩,
      fun x => ?_⟩
    have hm_le : x.1 ≤ (encIn x).length := by
      have h1 : (encUnary x.1).length = x.1 := by
        simp only [encUnary_apply, List.length_replicate]
      have h2 := length_encPair (enc₁ := encUnary) (enc₂ := encList encBits) x
      dsimp only [encIn]
      omega
    have hr_le : x.2.length ≤ (encIn x).length := by
      have h1 : x.2.length ≤ (encList encBits x.2).length :=
        SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) x.2
      have h2 := length_encPair (enc₁ := encUnary) (enc₂ := encList encBits) x
      dsimp only [encIn]
      omega
    dsimp only [size]
    nlinarith
  have hbound : ∀ x consumed state, consumed <+: List.range x.1 → inv x consumed state →
      (encSt state).length ≤ size x := by
    intro x consumed st hpre ⟨hb, hr, hblen, hrlen⟩
    have hclen : consumed.length ≤ x.1 := by
      simpa [List.length_range] using hpre.length_le
    have h1 : (encList encBits st.1).length ≤ x.1 * (2 * x.1 + 1) := by
      have hle := length_encList_le encBits st.1 (b := x.1) fun r hr' => by
        simpa [encBits] using (hblen r hr').le
      exact hle.trans (Nat.mul_le_mul_right _ (hb.trans hclen))
    have h2 : (encList encBits st.2).length ≤ x.2.length * (2 * x.1 + 1) := by
      have hle := length_encList_le encBits st.2 (b := x.1) fun r hr' => by
        simpa [encBits] using (hrlen r hr').le
      rwa [hr] at hle
    have hpair := length_encPair (enc₁ := encList encBits) (enc₂ := encList encBits) st
    dsimp only [encSt, size]
    omega
  have hfold := (ComputableInPolyTime.foldlWith_spec hpar hlist hinit polytime_gaussStep
    inv hbase hpreserve hsize hbound).1
  exact hfold.trans (ComputableInPolyTime.fst (encList encBits) (encList encBits))

end GaussPolyTime

/-! ### Part 2: Reduction parameters and Lemma 4.2 (`lem:poly-v2`, `main.tex:446-512`) -/

/-- Exponent `d = ⌊log₂(2 p₁ m / q₁ + 1)⌋ + 1` so that `N = 2^d` is a power of two strictly
exceeding `2 (p₁ / q₁) m` with `N = O(m)` (`main.tex:390-393`). -/
def pow2Log (p₁ q₁ m : ℕ) : ℕ :=
  Nat.log 2 (2 * p₁ * m / q₁ + 1) + 1

/-- Upper search bound `N * q₁ / (p₁ - q₁) + 2` for `chooseK`. -/
def chooseKBound (p₁ q₁ N : ℕ) : ℕ :=
  N * q₁ / (p₁ - q₁) + 2

/-- Computable exact integer `k = ⌈ln 2 / ln((1 - 2 t / N) / (1 - 2 (p₁/q₁) t / N))⌉`
(`main.tex:432-434`), computed via exact integer arithmetic without floating point. -/
def chooseK (p₁ q₁ N t : ℕ) : ℕ :=
  (((List.range (chooseKBound p₁ q₁ N)).map (· + 1)).find? fun k =>
    decide (2 * (q₁ * N - 2 * p₁ * t) ^ k ≤ (q₁ * (N - 2 * t)) ^ k)).getD (chooseKBound p₁ q₁ N)

/-- Rational threshold `ε = (1 - 2 t / N)^k` (`main.tex:441`). -/
def redEps (N t k : ℕ) : ℚ :=
  (((N - 2 * t : ℕ) : ℚ) / (N : ℚ)) ^ k

theorem redEps_eq (N t k : ℕ) :
    redEps N t k = (((N - 2 * t : ℕ) : ℚ) / (N : ℚ)) ^ k := by rfl

theorem pow2Log_pos (p₁ q₁ m : ℕ) : 0 < pow2Log p₁ q₁ m :=
  Nat.succ_pos _

theorem two_pow_pow2Log_gt {p₁ q₁ m : ℕ} (hq : 0 < q₁) :
    2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (m : ℝ) < ((2 ^ pow2Log p₁ q₁ m : ℕ) : ℝ) := by
  have hlt : 2 * p₁ * m / q₁ + 1 < 2 ^ pow2Log p₁ q₁ m := by
    unfold pow2Log
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hdiv : 2 * p₁ * m < q₁ * (2 * p₁ * m / q₁ + 1) := by
    have := Nat.lt_mul_div_succ (2 * p₁ * m) hq
    linarith
  have hnat : 2 * p₁ * m < q₁ * 2 ^ pow2Log p₁ q₁ m :=
    lt_of_lt_of_le hdiv (Nat.mul_le_mul_left q₁ hlt.le)
  have hreal : (2 : ℝ) * (p₁ : ℝ) * (m : ℝ) < (q₁ : ℝ) * ((2 ^ pow2Log p₁ q₁ m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hqpos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq
  rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hqpos]
  linarith

theorem two_pow_pow2Log_le (p₁ q₁ m : ℕ) :
    2 ^ pow2Log p₁ q₁ m ≤ 2 * (2 * p₁ * m / q₁ + 1) := by
  unfold pow2Log
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

/-- **Lemma 4.2 (analytic bounds, `lem:poly-v2`, `main.tex:446-512`)**: For any real `λ > 1`,
integer `N > 2 λ m`, and `1 ≤ t < m`, the integer `k = ⌈ln 2 / ln((1 - a) / (1 - b))⌉` satisfies
`k ≤ N ln 2 / (2 (λ - 1) t) + 1 = O(m)` and
`ε = (1 - a)^k ≥ exp(-λ ln 2 / (λ - 1)² - 1 / (λ - 1)) = Ω(1)`. -/
theorem lem_poly_v2_bounds {lam : ℝ} (hlam : 1 < lam) {m N t : ℕ}
    (ht1 : 1 ≤ t) (htm : t < m) (hN : 2 * lam * (m : ℝ) < (N : ℝ)) :
    let a : ℝ := (2 * (t : ℝ)) / (N : ℝ)
    let b : ℝ := (2 * lam * (t : ℝ)) / (N : ℝ)
    let k : ℕ := Nat.ceil (Real.log 2 / Real.log ((1 - a) / (1 - b)))
    0 < a ∧ a < b ∧ b < 1 ∧ 0 < k ∧
      (k : ℝ) ≤ (N : ℝ) * Real.log 2 / (2 * (lam - 1) * (t : ℝ)) + 1 ∧
      Real.exp (-(lam * Real.log 2 / (lam - 1) ^ 2) - 1 / (lam - 1)) ≤ (1 - a) ^ k := by
  intro a b k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have htm_r : (t : ℝ) < (m : ℝ) := by exact_mod_cast htm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    dsimp only [a, b]
    rw [div_lt_div_iff_of_pos_right hN_pos]
    nlinarith
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    rw [div_lt_one hN_pos]
    nlinarith
  have ha_lt1 : a < 1 := lt_trans hab hb_lt1
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hratio_gt1 : 1 < (1 - a) / (1 - b) := by
    rw [one_lt_div h1b]; linarith
  have hlog_ge : b - a ≤ Real.log ((1 - a) / (1 - b)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos h1b h1a)
    have hinv : Real.log ((1 - b) / (1 - a)) = -Real.log ((1 - a) / (1 - b)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at h1
    have h2 : (b - a) / (1 - a) ≤ Real.log ((1 - a) / (1 - b)) := by
      have heq : 1 - (1 - b) / (1 - a) = (b - a) / (1 - a) := by
        field_simp [h1a.ne']; ring
      linarith
    have h3 : b - a ≤ (b - a) / (1 - a) := by
      rw [le_div_iff₀ h1a]
      nlinarith
    exact le_trans h3 h2
  have hlog_pos : 0 < Real.log ((1 - a) / (1 - b)) := lt_of_lt_of_le (by linarith) hlog_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos hlog2_pos hlog_pos)
  have hk_lt : (k : ℝ) < Real.log 2 / Real.log ((1 - a) / (1 - b)) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog2_pos.le hlog_pos.le)
  have hba_eq : b - a = 2 * (lam - 1) * (t : ℝ) / (N : ℝ) := by
    dsimp only [a, b]; ring
  have hba_pos : 0 < b - a := by linarith
  have hdiv_le : Real.log 2 / Real.log ((1 - a) / (1 - b)) ≤ Real.log 2 / (b - a) :=
    div_le_div_of_nonneg_left hlog2_pos.le hba_pos hlog_ge
  have hk_le_ba : (k : ℝ) ≤ Real.log 2 / (b - a) + 1 := by linarith
  have hk_le_N : (k : ℝ) ≤ (N : ℝ) * Real.log 2 / (2 * (lam - 1) * (t : ℝ)) + 1 := by
    have heq : Real.log 2 / (b - a) = (N : ℝ) * Real.log 2 / (2 * (lam - 1) * (t : ℝ)) := by
      rw [hba_eq, div_div_eq_mul_div, mul_comm]
    linarith
  have heps_ge : Real.exp (-(lam * Real.log 2 / (lam - 1) ^ 2) - 1 / (lam - 1)) ≤ (1 - a) ^ k := by
    have hba_a : b - a = (lam - 1) * a := by dsimp only [a, b]; ring
    have ha_inv : a < 1 / lam := by
      dsimp only [a]
      rw [div_lt_div_iff₀ hN_pos (by linarith : (0 : ℝ) < lam)]
      nlinarith
    have hlog1a : -Real.log (1 - a) ≤ a / (1 - a) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a)
      rw [Real.log_inv] at h1
      have heq : (1 - a)⁻¹ - 1 = a / (1 - a) := by field_simp [h1a.ne']; ring
      linarith
    have hinv1a : 1 / (1 - a) ≤ lam / (lam - 1) := by
      rw [div_le_div_iff₀ h1a (by linarith : (0 : ℝ) < lam - 1)]
      have hmul : a * lam < 1 := by rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < lam)] at ha_inv
      nlinarith
    have ha1a : a / (1 - a) ≤ 1 / (lam - 1) := by
      rw [div_le_div_iff₀ h1a (by linarith : (0 : ℝ) < lam - 1)]
      have hmul : a * lam < 1 := by rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < lam)] at ha_inv
      nlinarith
    have hprod_le : (k : ℝ) * (-Real.log (1 - a)) ≤
        lam * Real.log 2 / (lam - 1) ^ 2 + 1 / (lam - 1) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k : ℝ) * (-Real.log (1 - a)) ≤
          (Real.log 2 / ((lam - 1) * a) + 1) * (a / (1 - a)) := by
        have hneg_nn : 0 ≤ -Real.log (1 - a) := by
          have := Real.log_nonpos h1a.le (by linarith)
          linarith
        have hkl : (k : ℝ) ≤ Real.log 2 / ((lam - 1) * a) + 1 := by rwa [← hba_a]
        exact mul_le_mul hkl hlog1a hneg_nn (by positivity)
      have h2 : (Real.log 2 / ((lam - 1) * a) + 1) * (a / (1 - a)) =
          (Real.log 2 / (lam - 1)) * (1 / (1 - a)) + a / (1 - a) := by
        field_simp [ha_pos.ne', h1a.ne', (show lam - 1 ≠ 0 by linarith)]
      have h3 : (Real.log 2 / (lam - 1)) * (1 / (1 - a)) ≤ lam * Real.log 2 / (lam - 1) ^ 2 := by
        have hpos : 0 ≤ Real.log 2 / (lam - 1) := div_nonneg hlog2_pos.le (by linarith)
        have hm := mul_le_mul_of_nonneg_left hinv1a hpos
        have heq : (Real.log 2 / (lam - 1)) * (lam / (lam - 1)) =
            lam * Real.log 2 / (lam - 1) ^ 2 := by
          field_simp [show lam - 1 ≠ 0 by linarith]
        linarith
      linarith
    have hlog_pow : Real.log ((1 - a) ^ k) = (k : ℝ) * Real.log (1 - a) := Real.log_pow (1 - a) k
    have hexp_pow : Real.exp (Real.log ((1 - a) ^ k)) = (1 - a) ^ k :=
      Real.exp_log (pow_pos h1a k)
    rw [← hexp_pow]
    apply Real.exp_le_exp.mpr
    rw [hlog_pow]
    linarith
  exact ⟨ha_pos, hab, hb_lt1, hk_pos, hk_le_N, heps_ge⟩

/-- For rational `λ = p₁ / q₁ > 1`, `chooseK p₁ q₁ N t` equals the exact ceiling
`⌈ln 2 / ln((1 - 2 t / N) / (1 - 2 λ t / N))⌉` of Equation (1) (`main.tex:432-434`). -/
theorem chooseK_eq_ceil {p₁ q₁ m N t : ℕ} (hq : 0 < q₁) (hgt : q₁ < p₁)
    (ht1 : 1 ≤ t) (htm : t < m) (hN : 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (m : ℝ) < (N : ℝ)) :
    chooseK p₁ q₁ N t =
      Nat.ceil (Real.log 2 /
        Real.log ((1 - 2 * (t : ℝ) / (N : ℝ)) /
          (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ)))) := by
  have hlam : (1 : ℝ) < (p₁ : ℝ) / (q₁ : ℝ) := by
    rw [one_lt_div (by exact_mod_cast hq : (0 : ℝ) < q₁)]
    exact_mod_cast hgt
  obtain ⟨ha_pos, hab, hb_lt1, hk_pos, hk_le_N, _⟩ := lem_poly_v2_bounds hlam ht1 htm hN
  set k₀ := Nat.ceil (Real.log 2 /
    Real.log ((1 - 2 * (t : ℝ) / (N : ℝ)) /
      (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ))))
  have hq_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    nlinarith
  have h2pt_lt : 2 * p₁ * t < q₁ * N := by
    have h1 : 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) < (N : ℝ) := by
      have : (t : ℝ) < (m : ℝ) := by exact_mod_cast htm
      nlinarith
    have h2 : (2 : ℝ) * (p₁ : ℝ) * (t : ℝ) < (q₁ : ℝ) * (N : ℝ) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hq_pos] at h1
      linarith
    exact_mod_cast h2
  have h2t_lt : 2 * t < N := by nlinarith
  have hcond_iff (k : ℕ) :
      2 * (q₁ * N - 2 * p₁ * t) ^ k ≤ (q₁ * (N - 2 * t)) ^ k ↔ k₀ ≤ k := by
    have hA : ((q₁ * (N - 2 * t) : ℕ) : ℝ) = (q₁ : ℝ) * (N : ℝ) * (1 - 2 * (t : ℝ) / (N : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub h2t_lt.le, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hN_pos.ne']
    have hB : ((q₁ * N - 2 * p₁ * t : ℕ) : ℝ) =
        (q₁ : ℝ) * (N : ℝ) * (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ)) := by
      rw [Nat.cast_sub h2pt_lt.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hq_pos.ne', hN_pos.ne']
    have hqN_pos : (0 : ℝ) < (q₁ : ℝ) * (N : ℝ) := mul_pos hq_pos hN_pos
    have h1a : 0 < 1 - 2 * (t : ℝ) / (N : ℝ) := by linarith
    have h1b : 0 < 1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ) := by linarith
    have hlog_pos : 0 < Real.log ((1 - 2 * (t : ℝ) / (N : ℝ)) /
        (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ))) :=
      Real.log_pos (by rw [one_lt_div h1b]; linarith)
    constructor
    · intro hle
      have hr : (2 : ℝ) * ((q₁ * N - 2 * p₁ * t : ℕ) : ℝ) ^ k ≤
          ((q₁ * (N - 2 * t) : ℕ) : ℝ) ^ k := by exact_mod_cast hle
      rw [hA, hB, mul_pow ((q₁ : ℝ) * N), mul_pow ((q₁ : ℝ) * N)] at hr
      have hdiv : (2 : ℝ) * (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ)) ^ k ≤
          (1 - 2 * (t : ℝ) / (N : ℝ)) ^ k := by
        have hpos := pow_pos hqN_pos k
        nlinarith
      have hrat : (2 : ℝ) ≤ ((1 - 2 * (t : ℝ) / (N : ℝ)) /
          (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ))) ^ k := by
        rw [div_pow, le_div_iff₀ (pow_pos h1b k)]
        exact hdiv
      have hlog := Real.log_le_log (by norm_num) hrat
      rw [Real.log_pow] at hlog
      exact Nat.ceil_le.mpr ((div_le_iff₀ hlog_pos).mpr hlog)
    · intro hge
      have hlog : Real.log 2 ≤ (k : ℝ) * Real.log ((1 - 2 * (t : ℝ) / (N : ℝ)) /
          (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ))) :=
        (div_le_iff₀ hlog_pos).mp (Nat.ceil_le.mp hge)
      rw [← Real.log_pow] at hlog
      have hrat : (2 : ℝ) ≤ ((1 - 2 * (t : ℝ) / (N : ℝ)) /
          (1 - 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (t : ℝ) / (N : ℝ))) ^ k := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log (by norm_num), Real.exp_log (pow_pos (div_pos h1a h1b) k)] at this
      rw [div_pow, le_div_iff₀ (pow_pos h1b k)] at hrat
      have hr : (2 : ℝ) * ((q₁ * N - 2 * p₁ * t : ℕ) : ℝ) ^ k ≤
          ((q₁ * (N - 2 * t) : ℕ) : ℝ) ^ k := by
        rw [hA, hB, mul_pow ((q₁ : ℝ) * N), mul_pow ((q₁ : ℝ) * N)]
        have hpos := pow_pos hqN_pos k
        nlinarith
      exact_mod_cast hr
  have hk₀_le_bound : k₀ ≤ chooseKBound p₁ q₁ N := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : (k₀ : ℝ) ≤ (N : ℝ) * (q₁ : ℝ) / (2 * ((p₁ : ℝ) - (q₁ : ℝ))) + 1 := by
      have hsub : (p₁ : ℝ) / (q₁ : ℝ) - 1 = ((p₁ : ℝ) - (q₁ : ℝ)) / (q₁ : ℝ) := by
        field_simp [hq_pos.ne']
      have hdiff_pos : (0 : ℝ) < (p₁ : ℝ) - (q₁ : ℝ) := by
        have : (q₁ : ℝ) < (p₁ : ℝ) := by exact_mod_cast hgt
        linarith
      have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have hden_ge : 2 * (((p₁ : ℝ) - (q₁ : ℝ)) / (q₁ : ℝ)) ≤
          2 * (((p₁ : ℝ) - (q₁ : ℝ)) / (q₁ : ℝ)) * (t : ℝ) :=
        le_mul_of_one_le_right (by positivity) ht1_r
      have hfrac : (N : ℝ) * Real.log 2 / (2 * ((p₁ : ℝ) / (q₁ : ℝ) - 1) * (t : ℝ)) ≤
          (N : ℝ) * (q₁ : ℝ) / (2 * ((p₁ : ℝ) - (q₁ : ℝ))) := by
        rw [hsub]
        have hstep1 : (N : ℝ) * Real.log 2 / (2 * (((p₁ : ℝ) - (q₁ : ℝ)) / (q₁ : ℝ)) * (t : ℝ)) ≤
            (N : ℝ) * 1 / (2 * (((p₁ : ℝ) - (q₁ : ℝ)) / (q₁ : ℝ))) := by
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog2_le hN_pos.le)
            (by positivity) hden_ge
        have heq : (N : ℝ) * 1 / (2 * (((p₁ : ℝ) - (q₁ : ℝ)) / (q₁ : ℝ))) =
            (N : ℝ) * (q₁ : ℝ) / (2 * ((p₁ : ℝ) - (q₁ : ℝ))) := by
          field_simp [hq_pos.ne', hdiff_pos.ne']
        linarith
      linarith
    have hdiv_r : (N : ℝ) * (q₁ : ℝ) / (2 * ((p₁ : ℝ) - (q₁ : ℝ))) ≤
        ((N * q₁ / (p₁ - q₁) : ℕ) : ℝ) + 1 := by
      have hdiff_pos : 0 < p₁ - q₁ := by omega
      have hmod := Nat.div_add_mod (N * q₁) (p₁ - q₁)
      have hlt_mod : N * q₁ % (p₁ - q₁) < p₁ - q₁ := Nat.mod_lt _ hdiff_pos
      have hnat : N * q₁ < (p₁ - q₁) * (N * q₁ / (p₁ - q₁) + 1) := by nlinarith
      have hreal : (N : ℝ) * (q₁ : ℝ) <
          ((p₁ : ℝ) - (q₁ : ℝ)) * (((N * q₁ / (p₁ - q₁) : ℕ) : ℝ) + 1) := by
        have hsub_cast : ((p₁ - q₁ : ℕ) : ℝ) = (p₁ : ℝ) - (q₁ : ℝ) := Nat.cast_sub hgt.le
        have hcast : ((N * q₁ : ℕ) : ℝ) <
            ((p₁ - q₁ : ℕ) : ℝ) * (((N * q₁ / (p₁ - q₁) : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        simpa only [Nat.cast_mul, hsub_cast] using hcast
      have hdiff_r : (0 : ℝ) < (p₁ : ℝ) - (q₁ : ℝ) := by
        have : (q₁ : ℝ) < (p₁ : ℝ) := by exact_mod_cast hgt
        linarith
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ((p₁ : ℝ) - (q₁ : ℝ)))]
      nlinarith
    have hfin : (k₀ : ℝ) ≤ ((chooseKBound p₁ q₁ N : ℕ) : ℝ) := by
      unfold chooseKBound
      push_cast
      linarith
    exact_mod_cast hfin
  unfold chooseK
  let L := (List.range (chooseKBound p₁ q₁ N)).map (· + 1)
  let pred : ℕ → Bool := fun k => decide (2 * (q₁ * N - 2 * p₁ * t) ^ k ≤ (q₁ * (N - 2 * t)) ^ k)
  have hfind : L.find? pred = some k₀ := by
    have hsplit : L = (List.range (k₀ - 1)).map (· + 1) ++ k₀ ::
        ((List.range (chooseKBound p₁ q₁ N - k₀)).map fun j => k₀ + j + 1) := by
      apply List.ext_getElem
      · simp [L]; omega
      · intro i hi1 hi2
        simp only [L, List.getElem_map, List.getElem_range]
        by_cases hlt : i < k₀ - 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]
          by_cases heq : i - (k₀ - 1) = 0
          · simp only [heq, List.getElem_cons_zero]; omega
          · obtain ⟨d, hd⟩ : ∃ d, i - (k₀ - 1) = d + 1 := ⟨i - k₀, by omega⟩
            simp only [hd, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
    rw [hsplit, List.find?_append]
    have hnone : ((List.range (k₀ - 1)).map (· + 1)).find? pred = none := by
      rw [List.find?_eq_none]
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have hj' := List.mem_range.mp hj
      simp only [pred, decide_eq_true_eq]
      rw [hcond_iff]
      omega
    rw [hnone, Option.none_or, List.find?_cons]
    have htrue : pred k₀ = true := by
      simp only [pred, decide_eq_true_eq, hcond_iff]
      exact le_rfl
    rw [htrue]
  rw [hfind, Option.getD_some]


section ParamPolyTime

attribute [local irreducible] encUnary encNat encBits encBool encPair encList encOption encRat

theorem computableInPolyTime_pow2Log (p₁ q₁ : ℕ) :
    ComputableInPolyTime (fun m : ℕ => pow2Log p₁ q₁ m) encUnary encUnary := by
  unfold pow2Log
  have h1 : ComputableInPolyTime (fun m : ℕ => 2 * p₁ * m / q₁ + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_div'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * p₁))
          ComputableInPolyTime.id')
        (ComputableInPolyTime.const q₁))
      (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.unary_add'
    ((h1.trans ComputableInPolyTime.unary_to_binary).trans ComputableInPolyTime.binary_log_two)
    (ComputableInPolyTime.const 1)

theorem computableInPolyTime_twoPow_pow2Log (p₁ q₁ : ℕ) :
    ComputableInPolyTime (fun m : ℕ => 2 ^ pow2Log p₁ q₁ m) encUnary encUnary := by
  have hbin : ComputableInPolyTime (fun m : ℕ => 2 ^ pow2Log p₁ q₁ m) encUnary encNat :=
    (computableInPolyTime_pow2Log p₁ q₁).trans ComputableInPolyTime.binary_two_pow
  have hbd : ComputableInPolyTime (fun m : ℕ => 2 * (2 * p₁ * m / q₁ + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_div'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * p₁))
            ComputableInPolyTime.id')
          (ComputableInPolyTime.const q₁))
        (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.binary_to_unary_bounded hbin hbd (two_pow_pow2Log_le p₁ q₁)

theorem computableInPolyTime_chooseK (p₁ q₁ : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => chooseK p₁ q₁ p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  let encIn := encPair encUnary encNat
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encNat
  have hNbin : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encNat :=
    hN.trans ComputableInPolyTime.unary_to_binary
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encNat :=
    ComputableInPolyTime.snd encUnary encNat
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ => chooseKBound p₁ q₁ p.1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_div'
        (ComputableInPolyTime.unary_mul' hN (ComputableInPolyTime.const q₁))
        (ComputableInPolyTime.const (p₁ - q₁)))
      (ComputableInPolyTime.const 2)
  have hcands : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (chooseKBound p₁ q₁ p.1)).map (· + 1))
      encIn (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (f := fun (_ : ℕ × ℕ) (j : ℕ) => j + 1)
      (hB.trans ComputableInPolyTime.range)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encIn encUnary)
        (ComputableInPolyTime.const 1))
  have htest : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        decide (2 * (q₁ * q.1.1 - 2 * p₁ * q.1.2) ^ q.2 ≤ (q₁ * (q.1.1 - 2 * q.1.2)) ^ q.2))
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hNQ := (ComputableInPolyTime.fst encIn encUnary).trans hNbin
    have htQ := (ComputableInPolyTime.fst encIn encUnary).trans ht
    have hkQ := ComputableInPolyTime.snd encIn encUnary
    have hlhsBase := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const q₁) hNQ)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (2 * p₁)) htQ)
    have hrhsBase := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const q₁)
      (ComputableInPolyTime.binary_sub' hNQ
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) htQ))
    have hlhs := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.binary_pow' hlhsBase hkQ)
    have hrhs := ComputableInPolyTime.binary_pow' hrhsBase hkQ
    exact ComputableInPolyTime.binary_le' hlhs hrhs
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : ℕ × ℕ) (k : ℕ) =>
      decide (2 * (q₁ * p.1 - 2 * p₁ * p.2) ^ k ≤ (q₁ * (p.1 - 2 * p.2)) ^ k))
    hcands htest
  exact (ComputableInPolyTime.optionGetDWithInput hfind hB).of_enc_eq fun p =>
    congrArg encUnary rfl

theorem computableInPolyTime_redEps :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => redEps p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encRat := by
  let encIn := encPair (encPair encUnary encNat) encUnary
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encNat :=
    ((ComputableInPolyTime.fst (encPair encUnary encNat) encUnary).trans
      (ComputableInPolyTime.fst encUnary encNat)).trans ComputableInPolyTime.unary_to_binary
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary).trans
      (ComputableInPolyTime.snd encUnary encNat)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd (encPair encUnary encNat) encUnary
  have hnum : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((p.1.1 - 2 * p.1.2 : ℕ) : ℚ))
      encIn encRat :=
    (ComputableInPolyTime.binary_sub' hN
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) ht)).trans
      ComputableInPolyTime.rat_natCast
  have hden : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1 : ℚ)) encIn encRat :=
    hN.trans ComputableInPolyTime.rat_natCast
  exact (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.rat_div' hnum hden) hk).of_enc_eq
    fun _ => congrArg encRat rfl


end ParamPolyTime

end Papers.arxiv_2606_19545
