module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.EnumerationAaryCayley
public import Papers.arxiv_2611_12525.CanonicalModels

import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration of Canonically $\mathcal{S}$-Embedded Complete, Incomplete, and Motzkin Trees

This module formalizes Section 2.4.2 and Section 5 (parts 1–3 of Theorem
`\ref{theorem_Sembedded_models}`) of `arXiv:2611.12525v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Theorem `\ref{theorem_Sembedded_models}` Part 1 (`\eqref{EnumComp}`)**:
   - `card_canonCompleteTrees_eq`: exact cardinality when `x k (k + s) = y k` for all `s ∈ S`.
   - `isEmpty_canonCompleteTrees`, `card_canonCompleteTrees_eq_zero`: emptiness otherwise.
2. **Theorem `\ref{theorem_Sembedded_models}` Part 2 (`\eqref{EnumIncomp}`)**:
   - `card_canonIncompleteTrees_eq`: exact cardinality for canonically `S`-embedded incomplete
     trees.
3. **Theorem `\ref{theorem_Sembedded_models}` Part 3 (`\eqref{EnumMotzkin}`)**:
   - `card_canonMotzkinTrees_eq`: exact cardinality when `x k (k - 1) = x k (k + 1)` and
     `x k k + x k (k + 1) ≤ levelVertexCount x k` for all `k`.
   - `isEmpty_canonMotzkinTrees`, `card_canonMotzkinTrees_eq_zero`: emptiness otherwise.
4. **Non-vacuity concrete examples**:
   - `canonCompleteExample_card_eq_one`, `canonIncompleteExample_card_eq_two`, and
     `canonMotzkinExample_card_eq_two`.
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Common Canonical-Model Bridge Helpers -/

private theorem completeBeta_ne_zero (S : Finset Step) : completeBeta S ≠ 0 := by
  rw [completeBeta_def]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private theorem completeBeta_ne_top {S : Finset Step} (hS : 2 ≤ S.card) :
    completeBeta S ≠ ⊤ := by
  rw [completeBeta_def]
  exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))

private theorem completeAlpha_ne_zero {S : Finset Step} (hS : 2 ≤ S.card) :
    completeAlpha S ≠ 0 := by
  rw [completeAlpha_def]
  have hlt : (S.card : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (by omega : 1 < S.card))
  exact (tsub_pos_iff_lt.mpr hlt).ne'

private theorem completeAlpha_ne_top {S : Finset Step} (hS : 2 ≤ S.card) :
    completeAlpha S ≠ ⊤ :=
  ne_top_of_lt (completeAlpha_lt_one (by omega))

private theorem stepCount_profile_triplet (x : ℤ → ℤ → ℕ) (k : ℤ) (s : Step) :
    stepCount s (x k (k - 1), x k k, x k (k + 1)) = x k (k + (s : ℤ)) := by
  rcases s with ⟨v, hv⟩
  rcases (show v = -1 ∨ v = 0 ∨ v = 1 from hv) with h | h | h
  · have hs : (⟨v, hv⟩ : Step) = stepNegOne :=
      Subtype.ext (by simp [stepNegOne_val, h])
    rw [hs, stepCount_negOne, stepNegOne_val]; ring_nf
  · have hs : (⟨v, hv⟩ : Step) = stepZero :=
      Subtype.ext (by simp [stepZero_val, h])
    rw [hs, stepCount_zero, stepZero_val, add_zero]
  · have hs : (⟨v, hv⟩ : Step) = stepPosOne :=
      Subtype.ext (by simp [stepPosOne_val, h])
    rw [hs, stepCount_posOne, stepPosOne_val]

private theorem sum_step_profile_eq_outEdgeCount {S : Finset Step} {x : ℤ → ℤ → ℕ}
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0) (k : ℤ) :
    ∑ s ∈ S, x k (k + (s : ℤ)) = levelOutEdgeCount x k := by
  classical
  have h1 : x k (k - 1) = if stepNegOne ∈ S then x k (k + (stepNegOne : ℤ)) else 0 := by
    rw [stepNegOne_val, show k + (-1 : ℤ) = k - 1 by ring]
    by_cases hm : stepNegOne ∈ S
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact hxS k (k - 1) fun s hs heq ↦
        hm ((Subtype.ext (by rw [stepNegOne_val]; omega) : s = stepNegOne) ▸ hs)
  have h2 : x k k = if stepZero ∈ S then x k (k + (stepZero : ℤ)) else 0 := by
    rw [stepZero_val, add_zero]
    by_cases hm : stepZero ∈ S
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact hxS k k fun s hs heq ↦
        hm ((Subtype.ext (by rw [stepZero_val]; omega) : s = stepZero) ▸ hs)
  have h3 : x k (k + 1) = if stepPosOne ∈ S then x k (k + (stepPosOne : ℤ)) else 0 := by
    rw [stepPosOne_val]
    by_cases hm : stepPosOne ∈ S
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact hxS k (k + 1) fun s hs heq ↦
        hm ((Subtype.ext (by rw [stepPosOne_val]; omega) : s = stepPosOne) ▸ hs)
  have huniv : (Finset.univ : Finset Step) = {stepNegOne, stepZero, stepPosOne} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (show v = -1 ∨ v = 0 ∨ v = 1 from hv) with h | h | h
    · exact Or.inl (Subtype.ext (by simp [stepNegOne_val, h]))
    · exact Or.inr (Or.inl (Subtype.ext (by simp [stepZero_val, h])))
    · exact Or.inr (Or.inr (Subtype.ext (by simp [stepPosOne_val, h])))
  have hne1 : stepNegOne ∉ ({stepZero, stepPosOne} : Finset Step) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Subtype.val h; rw [stepNegOne_val, stepZero_val] at this; omega
    · have := congrArg Subtype.val h; rw [stepNegOne_val, stepPosOne_val] at this; omega
  have hne2 : stepZero ∉ ({stepPosOne} : Finset Step) := by
    simp only [Finset.mem_singleton]
    intro h
    have := congrArg Subtype.val h; rw [stepZero_val, stepPosOne_val] at this; omega
  have hsum_univ :
      (∑ s : Step, if s ∈ S then x k (k + (s : ℤ)) else 0) = levelOutEdgeCount x k := by
    rw [huniv, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
      levelOutEdgeCount_def, h1, h2, h3, add_assoc]
  simpa [Finset.sum_ite_mem, Finset.univ_inter] using hsum_univ

private theorem profile_off_active_zero (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i) :
    0 ≤ maxActiveLevel x ∧ minActiveLevel x ≤ 0 ∧
      (∀ k : ℤ, maxActiveLevel x < k → ∀ j : ℤ, x k j = 0) ∧
      (∀ k : ℤ, k < minActiveLevel x → ∀ j : ℤ, x k j = 0) := by
  have hfin_pos : {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k}.Finite := by
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
      (hfin.image (fun p : ℤ × ℤ ↦ p.2))) fun k hk ↦ ?_
    rcases hk with ⟨_, hlt⟩
    rw [levelVertexCount_def] at hlt
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      simp only [hk0, ↓reduceIte, zero_add] at hlt
      rcases (by omega : 0 < x (k - 1) k ∨ 0 < x k k ∨ 0 < x (k + 1) k) with h | h | h
      · exact ⟨(k - 1, k), h.ne', rfl⟩
      · exact ⟨(k, k), h.ne', rfl⟩
      · exact ⟨(k + 1, k), h.ne', rfl⟩
  have hfin_neg : {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k}.Finite := by
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
      (hfin.image (fun p : ℤ × ℤ ↦ p.2))) fun k hk ↦ ?_
    rcases hk with ⟨_, hlt⟩
    rw [levelVertexCount_def] at hlt
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      simp only [hk0, ↓reduceIte, zero_add] at hlt
      rcases (by omega : 0 < x (k - 1) k ∨ 0 < x k k ∨ 0 < x (k + 1) k) with h | h | h
      · exact ⟨(k - 1, k), h.ne', rfl⟩
      · exact ⟨(k, k), h.ne', rfl⟩
      · exact ⟨(k + 1, k), h.ne', rfl⟩
  have h0_pos : (0 : ℤ) ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} :=
    ⟨le_rfl, by rw [levelVertexCount_def]; simp⟩
  have h0_neg : (0 : ℤ) ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} :=
    ⟨le_rfl, by rw [levelVertexCount_def]; simp⟩
  have hbdd_above : BddAbove {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} := hfin_pos.bddAbove
  have hbdd_below : BddBelow {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} := hfin_neg.bddBelow
  have hmax_mem : maxActiveLevel x ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} := by
    rw [maxActiveLevel_def]; exact Int.csSup_mem ⟨0, h0_pos⟩ hbdd_above
  have hmin_mem : minActiveLevel x ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} := by
    rw [minActiveLevel_def]; exact Int.csInf_mem ⟨0, h0_neg⟩ hbdd_below
  refine ⟨hmax_mem.1, hmin_mem.1, ?_, ?_⟩
  · intro k hk j
    by_contra hne
    have hpos : 0 < levelVertexCount x k := hpos_src k j (Nat.pos_of_ne_zero hne)
    have hmem : k ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} :=
      ⟨by linarith [hmax_mem.1], hpos⟩
    have hle : k ≤ maxActiveLevel x := by
      rw [maxActiveLevel_def]; exact le_csSup hbdd_above hmem
    omega
  · intro k hk j
    by_contra hne
    have hpos : 0 < levelVertexCount x k := hpos_src k j (Nat.pos_of_ne_zero hne)
    have hmem : k ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} :=
      ⟨by linarith [hmin_mem.1], hpos⟩
    have hle : minActiveLevel x ≤ k := by
      rw [minActiveLevel_def]; exact csInf_le hbdd_below hmem
    omega

private theorem tsum_profile_ite_eq_card_mul (x : ℤ → ℤ → ℕ)
    (P : OrderedTree ℤ → Prop) [DecidablePred P]
    (f : WellLabelledTree 0 → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
      f t.1 = if P t.1.1 then c else 0) :
    (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1}, f t.1) =
      (Nat.card {t : WellLabelledTree 0 // P t.1 ∧ HasEdgeProfile x t.1} : ℝ≥0∞) * c := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  have hfin_prof : Finite {t : WellLabelledTree 0 // HasEdgeProfile x t.1} := by
    let _ : Finite {t : WellLabelledTree 0 // numVertices t.1 = N + 1} :=
      finite_wellLabelledTree_numVertices 0 (N + 1)
    exact Finite.of_injective
      (fun t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1} ↦
        (⟨t.1, numVertices_eq_of_hasEdgeProfile t.2⟩ :
          {t : WellLabelledTree 0 // numVertices t.1 = N + 1}))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext
          (congrArg (fun z : {t : WellLabelledTree 0 // numVertices t.1 = N + 1} ↦ z.1) h)
  let _ : Fintype {t : WellLabelledTree 0 // HasEdgeProfile x t.1} := Fintype.ofFinite _
  let e : {t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1} // P t.1.1} ≃
      {t : WellLabelledTree 0 // P t.1 ∧ HasEdgeProfile x t.1} :=
    { toFun := fun ⟨⟨t, hprof⟩, hp⟩ ↦ ⟨t, hp, hprof⟩
      invFun := fun ⟨t, hp, hprof⟩ ↦ ⟨⟨t, hprof⟩, hp⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hcard :
      (Finset.univ.filter fun t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1} ↦
          P t.1.1).card =
        Nat.card {t : WellLabelledTree 0 // P t.1 ∧ HasEdgeProfile x t.1} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  have hsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1}, f t.1) =
        ∑ t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1}, if P t.1.1 then c else 0 := by
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun t _ ↦ hf t
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]

private theorem bgwLaw_profile_eq_vertical_prob_tsum
    (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k) :
    (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
        (bgwLaw ξ η hξ₁ hξm 0) t.1) =
      (∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF ξ η) (levelVertexCount x k)
              (x k (k - 1), x k k, x k (k + 1))) *
        (∏ k ∈ Finset.Icc (1 : ℤ) (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1 : ℤ), (x (k + 1) k : ℝ≥0∞)) := by
  rw [← bgwLaw_profile_prob_eq_tsum ξ η hξ₁ hξm x]
  have hset :
      ({t : WellLabelledTree 0 | HasEdgeProfile x t.1} : Set (WellLabelledTree 0)) =
        {t : WellLabelledTree 0 |
          ∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t.1 = x i j} := by
    ext t; exact hasEdgeProfile_iff_delta x hxΔ t
  rw [hset]
  exact bgwLaw_vertical_profile_prob ξ η hξ₁ hξm x hfin hxΔ
    (fun i j _ h ↦ hpos_src i j h) hcont

/-! ### 2. Theorem `\ref{theorem_Sembedded_models}` Part 1: Complete Trees -/

/-- **Theorem `\ref{theorem_Sembedded_models}` Part 1a (`\eqref{EnumComp}`)**: exact cardinality
of canonically `S`-embedded complete trees with `x k (k + s) = y k` for `k : ℤ`, `s ∈ S`. -/
theorem card_canonCompleteTrees_eq (S : Finset Step) (hS : 2 ≤ S.card)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (y : ℤ → ℕ) (hy : ∀ k : ℤ, ∀ s ∈ S, x k (k + (s : ℤ)) = y k) :
    (Nat.card (CanonCompleteTrees S x) : ℝ) =
      (∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ)) *
        ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
          (((levelVertexCount x k).choose (y k) : ℝ) / (levelVertexCount x k : ℝ)) := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0 := hxΔ_of_hxS hxS
  have hsum_k : N = ∑ k ∈ I, levelOutEdgeCount x k :=
    tsum_profile_eq_sum_outEdgeCount x hfin hxΔ hpos_src
  have hsum_n : N + 1 = ∑ k ∈ I, levelVertexCount x k :=
    tsum_profile_add_one_eq_sum_vertexCount x hfin hxΔ hpos_src
  have hk_eq_sy : ∀ k : ℤ, levelOutEdgeCount x k = S.card * y k := fun k ↦ by
    rw [← sum_step_profile_eq_outEdgeCount hxS k]
    calc ∑ s ∈ S, x k (k + (s : ℤ)) = ∑ _s ∈ S, y k :=
          Finset.sum_congr rfl fun s hs ↦ hy k s hs
      _ = S.card * y k := by simp [smul_eq_mul]
  have hN_eq : N = S.card * ∑ k ∈ I, y k := by
    rw [hsum_k]
    simp_rw [hk_eq_sy, ← Finset.mul_sum]
  have hdiv_eq : N / S.card = ∑ k ∈ I, y k := by
    rw [hN_eq, Nat.mul_div_right _ (by omega)]
  let C : ℝ≥0∞ := completeBeta S ^ (N / S.card) * completeAlpha S ^ (N + 1 - N / S.card)
  have hC_ne0 : C ≠ 0 := mul_ne_zero (pow_ne_zero _ (completeBeta_ne_zero S))
    (pow_ne_zero _ (completeAlpha_ne_zero hS))
  have hC_neTop : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (completeBeta_ne_top hS))
    (ENNReal.pow_ne_top (completeAlpha_ne_top hS))
  have hlhs_tsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw (completeXi S hS) (completeEta S hS)
            (completeXi_one_lt_one S hS) (completeXi_mean_eq_one S hS).le 0) t.1) =
        (Nat.card (CanonCompleteTrees S x) : ℝ≥0∞) * C := by
    exact tsum_profile_ite_eq_card_mul x (IsCanonComplete S)
      (bgwLaw (completeXi S hS) (completeEta S hS)
        (completeXi_one_lt_one S hS) (completeXi_mean_eq_one S hS).le 0)
      C fun ⟨t, hprof⟩ ↦ bgwLaw_complete_eq S hS x t hprof
  have hrhs_vert := bgwLaw_profile_eq_vertical_prob_tsum (completeXi S hS) (completeEta S hS)
    (completeXi_one_lt_one S hS) (completeXi_mean_eq_one S hS).le x hfin hxΔ hpos_src hcont
  rw [hlhs_tsum] at hrhs_vert
  have hstep_y : ∀ k : ℤ, ∀ s ∈ S,
      stepCount s (x k (k - 1), x k k, x k (k + 1)) = y k := fun k s hs ↦ by
    rw [stepCount_profile_triplet, hy k s hs]
  have hstep_cond := fun k ↦ step_cond_of_hxS hxS k
  have hfactor : ∀ k ∈ I,
      (1 / (levelVertexCount x k : ℝ≥0∞)) *
          pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS))
            (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1)) =
        (completeBeta S ^ y k * completeAlpha S ^ (levelVertexCount x k - y k)) *
          (((levelVertexCount x k).choose (y k) : ℝ≥0∞) /
            (levelVertexCount x k : ℝ≥0∞)) := by
    intro k _
    have hsc := hstep_cond k
    rw [pmfConvPower_etaStar_complete_of_eq hS hsc.1 hsc.2.1 hsc.2.2 (hstep_y k)]
    simp only [one_div, ENNReal.div_eq_inv_mul]
    ring
  by_cases hle : ∀ k ∈ I, y k ≤ levelVertexCount x k
  · have hsum_diff : ∑ k ∈ I, (levelVertexCount x k - y k) = N + 1 - N / S.card := by
      have hadd : (∑ k ∈ I, (levelVertexCount x k - y k)) + ∑ k ∈ I, y k =
          ∑ k ∈ I, levelVertexCount x k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ tsub_add_cancel_of_le (hle k hk)
      rw [hdiv_eq]
      omega
    have hprod_eq :
        (∏ k ∈ I,
            (1 / (levelVertexCount x k : ℝ≥0∞)) *
              pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS))
                (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) =
          C * ∏ k ∈ I,
            (((levelVertexCount x k).choose (y k) : ℝ≥0∞) /
              (levelVertexCount x k : ℝ≥0∞)) := by
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        ← hdiv_eq, hsum_diff]
    rw [hprod_eq] at hrhs_vert
    have hmulC :
        (Nat.card (CanonCompleteTrees S x) : ℝ≥0∞) * C =
          ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
            (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) *
            ∏ k ∈ I, (((levelVertexCount x k).choose (y k) : ℝ≥0∞) /
              (levelVertexCount x k : ℝ≥0∞))) * C := by
      rw [hrhs_vert]; ring
    have henn :
        (Nat.card (CanonCompleteTrees S x) : ℝ≥0∞) =
          (∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
            (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) *
            ∏ k ∈ I, (((levelVertexCount x k).choose (y k) : ℝ≥0∞) /
              (levelVertexCount x k : ℝ≥0∞)) :=
      (ENNReal.mul_left_inj hC_ne0 hC_neTop).mp hmulC
    have hreal := congrArg ENNReal.toReal henn
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_prod, I] using hreal
  · push Not at hle
    obtain ⟨k₀, hk₀_mem, hk₀_lt⟩ := hle
    have hch0 : (levelVertexCount x k₀).choose (y k₀) = 0 :=
      Nat.choose_eq_zero_of_lt hk₀_lt
    have hprod_lhs0 :
        (∏ k ∈ I,
            (1 / (levelVertexCount x k : ℝ≥0∞)) *
              pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS))
                (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) = 0 :=
      Finset.prod_eq_zero hk₀_mem (by rw [hfactor k₀ hk₀_mem, hch0]; simp)
    rw [hprod_lhs0, zero_mul, zero_mul] at hrhs_vert
    have hnat0 : Nat.card (CanonCompleteTrees S x) = 0 := by
      rcases mul_eq_zero.mp hrhs_vert with h | h
      · exact Nat.cast_injective (R := ℝ≥0∞) (by simpa using h)
      · exact absurd h hC_ne0
    have hprod_rhs0 :
        (∏ k ∈ I, (((levelVertexCount x k).choose (y k) : ℝ) /
          (levelVertexCount x k : ℝ))) = 0 :=
      Finset.prod_eq_zero hk₀_mem (by simp [hch0])
    dsimp only [I] at hprod_rhs0
    rw [hnat0, hprod_rhs0, mul_zero]; simp

/-- **Theorem `\ref{theorem_Sembedded_models}` Part 1b**: `CanonCompleteTrees S x` is empty
if there is no `y : ℤ → ℕ` such that `x k (k + s) = y k` for all `k : ℤ` and `s ∈ S`. -/
theorem isEmpty_canonCompleteTrees (S : Finset Step) (hS : 2 ≤ S.card)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hnot : ¬∃ y : ℤ → ℕ, ∀ k : ℤ, ∀ s ∈ S, x k (k + (s : ℤ)) = y k) :
    IsEmpty (CanonCompleteTrees S x) := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0 := hxΔ_of_hxS hxS
  have hoff := profile_off_active_zero x hfin hpos_src
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨t₀⟩ := hne
  let C : ℝ≥0∞ := completeBeta S ^ (N / S.card) * completeAlpha S ^ (N + 1 - N / S.card)
  have hC_ne0 : C ≠ 0 := mul_ne_zero (pow_ne_zero _ (completeBeta_ne_zero S))
    (pow_ne_zero _ (completeAlpha_ne_zero hS))
  have hlhs_tsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw (completeXi S hS) (completeEta S hS)
            (completeXi_one_lt_one S hS) (completeXi_mean_eq_one S hS).le 0) t.1) =
        (Nat.card (CanonCompleteTrees S x) : ℝ≥0∞) * C :=
    tsum_profile_ite_eq_card_mul x (IsCanonComplete S)
      (bgwLaw (completeXi S hS) (completeEta S hS)
        (completeXi_one_lt_one S hS) (completeXi_mean_eq_one S hS).le 0)
      C fun ⟨t, hprof⟩ ↦ bgwLaw_complete_eq S hS x t hprof
  have hrhs_vert := bgwLaw_profile_eq_vertical_prob_tsum (completeXi S hS) (completeEta S hS)
    (completeXi_one_lt_one S hS) (completeXi_mean_eq_one S hS).le x hfin hxΔ hpos_src hcont
  rw [hlhs_tsum] at hrhs_vert
  have hcard_pos : 0 < Nat.card (CanonCompleteTrees S x) := @Nat.card_pos _ ⟨t₀⟩ _
  have hprod_ne0 :
      (∏ k ∈ I,
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS))
              (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hrhs_vert
    rcases mul_eq_zero.mp hrhs_vert with hcard0 | hC0
    · have : Nat.card (CanonCompleteTrees S x) = 0 :=
        Nat.cast_injective (R := ℝ≥0∞) (by simpa using hcard0)
      omega
    · exact hC_ne0 hC0
  have hpmf_ne0 : ∀ k ∈ I,
      pmfConvPower (etaStarPMF (completeXi S hS) (completeEta S hS))
        (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1)) ≠ 0 := by
    intro k hk h0
    apply hprod_ne0
    exact Finset.prod_eq_zero hk (by simp [h0])
  let s₀ := canonStepSeq S ⟨0, by omega⟩
  let y : ℤ → ℕ := fun k ↦ if k ∈ I then x k (k + (s₀ : ℤ)) else 0
  apply hnot
  refine ⟨y, fun k s hs ↦ ?_⟩
  by_cases hk : k ∈ I
  · have hnz := hpmf_ne0 k hk
    rw [pmfConvPower_etaStar_complete] at hnz
    have hcond : ∀ s' ∈ S, stepCount s' (x k (k - 1), x k k, x k (k + 1)) =
        stepCount s₀ (x k (k - 1), x k k, x k (k + 1)) := by
      by_contra hbad
      apply hnz
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hbad
    have heq := hcond s hs
    simp only [stepCount_profile_triplet] at heq
    simpa [y, hk] using heq
  · simp only [y, hk, ↓reduceIte]
    have hlt_or_gt : k < minActiveLevel x ∨ maxActiveLevel x < k := by
      simp only [I, Finset.mem_Icc, not_and, not_le] at hk
      by_cases h1 : minActiveLevel x ≤ k
      · exact Or.inr (hk h1)
      · exact Or.inl (lt_of_not_ge h1)
    rcases hlt_or_gt with hlt | hgt
    · exact hoff.2.2.2 k hlt (k + (s : ℤ))
    · exact hoff.2.2.1 k hgt (k + (s : ℤ))

/-- Corollary of `isEmpty_canonCompleteTrees`: `Nat.card` is `0`. -/
theorem card_canonCompleteTrees_eq_zero (S : Finset Step) (hS : 2 ≤ S.card)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hnot : ¬∃ y : ℤ → ℕ, ∀ k : ℤ, ∀ s ∈ S, x k (k + (s : ℤ)) = y k) :
    Nat.card (CanonCompleteTrees S x) = 0 := by
  have hEmpty : IsEmpty (CanonCompleteTrees S x) :=
    isEmpty_canonCompleteTrees S hS x hfin hxS hpos_src hcont hnot
  exact @Nat.card_of_isEmpty _ hEmpty

/-! ### 3. Theorem `\ref{theorem_Sembedded_models}` Part 2: Incomplete Trees -/

/-- **Theorem `\ref{theorem_Sembedded_models}` Part 2 (`\eqref{EnumIncomp}`)**: exact cardinality
of canonically `S`-embedded incomplete trees with vertical edge profile `x`. -/
theorem card_canonIncompleteTrees_eq (S : Finset Step) (hS : 2 ≤ S.card)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k) :
    (Nat.card (CanonIncompleteTrees S x) : ℝ) =
      (∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ)) *
        ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
          ((1 : ℝ) / (levelVertexCount x k : ℝ)) *
            ∏ s ∈ S, ((levelVertexCount x k).choose (x k (k + (s : ℤ))) : ℝ) := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0 := hxΔ_of_hxS hxS
  have hsum_k : N = ∑ k ∈ I, levelOutEdgeCount x k :=
    tsum_profile_eq_sum_outEdgeCount x hfin hxΔ hpos_src
  have hsum_n : N + 1 = ∑ k ∈ I, levelVertexCount x k :=
    tsum_profile_add_one_eq_sum_vertexCount x hfin hxΔ hpos_src
  have hsum_step : N = ∑ k ∈ I, ∑ s ∈ S, x k (k + (s : ℤ)) := by
    rw [hsum_k]
    exact Finset.sum_congr rfl fun k _ ↦ (sum_step_profile_eq_outEdgeCount hxS k).symm
  let C : ℝ≥0∞ := completeAlpha S ^ ((N + 1) * S.card - N) * completeBeta S ^ N
  have hC_ne0 : C ≠ 0 := mul_ne_zero (pow_ne_zero _ (completeAlpha_ne_zero hS))
    (pow_ne_zero _ (completeBeta_ne_zero S))
  have hC_neTop : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (completeAlpha_ne_top hS))
    (ENNReal.pow_ne_top (completeBeta_ne_top hS))
  have hlhs_tsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw (incompleteXi S hS) (incompleteEta S hS)
            (incompleteXi_one_lt_one S hS) (incompleteXi_mean_eq_one S hS).le 0) t.1) =
        (Nat.card (CanonIncompleteTrees S x) : ℝ≥0∞) * C :=
    tsum_profile_ite_eq_card_mul x (IsCanonIncomplete S)
      (bgwLaw (incompleteXi S hS) (incompleteEta S hS)
        (incompleteXi_one_lt_one S hS) (incompleteXi_mean_eq_one S hS).le 0)
      C fun ⟨t, hprof⟩ ↦ bgwLaw_incomplete_eq S hS x t hprof
  have hrhs_vert := bgwLaw_profile_eq_vertical_prob_tsum (incompleteXi S hS) (incompleteEta S hS)
    (incompleteXi_one_lt_one S hS) (incompleteXi_mean_eq_one S hS).le x hfin hxΔ hpos_src hcont
  rw [hlhs_tsum] at hrhs_vert
  have hstep_cond := fun k ↦ step_cond_of_hxS hxS k
  have hfactor : ∀ k ∈ I,
      (1 / (levelVertexCount x k : ℝ≥0∞)) *
          pmfConvPower (etaStarPMF (incompleteXi S hS) (incompleteEta S hS))
            (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1)) =
        ((∏ s ∈ S, completeAlpha S ^ (levelVertexCount x k - x k (k + (s : ℤ)))) *
            ∏ s ∈ S, completeBeta S ^ x k (k + (s : ℤ))) *
          ((1 / (levelVertexCount x k : ℝ≥0∞)) *
            ∏ s ∈ S, ((levelVertexCount x k).choose (x k (k + (s : ℤ))) : ℝ≥0∞)) := by
    intro k _
    have hsc := hstep_cond k
    rw [pmfConvPower_etaStar_incomplete, ite_eq_left_iff.mpr fun hn ↦ absurd hsc hn]
    have hprod_s :
        (∏ s ∈ S, completeAlpha S ^ (levelVertexCount x k -
              stepCount s (x k (k - 1), x k k, x k (k + 1))) *
            completeBeta S ^ stepCount s (x k (k - 1), x k k, x k (k + 1)) *
            ((levelVertexCount x k).choose
              (stepCount s (x k (k - 1), x k k, x k (k + 1))) : ℝ≥0∞)) =
          ((∏ s ∈ S, completeAlpha S ^ (levelVertexCount x k - x k (k + (s : ℤ)))) *
              ∏ s ∈ S, completeBeta S ^ x k (k + (s : ℤ))) *
            ∏ s ∈ S, ((levelVertexCount x k).choose (x k (k + (s : ℤ))) : ℝ≥0∞) := by
      simp_rw [stepCount_profile_triplet]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hprod_s]; ring
  by_cases hle : ∀ k ∈ I, ∀ s ∈ S, x k (k + (s : ℤ)) ≤ levelVertexCount x k
  · have hsum_diff :
        ∑ k ∈ I, ∑ s ∈ S, (levelVertexCount x k - x k (k + (s : ℤ))) =
          (N + 1) * S.card - N := by
      have hadd :
          (∑ k ∈ I, ∑ s ∈ S, (levelVertexCount x k - x k (k + (s : ℤ)))) +
              ∑ k ∈ I, ∑ s ∈ S, x k (k + (s : ℤ)) =
            ∑ k ∈ I, S.card * levelVertexCount x k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_add_distrib]
        calc ∑ s ∈ S, (levelVertexCount x k - x k (k + (s : ℤ)) + x k (k + (s : ℤ)))
            = ∑ _s ∈ S, levelVertexCount x k :=
              Finset.sum_congr rfl fun s hs ↦ tsub_add_cancel_of_le (hle k hk s hs)
          _ = S.card * levelVertexCount x k := by simp [smul_eq_mul]
      rw [← hsum_step, ← Finset.mul_sum, ← hsum_n, Nat.mul_comm S.card (N + 1)] at hadd
      exact eq_tsub_of_add_eq hadd
    have hprod_eq :
        (∏ k ∈ I,
            (1 / (levelVertexCount x k : ℝ≥0∞)) *
              pmfConvPower (etaStarPMF (incompleteXi S hS) (incompleteEta S hS))
                (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) =
          C * ∏ k ∈ I,
            ((1 / (levelVertexCount x k : ℝ≥0∞)) *
              ∏ s ∈ S,
                ((levelVertexCount x k).choose (x k (k + (s : ℤ))) : ℝ≥0∞)) := by
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_mul_distrib]
      simp_rw [Finset.prod_pow_eq_pow_sum]
      rw [hsum_diff, ← hsum_step]
    rw [hprod_eq] at hrhs_vert
    have hmulC :
        (Nat.card (CanonIncompleteTrees S x) : ℝ≥0∞) * C =
          ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
            (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) *
            ∏ k ∈ I, ((1 / (levelVertexCount x k : ℝ≥0∞)) *
              ∏ s ∈ S,
                ((levelVertexCount x k).choose (x k (k + (s : ℤ))) : ℝ≥0∞))) * C := by
      rw [hrhs_vert]; ring
    have henn :
        (Nat.card (CanonIncompleteTrees S x) : ℝ≥0∞) =
          (∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
            (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) *
            ∏ k ∈ I, ((1 / (levelVertexCount x k : ℝ≥0∞)) *
              ∏ s ∈ S, ((levelVertexCount x k).choose (x k (k + (s : ℤ))) : ℝ≥0∞)) :=
      (ENNReal.mul_left_inj hC_ne0 hC_neTop).mp hmulC
    have hreal := congrArg ENNReal.toReal henn
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_prod, ENNReal.toReal_one, I] using hreal
  · push Not at hle
    obtain ⟨k₀, hk₀_mem, s₀, hs₀_mem, hk₀_lt⟩ := hle
    have hch0 : (levelVertexCount x k₀).choose (x k₀ (k₀ + (s₀ : ℤ))) = 0 :=
      Nat.choose_eq_zero_of_lt hk₀_lt
    have hprod_s0_enn :
        (∏ s ∈ S,
          ((levelVertexCount x k₀).choose (x k₀ (k₀ + (s : ℤ))) : ℝ≥0∞)) = 0 :=
      Finset.prod_eq_zero hs₀_mem (by simp [hch0])
    have hprod_lhs0 :
        (∏ k ∈ I,
            (1 / (levelVertexCount x k : ℝ≥0∞)) *
              pmfConvPower (etaStarPMF (incompleteXi S hS) (incompleteEta S hS))
                (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) = 0 :=
      Finset.prod_eq_zero hk₀_mem (by rw [hfactor k₀ hk₀_mem, hprod_s0_enn]; simp)
    rw [hprod_lhs0, zero_mul, zero_mul] at hrhs_vert
    have hnat0 : Nat.card (CanonIncompleteTrees S x) = 0 := by
      rcases mul_eq_zero.mp hrhs_vert with h | h
      · exact Nat.cast_injective (R := ℝ≥0∞) (by simpa using h)
      · exact absurd h hC_ne0
    have hprod_s0_r :
        (∏ s ∈ S, ((levelVertexCount x k₀).choose (x k₀ (k₀ + (s : ℤ))) : ℝ)) = 0 :=
      Finset.prod_eq_zero hs₀_mem (by simp [hch0])
    have hprod_rhs0 :
        (∏ k ∈ I, ((1 : ℝ) / (levelVertexCount x k : ℝ)) *
          ∏ s ∈ S, ((levelVertexCount x k).choose (x k (k + (s : ℤ))) : ℝ)) = 0 :=
      Finset.prod_eq_zero hk₀_mem (by simp [hprod_s0_r])
    dsimp only [I] at hprod_rhs0
    rw [hnat0, hprod_rhs0, mul_zero]; simp

/-! ### 4. Theorem `\ref{theorem_Sembedded_models}` Part 3: Motzkin Trees -/

/-- **Theorem `\ref{theorem_Sembedded_models}` Part 3a (`\eqref{EnumMotzkin}`)**:
exact cardinality of canonically embedded Motzkin trees when `x k (k - 1) = x k (k + 1)` and
`x k k + x k (k + 1) ≤ levelVertexCount x k` for all `k : ℤ`. -/
theorem card_canonMotzkinTrees_eq (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hbal : ∀ k : ℤ,
      x k (k - 1) = x k (k + 1) ∧ x k k + x k (k + 1) ≤ levelVertexCount x k) :
    (Nat.card (CanonMotzkinTrees x) : ℝ) =
      (∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ)) *
        ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
          (((levelVertexCount x k - 1).factorial : ℝ) /
            (((x k (k + 1)).factorial * (x k k).factorial *
              (levelVertexCount x k - x k k - x k (k - 1)).factorial : ℕ) : ℝ)) := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have hsum_n : N + 1 = ∑ k ∈ I, levelVertexCount x k :=
    tsum_profile_add_one_eq_sum_vertexCount x hfin hxΔ hpos_src
  let C : ℝ≥0∞ := (3 : ℝ≥0∞)⁻¹ ^ (N + 1)
  have hC_ne0 : C ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hC_neTop : C ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hlhs_tsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw motzkinXi motzkinEta
            motzkinXi_one_lt_one motzkinXi_mean_eq_one.le 0) t.1) =
        (Nat.card (CanonMotzkinTrees x) : ℝ≥0∞) * C :=
    tsum_profile_ite_eq_card_mul x IsCanonMotzkin
      (bgwLaw motzkinXi motzkinEta motzkinXi_one_lt_one motzkinXi_mean_eq_one.le 0)
      C fun ⟨t, hprof⟩ ↦ bgwLaw_motzkin_eq x t hprof
  have hrhs_vert := bgwLaw_profile_eq_vertical_prob_tsum motzkinXi motzkinEta
    motzkinXi_one_lt_one motzkinXi_mean_eq_one.le x hfin hxΔ hpos_src hcont
  rw [hlhs_tsum] at hrhs_vert
  have hfactor : ∀ k ∈ I,
      (1 / (levelVertexCount x k : ℝ≥0∞)) *
          pmfConvPower (etaStarPMF motzkinXi motzkinEta)
            (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1)) =
        (3 : ℝ≥0∞)⁻¹ ^ levelVertexCount x k *
          (((levelVertexCount x k - 1).factorial : ℝ≥0∞) /
            (((x k (k + 1)).factorial * (x k k).factorial *
              (levelVertexCount x k - x k k - x k (k - 1)).factorial : ℕ) : ℝ≥0∞)) := by
    intro k hk
    have hnk_pos : 0 < levelVertexCount x k :=
      hcont k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    have hbk := hbal k
    rw [pmfConvPower_etaStar_motzkin, ite_eq_left_iff.mpr fun hn ↦ absurd hbk hn]
    have hfact_n : ((levelVertexCount x k).factorial : ℝ≥0∞) =
        (levelVertexCount x k : ℝ≥0∞) *
          ((levelVertexCount x k - 1).factorial : ℝ≥0∞) := by
      have hnat : (levelVertexCount x k).factorial =
          levelVertexCount x k * (levelVertexCount x k - 1).factorial := by
        cases hval : levelVertexCount x k with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      exact_mod_cast hnat
    have hn_ne0 : (levelVertexCount x k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hnk_pos.ne'
    have hn_neTop : (levelVertexCount x k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hinv_cancel :
        (levelVertexCount x k : ℝ≥0∞)⁻¹ * (levelVertexCount x k : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel hn_ne0 hn_neTop
    rw [hfact_n, hbk.1, one_div]
    simp only [ENNReal.div_eq_inv_mul, Nat.cast_mul]
    calc (levelVertexCount x k : ℝ≥0∞)⁻¹ *
            ((3 : ℝ≥0∞)⁻¹ ^ levelVertexCount x k *
              ((((x k (k + 1)).factorial : ℝ≥0∞) * ((x k k).factorial : ℝ≥0∞) *
                  ((levelVertexCount x k - x k k - x k (k + 1)).factorial : ℝ≥0∞))⁻¹ *
                ((levelVertexCount x k : ℝ≥0∞) *
                  ((levelVertexCount x k - 1).factorial : ℝ≥0∞))))
        = (3 : ℝ≥0∞)⁻¹ ^ levelVertexCount x k *
            ((((x k (k + 1)).factorial : ℝ≥0∞) * ((x k k).factorial : ℝ≥0∞) *
                ((levelVertexCount x k - x k k - x k (k + 1)).factorial : ℝ≥0∞))⁻¹ *
              ((levelVertexCount x k - 1).factorial : ℝ≥0∞)) *
            ((levelVertexCount x k : ℝ≥0∞)⁻¹ *
              (levelVertexCount x k : ℝ≥0∞)) := by ring
      _ = _ := by rw [hinv_cancel, mul_one]
  have hprod_eq :
      (∏ k ∈ I,
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF motzkinXi motzkinEta)
              (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) =
        C * ∏ k ∈ I,
          (((levelVertexCount x k - 1).factorial : ℝ≥0∞) /
            (((x k (k + 1)).factorial * (x k k).factorial *
              (levelVertexCount x k - x k k - x k (k - 1)).factorial : ℕ) : ℝ≥0∞)) := by
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← hsum_n]
  rw [hprod_eq] at hrhs_vert
  have hmulC :
      (Nat.card (CanonMotzkinTrees x) : ℝ≥0∞) * C =
        ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
          (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) *
          ∏ k ∈ I, (((levelVertexCount x k - 1).factorial : ℝ≥0∞) /
            (((x k (k + 1)).factorial * (x k k).factorial *
              (levelVertexCount x k - x k k -
                x k (k - 1)).factorial : ℕ) : ℝ≥0∞))) * C := by
    rw [hrhs_vert]; ring
  have henn :
      (Nat.card (CanonMotzkinTrees x) : ℝ≥0∞) =
        (∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
          (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) *
          ∏ k ∈ I, (((levelVertexCount x k - 1).factorial : ℝ≥0∞) /
            (((x k (k + 1)).factorial * (x k k).factorial *
              (levelVertexCount x k - x k k - x k (k - 1)).factorial : ℕ) : ℝ≥0∞)) :=
    (ENNReal.mul_left_inj hC_ne0 hC_neTop).mp hmulC
  have hreal := congrArg ENNReal.toReal henn
  simpa only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_prod, I] using hreal

/-- **Theorem `\ref{theorem_Sembedded_models}` Part 3b**: `CanonMotzkinTrees x` is empty
whenever `x k (k - 1) = x k (k + 1) ∧ x k k + x k (k + 1) ≤ levelVertexCount x k` fails for
some `k : ℤ`. -/
theorem isEmpty_canonMotzkinTrees (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hnot : ¬∀ k : ℤ,
      x k (k - 1) = x k (k + 1) ∧ x k k + x k (k + 1) ≤ levelVertexCount x k) :
    IsEmpty (CanonMotzkinTrees x) := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have hoff := profile_off_active_zero x hfin hpos_src
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨t₀⟩ := hne
  let C : ℝ≥0∞ := (3 : ℝ≥0∞)⁻¹ ^ (N + 1)
  have hC_ne0 : C ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hlhs_tsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw motzkinXi motzkinEta
            motzkinXi_one_lt_one motzkinXi_mean_eq_one.le 0) t.1) =
        (Nat.card (CanonMotzkinTrees x) : ℝ≥0∞) * C :=
    tsum_profile_ite_eq_card_mul x IsCanonMotzkin
      (bgwLaw motzkinXi motzkinEta motzkinXi_one_lt_one motzkinXi_mean_eq_one.le 0)
      C fun ⟨t, hprof⟩ ↦ bgwLaw_motzkin_eq x t hprof
  have hrhs_vert := bgwLaw_profile_eq_vertical_prob_tsum motzkinXi motzkinEta
    motzkinXi_one_lt_one motzkinXi_mean_eq_one.le x hfin hxΔ hpos_src hcont
  rw [hlhs_tsum] at hrhs_vert
  have hcard_pos : 0 < Nat.card (CanonMotzkinTrees x) := @Nat.card_pos _ ⟨t₀⟩ _
  have hprod_ne0 :
      (∏ k ∈ I,
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF motzkinXi motzkinEta)
              (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hrhs_vert
    rcases mul_eq_zero.mp hrhs_vert with hcard0 | hC0
    · have : Nat.card (CanonMotzkinTrees x) = 0 :=
        Nat.cast_injective (R := ℝ≥0∞) (by simpa using hcard0)
      omega
    · exact hC_ne0 hC0
  have hpmf_ne0 : ∀ k ∈ I,
      pmfConvPower (etaStarPMF motzkinXi motzkinEta)
        (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1)) ≠ 0 := by
    intro k hk h0
    apply hprod_ne0
    exact Finset.prod_eq_zero hk (by simp [h0])
  apply hnot
  intro k
  by_cases hk : k ∈ I
  · have hnz := hpmf_ne0 k hk
    rw [pmfConvPower_etaStar_motzkin] at hnz
    by_contra hbad
    exact hnz (ite_eq_right_iff.mpr fun h ↦ absurd h hbad)
  · have hlt_or_gt : k < minActiveLevel x ∨ maxActiveLevel x < k := by
      simp only [I, Finset.mem_Icc, not_and, not_le] at hk
      by_cases h1 : minActiveLevel x ≤ k
      · exact Or.inr (hk h1)
      · exact Or.inl (lt_of_not_ge h1)
    rcases hlt_or_gt with hlt | hgt
    · rw [hoff.2.2.2 k hlt (k - 1), hoff.2.2.2 k hlt k, hoff.2.2.2 k hlt (k + 1)]
      exact ⟨rfl, Nat.zero_le _⟩
    · rw [hoff.2.2.1 k hgt (k - 1), hoff.2.2.1 k hgt k, hoff.2.2.1 k hgt (k + 1)]
      exact ⟨rfl, Nat.zero_le _⟩

/-- Corollary of `isEmpty_canonMotzkinTrees`: `Nat.card` is `0`. -/
theorem card_canonMotzkinTrees_eq_zero (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hnot : ¬∀ k : ℤ,
      x k (k - 1) = x k (k + 1) ∧ x k k + x k (k + 1) ≤ levelVertexCount x k) :
    Nat.card (CanonMotzkinTrees x) = 0 := by
  have hEmpty : IsEmpty (CanonMotzkinTrees x) :=
    isEmpty_canonMotzkinTrees x hfin hxΔ hpos_src hcont hnot
  exact @Nat.card_of_isEmpty _ hEmpty

/-! ### 5. Non-Vacuity Concrete Canonical Instantiations -/

/-- Simple complete binary-increment vertical edge profile: `x 0 (-1) = 1`, `x 0 1 = 1`, `0`
elsewhere. -/
def canonCompleteExampleProfile (i j : ℤ) : ℕ :=
  if (i, j) = (0, -1) then 1 else if (i, j) = (0, 1) then 1 else 0

/-- Definitional unfolding of `canonCompleteExampleProfile`. -/
theorem canonCompleteExampleProfile_def (i j : ℤ) :
    canonCompleteExampleProfile i j =
      if (i, j) = (0, -1) then 1 else if (i, j) = (0, 1) then 1 else 0 := by
  rw [canonCompleteExampleProfile]

/-- Non-vacuity check for `card_canonCompleteTrees_eq`: there is exactly `1` canonically
`{stepNegOne, stepPosOne}`-embedded complete tree with `canonCompleteExampleProfile`. -/
theorem canonCompleteExample_card_eq_one :
    Nat.card (CanonCompleteTrees {stepNegOne, stepPosOne} canonCompleteExampleProfile) = 1 := by
  let S : Finset Step := {stepNegOne, stepPosOne}
  have hne : stepNegOne ≠ stepPosOne := fun h ↦ by
    have hv := congrArg Subtype.val h; rw [stepNegOne_val, stepPosOne_val] at hv; omega
  have hS : 2 ≤ S.card := by
    have hnot_mem : stepNegOne ∉ ({stepPosOne} : Finset Step) := by simp [hne]
    have : S.card = 2 := by simp [S, Finset.card_insert_of_notMem hnot_mem]
    omega
  let supp : Finset (ℤ × ℤ) := {(0, -1), (0, 1)}
  have hfin : {p : ℤ × ℤ | canonCompleteExampleProfile p.1 p.2 ≠ 0}.Finite := by
    refine Set.Finite.subset supp.finite_toSet fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, canonCompleteExampleProfile_def] at hp
    simp only [Finset.mem_coe, supp, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hp with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · contradiction
  have hlv_m1 : levelVertexCount canonCompleteExampleProfile (-1) = 1 := by
    simp [levelVertexCount_def, canonCompleteExampleProfile_def]
  have hlv_0 : levelVertexCount canonCompleteExampleProfile 0 = 1 := by
    simp [levelVertexCount_def, canonCompleteExampleProfile_def]
  have hlv_1 : levelVertexCount canonCompleteExampleProfile 1 = 1 := by
    simp [levelVertexCount_def, canonCompleteExampleProfile_def]
  have hlv_other : ∀ k : ℤ, k ≠ -1 → k ≠ 0 → k ≠ 1 →
      levelVertexCount canonCompleteExampleProfile k = 0 := fun k hm1 h0 h1 ↦ by
    rw [levelVertexCount_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp h0]
    simp only [canonCompleteExampleProfile_def]
    split_ifs <;> simp_all
  have hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) →
      canonCompleteExampleProfile i j = 0 := fun i j hij ↦ by
    have hm1 := hij stepNegOne (by simp [S])
    have hp1 := hij stepPosOne (by simp [S])
    rw [stepNegOne_val] at hm1; rw [stepPosOne_val] at hp1
    simp only [canonCompleteExampleProfile_def]
    split_ifs with h1 h2
    · simp only [Prod.mk.injEq] at h1; omega
    · simp only [Prod.mk.injEq] at h2; omega
    · rfl
  have hpos_src : ∀ i j : ℤ, 0 < canonCompleteExampleProfile i j →
      0 < levelVertexCount canonCompleteExampleProfile i := fun i j hij ↦ by
    simp only [canonCompleteExampleProfile_def] at hij
    split_ifs at hij with h1 h2
    · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩; simp [hlv_0]
    · omega
  have hmax : maxActiveLevel canonCompleteExampleProfile = 1 := by
    rw [maxActiveLevel_def]
    refine le_antisymm (csSup_le ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
      (le_csSup ?_ (by simp [hlv_1]))
    · by_contra hgt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1
      omega
    · refine Set.Finite.bddAbove (Set.Finite.subset (({-1, 0, 1} : Finset ℤ).finite_toSet)
        fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2
      omega
  have hmin : minActiveLevel canonCompleteExampleProfile = -1 := by
    rw [minActiveLevel_def]
    refine le_antisymm (csInf_le ?_ (by simp [hlv_m1]))
      (le_csInf ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
    · refine Set.Finite.bddBelow (Set.Finite.subset (({-1, 0, 1} : Finset ℤ).finite_toSet)
        fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2
      omega
    · by_contra hlt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1
      omega
  have hcont : ∀ k : ℤ, minActiveLevel canonCompleteExampleProfile ≤ k →
      k ≤ maxActiveLevel canonCompleteExampleProfile →
      0 < levelVertexCount canonCompleteExampleProfile k := fun k hk1 hk2 ↦ by
    rw [hmin] at hk1; rw [hmax] at hk2
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;> omega
  let y : ℤ → ℕ := fun k ↦ if k = 0 then 1 else 0
  have hy : ∀ k : ℤ, ∀ s ∈ S, canonCompleteExampleProfile k (k + (s : ℤ)) = y k := by
    intro k s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [stepNegOne_val]
      simp only [canonCompleteExampleProfile_def, y, Prod.mk.injEq]
      split_ifs <;> omega
    · rw [stepPosOne_val]
      simp only [canonCompleteExampleProfile_def, y, Prod.mk.injEq]
      split_ifs <;> omega
  have hcalc := card_canonCompleteTrees_eq S hS canonCompleteExampleProfile hfin hxS hpos_src
    hcont y hy
  have hIcc1 : Finset.Icc (1 : ℤ) 1 = {1} := by decide
  have hIccm1 : Finset.Icc (-1 : ℤ) (-1) = {-1} := by decide
  have hIcc_full : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hm1_not : (-1 : ℤ) ∉ ({(0 : ℤ), (1 : ℤ)} : Finset ℤ) := by decide
  have h0_not : (0 : ℤ) ∉ ({(1 : ℤ)} : Finset ℤ) := by decide
  rw [hmax, hmin, hIcc1, hIccm1, hIcc_full, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_insert hm1_not, Finset.prod_insert h0_not, Finset.prod_singleton,
    hlv_m1, hlv_0, hlv_1] at hcalc
  norm_num at hcalc
  have hx01 : canonCompleteExampleProfile 0 1 = 1 := by simp [canonCompleteExampleProfile_def]
  have hx0m1 : canonCompleteExampleProfile 0 (-1) = 1 := by simp [canonCompleteExampleProfile_def]
  rw [hx01, hx0m1] at hcalc
  norm_num [y] at hcalc
  exact Nat.cast_injective (R := ℝ) (by simpa using hcalc)

/-- Non-degenerate incomplete tree profile (`N = 3`, `Nat.card = 2`): `x 0 (-1) = 1`,
`x 0 1 = 1`, `x 1 0 = 1`, `0` elsewhere. -/
def canonIncompleteExampleProfile (i j : ℤ) : ℕ :=
  if (i, j) = (0, -1) then 1 else if (i, j) = (0, 1) then 1 else if (i, j) = (1, 0) then 1 else 0

/-- Definitional unfolding of `canonIncompleteExampleProfile`. -/
theorem canonIncompleteExampleProfile_def (i j : ℤ) :
    canonIncompleteExampleProfile i j =
      if (i, j) = (0, -1) then 1
      else if (i, j) = (0, 1) then 1
      else if (i, j) = (1, 0) then 1
      else 0 := by
  rw [canonIncompleteExampleProfile]

/-- Non-vacuity check for `card_canonIncompleteTrees_eq`: there are exactly `2` canonically
`{stepNegOne, stepPosOne}`-embedded incomplete trees with `canonIncompleteExampleProfile`. -/
theorem canonIncompleteExample_card_eq_two :
    Nat.card (CanonIncompleteTrees {stepNegOne, stepPosOne} canonIncompleteExampleProfile) =
      2 := by
  let S : Finset Step := {stepNegOne, stepPosOne}
  have hne : stepNegOne ≠ stepPosOne := fun h ↦ by
    have hv := congrArg Subtype.val h; rw [stepNegOne_val, stepPosOne_val] at hv; omega
  have hS : 2 ≤ S.card := by
    have hnot_mem : stepNegOne ∉ ({stepPosOne} : Finset Step) := by simp [hne]
    have : S.card = 2 := by simp [S, Finset.card_insert_of_notMem hnot_mem]
    omega
  let supp : Finset (ℤ × ℤ) := {(0, -1), (0, 1), (1, 0)}
  have hfin : {p : ℤ × ℤ | canonIncompleteExampleProfile p.1 p.2 ≠ 0}.Finite := by
    refine Set.Finite.subset supp.finite_toSet fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, canonIncompleteExampleProfile_def] at hp
    simp only [Finset.mem_coe, supp, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hp with h1 h2 h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · contradiction
  have hlv_m1 : levelVertexCount canonIncompleteExampleProfile (-1) = 1 := by
    simp [levelVertexCount_def, canonIncompleteExampleProfile_def]
  have hlv_0 : levelVertexCount canonIncompleteExampleProfile 0 = 2 := by
    simp [levelVertexCount_def, canonIncompleteExampleProfile_def]
  have hlv_1 : levelVertexCount canonIncompleteExampleProfile 1 = 1 := by
    simp [levelVertexCount_def, canonIncompleteExampleProfile_def]
  have hlv_other : ∀ k : ℤ, k ≠ -1 → k ≠ 0 → k ≠ 1 →
      levelVertexCount canonIncompleteExampleProfile k = 0 := fun k hm1 h0 h1 ↦ by
    rw [levelVertexCount_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp h0]
    simp only [canonIncompleteExampleProfile_def]
    split_ifs <;> simp_all
  have hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) →
      canonIncompleteExampleProfile i j = 0 := fun i j hij ↦ by
    have hm1 := hij stepNegOne (by simp [S])
    have hp1 := hij stepPosOne (by simp [S])
    rw [stepNegOne_val] at hm1; rw [stepPosOne_val] at hp1
    simp only [canonIncompleteExampleProfile_def]
    split_ifs with h1 h2 h3
    · simp only [Prod.mk.injEq] at h1; omega
    · simp only [Prod.mk.injEq] at h2; omega
    · simp only [Prod.mk.injEq] at h3; omega
    · rfl
  have hpos_src : ∀ i j : ℤ, 0 < canonIncompleteExampleProfile i j →
      0 < levelVertexCount canonIncompleteExampleProfile i := fun i j hij ↦ by
    simp only [canonIncompleteExampleProfile_def] at hij
    split_ifs at hij with h1 h2 h3
    · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, _⟩; simp [hlv_1]
    · omega
  have hmax : maxActiveLevel canonIncompleteExampleProfile = 1 := by
    rw [maxActiveLevel_def]
    refine le_antisymm (csSup_le ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
      (le_csSup ?_ (by simp [hlv_1]))
    · by_contra hgt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1
      omega
    · refine Set.Finite.bddAbove (Set.Finite.subset (({-1, 0, 1} : Finset ℤ).finite_toSet)
        fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2
      omega
  have hmin : minActiveLevel canonIncompleteExampleProfile = -1 := by
    rw [minActiveLevel_def]
    refine le_antisymm (csInf_le ?_ (by simp [hlv_m1]))
      (le_csInf ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
    · refine Set.Finite.bddBelow (Set.Finite.subset (({-1, 0, 1} : Finset ℤ).finite_toSet)
        fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2
      omega
    · by_contra hlt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1
      omega
  have hcont : ∀ k : ℤ, minActiveLevel canonIncompleteExampleProfile ≤ k →
      k ≤ maxActiveLevel canonIncompleteExampleProfile →
      0 < levelVertexCount canonIncompleteExampleProfile k := fun k hk1 hk2 ↦ by
    rw [hmin] at hk1; rw [hmax] at hk2
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;> omega
  have hcalc := card_canonIncompleteTrees_eq S hS canonIncompleteExampleProfile hfin hxS hpos_src
    hcont
  have hIcc1 : Finset.Icc (1 : ℤ) 1 = {1} := by decide
  have hIccm1 : Finset.Icc (-1 : ℤ) (-1) = {-1} := by decide
  have hIcc_full : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hm1_not : (-1 : ℤ) ∉ ({(0 : ℤ), (1 : ℤ)} : Finset ℤ) := by decide
  have h0_not : (0 : ℤ) ∉ ({(1 : ℤ)} : Finset ℤ) := by decide
  have hS_not : stepNegOne ∉ ({stepPosOne} : Finset Step) := by simp [hne]
  rw [hmax, hmin, hIcc1, hIccm1, hIcc_full, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_insert hm1_not, Finset.prod_insert h0_not, Finset.prod_singleton,
    hlv_m1, hlv_0, hlv_1] at hcalc
  norm_num at hcalc
  have hS_prod : ∀ f : Step → ℝ,
      (∏ s ∈ S, f s) = f stepNegOne * f stepPosOne := fun f ↦ by
    dsimp only [S]
    rw [Finset.prod_insert hS_not, Finset.prod_singleton]
  simp_rw [hS_prod] at hcalc
  rw [stepNegOne_val, stepPosOne_val] at hcalc
  norm_num at hcalc
  have hx0m1 : canonIncompleteExampleProfile 0 (-1) = 1 := by
    simp [canonIncompleteExampleProfile_def]
  have hx01 : canonIncompleteExampleProfile 0 1 = 1 := by
    simp [canonIncompleteExampleProfile_def]
  have hx10 : canonIncompleteExampleProfile 1 0 = 1 := by
    simp [canonIncompleteExampleProfile_def]
  have hx12 : canonIncompleteExampleProfile 1 2 = 0 := by
    simp [canonIncompleteExampleProfile_def]
  have hxm1m2 : canonIncompleteExampleProfile (-1) (-2) = 0 := by
    simp [canonIncompleteExampleProfile_def]
  have hxm10 : canonIncompleteExampleProfile (-1) 0 = 0 := by
    simp [canonIncompleteExampleProfile_def]
  rw [hx0m1, hx01, hx10, hx12, hxm1m2, hxm10] at hcalc
  norm_num at hcalc
  exact Nat.cast_injective (R := ℝ) (by simpa using hcalc)

/-- Non-degenerate Motzkin vertical edge profile (`N = 5`, `Nat.card = 2`):
`x 0 (-1) = 1`, `x 0 0 = 1`, `x 0 1 = 1`, `x 1 0 = 1`, `x 1 2 = 1`, `0` elsewhere. -/
def canonMotzkinExampleProfile (i j : ℤ) : ℕ :=
  if (i, j) = (0, -1) then 1
  else if (i, j) = (0, 0) then 1
  else if (i, j) = (0, 1) then 1
  else if (i, j) = (1, 0) then 1
  else if (i, j) = (1, 2) then 1
  else 0

/-- Definitional unfolding of `canonMotzkinExampleProfile`. -/
theorem canonMotzkinExampleProfile_def (i j : ℤ) :
    canonMotzkinExampleProfile i j =
      if (i, j) = (0, -1) then 1
      else if (i, j) = (0, 0) then 1
      else if (i, j) = (0, 1) then 1
      else if (i, j) = (1, 0) then 1
      else if (i, j) = (1, 2) then 1
      else 0 := by
  rw [canonMotzkinExampleProfile]

/-- Non-vacuity check for `card_canonMotzkinTrees_eq`: there are exactly `2` canonically embedded
Motzkin trees with `canonMotzkinExampleProfile`. -/
theorem canonMotzkinExample_card_eq_two :
    Nat.card (CanonMotzkinTrees canonMotzkinExampleProfile) = 2 := by
  let supp : Finset (ℤ × ℤ) := {(0, -1), (0, 0), (0, 1), (1, 0), (1, 2)}
  have hfin : {p : ℤ × ℤ | canonMotzkinExampleProfile p.1 p.2 ≠ 0}.Finite := by
    refine Set.Finite.subset supp.finite_toSet fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, canonMotzkinExampleProfile_def] at hp
    simp only [Finset.mem_coe, supp, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hp with h1 h2 h3 h4 h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · contradiction
  have hlv_m1 : levelVertexCount canonMotzkinExampleProfile (-1) = 1 := by
    simp [levelVertexCount_def, canonMotzkinExampleProfile_def]
  have hlv_0 : levelVertexCount canonMotzkinExampleProfile 0 = 3 := by
    simp [levelVertexCount_def, canonMotzkinExampleProfile_def]
  have hlv_1 : levelVertexCount canonMotzkinExampleProfile 1 = 1 := by
    simp [levelVertexCount_def, canonMotzkinExampleProfile_def]
  have hlv_2 : levelVertexCount canonMotzkinExampleProfile 2 = 1 := by
    simp [levelVertexCount_def, canonMotzkinExampleProfile_def]
  have hcol0 : ∀ i j : ℤ, j ≠ -1 → j ≠ 0 → j ≠ 1 → j ≠ 2 →
      canonMotzkinExampleProfile i j = 0 := fun i j hjm1 hj0 hj1 hj2 ↦ by
    simp only [canonMotzkinExampleProfile_def, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hlv_other : ∀ k : ℤ, k ≠ -1 → k ≠ 0 → k ≠ 1 → k ≠ 2 →
      levelVertexCount canonMotzkinExampleProfile k = 0 := fun k hm1 h0 h1 h2 ↦ by
    rw [levelVertexCount_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp h0,
      hcol0 (k - 1) k hm1 h0 h1 h2, hcol0 k k hm1 h0 h1 h2,
      hcol0 (k + 1) k hm1 h0 h1 h2]
  have hxΔ : ∀ i j : ℤ, 1 < |j - i| →
      canonMotzkinExampleProfile i j = 0 := fun i j hij ↦ by
    simp only [canonMotzkinExampleProfile_def]
    split_ifs with h1 h2 h3 h4 h5
    · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; norm_num at hij
    · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩; norm_num at hij
    · simp only [Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, rfl⟩; norm_num at hij
    · simp only [Prod.mk.injEq] at h4; rcases h4 with ⟨rfl, rfl⟩; norm_num at hij
    · simp only [Prod.mk.injEq] at h5; rcases h5 with ⟨rfl, rfl⟩; norm_num at hij
    · rfl
  have hpos_src : ∀ i j : ℤ, 0 < canonMotzkinExampleProfile i j →
      0 < levelVertexCount canonMotzkinExampleProfile i := fun i j hij ↦ by
    simp only [canonMotzkinExampleProfile_def] at hij
    split_ifs at hij with h1 h2 h3 h4 h5
    · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h4; rcases h4 with ⟨rfl, _⟩; simp [hlv_1]
    · simp only [Prod.mk.injEq] at h5; rcases h5 with ⟨rfl, _⟩; simp [hlv_1]
    · omega
  have hmax : maxActiveLevel canonMotzkinExampleProfile = 2 := by
    rw [maxActiveLevel_def]
    refine le_antisymm (csSup_le ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
      (le_csSup ?_ (by simp [hlv_2]))
    · by_contra hgt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hne2 : k ≠ 2 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1 hne2
      omega
    · refine Set.Finite.bddAbove
        (Set.Finite.subset (({-1, 0, 1, 2} : Finset ℤ).finite_toSet) fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
      omega
  have hmin : minActiveLevel canonMotzkinExampleProfile = -1 := by
    rw [minActiveLevel_def]
    refine le_antisymm (csInf_le ?_ (by simp [hlv_m1]))
      (le_csInf ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
    · refine Set.Finite.bddBelow
        (Set.Finite.subset (({-1, 0, 1, 2} : Finset ℤ).finite_toSet) fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
      omega
    · by_contra hlt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hne2 : k ≠ 2 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1 hne2
      omega
  have hcont : ∀ k : ℤ, minActiveLevel canonMotzkinExampleProfile ≤ k →
      k ≤ maxActiveLevel canonMotzkinExampleProfile →
      0 < levelVertexCount canonMotzkinExampleProfile k := fun k hk1 hk2 ↦ by
    rw [hmin] at hk1; rw [hmax] at hk2
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl | rfl <;> omega
  have hrow0 : ∀ k j : ℤ, k ≠ 0 → k ≠ 1 → canonMotzkinExampleProfile k j = 0 := by
    intro k j hk0 hk1
    simp only [canonMotzkinExampleProfile_def, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hbal : ∀ k : ℤ,
      canonMotzkinExampleProfile k (k - 1) = canonMotzkinExampleProfile k (k + 1) ∧
        canonMotzkinExampleProfile k k + canonMotzkinExampleProfile k (k + 1) ≤
          levelVertexCount canonMotzkinExampleProfile k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [canonMotzkinExampleProfile_def, hlv_0]
    · by_cases hk1 : k = 1
      · subst hk1; simp [canonMotzkinExampleProfile_def, hlv_1]
      · rw [hrow0 k (k - 1) hk0 hk1, hrow0 k (k + 1) hk0 hk1, hrow0 k k hk0 hk1]
        exact ⟨rfl, Nat.zero_le _⟩
  have hcalc := card_canonMotzkinTrees_eq canonMotzkinExampleProfile hfin hxΔ hpos_src hcont hbal
  have hIcc1 : Finset.Icc (1 : ℤ) 2 = {1, 2} := by decide
  have hIccm1 : Finset.Icc (-1 : ℤ) (-1) = {-1} := by decide
  have hIcc_full : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
  have h1_not2 : (1 : ℤ) ∉ ({(2 : ℤ)} : Finset ℤ) := by decide
  have hm1_not : (-1 : ℤ) ∉ ({(0 : ℤ), (1 : ℤ), (2 : ℤ)} : Finset ℤ) := by decide
  have h0_not : (0 : ℤ) ∉ ({(1 : ℤ), (2 : ℤ)} : Finset ℤ) := by decide
  rw [hmax, hmin, hIcc1, hIccm1, hIcc_full,
    Finset.prod_insert h1_not2, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_insert hm1_not, Finset.prod_insert h0_not, Finset.prod_insert h1_not2,
    Finset.prod_singleton, hlv_m1, hlv_0, hlv_1, hlv_2] at hcalc
  norm_num at hcalc
  have hx0m1 : canonMotzkinExampleProfile 0 (-1) = 1 := by simp [canonMotzkinExampleProfile_def]
  have hx00 : canonMotzkinExampleProfile 0 0 = 1 := by simp [canonMotzkinExampleProfile_def]
  have hx01 : canonMotzkinExampleProfile 0 1 = 1 := by simp [canonMotzkinExampleProfile_def]
  have hx10 : canonMotzkinExampleProfile 1 0 = 1 := by simp [canonMotzkinExampleProfile_def]
  have hx11 : canonMotzkinExampleProfile 1 1 = 0 := by simp [canonMotzkinExampleProfile_def]
  have hx12 : canonMotzkinExampleProfile 1 2 = 1 := by simp [canonMotzkinExampleProfile_def]
  have hxm1m2 : canonMotzkinExampleProfile (-1) (-2) = 0 := by
    simp [canonMotzkinExampleProfile_def]
  have hxm1m1 : canonMotzkinExampleProfile (-1) (-1) = 0 := by
    simp [canonMotzkinExampleProfile_def]
  have hxm10 : canonMotzkinExampleProfile (-1) 0 = 0 := by
    simp [canonMotzkinExampleProfile_def]
  have hx21 : canonMotzkinExampleProfile 2 1 = 0 := by simp [canonMotzkinExampleProfile_def]
  have hx22 : canonMotzkinExampleProfile 2 2 = 0 := by simp [canonMotzkinExampleProfile_def]
  have hx23 : canonMotzkinExampleProfile 2 3 = 0 := by simp [canonMotzkinExampleProfile_def]
  rw [hx0m1, hx00, hx01, hx10, hx11, hx12, hxm1m2, hxm1m1, hxm10, hx21, hx22, hx23] at hcalc
  norm_num at hcalc
  exact Nat.cast_injective (R := ℝ) (by simpa using hcalc)

end Papers.arxiv_2611_12525
