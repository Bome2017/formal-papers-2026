module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.SeparativeMatrix

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# 2D Extension to Minimal Locally Regulated Partitions

This module formalizes the 2-dimensional positive extension lemma of Section 5
and the 2-dimensional positive half of Theorem 1.3 of Su Gao and Steve
Jackson, *On regulated partitions* (`arXiv:2603.04693v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_04693.exists_isMinimalLocallyRegulated_superset_dim2`:
  every finite pairwise disjoint collection of 2-dimensional subrectangles of a rectangle
  `R : Box (Fin 2)` extends to a finite minimal locally regulated partition of `R`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 5: 2D extension lemma (extending vertical sides maximally).
  - Section 1: positive half in dimension $2$.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

section LocalExtension2D

/-! ### 1. Adjacent Intervals of a Finite Real Set -/

private noncomputable def adjPairs (X : Finset ℝ) : Finset (ℝ × ℝ) :=
  by classical exact
    (X ×ˢ X).filter fun p ↦ p.1 < p.2 ∧ ∀ t ∈ X, ¬(p.1 < t ∧ t < p.2)

private lemma mem_adjPairs_iff {X : Finset ℝ} {p : ℝ × ℝ} :
    p ∈ adjPairs X ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 < p.2 ∧ ∀ t ∈ X, ¬(p.1 < t ∧ t < p.2) := by
  classical
  simp [adjPairs, and_assoc]

private lemma adjPairs_disjoint_or_eq {X : Finset ℝ} {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ adjPairs X) (hp₂ : p₂ ∈ adjPairs X) (hne : p₁ ≠ p₂) :
    p₁.2 ≤ p₂.1 ∨ p₂.2 ≤ p₁.1 := by
  obtain ⟨ha₁, hb₁, hlt₁, hno₁⟩ := mem_adjPairs_iff.mp hp₁
  obtain ⟨ha₂, hb₂, hlt₂, hno₂⟩ := mem_adjPairs_iff.mp hp₂
  by_contra h
  push Not at h
  have h12 : p₂.1 ≤ p₁.1 := by
    by_contra hlt; push Not at hlt; exact hno₁ p₂.1 ha₂ ⟨hlt, h.1⟩
  have h21 : p₁.1 ≤ p₂.1 := by
    by_contra hlt; push Not at hlt; exact hno₂ p₁.1 ha₁ ⟨hlt, h.2⟩
  have haeq : p₁.1 = p₂.1 := le_antisymm h21 h12
  have hb12 : p₁.2 ≤ p₂.2 := by
    by_contra hlt; push Not at hlt; exact hno₁ p₂.2 hb₂ ⟨haeq ▸ hlt₂, hlt⟩
  have hb21 : p₂.2 ≤ p₁.2 := by
    by_contra hlt; push Not at hlt; exact hno₂ p₁.2 hb₁ ⟨haeq.symm ▸ hlt₁, hlt⟩
  exact hne (Prod.ext haeq (le_antisymm hb12 hb21))

private lemma adjPairs_span {X : Finset ℝ} {p : ℝ × ℝ} (hp : p ∈ adjPairs X)
    {c d : ℝ} (hc : c ∈ X) (hd : d ∈ X) :
    p.2 ≤ c ∨ d ≤ p.1 ∨ (c ≤ p.1 ∧ p.2 ≤ d) := by
  obtain ⟨_, _, hlt, hno⟩ := mem_adjPairs_iff.mp hp
  by_cases h1 : p.2 ≤ c
  · exact Or.inl h1
  · by_cases h2 : d ≤ p.1
    · exact Or.inr (Or.inl h2)
    · push Not at h1 h2
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · by_contra hlt'; push Not at hlt'; exact hno c hc ⟨hlt', h1⟩
      · by_contra hlt'; push Not at hlt'; exact hno d hd ⟨h2, hlt'⟩

private lemma exists_mem_adjPairs_left {X : Finset ℝ} {A u : ℝ}
    (hAX : A ∈ X) (huX : u ∈ X) (hAu : A < u) :
    ∃ a : ℝ, (a, u) ∈ adjPairs X := by
  classical
  let S := X.filter fun t ↦ t < u
  have hSne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hAX, hAu⟩⟩
  let a := S.max' hSne
  have ha := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  refine ⟨a, mem_adjPairs_iff.mpr ⟨ha.1, huX, ha.2, fun t ht hbt ↦ ?_⟩⟩
  have hle : t ≤ a := Finset.le_max' S t (Finset.mem_filter.mpr ⟨ht, hbt.2⟩)
  linarith [hbt.1]

private lemma exists_mem_adjPairs_right {X : Finset ℝ} {u B : ℝ}
    (huX : u ∈ X) (hBX : B ∈ X) (huB : u < B) :
    ∃ b : ℝ, (u, b) ∈ adjPairs X := by
  classical
  let S := X.filter fun t ↦ u < t
  have hSne : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hBX, huB⟩⟩
  let b := S.min' hSne
  have hb := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  refine ⟨b, mem_adjPairs_iff.mpr ⟨huX, hb.1, hb.2, fun t ht hbt ↦ ?_⟩⟩
  have hle : b ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht, hbt.1⟩)
  linarith [hbt.2]

private lemma exists_mem_adjPairs_cover {X : Finset ℝ} {A B : ℝ}
    (hAX : A ∈ X) (hBX : B ∈ X) (hAB : A < B) {u : ℝ} (hu : u ∈ Set.Icc A B) :
    ∃ p ∈ adjPairs X, u ∈ Set.Icc p.1 p.2 := by
  classical
  by_cases huB : u = B
  · subst huB
    obtain ⟨a, ha⟩ := exists_mem_adjPairs_left hAX hBX hAB
    exact ⟨(a, u), ha, (mem_adjPairs_iff.mp ha).2.2.1.le, le_rfl⟩
  · have hult : u < B := lt_of_le_of_ne hu.2 huB
    let Sle := X.filter fun t ↦ t ≤ u
    let Sgt := X.filter fun t ↦ u < t
    have hSne1 : Sle.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hAX, hu.1⟩⟩
    have hSne2 : Sgt.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hBX, hult⟩⟩
    let a := Sle.max' hSne1
    let b := Sgt.min' hSne2
    have ha := Finset.mem_filter.mp (Finset.max'_mem Sle hSne1)
    have hb := Finset.mem_filter.mp (Finset.min'_mem Sgt hSne2)
    refine ⟨(a, b), mem_adjPairs_iff.mpr ⟨ha.1, hb.1, ha.2.trans_lt hb.2, fun t ht hbt ↦ ?_⟩,
      ha.2, hb.2.le⟩
    by_cases htu : t ≤ u
    · have : t ≤ a := Finset.le_max' Sle t (Finset.mem_filter.mpr ⟨ht, htu⟩)
      linarith [hbt.1]
    · push Not at htu
      have : b ≤ t := Finset.min'_le Sgt t (Finset.mem_filter.mpr ⟨ht, htu⟩)
      linarith [hbt.2]

/-! ### 2. 2D Boxes and Quadrant-Point Cardinality Bounds -/

private def mkBox2 (a b c d : ℝ) (hab : a < b) (hcd : c < d) : Box (Fin 2) where
  lower := fun k ↦ if k = 0 then a else c
  upper := fun k ↦ if k = 0 then b else d
  lower_lt_upper := fun k ↦ by fin_cases k <;> simpa using ‹_›

private lemma mkBox2_lower_0 {a b c d : ℝ} {hab : a < b} {hcd : c < d} :
    (mkBox2 a b c d hab hcd).lower 0 = a := rfl

private lemma mkBox2_upper_0 {a b c d : ℝ} {hab : a < b} {hcd : c < d} :
    (mkBox2 a b c d hab hcd).upper 0 = b := rfl

private lemma mkBox2_lower_1 {a b c d : ℝ} {hab : a < b} {hcd : c < d} :
    (mkBox2 a b c d hab hcd).lower 1 = c := rfl

private lemma mkBox2_upper_1 {a b c d : ℝ} {hab : a < b} {hcd : c < d} :
    (mkBox2 a b c d hab hcd).upper 1 = d := rfl

private lemma mem_boxIcc_mkBox2 {a b c d : ℝ} {hab : a < b} {hcd : c < d} {x : Fin 2 → ℝ} :
    x ∈ Box.Icc (mkBox2 a b c d hab hcd) ↔ x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d := by
  rw [mem_boxIcc_iff]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ k; fin_cases k <;> simpa [mkBox2] using ‹_›

private lemma mem_boxIoo_mkBox2 {a b c d : ℝ} {hab : a < b} {hcd : c < d} {x : Fin 2 → ℝ} :
    x ∈ Box.Ioo (mkBox2 a b c d hab hcd) ↔ x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo c d := by
  rw [mem_boxIoo_iff]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ k; fin_cases k <;> simpa [mkBox2] using ‹_›

private lemma box_ext2 {B₁ B₂ : Box (Fin 2)}
    (hl0 : B₁.lower 0 = B₂.lower 0) (hu0 : B₁.upper 0 = B₂.upper 0)
    (hl1 : B₁.lower 1 = B₂.lower 1) (hu1 : B₁.upper 1 = B₂.upper 1) : B₁ = B₂ := by
  cases B₁; cases B₂; simp only [Box.mk.injEq]
  exact ⟨funext fun k ↦ by fin_cases k <;> assumption,
    funext fun k ↦ by fin_cases k <;> assumption⟩

private lemma exists_pos_lt_all (G : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ G, 0 < t → ε < t := by
  classical
  let S := G.filter fun t ↦ 0 < t
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨m / 2, by linarith, fun t ht hpos ↦ by
      have : m ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht, hpos⟩); linarith⟩
  · exact ⟨1, by norm_num, fun t ht hpos ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hpos⟩⟩ hS⟩

private def quadPt (x : Fin 2 → ℝ) (ε : ℝ) (s : Bool × Bool) : Fin 2 → ℝ :=
  fun k ↦ if k = 0 then x 0 + (if s.1 then ε else -ε) else x 1 + (if s.2 then ε else -ε)

private lemma exists_quadEps (F : Finset (Box (Fin 2))) (x : Fin 2 → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B ∈ F, ∀ k : Fin 2,
      (B.lower k < x k → B.lower k < x k - ε) ∧
      (x k < B.upper k → x k + ε < B.upper k) := by
  classical
  let G : Finset ℝ := F.biUnion fun B ↦ Finset.univ.biUnion fun k : Fin 2 ↦
    {x k - B.lower k, B.upper k - x k}
  obtain ⟨ε, hε, hlt⟩ := exists_pos_lt_all G
  refine ⟨ε, hε, fun B hBF k ↦ ⟨fun hlo ↦ ?_, fun hhi ↦ ?_⟩⟩
  · have hm : x k - B.lower k ∈ G := Finset.mem_biUnion.mpr
      ⟨B, hBF, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by simp⟩⟩
    linarith [hlt _ hm (sub_pos.mpr hlo)]
  · have hm : B.upper k - x k ∈ G := Finset.mem_biUnion.mpr
      ⟨B, hBF, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by simp⟩⟩
    linarith [hlt _ hm (sub_pos.mpr hhi)]

private lemma quadPt_mem_Ioo_of_eps {B : Box (Fin 2)} {x : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hxB : x ∈ Box.Icc B)
    (heps : ∀ k : Fin 2,
      (B.lower k < x k → B.lower k < x k - ε) ∧
      (x k < B.upper k → x k + ε < B.upper k))
    {s : Bool × Bool}
    (hs0 : if s.1 then x 0 < B.upper 0 else B.lower 0 < x 0)
    (hs1 : if s.2 then x 1 < B.upper 1 else B.lower 1 < x 1) :
    quadPt x ε s ∈ Box.Ioo B := by
  refine mem_boxIoo_iff.mpr fun k ↦ match k with
  | 0 => by
    have hbk := mem_boxIcc_iff.mp hxB 0
    rcases s with ⟨s0, s1⟩
    cases s0
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs0
      have := (heps 0).1 hs0
      simp only [quadPt, ↓reduceIte, Bool.false_eq_true]
      exact ⟨by linarith, by linarith [hbk.2]⟩
    · simp only [↓reduceIte] at hs0
      have := (heps 0).2 hs0
      simp only [quadPt, ↓reduceIte]
      exact ⟨by linarith [hbk.1], this⟩
  | 1 => by
    have hbk := mem_boxIcc_iff.mp hxB 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases s with ⟨s0, s1⟩
    cases s1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      have := (heps 1).1 hs1
      simp only [quadPt, h10, ↓reduceIte, Bool.false_eq_true]
      exact ⟨by linarith, by linarith [hbk.2]⟩
    · simp only [↓reduceIte] at hs1
      have := (heps 1).2 hs1
      simp only [quadPt, h10, ↓reduceIte]
      exact ⟨by linarith [hbk.1], this⟩

private lemma exists_quad_of_mem_Icc {B : Box (Fin 2)} {x : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hxB : x ∈ Box.Icc B)
    (heps : ∀ k : Fin 2,
      (B.lower k < x k → B.lower k < x k - ε) ∧
      (x k < B.upper k → x k + ε < B.upper k)) :
    ∃ s : Bool × Bool, quadPt x ε s ∈ Box.Ioo B := by
  have h0 : ∃ b0 : Bool, if b0 then x 0 < B.upper 0 else B.lower 0 < x 0 := by
    by_cases h : x 0 < B.upper 0
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [B.lower_lt_upper 0]⟩
  have h1 : ∃ b1 : Bool, if b1 then x 1 < B.upper 1 else B.lower 1 < x 1 := by
    by_cases h : x 1 < B.upper 1
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [B.lower_lt_upper 1]⟩
  obtain ⟨b0, hb0⟩ := h0
  obtain ⟨b1, hb1⟩ := h1
  exact ⟨(b0, b1), quadPt_mem_Ioo_of_eps hε hxB heps hb0 hb1⟩

private lemma card_le_of_not_bdyVecs {P : Finset (Box (Fin 2))}
    (hdisj : (P : Set (Box (Fin 2))).PairwiseDisjoint (fun B ↦ Box.Ioo B))
    {x : Fin 2 → ℝ} (hnb0 : ¬ IsBoundaryVec (P : Set (Box (Fin 2))) x 0)
    (hnb1 : ¬ IsBoundaryVec (P : Set (Box (Fin 2))) x 1) :
    partitionNum (P : Set (Box (Fin 2))) x ≤ 1 := by
  classical
  rw [partitionNum_finset]
  let F := P.filter fun B ↦ x ∈ Box.Icc B
  have hIoo : ∀ B ∈ F, x ∈ Box.Ioo B := fun B hBF ↦ by
    obtain ⟨hBP, hxB⟩ := Finset.mem_filter.mp hBF
    refine mem_boxIoo_iff.mpr fun k ↦ ?_
    have hnb : ¬ IsBoundaryVec (P : Set (Box (Fin 2))) x k := by
      fin_cases k <;> assumption
    have hbi : boundaryIncidence B x k = 0 := by
      by_contra hne
      exact hnb ((isBoundaryVec_def _ _ _).mpr ⟨B, hBP, hxB, hne⟩)
    have hbk := mem_boxIcc_iff.mp hxB k
    have hne1 : x k ≠ B.lower k := by
      intro heq
      have : boundaryIncidence B x k = 1 := boundaryIncidence_eq_one_iff.mpr heq
      omega
    have hne2 : x k ≠ B.upper k := by
      intro heq
      have : boundaryIncidence B x k = -1 := boundaryIncidence_eq_neg_one_iff.mpr heq
      omega
    exact ⟨lt_of_le_of_ne hbk.1 (Ne.symm hne1), lt_of_le_of_ne hbk.2 hne2⟩
  refine Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ ↦ ?_
  by_contra hne
  exact Set.disjoint_left.mp
    (hdisj (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne)
    (hIoo B₁ hB₁) (hIoo B₂ hB₂)

private lemma card_le_two_of_not_bdyVec {P : Finset (Box (Fin 2))}
    (hdisj : (P : Set (Box (Fin 2))).PairwiseDisjoint (fun B ↦ Box.Ioo B))
    {x : Fin 2 → ℝ} {k : Fin 2} (hnb : ¬ IsBoundaryVec (P : Set (Box (Fin 2))) x k) :
    partitionNum (P : Set (Box (Fin 2))) x ≤ 2 := by
  classical
  rw [partitionNum_finset]
  let F := P.filter fun B ↦ x ∈ Box.Icc B
  obtain ⟨ε, hε, heps⟩ := exists_quadEps F x
  have hstrict : ∀ B ∈ F, B.lower k < x k ∧ x k < B.upper k := fun B hBF ↦ by
    obtain ⟨hBP, hxB⟩ := Finset.mem_filter.mp hBF
    have hbi : boundaryIncidence B x k = 0 := by
      by_contra hne; exact hnb ((isBoundaryVec_def _ _ _).mpr ⟨B, hBP, hxB, hne⟩)
    have hbk := mem_boxIcc_iff.mp hxB k
    have hne1 : x k ≠ B.lower k := fun heq ↦ by
      have : boundaryIncidence B x k = 1 := boundaryIncidence_eq_one_iff.mpr heq; omega
    have hne2 : x k ≠ B.upper k := fun heq ↦ by
      have : boundaryIncidence B x k = -1 := boundaryIncidence_eq_neg_one_iff.mpr heq; omega
    exact ⟨lt_of_le_of_ne hbk.1 (Ne.symm hne1), lt_of_le_of_ne hbk.2 hne2⟩
  have hex : ∀ B ∈ F, ∃ b : Bool,
      quadPt x ε (if k = 0 then (true, b) else (b, true)) ∈ Box.Ioo B := fun B hBF ↦ by
    have hxB := (Finset.mem_filter.mp hBF).2
    have hsk := hstrict B hBF
    fin_cases k
    · dsimp only at hsk ⊢
      have h1 : ∃ b : Bool, if b then x 1 < B.upper 1 else B.lower 1 < x 1 := by
        by_cases h : x 1 < B.upper 1
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by
            simp only [Bool.false_eq_true, ↓reduceIte]; linarith [B.lower_lt_upper 1]⟩
      obtain ⟨b, hb⟩ := h1
      exact ⟨b, quadPt_mem_Ioo_of_eps hε hxB (heps B hBF) (by simpa using hsk.2) hb⟩
    · dsimp only at hsk ⊢
      have h0 : ∃ b : Bool, if b then x 0 < B.upper 0 else B.lower 0 < x 0 := by
        by_cases h : x 0 < B.upper 0
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by
            simp only [Bool.false_eq_true, ↓reduceIte]; linarith [B.lower_lt_upper 0]⟩
      obtain ⟨b, hb⟩ := h0
      exact ⟨b, quadPt_mem_Ioo_of_eps hε hxB (heps B hBF) hb (by simpa using hsk.2)⟩
  let f : Box (Fin 2) → Bool := fun B ↦ if h : B ∈ F then (hex B h).choose else false
  have hinj : Set.InjOn f F := by
    intro B₁ hB₁ B₂ hB₂ hfeq
    by_contra hne
    have h1 := (hex B₁ hB₁).choose_spec
    have h2 := (hex B₂ hB₂).choose_spec
    have hf1 : f B₁ = (hex B₁ hB₁).choose := by simp [f, Finset.mem_coe.mp hB₁]
    have hf2 : f B₂ = (hex B₂ hB₂).choose := by simp [f, Finset.mem_coe.mp hB₂]
    have heqb : (hex B₁ hB₁).choose = (hex B₂ hB₂).choose := by rw [← hf1, ← hf2, hfeq]
    rw [heqb] at h1
    exact Set.disjoint_left.mp
      (hdisj (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne) h1 h2
  calc F.card = (F.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by decide

private lemma card_le_three_of_double_quad {P : Finset (Box (Fin 2))}
    (hdisj : (P : Set (Box (Fin 2))).PairwiseDisjoint (fun B ↦ Box.Ioo B))
    {x : Fin 2 → ℝ} {Bstar : Box (Fin 2)} (hBstarP : Bstar ∈ P) (hxBstar : x ∈ Box.Icc Bstar)
    (hspan : (Bstar.lower 0 < x 0 ∧ x 0 < Bstar.upper 0) ∨
      (Bstar.lower 1 < x 1 ∧ x 1 < Bstar.upper 1)) :
    partitionNum (P : Set (Box (Fin 2))) x ≤ 3 := by
  classical
  rw [partitionNum_finset]
  let F := P.filter fun B ↦ x ∈ Box.Icc B
  have hBstarF : Bstar ∈ F := Finset.mem_filter.mpr ⟨hBstarP, hxBstar⟩
  obtain ⟨ε, hε, heps⟩ := exists_quadEps F x
  have h2q : ∃ s₁ s₂ : Bool × Bool, s₁ ≠ s₂ ∧
      quadPt x ε s₁ ∈ Box.Ioo Bstar ∧ quadPt x ε s₂ ∈ Box.Ioo Bstar := by
    rcases hspan with h0 | h1
    · have hb1 : ∃ b1 : Bool, if b1 then x 1 < Bstar.upper 1 else Bstar.lower 1 < x 1 := by
        by_cases h : x 1 < Bstar.upper 1
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by
            simp only [Bool.false_eq_true, ↓reduceIte]; linarith [Bstar.lower_lt_upper 1]⟩
      obtain ⟨b1, hb1⟩ := hb1
      exact ⟨(false, b1), (true, b1), by simp,
        quadPt_mem_Ioo_of_eps hε hxBstar (heps Bstar hBstarF) (by simpa using h0.1) hb1,
        quadPt_mem_Ioo_of_eps hε hxBstar (heps Bstar hBstarF) (by simpa using h0.2) hb1⟩
    · have hb0 : ∃ b0 : Bool, if b0 then x 0 < Bstar.upper 0 else Bstar.lower 0 < x 0 := by
        by_cases h : x 0 < Bstar.upper 0
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by
            simp only [Bool.false_eq_true, ↓reduceIte]; linarith [Bstar.lower_lt_upper 0]⟩
      obtain ⟨b0, hb0⟩ := hb0
      exact ⟨(b0, false), (b0, true), by simp,
        quadPt_mem_Ioo_of_eps hε hxBstar (heps Bstar hBstarF) hb0 (by simpa using h1.1),
        quadPt_mem_Ioo_of_eps hε hxBstar (heps Bstar hBstarF) hb0 (by simpa using h1.2)⟩
  obtain ⟨s₁, s₂, hsne, hs₁, hs₂⟩ := h2q
  let f : Box (Fin 2) → Bool × Bool := fun B ↦
    if h : B ∈ F then (exists_quad_of_mem_Icc hε (Finset.mem_filter.mp h).2 (heps B h)).choose
    else (false, false)
  have hf_mem : ∀ B (hB : B ∈ F), quadPt x ε (f B) ∈ Box.Ioo B := fun B hB ↦ by
    simp only [f, hB, ↓reduceDIte]
    exact (exists_quad_of_mem_Icc hε (Finset.mem_filter.mp hB).2 (heps B hB)).choose_spec
  have hinj : Set.InjOn f (F.erase Bstar) := by
    intro B₁ hB₁ B₂ hB₂ hfeq
    have h1F := Finset.mem_of_mem_erase hB₁
    have h2F := Finset.mem_of_mem_erase hB₂
    by_contra hne
    have hm1 := hf_mem B₁ h1F
    have hm2 := hf_mem B₂ h2F
    rw [hfeq] at hm1
    exact Set.disjoint_left.mp
      (hdisj (Finset.mem_filter.mp h1F).1 (Finset.mem_filter.mp h2F).1 hne) hm1 hm2
  have hsub : (F.erase Bstar).image f ⊆
      ((Finset.univ : Finset (Bool × Bool)).erase s₁).erase s₂ := by
    intro s hs
    obtain ⟨B, hBe, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hBne, hBF⟩ := Finset.mem_erase.mp hBe
    have hBP := (Finset.mem_filter.mp hBF).1
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
      Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩⟩
    · exact Set.disjoint_left.mp (hdisj hBP hBstarP hBne) (heq ▸ hf_mem B hBF) hs₂
    · exact Set.disjoint_left.mp (hdisj hBP hBstarP hBne) (heq ▸ hf_mem B hBF) hs₁
  have hrem_card : (((Finset.univ : Finset (Bool × Bool)).erase s₁).erase s₂).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have herase_le : (F.erase Bstar).card ≤ 2 := by
    calc (F.erase Bstar).card = ((F.erase Bstar).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (((Finset.univ : Finset (Bool × Bool)).erase s₁).erase s₂).card :=
          Finset.card_le_card hsub
      _ = 2 := hrem_card
  have hadd := Finset.card_erase_add_one hBstarF
  change F.card ≤ 3
  omega

/-! ### 3. Vertical-Extension Construction and Proof of the 2D Extension Theorem -/

/-- **Section 5 Lemma and Theorem 1.3 (2D positive half)**:
for every 2-dimensional rectangle `R` and every finite collection `P₀` of pairwise disjoint
subrectangles of `R`, there exists a finite minimal locally regulated partition `P` of `R` with
`P₀ ⊆ P`. -/
theorem exists_isMinimalLocallyRegulated_superset_dim2
    (R : Box (Fin 2)) (P₀ : Finset (Box (Fin 2)))
    (hsub : ∀ Q ∈ P₀, Q ≤ R)
    (hdisj : (P₀ : Set (Box (Fin 2))).PairwiseDisjoint (fun Q ↦ Box.Icc Q)) :
    ∃ P : Finset (Box (Fin 2)), IsMinimalLocallyRegulated R P ∧ P₀ ⊆ P := by
  classical
  let X : Finset ℝ := {R.lower 0, R.upper 0} ∪ P₀.biUnion fun Q ↦ {Q.lower 0, Q.upper 0}
  have hRlX : R.lower 0 ∈ X := by simp [X]
  have hRuX : R.upper 0 ∈ X := by simp [X]
  have hX_bounds : ∀ t ∈ X, R.lower 0 ≤ t ∧ t ≤ R.upper 0 := fun t ht ↦ by
    simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion] at ht
    rcases ht with (rfl | rfl) | ⟨Q, hQ, rfl | rfl⟩
    · exact ⟨le_rfl, (R.lower_lt_upper 0).le⟩
    · exact ⟨(R.lower_lt_upper 0).le, le_rfl⟩
    · have hb := Box.le_iff_bounds.mp (hsub Q hQ)
      exact ⟨hb.1 0, (Q.lower_lt_upper 0).le.trans (hb.2 0)⟩
    · have hb := Box.le_iff_bounds.mp (hsub Q hQ)
      exact ⟨(hb.1 0).trans (Q.lower_lt_upper 0).le, hb.2 0⟩
  let spanBoxes : ℝ × ℝ → Finset (Box (Fin 2)) := fun p ↦
    P₀.filter fun Q ↦ Q.lower 0 ≤ p.1 ∧ p.2 ≤ Q.upper 0
  let Yset : ℝ × ℝ → Finset ℝ := fun p ↦
    {R.lower 1, R.upper 1} ∪ (spanBoxes p).biUnion fun Q ↦ {Q.lower 1, Q.upper 1}
  have hRlY : ∀ p, R.lower 1 ∈ Yset p := fun p ↦ by simp [Yset]
  have hRuY : ∀ p, R.upper 1 ∈ Yset p := fun p ↦ by simp [Yset]
  have hY_bounds : ∀ p, ∀ t ∈ Yset p, R.lower 1 ≤ t ∧ t ≤ R.upper 1 := fun p t ht ↦ by
    simp only [Yset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion] at ht
    rcases ht with (rfl | rfl) | ⟨Q, hQ, rfl | rfl⟩
    · exact ⟨le_rfl, (R.lower_lt_upper 1).le⟩
    · exact ⟨(R.lower_lt_upper 1).le, le_rfl⟩
    · have hb := Box.le_iff_bounds.mp (hsub Q (Finset.mem_filter.mp hQ).1)
      exact ⟨hb.1 1, (Q.lower_lt_upper 1).le.trans (hb.2 1)⟩
    · have hb := Box.le_iff_bounds.mp (hsub Q (Finset.mem_filter.mp hQ).1)
      exact ⟨(hb.1 1).trans (Q.lower_lt_upper 1).le, hb.2 1⟩
  let gapPairs : ℝ × ℝ → Finset (ℝ × ℝ) := fun p ↦
    (adjPairs (Yset p)).filter fun q ↦ ¬ ∃ Q ∈ spanBoxes p, Q.lower 1 ≤ q.1 ∧ q.2 ≤ Q.upper 1
  let mkOpt : (ℝ × ℝ) × (ℝ × ℝ) → Option (Box (Fin 2)) := fun pq ↦
    if h : pq.1.1 < pq.1.2 ∧ pq.2.1 < pq.2.2 then
      some (mkBox2 pq.1.1 pq.1.2 pq.2.1 pq.2.2 h.1 h.2)
    else none
  let gapBoxes : Finset (Box (Fin 2)) :=
    (adjPairs X).biUnion fun p ↦ (gapPairs p).biUnion fun q ↦ (mkOpt (p, q)).toFinset
  have hmem_gapBoxes : ∀ {B : Box (Fin 2)},
      B ∈ gapBoxes ↔ ∃ p ∈ adjPairs X, ∃ q ∈ gapPairs p,
        B.lower 0 = p.1 ∧ B.upper 0 = p.2 ∧ B.lower 1 = q.1 ∧ B.upper 1 = q.2 := by
    intro B
    constructor
    · intro hB
      simp only [gapBoxes, Finset.mem_biUnion] at hB
      obtain ⟨p, hp, q, hq, hmk⟩ := hB
      have hlt : p.1 < p.2 ∧ q.1 < q.2 :=
        ⟨(mem_adjPairs_iff.mp hp).2.2.1, (mem_adjPairs_iff.mp (Finset.mem_filter.mp hq).1).2.2.1⟩
      have hBeq : B = mkBox2 p.1 p.2 q.1 q.2 hlt.1 hlt.2 := by simpa [mkOpt, hlt] using hmk
      subst hBeq
      exact ⟨p, hp, q, hq, rfl, rfl, rfl, rfl⟩
    · rintro ⟨p, hp, q, hq, hl0, hu0, hl1, hu1⟩
      have hlt : p.1 < p.2 ∧ q.1 < q.2 :=
        ⟨(mem_adjPairs_iff.mp hp).2.2.1, (mem_adjPairs_iff.mp (Finset.mem_filter.mp hq).1).2.2.1⟩
      have hBeq : B = mkBox2 p.1 p.2 q.1 q.2 hlt.1 hlt.2 := box_ext2 hl0 hu0 hl1 hu1
      simp only [gapBoxes, Finset.mem_biUnion]
      refine ⟨p, hp, q, hq, ?_⟩
      simp [mkOpt, hlt, hBeq]
  let P : Finset (Box (Fin 2)) := P₀ ∪ gapBoxes
  have hP₀_sub : P₀ ⊆ P := Finset.subset_union_left
  have hcov : IsLocallyRegulatedCover R P := by
    rw [isLocallyRegulatedCover_def]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun B hB ↦ ?_
      rcases Finset.mem_union.mp hB with hB₀ | hBg
      · exact Box.le_iff_Icc.mp (hsub B hB₀)
      · obtain ⟨p, hp, q, hq, hl0, hu0, hl1, hu1⟩ := hmem_gapBoxes.mp hBg
        have hpX := mem_adjPairs_iff.mp hp
        have hqY := mem_adjPairs_iff.mp (Finset.mem_filter.mp hq).1
        refine Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩)
        · fin_cases k
          · exact hl0.symm ▸ (hX_bounds p.1 hpX.1).1
          · exact hl1.symm ▸ (hY_bounds p q.1 hqY.1).1
        · fin_cases k
          · exact hu0.symm ▸ (hX_bounds p.2 hpX.2.1).2
          · exact hu1.symm ▸ (hY_bounds p q.2 hqY.2.1).2
    · intro x hxR
      have hx0 := mem_boxIcc_iff.mp hxR 0
      have hx1 := mem_boxIcc_iff.mp hxR 1
      obtain ⟨p, hp, hxp⟩ := exists_mem_adjPairs_cover hRlX hRuX (R.lower_lt_upper 0) hx0
      obtain ⟨q, hq, hxq⟩ := exists_mem_adjPairs_cover (hRlY p) (hRuY p) (R.lower_lt_upper 1) hx1
      by_cases hexQ : ∃ Q ∈ spanBoxes p, Q.lower 1 ≤ q.1 ∧ q.2 ≤ Q.upper 1
      · obtain ⟨Q, hQspan, hQlo1, hQhi1⟩ := hexQ
        obtain ⟨hQP₀, hQlo0, hQhi0⟩ := Finset.mem_filter.mp hQspan
        refine Set.mem_biUnion (hP₀_sub hQP₀) (mem_boxIcc_iff.mpr fun k ↦ ?_)
        fin_cases k
        · exact ⟨hQlo0.trans hxp.1, hxp.2.trans hQhi0⟩
        · exact ⟨hQlo1.trans hxq.1, hxq.2.trans hQhi1⟩
      · have hqgap : q ∈ gapPairs p := Finset.mem_filter.mpr ⟨hq, hexQ⟩
        have hlt : p.1 < p.2 ∧ q.1 < q.2 :=
          ⟨(mem_adjPairs_iff.mp hp).2.2.1, (mem_adjPairs_iff.mp hq).2.2.1⟩
        let B := mkBox2 p.1 p.2 q.1 q.2 hlt.1 hlt.2
        have hBg : B ∈ gapBoxes := hmem_gapBoxes.mpr ⟨p, hp, q, hqgap, rfl, rfl, rfl, rfl⟩
        exact Set.mem_biUnion (Finset.mem_union_right _ hBg) (mem_boxIcc_mkBox2.mpr ⟨hxp, hxq⟩)
  have hdisjP : (P : Set (Box (Fin 2))).PairwiseDisjoint (fun B ↦ Box.Ioo B) := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hP₀_gap : ∀ (Q B : Box (Fin 2)), Q ∈ P₀ → B ∈ gapBoxes →
        z ∈ Box.Ioo Q → z ∈ Box.Ioo B → False := fun Q B hQ hB hzQ hzB ↦ by
      obtain ⟨p, hp, q, hq, hl0, hu0, hl1, hu1⟩ := hmem_gapBoxes.mp hB
      have hzQ0 := mem_boxIoo_iff.mp hzQ 0
      have hzQ1 := mem_boxIoo_iff.mp hzQ 1
      have hzB0 := mem_boxIoo_iff.mp hzB 0
      have hzB1 := mem_boxIoo_iff.mp hzB 1
      rw [hl0, hu0] at hzB0; rw [hl1, hu1] at hzB1
      have hQlo0X : Q.lower 0 ∈ X :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQ, by simp⟩)
      have hQhi0X : Q.upper 0 ∈ X :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQ, by simp⟩)
      have hspan0 : Q.lower 0 ≤ p.1 ∧ p.2 ≤ Q.upper 0 := by
        rcases adjPairs_span hp hQlo0X hQhi0X with h1 | h2 | h3
        · linarith [hzQ0.1, hzB0.2]
        · linarith [hzQ0.2, hzB0.1]
        · exact h3
      have hQspan : Q ∈ spanBoxes p := Finset.mem_filter.mpr ⟨hQ, hspan0⟩
      have hQlo1Y : Q.lower 1 ∈ Yset p :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQspan, by simp⟩)
      have hQhi1Y : Q.upper 1 ∈ Yset p :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQspan, by simp⟩)
      have hspan1 : Q.lower 1 ≤ q.1 ∧ q.2 ≤ Q.upper 1 := by
        rcases adjPairs_span (Finset.mem_filter.mp hq).1 hQlo1Y hQhi1Y with
          h1 | h2 | h3
        · linarith [hzQ1.1, hzB1.2]
        · linarith [hzQ1.2, hzB1.1]
        · exact h3
      exact (Finset.mem_filter.mp hq).2 ⟨Q, hQspan, hspan1⟩
    rcases Finset.mem_union.mp hB₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hB₂ with h₂ | h₂
    · exact Set.disjoint_left.mp (hdisj h₁ h₂ hne)
        (Box.Ioo_subset_Icc _ hz₁) (Box.Ioo_subset_Icc _ hz₂)
    · exact hP₀_gap B₁ B₂ h₁ h₂ hz₁ hz₂
    · exact hP₀_gap B₂ B₁ h₂ h₁ hz₂ hz₁
    · obtain ⟨p₁, hp₁, q₁, hq₁, hl0₁, hu0₁, hl1₁, hu1₁⟩ := hmem_gapBoxes.mp h₁
      obtain ⟨p₂, hp₂, q₂, hq₂, hl0₂, hu0₂, hl1₂, hu1₂⟩ := hmem_gapBoxes.mp h₂
      have hz10 := mem_boxIoo_iff.mp hz₁ 0; have hz20 := mem_boxIoo_iff.mp hz₂ 0
      have hz11 := mem_boxIoo_iff.mp hz₁ 1; have hz21 := mem_boxIoo_iff.mp hz₂ 1
      rw [hl0₁, hu0₁] at hz10; rw [hl0₂, hu0₂] at hz20
      rw [hl1₁, hu1₁] at hz11; rw [hl1₂, hu1₂] at hz21
      have hp_eq : p₁ = p₂ := by
        by_contra hpne
        rcases adjPairs_disjoint_or_eq hp₁ hp₂ hpne with hle | hle <;> linarith
      subst hp_eq
      have hq_eq : q₁ = q₂ := by
        by_contra hqne
        rcases adjPairs_disjoint_or_eq (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₂).1
          hqne with hle | hle <;> linarith
      subst hq_eq
      exact hne (box_ext2 (hl0₁.trans hl0₂.symm) (hu0₁.trans hu0₂.symm)
        (hl1₁.trans hl1₂.symm) (hu1₁.trans hu1₂.symm))
  have hpart : IsLocallyRegulatedPartition R P :=
    (isLocallyRegulatedPartition_def R P).mpr ⟨hcov, hdisjP⟩
  refine ⟨P, (isMinimalLocallyRegulated_def R P).mpr ⟨hpart, fun x hxR ↦ ?_⟩, hP₀_sub⟩
  have hlb := boundaryRank_add_one_le_partitionNum_of_isLocallyRegulatedPartition hpart hxR
  have hxR0 := mem_boxIoo_iff.mp hxR 0
  have hxR1 := mem_boxIoo_iff.mp hxR 1
  by_cases hb0 : IsBoundaryVec (P : Set (Box (Fin 2))) x 0
  · by_cases hb1 : IsBoundaryVec (P : Set (Box (Fin 2))) x 1
    · have hbr2 : boundaryRank (P : Set (Box (Fin 2))) x = 2 := by
        rw [boundaryRank_def]
        have heq : boundaryVecs (P : Set (Box (Fin 2))) x = Finset.univ := by
          ext k; simp only [mem_boundaryVecs_iff, Finset.mem_univ, iff_true]
          fin_cases k <;> assumption
        rw [heq]; decide
      obtain ⟨B₁, hB₁P, hxB₁, hbi₁⟩ := (isBoundaryVec_def _ _ _).mp hb1
      have hx1_end : x 1 = B₁.lower 1 ∨ x 1 = B₁.upper 1 := by
        rcases boundaryIncidence_mem_sign B₁ x 1 with h | h | h
        · exact absurd h hbi₁
        · exact Or.inl (boundaryIncidence_eq_one_iff.mp h)
        · exact Or.inr (boundaryIncidence_eq_neg_one_iff.mp h)
      have hexQ : ∃ Q ∈ P₀, x ∈ Box.Icc Q := by
        rcases Finset.mem_union.mp hB₁P with hB₁₀ | hB₁g
        · exact ⟨B₁, hB₁₀, hxB₁⟩
        · obtain ⟨p, hp, q, hq, hl0, hu0, hl1, hu1⟩ := hmem_gapBoxes.mp hB₁g
          have hqY := mem_adjPairs_iff.mp (Finset.mem_filter.mp hq).1
          have hx1Y : x 1 ∈ Yset p := by
            rcases hx1_end with heq | heq
            · rw [heq, hl1]; exact hqY.1
            · rw [heq, hu1]; exact hqY.2.1
          simp only [Yset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_biUnion] at hx1Y
          rcases hx1Y with (heq | heq) | ⟨Q, hQspan, heq | heq⟩
          · linarith [hxR1.1]
          · linarith [hxR1.2]
          · obtain ⟨hQP₀, hQlo0, hQhi0⟩ := Finset.mem_filter.mp hQspan
            have hxB10 := mem_boxIcc_iff.mp hxB₁ 0
            rw [hl0, hu0] at hxB10
            refine ⟨Q, hQP₀, mem_boxIcc_iff.mpr fun k ↦ ?_⟩
            fin_cases k
            · exact ⟨hQlo0.trans hxB10.1, hxB10.2.trans hQhi0⟩
            · exact ⟨heq.ge, heq.le.trans (Q.lower_lt_upper 1).le⟩
          · obtain ⟨hQP₀, hQlo0, hQhi0⟩ := Finset.mem_filter.mp hQspan
            have hxB10 := mem_boxIcc_iff.mp hxB₁ 0
            rw [hl0, hu0] at hxB10
            refine ⟨Q, hQP₀, mem_boxIcc_iff.mpr fun k ↦ ?_⟩
            fin_cases k
            · exact ⟨hQlo0.trans hxB10.1, hxB10.2.trans hQhi0⟩
            · exact ⟨(Q.lower_lt_upper 1).le.trans heq.ge, heq.le⟩
      obtain ⟨Q, hQP₀, hxQ⟩ := hexQ
      have hxQ0 := mem_boxIcc_iff.mp hxQ 0
      have hnu_le3 : partitionNum (P : Set (Box (Fin 2))) x ≤ 3 := by
        by_cases hmid0 : Q.lower 0 < x 0 ∧ x 0 < Q.upper 0
        · exact card_le_three_of_double_quad hdisjP (hP₀_sub hQP₀) hxQ (Or.inl hmid0)
        · have hx0_end : x 0 = Q.lower 0 ∨ x 0 = Q.upper 0 := by
            by_contra h; push Not at h
            exact hmid0 ⟨lt_of_le_of_ne hxQ0.1 (Ne.symm h.1), lt_of_le_of_ne hxQ0.2 h.2⟩
          have hx0X : x 0 ∈ X := by
            simp only [X, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
              Finset.mem_singleton]
            exact Or.inr ⟨Q, hQP₀, hx0_end⟩
          have hside_gap : ∀ (p : ℝ × ℝ), p ∈ adjPairs X → x 0 ∈ Set.Icc p.1 p.2 →
              (p.2 = Q.lower 0 ∨ p.1 = Q.upper 0) →
              partitionNum (P : Set (Box (Fin 2))) x ≤ 3 := fun p hp hxp haway ↦ by
            have hnoQ' : ∀ Q' ∈ spanBoxes p, x 1 ∉ Set.Icc (Q'.lower 1) (Q'.upper 1) := by
              intro Q' hQ'span hx1Q'
              obtain ⟨hQ'P₀, hQ'lo0, hQ'hi0⟩ := Finset.mem_filter.mp hQ'span
              have hxQ' : x ∈ Box.Icc Q' := mem_boxIcc_iff.mpr fun k ↦ by
                fin_cases k
                · exact ⟨hQ'lo0.trans hxp.1, hxp.2.trans hQ'hi0⟩
                · exact hx1Q'
              have hQ'ne : Q' ≠ Q := by
                intro hEq; subst hEq
                have hplt := (mem_adjPairs_iff.mp hp).2.2.1
                rcases haway with hlo | hhi <;> linarith
              exact Set.disjoint_left.mp (hdisj hQ'P₀ hQP₀ hQ'ne) hxQ' hxQ
            have hx1_notY : x 1 ∉ Yset p := by
              intro hmem
              simp only [Yset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_biUnion] at hmem
              rcases hmem with (heq | heq) | ⟨Q', hQ'span, heq | heq⟩
              · linarith [hxR1.1]
              · linarith [hxR1.2]
              · exact hnoQ' Q' hQ'span ⟨heq.ge, heq.le.trans (Q'.lower_lt_upper 1).le⟩
              · exact hnoQ' Q' hQ'span ⟨(Q'.lower_lt_upper 1).le.trans heq.ge, heq.le⟩
            obtain ⟨q, hq, hxq⟩ :=
              exists_mem_adjPairs_cover (hRlY p) (hRuY p) (R.lower_lt_upper 1)
                ⟨hxR1.1.le, hxR1.2.le⟩
            have hqY := mem_adjPairs_iff.mp hq
            have hqgap : q ∈ gapPairs p := Finset.mem_filter.mpr ⟨hq, fun ⟨Q', hQ'span, h1, h2⟩ ↦
              hnoQ' Q' hQ'span ⟨h1.trans hxq.1, hxq.2.trans h2⟩⟩
            have hlt : p.1 < p.2 ∧ q.1 < q.2 := ⟨(mem_adjPairs_iff.mp hp).2.2.1, hqY.2.2.1⟩
            let Bstar := mkBox2 p.1 p.2 q.1 q.2 hlt.1 hlt.2
            have hBstarP : Bstar ∈ P := Finset.mem_union_right _
              (hmem_gapBoxes.mpr ⟨p, hp, q, hqgap, rfl, rfl, rfl, rfl⟩)
            have hxBstar : x ∈ Box.Icc Bstar := mem_boxIcc_mkBox2.mpr ⟨hxp, hxq⟩
            have hmid1 : Bstar.lower 1 < x 1 ∧ x 1 < Bstar.upper 1 := by
              rw [mkBox2_lower_1, mkBox2_upper_1]
              exact ⟨lt_of_le_of_ne hxq.1 fun h ↦ hx1_notY (h ▸ hqY.1),
                lt_of_le_of_ne hxq.2 fun h ↦ hx1_notY (h.symm ▸ hqY.2.1)⟩
            exact card_le_three_of_double_quad hdisjP hBstarP hxBstar (Or.inr hmid1)
          rcases hx0_end with heq | heq
          · obtain ⟨a, ha⟩ := exists_mem_adjPairs_left hRlX hx0X hxR0.1
            exact hside_gap (a, x 0) ha ⟨(mem_adjPairs_iff.mp ha).2.2.1.le, le_rfl⟩ (Or.inl heq)
          · obtain ⟨b, hb⟩ := exists_mem_adjPairs_right hx0X hRuX hxR0.2
            exact hside_gap (x 0, b) hb ⟨le_rfl, (mem_adjPairs_iff.mp hb).2.2.1.le⟩ (Or.inr heq)
      omega
    · have hbr1 : boundaryRank (P : Set (Box (Fin 2))) x = 1 := by
        rw [boundaryRank_def]
        have heq : boundaryVecs (P : Set (Box (Fin 2))) x = {0} := by
          ext k; simp only [mem_boundaryVecs_iff, Finset.mem_singleton]
          fin_cases k
          · simpa using hb0
          · simp [hb1]
        rw [heq]; rfl
      have hle2 := card_le_two_of_not_bdyVec hdisjP hb1
      omega
  · by_cases hb1 : IsBoundaryVec (P : Set (Box (Fin 2))) x 1
    · have hbr1 : boundaryRank (P : Set (Box (Fin 2))) x = 1 := by
        rw [boundaryRank_def]
        have heq : boundaryVecs (P : Set (Box (Fin 2))) x = {1} := by
          ext k; simp only [mem_boundaryVecs_iff, Finset.mem_singleton]
          fin_cases k
          · simp [hb0]
          · simpa using hb1
        rw [heq]; rfl
      have hle2 := card_le_two_of_not_bdyVec hdisjP hb0
      omega
    · have hbr0 : boundaryRank (P : Set (Box (Fin 2))) x = 0 := by
        rw [boundaryRank_def]
        have heq : boundaryVecs (P : Set (Box (Fin 2))) x = ∅ := by
          ext k; simp only [mem_boundaryVecs_iff, Finset.notMem_empty, iff_false]
          fin_cases k <;> assumption
        rw [heq]; rfl
      have hle1 := card_le_of_not_bdyVecs hdisjP hb0 hb1
      omega

end LocalExtension2D

end Papers.arxiv_2603_04693
