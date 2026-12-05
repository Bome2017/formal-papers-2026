module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   "Induced paths and cycles in factor graphs of split graphs", arXiv:2603.14061,
   https://arxiv.org/abs/2603.14061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2603_14061.DiameterBound

import Mathlib.Algebra.BigOperators.Fin

/-!
# Sharpness of the Factor-Graph Diameter Bound

This module formalizes the sharpness construction at the end of Section 4 of Schvöllner and Pastine
(`arXiv:2603.14061`), constructing for every `n ≥ 1` an explicit finite split graph `sharpGraph n`
with 2-switch degree `n` whose factor graph is a path of length `⌈(n + 1) / 2⌉ = (n + 2) / 2`
achieving the upper bound of `factorSimpleGraph_diam_le_ceil`. It also establishes equivalence with
the inductive construction in the paper and provides concrete counterexamples on `sharpGraph 6` and
`sharpGraph 1` demonstrating the indexing and base-case boundary errata in the published
multiplicity list.

## Main declarations

- `Papers.arxiv_2603_14061.sharpKSize`, `Papers.arxiv_2603_14061.sharpISize`,
  `Papers.arxiv_2603_14061.SharpVert`, `Papers.arxiv_2603_14061.sharpK`,
  `Papers.arxiv_2603_14061.sharpI`, `Papers.arxiv_2603_14061.sharpCrossAdj`,
  `Papers.arxiv_2603_14061.sharpGraph`,
  `Papers.arxiv_2603_14061.sharpGraph_isSplitPartition`: explicit split graph family `S_n`
  with split partition `(K^{(n)}, I_n)`.
- `Papers.arxiv_2603_14061.sharpGraph_sigma_succ`,
  `Papers.arxiv_2603_14061.sharpGraph_sigma_eq_zero_of_nonadj`: exact edge multiplicities along
  and off the path in `Φ(S_n)`.
- `Papers.arxiv_2603_14061.sharpFactorIso`,
  `Papers.arxiv_2603_14061.sharpGraph_factor_connected`,
  `Papers.arxiv_2603_14061.sharpGraph_factor_diam`,
  `Papers.arxiv_2603_14061.sharpGraph_factor_diam_ceil`,
  `Papers.arxiv_2603_14061.sharpGraph_twoSwitchDegree`: isomorphism of `Φ(S_n)` with
  `SimpleGraph.pathGraph ((n + 2) / 2 + 1)`, exact diameter `(n + 2) / 2 = ⌈(n + 1) / 2⌉`, and
  exact 2-switch degree `n`.
- `Papers.arxiv_2603_14061.sharpStepEmb`,
  `Papers.arxiv_2603_14061.sharpGraph_inductive_step_even`,
  `Papers.arxiv_2603_14061.sharpGraph_inductive_step_odd`: verification that `sharpGraph (n + 1)`
  realizes the paper's inductive step from `sharpGraph n` for even `n ≥ 2` and odd `n ≥ 3`.
- `Papers.arxiv_2603_14061.diam_deg_bound_sharp`: repaired sharpness theorem for all `n ≥ 1`.
- `Papers.arxiv_2603_14061.sharpGraph_six_erratum_counterexample`,
  `Papers.arxiv_2603_14061.sharpGraph_one_erratum_counterexample`: counterexamples refuting the
  literal index `n - 2` in item (2), the index `n - 1, n` in items (3)–(4), and `n = 1` in
  item (3) of the published sharpness multiplicity list.

## Source correspondence

Compiled source (`arXiv:2603.14061`):
`Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex`, Section 4 sharpness
construction following `\label{diam_deg_bound}` (lines 472--495):

- Base constructions `S₁`, `S₂`: `sharpGraph 1`, `sharpGraph 2`, `sharpFactorIso`,
  `sharpGraph_twoSwitchDegree`, `sharpGraph_sigma_succ`.
- Inductive steps `n = 2k - 2` (`k ≥ 2`) and `n = 2k - 1` (`k ≥ 2`): `sharpStepEmb`,
  `sharpGraph_inductive_step_even`, `sharpGraph_inductive_step_odd`.
- Sharpness conditions (1)--(4) and diameter realization: `sharpGraph_factor_connected`,
  `sharpGraph_factor_diam_ceil`, `diam_deg_bound_sharp`.

## Formalization Notes

- In Section 4 of `arXiv:2603.14061`, items (2)–(4) of the sharpness list write `n - 2` and
  `n - 1, n` where the path `Φ(S_n)` has length `k = ⌈(n + 1) / 2⌉` (`k + 1` vertices in `I_n`),
  so the internal edges are `2 ≤ i ≤ k - 1` and the final edge is `σ_{k, k + 1}`; moreover at
  `n = 1` (`k = 1`, `n` odd), the unique edge is `(y_1, y_2)` with `σ_{1, 2} = 1 ≠ 2`, so the
  odd terminal multiplicity `σ_{k, k + 1} = 2` requires `n ≥ 3`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Set
open scoped Sym2

namespace Papers.arxiv_2603_14061

section SharpGraphDef

/-- Clique size `|K^{(n)}| = (n + 1) / 2 + 1` of the sharpness split graph `S_n`. -/
def sharpKSize (n : ℕ) : ℕ := (n + 1) / 2 + 1

/-- Definitional expansion of `sharpKSize`. -/
theorem sharpKSize_def (n : ℕ) : sharpKSize n = (n + 1) / 2 + 1 := rfl

/-- Independent-set size `|I_n| = (n + 2) / 2 + 1` of the sharpness split graph `S_n`. -/
def sharpISize (n : ℕ) : ℕ := (n + 2) / 2 + 1

/-- Definitional expansion of `sharpISize`. -/
theorem sharpISize_def (n : ℕ) : sharpISize n = (n + 2) / 2 + 1 := rfl

/-- Vertex type `Fin (sharpKSize n) ⊕ Fin (sharpISize n)` of the sharpness split graph `S_n`. -/
abbrev SharpVert (n : ℕ) := Fin (sharpKSize n) ⊕ Fin (sharpISize n)

/-- Clique part `K^{(n)}` of `SharpVert n`. -/
def sharpK (n : ℕ) : Set (SharpVert n) := Set.range Sum.inl

/-- Definitional expansion of `sharpK`. -/
theorem sharpK_def (n : ℕ) : sharpK n = Set.range Sum.inl := rfl

/-- Independent-set part `I_n` of `SharpVert n`. -/
def sharpI (n : ℕ) : Set (SharpVert n) := Set.range Sum.inr

/-- Definitional expansion of `sharpI`. -/
theorem sharpI_def (n : ℕ) : sharpI n = Set.range Sum.inr := rfl

/-- Decidable membership instance for the clique part `sharpK n`. -/
instance instDecidablePredSharpK (n : ℕ) : DecidablePred (· ∈ sharpK n) := fun
  | .inl _ => isTrue ⟨_, rfl⟩
  | .inr _ => isFalse (by rintro ⟨_, h⟩; cases h)

/-- Decidable membership instance for the independent part `sharpI n`. -/
instance instDecidablePredSharpI (n : ℕ) : DecidablePred (· ∈ sharpI n) := fun
  | .inl _ => isFalse (by rintro ⟨_, h⟩; cases h)
  | .inr _ => isTrue ⟨_, rfl⟩

/-- Cross-adjacency predicate between independent vertex `i` and clique vertex `j` in `S_n`. -/
def sharpCrossAdj (n : ℕ) (i : Fin (sharpISize n)) (j : Fin (sharpKSize n)) : Prop :=
  if i.val = 0 then j.val = 0
  else if i.val = 1 then j.val = 1
  else j.val ≤ i.val - 2 ∨ (¬ (Even n ∧ i.val = (n + 2) / 2) ∧ j.val = i.val)

/-- Definitional expansion of `sharpCrossAdj`. -/
theorem sharpCrossAdj_def (n : ℕ) (i : Fin (sharpISize n)) (j : Fin (sharpKSize n)) :
    sharpCrossAdj n i j =
      (if i.val = 0 then j.val = 0
      else if i.val = 1 then j.val = 1
      else j.val ≤ i.val - 2 ∨ (¬ (Even n ∧ i.val = (n + 2) / 2) ∧ j.val = i.val)) := rfl

/-- Decidable instance for the cross-adjacency predicate `sharpCrossAdj`. -/
instance instDecidableSharpCrossAdj (n : ℕ) (i : Fin (sharpISize n)) (j : Fin (sharpKSize n)) :
    Decidable (sharpCrossAdj n i j) :=
  have : Decidable (Even n) := decidable_of_iff (2 ∣ n) even_iff_two_dvd.symm
  inferInstanceAs (Decidable (if i.val = 0 then j.val = 0
    else if i.val = 1 then j.val = 1
    else j.val ≤ i.val - 2 ∨ (¬ (Even n ∧ i.val = (n + 2) / 2) ∧ j.val = i.val)))

/-- Explicit split graph `S_n` realizing the sharpness construction for the diameter bound. -/
def sharpGraph (n : ℕ) : SimpleGraph (SharpVert n) where
  Adj u v := match u, v with
    | .inl j₁, .inl j₂ => j₁ ≠ j₂
    | .inr i, .inl j => sharpCrossAdj n i j
    | .inl j, .inr i => sharpCrossAdj n i j
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with j₁ | i₁ <;> rcases v with j₂ | i₂
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with j | i
    · exact h rfl
    · exact h⟩

/-- Decidable adjacency instance for `sharpGraph n`. -/
instance instDecidableRelSharpGraph (n : ℕ) : DecidableRel (sharpGraph n).Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable (_ ≠ _))
  | .inr i, .inl j => instDecidableSharpCrossAdj n i j
  | .inl j, .inr i => instDecidableSharpCrossAdj n i j
  | .inr _, .inr _ => isFalse id

/-- Adjacency between two clique vertices in `sharpGraph n`. -/
@[simp, grind =]
theorem sharpGraph_adj_inl_inl (n : ℕ) (j₁ j₂ : Fin (sharpKSize n)) :
    (sharpGraph n).Adj (.inl j₁) (.inl j₂) ↔ j₁ ≠ j₂ := Iff.rfl

/-- Adjacency between an independent vertex and a clique vertex in `sharpGraph n`. -/
@[simp, grind =]
theorem sharpGraph_adj_inr_inl (n : ℕ) (i : Fin (sharpISize n)) (j : Fin (sharpKSize n)) :
    (sharpGraph n).Adj (.inr i) (.inl j) ↔ sharpCrossAdj n i j := Iff.rfl

/-- Adjacency between a clique vertex and an independent vertex in `sharpGraph n`. -/
@[simp, grind =]
theorem sharpGraph_adj_inl_inr (n : ℕ) (j : Fin (sharpKSize n)) (i : Fin (sharpISize n)) :
    (sharpGraph n).Adj (.inl j) (.inr i) ↔ sharpCrossAdj n i j := Iff.rfl

/-- Two independent vertices in `sharpGraph n` are never adjacent. -/
@[simp, grind =]
theorem sharpGraph_adj_inr_inr (n : ℕ) (i₁ i₂ : Fin (sharpISize n)) :
    (sharpGraph n).Adj (.inr i₁) (.inr i₂) ↔ False := Iff.rfl

/-- `(sharpK n, sharpI n)` is a split partition of `sharpGraph n`. -/
theorem sharpGraph_isSplitPartition (n : ℕ) :
    (sharpGraph n).IsSplitPartition (sharpK n) (sharpI n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨i, h⟩
    cases h
  · ext x
    rcases x with j | i <;> simp [sharpK, sharpI]
  · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    exact fun h ↦ hne (congrArg Sum.inl h)
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ _ hadj
    exact hadj

end SharpGraphDef

section MultiplicitiesAndIso

private lemma fin_sharpISize_card (n : ℕ) : Fintype.card ↑(sharpI n) = sharpISize n := by
  let e : Fin (sharpISize n) ≃ ↑(sharpI n) :=
    Equiv.ofInjective (Sum.inr : Fin (sharpISize n) → SharpVert n) Sum.inr_injective
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

private lemma mem_neighborSet_inr_iff (n : ℕ) (i : Fin (sharpISize n)) (v : SharpVert n) :
    v ∈ (sharpGraph n).neighborSet (.inr i) ↔
      ∃ j : Fin (sharpKSize n), v = .inl j ∧ sharpCrossAdj n i j := by
  rcases v with j | i'
  · simp [SimpleGraph.mem_neighborSet]
  · simp [SimpleGraph.mem_neighborSet]

private lemma sharpGraph_neighborSet_inr_sdiff_succ (n : ℕ)
    (m : ℕ) (hm : m < (n + 2) / 2) :
    let i₀ : Fin (sharpISize n) := ⟨m, by unfold sharpISize; omega⟩
    let i₁ : Fin (sharpISize n) := ⟨m + 1, by unfold sharpISize; omega⟩
    (sharpGraph n).neighborSet (.inr i₀) \ (sharpGraph n).neighborSet (.inr i₁) =
      {.inl ⟨m, by unfold sharpKSize; omega⟩} := by
  intro i₀ i₁
  let ji : Fin (sharpKSize n) := ⟨m, by unfold sharpKSize; omega⟩
  ext v
  simp only [Set.mem_sdiff, mem_neighborSet_inr_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, rfl, h1⟩, h2⟩
    congr 1
    ext
    dsimp [ji]
    rw [sharpCrossAdj_def] at h1
    dsimp only [i₀] at h1
    split_ifs at h1 with hm0 hm1
    · omega
    · omega
    · rcases h1 with hle | ⟨-, heq⟩
      · exfalso
        apply h2
        refine ⟨j, rfl, ?_⟩
        rw [sharpCrossAdj_def]
        have hs0 : i₁.val ≠ 0 := by simp [i₁]
        have hs1 : i₁.val ≠ 1 := by simp [i₁]; omega
        simp only [hs0, ↓reduceIte, hs1]
        exact .inl (by simp [i₁]; omega)
      · exact heq
  · rintro rfl
    refine ⟨⟨ji, rfl, ?_⟩, ?_⟩
    · rw [sharpCrossAdj_def]
      dsimp only [i₀, ji]
      split_ifs with hm0 hm1
      · exact hm0
      · exact hm1
      · right
        refine ⟨?_, rfl⟩
        intro ⟨_, heq⟩
        exact absurd heq (Nat.ne_of_lt hm)
    · rintro ⟨j, heq, hs⟩
      have hjeq : j = ji := (Sum.inl.inj heq).symm
      subst hjeq
      rw [sharpCrossAdj_def] at hs
      dsimp only [i₁, ji] at hs
      split_ifs at hs with hs0 hs1 <;> omega

private lemma sharpGraph_neighborSet_succ_sdiff_inr_of_zero (n : ℕ) (hn : 1 ≤ n) :
    let i₀ : Fin (sharpISize n) := ⟨0, by unfold sharpISize; omega⟩
    let i₁ : Fin (sharpISize n) := ⟨1, by unfold sharpISize; omega⟩
    (sharpGraph n).neighborSet (.inr i₁) \ (sharpGraph n).neighborSet (.inr i₀) =
      {.inl ⟨1, by unfold sharpKSize; omega⟩} := by
  intro i₀ i₁
  let j1 : Fin (sharpKSize n) := ⟨1, by unfold sharpKSize; omega⟩
  ext v
  simp only [Set.mem_sdiff, mem_neighborSet_inr_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, rfl, hs⟩, -⟩
    congr 1
    ext
    rw [sharpCrossAdj_def] at hs
    have hs1 : i₁.val = 1 := rfl
    simp only [hs1] at hs
    exact hs
  · rintro rfl
    refine ⟨⟨j1, rfl, ?_⟩, ?_⟩
    · rw [sharpCrossAdj_def]
      simp [i₁, j1]
    · rintro ⟨j, heq, hc⟩
      have hj : j = j1 := (Sum.inl.inj heq).symm
      subst hj
      rw [sharpCrossAdj_def] at hc
      simp [i₀, j1] at hc

private lemma not_sharpCrossAdj_pred (n m : ℕ) (hm1 : 1 ≤ m) (hm : m < (n + 2) / 2)
    {j : Fin (sharpKSize n)} (hj : j.val = m - 1 ∨ j.val = m + 1) :
    ¬ sharpCrossAdj n ⟨m, by unfold sharpISize; omega⟩ j := by
  rw [sharpCrossAdj_def]
  dsimp only
  split_ifs <;> omega

private lemma sharpGraph_neighborSet_succ_sdiff_inr_of_even_last (n : ℕ)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m < (n + 2) / 2)
    (heven : Even n ∧ m + 1 = (n + 2) / 2) :
    let i₀ : Fin (sharpISize n) := ⟨m, by unfold sharpISize; omega⟩
    let i₁ : Fin (sharpISize n) := ⟨m + 1, by unfold sharpISize; omega⟩
    (sharpGraph n).neighborSet (.inr i₁) \ (sharpGraph n).neighborSet (.inr i₀) =
      {.inl ⟨m - 1, by unfold sharpKSize; omega⟩} := by
  intro i₀ i₁
  let jlo : Fin (sharpKSize n) := ⟨m - 1, by unfold sharpKSize; omega⟩
  ext v
  simp only [Set.mem_sdiff, mem_neighborSet_inr_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, rfl, hs⟩, hc⟩
    congr 1
    ext
    dsimp [jlo]
    rw [sharpCrossAdj_def] at hs
    have hs0 : i₁.val ≠ 0 := by simp [i₁]
    have hs1 : i₁.val ≠ 1 := by simp [i₁]; omega
    simp only [hs0, ↓reduceIte, hs1, i₁] at hs
    rcases hs with hle | ⟨hnot, -⟩
    · by_cases h1 : m = 1
      · omega
      · have hc_not : ¬ j.val ≤ m - 2 := fun hle' ↦ by
          apply hc
          refine ⟨j, rfl, ?_⟩
          rw [sharpCrossAdj_def]
          have hc0 : i₀.val ≠ 0 := by simp [i₀]; omega
          have hc1 : i₀.val ≠ 1 := by simp [i₀]; omega
          simp only [hc0, ↓reduceIte, hc1, i₀]
          exact .inl hle'
        omega
    · exact absurd heven hnot
  · rintro rfl
    refine ⟨⟨jlo, rfl, ?_⟩, ?_⟩
    · rw [sharpCrossAdj_def]
      have hs0 : i₁.val ≠ 0 := by simp [i₁]
      have hs1 : i₁.val ≠ 1 := by simp [i₁]; omega
      simp only [hs0, ↓reduceIte, hs1, i₁, jlo]
      exact .inl (by omega)
    · rintro ⟨j, heq, hc⟩
      have hj : j = jlo := (Sum.inl.inj heq).symm
      subst hj
      exact not_sharpCrossAdj_pred n m hm1 hm (.inl rfl) hc

private lemma succ_lt_sharpKSize_of_not_even_last (n m : ℕ) (hm : m < (n + 2) / 2)
    (hnot : ¬ (Even n ∧ m + 1 = (n + 2) / 2)) :
    m + 1 < sharpKSize n := by
  unfold sharpKSize
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : Even n := ⟨k, hk⟩
    have hne : m + 1 ≠ (n + 2) / 2 := fun h ↦ hnot ⟨he, h⟩
    omega
  · omega

private lemma sharpGraph_neighborSet_succ_sdiff_inr_of_not_even_last (n m : ℕ)
    (hm1 : 1 ≤ m) (hm : m < (n + 2) / 2)
    (hnot : ¬ (Even n ∧ m + 1 = (n + 2) / 2)) :
    let i₀ : Fin (sharpISize n) := ⟨m, by unfold sharpISize; omega⟩
    let i₁ : Fin (sharpISize n) := ⟨m + 1, by unfold sharpISize; omega⟩
    (sharpGraph n).neighborSet (.inr i₁) \ (sharpGraph n).neighborSet (.inr i₀) =
      {.inl ⟨m - 1, by unfold sharpKSize; omega⟩,
       .inl ⟨m + 1, succ_lt_sharpKSize_of_not_even_last n m hm hnot⟩} := by
  intro i₀ i₁
  let jlo : Fin (sharpKSize n) := ⟨m - 1, by unfold sharpKSize; omega⟩
  let jhi : Fin (sharpKSize n) := ⟨m + 1, succ_lt_sharpKSize_of_not_even_last n m hm hnot⟩
  ext v
  simp only [Set.mem_sdiff, mem_neighborSet_inr_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, rfl, hs⟩, hc⟩
    rw [sharpCrossAdj_def] at hs
    have hs0 : i₁.val ≠ 0 := by simp [i₁]
    have hs1 : i₁.val ≠ 1 := by simp [i₁]; omega
    simp only [hs0, ↓reduceIte, hs1, i₁] at hs
    rcases hs with hle | ⟨-, heq⟩
    · left
      congr 1
      ext
      dsimp [jlo]
      by_cases h1 : m = 1
      · omega
      · have hc_not : ¬ j.val ≤ m - 2 := fun hle' ↦ by
          apply hc
          refine ⟨j, rfl, ?_⟩
          rw [sharpCrossAdj_def]
          have hc0 : i₀.val ≠ 0 := by simp [i₀]; omega
          have hc1 : i₀.val ≠ 1 := by simp [i₀]; omega
          simp [i₀, hc0, hc1, hle']
        omega
    · right
      congr 1
      exact Fin.ext heq
  · rintro (rfl | rfl)
    · refine ⟨⟨jlo, rfl, ?_⟩, ?_⟩
      · rw [sharpCrossAdj_def]
        have hs0 : i₁.val ≠ 0 := by simp [i₁]
        have hs1 : i₁.val ≠ 1 := by simp [i₁]; omega
        simp only [hs0, ↓reduceIte, hs1, i₁, jlo]
        exact .inl (by omega)
      · rintro ⟨j, heq, hc⟩
        have hj : j = jlo := (Sum.inl.inj heq).symm
        subst hj
        exact not_sharpCrossAdj_pred n m hm1 hm (.inl rfl) hc
    · refine ⟨⟨jhi, rfl, ?_⟩, ?_⟩
      · rw [sharpCrossAdj_def]
        have hs0 : i₁.val ≠ 0 := by simp [i₁]
        have hs1 : i₁.val ≠ 1 := by simp [i₁]; omega
        simp only [hs0, ↓reduceIte, hs1, i₁, jhi]
        exact .inr ⟨hnot, trivial⟩
      · rintro ⟨j, heq, hc⟩
        have hj : j = jhi := (Sum.inl.inj heq).symm
        subst hj
        exact not_sharpCrossAdj_pred n m hm1 hm (.inr rfl) hc

private lemma sharpGraph_sigma_inr_succ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m < (n + 2) / 2) :
    let i₀ : Fin (sharpISize n) := ⟨m, by unfold sharpISize; omega⟩
    let i₁ : Fin (sharpISize n) := ⟨m + 1, by unfold sharpISize; omega⟩
    (m = 0 →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i₀) (.inr i₁) = 1) ∧
    (1 ≤ m → m + 1 < (n + 2) / 2 →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i₀) (.inr i₁) = 2) ∧
    (m + 1 = (n + 2) / 2 → 2 ≤ n → Even n →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i₀) (.inr i₁) = 1) ∧
    (m + 1 = (n + 2) / 2 → 3 ≤ n → Odd n →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i₀) (.inr i₁) = 2) := by
  intro i₀ i₁
  have hi₀ : (.inr i₀ : SharpVert n) ∈ sharpI n := ⟨i₀, rfl⟩
  have hi₁ : (.inr i₁ : SharpVert n) ∈ sharpI n := ⟨i₁, rfl⟩
  have hs_base :
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i₀) (.inr i₁) =
      ((sharpGraph n).neighborSet (.inr i₁) \
        (sharpGraph n).neighborSet (.inr i₀)).ncard := by
    rw [sigma_eq_ncard_sdiff_mul _ _ _ _ hi₀ hi₁,
      sharpGraph_neighborSet_inr_sdiff_succ n m hm, Set.ncard_singleton, one_mul]
  refine ⟨fun hm0 ↦ ?_, fun hm1 hlt ↦ ?_, fun hlast hn2 heven ↦ ?_, fun hlast hn3 hodd ↦ ?_⟩
  · have hi0' : i₀ = ⟨0, by unfold sharpISize; omega⟩ := Fin.ext hm0
    have hi1' : i₁ = ⟨1, by unfold sharpISize; omega⟩ := Fin.ext (by simp [i₁, hm0])
    rw [hs_base, hi0', hi1', sharpGraph_neighborSet_succ_sdiff_inr_of_zero n hn,
      Set.ncard_singleton]
  · have hnot : ¬ (Even n ∧ m + 1 = (n + 2) / 2) := fun h ↦ absurd h.2 (Nat.ne_of_lt hlt)
    rw [hs_base, sharpGraph_neighborSet_succ_sdiff_inr_of_not_even_last n m hm1 hm hnot,
      Set.ncard_pair (by
        intro heq
        have hv := congrArg Fin.val (Sum.inl.inj heq)
        dsimp at hv
        omega)]
  · have hm1 : 1 ≤ m := by omega
    rw [hs_base, sharpGraph_neighborSet_succ_sdiff_inr_of_even_last n m hm1 hm ⟨heven, hlast⟩,
      Set.ncard_singleton]
  · have hm1 : 1 ≤ m := by omega
    have hnot : ¬ (Even n ∧ m + 1 = (n + 2) / 2) := fun ⟨he, _⟩ ↦
      (Nat.not_even_iff_odd.mpr hodd) he
    rw [hs_base, sharpGraph_neighborSet_succ_sdiff_inr_of_not_even_last n m hm1 hm hnot,
      Set.ncard_pair (by
        intro heq
        have hv := congrArg Fin.val (Sum.inl.inj heq)
        dsimp at hv
        omega)]

/-- Exact edge multiplicities `σ_{i, i+1}` along consecutive vertices of `I_n` in `sharpGraph n`. -/
theorem sharpGraph_sigma_succ (n : ℕ) (hn : 1 ≤ n) (i : Fin ((n + 2) / 2)) :
    (i.val = 0 →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i.castSucc) (.inr i.succ) = 1) ∧
    (1 ≤ i.val → i.val + 1 < (n + 2) / 2 →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i.castSucc) (.inr i.succ) = 2) ∧
    (i.val + 1 = (n + 2) / 2 → 2 ≤ n → Even n →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i.castSucc) (.inr i.succ) = 1) ∧
    (i.val + 1 = (n + 2) / 2 → 3 ≤ n → Odd n →
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr i.castSucc) (.inr i.succ) = 2) :=
  sharpGraph_sigma_inr_succ n hn i.val i.isLt

private lemma sharpGraph_sigma_inr_succ_pos (n : ℕ) (hn : 1 ≤ n)
    {i j : Fin (sharpISize n)} (hij : i.val + 1 = j.val) :
    sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
      (.inr i) (.inr j) ≠ 0 := by
  have hm : i.val < (n + 2) / 2 := by
    have := j.isLt
    unfold sharpISize at this
    omega
  obtain ⟨h0, hmid, heven, hodd⟩ := sharpGraph_sigma_inr_succ n hn i.val hm
  have hi0 : (⟨i.val, by unfold sharpISize; omega⟩ : Fin (sharpISize n)) = i := rfl
  have hi1 : (⟨i.val + 1, by unfold sharpISize; omega⟩ : Fin (sharpISize n)) = j := Fin.ext hij
  have heq_sig :
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
          (.inr i) (.inr j) =
        sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
          (.inr ⟨i.val, by unfold sharpISize; omega⟩)
          (.inr ⟨i.val + 1, by unfold sharpISize; omega⟩) := by
    congr 2
    exact hi1.symm
  rw [heq_sig]
  by_cases hm0 : i.val = 0
  · rw [h0 hm0]
    decide
  · have hm1 : 1 ≤ i.val := Nat.pos_of_ne_zero hm0
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hlt | heq
    · rw [hmid hm1 hlt]
      decide
    · have hn2 : 2 ≤ n := by omega
      rcases Nat.even_or_odd n with hev | hod
      · rw [heven heq hn2 hev]
        decide
      · have hn3 : 3 ≤ n := by
          rcases hod with ⟨k, rfl⟩
          omega
        rw [hodd heq hn3 hod]
        decide

private lemma sharpGraph_neighborSet_inr_subset_of_add_two_le (n : ℕ)
    {i j : Fin (sharpISize n)} (hij : i.val + 2 ≤ j.val) :
    (sharpGraph n).neighborSet (.inr i) ⊆ (sharpGraph n).neighborSet (.inr j) := by
  intro v hv
  rw [mem_neighborSet_inr_iff] at hv ⊢
  rcases hv with ⟨x, rfl, hx⟩
  refine ⟨x, rfl, ?_⟩
  rw [sharpCrossAdj_def] at hx ⊢
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  simp only [hj0, ↓reduceIte, hj1]
  left
  split_ifs at hx
  · omega
  · omega
  · rcases hx with hle | ⟨-, heq⟩ <;> omega

/-- Non-consecutive vertices `i + 2 ≤ j` in `I_n` have multiplicity `σ = 0` in `sharpGraph n`. -/
theorem sharpGraph_sigma_eq_zero_of_nonadj (n : ℕ) (_hn : 1 ≤ n) {i j : Fin (sharpISize n)}
    (hij : i.val + 2 ≤ j.val) :
    sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
      (.inr i) (.inr j) = 0 := by
  have hi : (.inr i : SharpVert n) ∈ sharpI n := ⟨i, rfl⟩
  have hj : (.inr j : SharpVert n) ∈ sharpI n := ⟨j, rfl⟩
  rw [sigma_eq_zero_iff_subset_or_subset _ _ _ _ hi hj]
  exact .inl (sharpGraph_neighborSet_inr_subset_of_add_two_le n hij)

/-- Explicit graph isomorphism between `factorSimpleGraph (sharpGraph n) ...` and
`SimpleGraph.pathGraph ((n + 2) / 2 + 1)` for all `n ≥ 1`. -/
def sharpFactorIso (n : ℕ) (hn : 1 ≤ n) :
    factorSimpleGraph (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n) ≃g
      SimpleGraph.pathGraph ((n + 2) / 2 + 1) where
  toFun u := match u.1 with
    | .inr i => i
    | .inl _ => ⟨0, Nat.succ_pos _⟩
  invFun i := ⟨.inr i, Set.mem_range_self i⟩
  left_inv u := by
    rcases u with ⟨x, hx⟩
    rcases hx with ⟨i, rfl⟩
    rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨xa, ha⟩
    rcases b with ⟨xb, hb⟩
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    have hpath :
        (SimpleGraph.pathGraph ((n + 2) / 2 + 1)).Adj ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val :=
      SimpleGraph.pathGraph_adj
    change (SimpleGraph.pathGraph ((n + 2) / 2 + 1)).Adj ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ ↔
      (factorSimpleGraph (sharpGraph n) (sharpK n) (sharpI n)
        (sharpGraph_isSplitPartition n)).Adj ⟨.inr i, Set.mem_range_self i⟩
          ⟨.inr j, Set.mem_range_self j⟩
    rw [hpath, factorSimpleGraph_adj_iff_sigma_ne_zero]
    dsimp only
    constructor
    · rintro (hij | hji)
      · exact sharpGraph_sigma_inr_succ_pos n hn hij
      · rw [sigma_symm]
        exact sharpGraph_sigma_inr_succ_pos n hn hji
    · intro hne
      rcases lt_trichotomy i.val j.val with hij | heq | hji
      · by_cases h1 : i.val + 1 = j.val
        · exact .inl h1
        · exact absurd (sharpGraph_sigma_eq_zero_of_nonadj n hn (by omega)) hne
      · have hij : i = j := Fin.ext heq
        subst hij
        exact absurd (sigma_self _ _ _ _ _) hne
      · by_cases h1 : j.val + 1 = i.val
        · exact .inr h1
        · rw [sigma_symm] at hne
          exact absurd (sharpGraph_sigma_eq_zero_of_nonadj n hn (by omega)) hne

/-- Evaluation of `sharpFactorIso` on `.inr i`. -/
@[simp, grind =]
theorem sharpFactorIso_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin (sharpISize n))
    (hi : (.inr i : SharpVert n) ∈ sharpI n) :
    sharpFactorIso n hn ⟨.inr i, hi⟩ = i := rfl

/-- Evaluation of `sharpFactorIso.symm` on `i`. -/
@[simp, grind =]
theorem sharpFactorIso_symm_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin ((n + 2) / 2 + 1)) :
    ((sharpFactorIso n hn).symm i).1 = .inr i := rfl

/-- The factor graph of `sharpGraph n` is connected for all `n ≥ 1`. -/
theorem sharpGraph_factor_connected (n : ℕ) (hn : 1 ≤ n) :
    (factorSimpleGraph (sharpGraph n) (sharpK n) (sharpI n)
      (sharpGraph_isSplitPartition n)).Connected :=
  (sharpFactorIso n hn).connected_iff.mpr (SimpleGraph.connected_pathGraph_add_one _)

private lemma pathGraph_edist_le_of_add_eq (k : ℕ) :
    ∀ d : ℕ, ∀ a b : Fin (k + 1), a.val + d = b.val →
      (SimpleGraph.pathGraph (k + 1)).edist a b ≤ d
  | 0, a, b, h => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    simp
  | d + 1, a, b, h => by
    let a' : Fin (k + 1) := ⟨a.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph (k + 1)).Adj a a' := by
      simp [SimpleGraph.pathGraph_adj, a']
    have h1 : (SimpleGraph.pathGraph (k + 1)).edist a a' = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    have h2 : (SimpleGraph.pathGraph (k + 1)).edist a' b ≤ d :=
      pathGraph_edist_le_of_add_eq k d a' b (by dsimp [a']; omega)
    calc (SimpleGraph.pathGraph (k + 1)).edist a b
        ≤ (SimpleGraph.pathGraph (k + 1)).edist a a' +
            (SimpleGraph.pathGraph (k + 1)).edist a' b := SimpleGraph.edist_triangle
      _ ≤ 1 + d := add_le_add h1.le h2
      _ = ↑(d + 1) := by push_cast; ring

private lemma pathGraph_val_le_add_walk_length (k : ℕ) {u v : Fin (k + 1)}
    (p : (SimpleGraph.pathGraph (k + 1)).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma pathGraph_diam (k : ℕ) : (SimpleGraph.pathGraph (k + 1)).diam = k := by
  have hed : (SimpleGraph.pathGraph (k + 1)).ediam = k := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      rcases le_total u.val v.val with huv | hvu
      · exact (pathGraph_edist_le_of_add_eq k (v.val - u.val) u v (by omega)).trans
          (by exact_mod_cast (by omega : v.val - u.val ≤ k))
      · rw [SimpleGraph.edist_comm]
        exact (pathGraph_edist_le_of_add_eq k (u.val - v.val) v u (by omega)).trans
          (by exact_mod_cast (by omega : u.val - v.val ≤ k))
    · refine le_trans ?_ (SimpleGraph.edist_le_ediam (G := SimpleGraph.pathGraph (k + 1))
        (u := 0) (v := Fin.last k))
      refine le_iInf fun p ↦ ?_
      exact_mod_cast (by
        have := pathGraph_val_le_add_walk_length k p
        simpa using this : k ≤ p.length)
  rw [SimpleGraph.diam, hed, ENat.toNat_natCast]

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.diam = H.diam := by
  have hed : G.ediam = H.ediam := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      rw [← f.edist_eq u v]
      exact SimpleGraph.edist_le_ediam
    · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
      rw [← f.symm.edist_eq x y]
      exact SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, SimpleGraph.diam, hed]

/-- The diameter of `factorSimpleGraph (sharpGraph n)` equals `(n + 2) / 2` for all `n ≥ 1`. -/
theorem sharpGraph_factor_diam (n : ℕ) (hn : 1 ≤ n) :
    (factorSimpleGraph (sharpGraph n) (sharpK n) (sharpI n)
      (sharpGraph_isSplitPartition n)).diam = (n + 2) / 2 := by
  rw [iso_diam_eq (sharpFactorIso n hn), pathGraph_diam]

private lemma nat_add_two_div_two_eq_ceil_local (n : ℕ) :
    (n + 2) / 2 = Nat.ceil (((n : ℝ) + 1) / 2) := by
  symm
  rw [Nat.ceil_eq_iff (by omega)]
  have h1 : 2 * ((n + 2) / 2 - 1) ≤ n := by omega
  have h2 : n + 1 ≤ 2 * ((n + 2) / 2) := by omega
  have h1r : (2 : ℝ) * (((n + 2) / 2 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2r : (n : ℝ) + 1 ≤ (2 : ℝ) * (((n + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

/-- The diameter of `factorSimpleGraph (sharpGraph n)` equals `⌈(n + 1) / 2⌉` for all `n ≥ 1`. -/
theorem sharpGraph_factor_diam_ceil (n : ℕ) (hn : 1 ≤ n) :
    (factorSimpleGraph (sharpGraph n) (sharpK n) (sharpI n)
      (sharpGraph_isSplitPartition n)).diam = Nat.ceil (((n : ℝ) + 1) / 2) := by
  rw [sharpGraph_factor_diam n hn, nat_add_two_div_two_eq_ceil_local n]

/-- The 2-switch degree of `sharpGraph n` equals `n` for all `n ≥ 1`. -/
theorem sharpGraph_twoSwitchDegree (n : ℕ) (hn : 1 ≤ n) :
    twoSwitchDegree (sharpGraph n) = n := by
  classical
  rw [twoSwitchDegree_eq_sum_pairSigma (sharpGraph n) (sharpK n) (sharpI n)
    (sharpGraph_isSplitPartition n)]
  let vI : Fin (sharpISize n) → ↑(sharpI n) := fun i ↦ ⟨.inr i, Set.mem_range_self i⟩
  let mkI (k : Fin ((n + 2) / 2 + 1)) : ↑(sharpI n) :=
    vI ⟨k.val, by unfold sharpISize; exact k.isLt⟩
  let edgePair : Fin ((n + 2) / 2) → Sym2 ↑(sharpI n) :=
    fun i ↦ s(mkI i.castSucc, mkI i.succ)
  let E : Finset (Sym2 ↑(sharpI n)) := Finset.univ.image edgePair
  have hinj : Function.Injective edgePair := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have h1v := congrArg Fin.val (Sum.inr.inj (congrArg Subtype.val h1))
      exact Fin.ext (by simpa [mkI, vI] using h1v)
    · have hv1 := congrArg Fin.val (Sum.inr.inj (congrArg Subtype.val h1))
      have hv2 := congrArg Fin.val (Sum.inr.inj (congrArg Subtype.val h2))
      dsimp [mkI, vI] at hv1 hv2
      omega
  have hmemE : ∀ (a b : Fin (sharpISize n)), a.val + 1 = b.val →
      s(⟨.inr a, Set.mem_range_self a⟩, ⟨.inr b, Set.mem_range_self b⟩) ∈ E := by
    intro a b hab
    have hlt : a.val < (n + 2) / 2 := by
      have := b.isLt
      unfold sharpISize at this
      omega
    let k : Fin ((n + 2) / 2) := ⟨a.val, hlt⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
    have hk0 : mkI k.castSucc = ⟨.inr a, Set.mem_range_self a⟩ :=
      Subtype.ext (congrArg Sum.inr (Fin.ext rfl))
    have hk1 : mkI k.succ = ⟨.inr b, Set.mem_range_self b⟩ :=
      Subtype.ext (congrArg Sum.inr (Fin.ext hab))
    simp [edgePair, hk0, hk1]
  have hzero : ∀ p : Sym2 ↑(sharpI n), p ∉ E →
      pairSigma (sharpGraph n) (sharpK n) (sharpI n)
        (sharpGraph_isSplitPartition n) p = 0 := by
    intro p hp
    induction p using Sym2.inductionOn with
    | _ u v =>
      rcases u with ⟨xu, hu⟩
      rcases v with ⟨xv, hv⟩
      rcases hu with ⟨a, rfl⟩
      rcases hv with ⟨b, rfl⟩
      rw [pairSigma_mk]
      rcases lt_trichotomy a.val b.val with hab | heq | hba
      · by_cases h1 : a.val + 1 = b.val
        · exact absurd (hmemE a b h1) hp
        · exact sharpGraph_sigma_eq_zero_of_nonadj n hn (by omega)
      · have hab : a = b := Fin.ext heq
        subst hab
        exact sigma_self _ _ _ _ _
      · by_cases h1 : b.val + 1 = a.val
        · rw [Sym2.eq_swap] at hp
          exact absurd (hmemE b a h1) hp
        · rw [sigma_symm]
          exact sharpGraph_sigma_eq_zero_of_nonadj n hn (by omega)
  rw [← Finset.sum_subset (Finset.subset_univ E) (fun p _ hp ↦ hzero p hp),
    Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
  have hedge_eq : ∀ k : Fin ((n + 2) / 2),
      pairSigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (edgePair k) =
      sigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (.inr ⟨k.val, by unfold sharpISize; omega⟩)
        (.inr ⟨k.val + 1, by unfold sharpISize; omega⟩) := fun _ ↦ rfl
  have hk_eq : (n + 2) / 2 = n / 2 + 1 := by omega
  let m : ℕ := n / 2
  let e : Fin (m + 1) ≃ Fin ((n + 2) / 2) := finCongr hk_eq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have hfirst :
      pairSigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
        (edgePair (e 0)) = 1 := by
    rw [hedge_eq]
    have h0 : (e 0).val = 0 := rfl
    exact (sharpGraph_sigma_inr_succ n hn (e 0).val (e 0).isLt).1 h0
  rw [hfirst]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hn1 : n = 1 := by omega
    simp [m, hn1]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hmpos
    let er : Fin (r + 1) ≃ Fin m := finCongr hr.symm
    rw [← Equiv.sum_comp er, Fin.sum_univ_castSucc]
    have he_val : ∀ k : Fin (m + 1), (e k).val = k.val := fun _ ↦ rfl
    have her_val : ∀ k : Fin (r + 1), (er k).val = k.val := fun _ ↦ rfl
    have hmid :
        ∑ j : Fin r,
          pairSigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
            (edgePair (e (er j.castSucc).succ)) =
        2 * r := by
      calc ∑ j : Fin r,
              pairSigma (sharpGraph n) (sharpK n) (sharpI n) (sharpGraph_isSplitPartition n)
                (edgePair (e (er j.castSucc).succ))
          = ∑ _j : Fin r, 2 := Finset.sum_congr rfl fun j _ ↦ by
              rw [hedge_eq]
              have hv : (e (er j.castSucc).succ).val = j.val + 1 := by
                rw [he_val, Fin.val_succ, her_val]
                rfl
              have h1 : 1 ≤ (e (er j.castSucc).succ).val := by omega
              have hlt : (e (er j.castSucc).succ).val + 1 < (n + 2) / 2 := by
                have hj := j.isLt
                omega
              exact (sharpGraph_sigma_inr_succ n hn (e (er j.castSucc).succ).val
                (e (er j.castSucc).succ).isLt).2.1 h1 hlt
        _ = 2 * r := by simp [mul_comm]
    rw [hmid, hedge_eq]
    have hm_eq : n / 2 = r + 1 := hr
    have hlast_val : (e (er (Fin.last r)).succ).val = r + 1 := by
      rw [he_val, Fin.val_succ, her_val, Fin.val_last]
    have hlast_eq : (e (er (Fin.last r)).succ).val + 1 = (n + 2) / 2 := by omega
    rcases Nat.even_or_odd n with heven | hodd
    · have hn2 : 2 ≤ n := by omega
      rw [(sharpGraph_sigma_inr_succ n hn (e (er (Fin.last r)).succ).val
        (e (er (Fin.last r)).succ).isLt).2.2.1 hlast_eq hn2 heven]
      rcases heven with ⟨q, rfl⟩
      omega
    · have hn3 : 3 ≤ n := by
        rcases hodd with ⟨q, rfl⟩
        omega
      rw [(sharpGraph_sigma_inr_succ n hn (e (er (Fin.last r)).succ).val
        (e (er (Fin.last r)).succ).isLt).2.2.2 hlast_eq hn3 hodd]
      rcases hodd with ⟨q, rfl⟩
      omega

end MultiplicitiesAndIso

section InductiveConstruction

/-- Canonical induced graph embedding `sharpGraph n ↪g sharpGraph (n + 1)`. -/
def sharpStepEmb (n : ℕ) : sharpGraph n ↪g sharpGraph (n + 1) where
  toFun
    | .inl j => .inl ⟨j.val, by unfold sharpKSize; omega⟩
    | .inr i => .inr ⟨i.val, by unfold sharpISize; omega⟩
  inj' a b hab := by
    rcases a with j₁ | i₁ <;> rcases b with j₂ | i₂
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj hab)))
    · cases hab
    · cases hab
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj hab)))
  map_rel_iff' {a b} := by
    have hcross : ∀ (i : Fin (sharpISize n)) (j : Fin (sharpKSize n)),
        sharpCrossAdj (n + 1) ⟨i.val, by unfold sharpISize; omega⟩
          ⟨j.val, by unfold sharpKSize; omega⟩ ↔
        sharpCrossAdj n i j := by
      intro i j
      rw [sharpCrossAdj_def, sharpCrossAdj_def]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · by_cases hi1 : i.val = 1
        · simp [hi1]
        · simp only [hi0, ↓reduceIte, hi1]
          rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hev : Even n := ⟨m, hm⟩
            have hnot1 : ¬ Even (n + 1) := (Nat.not_even_iff_odd).mpr hev.add_one
            have hjlt : j.val < (n + 2) / 2 := by
              have := j.isLt
              unfold sharpKSize at this
              omega
            by_cases hilast : i.val = (n + 2) / 2
            · simp only [hev, hilast, and_self, not_true_eq_false, false_and, or_false,
                hnot1, not_false_eq_true, true_and]
              omega
            · have hne2 : ¬ (Even n ∧ i.val = (n + 2) / 2) := fun h ↦ hilast h.2
              simp only [hne2, not_false_eq_true, true_and, hnot1, false_and]
          · have hnotn : ¬ Even n := by
              intro ⟨k, hk⟩
              omega
            have hev1 : Even (n + 1) := by
              refine ⟨m + 1, ?_⟩
              omega
            have hi_lt : i.val < (n + 1 + 2) / 2 := by
              have := i.isLt
              unfold sharpISize at this
              omega
            have hne' : ¬ (Even (n + 1) ∧ i.val = (n + 1 + 2) / 2) := fun h ↦
              (Nat.ne_of_lt hi_lt) h.2
            have hne0 : ¬ (Even n ∧ i.val = (n + 2) / 2) := fun h ↦ hnotn h.1
            simp only [hne', not_false_eq_true, true_and, hne0]
    rcases a with j₁ | i₁ <;> rcases b with j₂ | i₂
    · change (sharpGraph (n + 1)).Adj (.inl ⟨j₁.val, _⟩) (.inl ⟨j₂.val, _⟩) ↔
        (sharpGraph n).Adj (.inl j₁) (.inl j₂)
      simp [Fin.ext_iff]
    · exact hcross i₂ j₁
    · exact hcross i₁ j₂
    · change (sharpGraph (n + 1)).Adj (.inr ⟨i₁.val, _⟩) (.inr ⟨i₂.val, _⟩) ↔
        (sharpGraph n).Adj (.inr i₁) (.inr i₂)
      simp

/-- Evaluation of `sharpStepEmb n` on `.inl j`. -/
@[simp, grind =]
theorem sharpStepEmb_inl (n : ℕ) (j : Fin (sharpKSize n)) :
    sharpStepEmb n (.inl j) = .inl ⟨j.val, by unfold sharpKSize; omega⟩ := rfl

/-- Evaluation of `sharpStepEmb n` on `.inr i`. -/
@[simp, grind =]
theorem sharpStepEmb_inr (n : ℕ) (i : Fin (sharpISize n)) :
    sharpStepEmb n (.inr i) = .inr ⟨i.val, by unfold sharpISize; omega⟩ := rfl

/-- For even `n ≥ 2`, `sharpGraph (n + 1)` is obtained from `sharpGraph n` by adding a new clique
vertex `z = .inl (Fin.last _)` adjacent to all of `K^{(n)}` and only the last vertex `Fin.last _`
of `I_n`. -/
theorem sharpGraph_inductive_step_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    let z : SharpVert (n + 1) := .inl (Fin.last ((n + 1 + 1) / 2))
    sharpKSize (n + 1) = sharpKSize n + 1 ∧
    sharpISize (n + 1) = sharpISize n ∧
    z ∈ sharpK (n + 1) ∧
    z ∉ Set.range (sharpStepEmb n) ∧
    sharpK (n + 1) = insert z (sharpStepEmb n '' sharpK n) ∧
    sharpI (n + 1) = sharpStepEmb n '' sharpI n ∧
    (∀ j : Fin (sharpKSize n), (sharpGraph (n + 1)).Adj (sharpStepEmb n (.inl j)) z) ∧
    (∀ i : Fin (sharpISize n),
      (sharpGraph (n + 1)).Adj (sharpStepEmb n (.inr i)) z ↔
        i = Fin.last ((n + 2) / 2)) := by
  intro z
  let zK : Fin (sharpKSize (n + 1)) := ⟨(n + 1 + 1) / 2, by unfold sharpKSize; omega⟩
  have hz_eq : z = .inl zK := rfl
  have hKeq : sharpKSize (n + 1) = sharpKSize n + 1 := by
    unfold sharpKSize; rcases heven with ⟨m, rfl⟩; omega
  have hIeq : sharpISize (n + 1) = sharpISize n := by
    unfold sharpISize; rcases heven with ⟨m, rfl⟩; omega
  have hzK : z ∈ sharpK (n + 1) := ⟨zK, rfl⟩
  have hznot : z ∉ Set.range (sharpStepEmb n) := by
    rintro ⟨j | i, hu⟩
    · have hv := congrArg Fin.val (Sum.inl.inj hu)
      dsimp [z] at hv; have hj := j.isLt; unfold sharpKSize at hj
      rcases heven with ⟨m, rfl⟩; omega
    · rw [hz_eq, sharpStepEmb_inr] at hu; cases hu
  have hKset : sharpK (n + 1) = insert z (sharpStepEmb n '' sharpK n) := by
    ext u; rcases u with j | i
    · refine iff_of_true ⟨j, rfl⟩ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt : j.val ≤ (n + 1 + 1) / 2) with hlt | heq
      · right
        have hlt' : j.val < sharpKSize n := by unfold sharpKSize; rcases heven with ⟨m, rfl⟩; omega
        exact ⟨.inl ⟨j.val, hlt'⟩, ⟨⟨j.val, hlt'⟩, rfl⟩, rfl⟩
      · left; rw [hz_eq]; congr 1; exact Fin.ext heq
    · refine iff_of_false (by rintro ⟨j', h⟩; cases h) ?_
      rintro (h | ⟨_, ⟨j', rfl⟩, h⟩)
      · rw [hz_eq] at h; cases h
      · rw [sharpStepEmb_inl] at h; cases h
  have hIset : sharpI (n + 1) = sharpStepEmb n '' sharpI n := by
    ext u; rcases u with j | i
    · refine iff_of_false (by rintro ⟨i', h⟩; cases h) ?_
      rintro ⟨_, ⟨i', rfl⟩, h⟩; rw [sharpStepEmb_inr] at h; cases h
    · refine iff_of_true ⟨i, rfl⟩ ?_
      have hlt' : i.val < sharpISize n := by
        have := i.isLt; unfold sharpISize at this ⊢; rcases heven with ⟨m, rfl⟩; omega
      exact ⟨.inr ⟨i.val, hlt'⟩, ⟨⟨i.val, hlt'⟩, rfl⟩, rfl⟩
  have hKadj : ∀ j : Fin (sharpKSize n),
      (sharpGraph (n + 1)).Adj (sharpStepEmb n (.inl j)) z := by
    intro j; rw [hz_eq, sharpStepEmb_inl, sharpGraph_adj_inl_inl]
    intro heq; have hv := congrArg Fin.val heq; dsimp [zK] at hv
    have hj := j.isLt; unfold sharpKSize at hj; rcases heven with ⟨m, rfl⟩; omega
  have hIadj : ∀ i : Fin (sharpISize n),
      (sharpGraph (n + 1)).Adj (sharpStepEmb n (.inr i)) z ↔
        i = Fin.last ((n + 2) / 2) := by
    intro i
    rw [hz_eq, sharpStepEmb_inr, sharpGraph_adj_inr_inl, sharpCrossAdj_def]
    have hzge : 2 ≤ (n + 1 + 1) / 2 := by omega
    have hnot1 : ¬ Even (n + 1) := (Nat.not_even_iff_odd).mpr heven.add_one
    have hlast_val : (Fin.last ((n + 2) / 2) : Fin (sharpISize n)).val = (n + 2) / 2 :=
      Fin.val_last _
    have hiff : i = Fin.last ((n + 2) / 2) ↔ i.val = (n + 2) / 2 :=
      ⟨fun h ↦ by rw [h, hlast_val], fun h ↦ Fin.ext (by simpa [hlast_val] using h)⟩
    rw [hiff]; dsimp only [zK]; split_ifs
    · omega
    · omega
    · simp only [hnot1, false_and, not_false_eq_true, true_and]
      have hi_le : i.val ≤ (n + 2) / 2 := by have := i.isLt; unfold sharpISize at this; omega
      rcases heven with ⟨m, rfl⟩; omega
  exact ⟨hKeq, hIeq, hzK, hznot, hKset, hIset, hKadj, hIadj⟩

/-- For odd `n ≥ 3`, `sharpGraph (n + 1)` is obtained from `sharpGraph n` by adding a new
independent vertex `y = .inr (Fin.last _)` adjacent precisely to `⋃ i < (n + 2) / 2, N_{S_n}(i)`.
-/
theorem sharpGraph_inductive_step_odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    let y : SharpVert (n + 1) := .inr (Fin.last ((n + 1 + 2) / 2))
    sharpKSize (n + 1) = sharpKSize n ∧
    sharpISize (n + 1) = sharpISize n + 1 ∧
    y ∈ sharpI (n + 1) ∧
    y ∉ Set.range (sharpStepEmb n) ∧
    sharpK (n + 1) = sharpStepEmb n '' sharpK n ∧
    sharpI (n + 1) = insert y (sharpStepEmb n '' sharpI n) ∧
    (∀ i : Fin (sharpISize n), ¬ (sharpGraph (n + 1)).Adj (sharpStepEmb n (.inr i)) y) ∧
    (sharpGraph (n + 1)).neighborSet y =
      sharpStepEmb n '' (⋃ i : Fin (sharpISize n), ⋃ (_ : i.val < (n + 2) / 2),
        (sharpGraph n).neighborSet (.inr i)) := by
  intro y
  let yI : Fin (sharpISize (n + 1)) := ⟨(n + 1 + 2) / 2, by unfold sharpISize; omega⟩
  have hy_eq : y = .inr yI := rfl
  have hKeq : sharpKSize (n + 1) = sharpKSize n := by
    unfold sharpKSize; rcases hodd with ⟨m, rfl⟩; omega
  have hIeq : sharpISize (n + 1) = sharpISize n + 1 := by
    unfold sharpISize; rcases hodd with ⟨m, rfl⟩; omega
  have hyI : y ∈ sharpI (n + 1) := ⟨yI, rfl⟩
  have hynot : y ∉ Set.range (sharpStepEmb n) := by
    rintro ⟨j | i, hu⟩
    · rw [hy_eq, sharpStepEmb_inl] at hu; cases hu
    · have hv := congrArg Fin.val (Sum.inr.inj hu); dsimp [y] at hv
      have hi := i.isLt; unfold sharpISize at hi; rcases hodd with ⟨m, rfl⟩; omega
  have hKset : sharpK (n + 1) = sharpStepEmb n '' sharpK n := by
    ext u; rcases u with j | i
    · refine iff_of_true ⟨j, rfl⟩ ?_
      have hlt' : j.val < sharpKSize n := by
        have := j.isLt; unfold sharpKSize at this ⊢; rcases hodd with ⟨m, rfl⟩; omega
      exact ⟨.inl ⟨j.val, hlt'⟩, ⟨⟨j.val, hlt'⟩, rfl⟩, rfl⟩
    · refine iff_of_false (by rintro ⟨j', h⟩; cases h) ?_
      rintro ⟨_, ⟨j', rfl⟩, h⟩; rw [sharpStepEmb_inl] at h; cases h
  have hIset : sharpI (n + 1) = insert y (sharpStepEmb n '' sharpI n) := by
    ext u; rcases u with j | i
    · refine iff_of_false (by rintro ⟨i', h⟩; cases h) ?_
      rintro (h | ⟨_, ⟨i', rfl⟩, h⟩)
      · rw [hy_eq] at h; cases h
      · rw [sharpStepEmb_inr] at h; cases h
    · refine iff_of_true ⟨i, rfl⟩ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt : i.val ≤ (n + 1 + 2) / 2) with hlt | heq
      · right
        have hlt' : i.val < sharpISize n := by unfold sharpISize; rcases hodd with ⟨m, rfl⟩; omega
        exact ⟨.inr ⟨i.val, hlt'⟩, ⟨⟨i.val, hlt'⟩, rfl⟩, rfl⟩
      · left; rw [hy_eq]; congr 1; exact Fin.ext heq
  have hIadj : ∀ i : Fin (sharpISize n),
      ¬ (sharpGraph (n + 1)).Adj (sharpStepEmb n (.inr i)) y := fun i ↦ by
    rw [hy_eq, sharpStepEmb_inr, sharpGraph_adj_inr_inr]
    exact id
  have hy_nbhd :
      (sharpGraph (n + 1)).neighborSet y =
        sharpStepEmb n '' (⋃ i : Fin (sharpISize n), ⋃ (_ : i.val < (n + 2) / 2),
          (sharpGraph n).neighborSet (.inr i)) := by
    have hk2 : 2 ≤ (n + 2) / 2 := by omega
    have hyval : (n + 1 + 2) / 2 = (n + 2) / 2 + 1 := by
      rcases hodd with ⟨m, rfl⟩
      omega
    have hnotn : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    ext u
    rcases u with j | i
    · rw [hy_eq, SimpleGraph.mem_neighborSet, sharpGraph_adj_inr_inl, sharpCrossAdj_def]
      have hy0 : (n + 1 + 2) / 2 ≠ 0 := by omega
      have hy1 : (n + 1 + 2) / 2 ≠ 1 := by omega
      have hev1 : Even (n + 1) := hodd.add_one
      have hyI_val : yI.val = (n + 1 + 2) / 2 := rfl
      simp only [hyI_val, hy0, ↓reduceIte, hy1, hev1, and_self, not_true_eq_false, false_and,
        or_false, Set.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · intro hjle
        have hjlt : j.val < sharpKSize n := by
          have := j.isLt
          unfold sharpKSize at this ⊢
          rcases hodd with ⟨m, rfl⟩
          omega
        let j₀ : Fin (sharpKSize n) := ⟨j.val, hjlt⟩
        refine ⟨.inl j₀, ?_, rfl⟩
        have hi0_lt : 0 < sharpISize n := by unfold sharpISize; omega
        have hi1_lt : 1 < sharpISize n := by unfold sharpISize; omega
        have hk0_lt : 0 < (n + 2) / 2 := by omega
        have hk1_lt : 1 < (n + 2) / 2 := by omega
        by_cases hj0 : j.val = 0
        · refine ⟨⟨0, hi0_lt⟩, hk0_lt, ?_⟩
          simp [SimpleGraph.mem_neighborSet, sharpCrossAdj_def, j₀, hj0]
        · by_cases hj1 : j.val = 1
          · refine ⟨⟨1, hi1_lt⟩, hk1_lt, ?_⟩
            simp [SimpleGraph.mem_neighborSet, sharpCrossAdj_def, j₀, hj1]
          · have hjlt_i : j.val < sharpISize n := by
              unfold sharpISize
              rcases hodd with ⟨m, rfl⟩
              omega
            have hjlt_k : j.val < (n + 2) / 2 := by omega
            refine ⟨⟨j.val, hjlt_i⟩, hjlt_k, ?_⟩
            simp [SimpleGraph.mem_neighborSet, sharpCrossAdj_def, j₀, hj0, hj1, hnotn]
      · rintro ⟨v, ⟨i, hi, hv⟩, hveq⟩
        rw [mem_neighborSet_inr_iff] at hv
        rcases hv with ⟨j₀, rfl, hcross⟩
        have hjeq : j₀.val = j.val := congrArg Fin.val (Sum.inl.inj hveq)
        rw [sharpCrossAdj_def] at hcross
        split_ifs at hcross
        · omega
        · omega
        · rcases hcross with hle | ⟨-, heq⟩ <;> omega
    · rw [hy_eq, SimpleGraph.mem_neighborSet, sharpGraph_adj_inr_inr]
      simp only [Set.mem_image, Set.mem_iUnion, exists_prop, false_iff, not_exists, not_and]
      intro v ⟨i', _, hv⟩ heq
      rw [mem_neighborSet_inr_iff] at hv
      rcases hv with ⟨j₀, rfl, -⟩
      simp at heq
  exact ⟨hKeq, hIeq, hyI, hynot, hKset, hIset, hIadj, hy_nbhd⟩

end InductiveConstruction

section SharpnessTheoremAndErrata

/-- **Sharpness of the diameter bound** for all `n ≥ 1`: for every positive integer `n`, there
exists a finite split graph `(S, K, I)` with 2-switch degree `n` whose factor graph `Φ(S)` is
connected, isomorphic to `pathGraph ((n + 2) / 2 + 1)`, has diameter `⌈(n + 1) / 2⌉`, and has the
exact edge-multiplicity profile:
- the initial edge `i = 0` has multiplicity `1`,
- internal edges `1 ≤ i < (n + 2) / 2 - 1` have multiplicity `2`,
- for even `n ≥ 2`, the final edge `i + 1 = (n + 2) / 2` has multiplicity `1`, and
- for odd `n ≥ 3`, the final edge `i + 1 = (n + 2) / 2` has multiplicity `2`. -/
theorem diam_deg_bound_sharp (n : ℕ) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (S : SimpleGraph V) (K I : Set V)
      (hKI : S.IsSplitPartition K I)
      (iso : factorSimpleGraph S K I hKI ≃g SimpleGraph.pathGraph ((n + 2) / 2 + 1)),
      twoSwitchDegree S = n ∧
      (factorSimpleGraph S K I hKI).Connected ∧
      (factorSimpleGraph S K I hKI).diam = Nat.ceil (((n : ℝ) + 1) / 2) ∧
      (∀ i : Fin ((n + 2) / 2),
        (i.val = 0 →
          sigma S K I hKI (iso.symm i.castSucc).1 (iso.symm i.succ).1 = 1) ∧
        (1 ≤ i.val → i.val + 1 < (n + 2) / 2 →
          sigma S K I hKI (iso.symm i.castSucc).1 (iso.symm i.succ).1 = 2) ∧
        (i.val + 1 = (n + 2) / 2 → 2 ≤ n → Even n →
          sigma S K I hKI (iso.symm i.castSucc).1 (iso.symm i.succ).1 = 1) ∧
        (i.val + 1 = (n + 2) / 2 → 3 ≤ n → Odd n →
          sigma S K I hKI (iso.symm i.castSucc).1 (iso.symm i.succ).1 = 2)) := by
  refine ⟨SharpVert n, inferInstance, sharpGraph n, sharpK n, sharpI n,
    sharpGraph_isSplitPartition n, sharpFactorIso n hn,
    sharpGraph_twoSwitchDegree n hn, sharpGraph_factor_connected n hn,
    sharpGraph_factor_diam_ceil n hn, fun i ↦ ?_⟩
  have h := sharpGraph_sigma_succ n hn i
  simp only [sharpFactorIso_symm_apply]
  exact h

/-- Erratum counterexample at `n = 6`: on `sharpGraph 6`, the 2-switch degree is `6`, `I_6` has
only `5 < 6` vertices (so no `6`th independent vertex `y_6` exists for `σ_{5,6}`), `Φ(S_6)` is
isomorphic to `P₅` (length `4`), and the edge at 1-indexed `i = 4 = 6 - 2` (`Fin 5` vertices `3`
and `4`) has multiplicity `σ_{3,4} = 1 ≠ 2`. -/
theorem sharpGraph_six_erratum_counterexample :
    Even 6 ∧
    twoSwitchDegree (sharpGraph 6) = 6 ∧
    Fintype.card ↑(sharpI 6) = 5 ∧
    Fintype.card ↑(sharpI 6) < 6 ∧
    Nonempty (factorSimpleGraph (sharpGraph 6) (sharpK 6) (sharpI 6)
      (sharpGraph_isSplitPartition 6) ≃g SimpleGraph.pathGraph 5) ∧
    (factorSimpleGraph (sharpGraph 6) (sharpK 6) (sharpI 6)
      (sharpGraph_isSplitPartition 6)).diam = 4 ∧
    sigma (sharpGraph 6) (sharpK 6) (sharpI 6) (sharpGraph_isSplitPartition 6)
      (.inr ⟨3, by decide⟩) (.inr ⟨4, by decide⟩) = 1 ∧
    sigma (sharpGraph 6) (sharpK 6) (sharpI 6) (sharpGraph_isSplitPartition 6)
      (.inr ⟨3, by decide⟩) (.inr ⟨4, by decide⟩) ≠ 2 := by
  have hsig :
      sigma (sharpGraph 6) (sharpK 6) (sharpI 6) (sharpGraph_isSplitPartition 6)
        (.inr ⟨3, by decide⟩) (.inr ⟨4, by decide⟩) = 1 :=
    (sharpGraph_sigma_succ 6 (by decide) ⟨3, by decide⟩).2.2.1 (by decide) (by decide)
      (by decide)
  refine ⟨⟨3, rfl⟩, sharpGraph_twoSwitchDegree 6 (by decide), fin_sharpISize_card 6,
    by rw [fin_sharpISize_card 6]; decide, ⟨sharpFactorIso 6 (by decide)⟩,
    sharpGraph_factor_diam 6 (by decide), hsig, by omega⟩

/-- Erratum counterexample at `n = 1` (odd): on `sharpGraph 1`, the 2-switch degree is `1`,
`I_1` has `2` vertices, `Φ(S_1)` has diameter `1` (isomorphic to `P₂`), and the unique edge
`(.inr 0, .inr 1)` has multiplicity `σ_{0,1} = 1 ≠ 2`. -/
theorem sharpGraph_one_erratum_counterexample :
    Odd 1 ∧
    twoSwitchDegree (sharpGraph 1) = 1 ∧
    Fintype.card ↑(sharpI 1) = 2 ∧
    Nonempty (factorSimpleGraph (sharpGraph 1) (sharpK 1) (sharpI 1)
      (sharpGraph_isSplitPartition 1) ≃g SimpleGraph.pathGraph 2) ∧
    (factorSimpleGraph (sharpGraph 1) (sharpK 1) (sharpI 1)
      (sharpGraph_isSplitPartition 1)).diam = 1 ∧
    sigma (sharpGraph 1) (sharpK 1) (sharpI 1) (sharpGraph_isSplitPartition 1)
      (.inr ⟨0, by decide⟩) (.inr ⟨1, by decide⟩) = 1 ∧
    sigma (sharpGraph 1) (sharpK 1) (sharpI 1) (sharpGraph_isSplitPartition 1)
      (.inr ⟨0, by decide⟩) (.inr ⟨1, by decide⟩) ≠ 2 := by
  have hsig :
      sigma (sharpGraph 1) (sharpK 1) (sharpI 1) (sharpGraph_isSplitPartition 1)
        (.inr ⟨0, by decide⟩) (.inr ⟨1, by decide⟩) = 1 :=
    (sharpGraph_sigma_succ 1 (by decide) ⟨0, by decide⟩).1 rfl
  refine ⟨⟨0, rfl⟩, sharpGraph_twoSwitchDegree 1 (by decide), fin_sharpISize_card 1,
    ⟨sharpFactorIso 1 (by decide)⟩, sharpGraph_factor_diam 1 (by decide), hsig, by omega⟩

end SharpnessTheoremAndErrata

end Papers.arxiv_2603_14061
