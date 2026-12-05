module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Demand-Query and Demand-OR Models for Bipartite Matching

Core mathematical definitions and preliminary inequalities for
"Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`, `prelim.tex`).

## Main definitions

- `BipartiteGraph`: balanced bipartite graph on `Fin n × Fin n`.
- `maxMatchingSize`, `minVertexCoverSize`, `IsFractionalMatching`, `fractionalMatchingValue`:
  matching, vertex-cover, and fractional-matching quantities built on
  `Cslib.Algorithms.Lean.MaxFlow`.
- `DemandQuery`, `dem`, `yesQuery`, `noQuery`, `yesSet`, `noSet`, `yesAt`, `noAt`:
  demand queries and certified edges/non-edges (`def:yes-no-uncert`, `def:yes-no-edge-v`).
- `DemandORQuery`, `demOR`: Demand-OR queries.
- `DetDemandAlg`, `DetDemandORAlg`, `RandDemandAlg`, `RandDemandORAlg`:
  `k`-round adaptive deterministic and randomised query algorithms with per-round budget `q`.
- `pmfExpect`, `pmfProb`: finite-space expectation and event probability helpers.

## Main results

- `maxMatchingSize_eq_minVertexCoverSize`: König's theorem via
  `Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`.
- `fractionalMatchingValue_le_vertexCover_size`: weak duality for fractional matchings.
- `one_fourth_le_one_sub_inv_rpow`, `one_sub_inv_rpow_le_inv_exp`:
  Proposition `lem: 1/4 1/e` (`prelim.tex:16`).
- `chernoff_upper`, `chernoff_lower`:
  Proposition `prop:chernoff` (`prelim.tex:63`) via `CslibFrontier.Probability.Chernoff`.
-/

public section

universe u v

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

/-! ### Bipartite graphs, matchings, vertex covers, and fractional matchings -/

/-- A balanced bipartite graph `G = (L ⊔ R, E)` with `|L| = |R| = n`, represented as an
adjacency indicator on `Fin n × Fin n`. -/
abbrev BipartiteGraph (n : ℕ) : Type := Fin n × Fin n → Bool

section GraphBasics

variable {n : ℕ}

/-- The neighbourhood `N(u) ⊆ R` of a left vertex `u ∈ L`. -/
def leftNeighbors (G : BipartiteGraph n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ G (u, v) = true

/-- The restricted neighbourhood `N_S(u) = N(u) ∩ S` of a left vertex `u ∈ L`. -/
def leftNeighborsIn (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  S.filter fun v ↦ G (u, v) = true

/-- The neighbourhood `N(v) ⊆ L` of a right vertex `v ∈ R`. -/
def rightNeighbors (G : BipartiteGraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ G (u, v) = true

/-- Left degree `deg(u) = |N(u)|`. -/
def leftDeg (G : BipartiteGraph n) (u : Fin n) : ℕ :=
  (leftNeighbors G u).card

/-- Restricted left degree `deg_S(u) = |N(u) ∩ S|`. -/
def leftDegIn (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n) : ℕ :=
  (leftNeighborsIn G S u).card

/-- Right degree `deg(v) = |N(v)|`. -/
def rightDeg (G : BipartiteGraph n) (v : Fin n) : ℕ :=
  (rightNeighbors G v).card

@[simp]
theorem mem_leftNeighbors {G : BipartiteGraph n} {u v : Fin n} :
    v ∈ leftNeighbors G u ↔ G (u, v) = true := by
  simp [leftNeighbors]

@[simp]
theorem mem_leftNeighborsIn {G : BipartiteGraph n} {S : Finset (Fin n)} {u v : Fin n} :
    v ∈ leftNeighborsIn G S u ↔ v ∈ S ∧ G (u, v) = true := by
  simp [leftNeighborsIn]

@[simp]
theorem mem_rightNeighbors {G : BipartiteGraph n} {u v : Fin n} :
    u ∈ rightNeighbors G v ↔ G (u, v) = true := by
  simp [rightNeighbors]

theorem leftNeighborsIn_eq_inter (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n) :
    leftNeighborsIn G S u = leftNeighbors G u ∩ S := by
  ext v
  simp [and_comm]

theorem leftNeighborsIn_mono {G : BipartiteGraph n} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (u : Fin n) : leftNeighborsIn G S u ⊆ leftNeighborsIn G T u := by
  intro v hv
  simp only [mem_leftNeighborsIn] at hv ⊢
  exact ⟨hST hv.1, hv.2⟩

theorem leftDegIn_mono {G : BipartiteGraph n} {S T : Finset (Fin n)} (hST : S ⊆ T) (u : Fin n) :
    leftDegIn G S u ≤ leftDegIn G T u :=
  Finset.card_le_card (leftNeighborsIn_mono hST u)

/-- The empty bipartite graph on `n` left and `n` right vertices. -/
def emptyGraph (n : ℕ) : BipartiteGraph n := fun _ ↦ false

@[simp]
theorem emptyGraph_apply (n : ℕ) (e : Fin n × Fin n) : emptyGraph n e = false := by rfl

/-- The single-edge bipartite graph containing only `(u, v)`. -/
def singleEdgeGraph (n : ℕ) (u v : Fin n) : BipartiteGraph n :=
  fun e ↦ decide (e = (u, v))

@[simp]
theorem singleEdgeGraph_apply (n : ℕ) (u v : Fin n) (e : Fin n × Fin n) :
    singleEdgeGraph n u v e = decide (e = (u, v)) := by rfl

theorem leftDeg_eq_card (G : BipartiteGraph n) (u : Fin n) :
    leftDeg G u = (leftNeighbors G u).card := by rfl

theorem leftDegIn_eq_card (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n) :
    leftDegIn G S u = (leftNeighborsIn G S u).card := by rfl

theorem rightDeg_eq_card (G : BipartiteGraph n) (v : Fin n) :
    rightDeg G v = (rightNeighbors G v).card := by rfl

/-- The valid matching size `W` of an output set `M`: `|M|` if `M` is a matching in `G`, and `0`
otherwise. -/
def validMatchingSize (G : BipartiteGraph n) (M : Finset (Fin n × Fin n)) : ℕ :=
  if IsMatching G M then M.card else 0

theorem validMatchingSize_eq_card {G : BipartiteGraph n} {M : Finset (Fin n × Fin n)}
    (hM : IsMatching G M) : validMatchingSize G M = M.card := by
  simp [validMatchingSize, hM]

theorem validMatchingSize_eq_zero {G : BipartiteGraph n} {M : Finset (Fin n × Fin n)}
    (hM : ¬ IsMatching G M) : validMatchingSize G M = 0 := by
  simp [validMatchingSize, hM]

/-- The maximum matching size `μ(G)` of a bipartite graph `G`. -/
def maxMatchingSize (G : BipartiteGraph n) : ℕ :=
  (Finset.univ.filter fun M : Finset (Fin n × Fin n) ↦ IsMatching G M).sup Finset.card

/-- The minimum vertex cover size `τ(G)` of a bipartite graph `G`. -/
def minVertexCoverSize (G : BipartiteGraph n) : ℕ :=
  have hne : (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
      IsVertexCover G ⟨p.1, p.2⟩).Nonempty := by
    refine ⟨(Finset.univ, ∅), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro u _ _
    exact Or.inl (Finset.mem_univ u)
  (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
    IsVertexCover G ⟨p.1, p.2⟩).inf' hne fun p ↦ p.1.card + p.2.card

theorem card_le_maxMatchingSize_of_isMatching {G : BipartiteGraph n} {M : Finset (Fin n × Fin n)}
    (hM : IsMatching G M) : M.card ≤ maxMatchingSize G :=
  Finset.le_sup (f := Finset.card) (by simp [hM])

theorem card_eq_maxMatchingSize_of_isMaxMatching {G : BipartiteGraph n}
    {M : Finset (Fin n × Fin n)} (hM : IsMaxMatching G M) : M.card = maxMatchingSize G := by
  apply le_antisymm (card_le_maxMatchingSize_of_isMatching hM.1)
  refine Finset.sup_le fun M' hM' ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM'
  exact hM.2 M' hM'

theorem exists_isMaxMatching (G : BipartiteGraph n) :
    ∃ M : Finset (Fin n × Fin n), IsMaxMatching G M ∧ M.card = maxMatchingSize G := by
  obtain ⟨M, _, hM, _, _⟩ := exists_maxMatching_eq_minVertexCover G
  exact ⟨M, hM, card_eq_maxMatchingSize_of_isMaxMatching hM⟩

theorem minVertexCoverSize_le_of_isVertexCover {G : BipartiteGraph n}
    {C : VertexCover (Fin n) (Fin n)} (hC : IsVertexCover G C) :
    minVertexCoverSize G ≤ C.size := by
  unfold minVertexCoverSize
  exact Finset.inf'_le (f := fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1.card + p.2.card)
    (b := (C.left, C.right)) (by simpa using hC)

theorem size_eq_minVertexCoverSize_of_isMinVertexCover {G : BipartiteGraph n}
    {C : VertexCover (Fin n) (Fin n)} (hC : IsMinVertexCover G C) :
    C.size = minVertexCoverSize G := by
  apply le_antisymm _ (minVertexCoverSize_le_of_isVertexCover hC.1)
  unfold minVertexCoverSize
  refine Finset.le_inf' _ _ fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact hC.2 ⟨p.1, p.2⟩ hp

/-- **König's theorem**: for every bipartite graph `G`, `maxMatchingSize G = minVertexCoverSize G`.
Derived directly from `Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`. -/
theorem maxMatchingSize_eq_minVertexCoverSize (G : BipartiteGraph n) :
    maxMatchingSize G = minVertexCoverSize G := by
  obtain ⟨M, C, hM, hC, heq⟩ := exists_maxMatching_eq_minVertexCover G
  rw [← card_eq_maxMatchingSize_of_isMaxMatching hM,
    ← size_eq_minVertexCoverSize_of_isMinVertexCover hC, heq]

theorem card_le_n_of_isMatching {G : BipartiteGraph n} {M : Finset (Fin n × Fin n)}
    (hM : IsMatching G M) : M.card ≤ n := by
  have hC : IsVertexCover G ⟨Finset.univ, ∅⟩ := fun u _ _ ↦ Or.inl (Finset.mem_univ u)
  simpa [VertexCover.size] using card_le_size_of_matching_vertexCover hM hC

theorem maxMatchingSize_le_n (G : BipartiteGraph n) : maxMatchingSize G ≤ n := by
  obtain ⟨M, hM, hcard⟩ := exists_isMaxMatching G
  rw [← hcard]
  exact card_le_n_of_isMatching hM.1

theorem validMatchingSize_le_maxMatchingSize (G : BipartiteGraph n)
    (M : Finset (Fin n × Fin n)) : validMatchingSize G M ≤ maxMatchingSize G := by
  by_cases hM : IsMatching G M
  · rw [validMatchingSize_eq_card hM]
    exact card_le_maxMatchingSize_of_isMatching hM
  · rw [validMatchingSize_eq_zero hM]
    exact Nat.zero_le _

theorem validMatchingSize_le_n (G : BipartiteGraph n) (M : Finset (Fin n × Fin n)) :
    validMatchingSize G M ≤ n :=
  (validMatchingSize_le_maxMatchingSize G M).trans (maxMatchingSize_le_n G)

theorem maxMatchingSize_emptyGraph (n : ℕ) : maxMatchingSize (emptyGraph n) = 0 := by
  obtain ⟨M, hM, hcard⟩ := exists_isMaxMatching (emptyGraph n)
  rw [← hcard]
  have hMempty : M = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    have := hM.1.1 e he
    simp [emptyGraph] at this
  simp [hMempty]

theorem maxMatchingSize_singleEdgeGraph (u v : Fin n) :
    maxMatchingSize (singleEdgeGraph n u v) = 1 := by
  apply le_antisymm
  · rw [maxMatchingSize_eq_minVertexCoverSize]
    have hC : IsVertexCover (singleEdgeGraph n u v) ⟨{u}, ∅⟩ := by
      intro a b hab
      simp only [singleEdgeGraph, decide_eq_true_eq, Prod.mk.injEq] at hab
      exact Or.inl (by simp [hab.1])
    simpa [VertexCover.size] using minVertexCoverSize_le_of_isVertexCover hC
  · have hM : IsMatching (singleEdgeGraph n u v) {(u, v)} := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp only [Finset.mem_singleton] at he
        simp [he, singleEdgeGraph]
      · intro a b₁ b₂ h₁ h₂
        simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
        rw [h₁.2, h₂.2]
      · intro a₁ a₂ b h₁ h₂
        simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
        rw [h₁.1, h₂.1]
    simpa using card_le_maxMatchingSize_of_isMatching hM

/-- A fractional matching on `G` assigns nonnegative weights to edges of `G` such that the total
incident weight at every left and right vertex is at most `1`. -/
def IsFractionalMatching (G : BipartiteGraph n) (x : Fin n × Fin n → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧
    (∀ e, G e = false → x e = 0) ∧
    (∀ u : Fin n, ∑ v : Fin n, x (u, v) ≤ 1) ∧
    (∀ v : Fin n, ∑ u : Fin n, x (u, v) ≤ 1)

theorem isFractionalMatching_iff {G : BipartiteGraph n} {x : Fin n × Fin n → ℝ} :
    IsFractionalMatching G x ↔
      (∀ e, 0 ≤ x e) ∧ (∀ e, G e = false → x e = 0) ∧
      (∀ u : Fin n, ∑ v : Fin n, x (u, v) ≤ 1) ∧
      (∀ v : Fin n, ∑ u : Fin n, x (u, v) ≤ 1) := by rfl

/-- The total weight `∑_e x_e` of a fractional matching. -/
def fractionalMatchingValue (x : Fin n × Fin n → ℝ) : ℝ :=
  ∑ e : Fin n × Fin n, x e

theorem fractionalMatchingValue_eq_sum (x : Fin n × Fin n → ℝ) :
    fractionalMatchingValue x = ∑ e : Fin n × Fin n, x e := by rfl

/-- Weak duality between fractional matchings and vertex covers: `∑_e x_e ≤ |C|`. -/
theorem fractionalMatchingValue_le_vertexCover_size {G : BipartiteGraph n}
    {x : Fin n × Fin n → ℝ} (hx : IsFractionalMatching G x)
    {C : VertexCover (Fin n) (Fin n)} (hC : IsVertexCover G C) :
    fractionalMatchingValue x ≤ (C.size : ℝ) := by
  obtain ⟨hnn, hsupp, hL, hR⟩ := hx
  calc
    fractionalMatchingValue x = ∑ u : Fin n, ∑ v : Fin n, x (u, v) := by
      unfold fractionalMatchingValue
      exact Fintype.sum_prod_type x
    _ ≤ ∑ u : Fin n, ∑ v : Fin n,
          ((if u ∈ C.left then x (u, v) else 0) + (if v ∈ C.right then x (u, v) else 0)) := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      by_cases huv : G (u, v) = true
      · rcases hC u v huv with hu | hv
        · simp only [hu, ↓reduceIte]
          split_ifs <;> linarith [hnn (u, v)]
        · simp only [hv, ↓reduceIte]
          split_ifs <;> linarith [hnn (u, v)]
      · have hf : G (u, v) = false := Bool.eq_false_iff.mpr huv
        rw [hsupp (u, v) hf]
        simp
    _ = (∑ u ∈ C.left, ∑ v : Fin n, x (u, v)) + (∑ v ∈ C.right, ∑ u : Fin n, x (u, v)) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · have h1 : ∀ u : Fin n, (∑ v : Fin n, if u ∈ C.left then x (u, v) else 0) =
            if u ∈ C.left then ∑ v : Fin n, x (u, v) else 0 := by
          intro u; split_ifs <;> simp
        simp only [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · rw [Finset.sum_comm]
        have h2 : ∀ v : Fin n, (∑ u : Fin n, if v ∈ C.right then x (u, v) else 0) =
            if v ∈ C.right then ∑ u : Fin n, x (u, v) else 0 := by
          intro v; split_ifs <;> simp
        simp only [h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ (∑ _u ∈ C.left, (1 : ℝ)) + (∑ _v ∈ C.right, (1 : ℝ)) := by
      exact add_le_add (Finset.sum_le_sum fun u _ ↦ hL u) (Finset.sum_le_sum fun v _ ↦ hR v)
    _ = (C.size : ℝ) := by
      simp [VertexCover.size]

/-- Indicator fractional matching of an integral matching `M`. -/
def matchingIndicator (M : Finset (Fin n × Fin n)) : Fin n × Fin n → ℝ :=
  fun e ↦ if e ∈ M then 1 else 0

theorem isFractionalMatching_matchingIndicator {G : BipartiteGraph n}
    {M : Finset (Fin n × Fin n)} (hM : IsMatching G M) :
    IsFractionalMatching G (matchingIndicator M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    unfold matchingIndicator
    split_ifs <;> norm_num
  · intro e hf
    unfold matchingIndicator
    have he : e ∉ M := fun h ↦ by
      have := hM.1 e h
      rw [hf] at this
      exact Bool.noConfusion this
    simp [he]
  · intro u
    unfold matchingIndicator
    have hcard : (Finset.univ.filter fun v : Fin n ↦ (u, v) ∈ M).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hM.2.1 u v₁ v₂ hv₁ hv₂
    have hsum : ∑ v : Fin n, (if (u, v) ∈ M then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun v : Fin n ↦ (u, v) ∈ M).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hsum]
    exact_mod_cast hcard
  · intro v
    unfold matchingIndicator
    have hcard : (Finset.univ.filter fun u : Fin n ↦ (u, v) ∈ M).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact hM.2.2 u₁ u₂ v hu₁ hu₂
    have hsum : ∑ u : Fin n, (if (u, v) ∈ M then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun u : Fin n ↦ (u, v) ∈ M).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hsum]
    exact_mod_cast hcard

theorem fractionalMatchingValue_matchingIndicator (M : Finset (Fin n × Fin n)) :
    fractionalMatchingValue (matchingIndicator M) = (M.card : ℝ) := by
  unfold fractionalMatchingValue matchingIndicator
  simp

/-- For every bipartite graph `G`, every fractional matching has total weight at most `μ(G)`. -/
theorem fractionalMatchingValue_le_maxMatchingSize {G : BipartiteGraph n}
    {x : Fin n × Fin n → ℝ} (hx : IsFractionalMatching G x) :
    fractionalMatchingValue x ≤ (maxMatchingSize G : ℝ) := by
  obtain ⟨M', C', hM', hC', heq'⟩ := exists_maxMatching_eq_minVertexCover G
  have h1 := fractionalMatchingValue_le_vertexCover_size hx hC'.1
  rw [← heq', card_eq_maxMatchingSize_of_isMaxMatching hM'] at h1
  exact h1

/-- A matching `M` is maximal in `G` if no edge of `G` has both endpoints unmatched by `M`. -/
def IsMaximalMatching (G : BipartiteGraph n) (M : Finset (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧
    ∀ u v : Fin n, G (u, v) = true → (∃ v', (u, v') ∈ M) ∨ (∃ u', (u', v) ∈ M)

theorem isMaximalMatching_iff {G : BipartiteGraph n} {M : Finset (Fin n × Fin n)} :
    IsMaximalMatching G M ↔
      IsMatching G M ∧
        ∀ u v : Fin n, G (u, v) = true → (∃ v', (u, v') ∈ M) ∨ (∃ u', (u', v) ∈ M) := by rfl

/-- The endpoints of a maximal matching form a vertex cover of size `2 |M|`, hence
`μ(G) ≤ 2 |M|`. -/
theorem maxMatchingSize_le_two_mul_of_isMaximalMatching {G : BipartiteGraph n}
    {M : Finset (Fin n × Fin n)} (hM : IsMaximalMatching G M) :
    maxMatchingSize G ≤ 2 * M.card := by
  let C : VertexCover (Fin n) (Fin n) := ⟨M.image Prod.fst, M.image Prod.snd⟩
  have hC : IsVertexCover G C := by
    intro u v huv
    rcases hM.2 u v huv with ⟨v', hv'⟩ | ⟨u', hu'⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨(u, v'), hv', rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨(u', v), hu', rfl⟩)
  rw [maxMatchingSize_eq_minVertexCoverSize]
  calc
    minVertexCoverSize G ≤ C.size := minVertexCoverSize_le_of_isVertexCover hC
    _ = (M.image Prod.fst).card + (M.image Prod.snd).card := rfl
    _ ≤ M.card + M.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * M.card := (two_mul _).symm

end GraphBasics

/-! ### Demand queries and Demand-OR queries -/

/-- A demand query `q = (u, perm)` consists of a left vertex `u ∈ Fin n` and an ordering
`perm : Equiv.Perm (Fin n)` of the right vertices `R = Fin n`, where `perm i` is the `i`-th
vertex in preference order. -/
@[ext]
structure DemandQuery (n : ℕ) where
  /-- The queried left vertex `u_q ∈ L`. -/
  u : Fin n
  /-- The preference ordering `σ_q` of `R`. -/
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

/-- A Demand-OR query `(u, set)` asks whether `u ∈ L` has a neighbour in `set ⊆ R`. -/
@[ext]
structure DemandORQuery (n : ℕ) where
  /-- The queried left vertex `u ∈ L`. -/
  u : Fin n
  /-- The queried subset `S ⊆ R`. -/
  set : Finset (Fin n)
  deriving DecidableEq

section QuerySemantics

variable {n : ℕ}

/-- The oracle response `dem(q)` to a demand query `q` on `G`: the earliest neighbour of `q.u`
under `q.perm`, or `none` (`⊥`) if `q.u` has no neighbour. -/
def dem (G : BipartiteGraph n) (q : DemandQuery n) : Option (Fin n) :=
  let hits := Finset.univ.filter fun i : Fin n ↦ G (q.u, q.perm i) = true
  if h : hits.Nonempty then some (q.perm (hits.min' h)) else none

theorem dem_eq_some_iff {G : BipartiteGraph n} {q : DemandQuery n} {v : Fin n} :
    dem G q = some v ↔
      G (q.u, v) = true ∧ ∀ w : Fin n, q.perm.symm w < q.perm.symm v → G (q.u, w) = false := by
  unfold dem
  dsimp only
  set hits := Finset.univ.filter fun i : Fin n ↦ G (q.u, q.perm i) = true
  constructor
  · intro h
    by_cases hne : hits.Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have hmin : hits.min' hne ∈ hits := Finset.min'_mem hits hne
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hmin
      refine ⟨hmin, fun w hw ↦ ?_⟩
      rw [Equiv.symm_apply_apply] at hw
      by_contra htrue
      have htr : G (q.u, w) = true := Bool.eq_true_of_not_eq_false htrue
      have hmem : q.perm.symm w ∈ hits := by
        simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact htr
      have hle := Finset.min'_le hits _ hmem
      exact not_lt_of_ge hle hw
    · simp only [hne, ↓reduceDIte] at h
      cases h
  · rintro ⟨hv, hprev⟩
    have hvmem : q.perm.symm v ∈ hits := by
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hv
    have hne : hits.Nonempty := ⟨q.perm.symm v, hvmem⟩
    simp only [hne, ↓reduceDIte]
    congr 1
    have hle : hits.min' hne ≤ q.perm.symm v := Finset.min'_le hits _ hvmem
    have heq : hits.min' hne = q.perm.symm v := by
      by_contra hneq
      have hlt : hits.min' hne < q.perm.symm v := lt_of_le_of_ne hle hneq
      have hmem := Finset.min'_mem hits hne
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hlt' : q.perm.symm (q.perm (hits.min' hne)) < q.perm.symm v := by
        simpa using hlt
      have hfalse := hprev (q.perm (hits.min' hne)) hlt'
      rw [hfalse] at hmem
      exact Bool.noConfusion hmem
    rw [heq, Equiv.apply_symm_apply]

theorem dem_eq_none_iff {G : BipartiteGraph n} {q : DemandQuery n} :
    dem G q = none ↔ ∀ v : Fin n, G (q.u, v) = false := by
  unfold dem
  dsimp only
  set hits := Finset.univ.filter fun i : Fin n ↦ G (q.u, q.perm i) = true
  constructor
  · intro h
    by_cases hne : hits.Nonempty
    · simp only [hne, ↓reduceDIte] at h
      cases h
    · intro v
      by_contra hne_f
      have htr : G (q.u, v) = true := Bool.eq_true_of_not_eq_false hne_f
      exact hne ⟨q.perm.symm v, by simp [hits, htr]⟩
  · intro hall
    have hempty : ¬ hits.Nonempty := by
      rintro ⟨i, hi⟩
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hall (q.perm i)] at hi
      exact Bool.noConfusion hi
    simp only [hempty, ↓reduceDIte]

/-- Edges certified present by a single demand query `q` on `G` (`YES(q)`). -/
def yesQuery (G : BipartiteGraph n) (q : DemandQuery n) : Finset (Fin n × Fin n) :=
  match dem G q with
  | some v => {(q.u, v)}
  | none => ∅

/-- Pairs certified absent by a single demand query `q` on `G` (`NO(q)`). -/
def noQuery (G : BipartiteGraph n) (q : DemandQuery n) : Finset (Fin n × Fin n) :=
  match dem G q with
  | some v =>
      (Finset.univ.filter fun w : Fin n ↦ q.perm.symm w < q.perm.symm v).image (q.u, ·)
  | none => Finset.univ.image (q.u, ·)

/-- Certified edges `YES(Q)` for a query set `Q` (`def:yes-no-uncert`). -/
def yesSet (G : BipartiteGraph n) (Q : List (DemandQuery n)) : Finset (Fin n × Fin n) :=
  Q.foldr (fun q acc ↦ yesQuery G q ∪ acc) ∅

/-- Certified non-edges `NO(Q)` for a query set `Q` (`def:yes-no-uncert`). -/
def noSet (G : BipartiteGraph n) (Q : List (DemandQuery n)) : Finset (Fin n × Fin n) :=
  Q.foldr (fun q acc ↦ noQuery G q ∪ acc) ∅

/-- Certified edges incident to a right vertex `v ∈ R` (`def:yes-no-edge-v`). -/
def yesAt (G : BipartiteGraph n) (v : Fin n) (Q : List (DemandQuery n)) :
    Finset (Fin n × Fin n) :=
  (yesSet G Q).filter fun e ↦ e.2 = v

/-- Certified non-edges incident to a right vertex `v ∈ R` (`def:yes-no-edge-v`). -/
def noAt (G : BipartiteGraph n) (v : Fin n) (Q : List (DemandQuery n)) :
    Finset (Fin n × Fin n) :=
  (noSet G Q).filter fun e ↦ e.2 = v

theorem mem_yesSet_iff {G : BipartiteGraph n} {Q : List (DemandQuery n)} {e : Fin n × Fin n} :
    e ∈ yesSet G Q ↔ ∃ q ∈ Q, e ∈ yesQuery G q := by
  induction Q with
  | nil => simp [yesSet]
  | cons q qs ih =>
    change e ∈ yesQuery G q ∪ yesSet G qs ↔ _
    rw [Finset.mem_union, ih]
    simp

theorem mem_noSet_iff {G : BipartiteGraph n} {Q : List (DemandQuery n)} {e : Fin n × Fin n} :
    e ∈ noSet G Q ↔ ∃ q ∈ Q, e ∈ noQuery G q := by
  induction Q with
  | nil => simp [noSet]
  | cons q qs ih =>
    change e ∈ noQuery G q ∪ noSet G qs ↔ _
    rw [Finset.mem_union, ih]
    simp

theorem yesQuery_sound {G : BipartiteGraph n} {q : DemandQuery n} {e : Fin n × Fin n}
    (he : e ∈ yesQuery G q) : G e = true := by
  unfold yesQuery at he
  cases h : dem G q with
  | none => simp [h] at he
  | some v =>
    simp only [h, Finset.mem_singleton] at he
    subst he
    exact (dem_eq_some_iff.mp h).1

theorem noQuery_sound {G : BipartiteGraph n} {q : DemandQuery n} {e : Fin n × Fin n}
    (he : e ∈ noQuery G q) : G e = false := by
  unfold noQuery at he
  cases h : dem G q with
  | none =>
    simp only [h, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨w, rfl⟩
    exact dem_eq_none_iff.mp h w
  | some v =>
    simp only [h, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨w, hw, rfl⟩
    exact (dem_eq_some_iff.mp h).2 w hw

theorem yesSet_sound {G : BipartiteGraph n} {Q : List (DemandQuery n)} {e : Fin n × Fin n}
    (he : e ∈ yesSet G Q) : G e = true := by
  rcases mem_yesSet_iff.mp he with ⟨q, _, hq⟩
  exact yesQuery_sound hq

theorem noSet_sound {G : BipartiteGraph n} {Q : List (DemandQuery n)} {e : Fin n × Fin n}
    (he : e ∈ noSet G Q) : G e = false := by
  rcases mem_noSet_iff.mp he with ⟨q, _, hq⟩
  exact noQuery_sound hq

/-- Demand-OR oracle response: returns `true` iff `q.u` has a neighbour in `q.set`. -/
def demOR (G : BipartiteGraph n) (q : DemandORQuery n) : Bool :=
  decide (∃ v ∈ q.set, G (q.u, v) = true)

theorem demOR_eq_true_iff {G : BipartiteGraph n} {q : DemandORQuery n} :
    demOR G q = true ↔ ∃ v ∈ q.set, G (q.u, v) = true := by
  simp [demOR]

theorem demOR_eq_false_iff {G : BipartiteGraph n} {q : DemandORQuery n} :
    demOR G q = false ↔ ∀ v ∈ q.set, G (q.u, v) = false := by
  simp [demOR]

/-- Construct a permutation of `Fin n` that places all elements of `S` before all elements of
`Sᶜ`. -/
noncomputable def permWithPrefix (S : Finset (Fin n)) : Equiv.Perm (Fin n) := by
  classical
  let e1 : Fin S.card ≃ { v : Fin n // v ∈ S } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e2 : Fin Sᶜ.card ≃ { v : Fin n // v ∈ Sᶜ } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  have hsum : S.card + Sᶜ.card = n := by
    have := Finset.card_add_card_compl S
    simp only [Fintype.card_fin] at this
    exact this
  let eSum : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum)
  let eSplit : { v : Fin n // v ∈ S } ⊕ { v : Fin n // v ∈ Sᶜ } ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦
        if h : v ∈ S then Sum.inl ⟨v, h⟩ else Sum.inr ⟨v, Finset.mem_compl.mpr h⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · have hnot : v ∉ S := Finset.mem_compl.mp hv
          simp [hnot]
      right_inv := by
        intro v
        by_cases h : v ∈ S <;> simp [h] }
  exact eSum.symm.trans ((Equiv.sumCongr e1 e2).trans eSplit)

theorem permWithPrefix_lt_iff (S : Finset (Fin n)) (v : Fin n) :
    ((permWithPrefix S).symm v).val < S.card ↔ v ∈ S := by
  classical
  unfold permWithPrefix
  simp only [Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_symm, Equiv.coe_fn_symm_mk]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceDIte, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_symm, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
      iff_true]
    exact ((Fintype.equivFinOfCardEq (Fintype.card_coe S)) ⟨v, hv⟩).isLt
  · simp only [hv, ↓reduceDIte, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_symm, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      iff_false]
    omega

/-- A demand query placing `S` first returns a vertex in `S` iff `u` has a neighbour in `S`. -/
theorem dem_permWithPrefix_mem_iff (G : BipartiteGraph n) (u : Fin n) (S : Finset (Fin n)) :
    (∃ v ∈ S, dem G ⟨u, permWithPrefix S⟩ = some v) ↔ ∃ v ∈ S, G (u, v) = true := by
  constructor
  · rintro ⟨v, hvS, hdem⟩
    exact ⟨v, hvS, (dem_eq_some_iff.mp hdem).1⟩
  · rintro ⟨w, hwS, hGw⟩
    cases hdem : dem G ⟨u, permWithPrefix S⟩ with
    | none =>
      have := dem_eq_none_iff.mp hdem w
      rw [hGw] at this
      exact Bool.noConfusion this
    | some v =>
      refine ⟨v, ?_, rfl⟩
      by_contra hvnot
      have hwlt : ((permWithPrefix S).symm w).val < S.card :=
        (permWithPrefix_lt_iff S w).mpr hwS
      have hvge : S.card ≤ ((permWithPrefix S).symm v).val := by
        by_contra hlt
        exact hvnot ((permWithPrefix_lt_iff S v).mp (lt_of_not_ge hlt))
      have hlt : (permWithPrefix S).symm w < (permWithPrefix S).symm v :=
        Fin.lt_def.mpr (lt_of_lt_of_le hwlt hvge)
      have hfalse := (dem_eq_some_iff.mp hdem).2 w hlt
      rw [hGw] at hfalse
      exact Bool.noConfusion hfalse

end QuerySemantics

/-! ### Adaptive `k`-round deterministic and randomised query algorithms -/

/-- A deterministic `k`-round demand-query algorithm on `n`-vertex bipartite graphs issuing at most
`q` queries per round and returning a value of type `α`. All queries in a round are chosen before
any response in that round is observed. -/
inductive DetDemandAlg (n : ℕ) (α : Type u) : ℕ → ℕ → Type u
  | done {q : ℕ} (out : α) : DetDemandAlg n α 0 q
  | step {k q : ℕ}
      (queries : List (DemandQuery n))
      (hcard : queries.length ≤ q)
      (next : (Fin queries.length → Option (Fin n)) → DetDemandAlg n α k q) :
      DetDemandAlg n α (k + 1) q

/-- A deterministic `k`-round Demand-OR algorithm on `n`-vertex bipartite graphs issuing at most `q`
queries per round and returning a value of type `α`. -/
inductive DetDemandORAlg (n : ℕ) (α : Type u) : ℕ → ℕ → Type u
  | done {q : ℕ} (out : α) : DetDemandORAlg n α 0 q
  | step {k q : ℕ}
      (queries : List (DemandORQuery n))
      (hcard : queries.length ≤ q)
      (next : (Fin queries.length → Bool) → DetDemandORAlg n α k q) :
      DetDemandORAlg n α (k + 1) q

namespace DetDemandAlg

/-- Evaluate a deterministic demand-query algorithm on graph `G`. -/
def eval {n k q : ℕ} {α : Type u} (G : BipartiteGraph n) : DetDemandAlg n α k q → α
  | .done out => out
  | .step queries _ next =>
      eval G (next fun i ↦ dem G queries[i])

@[simp]
theorem eval_done {n q : ℕ} {α : Type u} (G : BipartiteGraph n) (out : α) :
    (DetDemandAlg.done (n := n) (q := q) out).eval G = out := by rfl

@[simp]
theorem eval_step {n k q : ℕ} {α : Type u} (G : BipartiteGraph n)
    (queries : List (DemandQuery n)) (hcard : queries.length ≤ q)
    (next : (Fin queries.length → Option (Fin n)) → DetDemandAlg n α k q) :
    (DetDemandAlg.step queries hcard next).eval G =
      (next fun i ↦ dem G queries[i]).eval G := by rfl

/-- All queries asked across all rounds during the execution on `G`. -/
def allQueries {n k q : ℕ} {α : Type u} (G : BipartiteGraph n) :
    DetDemandAlg n α k q → List (DemandQuery n)
  | .done _ => []
  | .step queries _ next =>
      queries ++ allQueries G (next fun i ↦ dem G queries[i])

@[simp]
theorem allQueries_done {n q : ℕ} {α : Type u} (G : BipartiteGraph n) (out : α) :
    (DetDemandAlg.done (n := n) (q := q) out).allQueries G = [] := by rfl

@[simp]
theorem allQueries_step {n k q : ℕ} {α : Type u} (G : BipartiteGraph n)
    (queries : List (DemandQuery n)) (hcard : queries.length ≤ q)
    (next : (Fin queries.length → Option (Fin n)) → DetDemandAlg n α k q) :
    (DetDemandAlg.step queries hcard next).allQueries G =
      queries ++ (next fun i ↦ dem G queries[i]).allQueries G := by rfl

/-- Total number of queries asked by a `k`-round `q`-per-round algorithm is at most `k * q`. -/
theorem length_allQueries_le {n k q : ℕ} {α : Type u} (G : BipartiteGraph n)
    (alg : DetDemandAlg n α k q) : (alg.allQueries G).length ≤ k * q := by
  induction alg with
  | done _ => simp [allQueries]
  | step queries hcard next ih =>
    simp only [allQueries, List.length_append]
    have hnext := ih (fun i ↦ dem G queries[i])
    calc
      queries.length + (allQueries G _).length ≤ _ + _ := add_le_add hcard hnext
      _ = _ := by ring

/-- Indistinguishability: if `G₁` and `G₂` return identical answers to all queries asked along the
execution on `G₁`, then the algorithm produces the same output on `G₁` and `G₂`. -/
theorem eval_eq_of_agrees {n k q : ℕ} {α : Type u} {G₁ G₂ : BipartiteGraph n}
    (alg : DetDemandAlg n α k q)
    (hagree : ∀ query ∈ alg.allQueries G₁, dem G₁ query = dem G₂ query) :
    alg.eval G₁ = alg.eval G₂ := by
  induction alg with
  | done _ => rfl
  | step queries _ next ih =>
    simp only [eval]
    have hvec : (fun i : Fin queries.length ↦ dem G₁ queries[i]) =
        (fun i : Fin queries.length ↦ dem G₂ queries[i]) := by
      funext i
      exact hagree queries[i] (List.mem_append_left _ (List.getElem_mem i.isLt))
    rw [← hvec]
    exact ih (fun i ↦ dem G₁ queries[i]) fun query hq ↦
      hagree query (List.mem_append_right _ hq)

/-- Post-process the output of a demand-query algorithm without making extra queries. -/
def map {n k q : ℕ} {α β : Type u} (f : α → β) : DetDemandAlg n α k q → DetDemandAlg n β k q
  | .done out => .done (f out)
  | .step queries hcard next => .step queries hcard fun ans ↦ map f (next ans)

@[simp]
theorem eval_map {n k q : ℕ} {α β : Type u} (f : α → β) (alg : DetDemandAlg n α k q)
    (G : BipartiteGraph n) : (alg.map f).eval G = f (alg.eval G) := by
  induction alg with
  | done _ => rfl
  | step queries _ next ih => exact ih _

/-- Relax the per-round query budget from `q₁` to `q₂ ≥ q₁`. -/
def weakenBudget {n k q₁ q₂ : ℕ} {α : Type u} (hq : q₁ ≤ q₂) :
    DetDemandAlg n α k q₁ → DetDemandAlg n α k q₂
  | .done out => .done out
  | .step queries hcard next =>
      .step queries (hcard.trans hq) fun ans ↦ weakenBudget hq (next ans)

@[simp]
theorem eval_weakenBudget {n k q₁ q₂ : ℕ} {α : Type u} (hq : q₁ ≤ q₂)
    (alg : DetDemandAlg n α k q₁) (G : BipartiteGraph n) :
    (alg.weakenBudget hq).eval G = alg.eval G := by
  induction alg with
  | done _ => rfl
  | step queries _ next ih => exact ih _ hq

/-- Pad with empty rounds to increase the round budget from `k₁` to `k₁ + d`. -/
def padRounds {n k q : ℕ} {α : Type u} (d : ℕ) :
    DetDemandAlg n α k q → DetDemandAlg n α (k + d) q :=
  match d with
  | 0 => id
  | d + 1 => fun alg ↦ .step [] (Nat.zero_le q) fun _ ↦ padRounds d alg

@[simp]
theorem eval_padRounds {n k q : ℕ} {α : Type u} (d : ℕ) (alg : DetDemandAlg n α k q)
    (G : BipartiteGraph n) : (alg.padRounds d).eval G = alg.eval G := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

/-- Sequential composition of a `k₁`-round algorithm and a `k₂`-round continuation. -/
def bind {n k₁ k₂ q : ℕ} {α β : Type u} :
    DetDemandAlg n α k₁ q → (α → DetDemandAlg n β k₂ q) → DetDemandAlg n β (k₁ + k₂) q
  | .done out, cont => (Nat.zero_add k₂).symm ▸ cont out
  | .step queries hcard next, cont =>
      by
        rename_i k'
        have h : (k' + k₂) + 1 = (k' + 1) + k₂ := by omega
        exact h ▸ .step queries hcard fun ans ↦ bind (next ans) cont

@[simp]
theorem eval_bind {n k₁ k₂ q : ℕ} {α β : Type u} (alg : DetDemandAlg n α k₁ q)
    (cont : α → DetDemandAlg n β k₂ q) (G : BipartiteGraph n) :
    (alg.bind cont).eval G = (cont (alg.eval G)).eval G := by
  have hcast : ∀ (m₁ m₂ q' : ℕ) (heq : m₁ = m₂) (a : DetDemandAlg n β m₁ q'),
      (heq ▸ a).eval G = a.eval G := by
    rintro m₁ _ q' rfl a; rfl
  induction alg with
  | done out =>
    simp only [bind, eval]
    rw [hcast]
  | step queries _ next ih =>
    simp only [bind]
    rw [hcast]
    exact ih _ cont

end DetDemandAlg

namespace DetDemandORAlg

/-- Evaluate a deterministic Demand-OR algorithm on graph `G`. -/
def eval {n k q : ℕ} {α : Type u} (G : BipartiteGraph n) : DetDemandORAlg n α k q → α
  | .done out => out
  | .step queries _ next =>
      eval G (next fun i ↦ demOR G queries[i])

@[simp]
theorem eval_done {n q : ℕ} {α : Type u} (G : BipartiteGraph n) (out : α) :
    (DetDemandORAlg.done (n := n) (q := q) out).eval G = out := by rfl

@[simp]
theorem eval_step {n k q : ℕ} {α : Type u} (G : BipartiteGraph n)
    (queries : List (DemandORQuery n)) (hcard : queries.length ≤ q)
    (next : (Fin queries.length → Bool) → DetDemandORAlg n α k q) :
    (DetDemandORAlg.step queries hcard next).eval G =
      (next fun i ↦ demOR G queries[i]).eval G := by rfl

/-- All Demand-OR queries asked during the execution on `G`. -/
def allQueries {n k q : ℕ} {α : Type u} (G : BipartiteGraph n) :
    DetDemandORAlg n α k q → List (DemandORQuery n)
  | .done _ => []
  | .step queries _ next =>
      queries ++ allQueries G (next fun i ↦ demOR G queries[i])

@[simp]
theorem allQueries_done {n q : ℕ} {α : Type u} (G : BipartiteGraph n) (out : α) :
    (DetDemandORAlg.done (n := n) (q := q) out).allQueries G = [] := by rfl

@[simp]
theorem allQueries_step {n k q : ℕ} {α : Type u} (G : BipartiteGraph n)
    (queries : List (DemandORQuery n)) (hcard : queries.length ≤ q)
    (next : (Fin queries.length → Bool) → DetDemandORAlg n α k q) :
    (DetDemandORAlg.step queries hcard next).allQueries G =
      queries ++ (next fun i ↦ demOR G queries[i]).allQueries G := by rfl

/-- Indistinguishability for Demand-OR algorithms. -/
theorem eval_eq_of_agrees {n k q : ℕ} {α : Type u} {G₁ G₂ : BipartiteGraph n}
    (alg : DetDemandORAlg n α k q)
    (hagree : ∀ query ∈ alg.allQueries G₁, demOR G₁ query = demOR G₂ query) :
    alg.eval G₁ = alg.eval G₂ := by
  induction alg with
  | done _ => rfl
  | step queries _ next ih =>
    simp only [eval]
    have hvec : (fun i : Fin queries.length ↦ demOR G₁ queries[i]) =
        (fun i : Fin queries.length ↦ demOR G₂ queries[i]) := by
      funext i
      exact hagree queries[i] (List.mem_append_left _ (List.getElem_mem i.isLt))
    rw [← hvec]
    exact ih (fun i ↦ demOR G₁ queries[i]) fun query hq ↦
      hagree query (List.mem_append_right _ hq)

/-- Post-process the output of a Demand-OR algorithm. -/
def map {n k q : ℕ} {α β : Type u} (f : α → β) :
    DetDemandORAlg n α k q → DetDemandORAlg n β k q
  | .done out => .done (f out)
  | .step queries hcard next => .step queries hcard fun ans ↦ map f (next ans)

@[simp]
theorem eval_map {n k q : ℕ} {α β : Type u} (f : α → β) (alg : DetDemandORAlg n α k q)
    (G : BipartiteGraph n) : (alg.map f).eval G = f (alg.eval G) := by
  induction alg with
  | done _ => rfl
  | step queries _ next ih => exact ih _

/-- Relax the per-round query budget of a Demand-OR algorithm. -/
def weakenBudget {n k q₁ q₂ : ℕ} {α : Type u} (hq : q₁ ≤ q₂) :
    DetDemandORAlg n α k q₁ → DetDemandORAlg n α k q₂
  | .done out => .done out
  | .step queries hcard next =>
      .step queries (hcard.trans hq) fun ans ↦ weakenBudget hq (next ans)

@[simp]
theorem eval_weakenBudget {n k q₁ q₂ : ℕ} {α : Type u} (hq : q₁ ≤ q₂)
    (alg : DetDemandORAlg n α k q₁) (G : BipartiteGraph n) :
    (alg.weakenBudget hq).eval G = alg.eval G := by
  induction alg with
  | done _ => rfl
  | step queries _ next ih => exact ih _ hq

/-- Pad with empty rounds. -/
def padRounds {n k q : ℕ} {α : Type u} (d : ℕ) :
    DetDemandORAlg n α k q → DetDemandORAlg n α (k + d) q :=
  match d with
  | 0 => id
  | d + 1 => fun alg ↦ .step [] (Nat.zero_le q) fun _ ↦ padRounds d alg

@[simp]
theorem eval_padRounds {n k q : ℕ} {α : Type u} (d : ℕ) (alg : DetDemandORAlg n α k q)
    (G : BipartiteGraph n) : (alg.padRounds d).eval G = alg.eval G := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

/-- Sequential composition of Demand-OR algorithms. -/
def bind {n k₁ k₂ q : ℕ} {α β : Type u} :
    DetDemandORAlg n α k₁ q → (α → DetDemandORAlg n β k₂ q) → DetDemandORAlg n β (k₁ + k₂) q
  | .done out, cont => (Nat.zero_add k₂).symm ▸ cont out
  | .step queries hcard next, cont =>
      by
        rename_i k'
        have h : (k' + k₂) + 1 = (k' + 1) + k₂ := by omega
        exact h ▸ .step queries hcard fun ans ↦ bind (next ans) cont

@[simp]
theorem eval_bind {n k₁ k₂ q : ℕ} {α β : Type u} (alg : DetDemandORAlg n α k₁ q)
    (cont : α → DetDemandORAlg n β k₂ q) (G : BipartiteGraph n) :
    (alg.bind cont).eval G = (cont (alg.eval G)).eval G := by
  have hcast : ∀ (m₁ m₂ q' : ℕ) (heq : m₁ = m₂) (a : DetDemandORAlg n β m₁ q'),
      (heq ▸ a).eval G = a.eval G := by
    rintro m₁ _ q' rfl a; rfl
  induction alg with
  | done out =>
    simp only [bind, eval]
    rw [hcast]
  | step queries _ next ih =>
    simp only [bind]
    rw [hcast]
    exact ih _ cont

/-- Parallel execution of two `k`-round Demand-OR algorithms with per-round budgets `q₁` and `q₂`,
yielding a `k`-round algorithm with per-round budget `q₁ + q₂`. -/
def par {n k q₁ q₂ : ℕ} {α β : Type u} :
    DetDemandORAlg n α k q₁ → DetDemandORAlg n β k q₂ → DetDemandORAlg n (α × β) k (q₁ + q₂)
  | .done a, .done b => .done (a, b)
  | .step qs₁ h₁ next₁, .step qs₂ h₂ next₂ =>
      .step (qs₁ ++ qs₂) (by rw [List.length_append]; exact add_le_add h₁ h₂) fun ans ↦
        let ans₁ : Fin qs₁.length → Bool := fun i ↦
          ans ⟨i.1, by rw [List.length_append]; omega⟩
        let ans₂ : Fin qs₂.length → Bool := fun j ↦
          ans ⟨qs₁.length + j.1, by rw [List.length_append]; omega⟩
        par (next₁ ans₁) (next₂ ans₂)

@[simp]
theorem eval_par {n k q₁ q₂ : ℕ} {α β : Type u}
    (alg₁ : DetDemandORAlg n α k q₁) (alg₂ : DetDemandORAlg n β k q₂) (G : BipartiteGraph n) :
    (alg₁.par alg₂).eval G = (alg₁.eval G, alg₂.eval G) := by
  induction alg₁ with
  | done a =>
    cases alg₂ with
    | done b => rfl
  | step qs₁ h₁ next₁ ih₁ =>
    cases alg₂ with
    | step qs₂ h₂ next₂ =>
      simp only [par, eval, Fin.getElem_fin]
      have hL : (fun i : Fin qs₁.length ↦
          demOR G ((qs₁ ++ qs₂)[i.1]'(by rw [List.length_append]; omega))) =
          (fun i : Fin qs₁.length ↦ demOR G qs₁[i.1]) := by
        funext i
        rw [List.getElem_append_left i.isLt]
      have hR : (fun j : Fin qs₂.length ↦
          demOR G ((qs₁ ++ qs₂)[qs₁.length + j.1]'(by rw [List.length_append]; omega))) =
          (fun j : Fin qs₂.length ↦ demOR G qs₂[j.1]) := by
        funext j
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      rw [hL, hR]
      exact ih₁ _ _

/-- Parallel execution of a list of `m` Demand-OR algorithms of `k` rounds and per-round budget
`q` each, yielding a `k`-round algorithm with per-round budget `m * q`. -/
def parList {n k q : ℕ} {α : Type u} :
    (algs : List (DetDemandORAlg n α k q)) → DetDemandORAlg n (List α) k (algs.length * q)
  | [] =>
      let rec emptyAlg : (r : ℕ) → DetDemandORAlg n (List α) r 0
        | 0 => .done []
        | r + 1 => .step [] le_rfl fun _ ↦ emptyAlg r
      (Nat.zero_mul q).symm ▸ emptyAlg k
  | alg :: rest =>
      have hbud : q + rest.length * q = (rest.length + 1) * q := by ring
      hbud ▸ ((alg.par (parList rest)).map fun p ↦ p.1 :: p.2)

@[simp]
theorem eval_parList {n k q : ℕ} {α : Type u} (algs : List (DetDemandORAlg n α k q))
    (G : BipartiteGraph n) : (parList algs).eval G = algs.map (fun a ↦ a.eval G) := by
  have hcast : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (a : DetDemandORAlg n (List α) k q₁),
      (hq ▸ a).eval G = a.eval G := by
    rintro q₁ _ rfl a; rfl
  induction algs with
  | nil =>
    simp only [parList, List.map_nil]
    rw [hcast]
    clear hcast
    induction k with
    | zero => rfl
    | succ r ih => exact ih
  | cons alg rest ih =>
    simp only [parList]
    rw [hcast, eval_map, eval_par, ih]
    rfl

/-- Simulate a `k`-round `q`-query Demand-OR algorithm by a `k`-round `q`-query demand-query
algorithm (placing each queried set `S` at the prefix of the permutation). -/
noncomputable def toDemandAlg {n k q : ℕ} {α : Type u} :
    DetDemandORAlg n α k q → DetDemandAlg n α k q
  | .done out => .done out
  | .step queries hcard next =>
      let dqs : List (DemandQuery n) := queries.map fun qr ↦ ⟨qr.u, permWithPrefix qr.set⟩
      .step dqs (by simpa [dqs] using hcard) fun ans ↦
        toDemandAlg (next fun i ↦
          match ans ⟨i.1, by simp [dqs]⟩ with
          | some v => decide (v ∈ queries[i].set)
          | none => false)

theorem eval_toDemandAlg {n k q : ℕ} {α : Type u} (alg : DetDemandORAlg n α k q)
    (G : BipartiteGraph n) : alg.toDemandAlg.eval G = alg.eval G := by
  induction alg with
  | done out => rfl
  | step queries hcard next ih =>
    simp only [toDemandAlg, DetDemandAlg.eval, eval, Fin.getElem_fin]
    have hvec : (fun i : Fin queries.length ↦
        match dem G ((queries.map fun qr ↦ ⟨qr.u, permWithPrefix qr.set⟩)[i.1]'(by simp)) with
        | some v => decide (v ∈ queries[i.1].set)
        | none => false) =
        (fun i : Fin queries.length ↦ demOR G queries[i.1]) := by
      funext i
      rw [List.getElem_map]
      apply Bool.eq_iff_iff.mpr
      cases hdem : dem G ⟨queries[i.1].u, permWithPrefix queries[i.1].set⟩ with
      | none =>
        simp only [Bool.false_eq_true, false_iff, demOR_eq_true_iff]
        rintro ⟨v, hvS, hGv⟩
        have := dem_eq_none_iff.mp hdem v
        rw [hGv] at this
        exact Bool.noConfusion this
      | some v =>
        simp only [decide_eq_true_eq, demOR_eq_true_iff]
        rw [← dem_permWithPrefix_mem_iff G queries[i.1].u queries[i.1].set]
        constructor
        · intro hvS
          exact ⟨v, hvS, hdem⟩
        · rintro ⟨w, hwS, hw⟩
          rw [hdem] at hw
          have hvw : v = w := Option.some.inj hw
          exact hvw ▸ hwS
    rw [hvec]
    exact ih _

end DetDemandORAlg

/-- A randomised `k`-round demand-query algorithm with finite randomness space `Ω`, distribution
`dist : PMF Ω`, and per-round query budget `q`. -/
structure RandDemandAlg (n k q : ℕ) (Ω : Type u) [Fintype Ω] (α : Type v) where
  /-- Distribution over the algorithm's random tape `Ω`. -/
  dist : PMF Ω
  /-- Deterministic `k`-round algorithm for each realization of the random tape. -/
  alg : Ω → DetDemandAlg n α k q

/-- A randomised `k`-round Demand-OR algorithm with finite randomness space `Ω` and per-round
query budget `q`. -/
structure RandDemandORAlg (n k q : ℕ) (Ω : Type u) [Fintype Ω] (α : Type v) where
  /-- Distribution over the algorithm's random tape `Ω`. -/
  dist : PMF Ω
  /-- Deterministic `k`-round Demand-OR algorithm for each realization of the random tape. -/
  alg : Ω → DetDemandORAlg n α k q

/-! ### Finite-space expectation and event probability helpers -/

/-- Expectation of a real-valued function under a `PMF` on a finite type. -/
noncomputable def pmfExpect {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (p ω).toReal * f ω

/-- Real-valued probability of an event under a `PMF`. -/
noncomputable def pmfProb {Ω : Type*} (p : PMF Ω) (E : Set Ω) : ℝ :=
  (p.toOuterMeasure E).toReal

section PmfHelpers

variable {Ω : Type*}

theorem pmfProb_nonneg (p : PMF Ω) (E : Set Ω) : 0 ≤ pmfProb p E :=
  ENNReal.toReal_nonneg

theorem pmfProb_le_one (p : PMF Ω) (E : Set Ω) : pmfProb p E ≤ 1 :=
  toOuterMeasure_toReal_le_one p E

theorem pmfProb_mono (p : PMF Ω) {E F : Set Ω} (hEF : E ⊆ F) : pmfProb p E ≤ pmfProb p F :=
  toOuterMeasure_toReal_mono p hEF

theorem pmfProb_union_le (p : PMF Ω) (E F : Set Ω) :
    pmfProb p (E ∪ F) ≤ pmfProb p E + pmfProb p F := by
  unfold pmfProb
  exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le E F)
    (toOuterMeasure_ne_top p E) (toOuterMeasure_ne_top p F)

theorem pmfProb_compl (p : PMF Ω) (E : Set Ω) : pmfProb p Eᶜ = 1 - pmfProb p E := by
  unfold pmfProb
  have h := toOuterMeasure_add_compl_ennreal p E
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top p E) (toOuterMeasure_ne_top p Eᶜ),
    ENNReal.toReal_one] at hreal
  linarith

theorem pmfProb_eq_sum [Fintype Ω] (p : PMF Ω) (E : Set Ω) [DecidablePred (· ∈ E)] :
    pmfProb p E = ∑ ω : Ω, if ω ∈ E then (p ω).toReal else 0 := by
  unfold pmfProb
  rw [toOuterMeasure_apply_toReal p E]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> rfl

/-- Unfolding equation for `pmfExpect`. -/
theorem pmfExpect_eq_sum [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) :
    pmfExpect p f = ∑ ω : Ω, (p ω).toReal * f ω := by rfl

/-- Event probability equals expectation of the indicator function. -/
theorem pmfProb_eq_expect [Fintype Ω] (p : PMF Ω) (E : Set Ω) [DecidablePred (· ∈ E)] :
    pmfProb p E = pmfExpect p (fun ω ↦ if ω ∈ E then (1 : ℝ) else 0) := by
  rw [pmfProb_eq_sum, pmfExpect_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring

theorem pmfExpect_const [Fintype Ω] (p : PMF Ω) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  unfold pmfExpect
  rw [← Finset.sum_mul, sum_toReal, one_mul]

theorem pmfExpect_add [Fintype Ω] (p : PMF Ω) (f g : Ω → ℝ) :
    pmfExpect p (fun ω ↦ f ω + g ω) = pmfExpect p f + pmfExpect p g := by
  unfold pmfExpect
  simp only [mul_add, Finset.sum_add_distrib]

theorem pmfExpect_smul [Fintype Ω] (p : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    pmfExpect p (fun ω ↦ c * f ω) = c * pmfExpect p f := by
  unfold pmfExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

theorem pmfExpect_mono [Fintype Ω] (p : PMF Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    pmfExpect p f ≤ pmfExpect p g := by
  unfold pmfExpect
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg

theorem pmfExpect_nonneg [Fintype Ω] (p : PMF Ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ pmfExpect p f := by
  unfold pmfExpect
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (h ω)

/-- Markov's inequality for finite `PMF`s. -/
theorem pmf_markov [Fintype Ω] (p : PMF Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (t : ℝ) :
    t * pmfProb p {ω | t ≤ f ω} ≤ pmfExpect p f := by
  classical
  rw [pmfProb_eq_sum, Finset.mul_sum]
  unfold pmfExpect
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : t ≤ f ω
  · have hmem : ω ∈ {ω | t ≤ f ω} := hω
    simp only [hmem, ↓reduceIte]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hω ENNReal.toReal_nonneg
  · have hmem : ω ∉ {ω | t ≤ f ω} := hω
    simp only [hmem, ↓reduceIte, mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (hf ω)

/-- Strict-threshold Markov inequality for finite `PMF`s. -/
theorem pmf_markov_lt [Fintype Ω] (p : PMF Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ}
    (ht : 0 ≤ t) : t * pmfProb p {ω | t < f ω} ≤ pmfExpect p f := by
  have hsub : {ω | t < f ω} ⊆ {ω | t ≤ f ω} := fun ω (h : t < f ω) ↦ show t ≤ f ω from le_of_lt h
  exact (mul_le_mul_of_nonneg_left (pmfProb_mono p hsub) ht).trans (pmf_markov p hf t)

/-- Expected valid matching size of a randomised demand-query algorithm on graph `G`. -/
noncomputable def RandDemandAlg.expectedMatchingSize {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) : ℝ :=
  pmfExpect A.dist fun ω ↦ (validMatchingSize G ((A.alg ω).eval G) : ℝ)

/-- Unfolding equation for `RandDemandAlg.expectedMatchingSize`. -/
theorem RandDemandAlg.expectedMatchingSize_eq {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) :
    A.expectedMatchingSize G =
      pmfExpect A.dist fun ω ↦ (validMatchingSize G ((A.alg ω).eval G) : ℝ) := by rfl

/-- Probability that a randomised demand-query algorithm outputs a valid matching of size at least
`B` on graph `G`. -/
noncomputable def RandDemandAlg.probMatchingGe {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) (B : ℝ) : ℝ :=
  pmfProb A.dist {ω | B ≤ (validMatchingSize G ((A.alg ω).eval G) : ℝ)}

/-- Unfolding equation for `RandDemandAlg.probMatchingGe`. -/
theorem RandDemandAlg.probMatchingGe_eq {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) (B : ℝ) :
    A.probMatchingGe G B =
      pmfProb A.dist {ω | B ≤ (validMatchingSize G ((A.alg ω).eval G) : ℝ)} := by rfl

/-- Expected valid matching size of a randomised Demand-OR algorithm on graph `G`. -/
noncomputable def RandDemandORAlg.expectedMatchingSize {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandORAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) : ℝ :=
  pmfExpect A.dist fun ω ↦ (validMatchingSize G ((A.alg ω).eval G) : ℝ)

/-- Unfolding equation for `RandDemandORAlg.expectedMatchingSize`. -/
theorem RandDemandORAlg.expectedMatchingSize_eq {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandORAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) :
    A.expectedMatchingSize G =
      pmfExpect A.dist fun ω ↦ (validMatchingSize G ((A.alg ω).eval G) : ℝ) := by rfl

/-- Always-valid predicate for a randomised demand-query matching algorithm. -/
def RandDemandAlg.AlwaysValid {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) : Prop :=
  ∀ (ω : Ω) (G : BipartiteGraph n), IsMatching G ((A.alg ω).eval G)

/-- Characterization of `RandDemandAlg.AlwaysValid`. -/
theorem RandDemandAlg.alwaysValid_iff {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) :
    A.AlwaysValid ↔ ∀ (ω : Ω) (G : BipartiteGraph n), IsMatching G ((A.alg ω).eval G) := by rfl

/-- Always-valid predicate for a randomised Demand-OR matching algorithm. -/
def RandDemandORAlg.AlwaysValid {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandORAlg n k q Ω (Finset (Fin n × Fin n))) : Prop :=
  ∀ (ω : Ω) (G : BipartiteGraph n), IsMatching G ((A.alg ω).eval G)

/-- Characterization of `RandDemandORAlg.AlwaysValid`. -/
theorem RandDemandORAlg.alwaysValid_iff {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandORAlg n k q Ω (Finset (Fin n × Fin n))) :
    A.AlwaysValid ↔ ∀ (ω : Ω) (G : BipartiteGraph n), IsMatching G ((A.alg ω).eval G) := by rfl

end PmfHelpers

/-! ### Preliminary inequalities (`prelim.tex`) -/

/-- Upper bound of Proposition `lem: 1/4 1/e` (`prelim.tex:16`):
`(1 - 1 / x) ^ x ≤ (Real.exp 1)⁻¹` for all `x ≥ 2`. -/
theorem one_sub_inv_rpow_le_inv_exp {x : ℝ} (hx : 2 ≤ x) :
    (1 - 1 / x) ^ x ≤ (Real.exp 1)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 < 1 - 1 / x := by
    have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
    linarith
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (1 - 1 / x) ≤ -(1 / x) := by
    have h1 := Real.log_le_sub_one_of_pos hpos
    linarith
  have hmul : Real.log (1 - 1 / x) * x ≤ -(1 / x) * x :=
    mul_le_mul_of_nonneg_right hlog hx0.le
  have hcancel : -(1 / x) * x = -1 := by
    field_simp
  linarith

/-- Lower bound of Proposition `lem: 1/4 1/e` (`prelim.tex:16`):
`1 / 4 ≤ (1 - 1 / x) ^ x` for all `x ≥ 2`. -/
theorem one_fourth_le_one_sub_inv_rpow {x : ℝ} (hx : 2 ≤ x) :
    (1 / 4 : ℝ) ≤ (1 - 1 / x) ^ x := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 < 1 - 1 / x := by
    have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
    linarith
  -- Show `f(t) = t * log (1 - 1 / t)` is increasing on `[2, x]` via MVT.
  let f : ℝ → ℝ := fun t ↦ t * Real.log (1 - 1 / t)
  have hf_val2 : f 2 = Real.log (1 / 4) := by
    unfold f
    have h4 : (1 / 4 : ℝ) = (1 - 1 / 2) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt f (Real.log (1 - 1 / t) + 1 / (t - 1)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hsub : 0 < 1 - 1 / t := by
      have : 1 / t < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 1 / s) (t ^ 2)⁻¹ t := by
      have hsub' := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_inv ht0)
      convert hsub' using 1
      · funext s; simp [one_div]
      · ring
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - 1 / s)) ((t ^ 2)⁻¹ / (1 - 1 / t)) t :=
      h1.log hsub.ne'
    have hmul := (hasDerivAt_id t).mul hlog
    have hsimp : 1 * Real.log (1 - 1 / t) + t * ((t ^ 2)⁻¹ / (1 - 1 / t)) =
        Real.log (1 - 1 / t) + 1 / (t - 1) := by
      have ht1' : t - 1 ≠ 0 := by linarith
      field_simp
    convert hmul using 1
    · rfl
    · exact hsimp.symm
  have hmono : f 2 ≤ f x := by
    by_cases h2x : (2 : ℝ) = x
    · rw [h2x]
    have hlt : (2 : ℝ) < x := lt_of_le_of_ne hx h2x
    have hcont : ContinuousOn f (Set.Icc 2 x) := fun t ht ↦
      (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo 2 x) := fun t ht ↦
      (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hc_deriv : deriv f c = Real.log (1 - 1 / c) + 1 / (c - 1) :=
      (hderiv c ⟨hc.1.le, hc.2.le⟩).deriv
    have hc1 : 0 < c - 1 := by linarith [hc.1]
    have hpos_d : 0 ≤ deriv f c := by
      rw [hc_deriv]
      have harg : 0 < c / (c - 1) := div_pos (by linarith [hc.1]) hc1
      have hlog_inv : Real.log (1 - 1 / c) = -Real.log (c / (c - 1)) := by
        have h1 : 1 - 1 / c = (c / (c - 1))⁻¹ := by
          have hc0 : c ≠ 0 := by linarith [hc.1]
          have hc1' : c - 1 ≠ 0 := hc1.ne'
          field_simp
        rw [h1, Real.log_inv]
      have hle := Real.log_le_sub_one_of_pos harg
      have hsub : c / (c - 1) - 1 = 1 / (c - 1) := by
        have hc1' : c - 1 ≠ 0 := hc1.ne'
        field_simp
        ring
      rw [hlog_inv]
      linarith
    have hslope : 0 ≤ (f x - f 2) / (x - 2) := by rwa [← hcmvt]
    have hx2 : 0 < x - 2 := by linarith
    have hfx : 0 ≤ f x - f 2 :=
      (div_nonneg_iff.mp hslope).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
    linarith
  rw [hf_val2] at hmono
  calc
    (1 / 4 : ℝ) = Real.exp (Real.log (1 / 4)) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (f x) := Real.exp_le_exp.mpr hmono
    _ = (1 - 1 / x) ^ x := by
      rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Proposition `lem: 1/4 1/e` (`prelim.tex:16`), combined statement. -/
theorem one_fourth_le_one_sub_inv_rpow_le_inv_exp {x : ℝ} (hx : 2 ≤ x) :
    (1 / 4 : ℝ) ≤ (1 - 1 / x) ^ x ∧ (1 - 1 / x) ^ x ≤ (Real.exp 1)⁻¹ :=
  ⟨one_fourth_le_one_sub_inv_rpow hx, one_sub_inv_rpow_le_inv_exp hx⟩

/-- Proposition `prop:chernoff` (`prelim.tex:63`), upper tail:
for independent `[0, 1]`-valued random variables with mean at most `μH` and any `ε > 0`,
`Pr[X > (1 + ε) μH] ≤ exp(-ε² μH / (3 + ε))`.
Derived from `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`. -/
theorem chernoff_upper {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μH ε : ℝ} (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μH) (hε : 0 < ε) :
    pmfProb (pi p) {x | (1 + ε) * μH < ∑ i, score i (x i)} ≤
      Real.exp (-(ε ^ 2 * μH / (3 + ε))) := by
  have hmono : pmfProb (pi p) {x | (1 + ε) * μH < ∑ i, score i (x i)} ≤
      pmfProb (pi p) {x | (1 + ε) * μH ≤ ∑ i, score i (x i)} :=
    pmfProb_mono (pi p) fun _ (h : (1 + ε) * μH < _) ↦ le_of_lt h
  refine hmono.trans ((pi_sum_ge_one_add_mul p score hscore hμ hε.le).trans ?_)
  apply Real.exp_le_exp.mpr
  have hmean0 : 0 ≤ ∑ i, ∑ a, (p i a).toReal * score i a := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]
  have hμ0 : 0 ≤ μH := hmean0.trans hμ
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- Proposition `prop:chernoff` (`prelim.tex:63`), lower tail:
for independent `[0, 1]`-valued random variables with mean at least `μL` and any `ε > 0`,
`Pr[X < (1 - ε) μL] ≤ exp(-ε² μL / (2 + ε))`.
Derived from `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`. -/
theorem chernoff_lower {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μL ε : ℝ} (hμ0 : 0 ≤ μL) (hμ : μL ≤ ∑ i, ∑ a, (p i a).toReal * score i a) (hε : 0 < ε) :
    pmfProb (pi p) {x | ∑ i, score i (x i) < (1 - ε) * μL} ≤
      Real.exp (-(ε ^ 2 * μL / (2 + ε))) := by
  have hmono : pmfProb (pi p) {x | ∑ i, score i (x i) < (1 - ε) * μL} ≤
      pmfProb (pi p) {x | ∑ i, score i (x i) ≤ (1 - ε) * μL} :=
    pmfProb_mono (pi p) fun _ (h : _ < (1 - ε) * μL) ↦ le_of_lt h
  refine hmono.trans ((pi_sum_le_one_sub_mul p score hscore hμ hε.le).trans ?_)
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

end Papers.arxiv_2610_18777
