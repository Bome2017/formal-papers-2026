module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2607_13666.TannerGraphs

import TauCeti.InformationTheory.Hamming

/-!
# Critical Decoder Substructures and Figure 1 Witnesses

This module formalizes stopping sets, stopping distance, `(a, b)`-trapping sets, elementary and
leafless trapping sets, the variable-node graph `G^{VN}`, `(a, b)`-absorbing sets, minimum-distance
comparison bounds, and the Figure 1 substructure witnesses from
`main.tex` (`arXiv:2607.13666v1`), proved under standard Lean
axioms.

## Main declarations

- **Substructure predicates & invariants**: `checkInducedDeg`, `checkNeighborhood`, `oddChecks`,
  `evenCheckDegCount`, `oddCheckDegCount`, `IsStoppingSet`, `stoppingDistance`, `IsTrappingSet`,
  `IsElementaryTrappingSet`, `IsLeaflessETS`, `IsETSWithLeaf`, `IsNonElementaryTS`,
  `variableNodeGraph`, `eq_of_adj_of_six_le_egirth`, `card_commonChecks_le_one_of_six_le_egirth`,
  `IsAbsorbingSet`, `IsElementaryAbsorbingSet`.
- **Codeword & distance bridges**: `mem_checkedBy_iff_even_checkInducedDeg`,
  `hammingMinDist_checkedBy_eq_sInf_checkInducedDeg`,
  `stoppingDistance_tannerGraph_le_hammingMinDist`.
- **Figure 1 witnesses & discrepancy verification**: `fig1Matrix`, `fig1SetA`, `fig1SetB`,
  `fig1SetC`, `isStoppingSet_tannerGraph_fig1Matrix_fig1SetC`, `strictStoppingLtMinDistMatrix`,
  `strictStoppingLtMinDistMatrix_stopping_lt_minDist`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`):
- `\label{def:stopping}` (§2.2.1): `IsStoppingSet`, `stoppingDistance`,
  `stoppingDistance_tannerGraph_le_hammingMinDist`.
- `\label{def:trapping}`, `\label{def:elementary-ts}` (§2.2.1): `IsTrappingSet`,
  `IsElementaryTrappingSet`, `IsLeaflessETS`, `IsETSWithLeaf`, `IsNonElementaryTS`.
- `\label{def:vng}` (§2.2.1): `variableNodeGraph`, `eq_of_adj_of_six_le_egirth`,
  `card_commonChecks_le_one_of_six_le_egirth`.
- `\label{def:absorbing}`, `\label{fig:substructures-summary}` (§2.2.1): `IsAbsorbingSet`,
  `IsElementaryAbsorbingSet`, `fig1Matrix`, `fig1SetA`, `fig1SetB`, `fig1SetC`.

## Formalization Notes

- **Figure 1(c) caption discrepancy** (`main.tex` line 349,
  `arXiv:2607.13666v1`): The caption states that `{v_1, v_2, v_3, v_4}` in panel (c) is
  "neither stopping nor absorbing". While it is not absorbing (`e_v = 0 < 3 = o_v`), every check
  node `c_1, ..., c_4` has induced degree `3 >= 2`, so it satisfies Definition 2.5 as a stopping
  set; see `isStoppingSet_tannerGraph_fig1Matrix_fig1SetC`.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Stopping, Trapping, Variable-Node Graph, and Absorbing Sets -/

section Substructures

variable {V W : Type*}

section NoFintype

variable (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]

/-- The induced degree of check node `c` in `G[S ∪ N(S)]` (neighbors of `c` in `S`). -/
def checkInducedDeg (S : Finset V) (c : W) : ℕ :=
  (S.filter fun v ↦ G.Adj (.inl v) (.inr c)).card

theorem checkInducedDeg_def (S : Finset V) (c : W) :
    checkInducedDeg G S c = (S.filter fun v ↦ G.Adj (.inl v) (.inr c)).card := by rfl

@[simp, grind =] theorem checkInducedDeg_empty (c : W) : checkInducedDeg G ∅ c = 0 := by
  simp [checkInducedDeg_def]

theorem checkInducedDeg_le_card (S : Finset V) (c : W) : checkInducedDeg G S c ≤ S.card := by
  rw [checkInducedDeg_def]; exact Finset.card_filter_le S _

@[simp, grind =] theorem checkInducedDeg_pos_iff (S : Finset V) (c : W) :
    0 < checkInducedDeg G S c ↔ ∃ v ∈ S, G.Adj (.inl v) (.inr c) := by
  simp [checkInducedDeg_def, Finset.card_pos, Finset.Nonempty]

@[simp, grind =] theorem checkInducedDeg_eq_zero_iff (S : Finset V) (c : W) :
    checkInducedDeg G S c = 0 ↔ ∀ v ∈ S, ¬ G.Adj (.inl v) (.inr c) := by
  simp [checkInducedDeg_def, Finset.filter_eq_empty_iff]

/-- A subset `S ⊆ V` is a stopping set if every check in `N(S)` has ≥ 2 neighbors in `S`. -/
def IsStoppingSet (S : Finset V) : Prop :=
  ∀ c : W, (∃ v ∈ S, G.Adj (.inl v) (.inr c)) → 2 ≤ checkInducedDeg G S c

theorem isStoppingSet_def (S : Finset V) : IsStoppingSet G S =
    ∀ c : W, (∃ v ∈ S, G.Adj (.inl v) (.inr c)) → 2 ≤ checkInducedDeg G S c := by rfl

@[simp, grind =] theorem isStoppingSet_iff (S : Finset V) : IsStoppingSet G S ↔
    ∀ c : W, (∃ v ∈ S, G.Adj (.inl v) (.inr c)) → 2 ≤ checkInducedDeg G S c := by rfl

/-- Decidability of `IsStoppingSet G S`. -/
instance instDecidableIsStoppingSet [Fintype W] (S : Finset V) : Decidable (IsStoppingSet G S) :=
  decidable_of_iff _ (isStoppingSet_iff G S).symm

/-- Equivalently, `S` is a stopping set iff no check node has induced degree `1` in `S`. -/
theorem isStoppingSet_iff_ne_one (S : Finset V) :
    IsStoppingSet G S ↔ ∀ c : W, checkInducedDeg G S c ≠ 1 := by
  constructor
  · intro hS c h1
    have hpos : 0 < checkInducedDeg G S c := by omega
    rw [checkInducedDeg_pos_iff] at hpos; have h2 := hS c hpos; omega
  · intro h c hc; rw [← checkInducedDeg_pos_iff] at hc; have h1 := h c; omega

theorem isStoppingSet_empty : IsStoppingSet G ∅ := by simp

/-- The union of two stopping sets is a stopping set. -/
theorem isStoppingSet_union [DecidableEq V] {S₁ S₂ : Finset V} (h₁ : IsStoppingSet G S₁)
    (h₂ : IsStoppingSet G S₂) : IsStoppingSet G (S₁ ∪ S₂) := by
  intro c ⟨v, hv, hvc⟩
  have hmono : ∀ A B : Finset V, A ⊆ B → checkInducedDeg G A c ≤ checkInducedDeg G B c :=
    fun A B hAB ↦ Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hAB hx.1, hx.2⟩
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · exact (h₁ c ⟨v, hv₁, hvc⟩).trans (hmono S₁ (S₁ ∪ S₂) Finset.subset_union_left)
  · exact (h₂ c ⟨v, hv₂, hvc⟩).trans (hmono S₂ (S₁ ∪ S₂) Finset.subset_union_right)

/-- Minimum size of a nonempty stopping set (`0` if none exists). -/
noncomputable def stoppingDistance : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.Nonempty ∧ IsStoppingSet G S ∧ S.card = k}

theorem stoppingDistance_def : stoppingDistance G =
    sInf {k : ℕ | ∃ S : Finset V, S.Nonempty ∧ IsStoppingSet G S ∧ S.card = k} := by rfl

theorem stoppingDistance_le {S : Finset V} (hne : S.Nonempty) (hS : IsStoppingSet G S) :
    stoppingDistance G ≤ S.card := by
  rw [stoppingDistance_def]; exact Nat.sInf_le ⟨S, hne, hS, rfl⟩

theorem exists_isStoppingSet_card_eq_stoppingDistance
    (hex : ∃ S : Finset V, S.Nonempty ∧ IsStoppingSet G S) :
    ∃ S : Finset V, S.Nonempty ∧ IsStoppingSet G S ∧ S.card = stoppingDistance G := by
  obtain ⟨S, hne, hS⟩ := hex
  rw [stoppingDistance_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset V, S.Nonempty ∧ IsStoppingSet G S ∧ S.card = k})
    ⟨S.card, S, hne, hS, rfl⟩

@[simp] theorem stoppingDistance_eq_zero_iff :
    stoppingDistance G = 0 ↔ ¬ ∃ S : Finset V, S.Nonempty ∧ IsStoppingSet G S := by
  constructor
  · intro h0 ⟨S, hne, hS⟩
    obtain ⟨T, hTne, _, hTcard⟩ := exists_isStoppingSet_card_eq_stoppingDistance G ⟨S, hne, hS⟩
    have hpos : 0 < T.card := hTne.card_pos; omega
  · intro hno; rw [stoppingDistance_def, Nat.sInf_eq_zero]; right; ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨S, hne, hS, _⟩; exact hno ⟨S, hne, hS⟩

/-- A variable subset `T` is an elementary trapping set (ETS) if every check in `N(T)` has
induced degree `1` or `2`. -/
def IsElementaryTrappingSet (T : Finset V) : Prop := ∀ c : W,
  (∃ v ∈ T, G.Adj (.inl v) (.inr c)) → checkInducedDeg G T c = 1 ∨ checkInducedDeg G T c = 2

theorem isElementaryTrappingSet_def (T : Finset V) : IsElementaryTrappingSet G T =
    ∀ c : W, (∃ v ∈ T, G.Adj (.inl v) (.inr c)) →
      checkInducedDeg G T c = 1 ∨ checkInducedDeg G T c = 2 := by rfl

@[simp, grind =] theorem isElementaryTrappingSet_iff (T : Finset V) :
    IsElementaryTrappingSet G T ↔ ∀ c : W, 0 < checkInducedDeg G T c →
      checkInducedDeg G T c = 1 ∨ checkInducedDeg G T c = 2 := by
  simp [isElementaryTrappingSet_def]

/-- Decidability of `IsElementaryTrappingSet G T`. -/
instance instDecidableIsElementaryTrappingSet [Fintype W] (T : Finset V) :
    Decidable (IsElementaryTrappingSet G T) :=
  decidable_of_iff _ (isElementaryTrappingSet_iff G T).symm

/-- Equivalently, `T` is elementary iff every check node has induced degree at most `2`. -/
theorem isElementaryTrappingSet_iff_le_two (T : Finset V) :
    IsElementaryTrappingSet G T ↔ ∀ c : W, checkInducedDeg G T c ≤ 2 := by
  rw [isElementaryTrappingSet_iff]
  constructor
  · intro h c; rcases Nat.eq_zero_or_pos (checkInducedDeg G T c) with h0 | hpos
    · omega
    · rcases h c hpos with h1 | h2 <;> omega
  · intro h c hpos; have hc := h c; omega

/-- A non-elementary trapping set (NETS) is a trapping set that is not elementary. -/
def IsNonElementaryTS (T : Finset V) : Prop := ¬ IsElementaryTrappingSet G T

theorem isNonElementaryTS_def (T : Finset V) :
    IsNonElementaryTS G T = ¬ IsElementaryTrappingSet G T := by rfl

@[simp, grind =] theorem isNonElementaryTS_iff (T : Finset V) :
    IsNonElementaryTS G T ↔ ¬ IsElementaryTrappingSet G T := by rfl

/-- Decidability of `IsNonElementaryTS G T`. -/
instance instDecidableIsNonElementaryTS [Fintype W] (T : Finset V) :
    Decidable (IsNonElementaryTS G T) := decidable_of_iff _ (isNonElementaryTS_iff G T).symm

end NoFintype

section FiniteChecks

variable (G : SimpleGraph (V ⊕ W)) [Fintype W] [DecidableRel G.Adj]

/-- The check-node neighborhood `N(S) ⊆ W` of a variable subset `S ⊆ V`. -/
def checkNeighborhood (S : Finset V) : Finset W :=
  Finset.univ.filter fun c : W ↦ ∃ v ∈ S, G.Adj (.inl v) (.inr c)

theorem checkNeighborhood_def (S : Finset V) :
    checkNeighborhood G S = Finset.univ.filter fun c : W ↦ ∃ v ∈ S, G.Adj (.inl v) (.inr c) := by
  rfl

@[simp, grind =] theorem mem_checkNeighborhood (S : Finset V) (c : W) :
    c ∈ checkNeighborhood G S ↔ ∃ v ∈ S, G.Adj (.inl v) (.inr c) := by
  simp [checkNeighborhood_def]

theorem mem_checkNeighborhood_iff_pos (S : Finset V) (c : W) :
    c ∈ checkNeighborhood G S ↔ 0 < checkInducedDeg G S c := by simp

@[simp] theorem checkNeighborhood_empty : checkNeighborhood G ∅ = ∅ := by ext c; simp

theorem isStoppingSet_iff_checkNeighborhood (S : Finset V) :
    IsStoppingSet G S ↔ ∀ c ∈ checkNeighborhood G S, 2 ≤ checkInducedDeg G S c := by simp

theorem isElementaryTrappingSet_iff_checkNeighborhood (T : Finset V) :
    IsElementaryTrappingSet G T ↔
      ∀ c ∈ checkNeighborhood G T, checkInducedDeg G T c = 1 ∨ checkInducedDeg G T c = 2 := by
  simp

/-- Incidence double-counting between `S ⊆ V` and `checkNeighborhood G S`:
`∑ c ∈ checkNeighborhood G S, checkInducedDeg G S c` equals the sum of check-degrees on `S`. -/
theorem sum_checkInducedDeg_eq_sum_check_neighbors (S : Finset V) :
    ∑ c ∈ checkNeighborhood G S, checkInducedDeg G S c =
      ∑ v ∈ S, (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c)).card := by
  have hfull : ∑ c ∈ checkNeighborhood G S, checkInducedDeg G S c =
      ∑ c : W, checkInducedDeg G S c := by
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    rw [mem_checkNeighborhood_iff_pos, not_lt, Nat.le_zero] at hc
    exact hc
  rw [hfull]
  simp only [checkInducedDeg_def, Finset.card_filter]
  exact Finset.sum_comm

/-- Stopping-set neighborhood bound: if `S` is a stopping set and every `v ∈ S` has check-degree
`γ`, then `2 * (checkNeighborhood G S).card ≤ S.card * γ`. -/
theorem two_mul_card_checkNeighborhood_le_of_isStoppingSet {S : Finset V}
    (hS : IsStoppingSet G S) {γ : ℕ}
    (hdeg : ∀ v ∈ S, (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c)).card = γ) :
    2 * (checkNeighborhood G S).card ≤ S.card * γ := by
  calc 2 * (checkNeighborhood G S).card
      = ∑ _c ∈ checkNeighborhood G S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ checkNeighborhood G S, checkInducedDeg G S c :=
        Finset.sum_le_sum fun c hc ↦ (isStoppingSet_iff_checkNeighborhood G S).mp hS c hc
    _ = ∑ v ∈ S, (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c)).card :=
        sum_checkInducedDeg_eq_sum_check_neighbors G S
    _ = S.card * γ := by
        rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]

/-- The finset of check nodes having odd induced degree with respect to `T`. -/
def oddChecks (T : Finset V) : Finset W :=
  Finset.univ.filter fun c : W ↦ Odd (checkInducedDeg G T c)

theorem oddChecks_def (T : Finset V) :
    oddChecks G T = Finset.univ.filter fun c : W ↦ Odd (checkInducedDeg G T c) := by rfl

@[simp, grind =] theorem mem_oddChecks (T : Finset V) (c : W) :
    c ∈ oddChecks G T ↔ Odd (checkInducedDeg G T c) := by simp [oddChecks_def]

theorem oddChecks_subset_checkNeighborhood (T : Finset V) :
    oddChecks G T ⊆ checkNeighborhood G T := by
  intro c hc; rw [mem_oddChecks] at hc; rw [mem_checkNeighborhood_iff_pos]; exact hc.pos

/-- Number `e_v` of check neighbors of `v` whose induced degree in `A` is even. -/
def evenCheckDegCount (A : Finset V) (v : V) : ℕ :=
  (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c) ∧ Even (checkInducedDeg G A c)).card

theorem evenCheckDegCount_def (A : Finset V) (v : V) : evenCheckDegCount G A v =
    (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c) ∧ Even (checkInducedDeg G A c)).card :=
  by rfl

/-- Number `o_v` of check neighbors of `v` whose induced degree in `A` is odd. -/
def oddCheckDegCount (A : Finset V) (v : V) : ℕ :=
  (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c) ∧ Odd (checkInducedDeg G A c)).card

theorem oddCheckDegCount_def (A : Finset V) (v : V) : oddCheckDegCount G A v =
    (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c) ∧ Odd (checkInducedDeg G A c)).card :=
  by rfl

/-- For every variable `v`, `e_v + o_v` equals the total number of check neighbors of `v`. -/
theorem evenCheckDegCount_add_oddCheckDegCount (A : Finset V) (v : V) :
    evenCheckDegCount G A v + oddCheckDegCount G A v =
      (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c)).card := by
  rw [evenCheckDegCount_def, oddCheckDegCount_def]
  have heq : (Finset.univ.filter fun c : W ↦ G.Adj (.inl v) (.inr c) ∧ Odd (checkInducedDeg G A c))
      = (Finset.univ.filter fun c : W ↦
        G.Adj (.inl v) (.inr c) ∧ ¬ Even (checkInducedDeg G A c)) := by
    ext c; simp [Nat.not_even_iff_odd]
  rw [heq, ← Finset.filter_filter, ← Finset.filter_filter]
  exact Finset.card_filter_add_card_filter_not _

/-- When `G` is bipartite on `V ⊕ W` with finite `V` and `W`, `e_v + o_v = G.degree (.inl v)`. -/
theorem evenCheckDegCount_add_oddCheckDegCount_eq_degree [Fintype V]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (A : Finset V) (v : V) :
    evenCheckDegCount G A v + oddCheckDegCount G A v = G.degree (.inl v) := by
  rw [evenCheckDegCount_add_oddCheckDegCount, ← G.card_neighborFinset_eq_degree,
    filter_inl_neighborFinset_eq hB v, Finset.card_map]

/-- An `(a, b)`-trapping set has `a` variable nodes and `b` odd-degree check nodes. -/
def IsTrappingSet (a b : ℕ) (T : Finset V) : Prop := T.card = a ∧ (oddChecks G T).card = b

theorem isTrappingSet_def (a b : ℕ) (T : Finset V) :
    IsTrappingSet G a b T = (T.card = a ∧ (oddChecks G T).card = b) := by rfl

@[simp, grind =] theorem isTrappingSet_iff (a b : ℕ) (T : Finset V) :
    IsTrappingSet G a b T ↔ T.card = a ∧ (oddChecks G T).card = b := by rfl

/-- Decidability of `IsTrappingSet G a b T`. -/
instance instDecidableIsTrappingSet (a b : ℕ) (T : Finset V) :
    Decidable (IsTrappingSet G a b T) := decidable_of_iff _ (isTrappingSet_iff G a b T).symm

/-- A leafless ETS (LETS) is an ETS where every `v ∈ T` has ≥ 2 degree-`2` check neighbors. -/
def IsLeaflessETS (T : Finset V) : Prop := IsElementaryTrappingSet G T ∧
  ∀ v ∈ T, 2 ≤ (Finset.univ.filter fun c : W ↦
    G.Adj (.inl v) (.inr c) ∧ checkInducedDeg G T c = 2).card

theorem isLeaflessETS_def (T : Finset V) : IsLeaflessETS G T = (IsElementaryTrappingSet G T ∧
    ∀ v ∈ T, 2 ≤ (Finset.univ.filter fun c : W ↦
      G.Adj (.inl v) (.inr c) ∧ checkInducedDeg G T c = 2).card) := by rfl

@[simp, grind =] theorem isLeaflessETS_iff (T : Finset V) :
    IsLeaflessETS G T ↔ IsElementaryTrappingSet G T ∧ ∀ v ∈ T, 2 ≤ (Finset.univ.filter fun c : W ↦
      G.Adj (.inl v) (.inr c) ∧ checkInducedDeg G T c = 2).card := by rfl

/-- Decidability of `IsLeaflessETS G T`. -/
instance instDecidableIsLeaflessETS (T : Finset V) : Decidable (IsLeaflessETS G T) :=
  decidable_of_iff _ (isLeaflessETS_iff G T).symm

/-- An ETS with leaf (ETSL) is an elementary trapping set that is not leafless. -/
def IsETSWithLeaf (T : Finset V) : Prop := IsElementaryTrappingSet G T ∧ ¬ IsLeaflessETS G T

theorem isETSWithLeaf_def (T : Finset V) :
    IsETSWithLeaf G T = (IsElementaryTrappingSet G T ∧ ¬ IsLeaflessETS G T) := by rfl

theorem isETSWithLeaf_iff (T : Finset V) :
    IsETSWithLeaf G T ↔ IsElementaryTrappingSet G T ∧
      ∃ v ∈ T, (Finset.univ.filter fun c : W ↦
        G.Adj (.inl v) (.inr c) ∧ checkInducedDeg G T c = 2).card < 2 := by
  rw [isETSWithLeaf_def, isLeaflessETS_def]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; by_contra! hge; exact h2 ⟨h1, hge⟩
  · rintro ⟨h1, v, hv, hlt⟩; exact ⟨h1, fun hleaf ↦ absurd (hleaf.2 v hv) (not_le_of_gt hlt)⟩

/-- Decidability of `IsETSWithLeaf G T`. -/
instance instDecidableIsETSWithLeaf (T : Finset V) : Decidable (IsETSWithLeaf G T) :=
  decidable_of_iff (IsElementaryTrappingSet G T ∧ ¬ IsLeaflessETS G T)
    (Iff.of_eq (isETSWithLeaf_def G T).symm)

/-- An `(a, b)`-absorbing set is an `(a, b)`-trapping set with `e_v > o_v` for every `v ∈ A`. -/
def IsAbsorbingSet (a b : ℕ) (A : Finset V) : Prop :=
  IsTrappingSet G a b A ∧ ∀ v ∈ A, oddCheckDegCount G A v < evenCheckDegCount G A v

theorem isAbsorbingSet_def (a b : ℕ) (A : Finset V) : IsAbsorbingSet G a b A =
    (IsTrappingSet G a b A ∧ ∀ v ∈ A, oddCheckDegCount G A v < evenCheckDegCount G A v) := by rfl

@[simp, grind =] theorem isAbsorbingSet_iff (a b : ℕ) (A : Finset V) : IsAbsorbingSet G a b A ↔
    IsTrappingSet G a b A ∧ ∀ v ∈ A, oddCheckDegCount G A v < evenCheckDegCount G A v := by rfl

/-- Decidability of `IsAbsorbingSet G a b A`. -/
instance instDecidableIsAbsorbingSet (a b : ℕ) (A : Finset V) :
    Decidable (IsAbsorbingSet G a b A) := decidable_of_iff _ (isAbsorbingSet_iff G a b A).symm

/-- An `(a, b)`-absorbing set is elementary if every check in `N(A)` has degree `1` or `2`. -/
def IsElementaryAbsorbingSet (a b : ℕ) (A : Finset V) : Prop :=
  IsAbsorbingSet G a b A ∧
    ∀ c : W, 0 < checkInducedDeg G A c → checkInducedDeg G A c = 1 ∨ checkInducedDeg G A c = 2

theorem isElementaryAbsorbingSet_def (a b : ℕ) (A : Finset V) :
    IsElementaryAbsorbingSet G a b A = (IsAbsorbingSet G a b A ∧ ∀ c : W,
      0 < checkInducedDeg G A c → checkInducedDeg G A c = 1 ∨ checkInducedDeg G A c = 2) := by rfl

/-- An `(a, b)`-absorbing set is elementary iff it is an `(a, b)`-absorbing set and an ETS. -/
@[simp, grind =] theorem isElementaryAbsorbingSet_iff (a b : ℕ) (A : Finset V) :
    IsElementaryAbsorbingSet G a b A ↔ IsAbsorbingSet G a b A ∧ IsElementaryTrappingSet G A := by
  simp [isElementaryAbsorbingSet_def]

/-- Decidability of `IsElementaryAbsorbingSet G a b A`. -/
instance instDecidableIsElementaryAbsorbingSet (a b : ℕ) (A : Finset V) :
    Decidable (IsElementaryAbsorbingSet G a b A) :=
  decidable_of_iff _ (isElementaryAbsorbingSet_iff G a b A).symm

end FiniteChecks

section VariableNodeGraph

/-- The variable-node graph `G^{VN}` on `V`, where distinct `u, v : V` are adjacent iff they
share at least one common check neighbor `c : W`. -/
def variableNodeGraph (G : SimpleGraph (V ⊕ W)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ c : W, G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp fun _ hc ↦ ⟨hc.2, hc.1⟩⟩
  loopless.irrefl _ h := h.1 rfl

theorem variableNodeGraph_def (G : SimpleGraph (V ⊕ W)) : variableNodeGraph G =
    { Adj := fun u v ↦ u ≠ v ∧ ∃ c : W, G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hc ↦ ⟨hc.2, hc.1⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =] theorem variableNodeGraph_adj (G : SimpleGraph (V ⊕ W)) (u v : V) :
    (variableNodeGraph G).Adj u v ↔
      u ≠ v ∧ ∃ c : W, G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c) := by
  simp [variableNodeGraph_def]

/-- Decidability of adjacency in `variableNodeGraph G`. -/
instance instDecidableRelVariableNodeGraphAdj (G : SimpleGraph (V ⊕ W))
    [DecidableEq V] [Fintype W] [DecidableRel G.Adj] : DecidableRel (variableNodeGraph G).Adj :=
  fun u v ↦ decidable_of_iff _ (variableNodeGraph_adj G u v).symm

/-- When `(6 : ℕ∞) ≤ G.egirth`, distinct variable nodes `u ≠ v` share at most one check. -/
theorem eq_of_adj_of_six_le_egirth {G : SimpleGraph (V ⊕ W)} (hg : (6 : ℕ∞) ≤ G.egirth)
    {u v : V} (huv : u ≠ v) {c₁ c₂ : W}
    (hu₁ : G.Adj (.inl u) (.inr c₁)) (hv₁ : G.Adj (.inl v) (.inr c₁))
    (hu₂ : G.Adj (.inl u) (.inr c₂)) (hv₂ : G.Adj (.inl v) (.inr c₂)) : c₁ = c₂ := by
  by_contra hc
  let w : G.Walk (.inl u) (.inl u) :=
    Walk.cons hu₁ (Walk.cons hv₁.symm (Walk.cons hv₂ (Walk.cons hu₂.symm .nil)))
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨Walk.IsPath.mk' ?_, ?_⟩
    · simp [huv.symm, hu₁.ne.symm, hv₂.ne, hc]
    · simp [Walk.edges_cons, huv, hc]
  have hle : G.egirth ≤ 4 := by simpa [w] using hw.egirth_le_length
  have h64 : (6 : ℕ∞) ≤ 4 := hg.trans hle
  norm_num at h64

/-- When `(6 : ℕ∞) ≤ G.egirth` and `W` is finite, distinct variable nodes `u ≠ v` have at most
one common check neighbor. -/
theorem card_commonChecks_le_one_of_six_le_egirth {G : SimpleGraph (V ⊕ W)} [Fintype W]
    [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth) {u v : V} (huv : u ≠ v) :
    (Finset.univ.filter fun c : W ↦ G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c)).card ≤
      1 := by
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  exact eq_of_adj_of_six_le_egirth hg huv hc₁.1 hc₁.2 hc₂.1 hc₂.2

end VariableNodeGraph

end Substructures

/-! ### 2. Codeword Support vs. Stopping Distance Bridges -/

section DistanceBridges

variable {W V : Type*}

/-- Induced-degree formulation of `mem_checkedBy_iff_even_tannerGraph`. -/
theorem mem_checkedBy_iff_even_checkInducedDeg [Fintype V] (H : Matrix W V (ZMod 2))
    (x : V → ZMod 2) : x ∈ H.checkedBy ↔ ∀ c : W, Even (checkInducedDeg (tannerGraph H)
      (Finset.univ.filter fun v ↦ x v ≠ 0) c) := by
  rw [mem_checkedBy_iff_even_tannerGraph]
  refine forall_congr' fun c ↦ ?_
  simp [checkInducedDeg_def, Finset.filter_filter]

/-- `indicatorWord S ∈ H.checkedBy` iff every check node has even induced degree in `S`. -/
theorem indicatorWord_mem_checkedBy_iff [Fintype V] [DecidableEq V] (H : Matrix W V (ZMod 2))
    (S : Finset V) : indicatorWord S ∈ H.checkedBy ↔
      ∀ c : W, Even (checkInducedDeg (tannerGraph H) S c) := by
  rw [mem_checkedBy_iff_even_checkInducedDeg]
  have hsupp : (Finset.univ.filter fun v : V ↦ indicatorWord S v ≠ 0) = S := by ext v; simp
  rw [hsupp]

/-- Induced-degree formulation of `hammingMinDist_checkedBy_eq_sInf`. -/
theorem hammingMinDist_checkedBy_eq_sInf_checkInducedDeg [Fintype V] (H : Matrix W V (ZMod 2)) :
    Set.hammingMinDist (H.checkedBy : Set (V → ZMod 2)) =
      sInf {d : ℕ | ∃ S : Finset V, S.Nonempty ∧
        (∀ c : W, Even (checkInducedDeg (tannerGraph H) S c)) ∧ S.card = d} := by
  simp_rw [checkInducedDeg_def]
  exact hammingMinDist_checkedBy_eq_sInf H

/-- When `H.checkedBy ≠ ⊥`, a nonempty variable subset `S` with even induced check degrees
attains `Set.hammingMinDist (H.checkedBy : Set _)`. -/
theorem exists_finset_card_eq_hammingMinDist_checkedBy [Fintype V] (H : Matrix W V (ZMod 2))
    (hC : H.checkedBy ≠ ⊥) : ∃ S : Finset V, S.Nonempty ∧
      (∀ c : W, Even (checkInducedDeg (tannerGraph H) S c)) ∧
      S.card = Set.hammingMinDist (H.checkedBy : Set (V → ZMod 2)) := by
  have hsub : H.checkedBy.toAddSubgroup ≠ ⊥ := by
    intro hbot; apply hC; ext x; simpa using congrArg (x ∈ ·) hbot
  obtain ⟨x, hx, hx0, hnorm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hsub
  rw [Submodule.mem_toAddSubgroup] at hx
  refine ⟨Finset.univ.filter fun v : V ↦ x v ≠ 0, ?_, ?_, ?_⟩
  · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hx0 (funext fun v ↦ by simpa using hemp (Finset.mem_univ v))
  · exact (mem_checkedBy_iff_even_checkInducedDeg H x).mp hx
  · simpa [hammingNorm] using hnorm

/-- When `H.checkedBy = ⊥`, its Hamming minimum distance is `0`. -/
theorem hammingMinDist_checkedBy_eq_zero_of_eq_bot [Fintype V] {H : Matrix W V (ZMod 2)}
    (hC : H.checkedBy = ⊥) : Set.hammingMinDist (H.checkedBy : Set (V → ZMod 2)) = 0 := by
  rw [hC, Submodule.bot_coe, Set.hammingMinDist_singleton]

/-- Every variable subset `S` whose induced check degrees are all even is a stopping set. -/
theorem isStoppingSet_of_forall_even_checkInducedDeg (H : Matrix W V (ZMod 2)) {S : Finset V}
    (hS : ∀ c : W, Even (checkInducedDeg (tannerGraph H) S c)) :
    IsStoppingSet (tannerGraph H) S := by
  rw [isStoppingSet_iff_ne_one]
  intro c h1; have hev := hS c; rw [h1] at hev; exact (by decide : ¬ Even 1) hev

/-- The support of any codeword `x ∈ H.checkedBy` is a stopping set in `tannerGraph H`. -/
theorem isStoppingSet_support_of_mem_checkedBy [Fintype V] {H : Matrix W V (ZMod 2)}
    {x : V → ZMod 2} (hx : x ∈ H.checkedBy) :
    IsStoppingSet (tannerGraph H) (Finset.univ.filter fun v ↦ x v ≠ 0) :=
  isStoppingSet_of_forall_even_checkInducedDeg H
    ((mem_checkedBy_iff_even_checkInducedDeg H x).mp hx)

/-- **Stopping distance lower-bounds minimum distance** when `H.checkedBy ≠ ⊥`. -/
theorem stoppingDistance_tannerGraph_le_hammingMinDist [Fintype V] {H : Matrix W V (ZMod 2)}
    (hC : H.checkedBy ≠ ⊥) : stoppingDistance (tannerGraph H) ≤
      Set.hammingMinDist (H.checkedBy : Set (V → ZMod 2)) := by
  obtain ⟨S, hSne, hSev, hcard⟩ := exists_finset_card_eq_hammingMinDist_checkedBy H hC
  rw [← hcard]
  exact stoppingDistance_le (tannerGraph H) hSne
    (isStoppingSet_of_forall_even_checkInducedDeg H hSev)

end DistanceBridges

/-! ### 3. Figure 1 Substructure Witnesses and Discrepancy Checks -/

section Figure1Witnesses

/-- Off-diagonal `4 × 4` binary parity-check matrix of the `(3, 3)`-biregular `K_{4,4} - I`
Tanner graph (`H i j = 1` iff `i ≠ j`). -/
def fig1Matrix : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ if i ≠ j then 1 else 0

theorem fig1Matrix_def :
    fig1Matrix = Matrix.of fun i j : Fin 4 ↦ if i ≠ j then (1 : ZMod 2) else 0 := by rfl

@[simp, grind =] theorem fig1Matrix_apply (i j : Fin 4) :
    fig1Matrix i j = if i ≠ j then 1 else 0 := by rfl

/-- Three-element variable subset `S = {0, 1, 2}` of `Fin 4`. -/
def fig1SetA : Finset (Fin 4) := {0, 1, 2}

theorem fig1SetA_def : fig1SetA = {0, 1, 2} := by rfl

/-- Two-element variable subset `T = {0, 1}` of `Fin 4`. -/
def fig1SetB : Finset (Fin 4) := {0, 1}

theorem fig1SetB_def : fig1SetB = {0, 1} := by rfl

/-- Full four-element variable subset `A = {0, 1, 2, 3}` of `Fin 4`. -/
def fig1SetC : Finset (Fin 4) := {0, 1, 2, 3}

theorem fig1SetC_def : fig1SetC = {0, 1, 2, 3} := by rfl

/-- `fig1Matrix` is `(3, 3)`-regular, and `tannerGraph fig1Matrix` is `(3, 3)`-biregular. -/
theorem isRegularParityCheck_fig1Matrix : IsRegularParityCheck fig1Matrix 3 3 := by
  rw [isRegularParityCheck_iff]
  simp_rw [colWeight_def, rowWeight_def, fig1Matrix_apply]
  constructor <;> intro i <;> fin_cases i <;> decide

theorem isBiregular_tannerGraph_fig1Matrix :
    IsBiregular (tannerGraph fig1Matrix) 3 3 :=
  (isRegularParityCheck_iff_isBiregular_tannerGraph fig1Matrix 3 3).mp
    isRegularParityCheck_fig1Matrix

/-- On `tannerGraph fig1Matrix`, `fig1SetA` is a stopping set, `(3, 1)`-trapping set,
`(3, 1)`-absorbing set, and non-elementary trapping set. -/
theorem isStoppingSet_tannerGraph_fig1Matrix_fig1SetA :
    IsStoppingSet (tannerGraph fig1Matrix) fig1SetA := by
  rw [isStoppingSet_iff]
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetA_def]
  decide

theorem isTrappingSet_tannerGraph_fig1Matrix_fig1SetA :
    IsTrappingSet (tannerGraph fig1Matrix) 3 1 fig1SetA := by
  rw [isTrappingSet_iff, oddChecks_def]
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetA_def]
  decide

theorem isAbsorbingSet_tannerGraph_fig1Matrix_fig1SetA :
    IsAbsorbingSet (tannerGraph fig1Matrix) 3 1 fig1SetA := by
  rw [isAbsorbingSet_iff]
  refine ⟨isTrappingSet_tannerGraph_fig1Matrix_fig1SetA, ?_⟩
  simp_rw [oddCheckDegCount_def, evenCheckDegCount_def, checkInducedDeg_def,
    tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetA_def]
  decide

theorem not_isElementaryTrappingSet_tannerGraph_fig1Matrix_fig1SetA :
    ¬ IsElementaryTrappingSet (tannerGraph fig1Matrix) fig1SetA := by
  rw [isElementaryTrappingSet_iff]
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetA_def]
  decide

/-- On `tannerGraph fig1Matrix`, `fig1SetB` is a `(2, 2)`-trapping set, elementary
`(2, 2)`-absorbing set, leafless ETS, and not a stopping set. -/
theorem isTrappingSet_tannerGraph_fig1Matrix_fig1SetB :
    IsTrappingSet (tannerGraph fig1Matrix) 2 2 fig1SetB := by
  rw [isTrappingSet_iff, oddChecks_def]
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetB_def]
  decide

theorem isElementaryTrappingSet_tannerGraph_fig1Matrix_fig1SetB :
    IsElementaryTrappingSet (tannerGraph fig1Matrix) fig1SetB := by
  rw [isElementaryTrappingSet_iff]
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetB_def]
  decide

theorem isElementaryAbsorbingSet_tannerGraph_fig1Matrix_fig1SetB :
    IsElementaryAbsorbingSet (tannerGraph fig1Matrix) 2 2 fig1SetB := by
  rw [isElementaryAbsorbingSet_iff]
  refine ⟨?_, isElementaryTrappingSet_tannerGraph_fig1Matrix_fig1SetB⟩
  rw [isAbsorbingSet_iff]
  refine ⟨isTrappingSet_tannerGraph_fig1Matrix_fig1SetB, ?_⟩
  simp_rw [oddCheckDegCount_def, evenCheckDegCount_def, checkInducedDeg_def,
    tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetB_def]
  decide

theorem isLeaflessETS_tannerGraph_fig1Matrix_fig1SetB :
    IsLeaflessETS (tannerGraph fig1Matrix) fig1SetB := by
  rw [isLeaflessETS_iff]
  refine ⟨isElementaryTrappingSet_tannerGraph_fig1Matrix_fig1SetB, ?_⟩
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetB_def]
  decide

theorem not_isStoppingSet_tannerGraph_fig1Matrix_fig1SetB :
    ¬ IsStoppingSet (tannerGraph fig1Matrix) fig1SetB := by
  rw [isStoppingSet_iff_ne_one]
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetB_def]
  decide

/-- On `tannerGraph fig1Matrix`, `fig1SetC` is a `(4, 4)`-trapping set with `e_v = 0 < 3 = o_v`,
not absorbing, and a stopping set (every check has induced degree `3 ≥ 2`). -/
theorem isTrappingSet_tannerGraph_fig1Matrix_fig1SetC :
    IsTrappingSet (tannerGraph fig1Matrix) 4 4 fig1SetC := by
  rw [isTrappingSet_iff, oddChecks_def]
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetC_def]
  decide

theorem evenCheckDegCount_tannerGraph_fig1Matrix_fig1SetC (v : Fin 4) :
    evenCheckDegCount (tannerGraph fig1Matrix) fig1SetC v = 0 := by
  simp_rw [evenCheckDegCount_def, checkInducedDeg_def, tannerGraph_adj_inl_inr,
    fig1Matrix_apply, fig1SetC_def]
  fin_cases v <;> decide

theorem oddCheckDegCount_tannerGraph_fig1Matrix_fig1SetC (v : Fin 4) :
    oddCheckDegCount (tannerGraph fig1Matrix) fig1SetC v = 3 := by
  simp_rw [oddCheckDegCount_def, checkInducedDeg_def, tannerGraph_adj_inl_inr,
    fig1Matrix_apply, fig1SetC_def]
  fin_cases v <;> decide

theorem not_isAbsorbingSet_tannerGraph_fig1Matrix_fig1SetC :
    ¬ IsAbsorbingSet (tannerGraph fig1Matrix) 4 4 fig1SetC := by
  rw [isAbsorbingSet_iff, not_and]
  intro _ h
  have h0 := h 0 (by simp [fig1SetC_def])
  rw [evenCheckDegCount_tannerGraph_fig1Matrix_fig1SetC,
    oddCheckDegCount_tannerGraph_fig1Matrix_fig1SetC] at h0
  omega

theorem checkInducedDeg_tannerGraph_fig1Matrix_fig1SetC (c : Fin 4) :
    checkInducedDeg (tannerGraph fig1Matrix) fig1SetC c = 3 := by
  simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, fig1Matrix_apply, fig1SetC_def]
  fin_cases c <;> decide

/-- Every check node in `fig1SetC` has induced degree `3 ≥ 2`, so `fig1SetC` is a stopping set in
`tannerGraph fig1Matrix`. -/
theorem isStoppingSet_tannerGraph_fig1Matrix_fig1SetC :
    IsStoppingSet (tannerGraph fig1Matrix) fig1SetC := by
  rw [isStoppingSet_iff]
  intro c _
  rw [checkInducedDeg_tannerGraph_fig1Matrix_fig1SetC]
  decide

/-- `fig1Matrix.checkedBy = ⊥` (so `hammingMinDist = 0`, while `fig1SetA` is a stopping set). -/
theorem checkedBy_fig1Matrix_eq_bot : fig1Matrix.checkedBy = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx; rw [Matrix.mem_checkedBy_iff] at hx
  have hdec : ∀ y : Fin 4 → ZMod 2,
      (Matrix.of fun i j : Fin 4 ↦ if i ≠ j then (1 : ZMod 2) else 0) *ᵥ y = 0 → y = 0 := by
    decide
  exact hdec x (by simpa [fig1Matrix_def] using hx)

/-- `tannerGraph fig1Matrix` has `6` unoriented $4$-cycles via
`four_mul_cycleCount_four_tannerGraph`. -/
theorem cycleCount_four_tannerGraph_fig1Matrix :
    (tannerGraph fig1Matrix).cycleCount 4 = 6 := by
  have h4 := four_mul_cycleCount_four_tannerGraph fig1Matrix
  have htr : ((toRealMatrix fig1Matrix * (toRealMatrix fig1Matrix)ᵀ) ^ 2).trace = 84 := by
    norm_num [Matrix.trace, Matrix.mul_apply, sq, Fin.sum_univ_four, fig1Matrix_apply,
      toRealMatrix_apply, zmodTwoToReal_def]
  have hdegC : ∀ c : Fin 4, ((tannerGraph fig1Matrix).degree (.inr c) : ℝ) = 3 :=
    fun c ↦ by exact_mod_cast isRegularParityCheck_fig1Matrix.tannerGraph_degree_inr c
  have hdegV : ∀ v : Fin 4, ((tannerGraph fig1Matrix).degree (.inl v) : ℝ) = 3 :=
    fun v ↦ by exact_mod_cast isRegularParityCheck_fig1Matrix.tannerGraph_degree_inl v
  simp only [hdegC, hdegV, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h4
  rw [htr] at h4; norm_num at h4
  exact_mod_cast (by linarith : ((tannerGraph fig1Matrix).cycleCount 4 : ℝ) = 6)

/-- A concrete $4 \times 4$ binary parity-check matrix with `checkedBy ≠ ⊥`, `hammingMinDist = 4`,
and strictly smaller stopping distance (`stoppingDistance ≤ 3`). -/
def strictStoppingLtMinDistMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 1
    | 1, 0 | 1, 1 => 1
    | 2, 1 | 2, 2 => 1
    | 3, 0 | 3, 2 => 1
    | _, _ => 0

theorem strictStoppingLtMinDistMatrix_def :
    strictStoppingLtMinDistMatrix = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, _ => (1 : ZMod 2)
      | 1, 0 | 1, 1 => 1
      | 2, 1 | 2, 2 => 1
      | 3, 0 | 3, 2 => 1
      | _, _ => 0 := by rfl

theorem strictStoppingLtMinDistMatrix_ne_bot :
    strictStoppingLtMinDistMatrix.checkedBy ≠ ⊥ := by
  intro hbot
  have h1 : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ∈ strictStoppingLtMinDistMatrix.checkedBy := by
    rw [Matrix.mem_checkedBy_iff, strictStoppingLtMinDistMatrix_def]; decide
  rw [hbot, Submodule.mem_bot] at h1
  have h0 := congrFun h1 0; contradiction

/-- Witness showing `stoppingDistance (tannerGraph H) < hammingMinDist H.checkedBy` (`3 < 4`)
even when `H.checkedBy ≠ ⊥`. -/
theorem strictStoppingLtMinDistMatrix_stopping_lt_minDist :
    stoppingDistance (tannerGraph strictStoppingLtMinDistMatrix) <
      Set.hammingMinDist (strictStoppingLtMinDistMatrix.checkedBy : Set (Fin 4 → ZMod 2)) := by
  have hstop : stoppingDistance (tannerGraph strictStoppingLtMinDistMatrix) ≤ 3 := by
    have hS : IsStoppingSet (tannerGraph strictStoppingLtMinDistMatrix)
        ({0, 1, 2} : Finset (Fin 4)) := by
      rw [isStoppingSet_iff_ne_one]
      simp_rw [checkInducedDeg_def, tannerGraph_adj_inl_inr, strictStoppingLtMinDistMatrix_def,
        Matrix.of_apply]
      intro c; fin_cases c <;> decide
    simpa using stoppingDistance_le (tannerGraph strictStoppingLtMinDistMatrix) (by decide) hS
  have hsub : strictStoppingLtMinDistMatrix.checkedBy.toAddSubgroup ≠ ⊥ := by
    intro hbot; apply strictStoppingLtMinDistMatrix_ne_bot
    ext x; simpa using congrArg (x ∈ ·) hbot
  have hd : 4 ≤ Set.hammingMinDist
      (strictStoppingLtMinDistMatrix.checkedBy : Set (Fin 4 → ZMod 2)) := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hsub]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, Matrix.mem_checkedBy_iff,
      strictStoppingLtMinDistMatrix_def] at hx
    revert x hx hx0; decide
  omega

end Figure1Witnesses

end Papers.arxiv_2607_13666
