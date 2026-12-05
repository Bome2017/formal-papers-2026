module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08502.Defs
public import Papers.arxiv_2603_08502.Preliminaries
public import Papers.arxiv_2603_08502.CyclesAndPaths
public import Papers.arxiv_2603_08502.VertexCoverSuspension

import Mathlib.Tactic.FinCases

/-!
# Suspensions over Maximal Independent Sets of Paths

This module formalizes Section 7 (`Suspensions over maximal independent sets: paths`) of
Takayuki Hibi, Selvi Kara, and Dalena Vien, *"Pseudo-Gorenstein$^{*}$ Graphs"*
(`arXiv:2603.08502v1`), proved under standard Lean axioms.

For a path $P_n$ ($n \ge 2$) and a maximal independent set $\mathcal{C} \subseteq V(P_n)$ of
cardinality $c = |\mathcal{C}|$, every internal gap between consecutive vertices of $\mathcal{C}$
has size $1$ or $2$. Letting $\ell$ count internal gaps of size $2$ and letting
$\delta = \delta_0 + \delta_t \in \{0, 1, 2\}$ indicate how many endpoints of $P_n$ lie outside
$\mathcal{C}$, we establish:
1. The structural identities $\ell \le c - 1$, $2c + \ell + \delta = n + 1$, and
   $c + \delta \le \lceil n / 2 \rceil + 1$.
2. The induced-complement decomposition $P_n \setminus \mathcal{C} \simeq \ell K_2 \sqcup e K_1$
   with $e = c - \ell - 1 + \delta$, yielding $\alpha(P_n \setminus \mathcal{C}) = c - 1 + \delta$,
   $P_{P_n \setminus \mathcal{C}}(x) = (1 + x)^e (1 + 2x)^\ell$, and
   $\alpha(P_n(\mathcal{C})) = \lceil n / 2 \rceil + 1$ if $c + \delta = \lceil n / 2 \rceil + 1$
   and $\lceil n / 2 \rceil$ otherwise.
3. Exact criteria for $e = 0$ (namely $n \equiv 1 \pmod{3}$ and
   $\mathcal{C} = \{x_1, x_4, \dots, x_{3k+1}\}$), the trichotomy for
   $\mathfrak{a}(P_n(\mathcal{C}))$ and $h_{\alpha}(P_n(\mathcal{C}))$, and the complete
   modulo-$12$ classification of pseudo-Gorenstein$^{*}$ suspensions $P_n(\mathcal{C})$ together
   with concrete witnesses.

## Main declarations

- **Parameters and step-$3$ set**: `pathGapCount`, `pathGapCount_def`,
  `pathLeftEndpointDelta`, `pathLeftEndpointDelta_def`, `pathRightEndpointDelta`,
  `pathRightEndpointDelta_def`, `pathEndpointDelta`, `pathEndpointDelta_def`,
  `pathIsolatedCount`, `pathIsolatedCount_def`, `stepThreePathSet`, `stepThreePathSet_def`,
  `mem_stepThreePathSet`.
- **Structural identities and complement decomposition**: `pathGapCount_le_card_sub_one`,
  `two_mul_card_add_gap_add_delta_eq`, `card_add_endpointDelta_le`,
  `pathGraph_induce_compl_iso`, `indepNum_pathGraph_induce_compl`,
  `independencePolynomial_pathGraph_induce_compl`, `indepNum_vertexSuspension_pathGraph`.
- **Step-$3$ set properties and $\mathfrak{a}$-invariant / $h$-coefficient trichotomy**:
  `maximal_isIndepSet_stepThreePathSet`, `card_stepThreePathSet`,
  `pathGapCount_stepThreePathSet`, `pathIsolatedCount_eq_zero_iff`,
  `aInvariant_and_hCoeff_vertexSuspension_pathGraph_of_mod_three_ne_one`,
  `aInvariant_and_hCoeff_vertexSuspension_pathGraph_stepThree`,
  `aInvariant_vertexSuspension_pathGraph_lt_zero`.
- **Pseudo-Gorenstein$^{*}$ classification and witnesses**:
  `isPseudoGorensteinStar_vertexSuspension_pathGraph_iff`,
  `not_isPseudoGorensteinStar_vertexSuspension_pathGraph_two`,
  `isPseudoGorensteinStar_vertexSuspension_pathGraph_nine`,
  `isPseudoGorensteinStar_vertexSuspension_pathGraph_three`,
  `isPseudoGorensteinStar_vertexSuspension_pathGraph_four_stepThree`,
  `aInvariant_vertexSuspension_pathGraph_four_lt_zero`,
  `not_isPseudoGorensteinStar_vertexSuspension_pathGraph_four_nonStepThree`.

## Source correspondence

Corresponds to Section 7 (`Suspensions over maximal independent sets: paths`, lines 1003–1178) of
`main_paper1.tex`:
- `\label{not:path_susp_max_ind}`: `pathGapCount`, `pathLeftEndpointDelta`,
  `pathRightEndpointDelta`, `pathEndpointDelta`, `pathIsolatedCount`, `stepThreePathSet`.
- `\label{rem:delta}`: `pathGapCount_le_card_sub_one`, `two_mul_card_add_gap_add_delta_eq`,
  `card_add_endpointDelta_le`, `pathGraph_induce_compl_iso`, `indepNum_pathGraph_induce_compl`,
  `independencePolynomial_pathGraph_induce_compl`, `indepNum_vertexSuspension_pathGraph`.
- `\label{thm:suspension_path}`: `pathIsolatedCount_eq_zero_iff`,
  `aInvariant_and_hCoeff_vertexSuspension_pathGraph_of_mod_three_ne_one`,
  `aInvariant_and_hCoeff_vertexSuspension_pathGraph_stepThree`,
  `aInvariant_vertexSuspension_pathGraph_lt_zero`.
- `\label{cor:suspension_path}`: `isPseudoGorensteinStar_vertexSuspension_pathGraph_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_08502

/-! ### 1. Notation and Step-3 Set -/

section PathSuspensionNotation

/-- The number $\ell$ of internal gaps of size $2$ in a subset `C : Finset (Fin n)` of the path
$P_n$, counted by left endpoints `v ∉ C` whose successor `v + 1` also lies outside `C`. -/
@[expose] def pathGapCount (n : ℕ) (C : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ v ∉ C ∧ ∃ h : v.1 + 1 < n, ⟨v.1 + 1, h⟩ ∉ C).card

/-- Definitional unfolding of `pathGapCount`. -/
lemma pathGapCount_def (n : ℕ) (C : Finset (Fin n)) :
    pathGapCount n C =
      (Finset.univ.filter fun v : Fin n ↦
        v ∉ C ∧ ∃ h : v.1 + 1 < n, ⟨v.1 + 1, h⟩ ∉ C).card := rfl

/-- The left endpoint indicator $\delta_0 \in \{0, 1\}$, equal to `0` if vertex `0` lies in `C`
and `1` otherwise. -/
@[expose] def pathLeftEndpointDelta (n : ℕ) (C : Finset (Fin n)) : ℕ :=
  if h : 0 < n then if ⟨0, h⟩ ∈ C then 0 else 1 else 0

/-- Definitional unfolding of `pathLeftEndpointDelta`. -/
lemma pathLeftEndpointDelta_def (n : ℕ) (C : Finset (Fin n)) :
    pathLeftEndpointDelta n C =
      if h : 0 < n then if ⟨0, h⟩ ∈ C then 0 else 1 else 0 := rfl

/-- The right endpoint indicator $\delta_t \in \{0, 1\}$, equal to `0` if vertex `n - 1` lies in
`C` and `1` otherwise. -/
@[expose] def pathRightEndpointDelta (n : ℕ) (C : Finset (Fin n)) : ℕ :=
  if h : 0 < n then if ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ∈ C then 0 else 1 else 0

/-- Definitional unfolding of `pathRightEndpointDelta`. -/
lemma pathRightEndpointDelta_def (n : ℕ) (C : Finset (Fin n)) :
    pathRightEndpointDelta n C =
      if h : 0 < n then if ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ∈ C then 0 else 1 else 0 := rfl

/-- The endpoint defect $\delta = \delta_0 + \delta_t \in \{0, 1, 2\}$ of `C` in $P_n$. -/
@[expose] def pathEndpointDelta (n : ℕ) (C : Finset (Fin n)) : ℕ :=
  pathLeftEndpointDelta n C + pathRightEndpointDelta n C

/-- Definitional unfolding of `pathEndpointDelta`. -/
lemma pathEndpointDelta_def (n : ℕ) (C : Finset (Fin n)) :
    pathEndpointDelta n C = pathLeftEndpointDelta n C + pathRightEndpointDelta n C := rfl

/-- The isolated-vertex count $e = c - \ell - 1 + \delta$ of $P_n \setminus C$. -/
@[expose] def pathIsolatedCount (n : ℕ) (C : Finset (Fin n)) : ℕ :=
  C.card - pathGapCount n C - 1 + pathEndpointDelta n C

/-- Definitional unfolding of `pathIsolatedCount`. -/
lemma pathIsolatedCount_def (n : ℕ) (C : Finset (Fin n)) :
    pathIsolatedCount n C = C.card - pathGapCount n C - 1 + pathEndpointDelta n C := rfl

/-- The step-$3$ vertex subset $\{v \in \mathrm{Fin}\ n : v \equiv 0 \pmod{3}\}$ of $P_n$,
corresponding to $1$-indexed $\{x_1, x_4, x_7, \dots\}$. -/
@[expose] def stepThreePathSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.1 % 3 = 0

/-- Definitional unfolding of `stepThreePathSet`. -/
lemma stepThreePathSet_def (n : ℕ) :
    stepThreePathSet n = Finset.univ.filter fun v : Fin n ↦ v.1 % 3 = 0 := rfl

/-- Membership characterization for `stepThreePathSet n`. -/
@[simp, grind =]
lemma mem_stepThreePathSet (n : ℕ) (v : Fin n) :
    v ∈ stepThreePathSet n ↔ v.1 % 3 = 0 := by
  simp [stepThreePathSet_def]

private lemma pathLeftEndpointDelta_le_one (n : ℕ) (C : Finset (Fin n)) :
    pathLeftEndpointDelta n C ≤ 1 := by
  rw [pathLeftEndpointDelta_def]; split_ifs <;> omega

private lemma pathRightEndpointDelta_le_one (n : ℕ) (C : Finset (Fin n)) :
    pathRightEndpointDelta n C ≤ 1 := by
  rw [pathRightEndpointDelta_def]; split_ifs <;> omega

private lemma pathEndpointDelta_le_two (n : ℕ) (C : Finset (Fin n)) :
    pathEndpointDelta n C ≤ 2 := by
  rw [pathEndpointDelta_def]
  have h0 := pathLeftEndpointDelta_le_one n C
  have ht := pathRightEndpointDelta_le_one n C
  omega

end PathSuspensionNotation

/-! ### 2. Complement Partition and Structural Identities -/

section PathPartitionAndDelta

private def pathGapLeft (n : ℕ) (C : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v ∉ C ∧ ∃ h : v.1 + 1 < n, ⟨v.1 + 1, h⟩ ∉ C

private lemma card_pathGapLeft_eq (n : ℕ) (C : Finset (Fin n)) :
    (pathGapLeft n C).card = pathGapCount n C := rfl

private def pathGapRight (n : ℕ) (C : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v ∉ C ∧ ∃ h : 0 < v.1, ⟨v.1 - 1, by omega⟩ ∉ C

private def pathComplIsoSet (n : ℕ) (C : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ C) \ (pathGapLeft n C ∪ pathGapRight n C)

private def pathInitSet (n : ℕ) (C : Finset (Fin n)) : Finset (Fin n) :=
  C.filter fun x : Fin n ↦ x.1 + 1 < n

private def pathComplPosIsoSet (n : ℕ) (C : Finset (Fin n)) : Finset (Fin n) :=
  (pathComplIsoSet n C).filter fun v : Fin n ↦ 0 < v.1

private lemma not_adj_of_mem_isIndepSet {n : ℕ} {C : Finset (Fin n)}
    (hind : (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    {u v : Fin n} (hu : u ∈ C) (hv : v ∈ C) :
    ¬ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := fun hadj ↦
  hind hu hv (fun h ↦ by subst h; omega) ((SimpleGraph.pathGraph_adj).mpr hadj)

private lemma exists_adj_mem_of_notMem {n : ℕ} {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    {v : Fin n} (hv : v ∉ C) :
    ∃ u ∈ C, u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
  by_contra hno
  have hS : (SimpleGraph.pathGraph n).IsIndepSet (insert v (C : Set (Fin n))) := by
    intro x hx y hy hxy hadj
    rw [SimpleGraph.pathGraph_adj] at hadj
    rcases Set.mem_insert_iff.mp hx with rfl | hxC <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyC
    · exact hxy rfl
    · exact hno ⟨y, hyC, hadj.symm⟩
    · exact hno ⟨x, hxC, hadj⟩
    · exact hC.prop hxC hyC hxy ((SimpleGraph.pathGraph_adj).mpr hadj)
  exact hv (hC.le_of_ge hS (Set.subset_insert v _) (Set.mem_insert v _))

private lemma no_three_consecutive_notMem {n : ℕ} {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    {k : ℕ} (hk : k + 2 < n) (h0 : (⟨k, by omega⟩ : Fin n) ∉ C)
    (h1 : (⟨k + 1, by omega⟩ : Fin n) ∉ C) (h2 : (⟨k + 2, by omega⟩ : Fin n) ∉ C) :
    False := by
  obtain ⟨u, huC, hadj⟩ := exists_adj_mem_of_notMem hC h1
  dsimp only at hadj
  rcases hadj with hu | hu
  · exact h0 ((Fin.ext (by dsimp only; omega) : u = ⟨k, by omega⟩) ▸ huC)
  · exact h2 ((Fin.ext (by dsimp only; omega) : u = ⟨k + 2, by omega⟩) ▸ huC)

private lemma mem_one_of_zero_notMem {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    (h0 : (⟨0, by omega⟩ : Fin n) ∉ C) : (⟨1, by omega⟩ : Fin n) ∈ C := by
  obtain ⟨u, huC, hadj⟩ := exists_adj_mem_of_notMem hC h0
  dsimp only at hadj
  exact (Fin.ext (by dsimp only; omega) : u = ⟨1, by omega⟩) ▸ huC

private lemma mem_sub_two_of_sub_one_notMem {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    (hlast : (⟨n - 1, by omega⟩ : Fin n) ∉ C) : (⟨n - 2, by omega⟩ : Fin n) ∈ C := by
  obtain ⟨u, huC, hadj⟩ := exists_adj_mem_of_notMem hC hlast
  dsimp only at hadj
  exact (Fin.ext (by dsimp only; omega) : u = ⟨n - 2, by omega⟩) ▸ huC

private lemma one_le_card_of_maximal {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) : 1 ≤ C.card := by
  by_cases h0 : (⟨0, by omega⟩ : Fin n) ∈ C
  · exact Finset.card_pos.mpr ⟨_, h0⟩
  · exact Finset.card_pos.mpr ⟨_, mem_one_of_zero_notMem hn hC h0⟩

private lemma disjoint_pathGapLeft_pathGapRight {n : ℕ} {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    Disjoint (pathGapLeft n C) (pathGapRight n C) := by
  rw [Finset.disjoint_left]
  intro v hvL hvR
  obtain ⟨_, hvC, hlt, hsucc⟩ := Finset.mem_filter.mp hvL
  obtain ⟨_, _, hpos, hpred⟩ := Finset.mem_filter.mp hvR
  exact no_three_consecutive_notMem hC (by omega) hpred
    (by rwa [show (⟨(v.1 - 1) + 1, by omega⟩ : Fin n) = v from Fin.ext (by dsimp only; omega)])
    (by rwa [show (⟨(v.1 - 1) + 2, by omega⟩ : Fin n) = ⟨v.1 + 1, hlt⟩ from
      Fin.ext (by dsimp only; omega)])

private lemma pathGapLeft_union_pathGapRight_subset (n : ℕ) (C : Finset (Fin n)) :
    pathGapLeft n C ∪ pathGapRight n C ⊆ Finset.univ \ C := by
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
  rcases Finset.mem_union.mp hv with hvL | hvR
  · exact (Finset.mem_filter.mp hvL).2.1
  · exact (Finset.mem_filter.mp hvR).2.1

private lemma card_univ_sdiff_eq {n : ℕ} {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    (Finset.univ \ C).card =
      (pathGapLeft n C).card + (pathGapRight n C).card + (pathComplIsoSet n C).card := by
  rw [pathComplIsoSet,
    ← Finset.card_sdiff_add_card_eq_card (pathGapLeft_union_pathGapRight_subset n C),
    Finset.card_union_of_disjoint (disjoint_pathGapLeft_pathGapRight hC), add_comm]

private lemma card_pathGapRight_eq (n : ℕ) (C : Finset (Fin n)) :
    (pathGapRight n C).card = (pathGapLeft n C).card := by
  refine (Finset.card_bij
    (fun v (hv : v ∈ pathGapLeft n C) ↦
      (⟨v.1 + 1, (Finset.mem_filter.mp hv).2.2.choose⟩ : Fin n)) ?_ ?_ ?_).symm
  · intro v hv
    obtain ⟨_, _, hlt, hsucc⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc, by dsimp only; omega, ?_⟩
    rwa [show (⟨(⟨v.1 + 1, hlt⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = v from
      Fin.ext (by dsimp only; omega)]
  · intro _ _ _ _ h
    exact Fin.ext (by have := Fin.ext_iff.mp h; dsimp only at this; omega)
  · intro w hw
    obtain ⟨_, hwC, hpos, hpred⟩ := Finset.mem_filter.mp hw
    refine ⟨⟨w.1 - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hpred, by dsimp only; omega, ?_⟩, Fin.ext (by dsimp only; omega)⟩
    rwa [show (⟨(w.1 - 1) + 1, by omega⟩ : Fin n) = w from Fin.ext (by dsimp only; omega)]

private lemma zero_notMem_pathGapLeft {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    (⟨0, by omega⟩ : Fin n) ∉ pathGapLeft n C := by
  intro hL
  obtain ⟨_, h0C, hlt, h1C⟩ := Finset.mem_filter.mp hL
  exact h1C ((show (⟨1, by omega⟩ : Fin n) = ⟨0 + 1, hlt⟩ from Fin.ext rfl) ▸
    mem_one_of_zero_notMem hn hC h0C)

private lemma zero_notMem_pathGapRight {n : ℕ} (hn : 0 < n) (C : Finset (Fin n)) :
    (⟨0, hn⟩ : Fin n) ∉ pathGapRight n C := fun hR ↦
  Nat.not_lt_zero 0 (Finset.mem_filter.mp hR).2.2.choose

private lemma card_pathComplIsoSet_eq {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    (pathComplIsoSet n C).card =
      (pathComplPosIsoSet n C).card + pathLeftEndpointDelta n C := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := pathComplIsoSet n C)
    (fun v : Fin n ↦ 0 < v.1)
  rw [← hsplit, pathLeftEndpointDelta_def, dite_eq_left (by omega : 0 < n)]
  congr 1
  by_cases h0 : (⟨0, by omega⟩ : Fin n) ∈ C
  · rw [ite_eq_left h0, Finset.filter_eq_empty_iff.mpr (fun v hv hpos ↦ ?_), Finset.card_empty]
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
      ((Fin.ext (by dsimp only; omega) : v = ⟨0, by omega⟩) ▸ h0)
  · have hmem0 : (⟨0, by omega⟩ : Fin n) ∈ pathComplIsoSet n C := by
      rw [pathComplIsoSet, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨⟨Finset.mem_univ _, h0⟩, fun h ↦ h.elim (zero_notMem_pathGapLeft hn hC)
        (zero_notMem_pathGapRight (by omega) C)⟩
    have hsing :
        (pathComplIsoSet n C).filter (fun v : Fin n ↦ ¬ 0 < v.1) = {⟨0, by omega⟩} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hpos⟩ ↦ Fin.ext (by dsimp only; omega), fun h ↦ h ▸ ⟨hmem0, by simp⟩⟩
    rw [ite_eq_right h0, hsing, Finset.card_singleton]

private lemma card_C_eq_card_pathInitSet {n : ℕ} (hn : 2 ≤ n) (C : Finset (Fin n)) :
    C.card = (pathInitSet n C).card + (1 - pathRightEndpointDelta n C) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun x : Fin n ↦ x.1 + 1 < n)
  rw [← hsplit, pathRightEndpointDelta_def, dite_eq_left (by omega : 0 < n)]
  congr 1
  by_cases hlast : (⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin n) ∈ C
  · have hsing : C.filter (fun x : Fin n ↦ ¬ x.1 + 1 < n) =
        {⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hlt⟩ ↦ Fin.ext (by dsimp only; omega),
        fun h ↦ h ▸ ⟨hlast, by dsimp only; omega⟩⟩
    rw [ite_eq_left hlast, hsing, Finset.card_singleton]
  · have hfilt : C.filter (fun x : Fin n ↦ ¬ x.1 + 1 < n) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hlt ↦
        hlast ((Fin.ext (by dsimp only; omega) :
          x = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) ▸ hx)
    rw [ite_eq_right hlast, hfilt, Finset.card_empty]

private lemma last_mem_pathComplPosIsoSet_of_notMem {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    (hlast : (⟨n - 1, by omega⟩ : Fin n) ∉ C) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ pathComplPosIsoSet n C := by
  rw [pathComplPosIsoSet, pathComplIsoSet, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_sdiff, Finset.mem_union]
  refine ⟨⟨⟨Finset.mem_univ _, hlast⟩, ?_⟩, by dsimp only; omega⟩
  rintro (hL | hR)
  · obtain ⟨_, _, hlt, _⟩ := Finset.mem_filter.mp hL
    dsimp only at hlt; omega
  · obtain ⟨_, _, _, hpred⟩ := Finset.mem_filter.mp hR
    rw [show (⟨(⟨n - 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at hpred
    exact hpred (mem_sub_two_of_sub_one_notMem hn hC hlast)

private lemma card_pathInitSet_eq {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    (pathInitSet n C).card = (pathGapLeft n C).card + (pathComplPosIsoSet n C).card := by
  have hdisj : Disjoint (pathGapLeft n C) (pathComplPosIsoSet n C) :=
    Finset.disjoint_left.mpr fun v hvL hvE ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvE).1).2 (Finset.mem_union_left _ hvL)
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij
    (fun x (hx : x ∈ pathInitSet n C) ↦ (⟨x.1 + 1, (Finset.mem_filter.mp hx).2⟩ : Fin n))
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxC, hxlt⟩ := Finset.mem_filter.mp hx
    let y : Fin n := ⟨x.1 + 1, hxlt⟩
    have hyC : y ∉ C := fun hy ↦ not_adj_of_mem_isIndepSet hC.prop hxC hy (Or.inl rfl)
    have hyR : y ∉ pathGapRight n C := fun hyR ↦ by
      obtain ⟨_, _, _, hpred⟩ := Finset.mem_filter.mp hyR
      rw [show (⟨y.1 - 1, by omega⟩ : Fin n) = x from Fin.ext (by dsimp only [y]; omega)] at hpred
      exact hpred hxC
    rw [Finset.mem_union]
    by_cases hyL : y ∈ pathGapLeft n C
    · exact Or.inl hyL
    · refine Or.inr (Finset.mem_filter.mpr ⟨?_, by dsimp only [y]; omega⟩)
      rw [pathComplIsoSet, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨⟨Finset.mem_univ y, hyC⟩, fun h ↦ h.elim hyL hyR⟩
  · intro _ _ _ _ h
    exact Fin.ext (by have := Fin.ext_iff.mp h; dsimp only at this; omega)
  · intro y hy
    have hyC : y ∉ C := by
      rcases Finset.mem_union.mp hy with hyL | hyE
      · exact (Finset.mem_filter.mp hyL).2.1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyE).1).1).2
    have hypos : 0 < y.1 := by
      rcases Finset.mem_union.mp hy with hyL | hyE
      · by_contra hle
        exact zero_notMem_pathGapLeft hn hC
          ((Fin.ext (by dsimp only; omega) : y = ⟨0, by omega⟩) ▸ hyL)
      · exact (Finset.mem_filter.mp hyE).2
    have hyR : y ∉ pathGapRight n C := by
      rcases Finset.mem_union.mp hy with hyL | hyE
      · exact Finset.disjoint_left.mp (disjoint_pathGapLeft_pathGapRight hC) hyL
      · exact fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyE).1).2 (Finset.mem_union_right _ h)
    have hxC : (⟨y.1 - 1, by omega⟩ : Fin n) ∈ C := by
      by_contra hx
      exact hyR (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyC, hypos, hx⟩)
    exact ⟨⟨y.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨hxC, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩

private lemma card_pathGapLeft_add_one_le {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    (pathGapLeft n C).card + 1 ≤ C.card := by
  have hinit := card_pathInitSet_eq hn hC
  have hCeq := card_C_eq_card_pathInitSet hn C
  have hdt := pathRightEndpointDelta_le_one n C
  by_cases hlast : (⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin n) ∈ C
  · have hdt0 : pathRightEndpointDelta n C = 0 := by
      rw [pathRightEndpointDelta_def, dite_eq_left (by omega : 0 < n), ite_eq_left hlast]
    omega
  · have hdt1 : pathRightEndpointDelta n C = 1 := by
      rw [pathRightEndpointDelta_def, dite_eq_left (by omega : 0 < n), ite_eq_right hlast]
    have hpos : 1 ≤ (pathComplPosIsoSet n C).card :=
      Finset.card_pos.mpr ⟨_, last_mem_pathComplPosIsoSet_of_notMem hn hC hlast⟩
    omega

private lemma card_pathComplIsoSet_eq_pathIsolatedCount {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Fin n)} (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    (pathComplIsoSet n C).card = pathIsolatedCount n C := by
  have h1 := card_pathComplIsoSet_eq hn hC
  have h2 := card_C_eq_card_pathInitSet hn C
  have h3 := card_pathInitSet_eq hn hC
  have h4 := card_pathGapLeft_add_one_le hn hC
  have hd0 := pathLeftEndpointDelta_le_one n C
  have hdt := pathRightEndpointDelta_le_one n C
  rw [pathIsolatedCount_def, pathEndpointDelta_def, ← card_pathGapLeft_eq]
  omega

/-- For any maximal independent set `C` of $P_n$ ($n \ge 2$), the number $\ell$ of internal gaps
of size $2$ satisfies $\ell \le |C| - 1$. -/
theorem pathGapCount_le_card_sub_one {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    pathGapCount n C ≤ C.card - 1 := by
  have h := card_pathGapLeft_add_one_le hn hC
  rw [← card_pathGapLeft_eq]; omega

/-- For any maximal independent set `C` of $P_n$ ($n \ge 2$),
$2|C| + \ell + \delta = n + 1$. -/
theorem two_mul_card_add_gap_add_delta_eq {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    2 * C.card + pathGapCount n C + pathEndpointDelta n C = n + 1 := by
  have hpart := card_univ_sdiff_eq hC
  have hR := card_pathGapRight_eq n C
  have hE := card_pathComplIsoSet_eq_pathIsolatedCount hn hC
  have hgap := pathGapCount_le_card_sub_one hn hC
  have hcard1 := one_le_card_of_maximal hn hC
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  rw [Finset.card_univ, Fintype.card_fin] at hsdiff
  rw [pathIsolatedCount_def] at hE
  rw [card_pathGapLeft_eq] at hpart hR
  omega

/-- For any maximal independent set `C` of $P_n$ ($n \ge 2$),
$|C| + \delta \le \lceil n / 2 \rceil + 1$. -/
theorem card_add_endpointDelta_le {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    C.card + pathEndpointDelta n C ≤ (n + 1) / 2 + 1 := by
  have heq := two_mul_card_add_gap_add_delta_eq hn hC
  have hdelta := pathEndpointDelta_le_two n C
  omega

private lemma mem_pathGapLeft_of_adj {n : ℕ} {C : Finset (Fin n)} {u v : Fin n}
    (huC : u ∉ C) (hvC : v ∉ C) (huv : u.1 + 1 = v.1) : u ∈ pathGapLeft n C := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, huC, by omega, ?_⟩
  rwa [show (⟨u.1 + 1, by omega⟩ : Fin n) = v from Fin.ext huv]

private lemma mem_pathGapRight_of_adj {n : ℕ} {C : Finset (Fin n)} {u v : Fin n}
    (huC : u ∉ C) (hvC : v ∉ C) (huv : u.1 + 1 = v.1) : v ∈ pathGapRight n C := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvC, by omega, ?_⟩
  rwa [show (⟨v.1 - 1, by omega⟩ : Fin n) = u from Fin.ext (by dsimp only; omega)]

private def pathGapShiftL {n : ℕ} {C : Finset (Fin n)}
    (u : pathGapLeft n C) : pathGapRight n C :=
  ⟨⟨u.1.1 + 1, (Finset.mem_filter.mp u.2).2.2.choose⟩, by
    obtain ⟨_, huC, _, hsucc⟩ := Finset.mem_filter.mp u.2
    exact mem_pathGapRight_of_adj huC hsucc rfl⟩

private def pathGapShiftR {n : ℕ} {C : Finset (Fin n)}
    (w : pathGapRight n C) : pathGapLeft n C :=
  ⟨⟨w.1.1 - 1, by omega⟩, by
    obtain ⟨_, hwC, _, hpred⟩ := Finset.mem_filter.mp w.2
    exact mem_pathGapLeft_of_adj hpred hwC (by dsimp only; omega)⟩

private lemma pathGapShift_left_inv {n : ℕ} {C : Finset (Fin n)}
    (u : pathGapLeft n C) : pathGapShiftR (pathGapShiftL u) = u :=
  Subtype.ext (Fin.ext (by dsimp only [pathGapShiftR, pathGapShiftL]; omega))

private lemma pathGapShift_right_inv {n : ℕ} {C : Finset (Fin n)}
    (w : pathGapRight n C) : pathGapShiftL (pathGapShiftR w) = w := by
  obtain ⟨_, _, hpos, _⟩ := Finset.mem_filter.mp w.2
  exact Subtype.ext (Fin.ext (by dsimp only [pathGapShiftL, pathGapShiftR]; omega))

/-- For any maximal independent set `C` of $P_n$ ($n \ge 2$), the induced subgraph
$P_n \setminus C$ is isomorphic to $\ell K_2 \sqcup e K_1$. -/
theorem pathGraph_induce_compl_iso {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    Nonempty (((SimpleGraph.pathGraph n).induce (C : Set (Fin n))ᶜ) ≃g
      (SimpleGraph.disjointUnion
        (fun _ : Fin (pathGapCount n C) ↦ (⊤ : SimpleGraph (Fin 2)))) ⊕g
      (⊥ : SimpleGraph (Fin (pathIsolatedCount n C)))) := by
  classical
  have hLcard : Fintype.card (pathGapLeft n C) = pathGapCount n C := by
    rw [Fintype.card_coe, card_pathGapLeft_eq]
  have hEcard : Fintype.card (pathComplIsoSet n C) = pathIsolatedCount n C :=
    (Fintype.card_coe _).trans (card_pathComplIsoSet_eq_pathIsolatedCount hn hC)
  let eL : pathGapLeft n C ≃ Fin (pathGapCount n C) :=
    (Fintype.equivFin (pathGapLeft n C)).trans (finCongr hLcard)
  let eE : pathComplIsoSet n C ≃ Fin (pathIsolatedCount n C) :=
    (Fintype.equivFin (pathComplIsoSet n C)).trans (finCongr hEcard)
  let toVertex :
      (Σ _ : Fin (pathGapCount n C), Fin 2) ⊕ Fin (pathIsolatedCount n C) →
        ((C : Set (Fin n))ᶜ : Set (Fin n)) :=
    Sum.elim
      (fun p ↦
        if p.2 = 0 then ⟨(eL.symm p.1).1, (Finset.mem_filter.mp (eL.symm p.1).2).2.1⟩
        else ⟨(pathGapShiftL (eL.symm p.1)).1,
          (Finset.mem_filter.mp (pathGapShiftL (eL.symm p.1)).2).2.1⟩)
      (fun k ↦
        ⟨(eE.symm k).1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (eE.symm k).2).1).2⟩)
  let invVertex :
      ((C : Set (Fin n))ᶜ : Set (Fin n)) →
        (Σ _ : Fin (pathGapCount n C), Fin 2) ⊕ Fin (pathIsolatedCount n C) :=
    fun x ↦
      if hL : x.1 ∈ pathGapLeft n C then Sum.inl ⟨eL ⟨x.1, hL⟩, 0⟩
      else if hR : x.1 ∈ pathGapRight n C then Sum.inl ⟨eL (pathGapShiftR ⟨x.1, hR⟩), 1⟩
      else Sum.inr (eE ⟨x.1, by
        rw [pathComplIsoSet, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨⟨Finset.mem_univ x.1, x.2⟩, fun h ↦ h.elim hL hR⟩⟩)
  let eV :
      (Σ _ : Fin (pathGapCount n C), Fin 2) ⊕ Fin (pathIsolatedCount n C) ≃
        ((C : Set (Fin n))ᶜ : Set (Fin n)) :=
    { toFun := toVertex
      invFun := invVertex
      left_inv := by
        rintro (⟨i, j⟩ | k)
        · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · have huL : (eL.symm i).1 ∈ pathGapLeft n C := (eL.symm i).2
            simp [toVertex, invVertex, huL]
          · have hwR : (pathGapShiftL (eL.symm i)).1 ∈ pathGapRight n C :=
              (pathGapShiftL (eL.symm i)).2
            have hwNL : (pathGapShiftL (eL.symm i)).1 ∉ pathGapLeft n C :=
              Finset.disjoint_right.mp (disjoint_pathGapLeft_pathGapRight hC) hwR
            dsimp only [toVertex, Sum.elim_inl, invVertex]
            rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
              dite_eq_right (fun h ↦ (hwNL h).elim), dite_eq_left hwR, pathGapShift_left_inv]
            simp
        · have hwE : (eE.symm k).1 ∈ pathComplIsoSet n C := (eE.symm k).2
          have hwNL : (eE.symm k).1 ∉ pathGapLeft n C :=
            fun h ↦ (Finset.mem_sdiff.mp hwE).2 (Finset.mem_union_left _ h)
          have hwNR : (eE.symm k).1 ∉ pathGapRight n C :=
            fun h ↦ (Finset.mem_sdiff.mp hwE).2 (Finset.mem_union_right _ h)
          simp [toVertex, invVertex, hwNL, hwNR]
      right_inv := by
        rintro ⟨v, hv⟩
        dsimp only [invVertex]
        split_ifs with hL hR
        · simp [toVertex]
        · dsimp only [toVertex, Sum.elim_inl]
          rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Equiv.symm_apply_apply]
          exact Subtype.ext (congrArg (fun x : pathGapRight n C ↦ x.1)
            (pathGapShift_right_inv ⟨v, hR⟩))
        · simp [toVertex] }
  have hsucc_adj : ∀ {x y : ((C : Set (Fin n))ᶜ : Set (Fin n))},
      x.1.1 + 1 = y.1.1 →
      ((SimpleGraph.disjointUnion
        (fun _ : Fin (pathGapCount n C) ↦ (⊤ : SimpleGraph (Fin 2)))) ⊕g
        (⊥ : SimpleGraph (Fin (pathIsolatedCount n C)))).Adj (eV.symm x) (eV.symm y) := by
    intro x y hxy
    have hxL : x.1 ∈ pathGapLeft n C := mem_pathGapLeft_of_adj x.2 y.2 hxy
    have hyR : y.1 ∈ pathGapRight n C := mem_pathGapRight_of_adj x.2 y.2 hxy
    have hyNL : y.1 ∉ pathGapLeft n C :=
      Finset.disjoint_right.mp (disjoint_pathGapLeft_pathGapRight hC) hyR
    have hsr : pathGapShiftR ⟨y.1, hyR⟩ = ⟨x.1, hxL⟩ :=
      Subtype.ext (Fin.ext (Nat.sub_eq_of_eq_add hxy.symm))
    have hax : eV.symm x = Sum.inl ⟨eL ⟨x.1, hxL⟩, 0⟩ := by
      change invVertex ⟨x.1, x.2⟩ = _; dsimp only [invVertex]; rw [dite_eq_left hxL]
    have hby : eV.symm y = Sum.inl ⟨eL ⟨x.1, hxL⟩, 1⟩ := by
      change invVertex ⟨y.1, y.2⟩ = _
      dsimp only [invVertex]; rw [dite_eq_right hyNL, dite_eq_left hyR, hsr]
    rw [hax, hby, SimpleGraph.sum_adj_inl, SimpleGraph.disjointUnion_adj_mk_mk, SimpleGraph.top_adj]
    decide
  let iso :
      ((SimpleGraph.disjointUnion
        (fun _ : Fin (pathGapCount n C) ↦ (⊤ : SimpleGraph (Fin 2)))) ⊕g
        (⊥ : SimpleGraph (Fin (pathIsolatedCount n C)))) ≃g
      ((SimpleGraph.pathGraph n).induce (C : Set (Fin n))ᶜ) :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} ↦ by
        constructor
        · intro hadj
          rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj] at hadj
          rw [← eV.symm_apply_apply a, ← eV.symm_apply_apply b]
          rcases hadj with hxy | hyx
          · exact hsucc_adj hxy
          · exact (hsucc_adj hyx).symm
        · intro hadj
          rcases a with ⟨i, r⟩ | k <;> rcases b with ⟨j, s⟩ | l
          · rw [SimpleGraph.sum_adj_inl, SimpleGraph.disjointUnion_adj] at hadj
            obtain ⟨hij, hrs⟩ := hadj
            dsimp only at hij hrs; subst hij
            rw [SimpleGraph.top_adj] at hrs
            rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
              rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
            · exact (hrs rfl).elim
            · left; change (eL.symm i).1.1 + 1 = (pathGapShiftL (eL.symm i)).1.1; rfl
            · right; change (eL.symm i).1.1 + 1 = (pathGapShiftL (eL.symm i)).1.1; rfl
            · exact (hrs rfl).elim
          · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj).elim
          · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm).elim
          · rw [SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj] at hadj; exact hadj.elim }
  exact ⟨iso.symm⟩

/-- For any maximal independent set `C` of $P_n$ ($n \ge 2$),
$\alpha(P_n \setminus C) = |C| - 1 + \delta$. -/
theorem indepNum_pathGraph_induce_compl {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    ((SimpleGraph.pathGraph n).induce (C : Set (Fin n))ᶜ).indepNum =
      C.card - 1 + pathEndpointDelta n C := by
  obtain ⟨iso⟩ := pathGraph_induce_compl_iso hn hC
  rw [SimpleGraph.indepNum_eq_of_iso iso, indepNum_edges_add_isolated, pathIsolatedCount_def]
  have hgap := pathGapCount_le_card_sub_one hn hC
  omega

/-- For any maximal independent set `C` of $P_n$ ($n \ge 2$), the independence polynomial of
$P_n \setminus C$ is $(1 + x)^e (1 + 2x)^\ell$. -/
theorem independencePolynomial_pathGraph_induce_compl {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    ((SimpleGraph.pathGraph n).induce (C : Set (Fin n))ᶜ).independencePolynomial =
      (1 + Polynomial.X) ^ pathIsolatedCount n C *
        (1 + 2 * Polynomial.X) ^ pathGapCount n C := by
  obtain ⟨iso⟩ := pathGraph_induce_compl_iso hn hC
  rw [iso.independencePolynomial_eq, independencePolynomial_edges_add_isolated]

/-- For any maximal independent set `C` of $P_n$ ($n \ge 2$),
$\alpha(P_n(C)) = \lceil n / 2 \rceil + 1$ if $|C| + \delta = \lceil n / 2 \rceil + 1$ and
$\lceil n / 2 \rceil$ otherwise. -/
theorem indepNum_vertexSuspension_pathGraph {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))).indepNum =
      if C.card + pathEndpointDelta n C = (n + 1) / 2 + 1 then (n + 1) / 2 + 1
      else (n + 1) / 2 := by
  rw [indepNum_vertexSuspension, indepNum_pathGraph, indepNum_pathGraph_induce_compl hn hC]
  have hcard1 := one_le_card_of_maximal hn hC
  have hle := card_add_endpointDelta_le hn hC
  rw [show 1 + (C.card - 1 + pathEndpointDelta n C) = C.card + pathEndpointDelta n C by omega]
  split_ifs with h
  · rw [h]; exact max_eq_right (by omega)
  · exact max_eq_left (by omega)

end PathPartitionAndDelta

/-! ### 3. Zero-Isolated-Vertex Criterion and Main Theorem -/

section PathSuspensionMain

private lemma isIndepSet_stepThreePathSet (n : ℕ) :
    (SimpleGraph.pathGraph n).IsIndepSet (stepThreePathSet n : Set (Fin n)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_stepThreePathSet] at hu hv
  rw [SimpleGraph.pathGraph_adj] at hadj
  omega

/-- For every $k$, `stepThreePathSet (3 * k + 1)` is a maximal independent set of $P_{3k+1}$. -/
theorem maximal_isIndepSet_stepThreePathSet (k : ℕ) :
    Maximal (SimpleGraph.pathGraph (3 * k + 1)).IsIndepSet
      (stepThreePathSet (3 * k + 1) : Set (Fin (3 * k + 1))) := by
  refine ⟨isIndepSet_stepThreePathSet (3 * k + 1), fun S hS hCS v hvS ↦ ?_⟩
  rw [Finset.mem_coe, mem_stepThreePathSet]
  by_contra hmod
  rcases (by omega : v.1 % 3 = 1 ∨ v.1 % 3 = 2) with h1 | h2
  · have huC : (⟨v.1 - 1, by omega⟩ : Fin (3 * k + 1)) ∈ stepThreePathSet (3 * k + 1) := by
      rw [mem_stepThreePathSet]; dsimp only; omega
    exact hS (hCS huC) hvS (fun h ↦ by have := Fin.ext_iff.mp h; dsimp only at this; omega)
      ((SimpleGraph.pathGraph_adj).mpr (Or.inl (by dsimp only; omega)))
  · have huC : (⟨v.1 + 1, by omega⟩ : Fin (3 * k + 1)) ∈ stepThreePathSet (3 * k + 1) := by
      rw [mem_stepThreePathSet]; dsimp only; omega
    exact hS hvS (hCS huC) (fun h ↦ by have := Fin.ext_iff.mp h; dsimp only at this; omega)
      ((SimpleGraph.pathGraph_adj).mpr (Or.inl rfl))

/-- The cardinality of `stepThreePathSet (3 * k + 1)` is `k + 1`. -/
theorem card_stepThreePathSet (k : ℕ) :
    (stepThreePathSet (3 * k + 1)).card = k + 1 := by
  refine (Finset.card_bij
    (s := (Finset.univ : Finset (Fin (k + 1)))) (t := stepThreePathSet (3 * k + 1))
    (fun i _ ↦ (⟨3 * i.1, by omega⟩ : Fin (3 * k + 1))) ?_ ?_ ?_).symm.trans (Finset.card_fin _)
  · intro i _; rw [mem_stepThreePathSet]; dsimp only; omega
  · intro _ _ _ _ h; exact Fin.ext (by have := Fin.ext_iff.mp h; dsimp only at this; omega)
  · intro v hv; rw [mem_stepThreePathSet] at hv
    exact ⟨⟨v.1 / 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩

private lemma pathEndpointDelta_stepThreePathSet {k : ℕ} (hk : 1 ≤ k) :
    pathEndpointDelta (3 * k + 1) (stepThreePathSet (3 * k + 1)) = 0 := by
  have h0 : (⟨0, by omega⟩ : Fin (3 * k + 1)) ∈ stepThreePathSet (3 * k + 1) := by
    rw [mem_stepThreePathSet]; rfl
  have hlast :
      (⟨(3 * k + 1) - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (3 * k + 1)) ∈
        stepThreePathSet (3 * k + 1) := by
    rw [mem_stepThreePathSet]; dsimp only; omega
  rw [pathEndpointDelta_def, pathLeftEndpointDelta_def, pathRightEndpointDelta_def,
    dite_eq_left (by omega : 0 < 3 * k + 1), dite_eq_left (by omega : 0 < 3 * k + 1),
    ite_eq_left h0, ite_eq_left hlast]

/-- For every $k \ge 1$, `pathGapCount (3 * k + 1) (stepThreePathSet (3 * k + 1)) = k`. -/
theorem pathGapCount_stepThreePathSet {k : ℕ} (hk : 1 ≤ k) :
    pathGapCount (3 * k + 1) (stepThreePathSet (3 * k + 1)) = k := by
  have hC := maximal_isIndepSet_stepThreePathSet k
  have heq := two_mul_card_add_gap_add_delta_eq (by omega : 2 ≤ 3 * k + 1) hC
  have hcard := card_stepThreePathSet k
  have hdelta := pathEndpointDelta_stepThreePathSet hk
  omega

private lemma pathIsolatedCount_stepThreePathSet {k : ℕ} (hk : 1 ≤ k) :
    pathIsolatedCount (3 * k + 1) (stepThreePathSet (3 * k + 1)) = 0 := by
  rw [pathIsolatedCount_def, card_stepThreePathSet k, pathGapCount_stepThreePathSet hk,
    pathEndpointDelta_stepThreePathSet hk]
  omega

private lemma succ_mem_pathGapLeft_of_mem_of_empty {n : ℕ} {C : Finset (Fin n)}
    (hInd : (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    (hE : pathComplIsoSet n C = ∅) {m : ℕ} (hm1 : m + 1 < n)
    (hmC : (⟨m, by omega⟩ : Fin n) ∈ C) :
    (⟨m + 1, hm1⟩ : Fin n) ∈ pathGapLeft n C := by
  have hnotMem : (⟨m + 1, hm1⟩ : Fin n) ∉ C := fun h ↦
    not_adj_of_mem_isIndepSet hInd hmC h (Or.inl rfl)
  have hnotR : (⟨m + 1, hm1⟩ : Fin n) ∉ pathGapRight n C := by
    intro hR
    obtain ⟨_, _, _, hpred⟩ := Finset.mem_filter.mp hR
    rw [show (⟨(⟨m + 1, hm1⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at hpred
    exact hpred hmC
  by_contra hNL
  have hmemE : (⟨m + 1, hm1⟩ : Fin n) ∈ pathComplIsoSet n C := by
    rw [pathComplIsoSet, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨⟨Finset.mem_univ _, hnotMem⟩, fun h ↦ h.elim hNL hnotR⟩
  exact Finset.notMem_empty _ (hE ▸ hmemE)

/-- For a maximal independent set `C` of $P_n$ ($n \ge 2$), $P_n \setminus C$ has no isolated
vertices ($e = 0$) if and only if $n \equiv 1 \pmod{3}$ and `C = stepThreePathSet n`. -/
theorem pathIsolatedCount_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    pathIsolatedCount n C = 0 ↔ n % 3 = 1 ∧ C = stepThreePathSet n := by
  constructor
  · intro he0
    have hE0 : (pathComplIsoSet n C).card = 0 := by
      rw [card_pathComplIsoSet_eq_pathIsolatedCount hn hC, he0]
    have hEempty : pathComplIsoSet n C = ∅ := Finset.card_eq_zero.mp hE0
    have h0C : (⟨0, by omega⟩ : Fin n) ∈ C := by
      have h1 := card_pathComplIsoSet_eq hn hC
      rw [hE0] at h1
      have hd0 : pathLeftEndpointDelta n C = 0 := by omega
      rw [pathLeftEndpointDelta_def, dite_eq_left (by omega : 0 < n)] at hd0
      by_contra h0
      rw [ite_eq_right h0] at hd0
      exact one_ne_zero hd0
    have hlastC : (⟨n - 1, by omega⟩ : Fin n) ∈ C := by
      by_contra hlast
      have hmem := last_mem_pathComplPosIsoSet_of_notMem hn hC hlast
      rw [pathComplPosIsoSet, hEempty, Finset.filter_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hstep_sub : ∀ m : ℕ, ∀ hm : m < n, m % 3 = 0 → (⟨m, hm⟩ : Fin n) ∈ C := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm hmod
        rcases (by omega : m = 0 ∨ 3 ≤ m) with rfl | hm3
        · exact h0C
        · have hm3_mem := ih (m - 3) (by omega) (by omega) (by omega)
          have hL := succ_mem_pathGapLeft_of_mem_of_empty hC.prop hEempty (by omega) hm3_mem
          obtain ⟨_, hnext_notMem, hlt, hsucc⟩ := Finset.mem_filter.mp hL
          by_contra hm_notMem
          exact no_three_consecutive_notMem hC (by omega : (m - 2) + 2 < n)
            (by rw [show (⟨m - 2, by omega⟩ : Fin n) = ⟨(m - 3) + 1, by omega⟩ from
                  Fin.ext (by dsimp only; omega)]; exact hnext_notMem)
            (by rw [show (⟨(m - 2) + 1, by omega⟩ : Fin n) =
                  ⟨(⟨(m - 3) + 1, by omega⟩ : Fin n).1 + 1, hlt⟩ from
                  Fin.ext (by dsimp only; omega)]; exact hsucc)
            (by rw [show (⟨(m - 2) + 2, by omega⟩ : Fin n) = ⟨m, hm⟩ from
                  Fin.ext (by dsimp only; omega)]; exact hm_notMem)
    have hnmod : n % 3 = 1 := by
      by_contra hne1
      rcases (by omega : (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2) with h1 | h2
      · exact not_adj_of_mem_isIndepSet hC.prop
          (hstep_sub (n - 2) (by omega) (by omega)) hlastC (Or.inl (by dsimp only; omega))
      · have hL := succ_mem_pathGapLeft_of_mem_of_empty hC.prop hEempty (by omega)
          (hstep_sub (n - 3) (by omega) (by omega))
        obtain ⟨_, _, hlt, hsucc⟩ := Finset.mem_filter.mp hL
        rw [show (⟨(⟨(n - 3) + 1, by omega⟩ : Fin n).1 + 1, hlt⟩ : Fin n) =
          ⟨n - 1, by omega⟩ from Fin.ext (by dsimp only; omega)] at hsucc
        exact hsucc hlastC
    refine ⟨hnmod, Finset.ext fun v ↦ ?_⟩
    rw [mem_stepThreePathSet]
    refine ⟨fun hvC ↦ ?_, fun hmod ↦ hstep_sub v.1 v.2 hmod⟩
    by_contra hmod
    rcases (by omega : v.1 % 3 = 1 ∨ v.1 % 3 = 2) with h1 | h2
    · exact not_adj_of_mem_isIndepSet hC.prop (hstep_sub (v.1 - 1) (by omega) (by omega)) hvC
        (Or.inl (by dsimp only; omega))
    · exact not_adj_of_mem_isIndepSet hC.prop hvC (hstep_sub (v.1 + 1) (by omega) (by omega))
        (Or.inl rfl)
  · rintro ⟨hnmod, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨(n - 1) / 3, by omega⟩
    exact pathIsolatedCount_stepThreePathSet (by omega)

/-- When $n \ge 2$ and $n \equiv 0, 2 \pmod{3}$, every maximal independent set `C` of $P_n$
yields $\mathfrak{a}(P_n(C)) = 0$ and $h_{\alpha}(P_n(C)) = -b_n$ if
$|C| + \delta = \lceil n / 2 \rceil + 1$ and $b_n$ otherwise. -/
theorem aInvariant_and_hCoeff_vertexSuspension_pathGraph_of_mod_three_ne_one
    {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 0 ∨ n % 3 = 2) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    aInvariant (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))) = 0 ∧
      hCoeff (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n)))
        (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))).indepNum =
        if C.card + pathEndpointDelta n C = (n + 1) / 2 + 1 then -pathSignedValue n
        else pathSignedValue n := by
  have he_ne : pathIsolatedCount n C ≠ 0 := fun h0 ↦ by
    have h1 := (pathIsolatedCount_eq_zero_iff hn hC).mp h0; omega
  have heval :
      (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))).independencePolynomial.eval
        (-1) = (SimpleGraph.pathGraph n).independencePolynomial.eval (-1) := by
    rw [eval_neg_one_independencePolynomial_vertexSuspension,
      independencePolynomial_pathGraph_induce_compl hn hC, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, add_neg_cancel, zero_pow he_ne,
      zero_mul, sub_zero]
  have hp_ne : (SimpleGraph.pathGraph n).independencePolynomial.eval (-1) ≠ 0 := by
    rw [← pathEvalNegOne_def, pathEvalNegOne_mod_six]; split_ifs <;> omega
  refine ⟨by rw [aInvariant_eq_zero_iff, heval]; exact hp_ne, ?_⟩
  rw [hCoeff_indepNum_eq, heval, indepNum_vertexSuspension_pathGraph hn hC, pathSignedValue_def]
  split_ifs
  · rw [pow_succ']; ring
  · rfl

/-- When $n = 3k + 1$ ($k \ge 1$) and `C = stepThreePathSet (3 * k + 1)`, the suspension
$P_n(C)$ has $\mathfrak{a}(P_n(C)) = 0$ and
$h_{\alpha}(P_n(C)) = (-1)^{\lceil n / 2 \rceil + k + 1}$. -/
theorem aInvariant_and_hCoeff_vertexSuspension_pathGraph_stepThree
    {k : ℕ} (hk : 1 ≤ k) :
    aInvariant (vertexSuspension (SimpleGraph.pathGraph (3 * k + 1))
      (stepThreePathSet (3 * k + 1) : Set (Fin (3 * k + 1)))) = 0 ∧
    hCoeff (vertexSuspension (SimpleGraph.pathGraph (3 * k + 1))
      (stepThreePathSet (3 * k + 1) : Set (Fin (3 * k + 1))))
      (vertexSuspension (SimpleGraph.pathGraph (3 * k + 1))
        (stepThreePathSet (3 * k + 1) : Set (Fin (3 * k + 1)))).indepNum =
      (-1 : ℤ) ^ ((3 * k + 2) / 2 + k + 1) := by
  have hn : 2 ≤ 3 * k + 1 := by omega
  have hC := maximal_isIndepSet_stepThreePathSet k
  have heval :
      (vertexSuspension (SimpleGraph.pathGraph (3 * k + 1))
        (stepThreePathSet (3 * k + 1) : Set (Fin (3 * k + 1)))).independencePolynomial.eval (-1) =
        (-1 : ℤ) ^ (k + 1) := by
    rw [eval_neg_one_independencePolynomial_vertexSuspension,
      independencePolynomial_pathGraph_induce_compl hn hC,
      pathIsolatedCount_stepThreePathSet hk, pathGapCount_stepThreePathSet hk,
      ← pathEvalNegOne_def, pathEvalNegOne_mod_six]
    have hp0 :
        (if (3 * k + 1) % 6 = 0 ∨ (3 * k + 1) % 6 = 5 then (1 : ℤ)
          else if (3 * k + 1) % 6 = 1 ∨ (3 * k + 1) % 6 = 4 then 0 else -1) = 0 := by
      split_ifs <;> omega
    rw [hp0]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat, Polynomial.eval_X, pow_zero, one_mul]
    rw [show (1 + 2 * (-1 : ℤ)) = -1 from by ring, pow_succ']
    ring
  have hindep :
      (vertexSuspension (SimpleGraph.pathGraph (3 * k + 1))
        (stepThreePathSet (3 * k + 1) : Set (Fin (3 * k + 1)))).indepNum =
        (3 * k + 2) / 2 := by
    rw [indepNum_vertexSuspension_pathGraph hn hC, card_stepThreePathSet k,
      pathEndpointDelta_stepThreePathSet hk,
      ite_eq_right (by omega : k + 1 + 0 ≠ (3 * k + 1 + 1) / 2 + 1)]
  refine ⟨by rw [aInvariant_eq_zero_iff, heval]; exact pow_ne_zero _ (by decide), ?_⟩
  rw [hCoeff_indepNum_eq, hindep, heval, ← pow_add, Nat.add_assoc]

/-- When $n \ge 2$, $n \equiv 1 \pmod{3}$, and `C` is a maximal independent set of $P_n$ distinct
from `stepThreePathSet n`, the suspension $P_n(C)$ satisfies $\mathfrak{a}(P_n(C)) < 0$. -/
theorem aInvariant_vertexSuspension_pathGraph_lt_zero
    {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 1) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)))
    (hne : C ≠ stepThreePathSet n) :
    aInvariant (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))) < 0 := by
  have he_ne : pathIsolatedCount n C ≠ 0 :=
    fun h0 ↦ hne ((pathIsolatedCount_eq_zero_iff hn hC).mp h0).2
  have heval :
      (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))).independencePolynomial.eval
        (-1) = 0 := by
    rw [eval_neg_one_independencePolynomial_vertexSuspension,
      independencePolynomial_pathGraph_induce_compl hn hC,
      ← pathEvalNegOne_def, pathEvalNegOne_mod_six]
    have hp0 :
        (if n % 6 = 0 ∨ n % 6 = 5 then (1 : ℤ)
          else if n % 6 = 1 ∨ n % 6 = 4 then 0 else -1) = 0 := by
      split_ifs <;> omega
    rw [hp0]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat, Polynomial.eval_X, add_neg_cancel, zero_pow he_ne, zero_mul, sub_zero]
  have hle := aInvariant_nonpos (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n)))
  have hne0 :
      aInvariant (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))) ≠ 0 := fun h0 ↦ by
    rw [aInvariant_eq_zero_iff, heval] at h0; exact h0 rfl
  omega

end PathSuspensionMain

/-! ### 4. Pseudo-Gorenstein$^{*}$ Classification and Concrete Witnesses -/

section PathSuspensionCorAndWitnesses

private lemma isPseudoGorensteinStar_iff_aInvariant_and_hCoeff {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    IsPseudoGorensteinStar G ↔ aInvariant G = 0 ∧ hCoeff G G.indepNum = 1 := by
  cases nonempty_fintype V
  rw [isPseudoGorensteinStar_def, isPseudoGorenstein_iff, and_comm]
  refine and_congr_right fun ha ↦ ?_
  have hm : rootMultiplicityNegOne G = 0 := by
    have h := aInvariant_eq_neg_rootMultiplicityNegOne G; omega
  have hdeg : hPolyDegree G = G.indepNum := by rw [hPolyDegree_eq, hm, Nat.sub_zero]
  rw [← hCoeff_hPolyDegree, hdeg]

private lemma neg_one_pow_eq_one_iff (m : ℕ) : (-1 : ℤ) ^ m = 1 ↔ m % 2 = 0 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [← two_mul, pow_mul, pow_add]

private lemma pathSignedValue_eq_one_iff (n : ℕ) :
    pathSignedValue n = 1 ↔ n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11 := by
  rw [pathSignedValue_mod_twelve]
  rcases (by omega :
      n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
      n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11) with
    h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

private lemma pathSignedValue_eq_neg_one_iff (n : ℕ) :
    pathSignedValue n = -1 ↔ n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 8 := by
  rw [pathSignedValue_mod_twelve]
  rcases (by omega :
      n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
      n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11) with
    h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

private lemma stepThree_parity_iff (k : ℕ) :
    ((3 * k + 2) / 2 + k + 1) % 2 = 0 ↔
      (3 * k + 1) % 12 = 1 ∨ (3 * k + 1) % 12 = 4 := by
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q := ⟨k / 4, by omega⟩
    have hdiv : (3 * (4 * q) + 2) / 2 = 6 * q + 1 := by omega
    rw [hdiv]; omega
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q + 1 := ⟨k / 4, by omega⟩
    have hdiv : (3 * (4 * q + 1) + 2) / 2 = 6 * q + 2 := by omega
    rw [hdiv]; omega
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q + 2 := ⟨k / 4, by omega⟩
    have hdiv : (3 * (4 * q + 2) + 2) / 2 = 6 * q + 4 := by omega
    rw [hdiv]; omega
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q + 3 := ⟨k / 4, by omega⟩
    have hdiv : (3 * (4 * q + 3) + 2) / 2 = 6 * q + 5 := by omega
    rw [hdiv]; omega

/-- For $n \ge 2$ and any maximal independent set `C` of $P_n$, the suspension $P_n(C)$ is
pseudo-Gorenstein$^{*}$ if and only if:
- $n \equiv 0, 2, 9, 11 \pmod{12}$ and $|C| + \delta \le \lceil n / 2 \rceil$, or
- $n \equiv 3, 5, 6, 8 \pmod{12}$ and $|C| + \delta = \lceil n / 2 \rceil + 1$, or
- $n \equiv 1, 4 \pmod{12}$ and `C = stepThreePathSet n`. -/
theorem isPseudoGorensteinStar_vertexSuspension_pathGraph_iff
    {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)}
    (hC : Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n))) :
    IsPseudoGorensteinStar (vertexSuspension (SimpleGraph.pathGraph n) (C : Set (Fin n))) ↔
      ((n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11) ∧
        C.card + pathEndpointDelta n C ≤ (n + 1) / 2) ∨
      ((n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 8) ∧
        C.card + pathEndpointDelta n C = (n + 1) / 2 + 1) ∨
      ((n % 12 = 1 ∨ n % 12 = 4) ∧ C = stepThreePathSet n) := by
  rw [isPseudoGorensteinStar_iff_aInvariant_and_hCoeff]
  rcases (by omega : (n % 3 = 0 ∨ n % 3 = 2) ∨ n % 3 = 1) with hmod | hmod
  · obtain ⟨ha, hc⟩ :=
      aInvariant_and_hCoeff_vertexSuspension_pathGraph_of_mod_three_ne_one hn hmod hC
    rw [ha, eq_self_iff_true, true_and, hc]
    have hle := card_add_endpointDelta_le hn hC
    by_cases hs : C.card + pathEndpointDelta n C = (n + 1) / 2 + 1
    · have hneg : (-pathSignedValue n = 1 ↔ pathSignedValue n = -1) := by omega
      rw [ite_eq_left hs, hneg, pathSignedValue_eq_neg_one_iff]
      refine ⟨fun h ↦ Or.inr (Or.inl ⟨h, hs⟩), ?_⟩
      rintro (⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩)
      · omega
      · exact h2
      · rcases h3 with h3 | h3 <;> omega
    · rw [ite_eq_right hs, pathSignedValue_eq_one_iff]
      refine ⟨fun h ↦ Or.inl ⟨h, by omega⟩, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩)
      · exact h1
      · exact (hs h2).elim
      · rcases h3 with h3 | h3 <;> omega
  · by_cases hCeq : C = stepThreePathSet n
    · subst hCeq
      obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨(n - 1) / 3, by omega⟩
      obtain ⟨ha, hc⟩ :=
        aInvariant_and_hCoeff_vertexSuspension_pathGraph_stepThree (by omega : 1 ≤ k)
      rw [ha, eq_self_iff_true, true_and, hc, neg_one_pow_eq_one_iff, stepThree_parity_iff]
      refine ⟨fun h ↦ Or.inr (Or.inr ⟨h, rfl⟩), ?_⟩
      rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩)
      · rcases h1 with h1 | h1 | h1 | h1 <;> omega
      · rcases h2 with h2 | h2 | h2 | h2 <;> omega
      · exact h3
    · have hlt := aInvariant_vertexSuspension_pathGraph_lt_zero hn hmod hC hCeq
      refine ⟨fun ⟨ha, _⟩ ↦ by omega, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩)
      · rcases h1 with h1 | h1 | h1 | h1 <;> omega
      · rcases h2 with h2 | h2 | h2 | h2 <;> omega
      · exact (hCeq h3).elim

private lemma maximal_isIndepSet_pathGraph_iff (n : ℕ) (C : Finset (Fin n)) :
    Maximal (SimpleGraph.pathGraph n).IsIndepSet (C : Set (Fin n)) ↔
      (∀ u ∈ C, ∀ v ∈ C, ¬ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∧
      (∀ v : Fin n, v ∉ C → ∃ u ∈ C, u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := by
  constructor
  · exact fun hC ↦ ⟨fun u hu v hv ↦ not_adj_of_mem_isIndepSet hC.prop hu hv,
      fun v hv ↦ exists_adj_mem_of_notMem hC hv⟩
  · rintro ⟨hind, hmax⟩
    refine ⟨fun u hu v hv _ hadj ↦ hind u hu v hv ((SimpleGraph.pathGraph_adj).mp hadj),
      fun S hS hCS v hvS ↦ ?_⟩
    rw [Finset.mem_coe]
    by_contra hvC
    obtain ⟨u, huC, hadj⟩ := hmax v hvC
    exact hS (hCS huC) hvS (fun h ↦ hvC (h ▸ huC)) ((SimpleGraph.pathGraph_adj).mpr hadj)

/-- Witness for $n = 2$ and $C = \{0\}$: $P_2(C)$ is not pseudo-Gorenstein$^{*}$ since
$|C| + \delta = 2 = \lceil 2 / 2 \rceil + 1$ while $2 \equiv 2 \pmod{12}$. -/
theorem not_isPseudoGorensteinStar_vertexSuspension_pathGraph_two :
    ¬ IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.pathGraph 2) (({0} : Finset (Fin 2)) : Set _)) := by
  have hC : Maximal (SimpleGraph.pathGraph 2).IsIndepSet (({0} : Finset (Fin 2)) : Set _) :=
    (maximal_isIndepSet_pathGraph_iff 2 {0}).mpr (by decide)
  rw [isPseudoGorensteinStar_vertexSuspension_pathGraph_iff (by decide) hC]; decide

/-- Witness for $n = 9$ and $C = \{0, 2, 4, 6, 8\}$: $P_9(C)$ is pseudo-Gorenstein$^{*}$ since
$9 \equiv 9 \pmod{12}$ and $|C| + \delta = 5 \le \lceil 9 / 2 \rceil$. -/
theorem isPseudoGorensteinStar_vertexSuspension_pathGraph_nine :
    IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.pathGraph 9)
        (({0, 2, 4, 6, 8} : Finset (Fin 9)) : Set _)) := by
  have hC : Maximal (SimpleGraph.pathGraph 9).IsIndepSet
      (({0, 2, 4, 6, 8} : Finset (Fin 9)) : Set _) :=
    (maximal_isIndepSet_pathGraph_iff 9 {0, 2, 4, 6, 8}).mpr (by decide)
  rw [isPseudoGorensteinStar_vertexSuspension_pathGraph_iff (by decide) hC]; decide

/-- Witness for $n = 3$ and $C = \{1\}$: $P_3(C)$ is pseudo-Gorenstein$^{*}$ since
$3 \equiv 3 \pmod{12}$ and $|C| + \delta = 3 = \lceil 3 / 2 \rceil + 1$. -/
theorem isPseudoGorensteinStar_vertexSuspension_pathGraph_three :
    IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.pathGraph 3) (({1} : Finset (Fin 3)) : Set _)) := by
  have hC : Maximal (SimpleGraph.pathGraph 3).IsIndepSet (({1} : Finset (Fin 3)) : Set _) :=
    (maximal_isIndepSet_pathGraph_iff 3 {1}).mpr (by decide)
  rw [isPseudoGorensteinStar_vertexSuspension_pathGraph_iff (by decide) hC]; decide

/-- Witness for $n = 4$ and $C = \{0, 3\}$: $P_4(C)$ is pseudo-Gorenstein$^{*}$ since
$4 \equiv 4 \pmod{12}$ and $C$ equals the step-$3$ set $\{0, 3\}$. -/
theorem isPseudoGorensteinStar_vertexSuspension_pathGraph_four_stepThree :
    IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.pathGraph 4) (({0, 3} : Finset (Fin 4)) : Set _)) := by
  have hC : Maximal (SimpleGraph.pathGraph 4).IsIndepSet
      (({0, 3} : Finset (Fin 4)) : Set _) :=
    (maximal_isIndepSet_pathGraph_iff 4 {0, 3}).mpr (by decide)
  rw [isPseudoGorensteinStar_vertexSuspension_pathGraph_iff (by decide) hC]; decide

/-- Witness for $n = 4$ and $C = \{0, 2\} \neq \{0, 3\}$: $P_4(C)$ has
$\mathfrak{a}(P_4(C)) < 0$. -/
theorem aInvariant_vertexSuspension_pathGraph_four_lt_zero :
    aInvariant
      (vertexSuspension (SimpleGraph.pathGraph 4)
        (({0, 2} : Finset (Fin 4)) : Set _)) < 0 := by
  have hC : Maximal (SimpleGraph.pathGraph 4).IsIndepSet
      (({0, 2} : Finset (Fin 4)) : Set _) :=
    (maximal_isIndepSet_pathGraph_iff 4 {0, 2}).mpr (by decide)
  exact aInvariant_vertexSuspension_pathGraph_lt_zero (by decide) (by decide) hC (by decide)

/-- Witness for $n = 4$ and $C = \{0, 2\} \neq \{0, 3\}$: $P_4(C)$ is not
pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_vertexSuspension_pathGraph_four_nonStepThree :
    ¬ IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.pathGraph 4) (({0, 2} : Finset (Fin 4)) : Set _)) := by
  have hC : Maximal (SimpleGraph.pathGraph 4).IsIndepSet
      (({0, 2} : Finset (Fin 4)) : Set _) :=
    (maximal_isIndepSet_pathGraph_iff 4 {0, 2}).mpr (by decide)
  rw [isPseudoGorensteinStar_vertexSuspension_pathGraph_iff (by decide) hC]; decide

end PathSuspensionCorAndWitnesses

end Papers.arxiv_2603_08502
