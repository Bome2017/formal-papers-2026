module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova,
   and Austin Luo, "Chip-firing on the Lattice of Nonnegative Integer Points",
   arXiv:2601.09125, https://arxiv.org/abs/2601.09125. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   for Formal Papers; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.ChipFiring.DirectedConfluence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Order.Cover

import Mathlib.Tactic.Linarith

/-!
# Preliminaries, Quadrant Lattice Graph, and Row-by-Row Firing Recurrence

This module formalizes Section 2 and the row-by-row chip-firing dynamics
underlying the intermediate firing configuration (`Section 4.1`) of `arXiv:2601.09125v2`:

1. **Global confluence on directed graphs** (`Theorem 2.1`, ):
   `theorem_2_1_confluence` establishes the termination dichotomy and move-count,
   terminal-configuration, and vertex firing-multiplicity invariance on locally out-finite
   directed graphs `Digraph V` (`theorem_2_1_confluence_fintype` specializes to `[Finite V]`).
2. **Quadrant lattice graph** (`quadrantDigraph`): the Hasse diagram of $\mathbb{Z}_{\ge 0}^2$
   with coordinatewise partial order (`quadrantDigraph_adj_iff_covBy`), row grading (`vertexRow`),
   left-to-right row order (`IsLeftOf`, `isLeftOf_iff_snd_lt`, `example_1_left_of_and_row`),
   root `(0, 0)` (`quadrantRoot`), and initial configuration of $2^n$ chips at the root
   (`initialConfig`).
3. **Row-by-row firing process and intermediate firing configuration** (`intermedConfig`,
   `intermedRowList`): defines `intermedConfig` directly from the row-by-row chip-firing sequence
   on `quadrantDigraph` and proves its exact floor-halving recurrence.

## Main declarations

- `Papers.arxiv_2601_09125.HasInfiniteUnlabeledRun`
- `Papers.arxiv_2601_09125.theorem_2_1_confluence`
- `Papers.arxiv_2601_09125.theorem_2_1_confluence_fintype`
- `Papers.arxiv_2601_09125.quadrantDigraph`
- `Papers.arxiv_2601_09125.quadrantDigraph_adj_iff_covBy`
- `Papers.arxiv_2601_09125.vertexRow`, `Papers.arxiv_2601_09125.IsLeftOf`
- `Papers.arxiv_2601_09125.example_1_left_of_and_row`
- `Papers.arxiv_2601_09125.quadrantRoot`, `Papers.arxiv_2601_09125.initialConfig`
- `Papers.arxiv_2601_09125.intermedConfig`, `Papers.arxiv_2601_09125.intermedRowList`
- `Papers.arxiv_2601_09125.intermedConfig_recurrence`

## Source correspondence

- `5_Unlabeled_Chip_Firing_on_Grid.tex`:
  - `Theorem 2.1` (, L136-138): `theorem_2_1_confluence`,
    `theorem_2_1_confluence_fintype`.
  - Section 2.2 definitions (L144-152): `quadrantDigraph`, `quadrantDigraph_adj_iff_covBy`,
    `vertexRow`, `IsLeftOf`, `isLeftOf_iff_snd_lt`, `quadrantRoot`, `initialConfig`.
  - `Example 1` (L146-148): `example_1_left_of_and_row`.
  - Section 4.1 intermediate firing configuration (L296-297): `rowStageSeq`, `cfgAfterRows`,
    `intermedConfig`, `intermedConfig_recurrence`, `intermedRowList`, `nextIntermedRowList_def`.
-/

@[expose] public section

namespace Papers.arxiv_2601_09125

section DirectedConfluenceDichotomy

variable {V : Type*}

/-- An unlabeled chip-firing game on `D` starting from `c` admits an infinite legal firing run
if there exists an infinite vertex sequence `f : ℕ → V` whose every finite prefix is legal. -/
def HasInfiniteUnlabeledRun (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) : Prop :=
  ∃ f : ℕ → V, ∀ k : ℕ, D.IsLegalUnlabeledFiringSeq hfin c ((List.range k).map f)

theorem hasInfiniteUnlabeledRun_def (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) :
    HasInfiniteUnlabeledRun D hfin c =
      (∃ f : ℕ → V, ∀ k : ℕ, D.IsLegalUnlabeledFiringSeq hfin c ((List.range k).map f)) :=
  rfl

@[simp]
theorem hasInfiniteUnlabeledRun_iff (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) :
    HasInfiniteUnlabeledRun D hfin c ↔
      ∃ f : ℕ → V, ∀ k : ℕ, D.IsLegalUnlabeledFiringSeq hfin c ((List.range k).map f) :=
  Iff.rfl

private structure ReachableConfig (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) where
  cfg : V → ℕ
  legal_exists : ∃ L : List V,
    D.IsLegalUnlabeledFiringSeq hfin c L ∧ D.unlabeledFireSeq hfin c L = cfg

private lemma exists_fireable_of_no_stable {D : Digraph V}
    {hfin : ∀ v : V, (D.outNeighborSet v).Finite} {c : V → ℕ}
    (hno : ¬ ∃ L : List V,
      D.IsLegalUnlabeledFiringSeq hfin c L ∧
        D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L))
    (s : ReachableConfig D hfin c) :
    ∃ v : V, D.CanUnlabeledFire hfin s.cfg v := by
  by_contra hnot
  push Not at hnot
  obtain ⟨L, hL, hseq⟩ := s.legal_exists
  apply hno
  refine ⟨L, hL, ?_⟩
  rw [hseq, D.isStableUnlabeledConfig_iff]
  exact hnot

private noncomputable def chooseNextVertex {D : Digraph V}
    {hfin : ∀ v : V, (D.outNeighborSet v).Finite} {c : V → ℕ}
    (hno : ¬ ∃ L : List V,
      D.IsLegalUnlabeledFiringSeq hfin c L ∧
        D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L))
    (s : ReachableConfig D hfin c) : V :=
  Classical.choose (exists_fireable_of_no_stable hno s)

private noncomputable def stepReachable {D : Digraph V}
    {hfin : ∀ v : V, (D.outNeighborSet v).Finite} {c : V → ℕ}
    (hno : ¬ ∃ L : List V,
      D.IsLegalUnlabeledFiringSeq hfin c L ∧
        D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L))
    (s : ReachableConfig D hfin c) : ReachableConfig D hfin c where
  cfg := D.unlabeledFire hfin s.cfg (chooseNextVertex hno s)
  legal_exists := by
    obtain ⟨L, hL, hseq⟩ := s.legal_exists
    have hv : D.CanUnlabeledFire hfin s.cfg (chooseNextVertex hno s) :=
      Classical.choose_spec (exists_fireable_of_no_stable hno s)
    refine ⟨L ++ [chooseNextVertex hno s], ?_, ?_⟩
    · rw [D.isLegalUnlabeledFiringSeq_append, hseq]
      refine ⟨hL, ?_⟩
      rw [D.isLegalUnlabeledFiringSeq_cons]
      exact ⟨hv, (D.isLegalUnlabeledFiringSeq_nil hfin _).mpr trivial⟩
    · rw [D.unlabeledFireSeq_append, hseq, D.unlabeledFireSeq_cons, D.unlabeledFireSeq_nil]

private noncomputable def iterReachable {D : Digraph V}
    {hfin : ∀ v : V, (D.outNeighborSet v).Finite} {c : V → ℕ}
    (hno : ¬ ∃ L : List V,
      D.IsLegalUnlabeledFiringSeq hfin c L ∧
        D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L)) :
    ℕ → ReachableConfig D hfin c
  | 0 =>
      ⟨c, ⟨[], (D.isLegalUnlabeledFiringSeq_nil hfin c).mpr trivial,
        D.unlabeledFireSeq_nil hfin c⟩⟩
  | k + 1 => stepReachable hno (iterReachable hno k)

/-- Global confluence for unlabeled chip-firing on directed graphs (`Theorem 2.1`,
, Theorem 1.1 of Björner and Lovász 1992): from any initial chip
configuration `c` on a locally out-finite directed graph `D`, either the game admits an infinite
legal firing run and never stabilizes, or no infinite run exists and all stabilizing legal firing
sequences have the same length, reach the same stable configuration, and fire every vertex the
same number of times. -/
theorem theorem_2_1_confluence [DecidableEq V] (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) :
    (HasInfiniteUnlabeledRun D hfin c ∧
      ∀ L : List V, D.IsLegalUnlabeledFiringSeq hfin c L →
        ¬ D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L)) ∨
    (¬ HasInfiniteUnlabeledRun D hfin c ∧
      ∃ (c_stab : V → ℕ) (N : ℕ) (f_count : V → ℕ),
        D.IsStableUnlabeledConfig hfin c_stab ∧
        (∃ L : List V,
          D.IsLegalUnlabeledFiringSeq hfin c L ∧ D.unlabeledFireSeq hfin c L = c_stab) ∧
        (∀ L : List V, D.IsLegalUnlabeledFiringSeq hfin c L → L.length ≤ N) ∧
        ∀ L : List V, D.IsLegalUnlabeledFiringSeq hfin c L →
          D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L) →
            L.length = N ∧
            D.unlabeledFireSeq hfin c L = c_stab ∧
            ∀ v : V, L.count v = f_count v) := by
  by_cases hex : ∃ L : List V,
      D.IsLegalUnlabeledFiringSeq hfin c L ∧
        D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L)
  · right
    obtain ⟨L₀, hL₀, hstab₀⟩ := hex
    refine ⟨?_, D.unlabeledFireSeq hfin c L₀, L₀.length, fun v ↦ L₀.count v,
      hstab₀, ⟨L₀, hL₀, rfl⟩, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      have hlen := hL₀.length_le_of_isStable hstab₀ (hf (L₀.length + 1))
      simp only [List.length_map, List.length_range] at hlen
      omega
    · intro L hL
      exact hL₀.length_le_of_isStable hstab₀ hL
    · intro L hL hstab
      refine ⟨hL.length_eq_of_isStable hstab hL₀ hstab₀,
        hL.unlabeledFireSeq_eq_of_isStable hstab hL₀ hstab₀, fun v ↦ ?_⟩
      exact hL.count_eq_of_isStable hstab hL₀ hstab₀ v
  · left
    refine ⟨?_, fun L hL hstab ↦ hex ⟨L, hL, hstab⟩⟩
    let f : ℕ → V := fun k ↦ chooseNextVertex hex (iterReachable hex k)
    have htrack : ∀ k : ℕ,
        D.IsLegalUnlabeledFiringSeq hfin c ((List.range k).map f) ∧
          D.unlabeledFireSeq hfin c ((List.range k).map f) = (iterReachable hex k).cfg := by
      intro k
      induction k with
      | zero =>
        simp [iterReachable]
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        have hv : D.CanUnlabeledFire hfin (iterReachable hex k).cfg (f k) :=
          Classical.choose_spec (exists_fireable_of_no_stable hex (iterReachable hex k))
        refine ⟨?_, ?_⟩
        · rw [D.isLegalUnlabeledFiringSeq_append, ih.2]
          refine ⟨ih.1, ?_⟩
          rw [D.isLegalUnlabeledFiringSeq_cons]
          exact ⟨hv, (D.isLegalUnlabeledFiringSeq_nil hfin _).mpr trivial⟩
        · rw [D.unlabeledFireSeq_append, ih.2, D.unlabeledFireSeq_cons, D.unlabeledFireSeq_nil]
          dsimp [iterReachable, stepReachable, f]
    exact ⟨f, fun k ↦ (htrack k).1⟩

/-- Finite-digraph specialization of `Theorem 2.1` (, L136-138). -/
theorem theorem_2_1_confluence_fintype [Finite V] [DecidableEq V]
    (D : Digraph V) (c : V → ℕ) :
    (HasInfiniteUnlabeledRun D (fun _ ↦ Set.toFinite _) c ∧
      ∀ L : List V, D.IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L →
        ¬ D.IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
            (D.unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L)) ∨
    (¬ HasInfiniteUnlabeledRun D (fun _ ↦ Set.toFinite _) c ∧
      ∃ (c_stab : V → ℕ) (N : ℕ) (f_count : V → ℕ),
        D.IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _) c_stab ∧
        (∃ L : List V,
          D.IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L ∧
            D.unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L = c_stab) ∧
        (∀ L : List V,
          D.IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L → L.length ≤ N) ∧
        ∀ L : List V,
          D.IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L →
          D.IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
            (D.unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L) →
            L.length = N ∧
            D.unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L = c_stab ∧
            ∀ v : V, L.count v = f_count v) :=
  theorem_2_1_confluence D (fun _ ↦ Set.toFinite _) c

/-- Every locally finite unlabeled chip-firing configuration that admits no reachable stable
configuration has an infinite legal firing run (`Theorem 2.1`, , L136-138).
-/
theorem hasInfiniteUnlabeledRun_of_no_stable (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ)
    (hno : ∀ L : List V, D.IsLegalUnlabeledFiringSeq hfin c L →
      ¬ D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L)) :
    HasInfiniteUnlabeledRun D hfin c := by
  classical
  rcases theorem_2_1_confluence D hfin c with
      ⟨hinf, _⟩ | ⟨_, _, _, _, hstab, ⟨L, hL, rfl⟩, _, _⟩
  · exact hinf
  · exact False.elim (hno L hL hstab)

end DirectedConfluenceDichotomy

section QuadrantSetup

/-- The Hasse diagram of $\mathbb{Z}_{\ge 0}^2$: directed graph on `ℕ × ℕ` with directed edges
`(x, y) → (x + 1, y)` and `(x, y) → (x, y + 1)`. -/
def quadrantDigraph : Digraph (ℕ × ℕ) where
  Adj u v := v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)

theorem quadrantDigraph_def :
    quadrantDigraph = { Adj := fun u v ↦ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1) } :=
  rfl

@[simp]
theorem quadrantDigraph_adj (u v : ℕ × ℕ) :
    quadrantDigraph.Adj u v ↔ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1) :=
  Iff.rfl

/-- `quadrantDigraph` is the exact Hasse diagram (covering relation `⋖`) of `ℕ × ℕ` equipped
with the coordinatewise partial order. -/
theorem quadrantDigraph_adj_iff_covBy (u v : ℕ × ℕ) :
    quadrantDigraph.Adj u v ↔ u ⋖ v := by
  rw [quadrantDigraph_adj, covBy_iff_lt_and_eq_or_eq]
  constructor
  · intro h
    rcases h with rfl | rfl
    · refine ⟨?_, fun w huw hwv ↦ ?_⟩
      · rw [Prod.lt_iff]
        left
        exact ⟨Nat.lt_succ_self u.1, le_rfl⟩
      · rcases Prod.le_def.mp huw with ⟨h1, h2⟩
        rcases Prod.le_def.mp hwv with ⟨h3, h4⟩
        by_cases hx : w.1 = u.1
        · left
          exact Prod.ext hx (by omega)
        · right
          exact Prod.ext (by omega) (by omega)
    · refine ⟨?_, fun w huw hwv ↦ ?_⟩
      · rw [Prod.lt_iff]
        right
        exact ⟨le_rfl, Nat.lt_succ_self u.2⟩
      · rcases Prod.le_def.mp huw with ⟨h1, h2⟩
        rcases Prod.le_def.mp hwv with ⟨h3, h4⟩
        by_cases hy : w.2 = u.2
        · left
          exact Prod.ext (by omega) hy
        · right
          exact Prod.ext (by omega) (by omega)
  · rintro ⟨hlt, hcov⟩
    rcases Prod.le_def.mp hlt.le with ⟨h1, h2⟩
    by_cases hx : u.1 < v.1
    · have hmid_lo : u ≤ (u.1 + 1, u.2) := ⟨by omega, le_rfl⟩
      have hmid_hi : (u.1 + 1, u.2) ≤ v := ⟨by omega, h2⟩
      rcases hcov (u.1 + 1, u.2) hmid_lo hmid_hi with heq | heq
      · have hbad : u.1 + 1 = u.1 := congrArg Prod.fst heq
        omega
      · left
        exact heq.symm
    · have hx_eq : u.1 = v.1 := by omega
      have hy : u.2 < v.2 := by
        rcases Prod.lt_iff.mp hlt with ⟨hxa, _⟩ | ⟨_, hya⟩
        · omega
        · exact hya
      have hmid_lo : u ≤ (u.1, u.2 + 1) := ⟨le_rfl, by omega⟩
      have hmid_hi : (u.1, u.2 + 1) ≤ v := ⟨by omega, by omega⟩
      rcases hcov (u.1, u.2 + 1) hmid_lo hmid_hi with heq | heq
      · have hbad : u.2 + 1 = u.2 := congrArg Prod.snd heq
        omega
      · right
        exact heq.symm

/-- Explicit two-element out-neighborhood finset of `(x, y)` in `quadrantDigraph`. -/
def quadrantOutFinset (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(u.1 + 1, u.2), (u.1, u.2 + 1)}

@[simp]
theorem mem_quadrantOutFinset (u v : ℕ × ℕ) :
    v ∈ quadrantOutFinset u ↔ quadrantDigraph.Adj u v := by
  simp [quadrantOutFinset, quadrantDigraph_adj]

theorem quadrantOutNeighborSet_eq (u : ℕ × ℕ) :
    quadrantDigraph.outNeighborSet u = (quadrantOutFinset u : Set (ℕ × ℕ)) := by
  ext v
  simp [quadrantOutFinset, quadrantDigraph_adj]

/-- Every vertex in `quadrantDigraph` has a finite out-neighborhood. -/
theorem quadrantOutFinite (u : ℕ × ℕ) : (quadrantDigraph.outNeighborSet u).Finite := by
  rw [quadrantOutNeighborSet_eq]
  exact Finset.finite_toSet (quadrantOutFinset u)

/-- Every vertex in `quadrantDigraph` has outdegree `2`. -/
@[simp]
theorem quadrantOutDegree_eq_two (u : ℕ × ℕ) :
    (quadrantDigraph.outNeighborSet u).ncard = 2 := by
  rw [quadrantOutNeighborSet_eq, Set.ncard_coe_finset]
  rw [quadrantOutFinset, Finset.card_pair]
  intro h
  have h1 : u.1 + 1 = u.1 := congrArg Prod.fst h
  omega

/-- A vertex `u` in `quadrantDigraph` can fire in configuration `c` iff `2 ≤ c u`. -/
theorem quadrantCanFire_iff (c : ℕ × ℕ → ℕ) (u : ℕ × ℕ) :
    quadrantDigraph.CanUnlabeledFire quadrantOutFinite c u ↔ 2 ≤ c u := by
  rw [quadrantDigraph.canUnlabeledFire_iff, quadrantOutDegree_eq_two]
  omega

/-- Configuration `c` on `quadrantDigraph` is stable iff `c u < 2` at every vertex `u`. -/
theorem quadrantIsStable_iff (c : ℕ × ℕ → ℕ) :
    quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite c ↔ ∀ u : ℕ × ℕ, c u < 2 := by
  rw [quadrantDigraph.isStableUnlabeledConfig_iff]
  refine forall_congr' fun u ↦ ?_
  rw [quadrantCanFire_iff]
  omega

/-- Pointwise formula for firing a vertex `u` once on `quadrantDigraph`. -/
theorem quadrantFire_apply (c : ℕ × ℕ → ℕ) (u w : ℕ × ℕ) :
    quadrantDigraph.unlabeledFire quadrantOutFinite c u w =
      if w = u then c u - 2
      else if w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1) then c w + 1
      else c w := by
  by_cases hwu : w = u
  · subst hwu
    rw [quadrantDigraph.unlabeledFire_apply_self, quadrantOutDegree_eq_two]
    have hnot : ¬ (w = (w.1 + 1, w.2) ∨ w = (w.1, w.2 + 1)) := by
      rintro (h | h)
      · have h1 := congrArg Prod.fst h
        omega
      · have h2 := congrArg Prod.snd h
        omega
    simp [quadrantDigraph_adj, hnot]
  · rw [quadrantDigraph.unlabeledFire_apply_ne quadrantOutFinite c hwu]
    simp only [hwu, ↓reduceIte, quadrantDigraph_adj]
    by_cases hadj : w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1)
    · simp [hadj]
    · simp [hadj]

/-- Row index $v_x + v_y$ of a vertex $v = (v_x, v_y) \in \mathbb{Z}_{\ge 0}^2$. -/
def vertexRow (v : ℕ × ℕ) : ℕ :=
  v.1 + v.2

@[simp]
theorem vertexRow_apply (v : ℕ × ℕ) : vertexRow v = v.1 + v.2 :=
  rfl

/-- Vertex `u = (a, b)` is left of `v = (c, d)` if they lie in the same row and `b - a < d - c`. -/
def IsLeftOf (u v : ℕ × ℕ) : Prop :=
  vertexRow u = vertexRow v ∧ (u.2 : ℤ) - (u.1 : ℤ) < (v.2 : ℤ) - (v.1 : ℤ)

@[simp]
theorem isLeftOf_iff (u v : ℕ × ℕ) :
    IsLeftOf u v ↔
      vertexRow u = vertexRow v ∧ (u.2 : ℤ) - (u.1 : ℤ) < (v.2 : ℤ) - (v.1 : ℤ) :=
  Iff.rfl

/-- On the same row (`a + b = c + d`), `(a, b)` is left of `(c, d)` iff `b < d` (L144). -/
theorem isLeftOf_iff_snd_lt {u v : ℕ × ℕ} (hrow : vertexRow u = vertexRow v) :
    IsLeftOf u v ↔ u.2 < v.2 := by
  rw [isLeftOf_iff, vertexRow_apply, vertexRow_apply] at *
  constructor
  · intro h
    have hlt := h.2
    omega
  · intro hlt
    exact ⟨hrow, by omega⟩

/-- Moving one step up-left on the same row (`(x + 1, y)` vs `(x, y + 1)`) strictly increases
`y - x`, so `(x + 1, y)` is left of `(x, y + 1)`. -/
theorem isLeftOf_step (x y : ℕ) :
    IsLeftOf (x + 1, y) (x, y + 1) := by
  rw [isLeftOf_iff, vertexRow_apply, vertexRow_apply]
  exact ⟨by omega, by omega⟩

/-- Concrete verification of `Example 1` (L146-148): `(2, 0)` and `(1, 1)` lie in row `2`,
`(2, 0)` is left of `(1, 1)` (`0 - 2 < 1 - 1`), and row `2` is below row `1` (`1 < 2`). -/
theorem example_1_left_of_and_row :
    vertexRow (2, 0) = 2 ∧ vertexRow (1, 1) = 2 ∧ IsLeftOf (2, 0) (1, 1) ∧ 1 < 2 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  rw [isLeftOf_iff, vertexRow_apply, vertexRow_apply]
  decide

/-- The root vertex `(0, 0)` of the quadrant lattice graph. -/
def quadrantRoot : ℕ × ℕ :=
  (0, 0)

@[simp]
theorem quadrantRoot_fst : quadrantRoot.1 = 0 :=
  rfl

@[simp]
theorem quadrantRoot_snd : quadrantRoot.2 = 0 :=
  rfl

/-- Initial chip configuration placing $2^n$ chips at `(0, 0)` and `0` elsewhere. -/
def initialConfig (n : ℕ) (v : ℕ × ℕ) : ℕ :=
  if v = quadrantRoot then 2 ^ n else 0

@[simp]
theorem initialConfig_root (n : ℕ) : initialConfig n (0, 0) = 2 ^ n := by
  simp [initialConfig, quadrantRoot]

theorem initialConfig_apply (n : ℕ) (v : ℕ × ℕ) :
    initialConfig n v = if v = (0, 0) then 2 ^ n else 0 :=
  rfl

theorem initialConfig_of_ne_root (n : ℕ) {v : ℕ × ℕ} (hv : v ≠ (0, 0)) :
    initialConfig n v = 0 := by
  simp [initialConfig, quadrantRoot, hv]

end QuadrantSetup

section RowByRowDynamics

private lemma legal_replicate_quadrant {c : ℕ × ℕ → ℕ} {u : ℕ × ℕ} {k : ℕ}
    (hk : 2 * k ≤ c u) :
    quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite c (List.replicate k u) := by
  induction k generalizing c with
  | zero =>
    simp
  | succ k ih =>
    rw [List.replicate_succ, quadrantDigraph.isLegalUnlabeledFiringSeq_cons, quadrantCanFire_iff]
    refine ⟨by omega, ih ?_⟩
    rw [quadrantFire_apply]
    simp only [↓reduceIte]
    omega

private lemma fireSeq_replicate_quadrant {c : ℕ × ℕ → ℕ} {u : ℕ × ℕ} {k : ℕ}
    (hk : 2 * k ≤ c u) (w : ℕ × ℕ) :
    quadrantDigraph.unlabeledFireSeq quadrantOutFinite c (List.replicate k u) w =
      if w = u then c u - 2 * k
      else if w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1) then c w + k
      else c w := by
  induction k generalizing c with
  | zero =>
    by_cases hwu : w = u
    · simp [hwu]
    · by_cases hadj : w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1)
      · simp [hwu, hadj]
      · simp [hwu, hadj]
  | succ k ih =>
    rw [List.replicate_succ, quadrantDigraph.unlabeledFireSeq_cons]
    have hk' : 2 * k ≤ quadrantDigraph.unlabeledFire quadrantOutFinite c u u := by
      rw [quadrantFire_apply]
      simp only [↓reduceIte]
      omega
    rw [ih hk']
    by_cases hwu : w = u
    · subst hwu
      simp only [↓reduceIte, quadrantFire_apply]
      omega
    · simp only [hwu, ↓reduceIte, quadrantFire_apply]
      by_cases hadj : w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1)
      · simp only [hadj, ↓reduceIte]
        omega
      · simp [hadj]

/-- Firing the first `m` vertices `(i - 0, 0), ..., (i - (m - 1), m - 1)` of row `i` maximally. -/
def fireRowAux (c : ℕ × ℕ → ℕ) (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => fireRowAux c i m ++ List.replicate (c (i - m, m) / 2) (i - m, m)

/-- Firing all vertices in row `i` until none can fire (`m = i + 1`). -/
def fireRowList (c : ℕ × ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  fireRowAux c i (i + 1)

private lemma fireRowAux_spec (c : ℕ × ℕ → ℕ) (i m : ℕ) (hm : m ≤ i + 1) :
    quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite c (fireRowAux c i m) ∧
      (∀ w : ℕ × ℕ,
        quadrantDigraph.unlabeledFireSeq quadrantOutFinite c (fireRowAux c i m) w =
          if w.1 + w.2 = i then
            if w.2 < m then c w % 2 else c w
          else if w.1 + w.2 = i + 1 then
            c w +
              (if 1 ≤ w.1 ∧ w.2 < m then c (w.1 - 1, w.2) / 2 else 0) +
              (if 1 ≤ w.2 ∧ w.2 - 1 < m then c (w.1, w.2 - 1) / 2 else 0)
          else c w) ∧
      ∀ w : ℕ × ℕ,
        (fireRowAux c i m).count w =
          if w.1 + w.2 = i ∧ w.2 < m then c w / 2 else 0 := by
  induction m with
  | zero =>
    refine ⟨by simp [fireRowAux], fun w ↦ ?_, fun w ↦ ?_⟩
    · simp only [fireRowAux, quadrantDigraph.unlabeledFireSeq_nil, Nat.not_lt_zero, and_false,
        ↓reduceIte, add_zero]
      split_ifs
      · rfl
      · rfl
      · rfl
    · simp [fireRowAux]
  | succ m ih =>
    obtain ⟨hleg, hval, hcnt⟩ := ih (by omega)
    let c_m := quadrantDigraph.unlabeledFireSeq quadrantOutFinite c (fireRowAux c i m)
    let u : ℕ × ℕ := (i - m, m)
    have hu_row : u.1 + u.2 = i := by
      dsimp [u]
      omega
    have hcm_u : c_m u = c u := by
      have hv := hval u
      dsimp [c_m]
      rw [hv]
      simp [hu_row, u]
    have hk_le : 2 * (c u / 2) ≤ c_m u := by
      rw [hcm_u]
      omega
    refine ⟨?_, fun w ↦ ?_, fun w ↦ ?_⟩
    · rw [fireRowAux, quadrantDigraph.isLegalUnlabeledFiringSeq_append]
      exact ⟨hleg, legal_replicate_quadrant hk_le⟩
    · rw [fireRowAux, quadrantDigraph.unlabeledFireSeq_append]
      rw [fireSeq_replicate_quadrant hk_le w]
      by_cases hrow_i : w.1 + w.2 = i
      · have hnot_ip1 : ¬ (w.1 + w.2 = i + 1) := by omega
        have hnot_adj : ¬ (w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1)) := by
          rintro (rfl | rfl)
          · omega
          · omega
        by_cases hwu : w = u
        · subst hwu
          rw [hcm_u]
          have hm_lt : u.2 < m + 1 := by
            dsimp [u]
            omega
          simp only [↓reduceIte, hu_row, hm_lt]
          omega
        · have hw2_ne : w.2 ≠ m := by
            intro heq
            apply hwu
            ext
            · dsimp [u]
              omega
            · exact heq
          have hiff : (w.2 < m + 1) ↔ (w.2 < m) := by omega
          simp only [hwu, hnot_adj, ↓reduceIte, hrow_i, hiff]
          have hv := hval w
          simpa [c_m, hrow_i] using hv
      · by_cases hrow_ip1 : w.1 + w.2 = i + 1
        · have hwu : w ≠ u := by
            intro heq
            rw [heq] at hrow_ip1
            omega
          have hv := hval w
          have hcm_w : c_m w = c w +
              (if 1 ≤ w.1 ∧ w.2 < m then c (w.1 - 1, w.2) / 2 else 0) +
              (if 1 ≤ w.2 ∧ w.2 - 1 < m then c (w.1, w.2 - 1) / 2 else 0) := by
            simpa [c_m, hrow_i, hrow_ip1] using hv
          simp only [hwu, hrow_ip1, Nat.succ_ne_self, ↓reduceIte]
          by_cases hadj1 : w = (u.1 + 1, u.2)
          · have hadj : w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1) := Or.inl hadj1
            have hw1 : 1 ≤ w.1 := by
              rw [hadj1]
              omega
            have hw2_eq : w.2 = m := by
              rw [hadj1]
            have hpar1 : (w.1 - 1, w.2) = u := by
              rw [hadj1]
              ext
              · simp
              · rfl
            have hw2_nlt : ¬ (w.2 < m) := by omega
            have ht1_new : 1 ≤ w.1 ∧ w.2 < m + 1 := by omega
            have hiff2 : (1 ≤ w.2 ∧ w.2 - 1 < m + 1) ↔ (1 ≤ w.2 ∧ w.2 - 1 < m) := by omega
            rw [hcm_w]
            simp only [hadj, ↓reduceIte, hw2_nlt, ht1_new, and_false, and_self, hpar1, hiff2]
            omega
          · by_cases hadj2 : w = (u.1, u.2 + 1)
            · have hadj : w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1) := Or.inr hadj2
              have hw2_eq : w.2 = m + 1 := by
                rw [hadj2]
              have hpar2 : (w.1, w.2 - 1) = u := by
                rw [hadj2]
                ext
                · rfl
                · simp
              have ht1_old : ¬ (1 ≤ w.1 ∧ w.2 < m) := by omega
              have ht1_new : ¬ (1 ≤ w.1 ∧ w.2 < m + 1) := by omega
              have hw2m1_nlt : ¬ (w.2 - 1 < m) := by omega
              have ht2_new : 1 ≤ w.2 ∧ w.2 - 1 < m + 1 := by omega
              rw [hcm_w]
              simp only [hadj, ↓reduceIte, ht1_old, ht1_new, hw2m1_nlt, ht2_new,
                and_false, and_self, hpar2]
            · have hnot_adj : ¬ (w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1)) := by
                rintro (h1 | h2)
                · exact hadj1 h1
                · exact hadj2 h2
              have hw2_ne_m : ¬ (1 ≤ w.1 ∧ w.2 = m) := by
                rintro ⟨hw1, hw2m⟩
                apply hadj1
                ext
                · dsimp [u]
                  omega
                · exact hw2m
              have hw2m1_ne : ¬ (1 ≤ w.2 ∧ w.2 - 1 = m) := by
                rintro ⟨hw2, hw2m⟩
                apply hadj2
                ext
                · dsimp [u]
                  omega
                · dsimp [u]
                  omega
              have hiff1 : (1 ≤ w.1 ∧ w.2 < m + 1) ↔ (1 ≤ w.1 ∧ w.2 < m) := by omega
              have hiff2 : (1 ≤ w.2 ∧ w.2 - 1 < m + 1) ↔ (1 ≤ w.2 ∧ w.2 - 1 < m) := by omega
              rw [hcm_w]
              simp only [hnot_adj, ↓reduceIte, hiff1, hiff2]
        · have hwu : w ≠ u := by
            intro heq
            rw [heq] at hrow_i
            exact hrow_i hu_row
          have hnot_adj : ¬ (w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1)) := by
            rintro (rfl | rfl)
            · exact hrow_ip1 (by omega)
            · exact hrow_ip1 (by omega)
          have hv := hval w
          simp only [hwu, hnot_adj, hrow_i, hrow_ip1, ↓reduceIte]
          simpa [c_m, hrow_i, hrow_ip1] using hv
    · rw [fireRowAux, List.count_append, hcnt w, List.count_replicate]
      by_cases hwu : u = w
      · subst hwu
        have hm_lt : u.2 < m + 1 := by
          dsimp [u]
          omega
        simp [hu_row, hm_lt, u]
      · have hw_ne : ¬ (w.1 + w.2 = i ∧ w.2 = m) := by
          rintro ⟨hri, hw2⟩
          apply hwu
          ext
          · dsimp [u]
            omega
          · dsimp [u]
            exact hw2.symm
        have hiff : (w.1 + w.2 = i ∧ w.2 < m + 1) ↔ (w.1 + w.2 = i ∧ w.2 < m) := by omega
        have hwu' : (i - m, m) ≠ w := hwu
        simp only [beq_iff_eq, hwu', ↓reduceIte, hiff, add_zero]

theorem fireRowList_legal (c : ℕ × ℕ → ℕ) (i : ℕ) :
    quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite c (fireRowList c i) :=
  (fireRowAux_spec c i (i + 1) le_rfl).1

theorem fireRowList_apply (c : ℕ × ℕ → ℕ) (i : ℕ) (w : ℕ × ℕ) :
    quadrantDigraph.unlabeledFireSeq quadrantOutFinite c (fireRowList c i) w =
      if w.1 + w.2 = i then
        c w % 2
      else if w.1 + w.2 = i + 1 then
        c w +
          (if 1 ≤ w.1 then c (w.1 - 1, w.2) / 2 else 0) +
          (if 1 ≤ w.2 then c (w.1, w.2 - 1) / 2 else 0)
      else c w := by
  have hv := (fireRowAux_spec c i (i + 1) le_rfl).2.1 w
  rw [fireRowList, hv]
  rcases w with ⟨wx, wy⟩
  dsimp
  by_cases hri : wx + wy = i
  · have hw2 : wy < i + 1 := by omega
    simp [hri, hw2]
  · by_cases hrip1 : wx + wy = i + 1
    · have hc1 : (1 ≤ wx ∧ wy < i + 1) ↔ 1 ≤ wx := by omega
      have hc2 : (1 ≤ wy ∧ wy - 1 < i + 1) ↔ 1 ≤ wy := by omega
      simp only [hrip1, Nat.succ_ne_self, hc1, hc2, ↓reduceIte]
    · simp [hri, hrip1]

theorem fireRowList_count (c : ℕ × ℕ → ℕ) (i : ℕ) (w : ℕ × ℕ) :
    (fireRowList c i).count w = if w.1 + w.2 = i then c w / 2 else 0 := by
  have hc := (fireRowAux_spec c i (i + 1) le_rfl).2.2 w
  rw [fireRowList, hc]
  by_cases hri : w.1 + w.2 = i
  · have hw2 : w.2 < i + 1 := by omega
    simp [hri, hw2]
  · simp [hri]

theorem fireRowAux_length (c : ℕ × ℕ → ℕ) (i m : ℕ) :
    (fireRowAux c i m).length =
      ∑ y ∈ Finset.range m, c (i - y, y) / 2 := by
  induction m with
  | zero =>
    simp [fireRowAux]
  | succ m ih =>
    rw [fireRowAux, List.length_append, List.length_replicate, ih, Finset.sum_range_succ]

theorem fireRowList_length (c : ℕ × ℕ → ℕ) (i : ℕ) :
    (fireRowList c i).length = ∑ y ∈ Finset.range (i + 1), c (i - y, y) / 2 :=
  fireRowAux_length c i (i + 1)

/-- Cumulative row-by-row firing sequence after completing rows `0, 1, ..., i - 1`
starting from `initialConfig n`. -/
noncomputable def rowStageSeq (n : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 =>
      let prev := rowStageSeq n i
      let cfg := quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) prev
      prev ++ fireRowList cfg i

/-- Chip configuration on `quadrantDigraph` after rows `< i` have finished firing and before
vertices in row `i` start to fire. -/
noncomputable def cfgAfterRows (n i : ℕ) : ℕ × ℕ → ℕ :=
  quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) (rowStageSeq n i)

@[simp]
theorem cfgAfterRows_zero (n : ℕ) : cfgAfterRows n 0 = initialConfig n := by
  simp [cfgAfterRows, rowStageSeq]

@[simp]
theorem rowStageSeq_zero (n : ℕ) : rowStageSeq n 0 = [] :=
  rfl

theorem rowStageSeq_succ (n i : ℕ) :
    rowStageSeq n (i + 1) = rowStageSeq n i ++ fireRowList (cfgAfterRows n i) i :=
  rfl

theorem rowStageSeq_legal (n i : ℕ) :
    quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite
      (initialConfig n) (rowStageSeq n i) := by
  induction i with
  | zero =>
    simp [rowStageSeq]
  | succ i ih =>
    rw [rowStageSeq_succ, quadrantDigraph.isLegalUnlabeledFiringSeq_append]
    exact ⟨ih, fireRowList_legal (cfgAfterRows n i) i⟩

theorem cfgAfterRows_succ_apply (n i : ℕ) (w : ℕ × ℕ) :
    cfgAfterRows n (i + 1) w =
      if w.1 + w.2 = i then
        cfgAfterRows n i w % 2
      else if w.1 + w.2 = i + 1 then
        cfgAfterRows n i w +
          (if 1 ≤ w.1 then cfgAfterRows n i (w.1 - 1, w.2) / 2 else 0) +
          (if 1 ≤ w.2 then cfgAfterRows n i (w.1, w.2 - 1) / 2 else 0)
      else cfgAfterRows n i w := by
  unfold cfgAfterRows
  rw [rowStageSeq_succ, quadrantDigraph.unlabeledFireSeq_append]
  exact fireRowList_apply (cfgAfterRows n i) i w

theorem cfgAfterRows_eq_zero_of_gt (n i : ℕ) {w : ℕ × ℕ} (hw : i < w.1 + w.2) :
    cfgAfterRows n i w = 0 := by
  induction i with
  | zero =>
    rw [cfgAfterRows_zero, initialConfig_of_ne_root]
    intro h
    rw [h] at hw
    simp at hw
  | succ i ih =>
    rw [cfgAfterRows_succ_apply]
    have hne1 : w.1 + w.2 ≠ i := by omega
    have hne2 : w.1 + w.2 ≠ i + 1 := by omega
    simp only [hne1, hne2, ↓reduceIte]
    exact ih (by omega)

theorem cfgAfterRows_eq_mod_of_lt (n i : ℕ) {w : ℕ × ℕ} (hw : w.1 + w.2 < i) :
    cfgAfterRows n i w = cfgAfterRows n (w.1 + w.2) w % 2 := by
  induction i with
  | zero =>
    omega
  | succ i ih =>
    rw [cfgAfterRows_succ_apply]
    by_cases heq : w.1 + w.2 = i
    · simp [heq]
    · have hne2 : w.1 + w.2 ≠ i + 1 := by omega
      simp only [heq, hne2, ↓reduceIte]
      exact ih (by omega)

theorem rowStageSeq_count (n i : ℕ) (w : ℕ × ℕ) :
    (rowStageSeq n i).count w =
      if w.1 + w.2 < i then cfgAfterRows n (w.1 + w.2) w / 2 else 0 := by
  induction i with
  | zero =>
    simp [rowStageSeq]
  | succ i ih =>
    rw [rowStageSeq_succ, List.count_append, ih, fireRowList_count]
    by_cases hlt : w.1 + w.2 < i
    · have hne : w.1 + w.2 ≠ i := by omega
      have hlt' : w.1 + w.2 < i + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : w.1 + w.2 = i
      · subst heq
        simp
      · have hlt' : ¬ (w.1 + w.2 < i + 1) := by omega
        simp [hlt, hlt', heq]

/-- The intermediate firing configuration $F(x, y)$ (`Section 4.1`, L296-297): the number of
chips at `(x, y)` after all rows `< x + y` have finished firing and before row `x + y` starts to
fire, extended by `0` for `(x, y) ∈ ℤ × ℤ` outside the first quadrant. -/
noncomputable def intermedConfig (n : ℕ) (x y : ℤ) : ℕ :=
  if 0 ≤ x ∧ 0 ≤ y then
    cfgAfterRows n (x.toNat + y.toNat) (x.toNat, y.toNat)
  else
    0

theorem intermedConfig_def (n : ℕ) (x y : ℤ) :
    intermedConfig n x y =
      if 0 ≤ x ∧ 0 ≤ y then
        cfgAfterRows n (x.toNat + y.toNat) (x.toNat, y.toNat)
      else
        0 :=
  rfl

@[simp]
theorem intermedConfig_natCast (n x y : ℕ) :
    intermedConfig n x y = cfgAfterRows n (x + y) (x, y) := by
  simp [intermedConfig]

theorem intermedConfig_of_neg_left (n : ℕ) {x : ℤ} (hx : x < 0) (y : ℤ) :
    intermedConfig n x y = 0 := by
  have h : ¬ (0 ≤ x ∧ 0 ≤ y) := fun h0 ↦ not_le_of_gt hx h0.1
  simp [intermedConfig, h]

theorem intermedConfig_of_neg_right (n : ℕ) (x : ℤ) {y : ℤ} (hy : y < 0) :
    intermedConfig n x y = 0 := by
  have h : ¬ (0 ≤ x ∧ 0 ≤ y) := fun h0 ↦ not_le_of_gt hy h0.2
  simp [intermedConfig, h]

@[simp]
theorem intermedConfig_zero_zero (n : ℕ) : intermedConfig n 0 0 = 2 ^ n := by
  change intermedConfig n (0 : ℕ) (0 : ℕ) = 2 ^ n
  rw [intermedConfig_natCast]
  simp

/-- Exact recurrence for the intermediate firing configuration $F(x, y)$: for every
`(x, y) ∈ ℤ × ℤ` with `1 ≤ x + y`, `F(x, y) = ⌊F(x - 1, y) / 2⌋ + ⌊F(x, y - 1) / 2⌋`. -/
theorem intermedConfig_recurrence (n : ℕ) {x y : ℤ} (hsum : 1 ≤ x + y) :
    intermedConfig n x y =
      intermedConfig n (x - 1) y / 2 + intermedConfig n x (y - 1) / 2 := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      have hab : 1 ≤ a + b := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ, a + b = k + 1 := ⟨a + b - 1, by omega⟩
      rw [intermedConfig_natCast, hk, cfgAfterRows_succ_apply]
      have heq : (a, b).1 + (a, b).2 = k + 1 := hk
      have hzero : cfgAfterRows n k (a, b) = 0 := by
        apply cfgAfterRows_eq_zero_of_gt
        dsimp
        omega
      simp only [heq, Nat.succ_ne_self, ↓reduceIte, hzero, zero_add]
      have ht1 : (if 1 ≤ (a, b).1 then cfgAfterRows n k ((a, b).1 - 1, (a, b).2) / 2 else 0) =
          intermedConfig n ((a : ℤ) - 1) b / 2 := by
        dsimp
        by_cases ha1 : 1 ≤ a
        · have hxa : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by omega
          have hsum_prev : a - 1 + b = k := by omega
          simp only [ha1, ↓reduceIte]
          rw [hxa, intermedConfig_natCast, hsum_prev]
        · have ha0 : a = 0 := by omega
          subst ha0
          have hxneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
          simp only [ha1, ↓reduceIte]
          rw [intermedConfig_of_neg_left n hxneg]
      have ht2 : (if 1 ≤ (a, b).2 then cfgAfterRows n k ((a, b).1, (a, b).2 - 1) / 2 else 0) =
          intermedConfig n a ((b : ℤ) - 1) / 2 := by
        dsimp
        by_cases hb1 : 1 ≤ b
        · have hyb : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
          have hsum_prev : a + (b - 1) = k := by omega
          simp only [hb1, ↓reduceIte]
          rw [hyb, intermedConfig_natCast, hsum_prev]
        · have hb0 : b = 0 := by omega
          subst hb0
          have hyneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
          simp only [hb1, ↓reduceIte]
          rw [intermedConfig_of_neg_right n _ hyneg]
      rw [ht1, ht2]
    · push Not at hy
      have hy1 : y - 1 < 0 := by omega
      rw [intermedConfig_of_neg_right n x hy,
        intermedConfig_of_neg_right n (x - 1) hy,
        intermedConfig_of_neg_right n x hy1]
  · push Not at hx
    have hx1 : x - 1 < 0 := by omega
    rw [intermedConfig_of_neg_left n hx y,
      intermedConfig_of_neg_left n hx1 y,
      intermedConfig_of_neg_left n hx (y - 1)]

/-- Computable step producing row `i + 1` of $F_n$ from row `i` (`L = [F(i,0), ..., F(0,i)]`). -/
def nextIntermedRowList (L : List ℕ) : List ℕ :=
  (List.range (L.length + 1)).map fun y ↦
    (if y < L.length then L.getD y 0 / 2 else 0) +
      (if 1 ≤ y then L.getD (y - 1) 0 / 2 else 0)

theorem nextIntermedRowList_def (L : List ℕ) :
    nextIntermedRowList L =
      (List.range (L.length + 1)).map fun y ↦
        (if y < L.length then L.getD y 0 / 2 else 0) +
          (if 1 ≤ y then L.getD (y - 1) 0 / 2 else 0) :=
  rfl

/-- Computable list `[F(i, 0), F(i - 1, 1), ..., F(0, i)]` of entries in row `i` of $F_n$. -/
def intermedRowList (n : ℕ) : ℕ → List ℕ
  | 0 => [2 ^ n]
  | i + 1 => nextIntermedRowList (intermedRowList n i)

@[simp]
theorem intermedRowList_zero (n : ℕ) : intermedRowList n 0 = [2 ^ n] :=
  rfl

@[simp]
theorem intermedRowList_succ (n i : ℕ) :
    intermedRowList n (i + 1) = nextIntermedRowList (intermedRowList n i) :=
  rfl

@[simp]
theorem intermedRowList_length (n i : ℕ) : (intermedRowList n i).length = i + 1 := by
  induction i with
  | zero =>
    rfl
  | succ i ih =>
    simp [intermedRowList, nextIntermedRowList, ih]

/-- Bridge equating `intermedConfig n ((i : ℤ) - y) y` to the computable list `intermedRowList`. -/
theorem intermedConfig_eq_intermedRowList (n i y : ℕ) :
    intermedConfig n ((i : ℤ) - y) y = (intermedRowList n i).getD y 0 := by
  induction i generalizing y with
  | zero =>
    by_cases hy : y = 0
    · subst hy
      simp [intermedRowList]
    · have hneg : ((0 : ℕ) : ℤ) - y < 0 := by omega
      rw [intermedConfig_of_neg_left n hneg]
      cases y with
      | zero => contradiction
      | succ y' => simp [intermedRowList]
  | succ i ih =>
    have hsum1 : 1 ≤ ((i + 1 : ℕ) : ℤ) - y + y := by omega
    rw [intermedConfig_recurrence n hsum1]
    by_cases hy_le : y ≤ i + 1
    · rw [intermedRowList, nextIntermedRowList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      have hy_lt : y < (intermedRowList n i).length + 1 := by
        rw [intermedRowList_length]
        omega
      rw [List.getElem?_range hy_lt]
      simp only [Option.map_some, Option.getD_some, intermedRowList_length]
      have h1 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y - 1) y / 2 =
          if y < i + 1 then (intermedRowList n i).getD y 0 / 2 else 0 := by
        have harg : (((i + 1 : ℕ) : ℤ) - y - 1) = (i : ℤ) - y := by omega
        rw [harg]
        by_cases hylt : y < i + 1
        · rw [ih y]
          simp [hylt]
        · have hyeq : y = i + 1 := by omega
          subst hyeq
          have hxneg : (i : ℤ) - ((i + 1 : ℕ) : ℤ) < 0 := by omega
          rw [intermedConfig_of_neg_left n hxneg]
          simp
      have h2 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) / 2 =
          if 1 ≤ y then (intermedRowList n i).getD (y - 1) 0 / 2 else 0 := by
        by_cases hy1 : 1 ≤ y
        · have hxarg : (((i + 1 : ℕ) : ℤ) - y) = (i : ℤ) - ((y - 1 : ℕ) : ℤ) := by omega
          have hyarg : ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) := by omega
          rw [hxarg, hyarg, ih (y - 1)]
          simp [hy1]
        · have hy0 : y = 0 := by omega
          subst hy0
          have hyneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
          rw [intermedConfig_of_neg_right n _ hyneg]
          simp
      rw [h1, h2]
    · have hneg1 : (((i + 1 : ℕ) : ℤ) - y - 1) < 0 := by omega
      have hneg2 : (((i + 1 : ℕ) : ℤ) - y) < 0 := by omega
      rw [intermedConfig_of_neg_left n hneg1, intermedConfig_of_neg_left n hneg2]
      have hlen : (intermedRowList n (i + 1)).length ≤ y := by
        rw [intermedRowList_length]
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
      simp

end RowByRowDynamics

end Papers.arxiv_2601_09125
