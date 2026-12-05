module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination
public import PaperLib.Combinatorics.SimpleGraph.PathCover.Neighborhood
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Linarith

/-!
# Definitions for Online Interval Selection on a Simple Chain (`arXiv:2608.10376`)

Core interval objects, left-to-right unit-length simple chains, optimal offline independent set
bounds on `SimpleGraph.pathGraph`, basic greedy / Revoke-to-the-Left algorithms over arrival
permutations, and the deterministic online revoking and advice models.

## Main declarations

- `RealInterval`, `RealInterval.Overlaps`, `RealInterval.IsLeftOverlap`, `unitIntervalAt`:
  bounded real intervals `[startPt, finishPt]` with `startPt < finishPt`, interior overlap,
  left-side overlap (`s_i < f_j < f_i`), and unit-length intervals `[s, s + 1]`.
- `intervalConflictGraph`, `IsSimpleChain`, `canonicalSimpleChain`, `pathGraph_indepNum`:
  interval overlap graph, left-to-right unit-length simple chains realizing
  `SimpleGraph.pathGraph n`, explicit realization `canonicalSimpleChain n` (`i ↦ (3 / 5 : ℝ) * i`),
  and optimal offline independent set size `(pathGraph n).indepNum = (n + 1) / 2` (`⌈n/2⌉`).
- `basicGreedyFinset`, `pathGreedyFinset`, `revToLeftFinset`, `pathRevToLeftFinset`,
  `expectedChainCard`, `expectedRandomOrderCard`, `HasRandomOrderCompRatio`: interval algorithms,
  combinatorial path algorithms over `Equiv.Perm (Fin n)`, and competitive ratio predicates.
- `OnlineRevokingAlg`, `IsUnitSimpleChainList`, `SolvesOptWithAdvice`, `expectedOnlineChainCard`:
  deterministic online revoking algorithm model, simple-chain stream predicate, advice feasibility,
  and random-order expected size for online revoking algorithms.

## Source correspondence

- `arxivmain.tex:62, 84` (`fig:chain`): `RealInterval`, `IsSimpleChain`, `canonicalSimpleChain`.
- `arxivmain.tex:71-73, 100, 432, 462`: `OnlineRevokingAlg`, `IsUnitSimpleChainList`,
  `SolvesOptWithAdvice`.
- `arxivmain.tex:78, 84`: `HasRandomOrderCompRatioAtLeast`, `HasRandomOrderCompRatio`.
- `arxivmain.tex:123, 409`: `pathGraph_indepNum`.
- `arxivmain.tex:115, 157` (`fig:revtol`): `basicGreedyFinset`, `revToLeftFinset`.
-/

public section

namespace Papers.arxiv_2608_10376

open SimpleGraph

/-! ### Real Intervals and Overlap Relations -/

/-- A nondegenerate interval `[startPt, finishPt]` on `ℝ` with `startPt < finishPt`. -/
@[ext]
structure RealInterval where
  /-- Left endpoint `s` of the interval. -/
  startPt : ℝ
  /-- Right endpoint `f` of the interval. -/
  finishPt : ℝ
  /-- Nondegeneracy `s < f`. -/
  lt : startPt < finishPt

/-- Construct the unit-length interval `[s, s + 1]`. -/
def unitIntervalAt (s : ℝ) : RealInterval where
  startPt := s
  finishPt := s + 1
  lt := by linarith

@[simp]
theorem unitIntervalAt_startPt (s : ℝ) : (unitIntervalAt s).startPt = s := (rfl)

@[simp]
theorem unitIntervalAt_finishPt (s : ℝ) : (unitIntervalAt s).finishPt = s + 1 := (rfl)

/-- Two intervals overlap (interior intersection) iff
`I.startPt < J.finishPt ∧ J.startPt < I.finishPt`. -/
def RealInterval.Overlaps (I J : RealInterval) : Prop :=
  I.startPt < J.finishPt ∧ J.startPt < I.finishPt

lemma RealInterval.overlaps_def (I J : RealInterval) :
    I.Overlaps J = (I.startPt < J.finishPt ∧ J.startPt < I.finishPt) := (rfl)

@[simp]
theorem RealInterval.overlaps_iff {I J : RealInterval} :
    I.Overlaps J ↔ I.startPt < J.finishPt ∧ J.startPt < I.finishPt := Iff.rfl

/-- Two intervals overlap iff their open interiors intersect. -/
theorem RealInterval.overlaps_iff_inter_Ioo_nonempty {I J : RealInterval} :
    I.Overlaps J ↔ (Set.Ioo I.startPt I.finishPt ∩ Set.Ioo J.startPt J.finishPt).Nonempty := by
  rw [overlaps_iff, Set.Ioo_inter_Ioo, Set.nonempty_Ioo, max_lt_iff, lt_min_iff, lt_min_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨I.lt, h1⟩, ⟨h2, J.lt⟩⟩, fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩⟩

/-- Interval overlap is symmetric. -/
theorem RealInterval.Overlaps.symm {I J : RealInterval} (h : I.Overlaps J) : J.Overlaps I :=
  ⟨h.2, h.1⟩

/-- Commutativity of interval overlap. -/
theorem RealInterval.overlaps_comm {I J : RealInterval} : I.Overlaps J ↔ J.Overlaps I :=
  ⟨Overlaps.symm, Overlaps.symm⟩

/-- Every nondegenerate interval overlaps itself. -/
theorem RealInterval.overlaps_self (I : RealInterval) : I.Overlaps I :=
  ⟨I.lt, I.lt⟩

/-- `J` overlaps `I` on the left side (`s_I < f_J < f_I`, Section 2 of `arxivmain.tex`). -/
def RealInterval.IsLeftOverlap (J I : RealInterval) : Prop :=
  J.Overlaps I ∧ I.startPt < J.finishPt ∧ J.finishPt < I.finishPt

lemma RealInterval.isLeftOverlap_def (J I : RealInterval) :
    J.IsLeftOverlap I = (J.Overlaps I ∧ I.startPt < J.finishPt ∧ J.finishPt < I.finishPt) :=
  (rfl)

@[simp]
theorem RealInterval.isLeftOverlap_iff {J I : RealInterval} :
    J.IsLeftOverlap I ↔ I.startPt < J.finishPt ∧ J.finishPt < I.finishPt :=
  ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨⟨lt_trans J.lt h2, h1⟩, h1, h2⟩⟩

/-- Left overlap implies interior overlap. -/
theorem RealInterval.IsLeftOverlap.overlaps {J I : RealInterval} (h : J.IsLeftOverlap I) :
    J.Overlaps I := h.1

/-- Conflict graph on `V` induced by interior overlap of intervals `I : V → RealInterval`. -/
def intervalConflictGraph {V : Type*} (I : V → RealInterval) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (I u).Overlaps (I v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma intervalConflictGraph_def {V : Type*} (I : V → RealInterval) :
    intervalConflictGraph I =
      { Adj := fun u v ↦ u ≠ v ∧ (I u).Overlaps (I v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp]
theorem intervalConflictGraph_adj {V : Type*} (I : V → RealInterval) {u v : V} :
    (intervalConflictGraph I).Adj u v ↔ u ≠ v ∧ (I u).Overlaps (I v) := Iff.rfl

/-- An interval representation of `G` assigns to each vertex a nonempty order-connected set of
reals such that distinct vertices are adjacent iff their intervals intersect. -/
def _root_.SimpleGraph.IsIntervalRepr {V : Type*} (G : SimpleGraph V) (F : V → Set ℝ) : Prop :=
  (∀ v, (F v).Nonempty ∧ (F v).OrdConnected) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (F u ∩ F v).Nonempty)

/-- The open intervals `Set.Ioo (I v).startPt (I v).finishPt` form an interval representation of
`intervalConflictGraph I`. -/
theorem intervalConflictGraph_isIntervalRepr {V : Type*} (I : V → RealInterval) :
    (intervalConflictGraph I).IsIntervalRepr (fun v ↦ Set.Ioo (I v).startPt (I v).finishPt) := by
  refine ⟨fun v ↦ ⟨Set.nonempty_Ioo.mpr (I v).lt, Set.ordConnected_Ioo⟩, fun u v hne ↦ ?_⟩
  rw [intervalConflictGraph_adj, RealInterval.overlaps_iff_inter_Ioo_nonempty]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

/-! ### Simple Chains and Path Graph Optimality -/

/-- A left-to-right unit-length simple chain `I_i = [l i, l i + 1]` representing `pathGraph n`:
endpoints increase strictly, adjacent intervals have positive interior overlap, and non-adjacent
intervals are strictly separated (`l i + 1 < l j` for `i + 2 ≤ j`). -/
structure IsSimpleChain {n : ℕ} (l : Fin n → ℝ) : Prop where
  /-- Left endpoints strictly increase left-to-right. -/
  strictMono : StrictMono l
  /-- Adjacent intervals overlap in their interior (`s_{i+1} < f_i`). -/
  adj_overlap : ∀ (i : ℕ) (hi : i + 1 < n),
    l ⟨i + 1, hi⟩ < l ⟨i, Nat.lt_of_succ_lt hi⟩ + 1
  /-- Non-adjacent intervals (`i + 2 ≤ j`) are strictly disjoint (`f_i < s_j`). -/
  nonadj_disjoint : ∀ i j : Fin n, i.val + 2 ≤ j.val → l i + 1 < l j

/-- Standard explicit realization `i ↦ (3 / 5 : ℝ) * i` of a unit-length simple chain. -/
noncomputable def canonicalSimpleChain (n : ℕ) : Fin n → ℝ := fun i ↦ (3 / 5 : ℝ) * i.val

lemma canonicalSimpleChain_apply (n : ℕ) (i : Fin n) :
    canonicalSimpleChain n i = (3 / 5 : ℝ) * i.val := (rfl)

/-- `canonicalSimpleChain n` is a unit-length simple chain for every `n`. -/
theorem isSimpleChain_canonicalSimpleChain (n : ℕ) :
    IsSimpleChain (canonicalSimpleChain n) where
  strictMono i j hij := by
    simp only [canonicalSimpleChain_apply]
    have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hij
    linarith
  adj_overlap i hi := by
    simp only [canonicalSimpleChain_apply, Nat.cast_add, Nat.cast_one]
    linarith
  nonadj_disjoint i j hij := by
    simp only [canonicalSimpleChain_apply]
    have hle : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast hij
    linarith

/-- Optimal offline solution size on a simple chain of `n` intervals:
`(pathGraph n).indepNum = (n + 1) / 2` (`⌈n/2⌉`). -/
theorem pathGraph_indepNum (n : ℕ) : (pathGraph n).indepNum = (n + 1) / 2 :=
  PaperLib.SimpleGraph.indepNum_pathGraph n

/-! ### Basic Greedy and Revoke-to-the-Left Algorithms -/

noncomputable section Algorithms

/-- One step of the basic greedy algorithm on intervals `I : Fin n → RealInterval`. -/
def basicGreedyStep {n : ℕ} (I : Fin n → RealInterval)
    (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  @ite _ (∃ j ∈ S, (I j).Overlaps (I i)) (Classical.propDecidable _) S (insert i S)

lemma basicGreedyStep_def {n : ℕ} (I : Fin n → RealInterval) (S : Finset (Fin n)) (i : Fin n) :
    basicGreedyStep I S i =
      @ite _ (∃ j ∈ S, (I j).Overlaps (I i)) (Classical.propDecidable _) S (insert i S) :=
  (rfl)

/-- Selected finset produced by basic greedy on `I` arriving in order `π : List (Fin n)`. -/
def basicGreedyList {n : ℕ} (I : Fin n → RealInterval) (π : List (Fin n)) : Finset (Fin n) :=
  π.foldl (basicGreedyStep I) ∅

lemma basicGreedyList_def {n : ℕ} (I : Fin n → RealInterval) (π : List (Fin n)) :
    basicGreedyList I π = π.foldl (basicGreedyStep I) ∅ := (rfl)

@[simp]
theorem basicGreedyList_nil {n : ℕ} (I : Fin n → RealInterval) :
    basicGreedyList I [] = ∅ := (rfl)

/-- Selected finset produced by basic greedy on `I` arriving in permutation `σ`. -/
def basicGreedyFinset {n : ℕ} (I : Fin n → RealInterval)
    (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  basicGreedyList I (List.ofFn σ)

lemma basicGreedyFinset_def {n : ℕ} (I : Fin n → RealInterval) (σ : Equiv.Perm (Fin n)) :
    basicGreedyFinset I σ = basicGreedyList I (List.ofFn σ) := (rfl)

/-- Combinatorial basic greedy step on `pathGraph n`. -/
def pathGreedyStep (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if ∃ j ∈ S, j = i ∨ j.val + 1 = i.val ∨ i.val + 1 = j.val then S else insert i S

lemma pathGreedyStep_def (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    pathGreedyStep n S i =
      (if ∃ j ∈ S, j = i ∨ j.val + 1 = i.val ∨ i.val + 1 = j.val then S else insert i S) :=
  (rfl)

/-- Combinatorial basic greedy selection on `pathGraph n` for arrival list `π`. -/
def pathGreedyList (n : ℕ) (π : List (Fin n)) : Finset (Fin n) :=
  π.foldl (pathGreedyStep n) ∅

lemma pathGreedyList_def (n : ℕ) (π : List (Fin n)) :
    pathGreedyList n π = π.foldl (pathGreedyStep n) ∅ := (rfl)

@[simp]
theorem pathGreedyList_nil (n : ℕ) : pathGreedyList n [] = ∅ := (rfl)

/-- Combinatorial basic greedy selection on `pathGraph n` for arrival permutation `σ`. -/
def pathGreedyFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  pathGreedyList n (List.ofFn σ)

lemma pathGreedyFinset_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    pathGreedyFinset σ = pathGreedyList n (List.ofFn σ) := (rfl)

/-- One step of Revoke-to-the-Left (`RevtoL`, `arxivmain.tex:157`) on intervals `I`. -/
def revToLeftStep {n : ℕ} (I : Fin n → RealInterval)
    (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  @ite _ (∃ j ∈ S, (I j).IsLeftOverlap (I i)) (Classical.propDecidable _) S
    (insert i (@Finset.filter _ (fun j ↦ ¬ (I j).Overlaps (I i))
      (fun _ ↦ Classical.propDecidable _) S))

lemma revToLeftStep_def {n : ℕ} (I : Fin n → RealInterval) (S : Finset (Fin n)) (i : Fin n) :
    revToLeftStep I S i =
      @ite _ (∃ j ∈ S, (I j).IsLeftOverlap (I i)) (Classical.propDecidable _) S
        (insert i (@Finset.filter _ (fun j ↦ ¬ (I j).Overlaps (I i))
          (fun _ ↦ Classical.propDecidable _) S)) := (rfl)

/-- Selected finset produced by `RevtoL` on `I` arriving in order `π : List (Fin n)`. -/
def revToLeftList {n : ℕ} (I : Fin n → RealInterval) (π : List (Fin n)) : Finset (Fin n) :=
  π.foldl (revToLeftStep I) ∅

lemma revToLeftList_def {n : ℕ} (I : Fin n → RealInterval) (π : List (Fin n)) :
    revToLeftList I π = π.foldl (revToLeftStep I) ∅ := (rfl)

@[simp]
theorem revToLeftList_nil {n : ℕ} (I : Fin n → RealInterval) :
    revToLeftList I [] = ∅ := (rfl)

/-- Selected finset produced by `RevtoL` on `I` arriving in permutation `σ`. -/
def revToLeftFinset {n : ℕ} (I : Fin n → RealInterval)
    (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  revToLeftList I (List.ofFn σ)

lemma revToLeftFinset_def {n : ℕ} (I : Fin n → RealInterval) (σ : Equiv.Perm (Fin n)) :
    revToLeftFinset I σ = revToLeftList I (List.ofFn σ) := (rfl)

/-- Combinatorial `RevtoL` step on a simple chain (`pathGraph n`): reject `i` if `i - 1 ∈ S`,
otherwise accept `i` and revoke `i + 1` (and `i` itself if previously present). -/
def pathRevToLeftStep (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if ∃ j ∈ S, j.val + 1 = i.val then S
  else insert i (S.filter fun j ↦ j ≠ i ∧ i.val + 1 ≠ j.val)

lemma pathRevToLeftStep_def (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    pathRevToLeftStep n S i =
      (if ∃ j ∈ S, j.val + 1 = i.val then S
       else insert i (S.filter fun j ↦ j ≠ i ∧ i.val + 1 ≠ j.val)) := (rfl)

/-- Combinatorial `RevtoL` selection on `pathGraph n` for arrival list `π`. -/
def pathRevToLeftList (n : ℕ) (π : List (Fin n)) : Finset (Fin n) :=
  π.foldl (pathRevToLeftStep n) ∅

lemma pathRevToLeftList_def (n : ℕ) (π : List (Fin n)) :
    pathRevToLeftList n π = π.foldl (pathRevToLeftStep n) ∅ := (rfl)

@[simp]
theorem pathRevToLeftList_nil (n : ℕ) : pathRevToLeftList n [] = ∅ := (rfl)

/-- Combinatorial `RevtoL` selection on `pathGraph n` for arrival permutation `σ`. -/
def pathRevToLeftFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  pathRevToLeftList n (List.ofFn σ)

lemma pathRevToLeftFinset_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    pathRevToLeftFinset σ = pathRevToLeftList n (List.ofFn σ) := (rfl)

/-! ### Random-Order Competitive Ratio and Online Revoking / Advice Models -/

/-- Random-order expected size of `alg` on an arbitrary unit simple chain `l : Fin n → ℝ`. -/
def expectedChainCard
    (alg : ∀ {n : ℕ}, (Fin n → RealInterval) → Equiv.Perm (Fin n) → Finset (Fin n))
    {n : ℕ} (l : Fin n → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n),
      (alg (fun i ↦ unitIntervalAt (l i)) σ).card : ℝ) /
    (Nat.factorial n : ℝ)

lemma expectedChainCard_def
    (alg : ∀ {n : ℕ}, (Fin n → RealInterval) → Equiv.Perm (Fin n) → Finset (Fin n))
    {n : ℕ} (l : Fin n → ℝ) :
    expectedChainCard alg l =
      (∑ σ : Equiv.Perm (Fin n),
          (alg (fun i ↦ unitIntervalAt (l i)) σ).card : ℝ) /
        (Nat.factorial n : ℝ) := (rfl)

/-- Random-order expected size of `alg` on simple chains of length `n` (as uniform average over
`Equiv.Perm (Fin n)`). -/
def expectedRandomOrderCard
    (alg : ∀ {n : ℕ}, (Fin n → RealInterval) → Equiv.Perm (Fin n) → Finset (Fin n))
    (n : ℕ) : ℝ :=
  expectedChainCard alg (canonicalSimpleChain n)

lemma expectedRandomOrderCard_def
    (alg : ∀ {n : ℕ}, (Fin n → RealInterval) → Equiv.Perm (Fin n) → Finset (Fin n))
    (n : ℕ) :
    expectedRandomOrderCard alg n =
      (∑ σ : Equiv.Perm (Fin n),
          (alg (fun i ↦ unitIntervalAt (canonicalSimpleChain n i)) σ).card : ℝ) /
        (Nat.factorial n : ℝ) := (rfl)

/-- Competitive ratio at least `ρ` in the random-order model on simple chains (`arxivmain.tex:78,
84`): `∃ b : ℝ, ∀ n : ℕ, expectedAlg n ≥ ρ * OPT(n) - b`. -/
def HasRandomOrderCompRatioAtLeast (expectedAlg : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ b : ℝ, ∀ n : ℕ, expectedAlg n ≥ ρ * ((pathGraph n).indepNum : ℝ) - b

lemma hasRandomOrderCompRatioAtLeast_def (expectedAlg : ℕ → ℝ) (ρ : ℝ) :
    HasRandomOrderCompRatioAtLeast expectedAlg ρ =
      (∃ b : ℝ, ∀ n : ℕ, expectedAlg n ≥ ρ * ((pathGraph n).indepNum : ℝ) - b) := (rfl)

/-- Exact random-order competitive ratio `ρ`: the largest ratio achieved
(`HasRandomOrderCompRatioAtLeast` holds at `ρ`, and fails for every `ρ' > ρ`). -/
def HasRandomOrderCompRatio (expectedAlg : ℕ → ℝ) (ρ : ℝ) : Prop :=
  HasRandomOrderCompRatioAtLeast expectedAlg ρ ∧
    ∀ ρ' : ℝ, ρ < ρ' → ¬ HasRandomOrderCompRatioAtLeast expectedAlg ρ'

lemma hasRandomOrderCompRatio_def (expectedAlg : ℕ → ℝ) (ρ : ℝ) :
    HasRandomOrderCompRatio expectedAlg ρ =
      (HasRandomOrderCompRatioAtLeast expectedAlg ρ ∧
        ∀ ρ' : ℝ, ρ < ρ' → ¬ HasRandomOrderCompRatioAtLeast expectedAlg ρ') := (rfl)

/-- A deterministic online algorithm with revocable acceptances (`arxivmain.tex:71-73, 432`).
Given any prefix `xs : List RealInterval`, `select xs` returns the currently held indices in
`Fin xs.length`, which must be mutually non-overlapping (`IsIndepSet`) and cannot re-admit any
past index not currently held when a new interval arrives. -/
structure OnlineRevokingAlg where
  /-- Currently selected subset of indices after observing prefix `xs`. -/
  select : (xs : List RealInterval) → Finset (Fin xs.length)
  /-- Selected intervals at every time step are mutually non-overlapping. -/
  valid : ∀ xs : List RealInterval,
    (intervalConflictGraph fun i : Fin xs.length ↦ xs[i]).IsIndepSet
      (select xs : Set (Fin xs.length))
  /-- Online revoking causality: any past index held after `xs ++ [x]` was held after `xs`. -/
  causal : ∀ (xs : List RealInterval) (x : RealInterval) (j : Fin xs.length),
    j.castLE (by simp) ∈ select (xs ++ [x]) → j ∈ select xs

/-- A list `xs` of real intervals forms a unit-length simple chain (`arxivmain.tex:62, 84`) if it
is a permutation of `unitIntervalAt ∘ l` for some `IsSimpleChain l`. -/
def IsUnitSimpleChainList (xs : List RealInterval) : Prop :=
  ∃ (l : Fin xs.length → ℝ) (σ : Equiv.Perm (Fin xs.length)),
    IsSimpleChain l ∧ ∀ t : Fin xs.length, xs[t] = unitIntervalAt (l (σ t))

lemma isUnitSimpleChainList_def (xs : List RealInterval) :
    IsUnitSimpleChainList xs =
      (∃ (l : Fin xs.length → ℝ) (σ : Equiv.Perm (Fin xs.length)),
        IsSimpleChain l ∧ ∀ t : Fin xs.length, xs[t] = unitIntervalAt (l (σ t))) := (rfl)

/-- An advice-equipped online algorithm family `𝒜 : (Fin b → Bool) → OnlineRevokingAlg` solves
`n`-interval simple chains optimally (`arxivmain.tex:100, 462`) if for every unit-length simple
chain stream of length `n`, some `b`-bit advice string achieves `OPT = (pathGraph n).indepNum`. -/
def SolvesOptWithAdvice (n b : ℕ) (𝒜 : (Fin b → Bool) → OnlineRevokingAlg) : Prop :=
  ∀ xs : List RealInterval, xs.length = n → IsUnitSimpleChainList xs →
    ∃ w : Fin b → Bool, ((𝒜 w).select xs).card = (pathGraph n).indepNum

lemma solvesOptWithAdvice_def (n b : ℕ) (𝒜 : (Fin b → Bool) → OnlineRevokingAlg) :
    SolvesOptWithAdvice n b 𝒜 =
      (∀ xs : List RealInterval, xs.length = n → IsUnitSimpleChainList xs →
        ∃ w : Fin b → Bool, ((𝒜 w).select xs).card = (pathGraph n).indepNum) := (rfl)

/-- Random-order expected size of an online revoking algorithm `A` on unit simple chain `l`. -/
def expectedOnlineChainCard (A : OnlineRevokingAlg) {n : ℕ} (l : Fin n → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n),
      (A.select (List.ofFn fun t : Fin n ↦ unitIntervalAt (l (σ t)))).card : ℝ) /
    (Nat.factorial n : ℝ)

lemma expectedOnlineChainCard_def (A : OnlineRevokingAlg) {n : ℕ} (l : Fin n → ℝ) :
    expectedOnlineChainCard A l =
      (∑ σ : Equiv.Perm (Fin n),
          (A.select (List.ofFn fun t : Fin n ↦ unitIntervalAt (l (σ t)))).card : ℝ) /
        (Nat.factorial n : ℝ) := (rfl)

end Algorithms

end Papers.arxiv_2608_10376
