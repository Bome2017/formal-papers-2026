module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Ruhul Azgor, Diptarka Chakraborty, Le
   Van Cuong, Debarati Das, Tien Long Nguyen, "Hardness of Approximation of Rank Aggregation on
   Ulam Metric", arXiv:2608.29180, https://arxiv.org/abs/2608.29180. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Permutation.UlamMetric
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.PolyTime.CSP.Vars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Encoded Rank Aggregation, and Håstad's MAX-E3-LIN-2 Bridge

This module formalizes Section 2 (`sec:preliminaries`) of `arXiv:2608.29180` under standard Lean
axioms, together with concrete multi-tape Turing-machine encodings and polynomial-time evaluation
certificates for longest common subsequence, Ulam distance, Ulam median cost, and Ulam center
radius.

## Main definitions

* `Papers.arxiv_2608_29180.encRanking`, `Papers.arxiv_2608_29180.encUlamInstance`: concrete
  framed binary encodings of rankings `List ℕ` and rank-aggregation instances `List (List ℕ)`.
* `Papers.arxiv_2608_29180.IsRankingInstance`, `Papers.arxiv_2608_29180.IsRankingOf`:
  well-formedness predicates for nonempty finite families of permutations over a common alphabet
  in `ℕ` and candidate output rankings.
* `Papers.arxiv_2608_29180.listUlamDist`, `Papers.arxiv_2608_29180.listMedianCost`,
  `Papers.arxiv_2608_29180.listOptMedian`, `Papers.arxiv_2608_29180.listCenterRadius`,
  `Papers.arxiv_2608_29180.listOptCenter`: Ulam distance, median objective, and center objective
  on concrete `List ℕ` rankings, bridged exact-for-exact to `PaperLib.Ranking`.
* `Papers.arxiv_2608_29180.IsThreeLinSystem`,
  `Papers.arxiv_2608_29180.IsDistinctThreeLinSystem`, `Papers.arxiv_2608_29180.parity3`,
  `Papers.arxiv_2608_29180.valLin`, `Papers.arxiv_2608_29180.optLin`: MAX-E3-LIN-2 equation
  systems, 3-bit XOR parity, satisfied-equation count, and optimum value over `CSP Bool ℕ`.

## Main results

* `Papers.arxiv_2608_29180.lem_two_permutation_score`,
  `Papers.arxiv_2608_29180.lem_two_permutation_score_isGreatest`: Lemma 2.1
  (`lem:two-permutation-score`), `max_{τ ∈ P(Σ)} (LCS(τ, π) + LCS(τ, σ)) = |Σ| + LCS(π, σ)`.
* `Papers.arxiv_2608_29180.computableInPolyTime_lcsLength`,
  `Papers.arxiv_2608_29180.computableInPolyTime_listUlamDist`,
  `Papers.arxiv_2608_29180.computableInPolyTime_listMedianCost`,
  `Papers.arxiv_2608_29180.computableInPolyTime_listCenterRadius`: polynomial-time multi-tape
  Turing-machine certificates for LCS length and the Ulam median/center objectives.
* `Papers.arxiv_2608_29180.GapExactThreeLin_nonempty_npHard`,
  `Papers.arxiv_2608_29180.thm_hastad_lin`: Theorem 2.2 (`thm:hastad_lin`), Håstad's
  `(1 - δ) q` vs. `(1/2 + δ) q` inapproximability of MAX-E3-LIN-2 proved from
  `Cslib.Complexity.GapExactThreeLin_npHard` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_29180

open PaperLib Cslib.Algorithms.Lean.EditDistance Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Section 2.1: Two-permutation LCS score (Lemma 2.1) -/

/-- **Lemma 2.1** (`lem:two-permutation-score`, `inapproximability.tex:179–184`): for any finite
alphabet `S` and any two rankings `π, σ : Ranking S`,
`max_{τ ∈ P(S)} (LCS(τ, π) + LCS(τ, σ)) = |S| + LCS(π, σ)`. -/
theorem lem_two_permutation_score {α : Type*} [DecidableEq α] {S : Finset α}
    (π σ : Ranking S) :
    Ranking.twoRankingScore π σ = S.card + lcsLength π.toList σ.toList :=
  Ranking.twoRankingScore_eq_card_add_lcsLength π σ

/-- Greatest-element form of **Lemma 2.1** (`lem:two-permutation-score`,
`inapproximability.tex:179–184`). -/
theorem lem_two_permutation_score_isGreatest {α : Type*} [DecidableEq α] {S : Finset α}
    (π σ : Ranking S) :
    IsGreatest
      {k : ℕ | ∃ τ : Ranking S,
        lcsLength τ.toList π.toList + lcsLength τ.toList σ.toList = k}
      (S.card + lcsLength π.toList σ.toList) :=
  Ranking.isGreatest_lcsLength_add_lcsLength π σ

/-! ### Concrete Turing-machine encodings and bridge to `PaperLib.Ranking` -/

/-- Binary framed list encoding of a ranking over natural-number symbol identifiers: each symbol
`x : ℕ` is encoded in least-significant-bit-first binary (`encNat`) and framed in `encList`. -/
abbrev encRanking : List ℕ ↪ List Bool := encList encNat

/-- Binary framed list encoding of an Ulam rank-aggregation instance `Π = [π₁, …, πₘ]`, encoded as
`encList encRanking`. -/
abbrev encUlamInstance : List (List ℕ) ↪ List Bool := encList encRanking

/-- An encoded list of symbol lists `insts` represents a nonempty Ulam rank-aggregation instance
over a common finite alphabet `Σ ⊆ ℕ` when `insts` is nonempty and every member is a duplicate-free
permutation of the first member. -/
@[expose] def IsRankingInstance (insts : List (List ℕ)) : Prop :=
  insts ≠ [] ∧ ∀ π ∈ insts, π.Nodup ∧ π.Perm (insts.headD [])

/-- A list `ρ : List ℕ` is a valid candidate ranking for `insts` when it is a duplicate-free
permutation of `insts.headD []` (the common alphabet of `insts`). -/
@[expose] def IsRankingOf (insts : List (List ℕ)) (ρ : List ℕ) : Prop :=
  ρ.Nodup ∧ ρ.Perm (insts.headD [])

/-- Number of input permutations `m` in an encoded rank-aggregation instance. -/
@[expose] def numRankings (insts : List (List ℕ)) : ℕ := insts.length

/-- Size `n = |Σ|` of the underlying alphabet of an encoded rank-aggregation instance. -/
@[expose] def alphabetSize (insts : List (List ℕ)) : ℕ := (insts.headD []).length

/-- Underlying finite alphabet `Σ ⊆ ℕ` of an encoded rank-aggregation instance. -/
@[expose] def instanceAlphabet (insts : List (List ℕ)) : Finset ℕ :=
  (insts.headD []).toFinset

/-- Ulam distance `|π| - LCS(ρ, π)` on raw symbol lists `ρ, π : List ℕ`. On permutations of a
common finite set `S`, this equals `Ranking.ulamDist`. -/
@[expose] def listUlamDist (ρ π : List ℕ) : ℕ :=
  π.length - lcsLength ρ π

/-- Ulam median objective `cost_Π(ρ) = ∑_{π ∈ Π} d_U(ρ, π)` on concrete lists. -/
@[expose] def listMedianCost (insts : List (List ℕ)) (ρ : List ℕ) : ℕ :=
  (insts.map (listUlamDist ρ)).sum

/-- Ulam center objective `rad_Π(ρ) = max_{π ∈ Π} d_U(ρ, π)` on concrete lists. -/
@[expose] def listCenterRadius (insts : List (List ℕ)) (ρ : List ℕ) : ℕ :=
  (insts.map (listUlamDist ρ)).foldr max 0

/-- Optimal Ulam median cost `OPT_med(Π)` over all valid rankings `ρ` of `insts`. -/
noncomputable def listOptMedian (insts : List (List ℕ)) : ℕ :=
  sInf {c : ℕ | ∃ ρ : List ℕ, IsRankingOf insts ρ ∧ listMedianCost insts ρ = c}

/-- Optimal Ulam center radius `OPT_ctr(Π)` over all valid rankings `ρ` of `insts`. -/
noncomputable def listOptCenter (insts : List (List ℕ)) : ℕ :=
  sInf {c : ℕ | ∃ ρ : List ℕ, IsRankingOf insts ρ ∧ listCenterRadius insts ρ = c}

/-- Every encoded ranking instance has a valid candidate ranking (namely `insts.headD []`). -/
theorem exists_isRankingOf {insts : List (List ℕ)} (h : IsRankingInstance insts) :
    ∃ ρ : List ℕ, IsRankingOf insts ρ := by
  rcases insts with _ | ⟨π₀, rest⟩
  · exact False.elim (h.1 rfl)
  · exact ⟨π₀, (h.2 π₀ List.mem_cons_self).1, List.Perm.refl _⟩

/-- `listOptMedian insts` lower-bounds `listMedianCost insts ρ` for every valid candidate `ρ`. -/
theorem listOptMedian_le {insts : List (List ℕ)} {ρ : List ℕ} (hρ : IsRankingOf insts ρ) :
    listOptMedian insts ≤ listMedianCost insts ρ :=
  Nat.sInf_le ⟨ρ, hρ, rfl⟩

/-- `listOptMedian insts` is attained by some valid candidate ranking whenever `IsRankingInstance`
holds. -/
theorem exists_eq_listOptMedian {insts : List (List ℕ)} (h : IsRankingInstance insts) :
    ∃ ρ : List ℕ, IsRankingOf insts ρ ∧ listMedianCost insts ρ = listOptMedian insts := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_isRankingOf h
  exact Nat.sInf_mem (s := {c : ℕ | ∃ ρ, IsRankingOf insts ρ ∧ listMedianCost insts ρ = c})
    ⟨listMedianCost insts ρ₀, ρ₀, hρ₀, rfl⟩

/-- `listOptCenter insts` lower-bounds `listCenterRadius insts ρ` for every valid candidate `ρ`. -/
theorem listOptCenter_le {insts : List (List ℕ)} {ρ : List ℕ} (hρ : IsRankingOf insts ρ) :
    listOptCenter insts ≤ listCenterRadius insts ρ :=
  Nat.sInf_le ⟨ρ, hρ, rfl⟩

/-- `listOptCenter insts` is attained by some valid candidate ranking whenever `IsRankingInstance`
holds. -/
theorem exists_eq_listOptCenter {insts : List (List ℕ)} (h : IsRankingInstance insts) :
    ∃ ρ : List ℕ, IsRankingOf insts ρ ∧ listCenterRadius insts ρ = listOptCenter insts := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_isRankingOf h
  exact Nat.sInf_mem (s := {c : ℕ | ∃ ρ, IsRankingOf insts ρ ∧ listCenterRadius insts ρ = c})
    ⟨listCenterRadius insts ρ₀, ρ₀, hρ₀, rfl⟩

/-- Convert a valid candidate `ρ` of `insts` (`IsRankingInstance insts`) to `Ranking` of
`instanceAlphabet insts`. -/
def rankingOfIsRankingOf {insts : List (List ℕ)} (hinst : IsRankingInstance insts)
    {ρ : List ℕ} (hρ : IsRankingOf insts ρ) : Ranking (instanceAlphabet insts) where
  toList := ρ
  nodup := hρ.1
  mem_iff x := by
    rcases insts with _ | ⟨π₀, rest⟩
    · exact False.elim (hinst.1 rfl)
    · simp only [instanceAlphabet, List.headD_cons, List.mem_toFinset]
      exact hρ.2.mem_iff

/-- Convert every permutation in `insts` (`IsRankingInstance insts`) into a `Ranking` of
`instanceAlphabet insts`. -/
def toRankingList {insts : List (List ℕ)} (hinst : IsRankingInstance insts) :
    List (Ranking (instanceAlphabet insts)) :=
  insts.attach.map fun ⟨π, hπ⟩ => rankingOfIsRankingOf hinst (hinst.2 π hπ)

@[simp]
theorem length_toRankingList {insts : List (List ℕ)} (hinst : IsRankingInstance insts) :
    (toRankingList hinst).length = insts.length := by
  simp [toRankingList]

theorem toRankingList_ne_nil {insts : List (List ℕ)} (hinst : IsRankingInstance insts) :
    toRankingList hinst ≠ [] := by
  intro hnil
  have := congrArg List.length hnil
  rw [length_toRankingList] at this
  exact hinst.1 (List.length_eq_zero_iff.mp this)

@[simp]
theorem map_toList_toRankingList {insts : List (List ℕ)} (hinst : IsRankingInstance insts) :
    (toRankingList hinst).map Ranking.toList = insts := by
  simp [toRankingList, rankingOfIsRankingOf]

/-- Exact agreement between `listUlamDist` and `Ranking.ulamDist`. -/
@[simp]
theorem listUlamDist_toList {S : Finset ℕ} (ρ π : Ranking S) :
    listUlamDist ρ.toList π.toList = Ranking.ulamDist ρ π := by
  have hadd := Ranking.ulamDist_add_lcsLength ρ π
  have hlen := π.length_toList
  unfold listUlamDist
  omega

/-- Exact agreement between `listMedianCost` and `Ranking.medianCost`. -/
@[simp]
theorem listMedianCost_map_toList {S : Finset ℕ} (insts : List (Ranking S)) (ρ : Ranking S) :
    listMedianCost (insts.map Ranking.toList) ρ.toList = Ranking.medianCost insts ρ := by
  induction insts with
  | nil => simp [listMedianCost]
  | cons π ps ih => simp [listMedianCost, ← ih]

/-- Exact agreement between `listCenterRadius` and `Ranking.centerRadius`. -/
@[simp]
theorem listCenterRadius_map_toList {S : Finset ℕ} (insts : List (Ranking S)) (ρ : Ranking S) :
    listCenterRadius (insts.map Ranking.toList) ρ.toList = Ranking.centerRadius insts ρ := by
  induction insts with
  | nil => simp [listCenterRadius]
  | cons π ps ih => simp [listCenterRadius, ← ih]

/-- For any valid ranking instance, `(instanceAlphabet insts).card = alphabetSize insts`. -/
theorem card_instanceAlphabet_eq_alphabetSize {insts : List (List ℕ)}
    (hinst : IsRankingInstance insts) :
    (instanceAlphabet insts).card = alphabetSize insts := by
  rcases insts with _ | ⟨π₀, rest⟩
  · exact False.elim (hinst.1 rfl)
  · simp [instanceAlphabet, alphabetSize, List.card_toFinset,
      List.dedup_eq_self.mpr (hinst.2 π₀ List.mem_cons_self).1]

/-- Mapping a nonempty list of `Ranking S` to `List (List ℕ)` yields a valid `IsRankingInstance`. -/
theorem isRankingInstance_map_toList {S : Finset ℕ} {insts : List (Ranking S)}
    (hne : insts ≠ []) : IsRankingInstance (insts.map Ranking.toList) := by
  rcases insts with _ | ⟨π₀, rest⟩
  · exact False.elim (hne rfl)
  · refine ⟨List.cons_ne_nil _ _, ?_⟩
    intro l hl
    obtain ⟨π, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨π.nodup, Ranking.perm_toList π π₀⟩

/-- Characterization of `IsRankingOf` on `insts.map Ranking.toList` (`insts ≠ []`). -/
theorem isRankingOf_map_toList_iff {S : Finset ℕ} {insts : List (Ranking S)}
    (hne : insts ≠ []) (ρ : List ℕ) :
    IsRankingOf (insts.map Ranking.toList) ρ ↔ ∃ r : Ranking S, r.toList = ρ := by
  rcases insts with _ | ⟨π₀, rest⟩
  · exact False.elim (hne rfl)
  · constructor
    · rintro ⟨hnodup, hperm⟩
      refine ⟨⟨ρ, hnodup, fun x => ?_⟩, rfl⟩
      rw [← π₀.mem_iff x]
      exact hperm.mem_iff
    · rintro ⟨r, rfl⟩
      exact ⟨r.nodup, Ranking.perm_toList r π₀⟩

/-- Alphabet size of `insts.map Ranking.toList` (`insts ≠ []`) equals `S.card`. -/
theorem alphabetSize_map_toList {S : Finset ℕ} {insts : List (Ranking S)} (hne : insts ≠ []) :
    alphabetSize (insts.map Ranking.toList) = S.card := by
  rcases insts with _ | ⟨π₀, rest⟩
  · exact False.elim (hne rfl)
  · simp [alphabetSize]

/-- Exact bridge: `listOptMedian (insts.map Ranking.toList) = Ranking.optMedian insts` for any
nonempty `insts : List (Ranking S)`. -/
theorem listOptMedian_map_toList {S : Finset ℕ} {insts : List (Ranking S)} (hne : insts ≠ []) :
    listOptMedian (insts.map Ranking.toList) = Ranking.optMedian insts := by
  have hinst := isRankingInstance_map_toList hne
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := Ranking.exists_eq_optMedian insts
    have hρ : IsRankingOf (insts.map Ranking.toList) r.toList :=
      (isRankingOf_map_toList_iff hne r.toList).mpr ⟨r, rfl⟩
    exact (listOptMedian_le hρ).trans (by rw [listMedianCost_map_toList, hr])
  · obtain ⟨ρ, hρ, hcost⟩ := exists_eq_listOptMedian hinst
    obtain ⟨r, rfl⟩ := (isRankingOf_map_toList_iff hne ρ).mp hρ
    rw [← hcost, listMedianCost_map_toList]
    exact Ranking.optMedian_le insts r

/-- Exact bridge: `listOptCenter (insts.map Ranking.toList) = Ranking.optCenter insts` for any
nonempty `insts : List (Ranking S)`. -/
theorem listOptCenter_map_toList {S : Finset ℕ} {insts : List (Ranking S)} (hne : insts ≠ []) :
    listOptCenter (insts.map Ranking.toList) = Ranking.optCenter insts := by
  have hinst := isRankingInstance_map_toList hne
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := Ranking.exists_eq_optCenter insts
    have hρ : IsRankingOf (insts.map Ranking.toList) r.toList :=
      (isRankingOf_map_toList_iff hne r.toList).mpr ⟨r, rfl⟩
    exact (listOptCenter_le hρ).trans (by rw [listCenterRadius_map_toList, hr])
  · obtain ⟨ρ, hρ, hcost⟩ := exists_eq_listOptCenter hinst
    obtain ⟨r, rfl⟩ := (isRankingOf_map_toList_iff hne ρ).mp hρ
    rw [← hcost, listCenterRadius_map_toList]
    exact Ranking.optCenter_le insts r

/-! ### Polynomial-time Turing-machine certificates for LCS, Ulam median, and Ulam center -/

private def lcsInnerStep (a : ℕ) (s : List ℕ) (bud : ℕ × (ℕ × ℕ)) : List ℕ :=
  (if decide (a = bud.1) then bud.2.2 + 1 else max bud.2.1 (s.headD 0)) :: s

private def lcsStepRowFast (a : ℕ) (y : List ℕ) (r : List ℕ) : List ℕ :=
  (y.zip (r.zip r.tail)).reverse.foldl (lcsInnerStep a) [r.reverse.headD 0]

private def lcsRowFast (x y : List ℕ) : List ℕ :=
  x.reverse.foldl (fun r a => lcsStepRowFast a y r) (List.replicate (y.length + 1) 0)

private lemma lcsTable_nilRow_eq (y : List ℕ) :
    lcsTable.nilRow y = List.replicate (y.length + 1) 0 := by
  induction y with
  | nil => rfl
  | cons b ys ih =>
    change lcsTable.nilCons b ((lcsTable.nilRow ys).headD lcsTable.nilNil) ::
      lcsTable.nilRow ys = List.replicate (ys.length + 2) 0
    rw [ih]
    simp [lcsTable, List.replicate_succ]

private lemma length_lcsTable_stepRow (a : ℕ) (y r : List ℕ) :
    (lcsTable.stepRow a y r).length = y.length + 1 := by
  induction y generalizing r with
  | nil => rfl
  | cons b ys ih => simp [GridDP.stepRow, ih]

private lemma length_lcsTable_row (y x : List ℕ) :
    (lcsTable.row y x).length = y.length + 1 := by
  induction x with
  | nil => simp [GridDP.row, lcsTable_nilRow_eq]
  | cons a xs ih => simp [GridDP.row, length_lcsTable_stepRow]

private lemma headD_append_of_ne_nil {α : Type*} {l₁ : List α} (hl₁ : l₁ ≠ []) (l₂ : List α)
    (d : α) : (l₁ ++ l₂).headD d = l₁.headD d := by
  cases l₁ with
  | nil => exact False.elim (hl₁ rfl)
  | cons x xs => rfl

private lemma lcsStepRowFast_eq_stepRow (a : ℕ) :
    ∀ (y r : List ℕ), r.length = y.length + 1 → lcsStepRowFast a y r = lcsTable.stepRow a y r
  | [], r, hr => by
    rcases r with _ | ⟨u, _ | _⟩ <;> simp at hr
    rfl
  | b :: ys, r, hr => by
    rcases r with _ | ⟨u, _ | ⟨d, rs⟩⟩
    · simp at hr
    · simp at hr
    · have hrs : (d :: rs).length = ys.length + 1 := by simpa using hr
      have hhead : (u :: d :: rs).reverse.headD 0 = (d :: rs).reverse.headD 0 := by
        rw [List.reverse_cons]
        exact headD_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil d rs)) [u] 0
      have hzip : ((b :: ys).zip ((u :: d :: rs).zip (u :: d :: rs).tail)).reverse =
          (ys.zip ((d :: rs).zip (d :: rs).tail)).reverse ++ [(b, (u, d))] := by
        simp [List.zip_cons_cons]
      unfold lcsStepRowFast
      rw [hhead, hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih := lcsStepRowFast_eq_stepRow a ys (d :: rs) hrs
      unfold lcsStepRowFast at ih
      rw [ih]
      change lcsInnerStep a (lcsTable.stepRow a ys (d :: rs)) (b, (u, d)) =
        lcsTable.consCons a b d u ((lcsTable.stepRow a ys (d :: rs)).headD lcsTable.nilNil) ::
          lcsTable.stepRow a ys (d :: rs)
      simp [lcsInnerStep, lcsTable]

private lemma lcsRowFast_eq_row (x y : List ℕ) : lcsRowFast x y = lcsTable.row y x := by
  induction x with
  | nil => simp [lcsRowFast, GridDP.row, lcsTable_nilRow_eq]
  | cons a xs ih =>
    unfold lcsRowFast
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change lcsStepRowFast a y (lcsRowFast xs y) = lcsTable.row y (a :: xs)
    rw [ih, lcsStepRowFast_eq_stepRow a y (lcsTable.row y xs) (length_lcsTable_row y xs)]
    rfl

private lemma forall_mem_stepRow_le (a : ℕ) {m : ℕ} :
    ∀ (y r : List ℕ), (∀ v ∈ r, v ≤ m) → ∀ v ∈ lcsTable.stepRow a y r, v ≤ m + 1
  | [], r, hr => by
    intro v hv
    simp only [GridDP.stepRow, lcsTable, List.mem_singleton] at hv
    subst hv
    cases r with
    | nil => exact Nat.zero_le _
    | cons u rs => exact (hr u List.mem_cons_self).trans (Nat.le_succ m)
  | b :: ys, r, hr => by
    have htail : ∀ v ∈ r.tail, v ≤ m := fun v hv => hr v (List.mem_of_mem_tail hv)
    have ih := forall_mem_stepRow_le a ys r.tail htail
    intro v hv
    set s := lcsTable.stepRow a ys r.tail
    change v ∈ (if a = b then r.tail.headD 0 + 1 else max (r.headD 0) (s.headD 0)) :: s at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · split_ifs
      · have hd : r.tail.headD 0 ≤ m := by
          cases hrt : r.tail with
          | nil => exact Nat.zero_le _
          | cons d ds => exact htail d (hrt ▸ List.mem_cons_self)
        omega
      · refine max_le ?_ ?_
        · cases r with
          | nil => exact Nat.zero_le _
          | cons u rs => exact (hr u List.mem_cons_self).trans (Nat.le_succ m)
        · cases hs : s with
          | nil => exact Nat.zero_le _
          | cons w ws =>
            rw [List.headD_cons]
            exact ih w (hs ▸ List.mem_cons_self)
    · exact ih v hv

private lemma forall_mem_row_le (y x : List ℕ) :
    ∀ v ∈ lcsTable.row y x, v ≤ x.length := by
  induction x with
  | nil =>
    intro v hv
    rw [GridDP.row, lcsTable_nilRow_eq] at hv
    simp [List.eq_of_mem_replicate hv]
  | cons a xs ih =>
    intro v hv
    exact forall_mem_stepRow_le a y (lcsTable.row y xs) ih v hv

private abbrev encStepIn : ((ℕ × List ℕ) × List ℕ) ↪ List Bool :=
  encPair (encPair encNat encRanking) (encList encUnary)

private abbrev encTriple : (ℕ × (ℕ × ℕ)) ↪ List Bool :=
  encPair encNat (encPair encUnary encUnary)

private theorem computableInPolyTime_lcsStepRowFast :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => lcsStepRowFast p.1.1 p.1.2 p.2)
      encStepIn (encList encUnary) := by
  have hpar : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1) encStepIn encNat :=
    (fst _ _).fst'
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => (p.1.2.zip (p.2.zip p.2.tail)).reverse)
      encStepIn (encList encTriple) :=
    (listReverse encTriple).comp ((zip encNat (encPair encUnary encUnary)).comp
      ((fst _ _).snd'.prod ((zip encUnary encUnary).comp
        ((snd _ _).prod ((listTail encUnary).comp (snd _ _))))))
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => [p.2.reverse.headD 0]) encStepIn (encList encUnary) :=
    cons' ((headD 0).comp ((listReverse encUnary).comp (snd _ _))) (const [])
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => lcsInnerStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList encUnary)) encTriple) (encList encUnary) := by
    let encQ := encPair (encPair encNat (encList encUnary)) encTriple
    have hq11 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.1.1) encQ encNat :=
      (fst _ _).fst'
    have hq21 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.2.1) encQ encNat :=
      (snd _ _).fst'
    have hcond := decide_eq' hq11 hq21
    have htrue : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.2.2.2 + 1) encQ encUnary :=
      unary_add' (snd (encPair encNat (encList encUnary)) encTriple).snd'.snd' (const 1)
    have hfalse : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => max q.2.2.1 (q.1.2.headD 0)) encQ encUnary :=
      unary_max.comp
        ((snd (encPair encNat (encList encUnary)) encTriple).snd'.fst'.prod
          ((headD 0).comp (fst (encPair encNat (encList encUnary)) encTriple).snd'))
    exact cons' (ite hcond htrue hfalse)
      (fst (encPair encNat (encList encUnary)) encTriple).snd'
  refine (foldlWith_spec (encIn := encStepIn) (encA := encTriple) (encB := encList encUnary)
    (encL := encList encTriple) (encP := encNat)
    hpar hlist hinit hstep
    (fun p consumed s => s.length = consumed.length + 1 ∧
      ∀ v ∈ s, v ≤ (encList encUnary p.2).length + 1)
    ?_ ?_
    (size := fun p => ((encStepIn p).length + 1) * (2 * (encStepIn p).length + 5))
    ((PolyBounded.self.add (.const 1)).mul (((PolyBounded.const 2).mul .self).add (.const 5)))
    ?_).1
  · intro p
    refine ⟨rfl, fun v hv => ?_⟩
    rw [List.mem_singleton.mp hv]
    cases hr : p.2.reverse with
    | nil => exact Nat.zero_le _
    | cons w ws =>
      rw [List.headD_cons]
      have hw : w ∈ p.2 := List.mem_reverse.mp (hr ▸ List.mem_cons_self)
      have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        p.2 w hw
      simp only [encUnary_apply, List.length_replicate] at hle
      omega
  · intro p consumed s bud hpref ⟨hlen, hs⟩
    refine ⟨by simp [lcsInnerStep, hlen], fun v hv => ?_⟩
    have hmem_rev : bud ∈ (p.1.2.zip (p.2.zip p.2.tail)).reverse :=
      hpref.subset (by simp)
    have hmem_zip1 := List.of_mem_zip (List.mem_reverse.mp hmem_rev)
    have hmem_zip2 := List.of_mem_zip hmem_zip1.2
    have hu_mem : bud.2.1 ∈ p.2 := hmem_zip2.1
    have hd_mem : bud.2.2 ∈ p.2 := List.mem_of_mem_tail hmem_zip2.2
    have hu_le : bud.2.1 ≤ (encList encUnary p.2).length := by
      simpa [encUnary_apply] using
        SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          p.2 bud.2.1 hu_mem
    have hd_le : bud.2.2 ≤ (encList encUnary p.2).length := by
      simpa [encUnary_apply] using
        SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          p.2 bud.2.2 hd_mem
    simp only [lcsInnerStep, List.mem_cons] at hv
    rcases hv with rfl | hv
    · split_ifs
      · omega
      · refine max_le (by omega) ?_
        cases s with
        | nil => exact Nat.zero_le _
        | cons w ws => exact hs w List.mem_cons_self
    · exact hs v hv
  · intro p consumed s hpref ⟨hlen, hs⟩
    have hlen_le : consumed.length ≤ (encStepIn p).length := by
      have h1 : consumed.length ≤ (p.1.2.zip (p.2.zip p.2.tail)).reverse.length := hpref.length_le
      have h2 : (p.1.2.zip (p.2.zip p.2.tail)).reverse.length ≤ p.1.2.length := by simp
      have h3 : p.1.2.length ≤ (encRanking p.1.2).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encRanking) p.1.2
      have h4 : (encRanking p.1.2).length ≤ (encStepIn p).length := by
        simp only [encStepIn, length_encPair]; omega
      omega
    have hr_le : (encList encUnary p.2).length ≤ (encStepIn p).length := by
      simp only [encStepIn, length_encPair]; omega
    have hbound_s := length_encList_le encUnary s (b := (encList encUnary p.2).length + 1)
      fun v hv => by simpa [encUnary_apply] using hs v hv
    rw [hlen] at hbound_s
    refine hbound_s.trans ?_
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **Polynomial-time LCS length**: `lcsLength x y` is computable in polynomial time on a multi-tape
Turing machine over framed binary natural-number lists `(encPair encRanking encRanking)` returning
`encNat`. -/
theorem computableInPolyTime_lcsLength :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => lcsLength p.1 p.2)
      (encPair encRanking encRanking) encNat := by
  let encXY := encPair encRanking encRanking
  have hpar : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2) encXY encRanking := snd _ _
  have hlist : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.reverse) encXY encRanking :=
    (listReverse encNat).comp (fst _ _)
  have hinit : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => List.replicate (p.2.length + 1) 0) encXY (encList encUnary) :=
    replicate (unary_add' ((length_list encNat).comp (snd _ _)) (const 1)) (const 0)
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => lcsStepRowFast q.2 q.1.1 q.1.2)
      (encPair (encPair encRanking (encList encUnary)) encNat) (encList encUnary) :=
    computableInPolyTime_lcsStepRowFast.comp
      (((snd _ _).prod (fst _ _).fst').prod (fst _ _).snd')
  have hrow : ComputableInPolyTime (fun p : List ℕ × List ℕ => lcsRowFast p.1 p.2)
      encXY (encList encUnary) := by
    refine foldlWith (encIn := encXY) (encA := encNat) (encB := encList encUnary)
      (encL := encRanking) (encP := encRanking)
      (step := fun y r a => lcsStepRowFast a y r)
      hpar hlist hinit hstep
      (B := fun p => ((encXY p).length + 1) * (2 * (encXY p).length + 1))
      ((PolyBounded.self.add (.const 1)).mul (((PolyBounded.const 2).mul .self).add (.const 1)))
      ?_
    intro p i _
    let xs' : List ℕ := (p.1.reverse.take i).reverse
    have htake : p.1.reverse.take i = xs'.reverse := by simp [xs']
    have hfold_eq :
        (p.1.reverse.take i).foldl (fun r a => lcsStepRowFast a p.2 r)
          (List.replicate (p.2.length + 1) 0) = lcsTable.row p.2 xs' := by
      rw [htake]
      exact lcsRowFast_eq_row xs' p.2
    rw [hfold_eq]
    have hx_le : xs'.length ≤ (encXY p).length := by
      have h1 : xs'.length ≤ p.1.length := by simp [xs']
      have h2 : p.1.length ≤ (encRanking p.1).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encRanking) p.1
      have h3 : (encRanking p.1).length ≤ (encXY p).length := by
        simp only [encXY, length_encPair]; omega
      omega
    have hy_le : p.2.length ≤ (encXY p).length := by
      have h2 : p.2.length ≤ (encRanking p.2).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encRanking) p.2
      have h3 : (encRanking p.2).length ≤ (encXY p).length := by
        simp only [encXY, length_encPair]; omega
      omega
    have hbound_r := length_encList_le encUnary (lcsTable.row p.2 xs') (b := xs'.length)
      fun v hv => by simpa [encUnary_apply] using forall_mem_row_le p.2 xs' v hv
    rw [length_lcsTable_row] at hbound_r
    exact hbound_r.trans (Nat.mul_le_mul (by omega) (by omega))
  have hlcs_unary : ComputableInPolyTime (fun p : List ℕ × List ℕ => (lcsRowFast p.1 p.2).headD 0)
      encXY encUnary := (headD 0).comp hrow
  convert unary_to_binary.comp hlcs_unary using 1
  funext p
  simp only [Function.comp_apply, lcsRowFast_eq_row, lcsLength, GridDP.value, lcsTable]

/-- `listUlamDist` is computable in polynomial time on `(encPair encRanking encRanking)`. -/
theorem computableInPolyTime_listUlamDist :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listUlamDist p.1 p.2)
      (encPair encRanking encRanking) encNat :=
  binary_sub' (unary_to_binary.comp ((length_list encNat).comp (snd _ _)))
    computableInPolyTime_lcsLength

/-- `listMedianCost` is computable in polynomial time on `(encPair encUlamInstance encRanking)`. -/
theorem computableInPolyTime_listMedianCost :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => listMedianCost p.1 p.2)
      (encPair encUlamInstance encRanking) encNat :=
  binary_sum.comp (mapWith computableInPolyTime_listUlamDist (snd _ _) (fst _ _))

private lemma foldr_max_eq_foldl_max (l : List ℕ) : l.foldr max 0 = l.foldl max 0 := by
  have haux (acc : ℕ) : ∀ xs : List ℕ, xs.foldl max acc = max acc (xs.foldr max 0) := by
    intro xs
    induction xs generalizing acc with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldl_cons, List.foldr_cons, ih]
      exact max_assoc acc a (tl.foldr max 0)
  simpa using (haux 0 l).symm

private theorem computableInPolyTime_binary_listMax :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encNat encNat) encNat := by
    convert ite (binary_le' (fst _ _) (snd _ _)) (snd _ _) (fst _ _) using 1
    funext p
    by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.max_def]
  refine (foldl_spec (encIn := encList encNat) (encA := encNat) (encB := encNat)
    (encL := encList encNat) id' (const 0) hstep
    (fun _ consumed m => m = 0 ∨ m ∈ consumed)
    (fun _ => Or.inl rfl)
    (fun _ consumed m v _ hm => by
      rcases le_total m v with hmv | hvm
      · rw [max_eq_right hmv]; exact Or.inr (by simp)
      · rw [max_eq_left hvm]
        rcases hm with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_left _ hm))
    (size := fun l => (encList encNat l).length) PolyBounded.self
    (fun l consumed m hpref hm => by
      rcases hm with rfl | hm
      · simp
      · exact SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          l m (hpref.subset hm))).1

/-- `listCenterRadius` is computable in polynomial time on
`(encPair encUlamInstance encRanking)`. -/
theorem computableInPolyTime_listCenterRadius :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => listCenterRadius p.1 p.2)
      (encPair encUlamInstance encRanking) encNat := by
  convert computableInPolyTime_binary_listMax.comp
    (mapWith computableInPolyTime_listUlamDist (snd _ _) (fst _ _)) using 1
  funext p
  simp only [Function.comp_apply, listCenterRadius, ← foldr_max_eq_foldl_max]

/-! ### Section 2.2: MAX-E3-LIN-2 and Håstad's Theorem (Theorem 2.2) -/

/-- A 3-variable linear system over `𝔽₂` (`inapproximability.tex:212–214`): every constraint in
`E : CSP Bool ℕ` has scope of length exactly `3`. -/
@[expose] def IsThreeLinSystem (E : CSP Bool ℕ) : Prop :=
  ∀ e ∈ E, e.scope.length = 3

/-- A MAX-E3-LIN-2 system with three distinct variables per equation, matching Håstad's
`Cslib.Complexity.GapExactThreeLin`. -/
@[expose] def IsDistinctThreeLinSystem (E : CSP Bool ℕ) : Prop :=
  ∀ e ∈ E, e.scope.length = 3 ∧ e.scope.Nodup

theorem IsDistinctThreeLinSystem.isThreeLinSystem {E : CSP Bool ℕ}
    (h : IsDistinctThreeLinSystem E) : IsThreeLinSystem E :=
  fun e he => (h e he).1

/-- Three-bit XOR parity `parity(u₁, u₂, u₃) = u₁ ⊕ u₂ ⊕ u₃` (`inapproximability.tex:218`). -/
@[expose] def parity3 (u₁ u₂ u₃ : Bool) : Bool :=
  (u₁ ^^ u₂) ^^ u₃

theorem paritySem_eq_parity3 (b u₁ u₂ u₃ : Bool) :
    CSP.paritySem b [u₁, u₂, u₃] = (parity3 u₁ u₂ u₃ == b) := by
  cases u₁ <;> rfl

/-- Number of equations in `E` satisfied by Boolean assignment `σ : ℕ → Bool`
(`val_LIN(E, F)` in `inapproximability.tex:214`). -/
@[expose] def valLin (E : CSP Bool ℕ) (σ : ℕ → Bool) : ℕ :=
  E.countP (Constraint.eval CSP.paritySem σ)

@[simp]
theorem valLin_nil (σ : ℕ → Bool) : valLin [] σ = 0 := by
  unfold valLin; rfl

@[simp]
theorem valLin_cons (e : Constraint Bool ℕ) (es : CSP Bool ℕ) (σ : ℕ → Bool) :
    valLin (e :: es) σ =
      (if Constraint.eval CSP.paritySem σ e then 1 else 0) + valLin es σ := by
  unfold valLin
  simp only [List.countP_cons]
  cases Constraint.eval CSP.paritySem σ e <;> omega

/-- Maximum number of simultaneously satisfiable equations `OPT_LIN(E)` over all assignments
`σ : ℕ → Bool` (`inapproximability.tex:216`). -/
noncomputable def optLin (E : CSP Bool ℕ) : ℕ :=
  sSup (Set.range (valLin E))

theorem valLin_le_length (E : CSP Bool ℕ) (σ : ℕ → Bool) : valLin E σ ≤ E.length :=
  List.countP_le_length

private theorem bddAbove_range_valLin (E : CSP Bool ℕ) : BddAbove (Set.range (valLin E)) :=
  ⟨E.length, Set.forall_mem_range.mpr (valLin_le_length E)⟩

/-- Every assignment satisfies at most `optLin E` equations. -/
theorem valLin_le_optLin (E : CSP Bool ℕ) (σ : ℕ → Bool) : valLin E σ ≤ optLin E :=
  le_csSup (bddAbove_range_valLin E) ⟨σ, rfl⟩

/-- Some assignment `σ : ℕ → Bool` attains `optLin E`. -/
theorem exists_valLin_eq_optLin (E : CSP Bool ℕ) : ∃ σ : ℕ → Bool, valLin E σ = optLin E := by
  have hne : (Set.range (valLin E)).Nonempty := ⟨valLin E (fun _ => false), fun _ => false, rfl⟩
  rcases eq_or_ne E [] with rfl | hE
  · refine ⟨fun _ => false, le_antisymm (valLin_le_optLin [] _) ?_⟩
    exact csSup_le hne (Set.forall_mem_range.mpr fun _ => le_rfl)
  · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem E
    refine ⟨σ, le_antisymm (valLin_le_optLin E σ) ?_⟩
    refine csSup_le hne (Set.forall_mem_range.mpr fun τ => ?_)
    have hpos : (0 : ℝ) < E.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hE)
    have hle_div : (E.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) / E.length ≤
        (E.countP (fun e => !Constraint.eval CSP.paritySem τ e) : ℝ) / E.length :=
      hσ.trans_le (CSP.unsatVal_le CSP.paritySem E τ)
    have hle_unsat : E.countP (fun e => !Constraint.eval CSP.paritySem σ e) ≤
        E.countP (fun e => !Constraint.eval CSP.paritySem τ e) := by
      have h1 := (div_le_div_iff_of_pos_right hpos).mp hle_div
      exact_mod_cast h1
    have hfn (ν : ℕ → Bool) :
        (fun a => decide ¬Constraint.eval CSP.paritySem ν a = true) =
          (fun e => !Constraint.eval CSP.paritySem ν e) := by
      funext e; cases Constraint.eval CSP.paritySem ν e <;> rfl
    have hsum_σ := List.length_eq_countP_add_countP (Constraint.eval CSP.paritySem σ) (l := E)
    have hsum_τ := List.length_eq_countP_add_countP (Constraint.eval CSP.paritySem τ) (l := E)
    rw [hfn σ] at hsum_σ
    rw [hfn τ] at hsum_τ
    unfold valLin
    omega

theorem optLin_le_length (E : CSP Bool ℕ) : optLin E ≤ E.length := by
  obtain ⟨σ, hσ⟩ := exists_valLin_eq_optLin E
  exact hσ ▸ valLin_le_length E σ

/-- Exact bridge between `optLin E` and `Cslib.Logic.PL.CSP.unsatVal CSP.paritySem E`. -/
theorem cast_optLin_eq (E : CSP Bool ℕ) :
    (optLin E : ℝ) = (1 - E.unsatVal CSP.paritySem) * (E.length : ℝ) := by
  rcases eq_or_ne E [] with rfl | hne
  · obtain ⟨σ, hσ⟩ := exists_valLin_eq_optLin []
    have h0 : optLin [] = 0 := by rw [← hσ]; rfl
    simp [h0]
  · have hpos : (0 : ℝ) < E.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
    have hsum (σ : ℕ → Bool) :
        (valLin E σ : ℝ) +
          (E.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) = E.length := by
      exact_mod_cast (List.length_eq_countP_add_countP (Constraint.eval CSP.paritySem σ) (l :=
        E)).symm
    refine le_antisymm ?_ ?_
    · obtain ⟨σ, hσ⟩ := exists_valLin_eq_optLin E
      rw [← hσ]
      have hle := (le_div_iff₀ hpos).mp (CSP.unsatVal_le CSP.paritySem E σ)
      linarith [hsum σ]
    · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem E
      have heq : (E.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) =
          E.unsatVal CSP.paritySem * E.length := (div_eq_iff hpos.ne').mp hσ
      have hle : (valLin E σ : ℝ) ≤ optLin E := by exact_mod_cast valLin_le_optLin E σ
      linarith [hsum σ]

private def ensureNonemptyThreeLin (E : CSP Bool ℕ) : CSP Bool ℕ :=
  if E.isEmpty then [⟨false, [0, 1, 2]⟩] else E

private theorem computableInPolyTime_ensureNonemptyThreeLin :
    ComputableInPolyTime ensureNonemptyThreeLin (encCSP encBool encNat) (encCSP encBool encNat) :=
  ite (listIsEmpty' (encConstraint encBool encNat))
    (const ([⟨false, [0, 1, 2]⟩] : CSP Bool ℕ)) id'

/-- Promise-problem NP-hardness of nonempty MAX-E3-LIN-2 with gap `(1 - δ)` vs. `(1/2 + δ)` for
`0 < δ < 1/4`, obtained from `Cslib.Complexity.GapExactThreeLin_npHard`. -/
theorem GapExactThreeLin_nonempty_npHard {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    PromiseProblem.NPHard (encCSP encBool encNat)
      ((GapExactThreeLin (1 - δ) (1 / 2 + δ)).restrict {E | E ≠ []}) := by
  have hgap : 1 / 2 + δ < 1 - δ := by linarith
  refine (GapExactThreeLin_npHard hδ0 hδ0 hgap).trans
    ⟨ensureNonemptyThreeLin, computableInPolyTime_ensureNonemptyThreeLin,
      fun E hE => ?_, fun E hE => ?_⟩
  · rw [mem_yes_GapExactThreeLin] at hE
    simp only [PromiseProblem.yes_restrict, Set.mem_inter_iff, mem_yes_GapExactThreeLin,
      Set.mem_ofPred_eq]
    rcases eq_or_ne E [] with rfl | hne
    · refine ⟨⟨?_, ?_⟩, List.cons_ne_nil _ _⟩
      · intro e he
        simp only [ensureNonemptyThreeLin, List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at he
        subst he; decide
      · have h0 : CSP.unsatVal CSP.paritySem ([⟨false, [0, 1, 2]⟩] : CSP Bool ℕ) = 0 :=
          (CSP.unsatVal_eq_zero_iff CSP.paritySem _).mpr ⟨fun _ => false, by decide⟩
        simp only [ensureNonemptyThreeLin, List.isEmpty_nil, ↓reduceIte, h0]
        linarith
    · simp only [ensureNonemptyThreeLin, List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨hE, hne⟩
  · rw [mem_no_GapExactThreeLin hgap] at hE
    have hne : E ≠ [] := by
      intro h0
      simp only [h0, CSP.unsatVal_nil, sub_zero] at hE
      linarith
    simp only [PromiseProblem.no_restrict, Set.mem_inter_iff, mem_no_GapExactThreeLin hgap,
      Set.mem_ofPred_eq, ensureNonemptyThreeLin, List.isEmpty_eq_false_iff.mpr hne,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨hE, hne⟩

/-- **Theorem 2.2** (`thm:hastad_lin`, `inapproximability.tex:220–227`, citing Håstad 2001):
unless `P = NP`, for any `δ > 0`, no polynomial-time algorithm `D` can distinguish whether a
nonempty MAX-E3-LIN-2 system `E` with `q = E.length` equations satisfies
`OPT_LIN(E) ≥ (1 - δ) q` or `OPT_LIN(E) ≤ (1/2 + δ) q`. -/
theorem thm_hastad_lin {δ : ℝ} (hδ : 0 < δ) {D : CSP Bool ℕ → Bool}
    (hD : ComputableInPolyTime D (encCSP encBool encNat) encBool)
    (hyes : ∀ E : CSP Bool ℕ, E ≠ [] → IsDistinctThreeLinSystem E →
      (1 - δ) * (E.length : ℝ) ≤ (optLin E : ℝ) → D E = true)
    (hno : ∀ E : CSP Bool ℕ, E ≠ [] → IsDistinctThreeLinSystem E →
      (optLin E : ℝ) ≤ (1 / 2 + δ) * (E.length : ℝ) → D E = false)
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  by_cases hlt : δ < 1 / 4
  · have hgap : 1 / 2 + δ < 1 - δ := by linarith
    have hmem : (GapExactThreeLin (1 - δ) (1 / 2 + δ)).restrict {E | E ≠ []} ∈
        PromiseP (encCSP encBool encNat) := by
      refine mem_PromiseP_iff.mpr ⟨D, hD, fun E hE => ?_, fun E hE => ?_⟩
      · simp only [PromiseProblem.yes_restrict, Set.mem_inter_iff, mem_yes_GapExactThreeLin,
          Set.mem_ofPred_eq] at hE
        refine hyes E hE.2 hE.1.1 ?_
        rw [cast_optLin_eq]
        exact mul_le_mul_of_nonneg_right hE.1.2 (Nat.cast_nonneg _)
      · simp only [PromiseProblem.no_restrict, Set.mem_inter_iff, mem_no_GapExactThreeLin hgap,
          Set.mem_ofPred_eq] at hE
        refine hno E hE.2 hE.1.1 ?_
        rw [cast_optLin_eq]
        exact mul_le_mul_of_nonneg_right hE.1.2 (Nat.cast_nonneg _)
    exact (GapExactThreeLin_nonempty_npHard hδ hlt).P_eq_NP_of_mem_PromiseP hmem enc
  · have hlt' : 1 / 4 ≤ δ := le_of_not_gt hlt
    let e₀ : Constraint Bool ℕ := ⟨false, [0, 1, 2]⟩
    let e₁ : Constraint Bool ℕ := ⟨true, [0, 1, 2]⟩
    let E₄ : CSP Bool ℕ := [e₀, e₀, e₀, e₁]
    have hne : E₄ ≠ [] := List.cons_ne_nil _ _
    have hdist : IsDistinctThreeLinSystem E₄ := by
      intro e he
      simp only [E₄, e₀, e₁, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    have hopt : optLin E₄ = 3 := by
      refine le_antisymm ?_ ?_
      · obtain ⟨σ, hσ⟩ := exists_valLin_eq_optLin E₄
        rw [← hσ]
        have : valLin E₄ σ ≤ 3 := by
          simp only [valLin, E₄, e₀, e₁, Constraint.eval, List.map, paritySem_eq_parity3,
            List.countP_cons, List.countP_nil]
          cases parity3 (σ 0) (σ 1) (σ 2) <;> decide
        exact this
      · have h3 : valLin E₄ (fun _ => false) = 3 := by decide
        exact h3 ▸ valLin_le_optLin E₄ (fun _ => false)
    have hlen4 : (E₄.length : ℝ) = 4 := by norm_num [E₄]
    have hopt3 : (optLin E₄ : ℝ) = 3 := by exact_mod_cast hopt
    have ht := hyes E₄ hne hdist (by rw [hlen4, hopt3]; linarith)
    have hf := hno E₄ hne hdist (by rw [hlen4, hopt3]; linarith)
    rw [ht] at hf
    exact Bool.noConfusion hf

end Papers.arxiv_2608_29180
