module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2608_15836.Adversarial
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.LayeredGraph
public import Papers.arxiv_2608_15836.Subproblem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.Reformulation

/-!
# Strongly Polynomial-Time Algorithm and Theorem 1 (Section 4, Part 3)

Implements the complete `O(n^5 m^3)` dynamic-programming algorithm of Section 4
(`main.tex:435--450`) in `Cslib.Algorithms.Lean.TimeM ℕ`, proving exact optimality and arithmetic
operation bounds independent of numerical cost data:

* `dpSolveForBetaTime`: computes all `n` group arc-cost tables via `computeGroupArcCostsTime`
  (`O(n m^2)` total) and runs backward dynamic programming on the layered digraph `G^\beta`
  (`O(n^3 m^2)` total) to find an exact shortest `s-t` path and reconstruct the first-stage choice.
* `solveRRRSTime`: iterates over all `β ∈ betaCandidates` (`|B| = O(n^2 m)`), returning an exact
  optimal RR-RS solution `(x*, v*)` in `O(n^5 m^3)` arithmetic operations.
* `theorem_strongly_poly_rrrs` (**Theorem 1**, `main.tex:447--450`): certifies exact optimality
  and `O(n^5 m^3)` strongly polynomial arithmetic complexity for all three neighborhoods
  (`inclusionNeighborhood`, `exclusionNeighborhood`, `symmDiffNeighborhood`).
* `nonvacuity_witness`: explicit non-degenerate `RRRSInstance ℚ` witness (`n = 2, m = (2, 3),
  r = 1, Γ = 3/2`) instantiating `solveRRRSTime_optimal` and `theorem_strongly_poly_rrrs`.
-/

public section

namespace Papers.arxiv_2608_15836

section Helpers

open Cslib.Algorithms.Lean

/-- Map a `TimeM ℕ` computation over a list, threading operation counts. -/
def mapTime {α β : Type*} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => ⟨[], 1⟩
  | x :: xs => do
    let y ← f x
    let ys ← mapTime f xs
    ⟨y :: ys, 1⟩

/-- `mapTime` returns `l.map (fun x ↦ (f x).ret)`. -/
theorem mapTime_ret {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (mapTime f l).ret = l.map (fun x ↦ (f x).ret) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [mapTime, ih]

/-- Time upper bound for `mapTime` given a uniform per-element bound `B`. -/
theorem mapTime_time_le {α β : Type*} (f : α → TimeM ℕ β) (l : List α) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).time ≤ B) :
    (mapTime f l).time ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [mapTime]
  | cons x xs ih =>
    simp only [mapTime, TimeM.time_bind, List.length_cons]
    have hx := hB x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ hB y (List.mem_cons_of_mem x hy)
    nlinarith

/-- Build an `Array` of length `N` from a `TimeM ℕ` entry generator in `O(N * B)` time. -/
def buildArrayTime {α : Type*} (N : ℕ) (f : Fin N → TimeM ℕ α) : TimeM ℕ (Array α) :=
  do
    let l ← mapTime f (List.finRange N)
    ⟨l.toArray, N + 1⟩

/-- Size of `buildArrayTime`. -/
theorem buildArrayTime_size {α : Type*} (N : ℕ) (f : Fin N → TimeM ℕ α) :
    (buildArrayTime N f).ret.size = N := by
  simp [buildArrayTime, mapTime_ret]

/-- Element access on `buildArrayTime`. -/
theorem buildArrayTime_getElem {α : Type*} (N : ℕ) (f : Fin N → TimeM ℕ α)
    (i : ℕ) (hi : i < N) :
    (buildArrayTime N f).ret[i]'(by rw [buildArrayTime_size]; exact hi) = (f ⟨i, hi⟩).ret := by
  simp [buildArrayTime, mapTime_ret]

/-- Default-returning access `Array.getD` on `buildArrayTime` for an in-bounds index. -/
theorem buildArrayTime_getD {α : Type*} (N : ℕ) (f : Fin N → TimeM ℕ α)
    (i : ℕ) (hi : i < N) (d : α) :
    (buildArrayTime N f).ret.getD i d = (f ⟨i, hi⟩).ret := by
  have hlt : i < (buildArrayTime N f).ret.size := by rw [buildArrayTime_size]; exact hi
  simp only [Array.getD, hlt, ↓reduceDIte]
  exact buildArrayTime_getElem N f i hi

/-- Time upper bound for `buildArrayTime`. -/
theorem buildArrayTime_time_le {α : Type*} (N : ℕ) (f : Fin N → TimeM ℕ α) (B : ℕ)
    (hB : ∀ i : Fin N, (f i).time ≤ B) :
    (buildArrayTime N f).time ≤ N * (B + 2) + 2 := by
  simp only [buildArrayTime, TimeM.time_bind]
  have hm := mapTime_time_le f (List.finRange N) B fun i _ ↦ hB i
  rw [List.length_finRange] at hm
  nlinarith

/-- Minimum of two optional `(cost, payload)` pairs. -/
def optMin {K : Type*} [LinearOrder K] {α : Type*} :
    Option (K × α) → Option (K × α) → Option (K × α)
  | none, y => y
  | x, none => x
  | some (cx, ax), some (cy, ay) => if cx ≤ cy then some (cx, ax) else some (cy, ay)

/-- `optMin` with `none` on the left. -/
@[simp]
theorem optMin_none_left {K : Type*} [LinearOrder K] {α : Type*} (y : Option (K × α)) :
    optMin none y = y := by
  cases y <;> rfl

/-- `optMin` with `none` on the right. -/
@[simp]
theorem optMin_none_right {K : Type*} [LinearOrder K] {α : Type*} (x : Option (K × α)) :
    optMin x none = x := by
  cases x <;> rfl

/-- If either argument to `optMin` is `some`, then `optMin` is `some` with cost at most the given
cost. -/
theorem optMin_le_left {K : Type*} [LinearOrder K] {α : Type*} {x y : Option (K × α)}
    {c : K} {a : α} (hx : x = some (c, a)) :
    ∃ p, optMin x y = some p ∧ p.1 ≤ c := by
  subst hx
  cases y with
  | none => exact ⟨(c, a), rfl, le_rfl⟩
  | some q =>
    rcases q with ⟨cy, ay⟩
    simp only [optMin]
    split_ifs with h
    · exact ⟨(c, a), rfl, le_rfl⟩
    · exact ⟨(cy, ay), rfl, le_of_not_ge h⟩

/-- Symmetric upper bound for the right argument of `optMin`. -/
theorem optMin_le_right {K : Type*} [LinearOrder K] {α : Type*} {x y : Option (K × α)}
    {c : K} {a : α} (hy : y = some (c, a)) :
    ∃ p, optMin x y = some p ∧ p.1 ≤ c := by
  subst hy
  cases x with
  | none => exact ⟨(c, a), rfl, le_rfl⟩
  | some q =>
    rcases q with ⟨cx, ax⟩
    simp only [optMin]
    split_ifs with h
    · exact ⟨(cx, ax), rfl, h⟩
    · exact ⟨(c, a), rfl, le_rfl⟩

/-- Any `some p` returned by `optMin x y` originates from either `x` or `y`. -/
theorem optMin_eq_some_or {K : Type*} [LinearOrder K] {α : Type*} {x y : Option (K × α)}
    {p : K × α} (h : optMin x y = some p) :
    x = some p ∨ y = some p := by
  cases x with
  | none => exact Or.inr (by simpa using h)
  | some qx =>
    cases y with
    | none => exact Or.inl (by simpa using h)
    | some qy =>
      rcases qx with ⟨cx, ax⟩
      rcases qy with ⟨cy, ay⟩
      simp only [optMin] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h

/-- `Array`-backed group arc-cost table enabling `O(1)` lookup per `GammaTag`. -/
structure FastGroupArcTable (K : Type*) (m_i : ℕ) where
  /-- `(f_i^0, j_i^0)` for `γ = 0`. -/
  atZero : K × Fin m_i
  /-- `(f_i^β, j_i^β)` for `γ = β`. -/
  atBeta : K × Fin m_i
  /-- `Array` of `(f_i^{1 - ℓβ}, j_i^{1 - ℓβ})` for `0 ≤ ℓ < m`. -/
  atOneSub : Array (K × Fin m_i)

/-- `O(1)` lookup in `FastGroupArcTable`. -/
def FastGroupArcTable.lookup {K : Type*} [Zero K] {m_i m : ℕ}
    (tab : FastGroupArcTable K m_i) (defaultItem : Fin m_i) : GammaTag m → K × Fin m_i
  | GammaTag.zero => tab.atZero
  | GammaTag.beta => tab.atBeta
  | GammaTag.oneSub ℓ => tab.atOneSub.getD ℓ.1 (0, defaultItem)

/-- Convert a `GroupArcTable` to `FastGroupArcTable` (truncating to `m` entries) in `O(m)` time. -/
def toFastGroupArcTableTime {K : Type*} {m_i : ℕ} (m : ℕ) (tab : GroupArcTable K m_i) :
    TimeM ℕ (FastGroupArcTable K m_i) :=
  ⟨⟨tab.atZero, tab.atBeta, (tab.atOneSub.take m).toArray⟩, m + 1⟩

/-- In-bounds `Array.getD` equals array indexing. -/
private theorem array_getD_eq_getElem {α : Type*} (a : Array α) (i : ℕ) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp only [Array.getD, h, ↓reduceDIte]
  rfl

/-- `FastGroupArcTable.lookup` agrees identically with `GroupArcTable.lookup` for all tags. -/
theorem toFastGroupArcTableTime_lookup {K : Type*} [Field K] {m_i m : ℕ}
    (tab : GroupArcTable K m_i) (defaultItem : Fin m_i) (tag : GammaTag m) :
    (toFastGroupArcTableTime m tab).ret.lookup defaultItem tag = tab.lookup defaultItem tag := by
  cases tag with
  | zero =>
    simp [toFastGroupArcTableTime, FastGroupArcTable.lookup]
  | beta =>
    simp [toFastGroupArcTableTime, FastGroupArcTable.lookup]
  | oneSub ℓ =>
    simp only [toFastGroupArcTableTime, FastGroupArcTable.lookup, GroupArcTable.lookup_oneSub,
      List.getD_eq_getElem?_getD]
    by_cases hlt : ℓ.1 < tab.atOneSub.length
    · have hlt' : ℓ.1 < (tab.atOneSub.take m).toArray.size := by
        simp [Nat.lt_min.mpr ⟨ℓ.2, hlt⟩]
      rw [array_getD_eq_getElem _ _ _ hlt', List.getElem?_eq_getElem hlt, Option.getD_some]
      simp
    · have hge : ¬ ℓ.1 < (tab.atOneSub.take m).toArray.size := by simp; omega
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
      simp [Array.getD, hlt]

end Helpers

section BackwardDP

open Cslib.Algorithms.Lean

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Linear array index `a * (k * m + 1) + bIdx` of state `(a, bIdx)` in layer `k`. -/
def stateIdx (m k a bIdx : ℕ) : ℕ := a * (k * m + 1) + bIdx

/-- `stateIdx m k a bIdx` lies strictly below `(k + 1) * (k * m + 1)`. -/
theorem stateIdx_lt {m k a bIdx : ℕ} (ha : a < k + 1) (hb : bIdx < k * m + 1) :
    stateIdx m k a bIdx < (k + 1) * (k * m + 1) := by
  have h1 : a ≤ k := Nat.le_of_lt_succ ha
  have h2 : a * (k * m + 1) ≤ k * (k * m + 1) := Nat.mul_le_mul_right _ h1
  unfold stateIdx
  nlinarith

/-- Recover `a` from `stateIdx m k a bIdx` via division. -/
theorem stateIdx_div {m k a bIdx : ℕ} (hb : bIdx < k * m + 1) :
    stateIdx m k a bIdx / (k * m + 1) = a := by
  unfold stateIdx
  rw [mul_comm a, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hb, add_zero]

/-- Recover `bIdx` from `stateIdx m k a bIdx` via modulo. -/
theorem stateIdx_mod {m k a bIdx : ℕ} (hb : bIdx < k * m + 1) :
    stateIdx m k a bIdx % (k * m + 1) = bIdx := by
  unfold stateIdx
  rw [mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- DP value stored at each state in layer `k`: optimal `(suffixCost, suffixTags)` to sink `t`. -/
abbrev DPVal (K : Type*) (m : ℕ) := Option (K × List (GammaTag m))

/-- Semantic validity of a suffix tag list `tags` from layer `k` and state `(a, bIdx)`. -/
def ValidSuffix (inst : RRRSInstance K) (β : K) (k a bIdx : ℕ)
    (hk : k ≤ inst.n) (ha : a < k + 1) (hb : bIdx < k * inst.maxGroupSize + 1)
    (tags : List (GammaTag inst.maxGroupSize)) : Prop :=
  ∃ hlen : tags.length = inst.n - k,
    (∀ t : Fin (inst.n - k),
      IsValidGamma inst ⟨k + t.1, by omega⟩
        (gammaVal β (tags[t.1]'(by omega)))) ∧
    (inst.r : K) ≤
      vertexLabel inst.r β
        (LayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ ⟨a, ha⟩ ⟨bIdx, hb⟩) +
      ∑ t : Fin (inst.n - k), gammaVal β (tags[t.1]'(by omega))

/-- Total arc cost of a suffix tag list starting at group `k`. -/
def suffixCost (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k ≤ inst.n)
    (tags : List (GammaTag inst.maxGroupSize)) : K :=
  ∑ t : Fin (inst.n - k),
    groupArcCost inst ⟨k + t.1, by omega⟩ β (gammaVal β (tags.getD t.1 GammaTag.zero))

/-- Base DP array at layer `k = n`: `some (0, [])` iff the node label is at least `r`. -/
def dpBaseLayerTime (inst : RRRSInstance K) (β : K) :
    TimeM ℕ (Array (DPVal K inst.maxGroupSize)) :=
  let m := inst.maxGroupSize
  let w := inst.n * m + 1
  buildArrayTime ((inst.n + 1) * w) fun idx ↦
    let a := idx.1 / w
    let bIdx := idx.1 % w
    let lab : K := (a : K) + (((bIdx : ℤ) - ((inst.n * (m - 1) : ℕ) : ℤ) : ℤ) : K) * β
    if (inst.r : K) ≤ lab then ⟨some (0, []), 1⟩ else ⟨none, 1⟩

/-- Fold over candidate tags for one state `(k, a, bIdx)` in `O(m)` time. -/
def relaxTagsTime (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k < inst.n)
    (a bIdx : ℕ) (ft : FastGroupArcTable K (inst.m ⟨k, hk⟩))
    (nextLayer : Array (DPVal K inst.maxGroupSize)) :
    List (GammaTag inst.maxGroupSize) → DPVal K inst.maxGroupSize →
      TimeM ℕ (DPVal K inst.maxGroupSize)
  | [], acc => ⟨acc, 1⟩
  | tag :: rest, acc =>
    let γ := gammaVal β tag
    let nextAcc :=
      if IsValidGamma inst ⟨k, hk⟩ γ then
        let a' := a + gammaAInc tag
        let bIdx' := bIdx + tagBShift tag
        let nextIdx := stateIdx inst.maxGroupSize (k + 1) a' bIdx'
        match nextLayer.getD nextIdx none with
        | none => acc
        | some (tailCost, tailTags) =>
          let edgeC := (ft.lookup ⟨0, inst.hm ⟨k, hk⟩⟩ tag).1
          optMin acc (some (edgeC + tailCost, tag :: tailTags))
      else acc
    let res := relaxTagsTime inst β k hk a bIdx ft nextLayer rest nextAcc
    ⟨res.ret, res.time + 1⟩

/-- Compute DP array for layer `k` (`k < n`) from layer `k + 1` in `O((k+1)(km+1) m)` time. -/
def dpStepLayerTime (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k < inst.n)
    (ft : FastGroupArcTable K (inst.m ⟨k, hk⟩))
    (nextLayer : Array (DPVal K inst.maxGroupSize)) :
    TimeM ℕ (Array (DPVal K inst.maxGroupSize)) :=
  let m := inst.maxGroupSize
  let w := k * m + 1
  buildArrayTime ((k + 1) * w) fun idx ↦
    let a := idx.1 / w
    let bIdx := idx.1 % w
    relaxTagsTime inst β k hk a bIdx ft nextLayer (allGammaTags m) none

/-- Backward DP recursion from layer `n` down to layer `n - d` (`d ≤ n` steps backward). -/
def dpBackwardLoopTime (inst : RRRSInstance K) (β : K)
    (tables : ∀ i : Fin inst.n, FastGroupArcTable K (inst.m i)) :
    (d : ℕ) → (hd : d ≤ inst.n) → TimeM ℕ (Array (DPVal K inst.maxGroupSize))
  | 0, _ => dpBaseLayerTime inst β
  | d + 1, hd => do
    let nextLayer ← dpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)
    let k := inst.n - (d + 1)
    have hk : k < inst.n := by omega
    dpStepLayerTime inst β k hk (tables ⟨k, hk⟩) nextLayer

/-- Transport a `FastGroupArcTable` along an equality of group indices. -/
private def transportFastTable {inst : RRRSInstance K} {i j : Fin inst.n} (h : i = j)
    (ft : FastGroupArcTable K (inst.m i)) : FastGroupArcTable K (inst.m j) :=
  h ▸ ft

omit [IsStrictOrderedRing K] in
private theorem transportFastTable_lookup {inst : RRRSInstance K} {i j : Fin inst.n} (h : i = j)
    (ft : FastGroupArcTable K (inst.m i)) (tag : GammaTag inst.maxGroupSize) :
    (transportFastTable h ft).lookup ⟨0, inst.hm j⟩ tag =
      h ▸ (ft.lookup ⟨0, inst.hm i⟩ tag) := by
  subst h
  rfl

/-- Compute all `n` `FastGroupArcTable`s for fixed `β` in `O(n m^2)` time. -/
def computeAllGroupTablesLoopTime (inst : RRRSInstance K) (β : K) :
    (k : ℕ) → (hk : k ≤ inst.n) →
      TimeM ℕ (∀ i : Fin k, FastGroupArcTable K (inst.m ⟨i.1, lt_of_lt_of_le i.2 hk⟩))
  | 0, _ => ⟨fun i ↦ Fin.elim0 i, 1⟩
  | k + 1, hk => do
    let prev ← computeAllGroupTablesLoopTime inst β k (Nat.le_of_succ_le hk)
    let tab ← computeGroupArcCostsTime inst ⟨k, hk⟩ β
    let ft ← toFastGroupArcTableTime inst.maxGroupSize tab
    ⟨fun i ↦
      if hi : i.1 < k then prev ⟨i.1, hi⟩
      else
        transportFastTable (Fin.ext (show k = i.1 by omega)) ft, 1⟩

/-- Specification of `computeAllGroupTablesLoopTime`: every table entry matches
`(groupArcCost, groupArcItem)`. -/
private theorem computeAllGroupTablesLoopTime_spec {inst : RRRSInstance K} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (k : ℕ) (hk : k ≤ inst.n) (i : Fin k)
    (tag : GammaTag inst.maxGroupSize) :
    ((computeAllGroupTablesLoopTime inst β k hk).ret i).lookup
        ⟨0, inst.hm ⟨i.1, lt_of_lt_of_le i.2 hk⟩⟩ tag =
      (groupArcCost inst ⟨i.1, lt_of_lt_of_le i.2 hk⟩ β (gammaVal β tag),
       groupArcItem inst ⟨i.1, lt_of_lt_of_le i.2 hk⟩ β (gammaVal β tag)) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [computeAllGroupTablesLoopTime, TimeM.ret_bind]
    split_ifs with hi
    · exact ih (Nat.le_of_succ_le hk) ⟨i.1, hi⟩
    · have hfin : (⟨k, hk⟩ : Fin inst.n) = ⟨i.1, lt_of_lt_of_le i.2 hk⟩ :=
        Fin.ext (by dsimp; omega)
      rw [transportFastTable_lookup hfin]
      have hspec := computeGroupArcCostsTime_spec (inst := inst) (i := ⟨k, hk⟩) hβ tag
      rw [toFastGroupArcTableTime_lookup]
      have hgen : ∀ (q : Fin inst.n) (hq : (⟨k, hk⟩ : Fin inst.n) = q),
          hq ▸ ((computeGroupArcCostsTime inst ⟨k, hk⟩ β).ret.lookup ⟨0, inst.hm ⟨k, hk⟩⟩ tag) =
            (groupArcCost inst q β (gammaVal β tag),
             groupArcItem inst q β (gammaVal β tag)) := by
        intro q hq
        subst hq
        exact hspec
      exact hgen ⟨i.1, lt_of_lt_of_le i.2 hk⟩ hfin

omit [IsStrictOrderedRing K] in
/-- Time bound `O(k * m^2)` for computing the first `k` group arc-cost tables. -/
private theorem computeAllGroupTablesLoopTime_time_le (inst : RRRSInstance K) (β : K)
    (k : ℕ) (hk : k ≤ inst.n) :
    (computeAllGroupTablesLoopTime inst β k hk).time ≤
      k * (17 * (inst.maxGroupSize + 1) ^ 2 + 2) + 1 := by
  induction k with
  | zero => simp [computeAllGroupTablesLoopTime]
  | succ k ih =>
    simp only [computeAllGroupTablesLoopTime, TimeM.time_bind]
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := computeGroupArcCostsTime_time_le inst ⟨k, hk⟩ β
    have h3 : (toFastGroupArcTableTime inst.maxGroupSize
        (computeGroupArcCostsTime inst ⟨k, hk⟩ β).ret).time = inst.maxGroupSize + 1 := rfl
    nlinarith

omit [IsStrictOrderedRing K] in
/-- Time bound `O(|tags|)` for `relaxTagsTime`. -/
private theorem relaxTagsTime_time_le (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k < inst.n)
    (a bIdx : ℕ) (ft : FastGroupArcTable K (inst.m ⟨k, hk⟩))
    (nextLayer : Array (DPVal K inst.maxGroupSize))
    (tags : List (GammaTag inst.maxGroupSize)) (acc : DPVal K inst.maxGroupSize) :
    (relaxTagsTime inst β k hk a bIdx ft nextLayer tags acc).time ≤ tags.length + 1 := by
  induction tags generalizing acc with
  | nil => simp [relaxTagsTime]
  | cons tag rest ih =>
    simp only [relaxTagsTime, List.length_cons]
    exact Nat.add_le_add_right (ih _) 1

/-- Invariant property of a DP layer `arr` at layer `k` (`k ≤ n`). -/
private def IsOptimalDPLayer' (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k ≤ inst.n)
    (arr : Array (DPVal K inst.maxGroupSize)) : Prop :=
  arr.size = (k + 1) * (k * inst.maxGroupSize + 1) ∧
  ∀ (a : ℕ) (ha : a < k + 1) (bIdx : ℕ) (hb : bIdx < k * inst.maxGroupSize + 1),
    let entry := arr.getD (stateIdx inst.maxGroupSize k a bIdx) none
    (∀ c tags, entry = some (c, tags) →
      ValidSuffix inst β k a bIdx hk ha hb tags ∧ c = suffixCost inst β k hk tags) ∧
    (∀ tags, ValidSuffix inst β k a bIdx hk ha hb tags →
      ∃ p, entry = some p ∧ p.1 ≤ suffixCost inst β k hk tags)

omit [IsStrictOrderedRing K] in
/-- Base layer `dpBaseLayerTime` satisfies `IsOptimalDPLayer'` at `k = n`. -/
private theorem dpBaseLayerTime_spec (inst : RRRSInstance K) (β : K) :
    IsOptimalDPLayer' inst β inst.n le_rfl (dpBaseLayerTime inst β).ret := by
  refine ⟨buildArrayTime_size _ _, fun a ha bIdx hb ↦ ?_⟩
  have hlt : stateIdx inst.maxGroupSize inst.n a bIdx <
      (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) := stateIdx_lt ha hb
  have hget : (dpBaseLayerTime inst β).ret.getD
      (stateIdx inst.maxGroupSize inst.n a bIdx) none =
      if (inst.r : K) ≤ vertexLabel inst.r β
          (LayeredVertex.state ⟨inst.n, Nat.lt_succ_self inst.n⟩ ⟨a, ha⟩ ⟨bIdx, hb⟩)
      then some (0, []) else none := by
    dsimp only [dpBaseLayerTime]
    rw [buildArrayTime_getD _ _ _ hlt]
    simp only [stateIdx_div hb, stateIdx_mod hb, vertexLabel_state]
    split_ifs <;> rfl
  rw [hget]
  constructor
  · intro c tags hEq
    split_ifs at hEq with hr
    cases hEq
    refine ⟨⟨by simp, fun t ↦ absurd t.2 (by omega), ?_⟩, ?_⟩
    · simpa [Nat.sub_self] using hr
    · simp [suffixCost]
  · intro tags ⟨hlen, _, hr⟩
    have hlab : (inst.r : K) ≤ vertexLabel inst.r β
        (LayeredVertex.state ⟨inst.n, Nat.lt_succ_self inst.n⟩ ⟨a, ha⟩ ⟨bIdx, hb⟩) := by
      simpa [Nat.sub_self] using hr
    simp only [hlab, ↓reduceIte]
    exact ⟨(0, []), rfl, by simp [suffixCost]⟩

/-- Characterization of `ValidSuffix` under prepending a single tag at layer `k < n`. -/
private theorem validSuffix_cons_iff {inst : RRRSInstance K} {β : K}
    {k a bIdx : ℕ} (hk : k < inst.n) (ha : a < k + 1) (hb : bIdx < k * inst.maxGroupSize + 1)
    (tag : GammaTag inst.maxGroupSize) (rest : List (GammaTag inst.maxGroupSize)) :
    let a' := a + gammaAInc tag
    let bIdx' := bIdx + tagBShift tag
    have ha' : a' < (k + 1) + 1 := by
      cases tag <;> (simp only [a', gammaAInc_zero, gammaAInc_beta, gammaAInc_oneSub]; omega)
    have hb' : bIdx' < (k + 1) * inst.maxGroupSize + 1 := by
      cases tag with
      | zero => simp only [bIdx', tagBShift_zero, Nat.add_mul, one_mul]; omega
      | beta => simp only [bIdx', tagBShift_beta, Nat.add_mul, one_mul]; omega
      | oneSub ℓ => simp only [bIdx', tagBShift_oneSub, Nat.add_mul, one_mul]; have := ℓ.2; omega
    ValidSuffix inst β k a bIdx (Nat.le_of_lt hk) ha hb (tag :: rest) ↔
      IsValidGamma inst ⟨k, hk⟩ (gammaVal β tag) ∧
      ValidSuffix inst β (k + 1) a' bIdx' hk ha' hb' rest := by
  intro a' bIdx' ha' hb'
  have hstep : vertexLabel inst.r β
      (LayeredVertex.state ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨a', ha'⟩ ⟨bIdx', hb'⟩) =
      vertexLabel inst.r β
        (LayeredVertex.state ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ⟨a, ha⟩ ⟨bIdx, hb⟩) +
      gammaVal β tag := by
    rw [← stepState_eq inst.maxGroupSize_pos (i := ⟨k, by omega⟩) hk ⟨a, ha⟩ ⟨bIdx, hb⟩ tag
      ha' hb']
    exact stepState_label inst.maxGroupSize_pos inst.r β (i := ⟨k, by omega⟩) hk ⟨a, ha⟩ ⟨bIdx, hb⟩
      tag
  have hsub : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
  constructor
  · rintro ⟨hlen, hval, hsum⟩
    have hlen_rest : rest.length = inst.n - (k + 1) := by
      simp only [List.length_cons] at hlen; omega
    refine ⟨?_, hlen_rest, ?_, ?_⟩
    · have h0 := hval ⟨0, by omega⟩
      simpa using h0
    · intro t
      have ht := hval ⟨t.1 + 1, by omega⟩
      have hidx : (⟨k + (t.1 + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + t.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hidx] using ht
    · let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hsub
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ] at hsum
      have h0 : (e.symm 0).1 = 0 := rfl
      have hs : ∀ t : Fin (inst.n - (k + 1)), (e.symm t.succ).1 = t.1 + 1 := fun _ ↦ rfl
      simp only [h0, hs, List.getElem_cons_zero, List.getElem_cons_succ] at hsum
      linarith
  · rintro ⟨hvt, hlen_rest, hval_rest, hsum_rest⟩
    have hlen : (tag :: rest).length = inst.n - k := by
      simp only [List.length_cons]; omega
    refine ⟨hlen, ?_, ?_⟩
    · intro t
      rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
      · have hfin : (⟨k + t.1, by omega⟩ : Fin inst.n) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        simp only [ht0, List.getElem_cons_zero]
        simpa [hfin] using hvt
      · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htpos)
        simp only [hs, List.getElem_cons_succ]
        have hfin : (⟨k + (s + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + s, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [hfin] using hval_rest ⟨s, by omega⟩
    · let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hsub
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
      have h0 : (e.symm 0).1 = 0 := rfl
      have hs : ∀ t : Fin (inst.n - (k + 1)), (e.symm t.succ).1 = t.1 + 1 := fun _ ↦ rfl
      simp only [h0, hs, List.getElem_cons_zero, List.getElem_cons_succ]
      linarith

omit [IsStrictOrderedRing K] in
/-- Decomposition of `suffixCost` under prepending a single tag at layer `k < n`. -/
private theorem suffixCost_cons {inst : RRRSInstance K} {β : K} {k : ℕ} (hk : k < inst.n)
    (tag : GammaTag inst.maxGroupSize) (rest : List (GammaTag inst.maxGroupSize)) :
    suffixCost inst β k (Nat.le_of_lt hk) (tag :: rest) =
      groupArcCost inst ⟨k, hk⟩ β (gammaVal β tag) + suffixCost inst β (k + 1) hk rest := by
  have hsub : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
  let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hsub
  unfold suffixCost
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hfin : (⟨k + (e.symm 0).1, by omega⟩ : Fin inst.n) = ⟨k, hk⟩ := Fin.ext (by simp [e])
    have h0 : (e.symm 0).1 = 0 := rfl
    rw [hfin, h0]; rfl
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfin : (⟨k + (e.symm t.succ).1, by omega⟩ : Fin inst.n) = ⟨k + 1 + t.1, by omega⟩ :=
      Fin.ext (by dsimp [e]; omega)
    have hs : (e.symm t.succ).1 = t.1 + 1 := rfl
    rw [hfin, hs]; rfl

/-- Soundness and optimality of `relaxTagsTime` along any list of candidate tags. -/
private theorem relaxTagsTime_spec {inst : RRRSInstance K} {β : K} {k : ℕ} (hk : k < inst.n)
    {a bIdx : ℕ} (ha : a < k + 1) (hb : bIdx < k * inst.maxGroupSize + 1)
    {ft : FastGroupArcTable K (inst.m ⟨k, hk⟩)}
    (hft : ∀ tag : GammaTag inst.maxGroupSize,
      (ft.lookup ⟨0, inst.hm ⟨k, hk⟩⟩ tag).1 = groupArcCost inst ⟨k, hk⟩ β (gammaVal β tag))
    {nextLayer : Array (DPVal K inst.maxGroupSize)}
    (hnext : IsOptimalDPLayer' inst β (k + 1) hk nextLayer)
    (candTags : List (GammaTag inst.maxGroupSize)) (acc : DPVal K inst.maxGroupSize)
    (hacc_sound : ∀ c tags, acc = some (c, tags) →
      ValidSuffix inst β k a bIdx (Nat.le_of_lt hk) ha hb tags ∧
      c = suffixCost inst β k (Nat.le_of_lt hk) tags) :
    let res := (relaxTagsTime inst β k hk a bIdx ft nextLayer candTags acc).ret
    (∀ c tags, res = some (c, tags) →
      ValidSuffix inst β k a bIdx (Nat.le_of_lt hk) ha hb tags ∧
      c = suffixCost inst β k (Nat.le_of_lt hk) tags) ∧
    (∀ c0 t0, acc = some (c0, t0) → ∃ p, res = some p ∧ p.1 ≤ c0) ∧
    (∀ tag ∈ candTags, ∀ rest,
      ValidSuffix inst β k a bIdx (Nat.le_of_lt hk) ha hb (tag :: rest) →
      ∃ p, res = some p ∧ p.1 ≤ suffixCost inst β k (Nat.le_of_lt hk) (tag :: rest)) := by
  induction candTags generalizing acc with
  | nil =>
    exact ⟨hacc_sound, fun c0 t0 h0 ↦ ⟨(c0, t0), h0, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons tag restTags ih =>
    simp only [relaxTagsTime]
    let a' := a + gammaAInc tag
    let bIdx' := bIdx + tagBShift tag
    have ha' : a' < (k + 1) + 1 := by
      cases tag <;> (simp only [a', gammaAInc_zero, gammaAInc_beta, gammaAInc_oneSub]; omega)
    have hb' : bIdx' < (k + 1) * inst.maxGroupSize + 1 := by
      cases tag with
      | zero => simp only [bIdx', tagBShift_zero, Nat.add_mul, one_mul]; omega
      | beta => simp only [bIdx', tagBShift_beta, Nat.add_mul, one_mul]; omega
      | oneSub ℓ => simp only [bIdx', tagBShift_oneSub, Nat.add_mul, one_mul]; have := ℓ.2; omega
    let nextAcc : DPVal K inst.maxGroupSize :=
      if IsValidGamma inst ⟨k, hk⟩ (gammaVal β tag) then
        match nextLayer.getD (stateIdx inst.maxGroupSize (k + 1) a' bIdx') none with
        | none => acc
        | some (tailCost, tailTags) =>
          optMin acc (some ((ft.lookup ⟨0, inst.hm ⟨k, hk⟩⟩ tag).1 + tailCost, tag :: tailTags))
      else acc
    have hnextAcc_sound : ∀ c tags, nextAcc = some (c, tags) →
        ValidSuffix inst β k a bIdx (Nat.le_of_lt hk) ha hb tags ∧
        c = suffixCost inst β k (Nat.le_of_lt hk) tags := by
      intro c tags hEq
      dsimp only [nextAcc] at hEq
      split_ifs at hEq with hvt
      · cases hlook : nextLayer.getD (stateIdx inst.maxGroupSize (k + 1) a' bIdx') none with
        | none =>
          rw [hlook] at hEq; exact hacc_sound c tags hEq
        | some q =>
          rcases q with ⟨tailCost, tailTags⟩
          rw [hlook] at hEq
          rcases optMin_eq_some_or hEq with h1 | h2
          · exact hacc_sound c tags h1
          · cases h2
            obtain ⟨hvalid_tail, hcost_tail⟩ := (hnext.2 a' ha' bIdx' hb').1 tailCost tailTags hlook
            refine ⟨(validSuffix_cons_iff hk ha hb tag tailTags).mpr ⟨hvt, hvalid_tail⟩, ?_⟩
            rw [suffixCost_cons hk, hft tag, hcost_tail]
      · exact hacc_sound c tags hEq
    have hnextAcc_le_acc : ∀ c0 t0, acc = some (c0, t0) → ∃ p, nextAcc = some p ∧ p.1 ≤ c0 := by
      intro c0 t0 h0
      dsimp only [nextAcc]
      split_ifs with hvt
      · cases hlook : nextLayer.getD (stateIdx inst.maxGroupSize (k + 1) a' bIdx') none with
        | none => exact ⟨(c0, t0), h0, le_rfl⟩
        | some q => exact optMin_le_left h0
      · exact ⟨(c0, t0), h0, le_rfl⟩
    have hih := ih nextAcc hnextAcc_sound
    refine ⟨hih.1, ?_, ?_⟩
    · intro c0 t0 h0
      obtain ⟨q, hq, hqle⟩ := hnextAcc_le_acc c0 t0 h0
      obtain ⟨p, hp, hple⟩ := hih.2.1 q.1 q.2 hq
      exact ⟨p, hp, hple.trans hqle⟩
    · intro t ht rest hvalid
      rcases List.mem_cons.mp ht with hteq | hmem
      · subst hteq
        obtain ⟨hvt, hvalid_rest⟩ := (validSuffix_cons_iff hk ha hb t rest).mp hvalid
        obtain ⟨q, hq_eq, hq_le⟩ := (hnext.2 a' ha' bIdx' hb').2 rest hvalid_rest
        have hcand : ∃ p1, nextAcc = some p1 ∧
            p1.1 ≤ suffixCost inst β k (Nat.le_of_lt hk) (t :: rest) := by
          dsimp only [nextAcc]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvt h), hq_eq]
          obtain ⟨p1, hp1, hp1_le⟩ := optMin_le_right
            (x := acc) (c := (ft.lookup ⟨0, inst.hm ⟨k, hk⟩⟩ t).1 + q.1)
            (a := t :: q.2) rfl
          refine ⟨p1, hp1, ?_⟩
          rw [suffixCost_cons hk, ← hft t]
          linarith
        obtain ⟨p1, hp1, hp1_le⟩ := hcand
        obtain ⟨p, hp, hp_le⟩ := hih.2.1 p1.1 p1.2 hp1
        exact ⟨p, hp, hp_le.trans hp1_le⟩
      · exact hih.2.2 t hmem rest hvalid

/-- `dpStepLayerTime` preserves `IsOptimalDPLayer'`. -/
private theorem dpStepLayerTime_spec {inst : RRRSInstance K} {β : K} {k : ℕ} (hk : k < inst.n)
    {ft : FastGroupArcTable K (inst.m ⟨k, hk⟩)}
    (hft : ∀ tag : GammaTag inst.maxGroupSize,
      (ft.lookup ⟨0, inst.hm ⟨k, hk⟩⟩ tag).1 = groupArcCost inst ⟨k, hk⟩ β (gammaVal β tag))
    {nextLayer : Array (DPVal K inst.maxGroupSize)}
    (hnext : IsOptimalDPLayer' inst β (k + 1) hk nextLayer) :
    IsOptimalDPLayer' inst β k (Nat.le_of_lt hk)
      (dpStepLayerTime inst β k hk ft nextLayer).ret := by
  refine ⟨buildArrayTime_size _ _, fun a ha bIdx hb ↦ ?_⟩
  have hlt : stateIdx inst.maxGroupSize k a bIdx <
      (k + 1) * (k * inst.maxGroupSize + 1) := stateIdx_lt ha hb
  have hget : (dpStepLayerTime inst β k hk ft nextLayer).ret.getD
      (stateIdx inst.maxGroupSize k a bIdx) none =
      (relaxTagsTime inst β k hk a bIdx ft nextLayer
        (allGammaTags inst.maxGroupSize) none).ret := by
    dsimp only [dpStepLayerTime]
    rw [buildArrayTime_getD _ _ _ hlt]
    simp only [stateIdx_div hb, stateIdx_mod hb]
  rw [hget]
  have hrel := relaxTagsTime_spec hk ha hb hft hnext (allGammaTags inst.maxGroupSize) none
    (fun _ _ h ↦ by cases h)
  refine ⟨hrel.1, fun tags hvalid ↦ ?_⟩
  cases tags with
  | nil =>
    obtain ⟨hlen, _, _⟩ := hvalid
    simp only [List.length_nil] at hlen
    omega
  | cons tag rest =>
    exact hrel.2.2 tag (mem_allGammaTags tag) rest hvalid

/-- `dpBackwardLoopTime` computes an optimal DP array at layer `n - d`. -/
private theorem dpBackwardLoopTime_spec {inst : RRRSInstance K} {β : K}
    {tables : ∀ i : Fin inst.n, FastGroupArcTable K (inst.m i)}
    (htables : ∀ (i : Fin inst.n) (tag : GammaTag inst.maxGroupSize),
      (tables i).lookup ⟨0, inst.hm i⟩ tag =
        (groupArcCost inst i β (gammaVal β tag), groupArcItem inst i β (gammaVal β tag)))
    (d : ℕ) (hd : d ≤ inst.n) :
    IsOptimalDPLayer' inst β (inst.n - d) (Nat.sub_le inst.n d)
      (dpBackwardLoopTime inst β tables d hd).ret := by
  induction d with
  | zero =>
    simpa [dpBackwardLoopTime] using dpBaseLayerTime_spec inst β
  | succ d ih =>
    simp only [dpBackwardLoopTime, TimeM.ret_bind]
    have hprev := ih (Nat.le_of_succ_le hd)
    have hk : inst.n - (d + 1) < inst.n := by omega
    have hsucc : inst.n - (d + 1) + 1 = inst.n - d := by omega
    have hprev' : IsOptimalDPLayer' inst β (inst.n - (d + 1) + 1) hk
        (dpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret := by
      simpa [hsucc] using hprev
    exact dpStepLayerTime_spec hk (fun tag ↦ congrArg Prod.fst (htables ⟨inst.n - (d + 1), hk⟩ tag))
      hprev'

omit [IsStrictOrderedRing K] in
/-- Time bound `O(d * n^2 * m^2)` for `dpBackwardLoopTime`. -/
private theorem dpBackwardLoopTime_time_le (inst : RRRSInstance K) (β : K)
    (tables : ∀ i : Fin inst.n, FastGroupArcTable K (inst.m i)) (d : ℕ) (hd : d ≤ inst.n) :
    (dpBackwardLoopTime inst β tables d hd).time ≤
      (d + 1) * ((inst.n + 1) * (inst.n * inst.maxGroupSize + 1) *
        (inst.maxGroupSize + 5) + 2) := by
  induction d with
  | zero =>
    simp only [dpBackwardLoopTime, dpBaseLayerTime]
    have h := buildArrayTime_time_le ((inst.n + 1) * (inst.n * inst.maxGroupSize + 1))
      (fun idx ↦
        let w := inst.n * inst.maxGroupSize + 1
        let a := idx.1 / w
        let bIdx := idx.1 % w
        let lab : K := (a : K) + (((bIdx : ℤ) - ((inst.n * (inst.maxGroupSize - 1) : ℕ) : ℤ) :
          ℤ) : K) * β
        if (inst.r : K) ≤ lab then (⟨some (0, []), 1⟩ : TimeM ℕ (DPVal K inst.maxGroupSize))
        else ⟨none, 1⟩)
      1 (fun idx ↦ by dsimp only; split_ifs <;> exact le_rfl)
    have h3 : (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) * (1 + 2) ≤
        (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) * (inst.maxGroupSize + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    exact h.trans (by omega)
  | succ d ih =>
    simp only [dpBackwardLoopTime, TimeM.time_bind]
    have h1 := ih (Nat.le_of_succ_le hd)
    let k := inst.n - (d + 1)
    have hk : k < inst.n := by omega
    have hstep : (dpStepLayerTime inst β k hk (tables ⟨k, hk⟩)
        (dpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret).time ≤
        ((k + 1) * (k * inst.maxGroupSize + 1)) * (inst.maxGroupSize + 5) + 2 := by
      simp only [dpStepLayerTime]
      have h := buildArrayTime_time_le ((k + 1) * (k * inst.maxGroupSize + 1))
        (fun idx ↦
          let w := k * inst.maxGroupSize + 1
          relaxTagsTime inst β k hk (idx.1 / w) (idx.1 % w) (tables ⟨k, hk⟩)
            (dpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret
            (allGammaTags inst.maxGroupSize) none)
        (inst.maxGroupSize + 3) (fun idx ↦ by
          have hr := relaxTagsTime_time_le inst β k hk (idx.1 / (k * inst.maxGroupSize + 1))
            (idx.1 % (k * inst.maxGroupSize + 1)) (tables ⟨k, hk⟩)
            (dpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret
            (allGammaTags inst.maxGroupSize) none
          rw [allGammaTags_length] at hr
          exact hr)
      exact h
    have hk_le : (k + 1) * (k * inst.maxGroupSize + 1) ≤
        (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) := by
      have hkle : k ≤ inst.n := Nat.le_of_lt hk
      exact Nat.mul_le_mul (Nat.add_le_add_right hkle 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hkle) 1)
    have hmul : (k + 1) * (k * inst.maxGroupSize + 1) * (inst.maxGroupSize + 5) ≤
        (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) * (inst.maxGroupSize + 5) :=
      Nat.mul_le_mul_right _ hk_le
    nlinarith

/-- Solve the inner layered-graph shortest path problem for a single fixed `β ∈ [0, 1]`,
returning `some (c^\beta + βΓ, σ)` when an `s-t` path exists in `G^\beta`, in `O(n^3 m^2)` time. -/
def dpSolveForBetaTime (inst : RRRSInstance K) (β : K) :
    TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))) :=
  do
    let tables ← computeAllGroupTablesLoopTime inst β inst.n le_rfl
    let layer0 ← dpBackwardLoopTime inst β tables inst.n le_rfl
    match layer0.getD 0 none with
    | none => ⟨none, 1⟩
    | some (pathC, tags) =>
      let σ : ∀ i : Fin inst.n, Fin (inst.m i) := fun i ↦
        ((tables i).lookup ⟨0, inst.hm i⟩ (tags.getD i.1 GammaTag.zero)).2
      ⟨some (pathC + β * inst.gamma, σ), inst.n + 1⟩

/-- Correctness of `dpSolveForBetaTime`:
1. Any returned `some (val, σ)` yields a feasible MIP solution `(choiceToVec inst σ, y, α, β)`
   of exact cost `val`.
2. For any `s-t` path `p` in `G^\beta`, `dpSolveForBetaTime` returns `some (val, σ)` with
   `val ≤ pathCost inst β p + β * inst.gamma`. -/
theorem dpSolveForBetaTime_spec {inst : RRRSInstance K} {β : K} (hβ : 0 ≤ β ∧ β ≤ 1) :
    (∀ val σ, (dpSolveForBetaTime inst β).ret = some (val, σ) →
      ∃ y α, MipFeasible inst (choiceToVec inst σ) y α β ∧
        mipObj inst (choiceToVec inst σ) y α β = val) ∧
    (∀ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
        (layeredSink inst.n inst.maxGroupSize),
      ∃ val σ, (dpSolveForBetaTime inst β).ret = some (val, σ) ∧
        val ≤ pathCost inst β p + β * inst.gamma) := by
  have htables := computeAllGroupTablesLoopTime_spec (inst := inst) hβ inst.n le_rfl
  set tables := (computeAllGroupTablesLoopTime inst β inst.n le_rfl).ret
  have hdp := dpBackwardLoopTime_spec (inst := inst) (β := β) (tables := tables) htables
    inst.n le_rfl
  have hdp0 : IsOptimalDPLayer' inst β 0 (Nat.zero_le inst.n)
      (dpBackwardLoopTime inst β tables inst.n le_rfl).ret := by
    simpa [Nat.sub_self] using hdp
  have h0 := hdp0.2 0 (Nat.zero_lt_succ 0) 0 (by simp)
  have hidx0 : stateIdx inst.maxGroupSize 0 0 0 = 0 := by simp [stateIdx]
  rw [hidx0] at h0
  set layer0 := (dpBackwardLoopTime inst β tables inst.n le_rfl).ret
  constructor
  · intro val σ hret
    simp only [dpSolveForBetaTime, TimeM.ret_bind] at hret
    cases hget : layer0.getD 0 none with
    | none =>
      simp only [layer0] at hget
      rw [hget] at hret
      cases hret
    | some q =>
      rcases q with ⟨pathC, tags⟩
      have hget' : (dpBackwardLoopTime inst β
          (computeAllGroupTablesLoopTime inst β inst.n le_rfl).ret inst.n le_rfl).ret.getD 0 none =
          some (pathC, tags) := hget
      rw [hget'] at hret
      simp only at hret
      cases hret
      obtain ⟨⟨hlen, hval_t, hsum_t⟩, hcost_eq⟩ := h0.1 pathC tags hget
      let tagFn : Fin inst.n → GammaTag inst.maxGroupSize := fun i ↦
        tags.getD i.1 GammaTag.zero
      have htag_get : ∀ i : Fin inst.n, tagFn i = tags[i.1]'(by omega) := fun i ↦ by
        simp only [tagFn]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < tags.length),
          Option.getD_some]
      have hvalid_fn : ∀ i : Fin inst.n, IsValidGamma inst i (gammaVal β (tagFn i)) := fun i ↦ by
        rw [htag_get i]
        simpa using hval_t ⟨i.1, by omega⟩
      have hsum_fn : (inst.r : K) ≤ ∑ i : Fin inst.n, gammaVal β (tagFn i) := by
        have hlab0 : vertexLabel (m := inst.maxGroupSize) inst.r β
            (LayeredVertex.state ⟨0, Nat.zero_lt_succ inst.n⟩ ⟨0, Nat.zero_lt_succ 0⟩
              ⟨0, by simp⟩) = 0 := by
          rw [vertexLabel_state]; simp
        rw [hlab0, zero_add] at hsum_t
        let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
        rw [← Equiv.sum_comp e.symm] at hsum_t
        have hsum_eq : ∑ i : Fin inst.n, gammaVal β (tags[(e.symm i).1]'(by omega)) =
            ∑ i : Fin inst.n, gammaVal β (tagFn i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [htag_get i]; rfl
        rwa [hsum_eq] at hsum_t
      have hcost_fn : pathC = ∑ i : Fin inst.n, groupArcCost inst i β (gammaVal β (tagFn i)) := by
        rw [hcost_eq]; unfold suffixCost
        let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [tagFn, e]
      have hσ_eq : (fun i : Fin inst.n ↦
          ((tables i).lookup ⟨0, inst.hm i⟩ (tags.getD i.1 GammaTag.zero)).2) =
          fun i : Fin inst.n ↦ groupArcItem inst i β (gammaVal β (tagFn i)) := by
        funext i
        exact congrArg Prod.snd (htables i (tagFn i))
      rw [hσ_eq]
      have hlocal : ∀ i : Fin inst.n, ∃ y_i α_i,
          SubproblemFeasible inst i β (groupArcItem inst i β (gammaVal β (tagFn i)))
            (gammaVal β (tagFn i)) y_i α_i ∧
          inst.C i (groupArcItem inst i β (gammaVal β (tagFn i))) + subproblemObj inst i y_i α_i =
            groupArcCost inst i β (gammaVal β (tagFn i)) :=
        fun i ↦ (groupArcCost_spec hβ (hvalid_fn i)).1
      choose yLoc αLoc hfeasLoc hobjLoc using hlocal
      let σ' := fun i : Fin inst.n ↦ groupArcItem inst i β (gammaVal β (tagFn i))
      refine ⟨fun q ↦ yLoc q.1 q.2, fun q ↦ αLoc q.1 q.2, ?_, ?_⟩
      · rw [mipFeasible_iff]
        refine ⟨choiceToVec_mem_firstStageSet inst σ',
          fun i ↦ (subproblemFeasible_iff.mp (hfeasLoc i)).1, ?_,
          fun ⟨i, j⟩ ↦ ⟨(subproblemFeasible_iff.mp (hfeasLoc i)).2.2.1 j,
            by linarith [(subproblemFeasible_iff.mp (hfeasLoc i)).2.1 j]⟩,
          fun ⟨i, j⟩ ↦ (subproblemFeasible_iff.mp (hfeasLoc i)).2.2.2.1 j, hβ.1⟩
        rw [overlap_choiceToVec]
        have hy_eq : ∀ i : Fin inst.n, yLoc i (σ' i) = gammaVal β (tagFn i) := fun i ↦
          (subproblemFeasible_iff.mp (hfeasLoc i)).2.2.2.2
        have hsum_eq : ∑ i : Fin inst.n, yLoc i (σ' i) = ∑ i : Fin inst.n, gammaVal β (tagFn i) :=
          Finset.sum_congr rfl fun i _ ↦ hy_eq i
        rw [← hsum_eq] at hsum_fn
        exact hsum_fn
      · rw [mipObj_eq, hcost_fn]
        have h1 : itemDot inst (firstStageCostVec inst) (choiceToVec inst σ') =
            ∑ i : Fin inst.n, inst.C i (σ' i) := by
          simp only [itemDot_eq_sum, Fintype.sum_sigma, firstStageCostVec_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (σ' i)]
          · simp [choiceToVec_apply]
          · intro j _ hne; simp [choiceToVec_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : itemDot inst (nomCostVec inst) (fun q ↦ yLoc q.1 q.2) +
            itemDot inst (devVec inst) (fun q ↦ αLoc q.1 q.2) =
            ∑ i : Fin inst.n, subproblemObj inst i (yLoc i) (αLoc i) := by
          simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, devVec_apply,
            subproblemObj_eq, Finset.sum_add_distrib]
        have h3 : ∑ i : Fin inst.n, (inst.C i (σ' i) + subproblemObj inst i (yLoc i) (αLoc i)) =
            ∑ i : Fin inst.n, groupArcCost inst i β (gammaVal β (tagFn i)) :=
          Finset.sum_congr rfl fun i _ ↦ hobjLoc i
        rw [Finset.sum_add_distrib] at h3
        linarith
  · intro p
    obtain ⟨tagsFn, hvalid, hsum, hpcost⟩ := valid_tags_of_path inst β p
    let tagsList : List (GammaTag inst.maxGroupSize) :=
      (List.finRange inst.n).map tagsFn
    have hlen : tagsList.length = inst.n - 0 := by simp [tagsList]
    have hvalid_suf : ValidSuffix inst β 0 0 0 (Nat.zero_le inst.n)
        (Nat.zero_lt_succ 0) (by simp) tagsList := by
      refine ⟨hlen, fun t ↦ ?_, ?_⟩
      · have hfin : (⟨0 + t.1, by omega⟩ : Fin inst.n) = ⟨t.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [tagsList, List.getElem_map, List.getElem_finRange, hfin]
        exact hvalid ⟨t.1, by omega⟩
      · have hlab0 : vertexLabel (m := inst.maxGroupSize) inst.r β
            (LayeredVertex.state ⟨0, Nat.zero_lt_succ inst.n⟩ ⟨0, Nat.zero_lt_succ 0⟩
              ⟨0, by simp⟩) = 0 := by
          rw [vertexLabel_state]; simp
        rw [hlab0, zero_add]
        let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
        rw [← Equiv.sum_comp e.symm]
        have hsum_eq : ∑ i : Fin inst.n, gammaVal β (tagsList[(e.symm i).1]'(by omega)) =
            ∑ i : Fin inst.n, gammaVal β (tagsFn i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [tagsList, List.getElem_map, List.getElem_finRange]
            rfl
        rw [hsum_eq]
        exact hsum
    obtain ⟨q, hq_eq, hq_le⟩ := h0.2 tagsList hvalid_suf
    have hsuf_eq : suffixCost inst β 0 (Nat.zero_le inst.n) tagsList = pathCost inst β p := by
      rw [hpcost]; unfold suffixCost
      let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfin : (⟨0 + (e.symm i).1, by omega⟩ : Fin inst.n) = i := Fin.ext (by simp [e])
      have hgd : tagsList.getD (e.symm i).1 GammaTag.zero = tagsFn i := by
        simp only [tagsList, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (show (e.symm i).1 < (List.finRange inst.n).length by
            simp [e]), Option.map_some, Option.getD_some, List.getElem_finRange]
        rfl
      rw [hfin, hgd]
    refine ⟨q.1 + β * inst.gamma,
      fun i ↦ ((tables i).lookup ⟨0, inst.hm i⟩ (q.2.getD i.1 GammaTag.zero)).2, ?_, ?_⟩
    · simp only [dpSolveForBetaTime, TimeM.ret_bind]
      have hq_eq' : (dpBackwardLoopTime inst β
          (computeAllGroupTablesLoopTime inst β inst.n le_rfl).ret inst.n le_rfl).ret.getD 0 none =
          some q := hq_eq
      rw [hq_eq']
    · linarith

omit [IsStrictOrderedRing K] in
/-- Cubic-quadratic `O(n^3 m^2)` arithmetic operation bound per candidate `β` (`main.tex:443`). -/
theorem dpSolveForBetaTime_time_le (inst : RRRSInstance K) (β : K) :
    (dpSolveForBetaTime inst β).time ≤
      26 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 := by
  simp only [dpSolveForBetaTime, TimeM.time_bind]
  set tables := (computeAllGroupTablesLoopTime inst β inst.n le_rfl).ret
  have h1 := computeAllGroupTablesLoopTime_time_le inst β inst.n le_rfl
  have h2 := dpBackwardLoopTime_time_le inst β tables inst.n le_rfl
  set layer0 := (dpBackwardLoopTime inst β tables inst.n le_rfl).ret
  have h3 : (match layer0.getD 0 none with
      | none => (⟨none, 1⟩ :
          TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i))))).time
      | some (pathC, tags) =>
        (⟨some (pathC + β * inst.gamma,
            fun i ↦ ((tables i).lookup ⟨0, inst.hm i⟩ (tags.getD i.1 GammaTag.zero)).2),
          inst.n + 1⟩ : TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i))))).time) ≤
        inst.n + 1 := by
    cases layer0.getD 0 none with
    | none => dsimp only; omega
    | some q => rcases q with ⟨pathC, tags⟩; dsimp only; exact le_rfl
  have h3' : (match layer0.getD 0 none with
      | none => (⟨none, 1⟩ :
          TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))))
      | some (pathC, tags) =>
        ⟨some (pathC + β * inst.gamma,
            fun i ↦ ((tables i).lookup ⟨0, inst.hm i⟩ (tags.getD i.1 GammaTag.zero)).2),
          inst.n + 1⟩).time ≤ inst.n + 1 := by
    cases hget : layer0.getD 0 none with
    | none => dsimp only; omega
    | some q => rcases q with ⟨pathC, tags⟩; dsimp only; exact le_rfl
  have hnm : inst.n * inst.maxGroupSize + 1 ≤ (inst.n + 1) * (inst.maxGroupSize + 1) := by
    nlinarith
  have h5 : inst.maxGroupSize + 5 ≤ 5 * (inst.maxGroupSize + 1) := by omega
  have hprod : (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) * (inst.maxGroupSize + 5) ≤
      5 * (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) ^ 2 := by
    have ha := Nat.mul_le_mul_left (inst.n + 1) hnm
    have hb := Nat.mul_le_mul ha h5
    nlinarith
  have hdp_bound : (inst.n + 1) * ((inst.n + 1) * (inst.n * inst.maxGroupSize + 1) *
      (inst.maxGroupSize + 5) + 2) ≤
      7 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 := by
    have hpos : 0 < (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) ^ 2 := by positivity
    have h2le : 2 ≤ 2 * (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) ^ 2 := by nlinarith
    have hsum : (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) * (inst.maxGroupSize + 5) + 2 ≤
        7 * (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_left (inst.n + 1) hsum
    nlinarith
  have htab_bound : inst.n * (17 * (inst.maxGroupSize + 1) ^ 2 + 2) + 1 ≤
      18 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 := by
    have h1n : 1 ≤ (inst.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hm1 : 1 ≤ (inst.maxGroupSize + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have ha : 17 * (inst.maxGroupSize + 1) ^ 2 + 2 ≤ 19 * (inst.maxGroupSize + 1) ^ 2 := by
      nlinarith
    have hb : inst.n * (17 * (inst.maxGroupSize + 1) ^ 2 + 2) ≤
        19 * inst.n * (inst.maxGroupSize + 1) ^ 2 := by
      have := Nat.mul_le_mul_left inst.n ha; nlinarith
    have hc : 19 * inst.n + 1 ≤ 18 * (inst.n + 1) ^ 3 := by
      have : (inst.n + 1) ^ 3 = inst.n ^ 3 + 3 * inst.n ^ 2 + 3 * inst.n + 1 := by ring
      nlinarith
    have hd : (19 * inst.n + 1) * (inst.maxGroupSize + 1) ^ 2 ≤
        18 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 := by
      have := Nat.mul_le_mul_right ((inst.maxGroupSize + 1) ^ 2) hc; nlinarith
    nlinarith
  have hn_bound : inst.n + 1 ≤ (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 := by
    have hpos : 1 ≤ (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) ^ 2 :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
    have := Nat.mul_le_mul_left (inst.n + 1) hpos
    nlinarith
  nlinarith

end BackwardDP

section CompleteAlgorithm

open Cslib.Algorithms.Lean

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Iterate `dpSolveForBetaTime` over a list of candidate `β` values, keeping the minimum-cost
solution `(val, σ)`. -/
def sweepBetaListTime (inst : RRRSInstance K) :
    List K → Option (K × (∀ i : Fin inst.n, Fin (inst.m i))) →
      TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i))))
  | [], acc => ⟨acc, 1⟩
  | β :: rest, acc => do
    let cand ← dpSolveForBetaTime inst β
    sweepBetaListTime inst rest (optMin acc cand)

/-- Correctness invariant of `sweepBetaListTime`. -/
private theorem sweepBetaListTime_spec (inst : RRRSInstance K) (betas : List K)
    (hbounds : ∀ β ∈ betas, 0 ≤ β ∧ β ≤ 1)
    (acc : Option (K × (∀ i : Fin inst.n, Fin (inst.m i))))
    (hacc : ∀ val σ, acc = some (val, σ) →
      ∃ y α β, MipFeasible inst (choiceToVec inst σ) y α β ∧
        mipObj inst (choiceToVec inst σ) y α β = val) :
    let res := (sweepBetaListTime inst betas acc).ret
    (∀ val σ, res = some (val, σ) →
      ∃ y α β, MipFeasible inst (choiceToVec inst σ) y α β ∧
        mipObj inst (choiceToVec inst σ) y α β = val) ∧
    (∀ val0 σ0, acc = some (val0, σ0) → ∃ p, res = some p ∧ p.1 ≤ val0) ∧
    (∀ β ∈ betas, ∀ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
        (layeredSink inst.n inst.maxGroupSize),
      ∃ q, res = some q ∧ q.1 ≤ pathCost inst β p + β * inst.gamma) := by
  induction betas generalizing acc with
  | nil =>
    exact ⟨hacc, fun val0 σ0 h0 ↦ ⟨(val0, σ0), h0, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons β rest ih =>
    simp only [sweepBetaListTime, TimeM.ret_bind]
    have hβ := hbounds β (List.mem_cons_self ..)
    have hsp := dpSolveForBetaTime_spec (inst := inst) hβ
    set cand := (dpSolveForBetaTime inst β).ret
    have hacc' : ∀ val σ, optMin acc cand = some (val, σ) →
        ∃ y α β', MipFeasible inst (choiceToVec inst σ) y α β' ∧
          mipObj inst (choiceToVec inst σ) y α β' = val := by
      intro val σ hEq
      rcases optMin_eq_some_or hEq with h1 | h2
      · exact hacc val σ h1
      · obtain ⟨y, α, hf, ho⟩ := hsp.1 val σ h2
        exact ⟨y, α, β, hf, ho⟩
    have hih := ih (fun b hb ↦ hbounds b (List.mem_cons_of_mem β hb)) (optMin acc cand) hacc'
    refine ⟨hih.1, ?_, ?_⟩
    · intro val0 σ0 h0
      obtain ⟨p1, hp1, hp1le⟩ := optMin_le_left (y := cand) h0
      obtain ⟨p, hp, hple⟩ := hih.2.1 p1.1 p1.2 hp1
      exact ⟨p, hp, hple.trans hp1le⟩
    · intro b hb p
      rcases List.mem_cons.mp hb with rfl | hmem
      · obtain ⟨val, σ, hcand_eq, hle⟩ := hsp.2 p
        obtain ⟨p1, hp1, hp1le⟩ := optMin_le_right (x := acc) hcand_eq
        obtain ⟨q, hq, hqle⟩ := hih.2.1 p1.1 p1.2 hp1
        exact ⟨q, hq, hqle.trans (hp1le.trans hle)⟩
      · exact hih.2.2 b hmem p

omit [IsStrictOrderedRing K] in
/-- Time bound for `sweepBetaListTime`. -/
private theorem sweepBetaListTime_time_le (inst : RRRSInstance K) (betas : List K)
    (acc : Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))) :
    (sweepBetaListTime inst betas acc).time ≤
      betas.length * (26 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2) + 1 := by
  induction betas generalizing acc with
  | nil => simp [sweepBetaListTime]
  | cons β rest ih =>
    simp only [sweepBetaListTime, TimeM.time_bind, List.length_cons]
    have h1 := dpSolveForBetaTime_time_le inst β
    have h2 := ih (optMin acc (dpSolveForBetaTime inst β).ret)
    nlinarith

/-- Complete strongly polynomial-time RR-RS algorithm (`main.tex:435--446`), returning an optimal
first-stage vector `x* ∈ X` and its exact optimal objective value `v*` in `O(n^5 m^3)` arithmetic
operations. -/
def solveRRRSTime (inst : RRRSInstance K) : TimeM ℕ ((ItemIdx inst → K) × K) :=
  do
    let best ← sweepBetaListTime inst (betaCandidates inst.n inst.maxGroupSize inst.r) none
    match best with
    | none => ⟨(choiceToVec inst fun i ↦ ⟨0, inst.hm i⟩, 0), 1⟩
    | some (v, σ) => ⟨(choiceToVec inst σ, v), 1⟩

/-- Exact optimality of `solveRRRSTime`: for every `RRRSInstance K`, `(solveRRRSTime inst).ret`
is an optimal first-stage solution and exact optimal value of RR-RS. -/
theorem solveRRRSTime_optimal (inst : RRRSInstance K) :
    IsOptimalRRRS inst (solveRRRSTime inst).ret.1 (solveRRRSTime inst).ret.2 := by
  obtain ⟨vStar, hvRRRS, hvMip⟩ := rrrr_eq_mip_min_aux inst
  have hsw := sweepBetaListTime_spec inst (betaCandidates inst.n inst.maxGroupSize inst.r)
    (fun _ hb ↦ mem_betaCandidates_bounds hb) none (fun _ _ h ↦ by cases h)
  obtain ⟨x0, y0, α0, β0, hfeas0, hobj0⟩ := hvMip.1
  have hex_path : ∃ β ∈ betaCandidates inst.n inst.maxGroupSize inst.r,
      ∃ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
          (layeredSink inst.n inst.maxGroupSize),
        pathCost inst β p + β * inst.gamma ≤ vStar :=
    (lsp_iff_exists_beta inst vStar).mp ⟨x0, y0, α0, β0, hfeas0, le_of_eq hobj0.symm⟩
  obtain ⟨β_opt, hβ_mem, p_opt, hp_le⟩ := hex_path
  obtain ⟨q, hq_eq, hq_le⟩ := hsw.2.2 β_opt hβ_mem p_opt
  have hret_eq : (solveRRRSTime inst).ret = (choiceToVec inst q.2, q.1) := by
    simp only [solveRRRSTime, TimeM.ret_bind, hq_eq]
  rw [hret_eq]
  obtain ⟨y, α, β, hfeas, hobj⟩ := hsw.1 q.1 q.2 hq_eq
  have hq_ge : vStar ≤ q.1 := hvMip.2 ⟨choiceToVec inst q.2, y, α, β, hfeas, hobj.symm⟩
  have hq_val : q.1 = vStar := le_antisymm (hq_le.trans hp_le) hq_ge
  have hx_mem : choiceToVec inst q.2 ∈ firstStageSet inst := choiceToVec_mem_firstStageSet inst q.2
  obtain ⟨adv, hadv, hLP, _, _⟩ := adversarial_eq_minimax_and_lp hx_mem
  have hmem_poly : advPack y α β ∈ advPolyhedron inst (choiceToVec inst q.2) :=
    (mipFeasible_iff_advPolyhedron.mp hfeas).2
  have hadv_le : adv ≤ advRecourseObj inst (advPack y α β) :=
    hLP.2 ⟨advPack y α β, hmem_poly, rfl⟩
  have htot_le : itemDot inst (firstStageCostVec inst) (choiceToVec inst q.2) + adv ≤ vStar := by
    have hm := mipObj_eq_add_advRecourseObj inst (choiceToVec inst q.2) y α β
    linarith
  have htot_ge : vStar ≤ itemDot inst (firstStageCostVec inst) (choiceToVec inst q.2) + adv :=
    (isRRRSVal_iff.mp hvRRRS).2 ⟨choiceToVec inst q.2, hx_mem, adv, hadv, rfl⟩
  rw [isOptimalRRRS_iff]
  refine ⟨hx_mem, adv, hadv, ?_, hq_val ▸ hvRRRS⟩
  linarith
where
  rrrr_eq_mip_min_aux (inst : RRRSInstance K) :
      ∃ v : K, IsRRRSVal inst v ∧
        IsLeast {w | ∃ x y α β, MipFeasible inst x y α β ∧ w = mipObj inst x y α β} v :=
    rrrs_eq_mip_min inst

omit [IsStrictOrderedRing K] in
/-- Strongly polynomial `O(n^5 m^3)` arithmetic operation bound for `solveRRRSTime`
(`main.tex:445`), completely independent of cost magnitudes `C, cNom, delta, gamma`. -/
theorem solveRRRSTime_time_le (inst : RRRSInstance K) :
    (solveRRRSTime inst).time ≤ 55 * (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3 := by
  simp only [solveRRRSTime, TimeM.time_bind]
  have hsw := sweepBetaListTime_time_le inst (betaCandidates inst.n inst.maxGroupSize inst.r) none
  have hblen := betaCandidates_length_le (K := K) inst.n inst.maxGroupSize inst.r
  have hblen2 : (betaCandidates (K := K) inst.n inst.maxGroupSize inst.r).length ≤
      2 * (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) := by
    have hnm : inst.n * inst.maxGroupSize + 1 ≤ (inst.n + 1) * (inst.maxGroupSize + 1) := by
      nlinarith
    have hm_le : inst.maxGroupSize + 1 ≤ (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) := by
      have hpos : 0 < (inst.n + 1) ^ 2 := by positivity
      nlinarith
    have hmul : (inst.n + 1) * (inst.n * inst.maxGroupSize + 1) ≤
        (inst.n + 1) ^ 2 * (inst.maxGroupSize + 1) := by
      have := Nat.mul_le_mul_left (inst.n + 1) hnm
      nlinarith
    nlinarith
  have htail : (match (sweepBetaListTime inst (betaCandidates inst.n inst.maxGroupSize inst.r)
      none).ret with
    | none => (⟨(choiceToVec inst fun i ↦ ⟨0, inst.hm i⟩, 0), 1⟩ :
        TimeM ℕ ((ItemIdx inst → K) × K))
    | some (v, σ) => (⟨(choiceToVec inst σ, v), 1⟩ :
        TimeM ℕ ((ItemIdx inst → K) × K))).time ≤ 1 := by
    cases (sweepBetaListTime inst (betaCandidates inst.n inst.maxGroupSize inst.r) none).ret <;>
      exact le_rfl
  have hprod : (betaCandidates (K := K) inst.n inst.maxGroupSize inst.r).length *
      (26 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2) ≤
      52 * (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3 := by
    have := Nat.mul_le_mul_right (26 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2) hblen2
    nlinarith
  have hpos : 1 ≤ (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3 :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have h2le : 2 ≤ 3 * (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3 := by nlinarith
  nlinarith

/-- General three-level RR-RS optimality specification parameterized by an arbitrary recovery
neighborhood family `N : (ItemIdx inst → K) → Set (ItemIdx inst → K)`. -/
def IsOptimalRRRSWithNeighborhood (inst : RRRSInstance K)
    (N : (ItemIdx inst → K) → Set (ItemIdx inst → K))
    (x : ItemIdx inst → K) (v : K) : Prop :=
  let isAdv (x' : ItemIdx inst → K) (adv : K) : Prop :=
    IsGreatest {w | ∃ c ∈ uncertaintySet inst,
      IsLeast ((fun y ↦ itemDot inst c y) '' N x') w} adv
  x ∈ firstStageSet inst ∧
  ∃ adv, isAdv x adv ∧
    v = itemDot inst (firstStageCostVec inst) x + adv ∧
    IsLeast {w | ∃ x' ∈ firstStageSet inst, ∃ adv',
      isAdv x' adv' ∧ w = itemDot inst (firstStageCostVec inst) x' + adv'} v

omit [IsStrictOrderedRing K] in
/-- Unfolding `IsOptimalRRRSWithNeighborhood`. -/
theorem isOptimalRRRSWithNeighborhood_iff {inst : RRRSInstance K}
    {N : (ItemIdx inst → K) → Set (ItemIdx inst → K)} {x : ItemIdx inst → K} {v : K} :
    IsOptimalRRRSWithNeighborhood inst N x v ↔
      x ∈ firstStageSet inst ∧
      ∃ adv,
        IsGreatest {w | ∃ c ∈ uncertaintySet inst,
          IsLeast ((fun y ↦ itemDot inst c y) '' N x) w} adv ∧
        v = itemDot inst (firstStageCostVec inst) x + adv ∧
        IsLeast {w | ∃ x' ∈ firstStageSet inst, ∃ adv',
          IsGreatest {u | ∃ c ∈ uncertaintySet inst,
            IsLeast ((fun y ↦ itemDot inst c y) '' N x') u} adv' ∧
          w = itemDot inst (firstStageCostVec inst) x' + adv'} v :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
/-- Equivalence between `IsOptimalRRRSWithNeighborhood` and `IsOptimalRRRS` whenever the
neighborhood `N x` coincides with `neighborhood inst x r'` on `firstStageSet inst`. -/
theorem isOptimalRRRSWithNeighborhood_of_eq {inst : RRRSInstance K} {r' : ℕ} (hr' : r' ≤ inst.n)
    {N : (ItemIdx inst → K) → Set (ItemIdx inst → K)}
    (hN : ∀ x ∈ firstStageSet inst, N x = neighborhood inst x r')
    {x : ItemIdx inst → K} {v : K}
    (hopt : IsOptimalRRRS { inst with r := r', hr := hr' } x v) :
    IsOptimalRRRSWithNeighborhood inst N x v := by
  let inst' : RRRSInstance K := { inst with r := r', hr := hr' }
  have hAdvEq : ∀ x' ∈ firstStageSet inst, ∀ adv,
      IsAdversarialVal inst' x' adv ↔
        IsGreatest {w | ∃ c ∈ uncertaintySet inst,
          IsLeast ((fun y ↦ itemDot inst c y) '' N x') w} adv := by
    intro x' hx' adv
    rw [isAdversarialVal_iff]
    have hset : {w | ∃ c ∈ uncertaintySet inst', IsIncrementalVal inst' x' c w} =
        {w | ∃ c ∈ uncertaintySet inst, IsLeast ((fun y ↦ itemDot inst c y) '' N x') w} := by
      ext w
      simp only [Set.mem_ofPred_eq, isIncrementalVal_iff, inst', uncertaintySet_with_r,
        itemDot_with_r, neighborhood_with_r, hN x' hx']
    rw [hset]
  obtain ⟨hx, adv, hadv, hv, hleast⟩ := isOptimalRRRS_iff.mp hopt
  simp only [firstStageSet_with_r, firstStageCostVec_with_r, itemDot_with_r] at hx hv
  refine ⟨hx, adv, (hAdvEq x hx adv).mp hadv, hv, ?_⟩
  have hleast' := isRRRSVal_iff.mp hleast
  have hset2 : {w | ∃ x' ∈ firstStageSet inst', ∃ adv',
      IsAdversarialVal inst' x' adv' ∧
      w = itemDot inst' (firstStageCostVec inst') x' + adv'} =
      {w | ∃ x' ∈ firstStageSet inst, ∃ adv',
        IsGreatest {u | ∃ c ∈ uncertaintySet inst,
          IsLeast ((fun y ↦ itemDot inst c y) '' N x') u} adv' ∧
        w = itemDot inst (firstStageCostVec inst) x' + adv'} := by
    ext w
    simp only [Set.mem_ofPred_eq, inst', firstStageSet_with_r, firstStageCostVec_with_r,
      itemDot_with_r]
    constructor
    · rintro ⟨x', hx', adv', ha', hw⟩
      exact ⟨x', hx', adv', (hAdvEq x' hx' adv').mp ha', hw⟩
    · rintro ⟨x', hx', adv', ha', hw⟩
      exact ⟨x', hx', adv', (hAdvEq x' hx' adv').mpr ha', hw⟩
  rwa [← hset2]

/-- **Theorem 1 (`main.tex:447--450`)**: Strongly polynomial-time (`O(n^5 m^3)` arithmetic
operations) exact algorithm for the RR-RS problem under all three recovery neighborhoods:
1. Element-inclusion neighborhood `inclusionNeighborhood inst · k` (`r = n - k`),
2. Element-exclusion neighborhood `exclusionNeighborhood inst · k` (`r = n - k`),
3. Element-symmetric-difference neighborhood `symmDiffNeighborhood inst · k` (`r = n - ⌊k/2⌋`).
(For polynomial Turing-machine bit complexity on rational inputs `ℚ`, see `PolyTime.lean`.) -/
theorem theorem_strongly_poly_rrrs (inst : RRRSInstance K) (k : ℕ) :
    (let instInc : RRRSInstance K := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
     let res := solveRRRSTime instInc
     IsOptimalRRRSWithNeighborhood inst (fun x ↦ inclusionNeighborhood inst x k)
       res.ret.1 res.ret.2 ∧
     res.time ≤ 55 * (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3) ∧
    (let instExc : RRRSInstance K := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
     let res := solveRRRSTime instExc
     IsOptimalRRRSWithNeighborhood inst (fun x ↦ exclusionNeighborhood inst x k)
       res.ret.1 res.ret.2 ∧
     res.time ≤ 55 * (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3) ∧
    (let instSym : RRRSInstance K := { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n _ }
     let res := solveRRRSTime instSym
     IsOptimalRRRSWithNeighborhood inst (fun x ↦ symmDiffNeighborhood inst x k)
       res.ret.1 res.ret.2 ∧
     res.time ≤ 55 * (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact isOptimalRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ inclusionNeighborhood_eq hx k)
      (solveRRRSTime_optimal { inst with r := inst.n - k, hr := Nat.sub_le inst.n k })
  · simpa [RRRSInstance.maxGroupSize_with_r] using
      solveRRRSTime_time_le { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
  · exact isOptimalRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ exclusionNeighborhood_eq hx k)
      (solveRRRSTime_optimal { inst with r := inst.n - k, hr := Nat.sub_le inst.n k })
  · simpa [RRRSInstance.maxGroupSize_with_r] using
      solveRRRSTime_time_le { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
  · exact isOptimalRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n (k / 2))
      (fun x hx ↦ symmDiffNeighborhood_eq hx k)
      (solveRRRSTime_optimal { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n (k / 2) })
  · simpa [RRRSInstance.maxGroupSize_with_r] using
      solveRRRSTime_time_le { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n (k / 2) }

/-- Unconditional non-degenerate joint non-vacuity witness on an explicit `RRRSInstance ℚ`
with `n = 2`, distinct group sizes `m = (2, 3)`, `r = 1`, `Γ = 3/2`, and strictly positive
first-stage costs, nominal costs, and deviations, confirming that `solveRRRSTime` produces an
optimal solution with strictly positive objective value within the `O(n^5 m^3)` bound. -/
theorem nonvacuity_witness :
    ∃ inst : RRRSInstance ℚ,
      inst.n = 2 ∧ inst.minGroupSize = 2 ∧ inst.maxGroupSize = 3 ∧
      inst.r = 1 ∧ inst.gamma = 3 / 2 ∧
      IsOptimalRRRS inst (solveRRRSTime inst).ret.1 (solveRRRSTime inst).ret.2 ∧
      0 < (solveRRRSTime inst).ret.2 ∧
      (solveRRRSTime inst).time ≤ 55 * (inst.n + 1) ^ 5 * (inst.maxGroupSize + 1) ^ 3 := by
  let inst : RRRSInstance ℚ :=
    { n := 2
      hn := by decide
      m := fun i ↦ if i.1 = 0 then 2 else 3
      hm := fun i ↦ by fin_cases i <;> decide
      r := 1
      hr := by decide
      C := fun i j ↦ (i.1 + j.1 + 1 : ℚ)
      hC := fun i j ↦ by positivity
      cNom := fun i j ↦ (2 * i.1 + j.1 + 1 : ℚ)
      hcNom := fun i j ↦ by positivity
      delta := fun i j ↦ (i.1 + 2 * j.1 + 1 : ℚ)
      hdelta := fun i j ↦ by positivity
      gamma := 3 / 2
      hgamma := by norm_num }
  have hmin : inst.minGroupSize = 2 := by
    apply le_antisymm
    · exact inst.minGroupSize_le (0 : Fin 2)
    · obtain ⟨i, hi⟩ := inst.exists_eq_minGroupSize
      rw [← hi]; fin_cases i <;> decide
  have hmax : inst.maxGroupSize = 3 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := inst.exists_eq_maxGroupSize
      rw [← hi]; fin_cases i <;> decide
    · exact inst.le_maxGroupSize (1 : Fin 2)
  have hopt := solveRRRSTime_optimal inst
  have hpos : 0 < (solveRRRSTime inst).ret.2 := by
    obtain ⟨hx, adv, hadv, hv, _⟩ := isOptimalRRRS_iff.mp hopt
    obtain ⟨σ, hσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
    have hCpos : 0 < itemDot inst (firstStageCostVec inst) (solveRRRSTime inst).ret.1 := by
      rw [itemDot_eq_sum, Fintype.sum_sigma, hσ]
      have hterm : ∀ i : Fin inst.n,
          0 < ∑ j : Fin (inst.m i),
            firstStageCostVec inst ⟨i, j⟩ * choiceToVec inst σ ⟨i, j⟩ := by
        intro i
        rw [Finset.sum_eq_single (σ i)]
        · simp only [firstStageCostVec_apply, choiceToVec_apply, ↓reduceIte, mul_one, inst]
          positivity
        · intro j _ hne; simp [choiceToVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact Finset.sum_pos (fun i _ ↦ hterm i) ⟨⟨0, inst.hn⟩, Finset.mem_univ _⟩
    have hadv_nonneg : 0 ≤ adv := by
      obtain ⟨w, hw_inc, _⟩ := incremental_relaxation_eq hx (nomCostVec inst)
      have hw_le : w ≤ adv :=
        (isAdversarialVal_iff.mp hadv).2
          ⟨nomCostVec inst, nomCostVec_mem_uncertaintySet inst, hw_inc⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := (isIncrementalVal_iff.mp hw_inc).1
      have hw0 : 0 ≤ w := by
        dsimp only at hy_eq
        rw [mem_neighborhood_iff, mem_firstStageSet_iff] at hy_mem
        rw [← hy_eq, itemDot_eq_sum]
        refine Finset.sum_nonneg fun p _ ↦
          mul_nonneg (by rw [nomCostVec_apply]; exact inst.hcNom p.1 p.2) ?_
        rcases hy_mem.1.1 p with h0 | h1 <;> linarith
      linarith
    linarith
  exact ⟨inst, rfl, hmin, hmax, rfl, rfl, hopt, hpos, solveRRRSTime_time_le inst⟩

end CompleteAlgorithm

end Papers.arxiv_2608_15836
