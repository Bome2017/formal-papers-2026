module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import Papers.arxiv_2607_17949.SMT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reduction Gadget from `ExactThreeSAT` to `Min-Cost-SMT`

Constructs the polynomial-time reduction gadget `ExactThreeSATToMinCostSMT.reduce` used to prove
`NP`-completeness of `Min-Cost-SMT` (Manlove et al. 2002) in `HardnessSMT.lean` under standard
Lean axioms.

## Main definitions

* `ExactThreeSATToMinCostSMT.leftTierEntry`, `ExactThreeSATToMinCostSMT.rightTierEntry`:
  variable-ring, clause-selector, and filler preference tiers.
* `ExactThreeSATToMinCostSMT.buildInstance`, `ExactThreeSATToMinCostSMT.reduce`:
  explicit reduction mapping a 3-CNF formula `φ` to a `MinCostSMTInstance`.

## Main results

* `ExactThreeSATToMinCostSMT.computableInPolyTime_reduce`: `reduce` is computable in polynomial
  time.
* `ExactThreeSATToMinCostSMT.buildInstance_isWellFormed`,
  `ExactThreeSATToMinCostSMT.buildInstance_filler_costs`,
  `ExactThreeSATToMinCostSMT.cost_le_of_filter_subset`,
  `ExactThreeSATToMinCostSMT.cost_ge_of_fillers_lt`: structural and rank-cost bounds for the
  gadget.
-/

public section

namespace Papers.arxiv_2607_17949

open Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM ComputableInPolyTime

namespace ExactThreeSATToMinCostSMT

/-! ### Cyclic Ring Slots -/

/-- Cyclic successor modulo `L` (`k⁺`). -/
def nextSlot (L k : ℕ) : ℕ :=
  if decide (k + 1 < L) then k + 1 else 0

/-- Cyclic predecessor modulo `L` (`k⁻`). -/
def prevSlot (L k : ℕ) : ℕ :=
  if k == 0 then L - 1 else k - 1

theorem nextSlot_eq (L k : ℕ) : nextSlot L k = if k + 1 < L then k + 1 else 0 := by
  unfold nextSlot
  by_cases h : k + 1 < L <;> simp [h]

theorem prevSlot_eq (L k : ℕ) : prevSlot L k = if k = 0 then L - 1 else k - 1 := by
  unfold prevSlot
  by_cases h : k = 0 <;> simp [h]

theorem nextSlot_lt {L k : ℕ} (hL : 0 < L) : nextSlot L k < L := by
  rw [nextSlot_eq]; split_ifs <;> omega

theorem prevSlot_lt {L k : ℕ} (hL : 0 < L) (hk : k < L) : prevSlot L k < L := by
  rw [prevSlot_eq]; split_ifs <;> omega

theorem nextSlot_ne_self {L k : ℕ} (hL : 2 ≤ L) : nextSlot L k ≠ k := by
  rw [nextSlot_eq]; split_ifs <;> omega

theorem prevSlot_ne_self {L k : ℕ} (hL : 2 ≤ L) : prevSlot L k ≠ k := by
  rw [prevSlot_eq]; split_ifs <;> omega

theorem prevSlot_nextSlot {L k : ℕ} (hL : 2 ≤ L) (hk : k < L) :
    prevSlot L (nextSlot L k) = k := by
  by_cases h : k + 1 < L
  · rw [nextSlot_eq]
    simp only [h, ↓reduceIte, prevSlot_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    omega
  · rw [nextSlot_eq]
    simp only [h, ↓reduceIte, prevSlot_eq]
    omega

theorem nextSlot_prevSlot {L k : ℕ} (hL : 2 ≤ L) (hk : k < L) :
    nextSlot L (prevSlot L k) = k := by
  by_cases h : k = 0
  · simp only [prevSlot_eq, nextSlot_eq, h, ↓reduceIte]; split_ifs <;> omega
  · simp only [prevSlot_eq, nextSlot_eq, h, ↓reduceIte]; split_ifs <;> omega

/-! ### Gadget Tier Matrices -/

/-- Left agent `i`'s tier for right agent `j` in the reduction gadget. -/
def leftTierEntry (v m : ℕ) (lits : List (ℕ × Bool)) (i j : ℕ) : ℕ :=
  let L := 3 * m + 2
  let V := v * L
  let N₀ := V + 3 * m
  if decide (i < V) then
    let r := i / L
    let k := i % L
    if (j == r * L + k) || (j == r * L + nextSlot L k) then 0
    else if decide (N₀ ≤ j) then 1
    else 2
  else if decide (i < N₀) then
    let k := i - V
    let c := k / 3
    let r := (lits.getD k (0, true)).1
    if (j == V + 3 * c + 1) || (j == V + 3 * c + 2) then 0
    else if j == r * L + k then 1
    else if j == V + 3 * c then 2
    else if decide (N₀ ≤ j) then 3
    else 4
  else
    if j == i then 0 else 1

/-- Right agent `j`'s tier for left agent `i` in the reduction gadget. -/
def rightTierEntry (v m : ℕ) (lits : List (ℕ × Bool)) (j i : ℕ) : ℕ :=
  let L := 3 * m + 2
  let V := v * L
  let N₀ := V + 3 * m
  if decide (j < V) then
    let r := j / L
    let k := j % L
    let pTrue := r * L + k
    let pFalse := r * L + prevSlot L k
    if decide (k < 3 * m) && ((lits.getD k (0, true)).1 == r) then
      let aLit := V + k
      if (lits.getD k (0, true)).2 then
        if i == pTrue then 0
        else if i == aLit then 1
        else if i == pFalse then 2
        else if decide (N₀ ≤ i) then 3
        else 4
      else
        if i == pFalse then 0
        else if i == aLit then 1
        else if i == pTrue then 2
        else if decide (N₀ ≤ i) then 3
        else 4
    else
      if (i == pTrue) || (i == pFalse) then 0
      else if decide (N₀ ≤ i) then 1
      else 2
  else if decide (j < N₀) then
    let c := (j - V) / 3
    if decide (V + 3 * c ≤ i) && decide (i < V + 3 * c + 3) then 0
    else if decide (N₀ ≤ i) then 1
    else 2
  else
    if i == j then 0 else 1

theorem leftTierEntry_of_var {v m : ℕ} {lits : List (ℕ × Bool)} {i j : ℕ}
    (hi : i < v * (3 * m + 2)) :
    let L := 3 * m + 2
    let N₀ := v * L + 3 * m
    let r := i / L
    let k := i % L
    leftTierEntry v m lits i j =
      if j = r * L + k ∨ j = r * L + nextSlot L k then 0
      else if N₀ ≤ j then 1 else 2 := by
  unfold leftTierEntry
  simp only [hi, decide_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem leftTierEntry_of_clause {v m : ℕ} {lits : List (ℕ × Bool)} {i j : ℕ}
    (hi1 : ¬ i < v * (3 * m + 2)) (hi2 : i < v * (3 * m + 2) + 3 * m) :
    let L := 3 * m + 2
    let V := v * L
    let N₀ := V + 3 * m
    let k := i - V
    let c := k / 3
    let r := (lits.getD k (0, true)).1
    leftTierEntry v m lits i j =
      if j = V + 3 * c + 1 ∨ j = V + 3 * c + 2 then 0
      else if j = r * L + k then 1
      else if j = V + 3 * c then 2
      else if N₀ ≤ j then 3 else 4 := by
  unfold leftTierEntry
  simp only [hi1, hi2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem leftTierEntry_of_filler {v m : ℕ} {lits : List (ℕ × Bool)} {i j : ℕ}
    (hi : v * (3 * m + 2) + 3 * m ≤ i) :
    leftTierEntry v m lits i j = if j = i then 0 else 1 := by
  unfold leftTierEntry
  have h1 : ¬ i < v * (3 * m + 2) := by omega
  have h2 : ¬ i < v * (3 * m + 2) + 3 * m := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]

theorem rightTierEntry_of_var {v m : ℕ} {lits : List (ℕ × Bool)} {j i : ℕ}
    (hj : j < v * (3 * m + 2)) :
    let L := 3 * m + 2
    let V := v * L
    let N₀ := V + 3 * m
    let r := j / L
    let k := j % L
    let pTrue := r * L + k
    let pFalse := r * L + prevSlot L k
    rightTierEntry v m lits j i =
      if k < 3 * m ∧ (lits.getD k (0, true)).1 = r then
        let aLit := V + k
        if (lits.getD k (0, true)).2 = true then
          if i = pTrue then 0
          else if i = aLit then 1
          else if i = pFalse then 2
          else if N₀ ≤ i then 3 else 4
        else
          if i = pFalse then 0
          else if i = aLit then 1
          else if i = pTrue then 2
          else if N₀ ≤ i then 3 else 4
      else
        if i = pTrue ∨ i = pFalse then 0
        else if N₀ ≤ i then 1 else 2 := by
  unfold rightTierEntry
  simp only [hj, decide_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]

theorem rightTierEntry_of_clause {v m : ℕ} {lits : List (ℕ × Bool)} {j i : ℕ}
    (hj1 : ¬ j < v * (3 * m + 2)) (hj2 : j < v * (3 * m + 2) + 3 * m) :
    let L := 3 * m + 2
    let V := v * L
    let N₀ := V + 3 * m
    let c := (j - V) / 3
    rightTierEntry v m lits j i =
      if V + 3 * c ≤ i ∧ i < V + 3 * c + 3 then 0
      else if N₀ ≤ i then 1 else 2 := by
  unfold rightTierEntry
  simp only [hj1, hj2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq]

theorem rightTierEntry_of_filler {v m : ℕ} {lits : List (ℕ × Bool)} {j i : ℕ}
    (hj : v * (3 * m + 2) + 3 * m ≤ j) :
    rightTierEntry v m lits j i = if i = j then 0 else 1 := by
  unfold rightTierEntry
  have h1 : ¬ j < v * (3 * m + 2) := by omega
  have h2 : ¬ j < v * (3 * m + 2) + 3 * m := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]

/-! ### Trivial Base Instances and Reduction Map -/

/-- Fixed trivial YES instance of `Min-Cost-SMT` (`n = 1`, weight `2 ≤ 2`). -/
def trivialYes : MinCostSMTInstance :=
  ⟨⟨[[0]], [[0]]⟩, 2⟩

/-- Fixed trivial NO instance of `Min-Cost-SMT` (`n = 1`, unique matching has weight `2 > 1`). -/
def trivialNo : MinCostSMTInstance :=
  ⟨⟨[[0]], [[0]]⟩, 1⟩

theorem trivialYes_mem : trivialYes ∈ MinCostSMT := by
  rw [mem_MinCostSMT_iff]
  have hwf : trivialYes.smt.IsWellFormed := by
    rw [SMTData.isWellFormed_iff]
    refine ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨hwf, by norm_num [trivialYes], Equiv.refl _, ?_, ?_⟩
  · rw [SMTData.isStablePerm_iff_tier hwf]
    intro i j ⟨hl, _⟩
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [trivialYes] at this; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [trivialYes] at this; omega)
    subst hi hj
    exact lt_irrefl _ hl
  · rw [SMTData.matchingWeight_eq_sum]
    have hsum : ∑ i : Fin trivialYes.smt.leftTier.length,
        (trivialYes.smt.leftCost i.val (Equiv.refl _ i).val +
         trivialYes.smt.rightCost (Equiv.refl _ i).val i.val) = 2 := by
      have h1 : trivialYes.smt.leftCost 0 0 = 1 := by
        rw [SMTData.leftCost_eq, SMTData.leftTierAt_eq]; decide
      have h2 : trivialYes.smt.rightCost 0 0 = 1 := by
        rw [SMTData.rightCost_eq, SMTData.rightTierAt_eq]; decide
      change ∑ i : Fin 1, (trivialYes.smt.leftCost i.val i.val +
        trivialYes.smt.rightCost i.val i.val) = 2
      simp [h1, h2]
    rw [hsum]
    norm_num [trivialYes]

theorem trivialNo_notMem : trivialNo ∉ MinCostSMT := by
  rw [mem_MinCostSMT_iff]
  rintro ⟨_, _, σ, _, hwt⟩
  have hlen : trivialNo.smt.leftTier.length = 1 := rfl
  have hσ : σ = Equiv.refl _ := by
    ext i
    have hi : i.val < 1 := hlen ▸ i.isLt
    have hσi : (σ i).val < 1 := hlen ▸ (σ i).isLt
    omega
  subst hσ
  rw [SMTData.matchingWeight_eq_sum] at hwt
  have h1 : trivialNo.smt.leftCost 0 0 = 1 := by
    rw [SMTData.leftCost_eq, SMTData.leftTierAt_eq]; decide
  have h2 : trivialNo.smt.rightCost 0 0 = 1 := by
    rw [SMTData.rightCost_eq, SMTData.rightTierAt_eq]; decide
  have hsum : ∑ i : Fin trivialNo.smt.leftTier.length,
      (trivialNo.smt.leftCost i.val (Equiv.refl _ i).val +
       trivialNo.smt.rightCost (Equiv.refl _ i).val i.val) = 2 := by
    change ∑ i : Fin 1, (trivialNo.smt.leftCost i.val i.val +
      trivialNo.smt.rightCost i.val i.val) = 2
    simp [h1, h2]
  rw [hsum] at hwt
  norm_num [trivialNo] at hwt

/-- Build the `MinCostSMTInstance` from extracted variable count `v`, clause count `m`, and
reindexed literal list `lits`. -/
def buildInstance (v m : ℕ) (lits : List (ℕ × Bool)) : MinCostSMTInstance :=
  let L := 3 * m + 2
  let V := v * L
  let N₀ := V + 3 * m
  let D := 8 * N₀ + 1
  let N := N₀ + D
  let leftMat := (List.range N).map fun i =>
    (List.range N).map fun j => leftTierEntry v m lits i j
  let rightMat := (List.range N).map fun j =>
    (List.range N).map fun i => rightTierEntry v m lits j i
  ⟨⟨leftMat, rightMat⟩, ((2 * D + 8 * N₀ : ℕ) : ℚ)⟩

/-- Polynomial-time reduction from `ExactThreeSAT` to `MinCostSMT`. -/
def reduce (φ : CNF ℕ) : MinCostSMTInstance :=
  if φ.isEmpty then trivialYes
  else if φ.all (fun c => c.length == 3) then
    let vars := (φ.flatMap fun c => c.map Prod.fst).eraseDupsBy (fun a b => decide (a = b))
    let lits := (φ.flatMap id).map fun lit => (vars.idxOf lit.1, lit.2)
    buildInstance vars.length φ.length lits
  else trivialNo

theorem reduce_eq (φ : CNF ℕ) :
    reduce φ =
      if φ.isEmpty then trivialYes
      else if φ.all (fun c => c.length == 3) then
        let vars := (φ.flatMap fun c => c.map Prod.fst).eraseDupsBy (fun a b => decide (a = b))
        let lits := (φ.flatMap id).map fun lit => (vars.idxOf lit.1, lit.2)
        buildInstance vars.length φ.length lits
      else trivialNo := by
  rfl

/-! ### Polynomial-Time Computability of `reduce` -/

@[fun_prop]
private theorem computableInPolyTime_nextSlot {α : Type} {enc : α ↪ List Bool}
    {fL fk : α → ℕ} (hL : ComputableInPolyTime fL enc encUnary)
    (hk : ComputableInPolyTime fk enc encUnary) :
    ComputableInPolyTime (fun a => nextSlot (fL a) (fk a)) enc encUnary := by
  unfold nextSlot
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_prevSlot {α : Type} {enc : α ↪ List Bool}
    {fL fk : α → ℕ} (hL : ComputableInPolyTime fL enc encUnary)
    (hk : ComputableInPolyTime fk enc encUnary) :
    ComputableInPolyTime (fun a => prevSlot (fL a) (fk a)) enc encUnary := by
  unfold prevSlot
  fun_prop

private theorem computableInPolyTime_leftTierEntry :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × ℕ) =>
        leftTierEntry p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encUnary encBool)))
        (encPair encUnary encUnary))
      encNat := by
  unfold leftTierEntry
  fun_prop

private theorem computableInPolyTime_rightTierEntry :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × ℕ) =>
        rightTierEntry p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encUnary encBool)))
        (encPair encUnary encUnary))
      encNat := by
  unfold rightTierEntry
  fun_prop

private theorem computableInPolyTime_buildInstance :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) => buildInstance p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encPair encUnary encBool)))
      encMinCostSMTInstance := by
  unfold buildInstance
  let encP := encPair (encPair encUnary encUnary) (encList (encPair encUnary encBool))
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × Bool) => p.1.1) encP encUnary :=
    by fun_prop
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × Bool) => p.1.2) encP encUnary :=
    by fun_prop
  have hN₀ : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) => p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2)
      encP encUnary := by fun_prop
  have hD : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) => 8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) + 1)
      encP encUnary := by fun_prop
  have hN : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) =>
        (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) +
          (8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) + 1))
      encP encUnary := by fun_prop
  have hrange := range.comp hN
  have hleftMat : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) =>
        (List.range ((p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) +
          (8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) + 1))).map fun i =>
            (List.range ((p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) +
              (8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) + 1))).map fun j =>
                leftTierEntry p.1.1 p.1.2 p.2 i j)
      encP (encList (encList encNat)) := by
    refine mapWithInput hrange ?_
    refine mapWithInput (hrange.comp (fst encP encUnary)) ?_
    exact computableInPolyTime_leftTierEntry.comp
      (((fst (encPair encP encUnary) encUnary).fst').prod
        (((fst (encPair encP encUnary) encUnary).snd').prod (snd (encPair encP encUnary) encUnary)))
  have hrightMat : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) =>
        (List.range ((p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) +
          (8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) + 1))).map fun j =>
            (List.range ((p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) +
              (8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) + 1))).map fun i =>
                rightTierEntry p.1.1 p.1.2 p.2 j i)
      encP (encList (encList encNat)) := by
    refine mapWithInput hrange ?_
    refine mapWithInput (hrange.comp (fst encP encUnary)) ?_
    exact computableInPolyTime_rightTierEntry.comp
      (((fst (encPair encP encUnary) encUnary).fst').prod
        (((fst (encPair encP encUnary) encUnary).snd').prod (snd (encPair encP encUnary) encUnary)))
  have hK : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) =>
        ((2 * (8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) + 1) +
          8 * (p.1.1 * (3 * p.1.2 + 2) + 3 * p.1.2) : ℕ) : ℚ))
      encP encRat :=
    rat_natCast.comp (unary_to_binary.comp
      (unary_add' (unary_mul' (const 2) hD) (unary_mul' (const 8) hN₀)))
  exact computableInPolyTime_minCostSMT_mk (computableInPolyTime_smtData_mk hleftMat hrightMat) hK

/-- The reduction `reduce` from `ExactThreeSAT` to `MinCostSMT` is computable in polynomial
time. -/
theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encCNF encMinCostSMTInstance := by
  unfold reduce
  have hvars : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (φ.flatMap fun c => c.map Prod.fst).eraseDupsBy (fun a b => decide (a = b)))
      encCNF (encList encNat) := by
    have hflat : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.flatMap fun c => c.map Prod.fst) encCNF (encList encNat) := by
      refine flatMapWithInput id' ?_
      exact mapWithInput (snd encCNF (encList (encPair encNat encBool)))
        ((snd (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool)).fst')
    exact eraseDupsByWithInput hflat
      (decide_eq' (fst (encPair encCNF encNat) encNat).snd' (snd (encPair encCNF encNat) encNat))
  have hlits : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let vars := (φ.flatMap fun c => c.map Prod.fst).eraseDupsBy (fun a b => decide (a = b))
        (φ.flatMap id).map fun lit => (vars.idxOf lit.1, lit.2))
      encCNF (encList (encPair encUnary encBool)) := by
    have hflat : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatMap id)
        encCNF (encList (encPair encNat encBool)) :=
      flatMapWithInput id' (snd encCNF (encList (encPair encNat encBool)))
    refine mapWithInput hflat ?_
    have hidx := idxOfWithInput (hvars.comp (fst encCNF (encPair encNat encBool)))
      (snd encCNF (encPair encNat encBool)).fst'
    exact hidx.prod (snd encCNF (encPair encNat encBool)).snd'
  have hvlen : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        ((φ.flatMap fun c => c.map Prod.fst).eraseDupsBy (fun a b => decide (a = b))).length)
      encCNF encUnary :=
    (length (enc := encNat)).comp hvars
  have hmlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
    fun_prop
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let vars := (φ.flatMap fun c => c.map Prod.fst).eraseDupsBy (fun a b => decide (a = b))
        let lits := (φ.flatMap id).map fun lit => (vars.idxOf lit.1, lit.2)
        buildInstance vars.length φ.length lits)
      encCNF encMinCostSMTInstance :=
    computableInPolyTime_buildInstance.comp ((hvlen.prod hmlen).prod hlits)
  have hempty : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool :=
    listIsEmpty' (encList (encPair encNat encBool))
  have hall3 : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.all fun c => c.length == 3) encCNF encBool := by
    refine allWithInput id' ?_
    exact unary_beq
      ((length (enc := encPair encNat encBool)).comp
        (snd encCNF (encList (encPair encNat encBool))))
      (const 3)
  exact ite hempty (const trivialYes) (ite hall3 hmain (const trivialNo))

/-! ### Structural and Rank-Cost Helpers for `buildInstance` -/

theorem buildInstance_leftTier_length (v m : ℕ) (lits : List (ℕ × Bool)) :
    (buildInstance v m lits).smt.leftTier.length =
      (v * (3 * m + 2) + 3 * m) + (8 * (v * (3 * m + 2) + 3 * m) + 1) := by
  simp [buildInstance]

theorem buildInstance_K (v m : ℕ) (lits : List (ℕ × Bool)) :
    (buildInstance v m lits).K =
      ((2 * (8 * (v * (3 * m + 2) + 3 * m) + 1) + 8 * (v * (3 * m + 2) + 3 * m) : ℕ) : ℚ) := by
  rfl

theorem buildInstance_isWellFormed (v m : ℕ) (lits : List (ℕ × Bool)) :
    (buildInstance v m lits).smt.IsWellFormed := by
  rw [SMTData.isWellFormed_iff]
  simp only [buildInstance, List.length_map, List.length_range, List.mem_map, List.mem_range]
  refine ⟨by omega, trivial, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩; simp
  · rintro _ ⟨_, _, rfl⟩; simp

theorem buildInstance_leftRow (v m : ℕ) (lits : List (ℕ × Bool)) {i : ℕ}
    (hi : i < (buildInstance v m lits).smt.leftTier.length) :
    (buildInstance v m lits).smt.leftTier.getD i [] =
      (List.range (buildInstance v m lits).smt.leftTier.length).map
        (fun j => leftTierEntry v m lits i j) := by
  simp only [buildInstance, List.length_map, List.length_range] at hi ⊢
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem buildInstance_rightRow (v m : ℕ) (lits : List (ℕ × Bool)) {j : ℕ}
    (hj : j < (buildInstance v m lits).smt.leftTier.length) :
    (buildInstance v m lits).smt.rightTier.getD j [] =
      (List.range (buildInstance v m lits).smt.leftTier.length).map
        (fun i => rightTierEntry v m lits j i) := by
  simp only [buildInstance, List.length_map, List.length_range] at hj ⊢
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

theorem buildInstance_leftTierAt (v m : ℕ) (lits : List (ℕ × Bool)) {i j : ℕ}
    (hi : i < (buildInstance v m lits).smt.leftTier.length)
    (hj : j < (buildInstance v m lits).smt.leftTier.length) :
    (buildInstance v m lits).smt.leftTierAt i j = leftTierEntry v m lits i j := by
  rw [SMTData.leftTierAt_eq, buildInstance_leftRow v m lits hi]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

theorem buildInstance_rightTierAt (v m : ℕ) (lits : List (ℕ × Bool)) {j i : ℕ}
    (hj : j < (buildInstance v m lits).smt.leftTier.length)
    (hi : i < (buildInstance v m lits).smt.leftTier.length) :
    (buildInstance v m lits).smt.rightTierAt j i = rightTierEntry v m lits j i := by
  rw [SMTData.rightTierAt_eq, buildInstance_rightRow v m lits hj]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

private theorem countP_map_range_eq_card (N : ℕ) (f : ℕ → ℕ) (p : ℕ → Bool) :
    (((List.range N).map f).countP p) =
      ((Finset.range N).filter fun k => p (f k) = true).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.countP_append, List.map_singleton,
      List.countP_singleton, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

/-- If `f k < val` holds on at most `B` indices `k < N`, then the rank cost is `≤ B + 1`. -/
theorem cost_le_of_filter_subset {N B : ℕ} (f : ℕ → ℕ) (val : ℕ)
    (S : Finset ℕ) (hcard : S.card ≤ B) (hsub : ∀ k < N, f k < val → k ∈ S) :
    ((List.range N).map f).countP (fun t => decide (t < val)) + 1 ≤ B + 1 := by
  rw [countP_map_range_eq_card]
  have hsub' : (Finset.range N).filter (fun k => decide (f k < val) = true) ⊆ S := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hk
    exact hsub k hk.1 hk.2
  have := (Finset.card_le_card hsub').trans hcard
  omega

/-- If `f k < val` holds for all `k ∈ [N₀, N₀ + D)`, then the rank cost is `≥ D + 1`. -/
theorem cost_ge_of_fillers_lt {N₀ D : ℕ} (f : ℕ → ℕ) (val : ℕ)
    (hlt : ∀ k, N₀ ≤ k → k < N₀ + D → f k < val) :
    D + 1 ≤ ((List.range (N₀ + D)).map f).countP (fun t => decide (t < val)) + 1 := by
  rw [countP_map_range_eq_card]
  have hsub : Finset.Ico N₀ (N₀ + D) ⊆
      (Finset.range (N₀ + D)).filter (fun k => decide (f k < val) = true) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    exact ⟨hk.2, hlt k hk.1 hk.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  omega

/-- Cost bound for fillers: for `N₀ ≤ t < N`, `leftCost t t = 1` and `rightCost t t = 1`. -/
theorem buildInstance_filler_costs (v m : ℕ) (lits : List (ℕ × Bool)) {t : ℕ}
    (ht0 : v * (3 * m + 2) + 3 * m ≤ t)
    (ht1 : t < (buildInstance v m lits).smt.leftTier.length) :
    (buildInstance v m lits).smt.leftCost t t = 1 ∧
    (buildInstance v m lits).smt.rightCost t t = 1 := by
  have hL : (buildInstance v m lits).smt.leftTierAt t t = 0 := by
    rw [buildInstance_leftTierAt v m lits ht1 ht1, leftTierEntry_of_filler ht0]
    simp
  have hR : (buildInstance v m lits).smt.rightTierAt t t = 0 := by
    rw [buildInstance_rightTierAt v m lits ht1 ht1, rightTierEntry_of_filler ht0]
    simp
  constructor
  · rw [SMTData.leftCost_eq, hL]
    have : ∀ l : List ℕ, l.countP (fun x => decide (x < 0)) = 0 := fun l =>
      List.countP_eq_zero.mpr (by simp)
    rw [this]
  · rw [SMTData.rightCost_eq, hR]
    have : ∀ l : List ℕ, l.countP (fun x => decide (x < 0)) = 0 := fun l =>
      List.countP_eq_zero.mpr (by simp)
    rw [this]

end ExactThreeSATToMinCostSMT

end Papers.arxiv_2607_17949
