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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_15836.PolyTimeEnc

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turing-Machine PolyTime Layered-Graph DP Solver (Theorem 1, Part 1b)

Implements the flat list-based layered-graph dynamic programming solver `solveRRRSFlat` on
`FlatRRRS` (`PolyTimeEnc.lean`) and proves `solveRRRSFlat_computableInPolyTime`: deterministic
multi-tape Turing-machine polynomial time in the binary encoding length of `FlatRRRS`, using a
common-denominator invariant across all `n` DP layers.

## Main definitions
* `maxGroupSizeFlat`, `tagCodeVal`, `tagCodeAInc`, `tagCodeBShift`, `flatBetaCandidates`,
  `flatItemCost`, `flatGroupArcEntry`, `flatGroupTable`, `flatAllTables`, `FlatDPLayer`,
  `flatDPBaseLayer`, `flatRelaxOneTag`, `flatRelaxTags`, `flatDPStep`, `flatSolveForBeta`,
  `solveRRRSFlat`.

## Main results
* `solveRRRSFlat_computableInPolyTime`: deterministic multi-tape Turing-machine polynomial time
  in the binary encoding length of `FlatRRRS`.
-/

public section

namespace Papers.arxiv_2608_15836

open Turing.MultiTapeTM

section FlatAlgorithm

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

/-- Maximum group size in a flat list of groups. -/
def maxGroupSizeFlat (groups : List FlatGroup) : ℕ :=
  groups.foldl (fun acc g ↦ max acc g.length) 0

/-- Unfolding `maxGroupSizeFlat`. -/
theorem maxGroupSizeFlat_eq (groups : List FlatGroup) :
    maxGroupSizeFlat groups = groups.foldl (fun acc g ↦ max acc g.length) 0 := by
  unfold maxGroupSizeFlat; rfl

private theorem maxGroupSizeFlat_le_enc (groups : List FlatGroup) :
    maxGroupSizeFlat groups ≤ (encList encFlatGroup groups).length := by
  have hgen : ∀ (l : List FlatGroup) (acc : ℕ),
      (∀ g ∈ l, g.length ≤ (encList encFlatGroup groups).length) →
      acc ≤ (encList encFlatGroup groups).length →
      l.foldl (fun a g ↦ max a g.length) acc ≤ (encList encFlatGroup groups).length := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons g l ih =>
      intro acc hmem hacc
      exact ih _ (fun g' hg' ↦ hmem g' (List.mem_cons_of_mem g hg'))
        (max_le hacc (hmem g List.mem_cons_self))
  refine hgen groups 0 (fun g hg ↦ ?_) (Nat.zero_le _)
  exact (SizedListEncoding.length_le (encA := encFlatItem) (encL := encFlatGroup) g).trans
    (SizedListEncoding.length_elem_le (encA := encFlatGroup)
      (encL := encList encFlatGroup) groups g hg)

private theorem maxGroupSizeFlat_polyTime :
    ComputableInPolyTime maxGroupSizeFlat (encList encFlatGroup) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × FlatGroup ↦ max p.1 p.2.length)
      (encPair encUnary encFlatGroup) encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.fst encUnary encFlatGroup).prod
        ((ComputableInPolyTime.length_list encFlatItem).comp
          (ComputableInPolyTime.snd encUnary encFlatGroup)))
  refine (ComputableInPolyTime.foldl_spec (encA := encFlatGroup) (encB := encUnary)
    (encL := encList encFlatGroup)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
    (fun groups _ acc ↦ acc ≤ (encList encFlatGroup groups).length)
    (fun _ ↦ Nat.zero_le _)
    (fun groups consumed acc g hpref hacc ↦ by
      have hg : g ∈ groups := hpref.subset (by simp)
      have hglen : g.length ≤ (encList encFlatGroup groups).length :=
        (SizedListEncoding.length_le (encA := encFlatItem) (encL := encFlatGroup) g).trans
          (SizedListEncoding.length_elem_le (encA := encFlatGroup)
            (encL := encList encFlatGroup) groups g hg)
      exact max_le hacc hglen)
    (size := fun groups ↦ (encList encFlatGroup groups).length)
    PolyBounded.self
    (fun _ _ acc _ hacc ↦ by simpa [encUnary_apply] using hacc)).1

/-- Numeric value `γ` of tag code `t ∈ {0, ..., m + 1}` (`0 ↦ 0`, `1 ↦ β`, `ℓ + 2 ↦ 1 - ℓ β`). -/
def tagCodeVal (β : ℚ) (t : ℕ) : ℚ :=
  if t == 0 then 0
  else if t == 1 then β
  else 1 - (((t - 2 : ℕ) : ℤ) : ℚ) * β

/-- Evaluation of `tagCodeVal` at `0`. -/
@[simp] theorem tagCodeVal_zero (β : ℚ) : tagCodeVal β 0 = 0 := by unfold tagCodeVal; rfl

/-- Evaluation of `tagCodeVal` at `1`. -/
@[simp] theorem tagCodeVal_one (β : ℚ) : tagCodeVal β 1 = β := by unfold tagCodeVal; rfl

/-- Evaluation of `tagCodeVal` at `ℓ + 2`. -/
@[simp] theorem tagCodeVal_add_two (β : ℚ) (ℓ : ℕ) :
    tagCodeVal β (ℓ + 2) = 1 - (ℓ : ℚ) * β := by
  unfold tagCodeVal
  simp

/-- Integer-part increment `Δa ∈ {0, 1}` of tag code `t`. -/
def tagCodeAInc (t : ℕ) : ℕ :=
  if t == 0 then 0 else if t == 1 then 0 else 1

/-- Evaluation of `tagCodeAInc` at `0`. -/
@[simp] theorem tagCodeAInc_zero : tagCodeAInc 0 = 0 := by unfold tagCodeAInc; rfl

/-- Evaluation of `tagCodeAInc` at `1`. -/
@[simp] theorem tagCodeAInc_one : tagCodeAInc 1 = 0 := by unfold tagCodeAInc; rfl

/-- Evaluation of `tagCodeAInc` at `ℓ + 2`. -/
@[simp] theorem tagCodeAInc_add_two (ℓ : ℕ) : tagCodeAInc (ℓ + 2) = 1 := by
  unfold tagCodeAInc; simp

/-- `bIdx` shift of tag code `t` for max group size `m`. -/
def tagCodeBShift (m t : ℕ) : ℕ :=
  if t == 0 then m - 1 else if t == 1 then m else (m - 1) - (t - 2)

/-- Evaluation of `tagCodeBShift` at `0`. -/
@[simp] theorem tagCodeBShift_zero (m : ℕ) : tagCodeBShift m 0 = m - 1 := by
  unfold tagCodeBShift; rfl

/-- Evaluation of `tagCodeBShift` at `1`. -/
@[simp] theorem tagCodeBShift_one (m : ℕ) : tagCodeBShift m 1 = m := by
  unfold tagCodeBShift; rfl

/-- Evaluation of `tagCodeBShift` at `ℓ + 2`. -/
@[simp] theorem tagCodeBShift_add_two (m ℓ : ℕ) : tagCodeBShift m (ℓ + 2) = m - 1 - ℓ := by
  unfold tagCodeBShift; simp

/-- Flat candidate set `B` of values for `β ∈ [0, 1]`. -/
def flatBetaCandidates (x : FlatRRRS) : List ℚ :=
  let n := x.1.1.length
  let m := maxGroupSizeFlat x.1.1
  let rQ : ℚ := (x.1.2 : ℚ)
  let recips : List ℚ :=
    (0 : ℚ) :: (List.range m).map fun k : ℕ ↦ (((k + 1 : ℕ) : ℤ) : ℚ)⁻¹
  let fracs : List ℚ :=
    (List.range (n + 1)).flatMap fun l₂ : ℕ ↦
      ((List.range (n * m + 1)).map fun t : ℕ ↦
        let d : ℤ := (t : ℤ) - ((n * (m - 1) : ℕ) : ℤ)
        if decide (d = 0) then (0 : ℚ)
        else (rQ - ((l₂ : ℤ) : ℚ)) / (d : ℚ)).filter
          fun q ↦ decide (0 ≤ q) && decide (q ≤ 1)
  recips ++ fracs

/-- Membership characterization for `flatBetaCandidates`. -/
theorem mem_flatBetaCandidates_iff (x : FlatRRRS) (β : ℚ) :
    let n := x.1.1.length
    let m := maxGroupSizeFlat x.1.1
    β ∈ flatBetaCandidates x ↔
      β = 0 ∨ (∃ k < m, β = ((k + 1 : ℕ) : ℚ)⁻¹) ∨
      ∃ l₂ < n + 1, ∃ t < n * m + 1,
        let d : ℤ := (t : ℤ) - ((n * (m - 1) : ℕ) : ℤ)
        β = (if d = 0 then (0 : ℚ) else ((x.1.2 : ℚ) - (l₂ : ℚ)) / (d : ℚ)) ∧
        0 ≤ β ∧ β ≤ 1 := by
  unfold flatBetaCandidates
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Int.cast_natCast]
  constructor
  · rintro ((rfl | ⟨k, hk, rfl⟩) | ⟨l₂, hl₂, ⟨t, ht, rfl⟩, h01⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨l₂, hl₂, t, ht, rfl, h01.1, h01.2⟩)
  · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨l₂, hl₂, t, ht, rfl, h0, h1⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨l₂, hl₂, ⟨t, ht, rfl⟩, h0, h1⟩

private theorem flatBetaCandidates_polyTime :
    ComputableInPolyTime flatBetaCandidates encFlatRRRS (encList encRat) := by
  unfold flatBetaCandidates
  have hgroups : ComputableInPolyTime (fun x : FlatRRRS ↦ x.1.1) encFlatRRRS
      (encList encFlatGroup) :=
    (ComputableInPolyTime.fst (encList encFlatGroup) encNat).comp
      (ComputableInPolyTime.fst (encPair (encList encFlatGroup) encNat) encRat)
  have hn : ComputableInPolyTime (fun x : FlatRRRS ↦ x.1.1.length) encFlatRRRS encUnary :=
    (ComputableInPolyTime.length_list encFlatGroup).comp hgroups
  have hm : ComputableInPolyTime (fun x : FlatRRRS ↦ maxGroupSizeFlat x.1.1) encFlatRRRS encUnary :=
    maxGroupSizeFlat_polyTime.comp hgroups
  have hrQ : ComputableInPolyTime (fun x : FlatRRRS ↦ (x.1.2 : ℚ)) encFlatRRRS encRat :=
    ComputableInPolyTime.rat_natCast.comp
      ((ComputableInPolyTime.snd (encList encFlatGroup) encNat).comp
        (ComputableInPolyTime.fst (encPair (encList encFlatGroup) encNat) encRat))
  have hrecips : ComputableInPolyTime
      (fun x : FlatRRRS ↦
        (0 : ℚ) :: (List.range (maxGroupSizeFlat x.1.1)).map fun k : ℕ ↦
          (((k + 1 : ℕ) : ℤ) : ℚ)⁻¹)
      encFlatRRRS (encList encRat) := by
    have hmap : ComputableInPolyTime
        (fun x : FlatRRRS ↦
          (List.range (maxGroupSizeFlat x.1.1)).map fun k : ℕ ↦ (((k + 1 : ℕ) : ℤ) : ℚ)⁻¹)
        encFlatRRRS (encList encRat) :=
      ComputableInPolyTime.mapWithInput (encA := encUnary) (ComputableInPolyTime.range.comp hm)
        (ComputableInPolyTime.rat_inv'
          (ComputableInPolyTime.rat_intCast.comp
            (ComputableInPolyTime.intBin_natCast_unary.comp
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.snd encFlatRRRS encUnary)
                (ComputableInPolyTime.const 1)))))
    exact (ComputableInPolyTime.cons encRat).comp
      ((ComputableInPolyTime.const (0 : ℚ)).prod hmap)
  have hfracs : ComputableInPolyTime
      (fun x : FlatRRRS ↦
        (List.range (x.1.1.length + 1)).flatMap fun l₂ : ℕ ↦
          ((List.range (x.1.1.length * maxGroupSizeFlat x.1.1 + 1)).map fun t : ℕ ↦
            let d : ℤ := (t : ℤ) - ((x.1.1.length * (maxGroupSizeFlat x.1.1 - 1) : ℕ) : ℤ)
            if decide (d = 0) then (0 : ℚ)
            else ((x.1.2 : ℚ) - ((l₂ : ℤ) : ℚ)) / (d : ℚ)).filter
              fun q ↦ decide (0 ≤ q) && decide (q ≤ 1))
      encFlatRRRS (encList encRat) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))) ?_
    let encXL := encPair encFlatRRRS encUnary
    have hfstXL := ComputableInPolyTime.fst encFlatRRRS encUnary
    have hsndXL := ComputableInPolyTime.snd encFlatRRRS encUnary
    refine ComputableInPolyTime.filterWithInput (encA := encRat) ?_ ?_
    · refine ComputableInPolyTime.mapWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (hn.comp hfstXL) (hm.comp hfstXL))
            (ComputableInPolyTime.const 1))) ?_
      let encXLT := encPair encXL encUnary
      have hxlt_x : ComputableInPolyTime (fun q : (FlatRRRS × ℕ) × ℕ ↦ q.1.1) encXLT encFlatRRRS :=
        hfstXL.comp (ComputableInPolyTime.fst encXL encUnary)
      have hxlt_l2 : ComputableInPolyTime (fun q : (FlatRRRS × ℕ) × ℕ ↦ q.1.2) encXLT encUnary :=
        hsndXL.comp (ComputableInPolyTime.fst encXL encUnary)
      have hxlt_t : ComputableInPolyTime (fun q : (FlatRRRS × ℕ) × ℕ ↦ q.2) encXLT encUnary :=
        ComputableInPolyTime.snd encXL encUnary
      have hd : ComputableInPolyTime
          (fun q : (FlatRRRS × ℕ) × ℕ ↦
            (q.2 : ℤ) - ((q.1.1.1.1.length * (maxGroupSizeFlat q.1.1.1.1 - 1) : ℕ) : ℤ))
          encXLT encIntBin :=
        ComputableInPolyTime.intBin_sub'
          (ComputableInPolyTime.intBin_natCast_unary.comp hxlt_t)
          (ComputableInPolyTime.intBin_natCast_unary.comp
            (ComputableInPolyTime.unary_mul' (hn.comp hxlt_x)
              (ComputableInPolyTime.unary_sub' (hm.comp hxlt_x) (ComputableInPolyTime.const 1))))
      have hl2Q : ComputableInPolyTime (fun q : (FlatRRRS × ℕ) × ℕ ↦ ((q.1.2 : ℤ) : ℚ))
          encXLT encRat :=
        ComputableInPolyTime.rat_intCast.comp
          (ComputableInPolyTime.intBin_natCast_unary.comp hxlt_l2)
      exact ComputableInPolyTime.ite
        (ComputableInPolyTime.intBin_isZero.comp hd)
        (ComputableInPolyTime.const (0 : ℚ))
        (ComputableInPolyTime.rat_div'
          (ComputableInPolyTime.rat_sub' (hrQ.comp hxlt_x) hl2Q)
          (ComputableInPolyTime.rat_intCast.comp hd))
    · have hq := ComputableInPolyTime.snd encXL encRat
      have h0 := ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hq
      have h1 := ComputableInPolyTime.rat_le' hq (ComputableInPolyTime.const (1 : ℚ))
      exact ComputableInPolyTime.bool_and.comp (h0.prod h1)
  exact (ComputableInPolyTime.listAppend encRat).comp (hrecips.prod hfracs)

/-- Flat cost of selecting item `(it, pIdx)` in group `g` for `(β, γ)`. -/
def flatItemCost (g : FlatGroup) (β γ : ℚ) (it : FlatItem) (pIdx : ℕ) : ℚ :=
  let other : List (ℚ × ℚ) :=
    (g.zipIdx.filter fun q ↦ q.2 != pIdx).flatMap fun q ↦
      [(q.1.1.2, β), (q.1.1.2 + q.1.2, 1 - β)]
  let sorted := sortFlatPieces other
  let gLow := if decide (γ ≤ β) then γ else β
  let gHigh := if decide (0 ≤ γ - β) then γ - β else 0
  it.1.1 + it.1.2 * gLow + (it.1.2 + it.2) * gHigh + flatGreedyCost sorted (1 - γ)

/-- Unfolding equation for `flatItemCost`. -/
theorem flatItemCost_eq (g : FlatGroup) (β γ : ℚ) (it : FlatItem) (pIdx : ℕ) :
    flatItemCost g β γ it pIdx =
      let other : List (ℚ × ℚ) :=
        (g.zipIdx.filter fun q ↦ q.2 != pIdx).flatMap fun q ↦
          [(q.1.1.2, β), (q.1.1.2 + q.1.2, 1 - β)]
      it.1.1 + it.1.2 * min γ β + (it.1.2 + it.2) * max 0 (γ - β) +
        flatGreedyCost (sortFlatPieces other) (1 - γ) := by
  unfold flatItemCost
  have h1 : (if decide (γ ≤ β) then γ else β) = min γ β := by
    by_cases h : γ ≤ β
    · simp [h]
    · simp [h, le_of_not_ge h]
  have h2 : (if decide (0 ≤ γ - β) then γ - β else 0) = max 0 (γ - β) := by
    by_cases h : 0 ≤ γ - β
    · simp [h]
    · simp [h, le_of_not_ge h]
  simp only [h1, h2]

private theorem flatItemCost_polyTime :
    ComputableInPolyTime
      (fun q : ((FlatGroup × ℚ) × ℚ) × (FlatItem × ℕ) ↦
        flatItemCost q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encFlatGroup encRat) encRat) (encPair encFlatItem encUnary))
      encRat := by
  unfold flatItemCost
  let encA := encPair encFlatGroup encRat
  let encB := encPair encA encRat
  let encC := encPair encFlatItem encUnary
  let encQ := encPair encB encC
  let encP := encPair encRat encRat
  have hqB := ComputableInPolyTime.fst encB encC
  have hqC := ComputableInPolyTime.snd encB encC
  have hqA := (ComputableInPolyTime.fst encA encRat).comp hqB
  have hg := (ComputableInPolyTime.fst encFlatGroup encRat).comp hqA
  have hβ := (ComputableInPolyTime.snd encFlatGroup encRat).comp hqA
  have hγ := (ComputableInPolyTime.snd encA encRat).comp hqB
  have hit := (ComputableInPolyTime.fst encFlatItem encUnary).comp hqC
  have hpIdx := (ComputableInPolyTime.snd encFlatItem encUnary).comp hqC
  have hC := (ComputableInPolyTime.fst encRat encRat).comp
    ((ComputableInPolyTime.fst encP encRat).comp hit)
  have hcNom := (ComputableInPolyTime.snd encRat encRat).comp
    ((ComputableInPolyTime.fst encP encRat).comp hit)
  have hdel := (ComputableInPolyTime.snd encP encRat).comp hit
  have hfilt : ComputableInPolyTime
      (fun q : ((FlatGroup × ℚ) × ℚ) × (FlatItem × ℕ) ↦
        q.1.1.1.zipIdx.filter fun r ↦ r.2 != q.2.2)
      encQ (encList encC) := by
    refine ComputableInPolyTime.filterWithInput (encA := encC)
      ((ComputableInPolyTime.zipIdx encFlatItem).comp hg) ?_
    have hrIdx := (ComputableInPolyTime.snd encFlatItem encUnary).comp
      (ComputableInPolyTime.snd encQ encC)
    have hqIdx := hpIdx.comp (ComputableInPolyTime.fst encQ encC)
    exact (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_beq hrIdx hqIdx)).of_enc_eq fun _ ↦ by simp [bne]
  have hother : ComputableInPolyTime
      (fun q : ((FlatGroup × ℚ) × ℚ) × (FlatItem × ℕ) ↦
        (q.1.1.1.zipIdx.filter fun r ↦ r.2 != q.2.2).flatMap fun r ↦
          [(r.1.1.2, q.1.1.2), (r.1.1.2 + r.1.2, 1 - q.1.1.2)])
      encQ (encList encP) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encC) hfilt ?_
    have hrit := (ComputableInPolyTime.fst encFlatItem encUnary).comp
      (ComputableInPolyTime.snd encQ encC)
    have hc1 := (ComputableInPolyTime.snd encRat encRat).comp
      ((ComputableInPolyTime.fst encP encRat).comp hrit)
    have hd1 := (ComputableInPolyTime.snd encP encRat).comp hrit
    have hβ1 := hβ.comp (ComputableInPolyTime.fst encQ encC)
    have hp1 := hc1.prod hβ1
    have hp2 := (ComputableInPolyTime.rat_add' hc1 hd1).prod
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ)) hβ1)
    have htail := (ComputableInPolyTime.cons encP).comp
      (hp2.prod (ComputableInPolyTime.const (encOut := encList encP) ([] : List (ℚ × ℚ))))
    exact (ComputableInPolyTime.cons encP).comp (hp1.prod htail)
  have hgreed := flatGreedyCost_polyTime.comp
    ((sortFlatPieces_polyTime.comp hother).prod
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ)) hγ))
  have hgLow := ComputableInPolyTime.ite (ComputableInPolyTime.rat_le' hγ hβ) hγ hβ
  have hγSub := ComputableInPolyTime.rat_sub' hγ hβ
  have hgHigh := ComputableInPolyTime.ite
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hγSub)
    hγSub (ComputableInPolyTime.const (0 : ℚ))
  exact ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_add' hC (ComputableInPolyTime.rat_mul' hcNom hgLow))
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_add' hcNom hdel) hgHigh))
    hgreed

/-- Flat per-group optimal arc entry `(f_i^\gamma, j_i^\gamma)` for a given `γ`, returning `none`
when `γ` is invalid for group `g` or `g` is empty. -/
def flatGroupArcEntry (g : FlatGroup) (β γ : ℚ) : Option (ℚ × ℕ) :=
  if decide (0 ≤ γ) && decide (γ ≤ 1) && (!(g.length == 1) || decide (γ = 1)) then
    (g.zipIdx.map fun p ↦ some (flatItemCost g β γ p.1 p.2, p.2)).foldl flatOptMin none
  else
    none

/-- Unfolding equation for `flatGroupArcEntry`. -/
theorem flatGroupArcEntry_eq (g : FlatGroup) (β γ : ℚ) :
    flatGroupArcEntry g β γ =
      if decide (0 ≤ γ) && decide (γ ≤ 1) && (!(g.length == 1) || decide (γ = 1)) then
        (g.zipIdx.map fun p ↦ some (flatItemCost g β γ p.1 p.2, p.2)).foldl flatOptMin none
      else none := by
  unfold flatGroupArcEntry; rfl

private theorem flatGroupArcEntry_polyTime :
    ComputableInPolyTime (fun q : (FlatGroup × ℚ) × ℚ ↦ flatGroupArcEntry q.1.1 q.1.2 q.2)
      (encPair (encPair encFlatGroup encRat) encRat) (encOption (encPair encRat encUnary)) := by
  unfold flatGroupArcEntry
  let encA := encPair encFlatGroup encRat
  let encQ := encPair encA encRat
  let encC := encPair encFlatItem encUnary
  have hg := (ComputableInPolyTime.fst encFlatGroup encRat).comp
    (ComputableInPolyTime.fst encA encRat)
  have hγ := ComputableInPolyTime.snd encA encRat
  have h1 := ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hγ
  have h2 := ComputableInPolyTime.rat_le' hγ (ComputableInPolyTime.const (1 : ℚ))
  have h3 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encFlatItem).comp hg)
      (ComputableInPolyTime.const 1))
  have h4 := ComputableInPolyTime.rat_eq' hγ (ComputableInPolyTime.const (1 : ℚ))
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod
      (ComputableInPolyTime.bool_or' h3 h4))
  have hlist : ComputableInPolyTime
      (fun q : (FlatGroup × ℚ) × ℚ ↦
        q.1.1.zipIdx.map fun p ↦ some (flatItemCost q.1.1 q.1.2 q.2 p.1 p.2, p.2))
      encQ (encList (encOption (encPair encRat encUnary))) :=
    ComputableInPolyTime.mapWithInput (encA := encC)
      ((ComputableInPolyTime.zipIdx encFlatItem).comp hg)
      ((ComputableInPolyTime.optionSome (encPair encRat encUnary)).comp
        (flatItemCost_polyTime.prod
          ((ComputableInPolyTime.snd encFlatItem encUnary).comp
            (ComputableInPolyTime.snd encQ encC))))
  exact ComputableInPolyTime.ite hcond (foldl_flatOptMin_polyTime hlist)
    (ComputableInPolyTime.const none)

/-- Flat arc-cost table for one group across all `m + 2` tag codes. -/
def flatGroupTable (m : ℕ) (β : ℚ) (g : FlatGroup) : List (Option (ℚ × ℕ)) :=
  (List.range (m + 2)).map fun t ↦ flatGroupArcEntry g β (tagCodeVal β t)

/-- All `n` group arc-cost tables for `(x, β)`. -/
def flatAllTables (x : FlatRRRS) (β : ℚ) : List (List (Option (ℚ × ℕ))) :=
  let m := maxGroupSizeFlat x.1.1
  x.1.1.map fun g ↦ flatGroupTable m β g

/-- Indexed lookup into `flatAllTables` for valid group `i` and tag code `t`. -/
theorem flatAllTables_getD (x : FlatRRRS) (β : ℚ) {i t : ℕ}
    (hi : i < x.1.1.length) (ht : t < maxGroupSizeFlat x.1.1 + 2) :
    ((flatAllTables x β).getD i []).getD t none =
      flatGroupArcEntry (x.1.1.getD i []) β (tagCodeVal β t) := by
  unfold flatAllTables flatGroupTable
  dsimp only
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [ht]), Option.map_some,
    Option.getD_some, List.getElem_range]
  rfl

private theorem tagCodeVal_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ tagCodeVal p.1 p.2)
      (encPair encRat encUnary) encRat := by
  unfold tagCodeVal
  have hβ := ComputableInPolyTime.fst encRat encUnary
  have ht := ComputableInPolyTime.snd encRat encUnary
  have h0 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)
  have h1 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 1)
  have hsub := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ))
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_intCast.comp
        (ComputableInPolyTime.intBin_natCast_unary.comp
          (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 2))))
      hβ)
  exact ComputableInPolyTime.ite h0 (ComputableInPolyTime.const (0 : ℚ))
    (ComputableInPolyTime.ite h1 hβ hsub)

private theorem flatGroupTable_polyTime :
    ComputableInPolyTime (fun q : (ℕ × ℚ) × FlatGroup ↦ flatGroupTable q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encRat) encFlatGroup)
      (encList (encOption (encPair encRat encUnary))) := by
  let encQ := encPair (encPair encUnary encRat) encFlatGroup
  have hm : ComputableInPolyTime (fun q : (ℕ × ℚ) × FlatGroup ↦ q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encRat).comp
      (ComputableInPolyTime.fst (encPair encUnary encRat) encFlatGroup)
  have hrng : ComputableInPolyTime (fun q : (ℕ × ℚ) × FlatGroup ↦ List.range (q.1.1 + 2))
      encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2))
  have hβ : ComputableInPolyTime (fun q : ((ℕ × ℚ) × FlatGroup) × ℕ ↦ q.1.1.2)
      (encPair encQ encUnary) encRat :=
    (ComputableInPolyTime.snd encUnary encRat).comp
      ((ComputableInPolyTime.fst (encPair encUnary encRat) encFlatGroup).comp
        (ComputableInPolyTime.fst encQ encUnary))
  have hg : ComputableInPolyTime (fun q : ((ℕ × ℚ) × FlatGroup) × ℕ ↦ q.1.2)
      (encPair encQ encUnary) encFlatGroup :=
    (ComputableInPolyTime.snd (encPair encUnary encRat) encFlatGroup).comp
      (ComputableInPolyTime.fst encQ encUnary)
  have ht : ComputableInPolyTime (fun q : ((ℕ × ℚ) × FlatGroup) × ℕ ↦ q.2)
      (encPair encQ encUnary) encUnary :=
    ComputableInPolyTime.snd encQ encUnary
  have htag : ComputableInPolyTime (fun q : ((ℕ × ℚ) × FlatGroup) × ℕ ↦ tagCodeVal q.1.1.2 q.2)
      (encPair encQ encUnary) encRat :=
    (tagCodeVal_polyTime.comp (hβ.prod ht)).of_enc_eq fun _ ↦ rfl
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℚ) × FlatGroup) × ℕ ↦ flatGroupArcEntry q.1.2 q.1.1.2 (tagCodeVal q.1.1.2 q.2))
      (encPair encQ encUnary) (encOption (encPair encRat encUnary)) :=
    (flatGroupArcEntry_polyTime.comp ((hg.prod hβ).prod htag)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrng).of_enc_eq fun _ ↦ rfl

private theorem flatRRRS_groups_polyTime :
    ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ p.1.1.1)
      (encPair encFlatRRRS encRat) (encList encFlatGroup) :=
  (ComputableInPolyTime.fst (encList encFlatGroup) encNat).comp
    ((ComputableInPolyTime.fst (encPair (encList encFlatGroup) encNat) encRat).comp
      (ComputableInPolyTime.fst encFlatRRRS encRat))

private theorem flatAllTables_polyTime :
    ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ flatAllTables p.1 p.2)
      (encPair encFlatRRRS encRat)
      (encList (encList (encOption (encPair encRat encUnary)))) := by
  let encIn := encPair encFlatRRRS encRat
  have hgroups := flatRRRS_groups_polyTime
  have hm : ComputableInPolyTime (fun q : (FlatRRRS × ℚ) × FlatGroup ↦ maxGroupSizeFlat q.1.1.1.1)
      (encPair encIn encFlatGroup) encUnary :=
    (maxGroupSizeFlat_polyTime.comp
      (hgroups.comp (ComputableInPolyTime.fst encIn encFlatGroup))).of_enc_eq fun _ ↦ rfl
  have hβ : ComputableInPolyTime (fun q : (FlatRRRS × ℚ) × FlatGroup ↦ q.1.2)
      (encPair encIn encFlatGroup) encRat :=
    (ComputableInPolyTime.snd encFlatRRRS encRat).comp (ComputableInPolyTime.fst encIn encFlatGroup)
  have hg : ComputableInPolyTime (fun q : (FlatRRRS × ℚ) × FlatGroup ↦ q.2)
      (encPair encIn encFlatGroup) encFlatGroup :=
    ComputableInPolyTime.snd encIn encFlatGroup
  have hbody : ComputableInPolyTime
      (fun q : (FlatRRRS × ℚ) × FlatGroup ↦ flatGroupTable (maxGroupSizeFlat q.1.1.1.1) q.1.2 q.2)
      (encPair encIn encFlatGroup) (encList (encOption (encPair encRat encUnary))) :=
    (flatGroupTable_polyTime.comp ((hm.prod hβ).prod hg)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hgroups).of_enc_eq fun _ ↦ rfl

/-- DP layer type: list of optional `(cost, choices)` pairs. -/
abbrev FlatDPLayer := List (Option (ℚ × List ℕ))

/-- Encoding of `FlatDPLayer`. -/
abbrev encFlatDPLayer : FlatDPLayer ↪ List Bool :=
  encList (encOption encFlatOut)

/-- Base DP layer at `k = n` (`(n + 1) * (n * m + 1)` entries). -/
def flatDPBaseLayer (x : FlatRRRS) (β : ℚ) : FlatDPLayer :=
  let n := x.1.1.length
  let m := maxGroupSizeFlat x.1.1
  let rQ : ℚ := (x.1.2 : ℚ)
  (List.range (n + 1)).flatMap fun (a : ℕ) ↦
    (List.range (n * m + 1)).map fun (bIdx : ℕ) ↦
      let lab : ℚ := ((a : ℤ) : ℚ) +
        (((bIdx : ℤ) - ((n * (m - 1) : ℕ) : ℤ) : ℤ) : ℚ) * β
      if decide (rQ ≤ lab) then some (0, []) else none

/-- Length of `flatDPBaseLayer`. -/
theorem flatDPBaseLayer_length (x : FlatRRRS) (β : ℚ) :
    (flatDPBaseLayer x β).length =
      (x.1.1.length + 1) * (x.1.1.length * maxGroupSizeFlat x.1.1 + 1) := by
  unfold flatDPBaseLayer
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem flatMap_range_getD_aux {α : Type} (R W : ℕ) (f : ℕ → ℕ → α) (d : α)
    {a b : ℕ} (ha : a < R) (hb : b < W) :
    ((List.range R).flatMap fun i ↦ (List.range W).map fun j ↦ f i j).getD (a * W + b) d =
      f a b := by
  induction R with
  | zero => omega
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen_pre : ((List.range r).flatMap fun i ↦ (List.range W).map fun j ↦ f i j).length =
        r * W := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    by_cases hlt : a < r
    · have hidx : a * W + b < r * W := by nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using ih hlt
    · have har : a = r := by omega
      subst har
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_pre,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [hb]), Option.getD_some,
        List.getElem_map, List.getElem_range]

/-- Indexed lookup into `flatDPBaseLayer`. -/
theorem flatDPBaseLayer_getD (x : FlatRRRS) (β : ℚ) {a bIdx : ℕ}
    (ha : a < x.1.1.length + 1) (hb : bIdx < x.1.1.length * maxGroupSizeFlat x.1.1 + 1) :
    (flatDPBaseLayer x β).getD (a * (x.1.1.length * maxGroupSizeFlat x.1.1 + 1) + bIdx) none =
      if decide ((x.1.2 : ℚ) ≤ (a : ℚ) +
        (((bIdx : ℤ) - ((x.1.1.length * (maxGroupSizeFlat x.1.1 - 1) : ℕ) : ℤ) : ℤ) : ℚ) * β)
      then some (0, []) else none := by
  unfold flatDPBaseLayer
  dsimp only
  rw [flatMap_range_getD_aux _ _ _ none ha hb]
  simp

private theorem flatDPBaseLayer_polyTime :
    ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ flatDPBaseLayer p.1 p.2)
      (encPair encFlatRRRS encRat) encFlatDPLayer := by
  unfold flatDPBaseLayer
  let encIn := encPair encFlatRRRS encRat
  let encInA := encPair encIn encUnary
  let encInAB := encPair encInA encUnary
  have hgroups := flatRRRS_groups_polyTime
  have hn := (ComputableInPolyTime.length_list encFlatGroup).comp hgroups
  have hm := maxGroupSizeFlat_polyTime.comp hgroups
  have hrQ : ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ (p.1.1.2 : ℚ)) encIn encRat :=
    ComputableInPolyTime.rat_natCast.comp
      ((ComputableInPolyTime.snd (encList encFlatGroup) encNat).comp
        ((ComputableInPolyTime.fst (encPair (encList encFlatGroup) encNat) encRat).comp
          (ComputableInPolyTime.fst encFlatRRRS encRat)))
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))) ?_
  have hfstA := ComputableInPolyTime.fst encIn encUnary
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hn.comp hfstA) (hm.comp hfstA))
        (ComputableInPolyTime.const 1))) ?_
  have hInAB := hfstA.comp (ComputableInPolyTime.fst encInA encUnary)
  have ha := (ComputableInPolyTime.snd encIn encUnary).comp
    (ComputableInPolyTime.fst encInA encUnary)
  have hb := ComputableInPolyTime.snd encInA encUnary
  have haQ := ComputableInPolyTime.rat_intCast.comp
    (ComputableInPolyTime.intBin_natCast_unary.comp ha)
  have hdiff := ComputableInPolyTime.rat_intCast.comp
    (ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_natCast_unary.comp hb)
      (ComputableInPolyTime.intBin_natCast_unary.comp
        (ComputableInPolyTime.unary_mul' (hn.comp hInAB)
          (ComputableInPolyTime.unary_sub' (hm.comp hInAB) (ComputableInPolyTime.const 1)))))
  have hβ := (ComputableInPolyTime.snd encFlatRRRS encRat).comp hInAB
  have hlab := ComputableInPolyTime.rat_add' haQ (ComputableInPolyTime.rat_mul' hdiff hβ)
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.rat_le' (hrQ.comp hInAB) hlab)
    (ComputableInPolyTime.const (some ((0 : ℚ), ([] : List ℕ))))
    (ComputableInPolyTime.const none)

/-- One candidate transition from `(k, a, bIdx)` along tag code `t`. -/
def flatRelaxOneTag (k m a bIdx : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : FlatDPLayer) (t : ℕ) : Option (ℚ × List ℕ) :=
  let a' := a + tagCodeAInc t
  let b' := bIdx + tagCodeBShift m t
  let nextIdx := a' * ((k + 1) * m + 1) + b'
  (tab.getD t none).elim none fun fp ↦
    (nextLayer.getD nextIdx none).elim none fun np ↦
      some (fp.1 + np.1, fp.2 :: np.2)

/-- Unfolding equation for `flatRelaxOneTag`. -/
theorem flatRelaxOneTag_eq (k m a bIdx : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : FlatDPLayer) (t : ℕ) :
    flatRelaxOneTag k m a bIdx tab nextLayer t =
      (tab.getD t none).elim none fun fp ↦
        (nextLayer.getD ((a + tagCodeAInc t) * ((k + 1) * m + 1) + (bIdx + tagCodeBShift m t))
          none).elim none fun np ↦
          some (fp.1 + np.1, fp.2 :: np.2) := by
  unfold flatRelaxOneTag; rfl

/-- Relax all `m + 2` tags from state `(k, a, bIdx)`. -/
def flatRelaxTags (k m a bIdx : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : FlatDPLayer) : Option (ℚ × List ℕ) :=
  ((List.range (m + 2)).map fun t ↦
    flatRelaxOneTag k m a bIdx tab nextLayer t).foldl flatOptMin none

/-- Unfolding equation for `flatRelaxTags`. -/
theorem flatRelaxTags_eq (k m a bIdx : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : FlatDPLayer) :
    flatRelaxTags k m a bIdx tab nextLayer =
      ((List.range (m + 2)).map fun t ↦ flatRelaxOneTag k m a bIdx tab nextLayer t).foldl
        flatOptMin none := by
  unfold flatRelaxTags; rfl

/-- One backward DP step: given parameter `((n, m), tables)` and state `(d, nextLayer)`,
computes `(d + 1, curLayer)` at layer `k = n - (d + 1)`. -/
def flatDPStep (par : (ℕ × ℕ) × List (List (Option (ℚ × ℕ))))
    (st : ℕ × FlatDPLayer) : ℕ × FlatDPLayer :=
  let n := par.1.1
  let m := par.1.2
  let k := n - (st.1 + 1)
  let tab := par.2.getD k []
  let curLayer : FlatDPLayer :=
    (List.range (k + 1)).flatMap fun a ↦
      (List.range (k * m + 1)).map fun bIdx ↦
        flatRelaxTags k m a bIdx tab st.2
  (st.1 + 1, curLayer)

/-- Step counter increment of `flatDPStep`. -/
theorem flatDPStep_fst (par : (ℕ × ℕ) × List (List (Option (ℚ × ℕ)))) (st : ℕ × FlatDPLayer) :
    (flatDPStep par st).1 = st.1 + 1 := by
  unfold flatDPStep; rfl

/-- Layer length of `flatDPStep`. -/
theorem flatDPStep_snd_length (par : (ℕ × ℕ) × List (List (Option (ℚ × ℕ))))
    (st : ℕ × FlatDPLayer) :
    let k := par.1.1 - (st.1 + 1)
    (flatDPStep par st).2.length = (k + 1) * (k * par.1.2 + 1) := by
  unfold flatDPStep
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-- Indexed lookup into `(flatDPStep par st).2`. -/
theorem flatDPStep_snd_getD (par : (ℕ × ℕ) × List (List (Option (ℚ × ℕ))))
    (st : ℕ × FlatDPLayer) {a bIdx : ℕ}
    (ha : a < par.1.1 - (st.1 + 1) + 1) (hb : bIdx < (par.1.1 - (st.1 + 1)) * par.1.2 + 1) :
    let k := par.1.1 - (st.1 + 1)
    (flatDPStep par st).2.getD (a * (k * par.1.2 + 1) + bIdx) none =
      flatRelaxTags k par.1.2 a bIdx (par.2.getD k []) st.2 := by
  unfold flatDPStep
  exact flatMap_range_getD_aux _ _ _ none ha hb

private theorem flatDPStep_polyTime :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List (Option (ℚ × ℕ)))) × (ℕ × FlatDPLayer) ↦
        flatDPStep q.1 q.2)
      (encPair (encPair (encPair encUnary encUnary)
        (encList (encList (encOption (encPair encRat encUnary)))))
        (encPair encUnary encFlatDPLayer))
      (encPair encUnary encFlatDPLayer) := by
  unfold flatDPStep
  let encEntry := encOption (encPair encRat encUnary)
  let encTab := encList encEntry
  let encPar := encPair (encPair encUnary encUnary) (encList encTab)
  let encSt := encPair encUnary encFlatDPLayer
  let encQ := encPair encPar encSt
  have hPar := ComputableInPolyTime.fst encPar encSt
  have hSt := ComputableInPolyTime.snd encPar encSt
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encTab)).comp hPar)
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encTab)).comp hPar)
  have htabs := (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encTab)).comp hPar
  have hd := (ComputableInPolyTime.fst encUnary encFlatDPLayer).comp hSt
  have hnext := (ComputableInPolyTime.snd encUnary encFlatDPLayer).comp hSt
  have hk := ComputableInPolyTime.unary_sub' hn
    (ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1))
  have hcur : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List (Option (ℚ × ℕ)))) × (ℕ × FlatDPLayer) ↦
        (List.range (q.1.1.1 - (q.2.1 + 1) + 1)).flatMap fun a ↦
          (List.range ((q.1.1.1 - (q.2.1 + 1)) * q.1.1.2 + 1)).map fun bIdx ↦
            flatRelaxTags (q.1.1.1 - (q.2.1 + 1)) q.1.1.2 a bIdx
              (q.1.2.getD (q.1.1.1 - (q.2.1 + 1)) []) q.2.2)
      encQ encFlatDPLayer := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1))) ?_
    let encQA := encPair encQ encUnary
    have hQA_Q := ComputableInPolyTime.fst encQ encUnary
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (hk.comp hQA_Q) (hm.comp hQA_Q))
          (ComputableInPolyTime.const 1))) ?_
    unfold flatRelaxTags
    refine foldl_flatOptMin_polyTime ?_
    let encQAB := encPair encQA encUnary
    have hQAB_QA := ComputableInPolyTime.fst encQA encUnary
    have hQAB_Q := hQA_Q.comp hQAB_QA
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' (hm.comp hQAB_Q) (ComputableInPolyTime.const 2))) ?_
    unfold flatRelaxOneTag tagCodeAInc tagCodeBShift
    let encInner := encPair encQAB encUnary
    have hIn_QAB := ComputableInPolyTime.fst encQAB encUnary
    have hIn_Q := hQAB_Q.comp hIn_QAB
    have haI := (ComputableInPolyTime.snd encQ encUnary).comp (hQAB_QA.comp hIn_QAB)
    have hbI := (ComputableInPolyTime.snd encQA encUnary).comp hIn_QAB
    have htI := ComputableInPolyTime.snd encQAB encUnary
    have hmI := hm.comp hIn_Q
    have hkI := hk.comp hIn_Q
    have hfp := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (htabs.comp hIn_Q) hkI []) htI none
    have ht0 := ComputableInPolyTime.unary_beq htI (ComputableInPolyTime.const 0)
    have ht1 := ComputableInPolyTime.unary_beq htI (ComputableInPolyTime.const 1)
    have haInc : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × List (List (Option (ℚ × ℕ)))) × ℕ × FlatDPLayer) × ℕ) × ℕ) × ℕ ↦
          if q.2 == 0 then 0 else if q.2 == 1 then 0 else 1) encInner encUnary :=
      ComputableInPolyTime.ite ht0 (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.ite ht1 (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.const 1))
    have hbShift := ComputableInPolyTime.ite ht0
      (ComputableInPolyTime.unary_sub' hmI (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.ite ht1 hmI
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_sub' hmI (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.unary_sub' htI (ComputableInPolyTime.const 2))))
    have hnextIdx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' haI haInc)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add' hkI (ComputableInPolyTime.const 1)) hmI)
          (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.unary_add' hbI hbShift)
    refine ComputableInPolyTime.optionElimWithInput hfp (ComputableInPolyTime.const none) ?_
    let encInFP := encPair encInner (encPair encRat encUnary)
    have hfp_In := ComputableInPolyTime.fst encInner (encPair encRat encUnary)
    have hnp := ComputableInPolyTime.listGetDWithInput
      ((hnext.comp hIn_Q).comp hfp_In) (hnextIdx.comp hfp_In) none
    refine ComputableInPolyTime.optionElimWithInput hnp (ComputableInPolyTime.const none) ?_
    let encAll := encPair encInFP encFlatOut
    have hFP := (ComputableInPolyTime.snd encInner (encPair encRat encUnary)).comp
      (ComputableInPolyTime.fst encInFP encFlatOut)
    have hNP := ComputableInPolyTime.snd encInFP encFlatOut
    refine (ComputableInPolyTime.optionSome encFlatOut).comp ?_
    exact (ComputableInPolyTime.rat_add'
        ((ComputableInPolyTime.fst encRat encUnary).comp hFP)
        ((ComputableInPolyTime.fst encRat (encList encUnary)).comp hNP)).prod
      ((ComputableInPolyTime.cons encUnary).comp
        (((ComputableInPolyTime.snd encRat encUnary).comp hFP).prod
          ((ComputableInPolyTime.snd encRat (encList encUnary)).comp hNP)))
  exact (ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)).prod hcur

/-- Solve one candidate `β` in flat binary-encodable form (returning `none` if `β ∉ [0, 1]`). -/
def flatSolveForBeta (x : FlatRRRS) (β : ℚ) : Option (ℚ × List ℕ) :=
  if decide (0 ≤ β) && decide (β ≤ 1) then
    let n := x.1.1.length
    let m := maxGroupSizeFlat x.1.1
    let tables := flatAllTables x β
    let finalState := (flatDPStep ((n, m), tables))^[n] (0, flatDPBaseLayer x β)
    (finalState.2.getD 0 none).map fun p ↦ (p.1 + β * x.2, p.2)
  else
    none

/-- Unfolding equation for `flatSolveForBeta` when `β ∈ [0, 1]`. -/
theorem flatSolveForBeta_eq (x : FlatRRRS) {β : ℚ} (hβ : 0 ≤ β ∧ β ≤ 1) :
    flatSolveForBeta x β =
      let n := x.1.1.length
      let m := maxGroupSizeFlat x.1.1
      let finalState := (flatDPStep ((n, m), flatAllTables x β))^[n] (0, flatDPBaseLayer x β)
      (finalState.2.getD 0 none).map fun p ↦ (p.1 + β * x.2, p.2) := by
  unfold flatSolveForBeta
  simp [hβ.1, hβ.2]

/-- All rational numbers occurring anywhere in a `FlatRRRS` instance. -/
private def flatAllRats (x : FlatRRRS) : List ℚ :=
  x.2 :: x.1.1.flatMap fun g ↦ g.flatMap fun it ↦ [it.1.1, it.1.2, it.2]

private theorem flatAllRats_sum_len_le (x : FlatRRRS) :
    ((flatAllRats x).map fun q ↦ (encRat q).length).sum ≤ (encFlatRRRS x).length := by
  have h1 : ∀ g : FlatGroup,
      ((g.flatMap fun it ↦ [it.1.1, it.1.2, it.2]).map fun q ↦ (encRat q).length).sum ≤
        (encFlatGroup g).length := by
    intro g
    induction g with
    | nil => simp
    | cons it g ih =>
      have hit := sum_length_encRat_le_encFlatItem it
      have hcons := length_encFlatGroup_cons_ge it g
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at ih ⊢
      omega
  have h2 : ((x.1.1.flatMap fun g ↦ g.flatMap fun it ↦ [it.1.1, it.1.2, it.2]).map
      fun q ↦ (encRat q).length).sum ≤ (encList encFlatGroup x.1.1).length := by
    induction x.1.1 with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, encList_cons,
        List.length_append, length_frame]
      have hg := h1 g
      omega
  have hx := length_encFlatRRRS_ge x
  simp only [flatAllRats, List.map_cons, List.sum_cons]
  omega

private theorem flatAllTables_entry_bound (x : FlatRRRS) (β : ℚ) (hβ : 0 ≤ β ∧ β ≤ 1) :
    let L := (encPair encFlatRRRS encRat (x, β)).length
    let Din := ((flatAllRats x).map (·.den)).prod
    ∀ tab ∈ flatAllTables x β, ∀ entry ∈ tab, ∀ c idx, entry = some (c, idx) →
      c.den ∣ Din * β.den ∧ |c| ≤ ((4 * L + 6 : ℕ) : ℚ) * (2 ^ L : ℚ) ∧
      idx ≤ maxGroupSizeFlat x.1.1 := by
  dsimp only
  generalize hL_eq : (encPair encFlatRRRS encRat (x, β)).length = L
  generalize hDin_eq : ((flatAllRats x).map (·.den)).prod = Din
  intro tab htab entry hentry c idx hEq
  have hDin_pos : 0 < Din := hDin_eq ▸ list_prod_den_pos (flatAllRats x)
  have hD_pos : 0 < Din * β.den := Nat.mul_pos hDin_pos β.den_pos
  have hLx : (encFlatRRRS x).length ≤ L := hL_eq ▸ length_le_encPair_left encFlatRRRS encRat (x, β)
  have hmem_rat : ∀ q ∈ flatAllRats x, q.den ∣ Din ∧ |q| ≤ (2 ^ L : ℚ) := by
    intro q hq
    refine ⟨hDin_eq ▸ List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩),
      (rat_abs_le_two_pow_enc q).trans ?_⟩
    have hq_le : (encRat q).length ≤ L := by
      have h1 : (encRat q).length ≤ ((flatAllRats x).map fun r ↦ (encRat r).length).sum :=
        List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (h1.trans (flatAllRats_sum_len_le x)).trans hLx
    exact_mod_cast Nat.pow_le_pow_right (by omega) hq_le
  simp only [flatAllTables, List.mem_map] at htab
  obtain ⟨g, hg_mem, rfl⟩ := htab
  have hg_len_le : g.length ≤ maxGroupSizeFlat x.1.1 := by
    have hgen : ∀ (l : List FlatGroup) (acc : ℕ), g ∈ l →
        g.length ≤ l.foldl (fun a g' ↦ max a g'.length) acc := by
      intro l
      induction l with
      | nil => intro _ h; exact absurd h List.not_mem_nil
      | cons g0 gs ih =>
        intro acc hg0
        rcases List.mem_cons.mp hg0 with rfl | hgs
        · have hmono : ∀ (l' : List FlatGroup) (a : ℕ),
              a ≤ l'.foldl (fun u v ↦ max u v.length) a := by
            intro l'; induction l' with
            | nil => intro a; exact le_rfl
            | cons _ _ ih' => intro a; exact (le_max_left _ _).trans (ih' _)
          exact (le_max_right acc g.length).trans (hmono gs _)
        · exact ih _ hgs
    exact hgen x.1.1 0 hg_mem
  have hm_le_L : maxGroupSizeFlat x.1.1 ≤ L :=
    (maxGroupSizeFlat_le_enc x.1.1).trans
      ((length_le_encPair_left (encList encFlatGroup) encNat x.1).trans
        ((length_le_encPair_left (encPair (encList encFlatGroup) encNat) encRat x).trans hLx))
  simp only [flatGroupTable, List.mem_map, List.mem_range] at hentry
  obtain ⟨t, _, hentry_eq⟩ := hentry
  rw [← hentry_eq] at hEq
  unfold flatGroupArcEntry at hEq
  split_ifs at hEq with hcond
  · set γ := tagCodeVal β t
    have hγ01 : 0 ≤ γ ∧ γ ≤ 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hcond.1.1, hcond.1.2⟩
    have hγ_den : γ.den ∣ β.den := by
      dsimp only [γ, tagCodeVal]
      split_ifs
      · simp
      · exact dvd_refl _
      · have hm1 : ((((t - 2 : ℕ) : ℤ) : ℚ) * β).den ∣ 1 * β.den :=
          den_dvd_mul Nat.one_pos β.den_pos (by simp) (dvd_refl _)
        rw [one_mul] at hm1
        exact den_dvd_sub β.den_pos (by simp) hm1
    have hfold_mem : ∀ (l : List (Option (ℚ × ℕ))) (acc : Option (ℚ × ℕ)),
        l.foldl flatOptMin acc = some (c, idx) →
        acc = some (c, idx) ∨ some (c, idx) ∈ l := by
      intro l
      induction l with
      | nil => intro acc h; exact Or.inl h
      | cons a l ih =>
        intro acc h
        rcases ih _ h with h1 | h2
        · rcases flatOptMin_eq_some_or h1 with hacc | ha
          · exact Or.inl hacc
          · exact Or.inr (List.mem_cons.mpr (Or.inl ha.symm))
        · exact Or.inr (List.mem_cons_of_mem a h2)
    rcases hfold_mem _ none hEq with hnone | hmem
    · cases hnone
    · simp only [List.mem_map] at hmem
      obtain ⟨⟨it, pIdx⟩, hp_mem, hp_eq⟩ := hmem
      simp only [Option.some.injEq, Prod.mk.injEq] at hp_eq
      obtain ⟨rfl, rfl⟩ := hp_eq
      have hp_lt : pIdx < g.length := by have := List.mem_zipIdx hp_mem; omega
      have hit_mem : it ∈ g := by
        have h := List.mem_zipIdx hp_mem; rw [h.2.2]; exact List.getElem_mem (by omega)
      have hitem_rats : ∀ it' ∈ g,
          it'.1.1.den ∣ Din ∧ |it'.1.1| ≤ (2 ^ L : ℚ) ∧
          it'.1.2.den ∣ Din ∧ |it'.1.2| ≤ (2 ^ L : ℚ) ∧
          it'.2.den ∣ Din ∧ |it'.2| ≤ (2 ^ L : ℚ) := by
        intro it' hit'
        have hm1 : it'.1.1 ∈ flatAllRats x :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg_mem,
            List.mem_flatMap.mpr ⟨it', hit', by simp⟩⟩)
        have hm2 : it'.1.2 ∈ flatAllRats x :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg_mem,
            List.mem_flatMap.mpr ⟨it', hit', by simp⟩⟩)
        have hm3 : it'.2 ∈ flatAllRats x :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg_mem,
            List.mem_flatMap.mpr ⟨it', hit', by simp⟩⟩)
        exact ⟨(hmem_rat _ hm1).1, (hmem_rat _ hm1).2, (hmem_rat _ hm2).1, (hmem_rat _ hm2).2,
          (hmem_rat _ hm3).1, (hmem_rat _ hm3).2⟩
      have hit_bd := hitem_rats it hit_mem
      let other : List (ℚ × ℚ) :=
        (g.zipIdx.filter fun q ↦ q.2 != pIdx).flatMap fun q ↦
          [(q.1.1.2, β), (q.1.1.2 + q.1.2, 1 - β)]
      let sorted := sortFlatPieces other
      have hsorted_len : sorted.length ≤ 2 * L := by
        rw [(sortFlatPieces_perm other).length_eq]
        have hfl : other.length ≤ 2 * g.length := by
          dsimp only [other]
          rw [List.length_flatMap]
          simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
            smul_eq_mul]
          have h1 := List.length_filter_le (fun q : FlatItem × ℕ ↦ q.2 != pIdx) g.zipIdx
          rw [List.length_zipIdx] at h1
          omega
        omega
      have hpiece_bd : ∀ p ∈ sorted,
          p.1.den ∣ Din ∧ |p.1| ≤ 2 * (2 ^ L : ℚ) ∧
          p.2.den ∣ β.den ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
        intro p hp
        have hp' := (sortFlatPieces_perm other).subset hp
        simp only [other, List.mem_flatMap, List.mem_filter, List.mem_cons,
          List.not_mem_nil, or_false] at hp'
        obtain ⟨⟨it', idx'⟩, ⟨hzip, _⟩, rfl | rfl⟩ := hp'
        · have hit' : it' ∈ g := by
            have hz := List.mem_zipIdx hzip; rw [hz.2.2]; exact List.getElem_mem (by omega)
          have hbd := hitem_rats it' hit'
          refine ⟨hbd.2.2.1, ?_, dvd_refl _, hβ.1, hβ.2⟩
          linarith [hbd.2.2.2.1, show (0 : ℚ) ≤ (2 ^ L : ℚ) by positivity]
        · have hit' : it' ∈ g := by
            have hz := List.mem_zipIdx hzip; rw [hz.2.2]; exact List.getElem_mem (by omega)
          have hbd := hitem_rats it' hit'
          refine ⟨den_dvd_add hDin_pos hbd.2.2.1 hbd.2.2.2.2.1,
            (abs_add_le _ _).trans (by linarith [hbd.2.2.2.1, hbd.2.2.2.2.2]),
            den_dvd_sub β.den_pos (by simp) (dvd_refl _), by linarith [hβ.2], by linarith [hβ.1]⟩
      have hgreed_inv : ∀ (l : List (ℚ × ℚ)) (st : ℚ × ℚ),
          (∀ p ∈ l, p.1.den ∣ Din ∧ |p.1| ≤ 2 * (2 ^ L : ℚ) ∧
            p.2.den ∣ β.den ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
          st.1.den ∣ β.den → 0 ≤ st.1 → st.1 ≤ 1 → st.2.den ∣ Din * β.den →
          (l.foldl flatGreedyStep st).2.den ∣ Din * β.den ∧
          |(l.foldl flatGreedyStep st).2| ≤ |st.2| + (l.length : ℚ) * (2 * (2 ^ L : ℚ)) := by
        intro l
        induction l with
        | nil => intro st _ _ _ _ hden; simp [hden]
        | cons p l ih =>
          intro st hpl hr_den hr0 hr1 ha_den
          have hp := hpl p List.mem_cons_self
          let a := if decide (st.1 ≤ p.2) then st.1 else p.2
          have ha0 : 0 ≤ a := by dsimp only [a]; split_ifs <;> linarith [hp.2.2.2.1]
          have ha1 : a ≤ 1 := by dsimp only [a]; split_ifs <;> linarith [hp.2.2.2.2]
          have ha_le_r : a ≤ st.1 := by
            dsimp only [a]
            split_ifs with h
            · exact le_rfl
            · exact le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h))
          have ha_d : a.den ∣ β.den := by
            dsimp only [a]; split_ifs
            · exact hr_den
            · exact hp.2.2.1
          have hres := ih (flatGreedyStep st p) (fun q hq ↦ hpl q (List.mem_cons_of_mem p hq))
            (by rw [flatGreedyStep_eq]; dsimp only; exact den_dvd_sub β.den_pos hr_den ha_d)
            (by rw [flatGreedyStep_eq]; dsimp only; linarith)
            (by rw [flatGreedyStep_eq]; dsimp only; linarith)
            (by
              rw [flatGreedyStep_eq]; dsimp only
              exact den_dvd_add hD_pos ha_den (den_dvd_mul hDin_pos β.den_pos hp.1 ha_d))
          simp only [List.foldl_cons]
          refine ⟨hres.1, hres.2.trans ?_⟩
          have habs_step : |st.2 + p.1 * a| ≤ |st.2| + 2 * (2 ^ L : ℚ) := by
            have hpa : |p.1 * a| ≤ 2 * (2 ^ L : ℚ) := by
              rw [abs_mul, abs_of_nonneg ha0]
              calc |p.1| * a ≤ (2 * (2 ^ L : ℚ)) * 1 :=
                  mul_le_mul hp.2.1 ha1 ha0 (by positivity)
                _ = 2 * (2 ^ L : ℚ) := mul_one _
            exact (abs_add_le st.2 (p.1 * a)).trans (by linarith [hpa])
          have hstep2 : (flatGreedyStep st p).2 = st.2 + p.1 * a := by
            rw [flatGreedyStep_eq]
          rw [hstep2]
          simp only [List.length_cons]
          push_cast; linarith
      have hgreed_bd := hgreed_inv sorted (1 - γ, 0) hpiece_bd
        (den_dvd_sub β.den_pos (by simp) hγ_den) (by linarith [hγ01.2]) (by linarith [hγ01.1])
        (by simp)
      rw [← flatGreedyCost_eq] at hgreed_bd
      let gLow := if decide (γ ≤ β) then γ else β
      let gHigh := if decide (0 ≤ γ - β) then γ - β else 0
      have hgLow_den : gLow.den ∣ β.den := by
        dsimp only [gLow]; split_ifs
        · exact hγ_den
        · exact dvd_refl _
      have hgLow_abs : |gLow| ≤ 1 := by
        dsimp only [gLow]; split_ifs
        · rw [abs_of_nonneg hγ01.1]; exact hγ01.2
        · rw [abs_of_nonneg hβ.1]; exact hβ.2
      have hgHigh_den : gHigh.den ∣ β.den := by
        dsimp only [gHigh]; split_ifs
        · exact den_dvd_sub β.den_pos hγ_den (dvd_refl _)
        · simp
      have hgHigh_abs : |gHigh| ≤ 1 := by
        dsimp only [gHigh]; split_ifs with h
        · have h0 : 0 ≤ γ - β := of_decide_eq_true h
          rw [abs_of_nonneg h0]; linarith [hγ01.2, hβ.1]
        · simp
      refine ⟨?_, ?_, le_of_lt (lt_of_lt_of_le hp_lt hg_len_le)⟩
      · unfold flatItemCost
        refine den_dvd_add hD_pos (den_dvd_add hD_pos (den_dvd_add hD_pos ?_ ?_) ?_) hgreed_bd.1
        · exact dvd_mul_of_dvd_left hit_bd.1 _
        · exact den_dvd_mul hDin_pos β.den_pos hit_bd.2.2.1 hgLow_den
        · exact den_dvd_mul hDin_pos β.den_pos
            (den_dvd_add hDin_pos hit_bd.2.2.1 hit_bd.2.2.2.2.1) hgHigh_den
      · unfold flatItemCost
        have h1 : |it.1.1| ≤ (2 ^ L : ℚ) := hit_bd.2.1
        have h2 : |it.1.2 * gLow| ≤ (2 ^ L : ℚ) := by
          rw [abs_mul]
          calc |it.1.2| * |gLow| ≤ (2 ^ L : ℚ) * 1 :=
              mul_le_mul hit_bd.2.2.2.1 hgLow_abs (abs_nonneg _) (by positivity)
            _ = (2 ^ L : ℚ) := mul_one _
        have h3 : |(it.1.2 + it.2) * gHigh| ≤ 2 * (2 ^ L : ℚ) := by
          rw [abs_mul]
          have hs : |it.1.2 + it.2| ≤ 2 * (2 ^ L : ℚ) :=
            (abs_add_le _ _).trans (by linarith [hit_bd.2.2.2.1, hit_bd.2.2.2.2.2])
          calc |it.1.2 + it.2| * |gHigh| ≤ (2 * (2 ^ L : ℚ)) * 1 :=
            mul_le_mul hs hgHigh_abs (abs_nonneg _) (by positivity)
            _ = 2 * (2 ^ L : ℚ) := mul_one _
        have h4 : |flatGreedyCost sorted (1 - γ)| ≤ (4 * L : ℚ) * (2 ^ L : ℚ) := by
          have hg4 := hgreed_bd.2
          simp only [abs_zero, zero_add] at hg4
          have hlen_q : (sorted.length : ℚ) ≤ (2 * L : ℚ) := by exact_mod_cast hsorted_len
          calc |flatGreedyCost sorted (1 - γ)| ≤ (sorted.length : ℚ) * (2 * (2 ^ L : ℚ)) := hg4
            _ ≤ (2 * L : ℚ) * (2 * (2 ^ L : ℚ)) :=
              mul_le_mul_of_nonneg_right hlen_q (by positivity)
            _ = (4 * L : ℚ) * (2 ^ L : ℚ) := by ring
        have htot : |it.1.1 + it.1.2 * gLow + (it.1.2 + it.2) * gHigh +
            flatGreedyCost sorted (1 - γ)| ≤
            |it.1.1| + |it.1.2 * gLow| + |(it.1.2 + it.2) * gHigh| +
            |flatGreedyCost sorted (1 - γ)| := by
          have t1 := abs_add_le (it.1.1 + it.1.2 * gLow + (it.1.2 + it.2) * gHigh)
            (flatGreedyCost sorted (1 - γ))
          have t2 := abs_add_le (it.1.1 + it.1.2 * gLow) ((it.1.2 + it.2) * gHigh)
          have t3 := abs_add_le it.1.1 (it.1.2 * gLow)
          linarith
        have hpos2 : (0 : ℚ) ≤ (2 ^ L : ℚ) := by positivity
        calc |it.1.1 + it.1.2 * gLow + (it.1.2 + it.2) * gHigh +
              flatGreedyCost sorted (1 - γ)|
            ≤ (2 ^ L : ℚ) + (2 ^ L : ℚ) + 2 * (2 ^ L : ℚ) + (4 * L : ℚ) * (2 ^ L : ℚ) := by
              linarith
          _ ≤ ((4 * L + 6 : ℕ) : ℚ) * (2 ^ L : ℚ) := by push_cast; linarith

private theorem flatSolveForBeta_polyTime :
    ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ flatSolveForBeta p.1 p.2)
      (encPair encFlatRRRS encRat) (encOption encFlatOut) := by
  let encIn := encPair encFlatRRRS encRat
  let encTab := encList (encOption (encPair encRat encUnary))
  let encPar := encPair (encPair encUnary encUnary) (encList encTab)
  let encSt := encPair encUnary encFlatDPLayer
  have hgroups := flatRRRS_groups_polyTime
  have hn := (ComputableInPolyTime.length_list encFlatGroup).comp hgroups
  have hm := maxGroupSizeFlat_polyTime.comp hgroups
  have hβ := ComputableInPolyTime.snd encFlatRRRS encRat
  have hgamma : ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ p.1.2) encIn encRat :=
    (ComputableInPolyTime.snd (encPair (encList encFlatGroup) encNat) encRat).comp
      (ComputableInPolyTime.fst encFlatRRRS encRat)
  have hcond : ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ decide (0 ≤ p.2) && decide (p.2 ≤ 1))
      encIn encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hβ).prod
        (ComputableInPolyTime.rat_le' hβ (ComputableInPolyTime.const (1 : ℚ))))
  let par : FlatRRRS × ℚ → (ℕ × ℕ) × List (List (Option (ℚ × ℕ))) := fun p ↦
    ((p.1.1.1.length, maxGroupSizeFlat p.1.1.1),
      if decide (0 ≤ p.2) && decide (p.2 ≤ 1) then flatAllTables p.1 p.2 else [])
  have hpar : ComputableInPolyTime par encIn encPar :=
    (hn.prod hm).prod
      (ComputableInPolyTime.ite hcond flatAllTables_polyTime
        (ComputableInPolyTime.const (encOut := encList encTab) ([] : List (List (Option (ℚ × ℕ))))))
  have hinit : ComputableInPolyTime (fun p : FlatRRRS × ℚ ↦ (0, flatDPBaseLayer p.1 p.2))
      encIn encSt :=
    (ComputableInPolyTime.const 0).prod flatDPBaseLayer_polyTime
  let L : FlatRRRS × ℚ → ℕ := fun p ↦ (encIn p).length
  let Din : FlatRRRS × ℚ → ℕ := fun p ↦ ((flatAllRats p.1).map (·.den)).prod
  have hiter := ComputableInPolyTime.iterateWith_spec (encIn := encIn) (encState := encSt)
    (encPar := encPar) (par := par) (count := fun p ↦ p.1.1.1.length)
    (init := fun p ↦ (0, flatDPBaseLayer p.1 p.2)) (step := flatDPStep)
    hpar hn hinit flatDPStep_polyTime
    (fun p d st ↦
      st.1 = d ∧
      st.2.length ≤ (L p + 1) * (L p * L p + 1) ∧
      ∀ c ch, some (c, ch) ∈ st.2 →
        c.den ∣ Din p * p.2.den ∧
        |c| ≤ ((d * (4 * L p + 6) : ℕ) : ℚ) * (2 ^ L p : ℚ) ∧
        ch.length = d ∧
        ∀ j ∈ ch, j ≤ maxGroupSizeFlat p.1.1.1)
    (fun p ↦ by
      have hnL : p.1.1.1.length ≤ L p :=
        (SizedListEncoding.length_le (encA := encFlatGroup) (encL := encList encFlatGroup)
          p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatRRRS encRat p)))
      have hmL : maxGroupSizeFlat p.1.1.1 ≤ L p :=
        (maxGroupSizeFlat_le_enc p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatRRRS encRat p)))
      refine ⟨rfl, ?_, fun c ch hmem ↦ ?_⟩
      · rw [flatDPBaseLayer_length]
        exact Nat.mul_le_mul (Nat.add_le_add_right hnL 1)
          (Nat.add_le_add_right (Nat.mul_le_mul hnL hmL) 1)
      · unfold flatDPBaseLayer at hmem
        simp only [List.mem_flatMap, List.mem_map] at hmem
        obtain ⟨_, _, _, _, hite⟩ := hmem
        split_ifs at hite with hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hite
        obtain ⟨rfl, rfl⟩ := hite
        simp)
    (fun p d st hd hinv ↦ by
      obtain ⟨hd_eq, _, hst_mem⟩ := hinv
      have hDin_pos : 0 < Din p := list_prod_den_pos (flatAllRats p.1)
      have hD_pos : 0 < Din p * p.2.den := Nat.mul_pos hDin_pos p.2.den_pos
      have hnL : p.1.1.1.length ≤ L p :=
        (SizedListEncoding.length_le (encA := encFlatGroup) (encL := encList encFlatGroup)
          p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatRRRS encRat p)))
      have hmL : maxGroupSizeFlat p.1.1.1 ≤ L p :=
        (maxGroupSizeFlat_le_enc p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatRRRS encRat p)))
      refine ⟨by rw [flatDPStep_fst, hd_eq], ?_, fun c ch hmem ↦ ?_⟩
      · rw [flatDPStep_snd_length]
        have hkL : (par p).1.1 - (st.1 + 1) ≤ L p := (Nat.sub_le _ _).trans hnL
        exact Nat.mul_le_mul (Nat.add_le_add_right hkL 1)
          (Nat.add_le_add_right (Nat.mul_le_mul hkL hmL) 1)
      · unfold flatDPStep at hmem
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
        obtain ⟨a, _, bIdx, _, hrel⟩ := hmem
        have hfold_mem : ∀ (l : List (Option (ℚ × List ℕ))) (acc : Option (ℚ × List ℕ)),
            l.foldl flatOptMin acc = some (c, ch) →
            acc = some (c, ch) ∨ some (c, ch) ∈ l := by
          intro l
          induction l with
          | nil => intro acc h; exact Or.inl h
          | cons u l ih =>
            intro acc h
            rcases ih _ h with h1 | h2
            · rcases flatOptMin_eq_some_or h1 with hacc | hu
              · exact Or.inl hacc
              · exact Or.inr (List.mem_cons.mpr (Or.inl hu.symm))
            · exact Or.inr (List.mem_cons_of_mem u h2)
        rcases hfold_mem _ none hrel with hnone | hmem_t
        · cases hnone
        · simp only [List.mem_map, List.mem_range] at hmem_t
          obtain ⟨t, _, ht_eq⟩ := hmem_t
          unfold flatRelaxOneTag at ht_eq
          let k := (par p).1.1 - (st.1 + 1)
          cases hfp : ((par p).2.getD k []).getD t none with
          | none => rw [hfp] at ht_eq; cases ht_eq
          | some fp =>
            rw [hfp] at ht_eq
            simp only [Option.elim_some] at ht_eq
            cases hnp : st.2.getD _ none with
            | none => rw [hnp] at ht_eq; cases ht_eq
            | some np =>
              rw [hnp] at ht_eq
              simp only [Option.elim_some, Option.some.injEq, Prod.mk.injEq] at ht_eq
              obtain ⟨rfl, rfl⟩ := ht_eq
              have hnp_mem : some np ∈ st.2 := by
                have hgetD_mem : ∀ {α : Type} {l : List (Option α)} {idx : ℕ} {v : α},
                    l.getD idx none = some v → some v ∈ l := by
                  intro α l idx v h
                  rw [List.getD_eq_getElem?_getD] at h
                  cases hge : l[idx]? with
                  | none => rw [hge] at h; cases h
                  | some w =>
                    rw [hge, Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? hge
                exact hgetD_mem hnp
              have hnp_bd := hst_mem np.1 np.2 hnp_mem
              have htab_mem : some fp ∈ (par p).2.getD k [] := by
                rw [List.getD_eq_getElem?_getD] at hfp
                cases hge : ((par p).2.getD k [])[t]? with
                | none => rw [hge] at hfp; cases hfp
                | some v =>
                  rw [hge, Option.getD_some] at hfp
                  rw [← hfp]; exact List.mem_of_getElem? hge
              have hpar_mem : (par p).2.getD k [] ∈ (par p).2 := by
                rw [List.getD_eq_getElem?_getD]
                cases hge : (par p).2[k]? with
                | none =>
                  rw [List.getD_eq_getElem?_getD, hge, Option.getD_none] at htab_mem
                  cases htab_mem
                | some v => exact List.mem_of_getElem? hge
              have hpar2_eq : (par p).2 =
                  if decide (0 ≤ p.2) && decide (p.2 ≤ 1) then flatAllTables p.1 p.2 else [] := rfl
              rw [hpar2_eq] at hpar_mem htab_mem
              split_ifs at hpar_mem htab_mem with hβcond
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hβcond
                have hfp_bd := flatAllTables_entry_bound p.1 p.2 hβcond _ hpar_mem _
                  htab_mem fp.1 fp.2 rfl
                refine ⟨den_dvd_add hD_pos hfp_bd.1 hnp_bd.1, ?_,
                  by simp [hnp_bd.2.2.1], fun j hj ↦ ?_⟩
                · calc |fp.1 + np.1| ≤ |fp.1| + |np.1| := abs_add_le _ _
                    _ ≤ ((4 * L p + 6 : ℕ) : ℚ) * (2 ^ L p : ℚ) +
                        ((d * (4 * L p + 6) : ℕ) : ℚ) * (2 ^ L p : ℚ) :=
                      add_le_add hfp_bd.2.1 hnp_bd.2.1
                    _ = (((d + 1) * (4 * L p + 6) : ℕ) : ℚ) * (2 ^ L p : ℚ) := by
                      push_cast; ring
                · rcases List.mem_cons.mp hj with rfl | hj'
                  · exact hfp_bd.2.2
                  · exact hnp_bd.2.2.2 j hj'
              · cases hpar_mem)
    (size := fun p ↦
      2 * L p + 2 +
        ((L p + 1) * (L p * L p + 1)) *
          (2 * (2 * (2 * (L p * (4 * L p + 6)) + 8 * L p + 9) + 2 +
            L p * (2 * L p + 1)) + 1))
    (by
      have hL : PolyBounded (fun p : FlatRRRS × ℚ ↦ (encIn p).length) L := PolyBounded.self
      have h1 := hL.add (PolyBounded.const 1)
      have h2 := (hL.mul hL).add (PolyBounded.const 1)
      have h3 := ((PolyBounded.const 4).mul hL).add (PolyBounded.const 6)
      have h4 := (((PolyBounded.const 2).mul (hL.mul h3)).add
        ((PolyBounded.const 8).mul hL)).add (PolyBounded.const 9)
      have h5 := hL.mul (((PolyBounded.const 2).mul hL).add (PolyBounded.const 1))
      have h6 := (((PolyBounded.const 2).mul h4).add (PolyBounded.const 2)).add h5
      have h7 := ((PolyBounded.const 2).mul h6).add (PolyBounded.const 1)
      exact (((PolyBounded.const 2).mul hL).add (PolyBounded.const 2)).add ((h1.mul h2).mul h7))
    (fun p d st hd hinv ↦ by
      obtain ⟨hd_eq, hlen, hmem⟩ := hinv
      have hDin_pos : 0 < Din p := list_prod_den_pos (flatAllRats p.1)
      have hD_pos : 0 < Din p * p.2.den := Nat.mul_pos hDin_pos p.2.den_pos
      have hnL : p.1.1.1.length ≤ L p :=
        (SizedListEncoding.length_le (encA := encFlatGroup) (encL := encList encFlatGroup)
          p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatRRRS encRat p)))
      have hmL : maxGroupSizeFlat p.1.1.1 ≤ L p :=
        (maxGroupSizeFlat_le_enc p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatRRRS encRat p)))
      have hdL : d ≤ L p := hd.trans hnL
      have hD_le : Din p * p.2.den ≤ 2 ^ (2 * L p) := by
        have h1 : Din p ≤ 2 ^ L p :=
          (list_prod_den_le_two_pow (flatAllRats p.1)).trans
            (Nat.pow_le_pow_right (by omega)
              ((flatAllRats_sum_len_le p.1).trans (length_le_encPair_left encFlatRRRS encRat p)))
        have h2 : p.2.den ≤ 2 ^ L p :=
          (den_lt_two_pow_length_encRat p.2).le.trans
            (Nat.pow_le_pow_right (by omega) (length_le_encPair_right encFlatRRRS encRat p))
        rw [two_mul, pow_add]; exact Nat.mul_le_mul h1 h2
      have helem : ∀ o ∈ st.2, (encOption encFlatOut o).length ≤
          2 * (2 * (L p * (4 * L p + 6)) + 8 * L p + 9) + 2 + L p * (2 * L p + 1) := by
        intro o ho
        refine (encOption_length_le encFlatOut o (b :=
            2 * (2 * (L p * (4 * L p + 6)) + 8 * L p + 9) + 1 + L p * (2 * L p + 1)) ?_).trans
          (by omega)
        rintro ⟨c, ch⟩ rfl
        obtain ⟨hc_den, hc_abs, hch_len, hch_bd⟩ := hmem c ch ho
        have hc_abs' : |c| ≤ ((L p * (4 * L p + 6) : ℕ) : ℚ) * (2 ^ L p : ℚ) :=
          hc_abs.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_right _ hdL) (by positivity))
        have hrat := length_encRat_le_of_den_dvd hD_pos hc_den hD_le hc_abs'
        have hch_enc : (encList encUnary ch).length ≤ L p * (2 * L p + 1) := by
          refine (length_encList_le encUnary ch (b := L p) fun j hj ↦ ?_).trans ?_
          · simp only [encUnary_apply, List.length_replicate]
            exact (hch_bd j hj).trans hmL
          · exact Nat.mul_le_mul_right _ (hch_len ▸ hdL)
        rw [length_encFlatOut]
        omega
      have hlist_enc : (encFlatDPLayer st.2).length ≤
          ((L p + 1) * (L p * L p + 1)) *
            (2 * (2 * (2 * (L p * (4 * L p + 6)) + 8 * L p + 9) + 2 +
              L p * (2 * L p + 1)) + 1) :=
        (length_encList_le (encOption encFlatOut) st.2 helem).trans
          (Nat.mul_le_mul_right _ hlen)
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, hd_eq]
      omega)
  have hbranch : ComputableInPolyTime
      (fun p : FlatRRRS × ℚ ↦
        (((flatDPStep (par p))^[p.1.1.1.length] (0, flatDPBaseLayer p.1 p.2)).2.getD 0 none).map
          fun q ↦ (q.1 + p.2 * p.1.2, q.2))
      encIn (encOption encFlatOut) := by
    refine ComputableInPolyTime.optionMapWithInput
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd encUnary encFlatDPLayer).comp hiter.1)
        (ComputableInPolyTime.const 0) none) ?_
    have hP := ComputableInPolyTime.fst encIn encFlatOut
    have hQ := ComputableInPolyTime.snd encIn encFlatOut
    exact (ComputableInPolyTime.rat_add'
        ((ComputableInPolyTime.fst encRat (encList encUnary)).comp hQ)
        (ComputableInPolyTime.rat_mul' (hβ.comp hP) (hgamma.comp hP))).prod
      ((ComputableInPolyTime.snd encRat (encList encUnary)).comp hQ)
  have hfinal := ComputableInPolyTime.ite hcond hbranch (ComputableInPolyTime.const none)
  refine hfinal.of_enc_eq fun p ↦ ?_
  unfold flatSolveForBeta
  by_cases hc : (decide (0 ≤ p.2) && decide (p.2 ≤ 1)) = true
  · have hβ01 : 0 ≤ p.2 ∧ p.2 ≤ 1 := by simpa using hc
    simp [hβ01, par]
  · simp [hc]

/-- Complete flat binary-encodable exact RR-RS solver returning `(v*, choices)`. -/
def solveRRRSFlat (x : FlatRRRS) : ℚ × List ℕ :=
  let cands := (flatBetaCandidates x).map fun β ↦ flatSolveForBeta x β
  (cands.foldl flatOptMin none).getD (0, [])

/-- Unfolding equation for `solveRRRSFlat`. -/
theorem solveRRRSFlat_eq (x : FlatRRRS) :
    solveRRRSFlat x =
      (((flatBetaCandidates x).map fun β ↦ flatSolveForBeta x β).foldl flatOptMin none).getD
        (0, []) := by
  unfold solveRRRSFlat; rfl

/-- **Binary Turing-machine polynomial-time complexity**: `solveRRRSFlat` runs in deterministic
polynomial time on a multi-tape Turing machine in the binary encoding length of `FlatRRRS`. -/
theorem solveRRRSFlat_computableInPolyTime :
    ComputableInPolyTime solveRRRSFlat encFlatRRRS encFlatOut := by
  have hcands : ComputableInPolyTime
      (fun x : FlatRRRS ↦ (flatBetaCandidates x).map fun β ↦ flatSolveForBeta x β)
      encFlatRRRS (encList (encOption encFlatOut)) :=
    ComputableInPolyTime.mapWithInput (encA := encRat)
      flatBetaCandidates_polyTime flatSolveForBeta_polyTime
  exact ComputableInPolyTime.optionGetDWithInput (foldl_flatOptMin_polyTime hcands)
    (ComputableInPolyTime.const ((0 : ℚ), ([] : List ℕ)))

end FlatAlgorithm

end Papers.arxiv_2608_15836
