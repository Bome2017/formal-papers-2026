module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.Instances
public import Papers.arxiv_2607_16078.Figure8Gadget
public import CslibFrontier.Computability.Complexity.Problems.Partition
import Papers.arxiv_2607_16078.LCABase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Stackelberg Vertex Cover on Trees with a Single Commitment (Section 5)

This module proves Theorem `NPCommitment` (Section 1.2, lines 274–276 & Section 5, lines 966–997
of Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and
join*, `arXiv:2607.16078`): finding an optimal Stackelberg pricing on a tree with a single vertex
commitment is `NP`-hard, via a polynomial-time reduction from `Cslib.Complexity.Partition` using
the 4×-scaled binary-encoded Figure 8 tree gadget from `Figure8Gadget.lean`.

## Main definitions

* `Papers.arxiv_2607_16078.partitionToStackelberg`: the 4×-scaled polynomial-time reduction from
  `Cslib.Complexity.Partition` to `StackelbergVCSingleCommit`.

## Main results

* `Papers.arxiv_2607_16078.computableInPolyTime_partitionToStackelberg`.
* `Papers.arxiv_2607_16078.partitionToStackelberg_mem_iff`.
* `Papers.arxiv_2607_16078.polyTimeReducible_partition_stackelbergVC`.
* `Papers.arxiv_2607_16078.stackelbergVC_singleCommit_npHard`:
  `Cslib.Complexity.NPHard encStackelbergVCCommitInstance StackelbergVCSingleCommit`
  (**Theorem `NPCommitment`**).
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section PartitionReduction

/-- Binary-encoded 4×-scaled Figure 8 reduction from `Cslib.Complexity.Partition` to
`StackelbergVCSingleCommit` (Theorem `NPCommitment`, Section 5, lines 966–997):
* root `v = 0` has fixed weight `2 * l.sum` and commitment `commitBuy = true`;
* for each `(a_i, i)` in `l.zipIdx`, branch `i` has vertices `5*i+1..5*i+5` representing
  `b_i (4a_i) — c_i (8a_i) — {π_i, d_i (2a_i) — π'_i}`;
* target revenue is `3 * l.sum`. -/
def partitionToStackelberg (l : List ℕ) : StackelbergVCCommitInstance :=
  { graph :=
      { vertices := 0 :: l.zipIdx.flatMap fun p =>
          [5 * p.2 + 1, 5 * p.2 + 2, 5 * p.2 + 3, 5 * p.2 + 4, 5 * p.2 + 5]
        edges := l.zipIdx.flatMap fun p =>
          [(0, 5 * p.2 + 1), (5 * p.2 + 1, 5 * p.2 + 2), (5 * p.2 + 2, 5 * p.2 + 3),
           (5 * p.2 + 2, 5 * p.2 + 4), (5 * p.2 + 4, 5 * p.2 + 5)] }
    priceable := l.zipIdx.flatMap fun p => [5 * p.2 + 3, 5 * p.2 + 5]
    weights := (0, 2 * l.sum) :: l.zipIdx.flatMap fun p =>
      [(5 * p.2 + 1, 4 * p.1), (5 * p.2 + 2, 8 * p.1), (5 * p.2 + 4, 2 * p.1)]
    commitVertex := 0
    commitBuy := true
    target := 3 * l.sum }

private lemma computableInPolyTime_fiveIdxAdd (c : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => 5 * p.2.2 + c)
      (encPair (encList encNat) (encPair encNat encUnary)) encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 5)
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encNat encUnary).comp
          (ComputableInPolyTime.snd (encList encNat) (encPair encNat encUnary)))))
    (ComputableInPolyTime.const c)

private lemma computableInPolyTime_mulVal (c : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => c * p.2.1)
      (encPair (encList encNat) (encPair encNat encUnary)) encNat :=
  ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c)
    ((ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.snd (encList encNat) (encPair encNat encUnary)))

private lemma computableInPolyTime_partVerts :
    ComputableInPolyTime (fun l : List ℕ => (partitionToStackelberg l).graph.vertices)
      (encList encNat) (encList encNat) := by
  have h1 : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) =>
      [5 * p.2.2 + 1, 5 * p.2.2 + 2, 5 * p.2.2 + 3, 5 * p.2.2 + 4, 5 * p.2.2 + 5])
      (encPair (encList encNat) (encPair encNat encUnary)) (encList encNat) :=
    (computableInPolyTime_fiveIdxAdd 1).cons'
      ((computableInPolyTime_fiveIdxAdd 2).cons'
        ((computableInPolyTime_fiveIdxAdd 3).cons'
          ((computableInPolyTime_fiveIdxAdd 4).cons'
            ((computableInPolyTime_fiveIdxAdd 5).cons'
              (ComputableInPolyTime.const [])))))
  exact (ComputableInPolyTime.const 0).cons'
    (ComputableInPolyTime.flatMapWithInput (f := fun (_ : List ℕ) (p : ℕ × ℕ) =>
      [5 * p.2 + 1, 5 * p.2 + 2, 5 * p.2 + 3, 5 * p.2 + 4, 5 * p.2 + 5])
      (ComputableInPolyTime.zipIdx encNat) h1)

private lemma computableInPolyTime_partEdges :
    ComputableInPolyTime (fun l : List ℕ => (partitionToStackelberg l).graph.edges)
      (encList encNat) (encList (encPair encNat encNat)) := by
  have h2 : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) =>
      [(0, 5 * p.2.2 + 1), (5 * p.2.2 + 1, 5 * p.2.2 + 2), (5 * p.2.2 + 2, 5 * p.2.2 + 3),
       (5 * p.2.2 + 2, 5 * p.2.2 + 4), (5 * p.2.2 + 4, 5 * p.2.2 + 5)])
      (encPair (encList encNat) (encPair encNat encUnary))
      (encList (encPair encNat encNat)) :=
    ((ComputableInPolyTime.const 0).prod (computableInPolyTime_fiveIdxAdd 1)).cons'
      (((computableInPolyTime_fiveIdxAdd 1).prod (computableInPolyTime_fiveIdxAdd 2)).cons'
        (((computableInPolyTime_fiveIdxAdd 2).prod (computableInPolyTime_fiveIdxAdd 3)).cons'
          (((computableInPolyTime_fiveIdxAdd 2).prod (computableInPolyTime_fiveIdxAdd 4)).cons'
            (((computableInPolyTime_fiveIdxAdd 4).prod (computableInPolyTime_fiveIdxAdd 5)).cons'
              (ComputableInPolyTime.const [])))))
  exact ComputableInPolyTime.flatMapWithInput (f := fun (_ : List ℕ) (p : ℕ × ℕ) =>
    [(0, 5 * p.2 + 1), (5 * p.2 + 1, 5 * p.2 + 2), (5 * p.2 + 2, 5 * p.2 + 3),
     (5 * p.2 + 2, 5 * p.2 + 4), (5 * p.2 + 4, 5 * p.2 + 5)])
    (ComputableInPolyTime.zipIdx encNat) h2

private lemma computableInPolyTime_partPriceable :
    ComputableInPolyTime (fun l : List ℕ => (partitionToStackelberg l).priceable)
      (encList encNat) (encList encNat) := by
  have h3 : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => [5 * p.2.2 + 3, 5 * p.2.2 + 5])
      (encPair (encList encNat) (encPair encNat encUnary)) (encList encNat) :=
    (computableInPolyTime_fiveIdxAdd 3).cons'
      ((computableInPolyTime_fiveIdxAdd 5).cons' (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.flatMapWithInput (f := fun (_ : List ℕ) (p : ℕ × ℕ) =>
    [5 * p.2 + 3, 5 * p.2 + 5]) (ComputableInPolyTime.zipIdx encNat) h3

private lemma computableInPolyTime_partWeights :
    ComputableInPolyTime (fun l : List ℕ => (partitionToStackelberg l).weights)
      (encList encNat) (encList (encPair encNat encNat)) := by
  have h4 : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) =>
      [(5 * p.2.2 + 1, 4 * p.2.1), (5 * p.2.2 + 2, 8 * p.2.1), (5 * p.2.2 + 4, 2 * p.2.1)])
      (encPair (encList encNat) (encPair encNat encUnary))
      (encList (encPair encNat encNat)) :=
    ((computableInPolyTime_fiveIdxAdd 1).prod (computableInPolyTime_mulVal 4)).cons'
      (((computableInPolyTime_fiveIdxAdd 2).prod (computableInPolyTime_mulVal 8)).cons'
        (((computableInPolyTime_fiveIdxAdd 4).prod (computableInPolyTime_mulVal 2)).cons'
          (ComputableInPolyTime.const [])))
  have hsum2 : ComputableInPolyTime (fun l : List ℕ => 2 * l.sum) (encList encNat) encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      ComputableInPolyTime.binary_sum
  exact ((ComputableInPolyTime.const 0).prod hsum2).cons'
    (ComputableInPolyTime.flatMapWithInput (f := fun (_ : List ℕ) (p : ℕ × ℕ) =>
      [(5 * p.2 + 1, 4 * p.1), (5 * p.2 + 2, 8 * p.1), (5 * p.2 + 4, 2 * p.1)])
      (ComputableInPolyTime.zipIdx encNat) h4)

/-- The reduction `partitionToStackelberg` runs in polynomial time in the binary encoding of the
`Partition` input list. -/
theorem computableInPolyTime_partitionToStackelberg :
    ComputableInPolyTime partitionToStackelberg (encList encNat)
      encStackelbergVCCommitInstance := by
  have hG : ComputableInPolyTime (fun l : List ℕ => (partitionToStackelberg l).graph)
      (encList encNat) encGraph :=
    encGraph_mk_polyTime computableInPolyTime_partVerts computableInPolyTime_partEdges
  have hsum3 : ComputableInPolyTime (fun l : List ℕ => (partitionToStackelberg l).target)
      (encList encNat) encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
      ComputableInPolyTime.binary_sum
  have hmk : ComputableInPolyTime (fun l : List ℕ =>
      ({ graph := (partitionToStackelberg l).graph
         priceable := (partitionToStackelberg l).priceable
         weights := (partitionToStackelberg l).weights
         commitVertex := 0
         commitBuy := true
         target := (partitionToStackelberg l).target } : StackelbergVCCommitInstance))
      (encList encNat) encStackelbergVCCommitInstance :=
    encStackelbergVCCommitInstance_mk_polyTime hG computableInPolyTime_partPriceable
      computableInPolyTime_partWeights
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const true) hsum3
  exact hmk.of_enc_eq fun l => congrArg encStackelbergVCCommitInstance
    (StackelbergVCCommitInstance.ext rfl rfl rfl rfl rfl rfl)

private lemma mem_zipIdx_iff {α : Type*} (l : List α) (a : α) (i : ℕ) :
    (a, i) ∈ l.zipIdx ↔ ∃ hi : i < l.length, l[i] = a := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
  · rintro ⟨hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

private lemma exists_finset_sum_iff_sublist (l : List ℕ) (t : ℕ) :
    (∃ I : Finset (Fin l.length), ∑ i ∈ I, l[i] = t) ↔ ∃ s, List.Sublist s l ∧ s.sum = t := by
  induction l generalizing t with
  | nil =>
    simp only [List.length_nil, List.sublist_nil]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨[], rfl, by rw [List.sum_nil, Finset.eq_empty_of_isEmpty w, Finset.sum_empty]⟩
    · rintro ⟨_, rfl, rfl⟩; exact ⟨∅, rfl⟩
  | cons a tl ih =>
    constructor
    · rintro ⟨I, hI⟩
      let J : Finset (Fin tl.length) := Finset.univ.filter fun j => j.succ ∈ I
      have hsplit : ∑ i ∈ I, (a :: tl)[i] =
          (if (0 : Fin (tl.length + 1)) ∈ I then a else 0) + ∑ j ∈ J, tl[j] := by
        have hJsum : ∑ j ∈ J, tl[j] = ∑ i ∈ I.erase 0, (a :: tl)[i] := by
          refine Finset.sum_bij (fun j _ => j.succ) ?_ (fun _ _ _ _ h => Fin.succ_inj.mp h) ?_ ?_
          · intro j hj
            exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩
          · intro i hi
            have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
            have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
            obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hne
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩, rfl⟩
          · intro j _; rfl
        rw [hJsum]
        by_cases h0 : (0 : Fin (tl.length + 1)) ∈ I
        · simp only [h0, ↓reduceIte]; exact (Finset.add_sum_erase I _ h0).symm
        · simp only [h0, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem h0]
      by_cases h0 : (0 : Fin (tl.length + 1)) ∈ I
      · simp only [h0, ↓reduceIte] at hsplit
        obtain ⟨s, hs, hsum⟩ := (ih (∑ j ∈ J, tl[j])).mp ⟨J, rfl⟩
        refine ⟨a :: s, List.Sublist.cons_cons a hs, ?_⟩
        rw [List.sum_cons, hsum, ← hsplit, hI]
      · simp only [h0, ↓reduceIte, zero_add] at hsplit
        obtain ⟨s, hs, hsum⟩ := (ih (∑ j ∈ J, tl[j])).mp ⟨J, rfl⟩
        exact ⟨s, List.Sublist.cons a hs, by rw [hsum, ← hsplit, hI]⟩
    · rintro ⟨s, hs, rfl⟩
      cases hs with
      | cons _ hs' =>
        obtain ⟨J, hJ⟩ := (ih s.sum).mpr ⟨s, hs', rfl⟩
        refine ⟨J.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_⟩
        rw [Finset.sum_map]; exact hJ
      | cons_cons _ hs' =>
        rename_i s'
        obtain ⟨J, hJ⟩ := (ih s'.sum).mpr ⟨s', hs', rfl⟩
        let I : Finset (Fin (a :: tl).length) :=
          insert 0 (J.map ⟨Fin.succ, Fin.succ_injective _⟩)
        have h0Not : (0 : Fin (a :: tl).length) ∉ J.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          simp
        refine ⟨I, ?_⟩
        dsimp only [I]
        rw [Finset.sum_insert h0Not, Finset.sum_map, List.sum_cons]
        exact congrArg (a + ·) hJ

private lemma partitionToStackelberg_weightLookup (l : List ℕ) (v : ℕ) :
    weightLookup (partitionToStackelberg l).weights v =
      if v = 0 then 2 * l.sum
      else if hv : (v - 1) / 5 < l.length then
        if (v - 1) % 5 = 0 then 4 * l[(v - 1) / 5]
        else if (v - 1) % 5 = 1 then 8 * l[(v - 1) / 5]
        else if (v - 1) % 5 = 3 then 2 * l[(v - 1) / 5]
        else 0
      else 0 := by
  dsimp only [partitionToStackelberg]
  by_cases hv0 : v = 0
  · subst hv0
    simp only [↓reduceIte]
    exact weightLookup_eq_of_find? (by simp)
  · simp only [hv0, ↓reduceIte]
    set ws := l.zipIdx.flatMap fun p =>
      [(5 * p.2 + 1, 4 * p.1), (5 * p.2 + 2, 8 * p.1), (5 * p.2 + 4, 2 * p.1)]
    have hhead : ((0, 2 * l.sum) :: ws).find? (fun p => p.1 == v) =
        ws.find? (fun p => p.1 == v) := by
      simp [beq_iff_eq, Ne.symm hv0]
    cases hf : ws.find? (fun p => p.1 == v) with
    | none =>
      have hnone := List.find?_eq_none.mp hf
      have hwl : weightLookup ((0, 2 * l.sum) :: ws) v = 0 := by
        apply weightLookup_eq_zero_of_not_mem
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Ne.symm hv0
        · intro heq; exact hnone p hp' (beq_iff_eq.mpr heq)
      rw [hwl]
      split_ifs with hv h0 h1 h3
      · exfalso
        have hmem : (v, 4 * l[(v - 1) / 5]) ∈ ws := by
          refine List.mem_flatMap.mpr ⟨(l[(v - 1) / 5], (v - 1) / 5),
            (mem_zipIdx_iff l _ _).mpr ⟨hv, rfl⟩, ?_⟩
          have hvEq : 5 * ((v - 1) / 5) + 1 = v := by omega
          simp [hvEq]
        exact hnone _ hmem (by simp)
      · exfalso
        have hmem : (v, 8 * l[(v - 1) / 5]) ∈ ws := by
          refine List.mem_flatMap.mpr ⟨(l[(v - 1) / 5], (v - 1) / 5),
            (mem_zipIdx_iff l _ _).mpr ⟨hv, rfl⟩, ?_⟩
          have hvEq : 5 * ((v - 1) / 5) + 2 = v := by omega
          simp [hvEq]
        exact hnone _ hmem (by simp)
      · exfalso
        have hmem : (v, 2 * l[(v - 1) / 5]) ∈ ws := by
          refine List.mem_flatMap.mpr ⟨(l[(v - 1) / 5], (v - 1) / 5),
            (mem_zipIdx_iff l _ _).mpr ⟨hv, rfl⟩, ?_⟩
          have hvEq : 5 * ((v - 1) / 5) + 4 = v := by omega
          simp [hvEq]
        exact hnone _ hmem (by simp)
      · rfl
      · rfl
    | some pair =>
      have hbeq : pair.1 = v := beq_iff_eq.mp (by simpa using List.find?_some hf)
      have hwl : weightLookup ((0, 2 * l.sum) :: ws) v = pair.2 := by
        apply weightLookup_eq_of_find?
        rw [hhead, hf]
        cases pair with | mk a b => exact congrArg some (Prod.ext hbeq rfl)
      rw [hwl]
      have hmem := List.mem_of_find?_eq_some hf
      obtain ⟨⟨a, i⟩, hai, hpair⟩ := List.mem_flatMap.mp hmem
      obtain ⟨hi, rfl⟩ := (mem_zipIdx_iff l a i).mp hai
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl | rfl <;> dsimp only at hbeq ⊢
      · have hq : (v - 1) / 5 = i := by omega
        have hr : (v - 1) % 5 = 0 := by omega
        simp [hi, hr, hq]
      · have hq : (v - 1) / 5 = i := by omega
        have hr : (v - 1) % 5 = 1 := by omega
        simp [hi, hr, hq]
      · have hq : (v - 1) / 5 = i := by omega
        have hr : (v - 1) % 5 = 3 := by omega
        simp [hi, hr, hq]

/-- Vertex isomorphism between the concrete binary-encoded graph `(partitionToStackelberg l).graph`
and the canonical `Figure8Vertex l.length`. -/
private def partitionGraphEquiv (l : List ℕ) :
    {v // v ∈ (partitionToStackelberg l).graph.vertices} ≃ Figure8Vertex l.length where
  toFun := fun ⟨v, hv⟩ =>
    if hv0 : v = 0 then none
    else
      have hmem : ∃ i < l.length, v = 5 * i + 1 ∨ v = 5 * i + 2 ∨ v = 5 * i + 3 ∨
          v = 5 * i + 4 ∨ v = 5 * i + 5 := by
        dsimp only [partitionToStackelberg] at hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl hv0
        · obtain ⟨⟨a, i⟩, hai, hvi⟩ := List.mem_flatMap.mp hv'
          obtain ⟨hi, _⟩ := (mem_zipIdx_iff l a i).mp hai
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi
          exact ⟨i, hi, hvi⟩
      some (⟨(v - 1) / 5, by obtain ⟨i, hi, h⟩ := hmem; omega⟩,
            ⟨(v - 1) % 5, Nat.mod_lt _ (by omega)⟩)
  invFun := fun u =>
    match u with
    | none => ⟨0, List.mem_cons_self⟩
    | some (i, k) =>
      ⟨5 * i.val + k.val + 1, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨(l[i], i.val), (mem_zipIdx_iff l l[i] i.val).mpr ⟨i.isLt, rfl⟩, by
          fin_cases k <;> simp⟩)⟩
  left_inv := fun ⟨v, hv⟩ => by
    ext
    by_cases hv0 : v = 0
    · subst hv0; simp
    · simp only [hv0, ↓reduceDIte]
      omega
  right_inv := fun u => by
    cases u with
    | none => simp
    | some p =>
      rcases p with ⟨i, k⟩
      have hne : 5 * i.val + k.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      have hk := k.isLt
      omega

private lemma partitionGraphEquiv_symm_none (l : List ℕ) :
    ((partitionGraphEquiv l).symm none).1 = 0 := rfl

private lemma partitionGraphEquiv_symm_some (l : List ℕ) (i : Fin l.length) (k : Fin 5) :
    ((partitionGraphEquiv l).symm (some (i, k))).1 = 5 * i.val + k.val + 1 := rfl

private lemma partitionGraphEquiv_adj (l : List ℕ)
    (u v : {x // x ∈ (partitionToStackelberg l).graph.vertices}) :
    (partitionToStackelberg l).graph.induced.Adj u v ↔
      (figure8Graph l.length).Adj (partitionGraphEquiv l u) (partitionGraphEquiv l v) := by
  let e := partitionGraphEquiv l
  have hinv : ∀ a b : Figure8Vertex l.length,
      (partitionToStackelberg l).graph.induced.Adj (e.symm a) (e.symm b) ↔
        (figure8Graph l.length).Adj a b := by
    intro a b
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    have hmemE : ∀ x y : ℕ, (x, y) ∈ (partitionToStackelberg l).graph.edges ↔
        ∃ i < l.length, (x = 0 ∧ y = 5 * i + 1) ∨ (x = 5 * i + 1 ∧ y = 5 * i + 2) ∨
          (x = 5 * i + 2 ∧ y = 5 * i + 3) ∨ (x = 5 * i + 2 ∧ y = 5 * i + 4) ∨
          (x = 5 * i + 4 ∧ y = 5 * i + 5) := fun x y => by
      dsimp only [partitionToStackelberg]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨⟨a', i⟩, hai, hxy⟩
        obtain ⟨hi, _⟩ := (mem_zipIdx_iff l a' i).mp hai
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        exact ⟨i, hi, hxy⟩
      · rintro ⟨i, hi, hxy⟩
        refine ⟨(l[i], i), (mem_zipIdx_iff l l[i] i).mpr ⟨hi, rfl⟩, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        exact hxy
    rw [hmemE, hmemE, figure8Graph_adj]
    dsimp only [e]
    cases a with
    | none =>
      cases b with
      | none =>
        rw [partitionGraphEquiv_symm_none]
        simp [figure8Adj_none_none]
      | some p =>
        rcases p with ⟨i, k⟩
        rw [partitionGraphEquiv_symm_none, partitionGraphEquiv_symm_some, figure8Adj_none_some]
        have hi := i.isLt; have hk := k.isLt
        constructor
        · rintro ⟨_, ⟨j, _, h⟩ | ⟨j, _, h⟩⟩ <;> omega
        · intro hk0; refine ⟨by omega, Or.inl ⟨i.val, hi, Or.inl ⟨rfl, by omega⟩⟩⟩
    | some p =>
      rcases p with ⟨i, k₁⟩
      cases b with
      | none =>
        rw [partitionGraphEquiv_symm_some, partitionGraphEquiv_symm_none, figure8Adj_some_none]
        have hi := i.isLt; have hk₁ := k₁.isLt
        constructor
        · rintro ⟨_, ⟨j, _, h⟩ | ⟨j, _, h⟩⟩ <;> omega
        · intro hk0; refine ⟨by omega, Or.inr ⟨i.val, hi, Or.inl ⟨rfl, by omega⟩⟩⟩
      | some q =>
        rcases q with ⟨j, k₂⟩
        rw [partitionGraphEquiv_symm_some, partitionGraphEquiv_symm_some, figure8Adj_some_some]
        have hi := i.isLt; have hj := j.isLt; have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
        constructor
        · rintro ⟨_, ⟨r, _, h⟩ | ⟨r, _, h⟩⟩ <;>
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨Fin.ext (by omega), by omega⟩
        · rintro ⟨rfl, h⟩
          refine ⟨by omega, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨i.val, hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
          · exact Or.inr ⟨i.val, hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
          · exact Or.inl ⟨i.val, hi, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
          · exact Or.inr ⟨i.val, hi, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
          · exact Or.inl ⟨i.val, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩
          · exact Or.inr ⟨i.val, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩
          · exact Or.inl ⟨i.val, hi, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩
          · exact Or.inr ⟨i.val, hi, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩
  have := hinv (e u) (e v)
  simpa only [Equiv.symm_apply_apply] using this

/-- **Correctness of the reduction**: `partitionToStackelberg l ∈ StackelbergVCSingleCommit` if and
only if `l ∈ Partition`. -/
theorem partitionToStackelberg_mem_iff (l : List ℕ) :
    partitionToStackelberg l ∈ StackelbergVCSingleCommit ↔ l ∈ Partition := by
  set inst := partitionToStackelberg l with hinst
  let e := partitionGraphEquiv l
  have hadj := partitionGraphEquiv_adj l
  have hiso : inst.graph.induced ≃g figure8Graph l.length := ⟨e, fun {u v} => (hadj u v).symm⟩
  have hTree : inst.graph.induced.IsTree :=
    hiso.isTree_iff.mpr (figure8Graph_isTree l.length)
  have h0Mem : inst.commitVertex ∈ inst.graph.vertices := List.mem_cons_self
  rw [mem_StackelbergVCSingleCommit_iff, mem_Partition_iff_sublist]
  have hP_iff : ∀ u : {v // v ∈ inst.graph.vertices},
      u ∈ inst.toPriceable ↔ e u ∈ figure8P l.length := by
    intro u
    rw [StackelbergVCCommitInstance.mem_toPriceable]
    have hiff : ∀ a : Figure8Vertex l.length,
        (e.symm a).1 ∈ inst.priceable ↔ a ∈ figure8P l.length := by
      intro a
      cases a with
      | none =>
        dsimp only [e]
        rw [partitionGraphEquiv_symm_none]
        dsimp only [inst, partitionToStackelberg]
        rw [List.mem_flatMap]
        simp only [not_mem_figure8P_none, iff_false, not_exists, not_and]
        rintro ⟨_, i⟩ _ hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        omega
      | some p =>
        rcases p with ⟨i, k⟩
        dsimp only [e]
        rw [partitionGraphEquiv_symm_some, mem_figure8P_some]
        dsimp only [inst, partitionToStackelberg]
        rw [List.mem_flatMap]
        have hi := i.isLt; have hk := k.isLt
        constructor
        · rintro ⟨⟨a', j⟩, haj, hmem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          omega
        · intro hk24
          refine ⟨(l[i], i.val), (mem_zipIdx_iff l l[i] i.val).mpr ⟨hi, rfl⟩, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
    simpa only [Equiv.symm_apply_apply] using hiff (e u)
  let a4 : Fin l.length → ℝ≥0 := fun i => (4 * l[i] : ℝ≥0)
  have hS4 : (∑ i : Fin l.length, a4 i) = ((4 * l.sum : ℕ) : ℝ≥0) := by
    have hsumFin : ∑ i : Fin l.length, l[i] = l.sum := by
      rw [← List.sum_ofFn]; congr 1; exact List.ofFn_getElem
    dsimp only [a4]
    rw [← Finset.mul_sum, ← Nat.cast_sum, hsumFin]
    push_cast
    rfl
  have hS4_half : (∑ i : Fin l.length, a4 i) / 2 = ((2 * l.sum : ℕ) : ℝ≥0) := by
    rw [hS4]; ext; push_cast; ring
  have hW_eq : ∀ u : {v // v ∈ inst.graph.vertices},
      inst.toWeight u = figure8W a4 ((∑ i : Fin l.length, a4 i) / 2) (e u) := by
    intro u
    have heq : ∀ a : Figure8Vertex l.length,
        inst.toWeight (e.symm a) = figure8W a4 ((∑ i : Fin l.length, a4 i) / 2) a := by
      intro a
      rw [StackelbergVCCommitInstance.toWeight_apply, partitionToStackelberg_weightLookup, hS4_half]
      cases a with
      | none =>
        dsimp only [e]
        rw [partitionGraphEquiv_symm_none, figure8W_none]
        simp
      | some p =>
        rcases p with ⟨i, k⟩
        dsimp only [e]
        rw [partitionGraphEquiv_symm_some, figure8W_some]
        dsimp only [a4]
        have hne : 5 * i.val + k.val + 1 ≠ 0 := by omega
        have hr : (5 * i.val + k.val + 1 - 1) % 5 = k.val := by have := k.isLt; omega
        have hlt : (5 * i.val + k.val + 1 - 1) / 5 < l.length := by
          have := i.isLt; have := k.isLt; omega
        simp only [hne, ↓reduceIte, hlt, ↓reduceDIte, hr]
        fin_cases k
        · simp only [↓reduceIte, show (5 * i.val + 0 + 1 - 1) / 5 = i.val by omega]
          ext; simp only [NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_ofNat, Nat.cast_mul,
            Nat.cast_ofNat, Fin.getElem_fin]
        · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
            show (5 * i.val + 1 + 1 - 1) / 5 = i.val by omega]
          ext; simp only [NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_ofNat, Nat.cast_mul,
            Nat.cast_ofNat, Fin.getElem_fin]; ring
        · simp
        · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
            show (5 * i.val + 3 + 1 - 1) / 5 = i.val by omega]
          ext; simp only [NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
            Nat.cast_mul, Nat.cast_ofNat, Fin.getElem_fin]; ring
        · simp
    simpa only [Equiv.symm_apply_apply] using heq (e u)
  have hOptEq : optRev inst.graph.induced inst.toPriceable inst.toWeight
      (Commitment.singletonYes ⟨0, h0Mem⟩) =
      optRev (figure8Graph l.length) (figure8P l.length)
        (figure8W a4 ((∑ i : Fin l.length, a4 i) / 2))
        (Commitment.singletonYes (none : Figure8Vertex l.length)) := by
    refine iso_optRev_eq e hadj hP_iff hW_eq (fun u => ?_) (fun u => ?_)
    · simp only [Commitment.singletonYes_yes, Finset.mem_singleton]
      constructor
      · rintro rfl; simp [e, partitionGraphEquiv]
      · intro h; apply e.injective; simpa [e, partitionGraphEquiv] using h
    · simp
  have htarget : ((inst.target : ℕ) : ℝ≥0∞) =
      (((3 / 4 : ℝ≥0) * (∑ i : Fin l.length, a4 i) : ℝ≥0) : ℝ≥0∞) := by
    rw [hS4]
    have hnn : (inst.target : ℝ≥0) = (3 / 4 : ℝ≥0) * ((4 * l.sum : ℕ) : ℝ≥0) := by
      dsimp only [inst, partitionToStackelberg]
      ext; push_cast; ring
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn
  have hcommit : inst.commitBuy = true := rfl
  constructor
  · rintro ⟨_, ⟨hv, hrev⟩⟩
    have hvEq : (⟨inst.commitVertex, hv⟩ : {v // v ∈ inst.graph.vertices}) = ⟨0, h0Mem⟩ := rfl
    simp only [hcommit, ↓reduceIte, hvEq, hOptEq, htarget] at hrev
    obtain ⟨I, hI⟩ := (figure8_optRev_ge_three_quarters_iff a4).mp hrev
    have hI_nat : 2 * (∑ i ∈ I, l[i]) = l.sum := by
      rw [hS4] at hI
      have hI_r : (2 : ℝ) * (∑ i ∈ I, (4 : ℝ) * (l[i] : ℝ)) = (4 : ℝ) * (l.sum : ℝ) := by
        have h1 := congrArg NNReal.toReal hI
        simp only [a4, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_sum, NNReal.coe_natCast,
          Nat.cast_mul, Nat.cast_ofNat] at h1
        exact h1
      have hR2 : (2 : ℝ) * (∑ i ∈ I, (l[i] : ℝ)) = (l.sum : ℝ) := by
        rw [← Finset.mul_sum] at hI_r; linarith
      have hR3 : ((2 * (∑ i ∈ I, l[i]) : ℕ) : ℝ) = (l.sum : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
        exact hR2
      exact Nat.cast_injective hR3
    obtain ⟨s, hs, hsum⟩ := (exists_finset_sum_iff_sublist l (∑ i ∈ I, l[i])).mp ⟨I, rfl⟩
    exact ⟨s, hs, by rw [hsum, hI_nat]⟩
  · rintro ⟨s, hs, hsum⟩
    refine ⟨hTree, h0Mem, ?_⟩
    have hvEq : (⟨inst.commitVertex, h0Mem⟩ : {v // v ∈ inst.graph.vertices}) = ⟨0, h0Mem⟩ := rfl
    simp only [hcommit, ↓reduceIte, hvEq, hOptEq, htarget]
    apply (figure8_optRev_ge_three_quarters_iff a4).mpr
    obtain ⟨I, hI⟩ := (exists_finset_sum_iff_sublist l s.sum).mpr ⟨s, hs, rfl⟩
    refine ⟨I, ?_⟩
    rw [hS4]
    ext
    dsimp only [a4]
    have hI' : (∑ i ∈ I, (l[i] : ℝ)) = (s.sum : ℝ) := by
      rw [← Nat.cast_sum]; exact congrArg Nat.cast hI
    have hsum' : (2 : ℝ) * (s.sum : ℝ) = (l.sum : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hsum
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_sum, NNReal.coe_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [← Finset.mul_sum, hI']
    linarith

/-- Polynomial-time many-one reduction from `Partition` to `StackelbergVCSingleCommit`. -/
theorem polyTimeReducible_partition_stackelbergVC :
    PolyTimeReducible (encList encNat) encStackelbergVCCommitInstance
      Partition StackelbergVCSingleCommit :=
  ⟨partitionToStackelberg, computableInPolyTime_partitionToStackelberg,
    fun l => (partitionToStackelberg_mem_iff l).symm⟩

/-- **Theorem `NPCommitment` (Section 1.2, lines 274–276 & Section 5, lines 966–997 of
`arXiv:2607.16078`)**: Stackelberg Vertex Cover on trees with a single vertex commitment is
`NP`-hard. -/
theorem stackelbergVC_singleCommit_npHard :
    NPHard encStackelbergVCCommitInstance StackelbergVCSingleCommit :=
  Partition_npHard.trans polyTimeReducible_partition_stackelbergVC

end PartitionReduction

end Papers.arxiv_2607_16078
