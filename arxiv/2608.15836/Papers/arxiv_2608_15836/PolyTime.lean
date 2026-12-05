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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_15836.Algorithm
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.PolyTimeBase

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.Adversarial
import Papers.arxiv_2608_15836.Knapsack
import Papers.arxiv_2608_15836.LayeredGraph
import Papers.arxiv_2608_15836.Reformulation
import Papers.arxiv_2608_15836.Subproblem

/-!
# Binary Turing-Machine Strongly Polynomial-Time Certification (Theorem 1, Part 2)

Connects the deterministic multi-tape Turing-machine polynomial-time solver `solveRRRSFlat`
(`PolyTimeBase.lean`) to exact optimality for `IsOptimalRRRS` and `IsOptimalRRRSWithNeighborhood`
across all three recovery neighborhoods (`inclusion`, `exclusion`, `symmDiff`) with binary-encoded
neighborhood parameter `k : ℕ`, completing the Grötschel–Lovász–Schrijver strongly polynomial-time
proof of Theorem 1 (`main.tex:447--450`).

## Main definitions
* `solveRRRSFlatInc`, `solveRRRSFlatExc`, `solveRRRSFlatSym`: binary-encodable Turing-machine
  solvers for the inclusion, exclusion, and symmetric-difference neighborhoods.

## Main results
* `solveRRRSFlat_optimal`: exact optimality of `solveRRRSFlat (toFlatRRRS inst)` for
  `IsOptimalRRRS`.
* `theorem_strongly_poly_rrrs_turing`: combined deterministic multi-tape Turing-machine polynomial
  time (`ComputableInPolyTime`) and exact optimality across all three recovery neighborhoods.
-/

public section

namespace Papers.arxiv_2608_15836

open Turing.MultiTapeTM

section PermAndKnapsackBridge

private theorem perm_exists_equiv {α : Type*} : ∀ {A B : List α}, A.Perm B →
    ∃ e : Fin A.length ≃ Fin B.length, ∀ i : Fin A.length, B[(e i).1] = A[i.1]
  | _, _, .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _, _, .cons x h => by
    obtain ⟨e, he⟩ := perm_exists_equiv h
    let e' : Fin (x :: _).length ≃ Fin (x :: _).length :=
      { toFun := Fin.cases 0 (fun j ↦ (e j).succ)
        invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    refine ⟨e', fun i ↦ ?_⟩
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simpa [e'] using he j
  | _, _, .swap x y l => by
    let p0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let p1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap p0 p1, fun i ↦ ?_⟩
    rcases i with ⟨idx, hidx⟩
    match idx with
    | 0 =>
      have h0 : (⟨0, hidx⟩ : Fin (l.length + 2)) = p0 := rfl
      have hsw : Equiv.swap p0 p1 ⟨0, hidx⟩ = p1 := by rw [h0]; exact Equiv.swap_apply_left p0 p1
      simp only [hsw, p1]; rfl
    | 1 =>
      have h1 : (⟨1, hidx⟩ : Fin (l.length + 2)) = p1 := rfl
      have hsw : Equiv.swap p0 p1 ⟨1, hidx⟩ = p0 := by rw [h1]; exact Equiv.swap_apply_right p0 p1
      simp only [hsw, p0]; rfl
    | n + 2 =>
      have hne0 : (⟨n + 2, hidx⟩ : Fin (l.length + 2)) ≠ p0 := by
        intro h; have := congrArg Fin.val h; simp [p0] at this
      have hne1 : (⟨n + 2, hidx⟩ : Fin (l.length + 2)) ≠ p1 := by
        intro h; have := congrArg Fin.val h; simp [p1] at this
      have hsw : Equiv.swap p0 p1 ⟨n + 2, hidx⟩ = ⟨n + 2, hidx⟩ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp only [hsw]; rfl
  | _, _, .trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := perm_exists_equiv h₁
    obtain ⟨e₂, he₂⟩ := perm_exists_equiv h₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private theorem greedyCost_eq_of_perm_sorted {P₁ P₂ : List (KnapsackPiece ℚ)} {rem : ℚ}
    (hperm : P₁.Perm P₂) (hs₁ : P₁.Pairwise (fun a b ↦ a.cost ≤ b.cost))
    (hs₂ : P₂.Pairwise (fun a b ↦ a.cost ≤ b.cost))
    (hcap₁ : ∀ p ∈ P₁, 0 ≤ p.cap)
    (hrem0 : 0 ≤ rem) (hrem_le : rem ≤ (P₁.map (·.cap)).sum) :
    greedyCost P₁ rem = greedyCost P₂ rem := by
  have hle_dir : ∀ (A B : List (KnapsackPiece ℚ)), A.Perm B →
      B.Pairwise (fun a b ↦ a.cost ≤ b.cost) → (∀ p ∈ A, 0 ≤ p.cap) →
      rem ≤ (A.map (·.cap)).sum → greedyCost B rem ≤ greedyCost A rem := by
    intro A B hAB hsB hcapA hremA
    have hcapB : ∀ p ∈ B, 0 ≤ p.cap := fun p hp ↦ hcapA p (hAB.symm.subset hp)
    obtain ⟨hw_bnd, hw_sum, hw_cost⟩ := greedyAlloc_feasible (rem := rem) hcapA hrem0 hremA
    let wA := greedyAlloc A rem
    have hwA_len : wA.length = A.length := greedyAlloc_length A rem
    obtain ⟨e, he⟩ := perm_exists_equiv hAB
    let wB : List ℚ := List.ofFn fun j : Fin B.length ↦ wA[(e.symm j).1]'(by omega)
    have hwB_len : wB.length = B.length := by simp [wB]
    have hwB_bnd : ∀ (k : ℕ) (hk : k < B.length),
        0 ≤ wB[k]'(by omega) ∧ wB[k]'(by omega) ≤ B[k].cap := by
      intro k hk
      simp only [wB, List.getElem_ofFn]
      have hBk : B[k] = A[(e.symm ⟨k, hk⟩).1] := by simpa using he (e.symm ⟨k, hk⟩)
      rw [hBk]
      exact hw_bnd (e.symm ⟨k, hk⟩).1 (e.symm ⟨k, hk⟩).2
    have hwB_sum : wB.sum = rem := by
      rw [← hw_sum]
      have h1 : wB.sum = ∑ j : Fin B.length, wA[(e.symm j).1]'(by omega) := by
        simp [wB, List.sum_ofFn]
      have h2 : wA.sum = ∑ i : Fin A.length, wA[i.1]'(by omega) := by
        have hof : List.ofFn (fun i : Fin A.length ↦ wA[i.1]'(by omega)) = wA :=
          List.ext_getElem (by simp [hwA_len]) fun k hk1 hk2 ↦ by simp
        conv_lhs => rw [← hof]
        exact List.sum_ofFn
      rw [h1, h2]
      exact Equiv.sum_comp e.symm (fun i : Fin A.length ↦ wA[i.1]'(by omega))
    have hwB_cost : pieceListCost B wB = pieceListCost A wA := by
      rw [← pieceListCost_eq_zipWith_sum B wB hwB_len, ← pieceListCost_eq_zipWith_sum A wA hwA_len]
      have h1 : (List.zipWith (fun q w ↦ q.cost * w) B wB).sum =
          ∑ j : Fin B.length, B[j.1].cost * wA[(e.symm j).1]'(by omega) := by
        have hof : List.zipWith (fun q w ↦ q.cost * w) B wB =
            List.ofFn fun j : Fin B.length ↦ B[j.1].cost * wA[(e.symm j).1]'(by omega) :=
          List.ext_getElem (by simp [hwB_len]) fun k hk1 hk2 ↦ by simp [wB]
        rw [hof, List.sum_ofFn]
      have h2 : (List.zipWith (fun q w ↦ q.cost * w) A wA).sum =
          ∑ i : Fin A.length, A[i.1].cost * wA[i.1]'(by omega) := by
        have hof : List.zipWith (fun q w ↦ q.cost * w) A wA =
            List.ofFn fun i : Fin A.length ↦ A[i.1].cost * wA[i.1]'(by omega) :=
          List.ext_getElem (by simp [hwA_len]) fun k hk1 hk2 ↦ by simp
        rw [hof, List.sum_ofFn]
      rw [h1, h2]
      have hcongr : ∑ j : Fin B.length, B[j.1].cost * wA[(e.symm j).1]'(by omega) =
          ∑ j : Fin B.length, A[(e.symm j).1].cost * wA[(e.symm j).1]'(by omega) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hBj : B[j.1] = A[(e.symm j).1] := by simpa using he (e.symm j)
          rw [hBj]
      rw [hcongr]
      exact Equiv.sum_comp e.symm (fun i : Fin A.length ↦ A[i.1].cost * wA[i.1]'(by omega))
    have hgc := greedyCost_le hsB hcapB hwB_len hwB_bnd
    rw [hwB_sum, hwB_cost, hw_cost] at hgc
    exact hgc
  refine le_antisymm ?_ (hle_dir P₁ P₂ hperm hs₂ hcap₁ hrem_le)
  have hcap₂ : ∀ p ∈ P₂, 0 ≤ p.cap := fun p hp ↦ hcap₁ p (hperm.symm.subset hp)
  have hsum_eq : (P₁.map (·.cap)).sum = (P₂.map (·.cap)).sum := (hperm.map _).sum_eq
  exact hle_dir P₂ P₁ hperm.symm hs₁ hcap₂ (hsum_eq ▸ hrem_le)

end PermAndKnapsackBridge

section OptimalityBridge

private theorem maxGroupSizeFlat_toFlatRRRS (inst : RRRSInstance ℚ) :
    maxGroupSizeFlat (toFlatRRRS inst).1.1 = inst.maxGroupSize := by
  have hmap_len : ((toFlatRRRS inst).1.1).map List.length =
      (List.finRange inst.n).map inst.m := by
    refine List.ext_getElem (by simp [toFlatRRRS_length]) fun k hk1 hk2 ↦ ?_
    have hk : k < inst.n := by simpa [toFlatRRRS_length] using hk1
    have hget := toFlatRRRS_getD inst ⟨k, hk⟩
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [toFlatRRRS_length] using hk),
      Option.getD_some] at hget
    simp only [List.getElem_map, hget, List.length_map, List.length_finRange, List.getElem_finRange]
    have hc : Fin.cast (List.length_finRange (n := inst.n)) ⟨k, by simp [hk]⟩ = ⟨k, hk⟩ :=
      Fin.ext rfl
    rw [hc]
  have hfold_eq : ∀ (l : List FlatGroup) (acc : ℕ),
      l.foldl (fun a g ↦ max a g.length) acc = (l.map List.length).foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons g l ih => intro acc; simp [ih]
  rw [maxGroupSizeFlat_eq, hfold_eq, hmap_len]
  apply le_antisymm
  · have hle : ∀ (l : List ℕ) (acc : ℕ), (∀ a ∈ l, a ≤ inst.maxGroupSize) →
        acc ≤ inst.maxGroupSize → l.foldl max acc ≤ inst.maxGroupSize := by
      intro l
      induction l with
      | nil => intro acc _ h; exact h
      | cons a l ih =>
        intro acc hl hacc
        exact ih _ (fun b hb ↦ hl b (List.mem_cons_of_mem a hb))
          (max_le hacc (hl a List.mem_cons_self))
    exact hle _ 0 (fun a ha ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact inst.le_maxGroupSize i) (Nat.zero_le _)
  · obtain ⟨i, hi⟩ := inst.exists_eq_maxGroupSize
    rw [← hi]
    have hmem : inst.m i ∈ (List.finRange inst.n).map inst.m :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hge : ∀ (l : List ℕ) (acc : ℕ), inst.m i ∈ l → inst.m i ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro _ h; exact absurd h List.not_mem_nil
      | cons a l ih =>
        intro acc h
        rcases List.mem_cons.mp h with rfl | hl
        · have hmono : ∀ (l' : List ℕ) (u : ℕ), u ≤ l'.foldl max u := by
            intro l'; induction l' with
            | nil => intro u; exact le_rfl
            | cons _ _ ih' => intro u; exact (le_max_left _ _).trans (ih' _)
          exact (le_max_right acc (inst.m i)).trans (hmono l _)
        · exact ih _ hl
    exact hge _ 0 hmem

private theorem betaCandidates_subset_flatBetaCandidates (inst : RRRSInstance ℚ) {β : ℚ}
    (hβ : β ∈ betaCandidates inst.n inst.maxGroupSize inst.r) :
    β ∈ flatBetaCandidates (toFlatRRRS inst) := by
  rw [mem_betaCandidates_iff] at hβ
  have hmem := mem_flatBetaCandidates_iff (toFlatRRRS inst) β
  dsimp only at hmem
  rw [hmem, toFlatRRRS_length, maxGroupSizeFlat_toFlatRRRS, toFlatRRRS_r]
  rcases hβ with rfl | ⟨k, hk, rfl⟩ | ⟨l₂, hl₂, t, ht, hd0, rfl, h0, h1⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
  · refine Or.inr (Or.inr ⟨l₂, hl₂, t, ht, ?_, h0, h1⟩)
    simp only [hd0, ↓reduceIte]

private theorem flatItemCost_eq_subproblem (inst : RRRSInstance ℚ) (i : Fin inst.n) {β γ : ℚ}
    (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : IsValidGamma inst i γ) (p : Fin (inst.m i)) :
    let g := (toFlatRRRS inst).1.1.getD i.1 []
    flatItemCost g β γ ((inst.C i p, inst.cNom i p), inst.delta i p) p.1 =
      inst.C i p + groupSubproblemCost inst i β p γ := by
  intro g
  have hγ' := isValidGamma_iff.mp hγ
  have hg_eq : g = (List.finRange (inst.m i)).map
      fun j ↦ ((inst.C i j, inst.cNom i j), inst.delta i j) := toFlatRRRS_getD inst i
  let other : List (ℚ × ℚ) :=
    (g.zipIdx.filter fun q ↦ q.2 != p.1).flatMap fun q ↦
      [(q.1.1.2, β), (q.1.1.2 + q.1.2, 1 - β)]
  have hzip_eq : g.zipIdx = (List.finRange (inst.m i)).map
      fun j ↦ (((inst.C i j, inst.cNom i j), inst.delta i j), j.1) := by
    rw [hg_eq]
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    have hk : k < inst.m i := by simpa using hk1
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Nat.zero_add]
    have hc : Fin.cast (List.length_finRange (n := inst.m i)) ⟨k, by simp [hk]⟩ = ⟨k, hk⟩ :=
      Fin.ext rfl
    simp [hc]
  have hother_eq : other.map (fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ)) =
      ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).flatMap fun j ↦
        [⟨inst.cNom i j, β⟩, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩] := by
    dsimp only [other]
    rw [hzip_eq, List.filter_map, List.flatMap_map, List.map_flatMap]
    have hfilt : (List.finRange (inst.m i)).filter
        ((fun q : FlatItem × ℕ ↦ q.2 != p.1) ∘
          fun j ↦ (((inst.C i j, inst.cNom i j), inst.delta i j), j.1)) =
        (List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p)) := by
      refine congrArg (fun fn ↦ (List.finRange (inst.m i)).filter fn) ?_
      funext j
      by_cases hj : j.1 = p.1
      · simp [hj, Fin.ext_iff]
      · simp [hj, Fin.ext_iff]
    rw [hfilt]
    rfl
  let Pflat : List (KnapsackPiece ℚ) :=
    (sortFlatPieces other).map (fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ))
  let Psub : List (KnapsackPiece ℚ) := (groupOtherPieces inst i β p).map (·.piece)
  have hperm_raw : Psub.Perm (other.map fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ)) := by
    rw [hother_eq]
    have hp := (groupOtherPieces_perm inst i β p).map (·.piece)
    simpa [Psub, List.map_flatMap] using hp
  have hperm : Pflat.Perm Psub := ((sortFlatPieces_perm other).map _).trans hperm_raw.symm
  have hs_flat : Pflat.Pairwise (fun a b ↦ a.cost ≤ b.cost) :=
    List.pairwise_map.mpr (sortFlatPieces_sorted other)
  have hs_sub : Psub.Pairwise (fun a b ↦ a.cost ≤ b.cost) := groupOtherPieces_sorted inst i β p
  have hcap_flat : ∀ q ∈ Pflat, 0 ≤ q.cap := by
    intro q hq
    have hq' := ((sortFlatPieces_perm other).map _).subset hq
    rw [hother_eq] at hq'
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq'
    obtain ⟨_, _, rfl | rfl⟩ := hq'
    · exact hβ.1
    · linarith [hβ.2]
  have hcap_sum : (Pflat.map (·.cap)).sum = ((inst.m i - 1 : ℕ) : ℚ) := by
    have hpm : (Pflat.map (·.cap)).Perm
        ((other.map fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ)).map (·.cap)) :=
      ((sortFlatPieces_perm other).map (fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ))).map (·.cap)
    rw [hpm.sum_eq, hother_eq, List.map_flatMap]
    have hmap : (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).flatMap fun _ ↦
        [β, 1 - β]).sum =
        (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).length : ℚ) := by
      have hgen : ∀ l : List (Fin (inst.m i)),
          (l.flatMap fun _ ↦ [β, 1 - β]).sum = (l.length : ℚ) := by
        intro l; induction l with
        | nil => simp
        | cons _ l ih => simp [ih]; ring
      exact hgen _
    have hlen : ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).length =
        inst.m i - 1 := by
      have hnd := (List.nodup_finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))
      have hto : ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).toFinset =
          Finset.univ.erase p := by ext j; simp
      rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_fin]
    have hfm : (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).flatMap fun j ↦
        ([⟨inst.cNom i j, β⟩, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩] :
          List (KnapsackPiece ℚ)).map (·.cap)).sum =
        (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).flatMap fun _ ↦
          [β, 1 - β]).sum := rfl
    rw [hfm, hmap, hlen]
  have hrem_le : 1 - γ ≤ (Pflat.map (·.cap)).sum := by
    rw [hcap_sum]
    by_cases hm1 : inst.m i = 1
    · rw [hγ'.2.2 hm1, sub_self, hm1]; simp
    · have hm2 : 2 ≤ inst.m i := by have := inst.hm i; omega
      have h1 : (1 : ℚ) ≤ ((inst.m i - 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 1 ≤ inst.m i - 1)
      linarith [hγ'.1]
  have hgc := greedyCost_eq_of_perm_sorted hperm hs_flat hs_sub hcap_flat
    (sub_nonneg.mpr hγ'.2.1) hrem_le
  rw [flatItemCost_eq, groupSubproblemCost_eq]
  dsimp only
  rw [flatGreedyCost_eq_greedyCost]
  change inst.C i p + inst.cNom i p * min γ β + (inst.cNom i p + inst.delta i p) * max 0 (γ - β) +
      greedyCost Pflat (1 - γ) =
    inst.C i p + (inst.cNom i p * min γ β + (inst.cNom i p + inst.delta i p) * max 0 (γ - β) +
      greedyCost Psub (1 - γ))
  rw [hgc]; ring

private theorem flatGroupTable_spec (inst : RRRSInstance ℚ) (i : Fin inst.n) {β : ℚ}
    (hβ : 0 ≤ β ∧ β ≤ 1) (tag : GammaTag inst.maxGroupSize) :
    let t : ℕ := match tag with | .zero => 0 | .beta => 1 | .oneSub ℓ => ℓ.1 + 2
    let entry := ((flatAllTables (toFlatRRRS inst) β).getD i.1 []).getD t none
    (IsValidGamma inst i (gammaVal β tag) →
      ∃ p : Fin (inst.m i), entry = some (groupArcCost inst i β (gammaVal β tag), p.1) ∧
        inst.C i p + groupSubproblemCost inst i β p (gammaVal β tag) =
          groupArcCost inst i β (gammaVal β tag)) ∧
    (¬ IsValidGamma inst i (gammaVal β tag) → entry = none) := by
  intro t entry
  have hn : (toFlatRRRS inst).1.1.length = inst.n := toFlatRRRS_length inst
  have hm : maxGroupSizeFlat (toFlatRRRS inst).1.1 = inst.maxGroupSize :=
    maxGroupSizeFlat_toFlatRRRS inst
  have ht_lt : t < maxGroupSizeFlat (toFlatRRRS inst).1.1 + 2 := by
    rw [hm]
    cases tag with
    | zero => dsimp only [t]; omega
    | beta => dsimp only [t]; omega
    | oneSub ℓ => dsimp only [t]; have := ℓ.2; omega
  have ht_val : tagCodeVal β t = gammaVal β tag := by
    cases tag with
    | zero => dsimp only [t]; simp
    | beta => dsimp only [t]; simp
    | oneSub ℓ => dsimp only [t]; simp
  let g := (toFlatRRRS inst).1.1.getD i.1 []
  have hentry_eq : entry = flatGroupArcEntry g β (gammaVal β tag) := by
    dsimp only [entry]
    rw [flatAllTables_getD (toFlatRRRS inst) β (by rw [hn]; exact i.2) ht_lt, ht_val]
  have hg_eq : g = (List.finRange (inst.m i)).map
      fun j ↦ ((inst.C i j, inst.cNom i j), inst.delta i j) := toFlatRRRS_getD inst i
  have hg_len : g.length = inst.m i := by rw [hg_eq]; simp
  have hcond_iff : (decide (0 ≤ gammaVal β tag) && decide (gammaVal β tag ≤ 1) &&
      (!(g.length == 1) || decide (gammaVal β tag = 1))) = true ↔
      IsValidGamma inst i (gammaVal β tag) := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, decide_eq_true_eq, hg_len, isValidGamma_iff, ← imp_iff_not_or, and_assoc]
  rw [hentry_eq, flatGroupArcEntry_eq]
  constructor
  · intro hvalid
    have hct := hcond_iff.mpr hvalid
    simp only [hct, ↓reduceIte]
    have hg_zip : g.zipIdx = (List.finRange (inst.m i)).map
        fun j ↦ (((inst.C i j, inst.cNom i j), inst.delta i j), j.1) := by
      rw [hg_eq]
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      have hk : k < inst.m i := by simpa using hk1
      simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Nat.zero_add]
      have hc : Fin.cast (List.length_finRange (n := inst.m i)) ⟨k, by simp [hk]⟩ = ⟨k, hk⟩ :=
        Fin.ext rfl
      simp [hc]
    let f : Fin (inst.m i) → ℚ :=
      fun p ↦ inst.C i p + groupSubproblemCost inst i β p (gammaVal β tag)
    have hlist_eq : (g.zipIdx.map fun q ↦ some (flatItemCost g β (gammaVal β tag) q.1 q.2, q.2)) =
        (List.finRange (inst.m i)).map fun p ↦ some (f p, p.1) := by
      rw [hg_zip, List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      have hfi := flatItemCost_eq_subproblem inst i hβ hvalid p
      dsimp only at hfi
      simp only [Function.comp_apply, f, g, hfi]
    rw [hlist_eq]
    have hfold_spec : ∀ (l : List (Fin (inst.m i))) (acc : Option (ℚ × ℕ)),
        (∀ c idx, acc = some (c, idx) → ∃ p : Fin (inst.m i), idx = p.1 ∧ c = f p) →
        (∀ c0 idx0, acc = some (c0, idx0) →
          ∃ q, (l.map fun p ↦ some (f p, p.1)).foldl flatOptMin acc = some q ∧ q.1 ≤ c0) ∧
        (∀ p ∈ l, ∃ q, (l.map fun p ↦ some (f p, p.1)).foldl flatOptMin acc = some q ∧
          q.1 ≤ f p) ∧
        (∀ c idx, (l.map fun p ↦ some (f p, p.1)).foldl flatOptMin acc = some (c, idx) →
          ∃ p : Fin (inst.m i), idx = p.1 ∧ c = f p) := by
      intro l
      induction l with
      | nil =>
        intro acc hacc
        exact ⟨fun c0 idx0 h ↦ ⟨(c0, idx0), h, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil, hacc⟩
      | cons p0 l ih =>
        intro acc hacc
        simp only [List.map_cons, List.foldl_cons]
        have hacc' : ∀ c idx, flatOptMin acc (some (f p0, p0.1)) = some (c, idx) →
            ∃ p : Fin (inst.m i), idx = p.1 ∧ c = f p := by
          intro c idx h
          rcases flatOptMin_eq_some_or h with h1 | h2
          · exact hacc c idx h1
          · simp only [Option.some.injEq, Prod.mk.injEq] at h2
            exact ⟨p0, h2.2.symm, h2.1.symm⟩
        have hih := ih _ hacc'
        refine ⟨?_, ?_, hih.2.2⟩
        · intro c0 idx0 h0
          obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_left (y := some (f p0, p0.1)) h0
          obtain ⟨q, hq, hqle⟩ := hih.1 q1.1 q1.2 hq1
          exact ⟨q, hq, hqle.trans hq1le⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpl
          · obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_right (x := acc) (rfl : some (f p, p.1) = _)
            obtain ⟨q, hq, hqle⟩ := hih.1 q1.1 q1.2 hq1
            exact ⟨q, hq, hqle.trans hq1le⟩
          · exact hih.2.1 p hpl
    have hfs := hfold_spec (List.finRange (inst.m i)) none (fun _ _ h ↦ by cases h)
    obtain ⟨q, hq_eq, hq_le⟩ :=
      hfs.2.1 (groupArcItem inst i β (gammaVal β tag)) (List.mem_finRange _)
    obtain ⟨p, hp_idx, hp_val⟩ := hfs.2.2 q.1 q.2 hq_eq
    have hopt_spec := groupArcCost_spec hβ hvalid
    have hle_arc : groupArcCost inst i β (gammaVal β tag) ≤ f p := by
      obtain ⟨⟨y, α, hfeas, hobj⟩, _⟩ :=
        isSubproblemVal_iff.mp (groupSubproblemCost_isSubproblemVal hβ p hvalid)
      simpa [f, ← hobj] using hopt_spec.2 p y α hfeas
    have hge_arc : f (groupArcItem inst i β (gammaVal β tag)) =
        groupArcCost inst i β (gammaVal β tag) := by
      obtain ⟨y, α, hfeas, hobj⟩ := hopt_spec.1
      have hmin := (isSubproblemVal_iff.mp (groupSubproblemCost_isSubproblemVal hβ
        (groupArcItem inst i β (gammaVal β tag)) hvalid)).2 ⟨y, α, hfeas, rfl⟩
      have hmax : groupArcCost inst i β (gammaVal β tag) ≤
          f (groupArcItem inst i β (gammaVal β tag)) := by
        obtain ⟨⟨y', α', hf', ho'⟩, _⟩ := isSubproblemVal_iff.mp
          (groupSubproblemCost_isSubproblemVal hβ (groupArcItem inst i β (gammaVal β tag)) hvalid)
        simpa [f, ← ho'] using hopt_spec.2 _ y' α' hf'
      dsimp only [f] at hmax ⊢
      linarith
    have hq_val : q.1 = groupArcCost inst i β (gammaVal β tag) :=
      le_antisymm (hq_le.trans (le_of_eq hge_arc)) (hp_val ▸ hle_arc)
    refine ⟨p, ?_, hp_val.symm.trans hq_val⟩
    rw [hq_eq, show q = (groupArcCost inst i β (gammaVal β tag), p.1) from Prod.ext hq_val hp_idx]
  · intro hnot
    have hcf : (decide (0 ≤ gammaVal β tag) && decide (gammaVal β tag ≤ 1) &&
        (!(g.length == 1) || decide (gammaVal β tag = 1))) = false := by
      cases hb : (decide (0 ≤ gammaVal β tag) && decide (gammaVal β tag ≤ 1) &&
        (!(g.length == 1) || decide (gammaVal β tag = 1)))
      · rfl
      · exact absurd (hcond_iff.mp hb) hnot
    simp [hcf]

/-- Valid flat DP suffix invariant at layer `k ≤ n`. -/
private def IsOptimalFlatDPLayer (inst : RRRSInstance ℚ) (β : ℚ) (k : ℕ) (hk : k ≤ inst.n)
    (layer : FlatDPLayer) : Prop :=
  layer.length = (k + 1) * (k * inst.maxGroupSize + 1) ∧
  ∀ (a : ℕ) (ha : a < k + 1) (bIdx : ℕ) (hb : bIdx < k * inst.maxGroupSize + 1),
    let entry := layer.getD (a * (k * inst.maxGroupSize + 1) + bIdx) none
    (∀ c ch, entry = some (c, ch) →
      ∃ hch : ch.length = inst.n - k,
      ∃ tags : List (GammaTag inst.maxGroupSize),
        ∃ htags : tags.length = inst.n - k,
        (∀ t : Fin (inst.n - k), IsValidGamma inst ⟨k + t.1, by omega⟩
          (gammaVal β (tags[t.1]'(by omega)))) ∧
        (inst.r : ℚ) ≤ vertexLabel inst.r β
            (LayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ ⟨a, ha⟩ ⟨bIdx, hb⟩) +
            ∑ t : Fin (inst.n - k), gammaVal β (tags[t.1]'(by omega)) ∧
        (∀ t : Fin (inst.n - k),
          ∃ p : Fin (inst.m ⟨k + t.1, by omega⟩),
            ch[t.1]'(by omega) = p.1 ∧
            inst.C ⟨k + t.1, by omega⟩ p +
              groupSubproblemCost inst ⟨k + t.1, by omega⟩ β p
                (gammaVal β (tags[t.1]'(by omega))) =
              groupArcCost inst ⟨k + t.1, by omega⟩ β (gammaVal β (tags[t.1]'(by omega)))) ∧
        c = ∑ t : Fin (inst.n - k),
          groupArcCost inst ⟨k + t.1, by omega⟩ β (gammaVal β (tags[t.1]'(by omega)))) ∧
    (∀ (tags : List (GammaTag inst.maxGroupSize)) (htags : tags.length = inst.n - k),
      (∀ t : Fin (inst.n - k), IsValidGamma inst ⟨k + t.1, by omega⟩
        (gammaVal β (tags[t.1]'(by omega)))) →
      (inst.r : ℚ) ≤ vertexLabel inst.r β
          (LayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ ⟨a, ha⟩ ⟨bIdx, hb⟩) +
          ∑ t : Fin (inst.n - k), gammaVal β (tags[t.1]'(by omega)) →
      ∃ q, entry = some q ∧
        q.1 ≤ ∑ t : Fin (inst.n - k),
          groupArcCost inst ⟨k + t.1, by omega⟩ β (gammaVal β (tags[t.1]'(by omega))))

private theorem flatSolveForBeta_spec (inst : RRRSInstance ℚ) {β : ℚ} (hβ : 0 ≤ β ∧ β ≤ 1) :
    let res := flatSolveForBeta (toFlatRRRS inst) β
    (∀ val ch, res = some (val, ch) →
      ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
        ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
        ∃ y α, MipFeasible inst (choiceToVec inst σ) y α β ∧
          mipObj inst (choiceToVec inst σ) y α β = val) ∧
    (∀ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
        (layeredSink inst.n inst.maxGroupSize),
      ∃ q, res = some q ∧ q.1 ≤ pathCost inst β p + β * inst.gamma) := by
  have hn : (toFlatRRRS inst).1.1.length = inst.n := toFlatRRRS_length inst
  have hm : maxGroupSizeFlat (toFlatRRRS inst).1.1 = inst.maxGroupSize :=
    maxGroupSizeFlat_toFlatRRRS inst
  let par := ((inst.n, inst.maxGroupSize), flatAllTables (toFlatRRRS inst) β)
  have hdp : ∀ (d : ℕ) (hd : d ≤ inst.n),
      ((flatDPStep par)^[d] (0, flatDPBaseLayer (toFlatRRRS inst) β)).1 = d ∧
      IsOptimalFlatDPLayer inst β (inst.n - d) (Nat.sub_le inst.n d)
        ((flatDPStep par)^[d] (0, flatDPBaseLayer (toFlatRRRS inst) β)).2 := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨rfl, ?_, fun a ha bIdx hb ↦ ?_⟩
      · simp [flatDPBaseLayer_length, hn, hm]
      · have hget : (flatDPBaseLayer (toFlatRRRS inst) β).getD
            (a * ((inst.n - 0) * inst.maxGroupSize + 1) + bIdx) none =
            if decide ((inst.r : ℚ) ≤ vertexLabel inst.r β
              (LayeredVertex.state (n := inst.n) ⟨inst.n - 0, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
                ⟨a, ha⟩ ⟨bIdx, hb⟩))
            then some (0, []) else none := by
          have hg := flatDPBaseLayer_getD (toFlatRRRS inst) β
            (by rw [hn]; simpa using ha) (by rw [hn, hm]; simpa using hb)
          rw [hn, hm, toFlatRRRS_r] at hg
          simpa [vertexLabel_state] using hg
        dsimp only [Function.iterate_zero_apply]
        rw [hget]
        constructor
        · intro c ch hEq
          split_ifs at hEq with hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          refine ⟨by simp, [], by simp, fun t ↦ Fin.elim0 (by simpa using t), ?_,
            fun t ↦ Fin.elim0 (by simpa using t), by simp⟩
          simpa using of_decide_eq_true hle
        · intro tags _ _ hsum
          have h0_sum : ∑ t : Fin (inst.n - (inst.n - 0)),
              gammaVal β (tags[t.1]'(by omega)) = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            exact absurd t.2 (by omega)
          have h0_cost : ∑ t : Fin (inst.n - (inst.n - 0)),
              groupArcCost inst ⟨inst.n - 0 + t.1, by omega⟩ β
                (gammaVal β (tags[t.1]'(by omega))) = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            exact absurd t.2 (by omega)
          rw [h0_sum, add_zero] at hsum
          rw [h0_cost]
          have hdec : decide ((inst.r : ℚ) ≤ vertexLabel inst.r β
              (LayeredVertex.state (n := inst.n) ⟨inst.n - 0, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
                ⟨a, ha⟩ ⟨bIdx, hb⟩)) = true := decide_eq_true hsum
          simp only [hdec, ↓reduceIte]
          exact ⟨(0, []), rfl, le_rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨hd_eq, hprev⟩ := ih (Nat.le_of_succ_le hd)
      rw [Function.iterate_succ_apply']
      set st := (flatDPStep par)^[d] (0, flatDPBaseLayer (toFlatRRRS inst) β)
      have hk : inst.n - (d + 1) < inst.n := by omega
      have hsucc : inst.n - (d + 1) + 1 = inst.n - d := by omega
      set k := inst.n - (d + 1)
      have hprev' : IsOptimalFlatDPLayer inst β (k + 1) hk st.2 := by
        simpa [k, hsucc] using hprev
      refine ⟨by rw [flatDPStep_fst, hd_eq], ?_, fun a ha bIdx hb ↦ ?_⟩
      · simpa [par, hd_eq] using flatDPStep_snd_length par st
      · have ha_k : a < k + 1 := ha
        have hb_k : bIdx < k * inst.maxGroupSize + 1 := hb
        have hget : (flatDPStep par st).2.getD (a * (k * inst.maxGroupSize + 1) + bIdx) none =
            flatRelaxTags k inst.maxGroupSize a bIdx
              ((flatAllTables (toFlatRRRS inst) β).getD k []) st.2 := by
          simpa [par, hd_eq, k] using flatDPStep_snd_getD par st
            (by simpa [par, hd_eq] using ha) (by simpa [par, hd_eq] using hb)
        change (∀ c ch, (flatDPStep par st).2.getD (a * (k * inst.maxGroupSize + 1) + bIdx) none =
            some (c, ch) → _) ∧ _
        rw [hget, flatRelaxTags_eq]
        let tagOfCode : ∀ t : ℕ, t < inst.maxGroupSize + 2 → GammaTag inst.maxGroupSize :=
          fun t ht ↦ if h0 : t = 0 then .zero else if h1 : t = 1 then .beta else
            .oneSub ⟨t - 2, by omega⟩
        have hcode_step : ∀ (t : ℕ) (ht : t < inst.maxGroupSize + 2),
            tagCodeAInc t = gammaAInc (tagOfCode t ht) ∧
            tagCodeBShift inst.maxGroupSize t = tagBShift (tagOfCode t ht) := by
          intro t ht
          match t with
          | 0 => simp [tagOfCode]
          | 1 => simp [tagOfCode]
          | ℓ + 2 => simp [tagOfCode]
        have hone_spec : ∀ (t : ℕ) (ht : t < inst.maxGroupSize + 2) (c : ℚ) (ch : List ℕ),
            flatRelaxOneTag k inst.maxGroupSize a bIdx
              ((flatAllTables (toFlatRRRS inst) β).getD k []) st.2 t = some (c, ch) →
            ∃ hch : ch.length = inst.n - k,
            ∃ tags : List (GammaTag inst.maxGroupSize),
              ∃ htags : tags.length = inst.n - k,
              (∀ s : Fin (inst.n - k), IsValidGamma inst ⟨k + s.1, by omega⟩
                (gammaVal β (tags[s.1]'(by omega)))) ∧
              (inst.r : ℚ) ≤ vertexLabel inst.r β
                  (LayeredVertex.state (n := inst.n) ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩
                    ⟨bIdx, hb_k⟩) +
                  ∑ s : Fin (inst.n - k), gammaVal β (tags[s.1]'(by omega)) ∧
              (∀ s : Fin (inst.n - k),
                ∃ p : Fin (inst.m ⟨k + s.1, by omega⟩),
                  ch[s.1]'(by omega) = p.1 ∧
                  inst.C ⟨k + s.1, by omega⟩ p +
                    groupSubproblemCost inst ⟨k + s.1, by omega⟩ β p
                      (gammaVal β (tags[s.1]'(by omega))) =
                    groupArcCost inst ⟨k + s.1, by omega⟩ β
                      (gammaVal β (tags[s.1]'(by omega)))) ∧
              c = ∑ s : Fin (inst.n - k),
                groupArcCost inst ⟨k + s.1, by omega⟩ β (gammaVal β (tags[s.1]'(by omega))) := by
          intro t ht c ch hEq
          rw [flatRelaxOneTag_eq] at hEq
          set tag := tagOfCode t ht
          have ht_match :
              (match tag with | .zero => 0 | .beta => 1 | .oneSub ℓ => ℓ.1 + 2) = t := by
            dsimp only [tag, tagOfCode]
            match t with
            | 0 => rfl
            | 1 => rfl
            | ℓ + 2 => rfl
          have htspec := flatGroupTable_spec inst ⟨k, hk⟩ hβ tag
          dsimp only at htspec
          rw [ht_match] at htspec
          cases hfp : ((flatAllTables (toFlatRRRS inst) β).getD k []).getD t none with
          | none => rw [hfp] at hEq; cases hEq
          | some fp =>
            rw [hfp] at hEq; simp only [Option.elim_some] at hEq
            have hvalid_k : IsValidGamma inst ⟨k, hk⟩ (gammaVal β tag) := by
              by_contra hnot
              rw [htspec.2 hnot] at hfp; cases hfp
            obtain ⟨pk, hpk_eq, hpk_cost⟩ := htspec.1 hvalid_k
            rw [hfp] at hpk_eq
            simp only [Option.some.injEq] at hpk_eq
            obtain ⟨ha_inc, hb_sh⟩ := hcode_step t ht
            have ha' : a + tagCodeAInc t < (k + 1) + 1 := by
              rw [ha_inc]
              change a + gammaAInc tag < (k + 1) + 1
              cases tag <;> simp <;> omega
            have hb' : bIdx + tagCodeBShift inst.maxGroupSize t <
                (k + 1) * inst.maxGroupSize + 1 := by
              rw [hb_sh]
              change bIdx + tagBShift tag < (k + 1) * inst.maxGroupSize + 1
              have hm1 := inst.maxGroupSize_pos
              cases tag with
              | zero => simp [Nat.add_mul]; omega
              | beta => simp [Nat.add_mul]; omega
              | oneSub ℓ => simp [Nat.add_mul]; have := ℓ.2; omega
            cases hnp : st.2.getD
                ((a + tagCodeAInc t) * ((k + 1) * inst.maxGroupSize + 1) +
                  (bIdx + tagCodeBShift inst.maxGroupSize t)) none with
            | none => rw [hnp] at hEq; cases hEq
            | some np =>
              rw [hnp] at hEq
              simp only [Option.elim_some, Option.some.injEq, Prod.mk.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              obtain ⟨hch_len, rest, hrest_len, hrest_val, hrest_sum, hrest_ch, hrest_cost⟩ :=
                (hprev'.2 (a + tagCodeAInc t) ha' (bIdx + tagCodeBShift inst.maxGroupSize t) hb').1
                  np.1 np.2 hnp
              refine ⟨by simp [hch_len]; omega, tag :: rest, by simp [hrest_len]; omega,
                ?_, ?_, ?_, ?_⟩
              · intro s
                rcases s with ⟨s, hs⟩
                cases s with
                | zero => simpa using hvalid_k
                | succ s' =>
                  have hfin : (⟨k + (s' + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + s', by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  simpa [hfin] using hrest_val ⟨s', by omega⟩
              · have hstep_lab := stepState_label (K := ℚ) inst.maxGroupSize_pos inst.r β
                  (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk ⟨a, ha_k⟩ ⟨bIdx, hb_k⟩ tag
                have hst_eq := stepState_eq inst.maxGroupSize_pos
                  (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk ⟨a, ha_k⟩ ⟨bIdx, hb_k⟩ tag
                  (by simpa [ha_inc] using ha') (by simpa [hb_sh] using hb')
                rw [hst_eq] at hstep_lab
                have hlab_cast : vertexLabel inst.r β (LayeredVertex.state (n := inst.n)
                    ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨a + tagCodeAInc t, ha'⟩
                    ⟨bIdx + tagCodeBShift inst.maxGroupSize t, hb'⟩) =
                    vertexLabel inst.r β (LayeredVertex.state (n := inst.n)
                      ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩ ⟨bIdx, hb_k⟩) +
                      gammaVal β tag := by
                  simpa [ha_inc, hb_sh] using hstep_lab
                rw [hlab_cast] at hrest_sum
                have hsum_split : ∑ s : Fin (inst.n - k),
                    gammaVal β ((tag :: rest)[s.1]'(by simp [hrest_len]; omega)) =
                    gammaVal β tag + ∑ s : Fin (inst.n - (k + 1)),
                      gammaVal β (rest[s.1]'(by omega)) := by
                  have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
                  let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
                  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
                  refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ ?_)
                  simp [e]
                linarith
              · intro s
                rcases s with ⟨s, hs⟩
                cases s with
                | zero =>
                  exact ⟨pk, by rw [List.getElem_cons_zero, hpk_eq], by simpa using hpk_cost⟩
                | succ s' =>
                  have hfin : (⟨k + (s' + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + s', by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  obtain ⟨ps, hps_idx, hps_cost⟩ := hrest_ch ⟨s', by omega⟩
                  refine ⟨hfin ▸ ps, ?_, ?_⟩
                  · simp only [List.getElem_cons_succ, hps_idx]
                    have hgen : ∀ (q : Fin inst.n) (hq : ⟨k + 1 + s', by omega⟩ = q)
                        (x : Fin (inst.m ⟨k + 1 + s', by omega⟩)), (hq ▸ x).1 = x.1 := by
                      intro q hq x; subst hq; rfl
                    exact (hgen _ hfin.symm ps).symm
                  · have hgen : ∀ (q : Fin inst.n) (hq : ⟨k + 1 + s', by omega⟩ = q)
                        (x : Fin (inst.m ⟨k + 1 + s', by omega⟩)) (v : ℚ),
                        inst.C ⟨k + 1 + s', by omega⟩ x +
                          groupSubproblemCost inst ⟨k + 1 + s', by omega⟩ β x v =
                          groupArcCost inst ⟨k + 1 + s', by omega⟩ β v →
                        inst.C q (hq ▸ x) + groupSubproblemCost inst q β (hq ▸ x) v =
                          groupArcCost inst q β v := by
                      intro q hq x v h; subst hq; exact h
                    simpa using hgen _ hfin.symm ps _ hps_cost
              · have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
                let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
                rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ, hrest_cost, hpk_eq]
                refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ ?_)
                have hidx : (e.symm s.succ).1 = s.1 + 1 := by simp [e]
                simp only [hidx, List.getElem_cons_succ]
                congr 1
                exact Fin.ext (by dsimp; omega)
        have hfold_spec : ∀ (l : List ℕ) (hl : ∀ t ∈ l, t < inst.maxGroupSize + 2)
            (acc : Option (ℚ × List ℕ)),
            (∀ c ch, acc = some (c, ch) →
              ∃ hch : ch.length = inst.n - k,
              ∃ tags : List (GammaTag inst.maxGroupSize),
                ∃ htags : tags.length = inst.n - k,
                (∀ s : Fin (inst.n - k), IsValidGamma inst ⟨k + s.1, by omega⟩
                  (gammaVal β (tags[s.1]'(by omega)))) ∧
                (inst.r : ℚ) ≤ vertexLabel inst.r β
                    (LayeredVertex.state (n := inst.n) ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩
                      ⟨bIdx, hb_k⟩) +
                    ∑ s : Fin (inst.n - k), gammaVal β (tags[s.1]'(by omega)) ∧
                (∀ s : Fin (inst.n - k),
                  ∃ p : Fin (inst.m ⟨k + s.1, by omega⟩),
                    ch[s.1]'(by omega) = p.1 ∧
                    inst.C ⟨k + s.1, by omega⟩ p +
                      groupSubproblemCost inst ⟨k + s.1, by omega⟩ β p
                        (gammaVal β (tags[s.1]'(by omega))) =
                      groupArcCost inst ⟨k + s.1, by omega⟩ β
                        (gammaVal β (tags[s.1]'(by omega)))) ∧
                c = ∑ s : Fin (inst.n - k),
                  groupArcCost inst ⟨k + s.1, by omega⟩ β (gammaVal β (tags[s.1]'(by omega)))) →
            let res := (l.map fun t ↦ flatRelaxOneTag k inst.maxGroupSize a bIdx
              ((flatAllTables (toFlatRRRS inst) β).getD k []) st.2 t).foldl flatOptMin acc
            (∀ c ch, res = some (c, ch) →
              ∃ hch : ch.length = inst.n - k,
              ∃ tags : List (GammaTag inst.maxGroupSize),
                ∃ htags : tags.length = inst.n - k,
                (∀ s : Fin (inst.n - k), IsValidGamma inst ⟨k + s.1, by omega⟩
                  (gammaVal β (tags[s.1]'(by omega)))) ∧
                (inst.r : ℚ) ≤ vertexLabel inst.r β
                    (LayeredVertex.state (n := inst.n) ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩
                      ⟨bIdx, hb_k⟩) +
                    ∑ s : Fin (inst.n - k), gammaVal β (tags[s.1]'(by omega)) ∧
                (∀ s : Fin (inst.n - k),
                  ∃ p : Fin (inst.m ⟨k + s.1, by omega⟩),
                    ch[s.1]'(by omega) = p.1 ∧
                    inst.C ⟨k + s.1, by omega⟩ p +
                      groupSubproblemCost inst ⟨k + s.1, by omega⟩ β p
                        (gammaVal β (tags[s.1]'(by omega))) =
                      groupArcCost inst ⟨k + s.1, by omega⟩ β
                        (gammaVal β (tags[s.1]'(by omega)))) ∧
                c = ∑ s : Fin (inst.n - k),
                  groupArcCost inst ⟨k + s.1, by omega⟩ β (gammaVal β (tags[s.1]'(by omega)))) ∧
            (∀ c0 ch0, acc = some (c0, ch0) → ∃ q, res = some q ∧ q.1 ≤ c0) ∧
            (∀ t ∈ l, ∀ c0 ch0,
              flatRelaxOneTag k inst.maxGroupSize a bIdx
                ((flatAllTables (toFlatRRRS inst) β).getD k []) st.2 t = some (c0, ch0) →
              ∃ q, res = some q ∧ q.1 ≤ c0) := by
          intro l
          induction l with
          | nil =>
            intro _ acc hacc
            exact ⟨hacc, fun c0 ch0 h ↦ ⟨(c0, ch0), h, le_rfl⟩,
              fun _ h ↦ absurd h List.not_mem_nil⟩
          | cons t0 l ih =>
            intro hl acc hacc
            simp only [List.map_cons, List.foldl_cons]
            have hih := ih (fun t ht ↦ hl t (List.mem_cons_of_mem t0 ht)) _ (fun c ch h ↦ by
              rcases flatOptMin_eq_some_or h with h1 | h2
              · exact hacc c ch h1
              · exact hone_spec t0 (hl t0 List.mem_cons_self) c ch h2)
            refine ⟨hih.1, ?_, ?_⟩
            · intro c0 ch0 h0
              obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_left h0
              obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
              exact ⟨q, hq, hqle.trans hq1le⟩
            · intro t ht c0 ch0 h0
              rcases List.mem_cons.mp ht with rfl | htl
              · obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_right h0
                obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
                exact ⟨q, hq, hqle.trans hq1le⟩
              · exact hih.2.2 t htl c0 ch0 h0
        have hfs := hfold_spec (List.range (inst.maxGroupSize + 2))
          (fun _ ht ↦ List.mem_range.mp ht) none (fun _ _ h ↦ by cases h)
        refine ⟨hfs.1, fun tags hlen hval hsum ↦ ?_⟩
        cases tags with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons tag rest =>
          let codeOf : GammaTag inst.maxGroupSize → ℕ
            | .zero => 0
            | .beta => 1
            | .oneSub ℓ => ℓ.1 + 2
          set t : ℕ := codeOf tag
          have ht_lt' : t < inst.maxGroupSize + 2 := by
            cases tag with
            | zero => simp [t, codeOf]
            | beta => simp [t, codeOf]
            | oneSub ℓ => simp [t, codeOf]
          have htag_eq' : tagOfCode t ht_lt' = tag := by
            cases tag with
            | zero => simp [t, codeOf, tagOfCode]
            | beta => simp [t, codeOf, tagOfCode]
            | oneSub ℓ => simp [t, codeOf, tagOfCode]
          have hval_k : IsValidGamma inst ⟨k, hk⟩ (gammaVal β tag) := by
            simpa using hval ⟨0, by omega⟩
          obtain ⟨pk, hpk_eq, _⟩ := (flatGroupTable_spec inst ⟨k, hk⟩ hβ tag).1 hval_k
          have hpk_eq' : ((flatAllTables (toFlatRRRS inst) β).getD k []).getD t none =
              some (groupArcCost inst ⟨k, hk⟩ β (gammaVal β tag), pk.1) := by
            cases tag <;> exact hpk_eq
          obtain ⟨ha_inc, hb_sh⟩ := hcode_step t ht_lt'
          rw [htag_eq'] at ha_inc hb_sh
          have ha' : a + tagCodeAInc t < (k + 1) + 1 := by
            rw [ha_inc]; cases tag <;> simp <;> omega
          have hb' : bIdx + tagCodeBShift inst.maxGroupSize t <
              (k + 1) * inst.maxGroupSize + 1 := by
            rw [hb_sh]
            have hm1 := inst.maxGroupSize_pos
            cases tag with
            | zero => simp [Nat.add_mul]; omega
            | beta => simp [Nat.add_mul]; omega
            | oneSub ℓ => simp [Nat.add_mul]; have := ℓ.2; omega
          have hrest_val : ∀ s : Fin (inst.n - (k + 1)),
              IsValidGamma inst ⟨k + 1 + s.1, by omega⟩
                (gammaVal β (rest[s.1]'(by simp at hlen; omega))) := by
            intro s
            have hfin : (⟨k + 1 + s.1, by omega⟩ : Fin inst.n) = ⟨k + (s.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [hfin] using hval ⟨s.1 + 1, by omega⟩
          have hstep_lab := stepState_label (K := ℚ) inst.maxGroupSize_pos inst.r β
            (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk ⟨a, ha_k⟩ ⟨bIdx, hb_k⟩ tag
          have hst_eq := stepState_eq inst.maxGroupSize_pos (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk
            ⟨a, ha_k⟩ ⟨bIdx, hb_k⟩ tag (by simpa [ha_inc] using ha') (by simpa [hb_sh] using hb')
          rw [hst_eq] at hstep_lab
          have hlab_cast : vertexLabel inst.r β (LayeredVertex.state (n := inst.n)
              ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨a + tagCodeAInc t, ha'⟩
              ⟨bIdx + tagCodeBShift inst.maxGroupSize t, hb'⟩) =
              vertexLabel inst.r β (LayeredVertex.state (n := inst.n)
                ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩ ⟨bIdx, hb_k⟩) +
                gammaVal β tag := by
            simpa [ha_inc, hb_sh] using hstep_lab
          have hsum_split : ∑ s : Fin (inst.n - k),
              gammaVal β ((tag :: rest)[s.1]'(by omega)) =
              gammaVal β tag + ∑ s : Fin (inst.n - (k + 1)),
                gammaVal β (rest[s.1]'(by simp at hlen; omega)) := by
            have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
            let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
            rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
            refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ by simp [e])
          have hrest_sum : (inst.r : ℚ) ≤ vertexLabel inst.r β
              (LayeredVertex.state (n := inst.n) ⟨k + 1, Nat.lt_succ_of_le hk⟩
                ⟨a + tagCodeAInc t, ha'⟩ ⟨bIdx + tagCodeBShift inst.maxGroupSize t, hb'⟩) +
              ∑ s : Fin (inst.n - (k + 1)), gammaVal β (rest[s.1]'(by simp at hlen; omega)) := by
            rw [hlab_cast]; linarith
          obtain ⟨np, hnp_eq, hnp_le⟩ :=
            (hprev'.2 (a + tagCodeAInc t) ha' (bIdx + tagCodeBShift inst.maxGroupSize t) hb').2
              rest (by simp at hlen; omega) hrest_val hrest_sum
          have hone_eq : flatRelaxOneTag k inst.maxGroupSize a bIdx
              ((flatAllTables (toFlatRRRS inst) β).getD k []) st.2 t =
              some (groupArcCost inst ⟨k, hk⟩ β (gammaVal β tag) + np.1, pk.1 :: np.2) := by
            rw [flatRelaxOneTag_eq, hpk_eq', Option.elim_some, hnp_eq, Option.elim_some]
          obtain ⟨q, hq_eq, hq_le⟩ := hfs.2.2 t (List.mem_range.mpr ht_lt') _ _ hone_eq
          refine ⟨q, hq_eq, hq_le.trans ?_⟩
          have hcost_split : ∑ s : Fin (inst.n - k),
              groupArcCost inst ⟨k + s.1, by omega⟩ β
                (gammaVal β ((tag :: rest)[s.1]'(by omega))) =
              groupArcCost inst ⟨k, hk⟩ β (gammaVal β tag) +
                ∑ s : Fin (inst.n - (k + 1)),
                  groupArcCost inst ⟨k + 1 + s.1, by omega⟩ β
                    (gammaVal β (rest[s.1]'(by simp at hlen; omega))) := by
            have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
            let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
            rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
            refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ ?_)
            have hidx : (e.symm s.succ).1 = s.1 + 1 := by simp [e]
            simp only [hidx, List.getElem_cons_succ]
            congr 1
            exact Fin.ext (by dsimp; omega)
          linarith
  have hdp0 : IsOptimalFlatDPLayer inst β 0 (Nat.zero_le inst.n)
      ((flatDPStep par)^[inst.n] (0, flatDPBaseLayer (toFlatRRRS inst) β)).2 := by
    simpa [Nat.sub_self] using (hdp inst.n le_rfl).2
  have h0 := hdp0.2 0 (Nat.zero_lt_succ 0) 0 (by omega)
  have hres_eq : flatSolveForBeta (toFlatRRRS inst) β =
      (((flatDPStep par)^[inst.n] (0, flatDPBaseLayer (toFlatRRRS inst) β)).2.getD 0 none).map
        fun q ↦ (q.1 + β * inst.gamma, q.2) := by
    rw [flatSolveForBeta_eq _ hβ, hn, hm, toFlatRRRS_gamma]
  constructor
  · intro val ch hEq
    rw [hres_eq] at hEq
    cases hget : ((flatDPStep par)^[inst.n]
        (0, flatDPBaseLayer (toFlatRRRS inst) β)).2.getD 0 none with
    | none => rw [hget] at hEq; cases hEq
    | some q =>
      rw [hget] at hEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hget' : ((flatDPStep par)^[inst.n] (0, flatDPBaseLayer (toFlatRRRS inst) β)).2.getD
          (0 * (0 * inst.maxGroupSize + 1) + 0) none = some (q.1, q.2) := by
        simpa using hget
      obtain ⟨hch_len, tags, htags_len, hval_t, hsum_t, hch_spec, hcost_eq⟩ :=
        h0.1 q.1 q.2 hget'
      have hσ_ex : ∀ i : Fin inst.n, ∃ p : Fin (inst.m i),
          q.2[i.1]'(by omega) = p.1 ∧
          inst.C i p + groupSubproblemCost inst i β p
            (gammaVal β (tags[i.1]'(by omega))) =
          groupArcCost inst i β (gammaVal β (tags[i.1]'(by omega))) := by
        intro i
        obtain ⟨p, hp_idx, hp_cost⟩ := hch_spec ⟨i.1, by omega⟩
        have hfin : (⟨0 + i.1, by omega⟩ : Fin inst.n) = i := Fin.ext (by simp)
        have htrans : ∀ (q' : Fin inst.n) (hq' : (⟨0 + i.1, by omega⟩ : Fin inst.n) = q')
            (p0 : Fin (inst.m ⟨0 + i.1, by omega⟩)),
            q.2[i.1]'(by omega) = p0.1 →
            inst.C ⟨0 + i.1, by omega⟩ p0 +
              groupSubproblemCost inst ⟨0 + i.1, by omega⟩ β p0
                (gammaVal β (tags[i.1]'(by omega))) =
              groupArcCost inst ⟨0 + i.1, by omega⟩ β (gammaVal β (tags[i.1]'(by omega))) →
            ∃ p' : Fin (inst.m q'),
              q.2[i.1]'(by omega) = p'.1 ∧
              inst.C q' p' + groupSubproblemCost inst q' β p'
                (gammaVal β (tags[i.1]'(by omega))) =
              groupArcCost inst q' β (gammaVal β (tags[i.1]'(by omega))) := by
          intro q' hq' p0 h1 h2; subst hq'; exact ⟨p0, h1, h2⟩
        exact htrans i hfin p hp_idx hp_cost
      choose σ hσ_idx hσ_cost using hσ_ex
      refine ⟨σ, List.ext_getElem (by simp [hch_len]) fun k hk1 hk2 ↦ ?_, ?_⟩
      · have hk : k < inst.n := by omega
        have hc : (List.finRange inst.n)[k]'(by simp [hk]) = ⟨k, hk⟩ := Fin.ext (by simp)
        rw [List.getElem_map, hc]
        exact hσ_idx ⟨k, hk⟩
      · have hval_i : ∀ i : Fin inst.n,
            IsValidGamma inst i (gammaVal β (tags[i.1]'(by omega))) := by
          intro i
          have hfin : (⟨0 + i.1, by omega⟩ : Fin inst.n) = i := Fin.ext (by simp)
          simpa [hfin] using hval_t ⟨i.1, by omega⟩
        have hlocal : ∀ i : Fin inst.n, ∃ y_i α_i,
            SubproblemFeasible inst i β (σ i) (gammaVal β (tags[i.1]'(by omega))) y_i α_i ∧
            inst.C i (σ i) + subproblemObj inst i y_i α_i =
              groupArcCost inst i β (gammaVal β (tags[i.1]'(by omega))) := by
          intro i
          obtain ⟨⟨y_i, α_i, hf, ho⟩, _⟩ :=
            isSubproblemVal_iff.mp (groupSubproblemCost_isSubproblemVal hβ (σ i) (hval_i i))
          exact ⟨y_i, α_i, hf, by rw [← ho]; exact hσ_cost i⟩
        choose yLoc αLoc hfeasLoc hobjLoc using hlocal
        refine ⟨fun q' ↦ yLoc q'.1 q'.2, fun q' ↦ αLoc q'.1 q'.2, ?_, ?_⟩
        · rw [mipFeasible_iff]
          refine ⟨choiceToVec_mem_firstStageSet inst σ,
            fun i ↦ (subproblemFeasible_iff.mp (hfeasLoc i)).1, ?_,
            fun ⟨i, j⟩ ↦ ⟨(subproblemFeasible_iff.mp (hfeasLoc i)).2.2.1 j,
              by linarith [(subproblemFeasible_iff.mp (hfeasLoc i)).2.1 j]⟩,
            fun ⟨i, j⟩ ↦ (subproblemFeasible_iff.mp (hfeasLoc i)).2.2.2.1 j, hβ.1⟩
          rw [overlap_choiceToVec]
          have hlab0 : vertexLabel inst.r β (LayeredVertex.state (m := inst.maxGroupSize)
              ⟨0, Nat.zero_lt_succ inst.n⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, by omega⟩) = 0 := by
            rw [vertexLabel_state]; simp
          rw [hlab0, zero_add] at hsum_t
          let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
          rw [← Equiv.sum_comp e.symm] at hsum_t
          have hse : ∑ i : Fin inst.n, yLoc i (σ i) =
              ∑ i : Fin inst.n, gammaVal β (tags[(e.symm i).1]'(by omega)) :=
            Finset.sum_congr rfl fun i _ ↦ (subproblemFeasible_iff.mp (hfeasLoc i)).2.2.2.2
          rw [hse]; exact hsum_t
        · rw [mipObj_eq, hcost_eq]
          let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
          rw [← Equiv.sum_comp e.symm]
          have h1 : itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) =
              ∑ i : Fin inst.n, inst.C i (σ i) := by
            simp only [itemDot_eq_sum, Fintype.sum_sigma, firstStageCostVec_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single (σ i)]
            · simp [choiceToVec_apply]
            · intro j _ hne; simp [choiceToVec_apply, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : itemDot inst (nomCostVec inst) (fun q' ↦ yLoc q'.1 q'.2) +
              itemDot inst (devVec inst) (fun q' ↦ αLoc q'.1 q'.2) =
              ∑ i : Fin inst.n, subproblemObj inst i (yLoc i) (αLoc i) := by
            simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, devVec_apply,
              subproblemObj_eq, ← Finset.sum_add_distrib]
          have h3 : ∑ i : Fin inst.n, (inst.C i (σ i) + subproblemObj inst i (yLoc i) (αLoc i)) =
              ∑ i : Fin inst.n, groupArcCost inst ⟨0 + (e.symm i).1, by omega⟩ β
                (gammaVal β (tags[(e.symm i).1]'(by omega))) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hval : (e.symm i).1 = i.1 := by simp [e]
              have hfin : (⟨0 + (e.symm i).1, by omega⟩ : Fin inst.n) = i :=
                Fin.ext (by simp [hval])
              rw [hfin]
              simpa [hval] using hobjLoc i
          rw [Finset.sum_add_distrib] at h3
          linarith
  · intro p
    obtain ⟨tagsFn, hvalid, hsum, hpcost⟩ := valid_tags_of_path inst β p
    let tagsList : List (GammaTag inst.maxGroupSize) := (List.finRange inst.n).map tagsFn
    have htl : tagsList.length = inst.n - 0 := by simp [tagsList]
    have hval_l : ∀ t : Fin (inst.n - 0), IsValidGamma inst ⟨0 + t.1, by omega⟩
        (gammaVal β (tagsList[t.1]'(by omega))) := by
      intro t
      have hfin : (⟨0 + t.1, by omega⟩ : Fin inst.n) = ⟨t.1, by omega⟩ := Fin.ext (by simp)
      simp only [tagsList, List.getElem_map, List.getElem_finRange, hfin]
      exact hvalid ⟨t.1, by omega⟩
    have hsum_l : (inst.r : ℚ) ≤ vertexLabel inst.r β
        (LayeredVertex.state (m := inst.maxGroupSize) ⟨0, Nat.zero_lt_succ inst.n⟩
          ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, by omega⟩) +
        ∑ t : Fin (inst.n - 0), gammaVal β (tagsList[t.1]'(by omega)) := by
      have hlab0 : vertexLabel inst.r β (LayeredVertex.state (m := inst.maxGroupSize)
          ⟨0, Nat.zero_lt_succ inst.n⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, by omega⟩) = 0 := by
        rw [vertexLabel_state]; simp
      rw [hlab0, zero_add]
      let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
      rw [← Equiv.sum_comp e.symm]
      have hse : ∑ i : Fin inst.n, gammaVal β (tagsList[(e.symm i).1]'(by omega)) =
          ∑ i : Fin inst.n, gammaVal β (tagsFn i) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [tagsList, e]
      rw [hse]; exact hsum
    obtain ⟨q, hq_eq, hq_le⟩ := h0.2 tagsList htl hval_l hsum_l
    have hq_eq0 : ((flatDPStep par)^[inst.n] (0, flatDPBaseLayer (toFlatRRRS inst) β)).2.getD 0
        none = some q := by simpa using hq_eq
    have hcost_eq : ∑ t : Fin (inst.n - 0),
        groupArcCost inst ⟨0 + t.1, by omega⟩ β (gammaVal β (tagsList[t.1]'(by omega))) =
        pathCost inst β p := by
      rw [hpcost]
      let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [tagsList, e]
    refine ⟨(q.1 + β * inst.gamma, q.2), ?_, by linarith⟩
    rw [hres_eq, hq_eq0]; rfl

/-- Exact optimality of `solveRRRSFlat (toFlatRRRS inst)` for every rational `RRRSInstance ℚ`. -/
theorem solveRRRSFlat_optimal (inst : RRRSInstance ℚ) :
    ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
      (solveRRRSFlat (toFlatRRRS inst)).2 = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
      IsOptimalRRRS inst (choiceToVec inst σ) (solveRRRSFlat (toFlatRRRS inst)).1 := by
  obtain ⟨vStar, hvRRRS, hvMip⟩ := rrrs_eq_mip_min inst
  have hbetas_bd : ∀ β ∈ flatBetaCandidates (toFlatRRRS inst), 0 ≤ β ∧ β ≤ 1 := by
    intro β hβ
    have hmem := mem_flatBetaCandidates_iff (toFlatRRRS inst) β
    dsimp only at hmem
    rw [hmem] at hβ
    rcases hβ with rfl | ⟨k, _, rfl⟩ | ⟨_, _, _, _, _, h0, h1⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · have hk1 : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
      exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hk1⟩
    · exact ⟨h0, h1⟩
  have hsweep : ∀ (betas : List ℚ) (hbd : ∀ β ∈ betas, 0 ≤ β ∧ β ≤ 1)
      (acc : Option (ℚ × List ℕ)),
      (∀ val ch, acc = some (val, ch) →
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          ∃ y α β, MipFeasible inst (choiceToVec inst σ) y α β ∧
            mipObj inst (choiceToVec inst σ) y α β = val) →
      let res := (betas.map fun β ↦ flatSolveForBeta (toFlatRRRS inst) β).foldl flatOptMin acc
      (∀ val ch, res = some (val, ch) →
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          ∃ y α β, MipFeasible inst (choiceToVec inst σ) y α β ∧
            mipObj inst (choiceToVec inst σ) y α β = val) ∧
      (∀ val0 ch0, acc = some (val0, ch0) → ∃ q, res = some q ∧ q.1 ≤ val0) ∧
      (∀ β ∈ betas, ∀ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
          (layeredSink inst.n inst.maxGroupSize),
        ∃ q, res = some q ∧ q.1 ≤ pathCost inst β p + β * inst.gamma) := by
    intro betas
    induction betas with
    | nil =>
      intro _ acc hacc
      exact ⟨hacc, fun val0 ch0 h ↦ ⟨(val0, ch0), h, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons β rest ih =>
      intro hbd acc hacc
      simp only [List.map_cons, List.foldl_cons]
      have hβ := hbd β List.mem_cons_self
      have hsp := flatSolveForBeta_spec inst hβ
      have hacc' : ∀ val ch, flatOptMin acc (flatSolveForBeta (toFlatRRRS inst) β) =
          some (val, ch) →
          ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
            ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
            ∃ y α β', MipFeasible inst (choiceToVec inst σ) y α β' ∧
              mipObj inst (choiceToVec inst σ) y α β' = val := by
        intro val ch h
        rcases flatOptMin_eq_some_or h with h1 | h2
        · exact hacc val ch h1
        · obtain ⟨σ, hch, y, α, hf, ho⟩ := hsp.1 val ch h2
          exact ⟨σ, hch, y, α, β, hf, ho⟩
      have hih := ih (fun b hb ↦ hbd b (List.mem_cons_of_mem β hb)) _ hacc'
      refine ⟨hih.1, ?_, ?_⟩
      · intro val0 ch0 h0
        obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_left h0
        obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
        exact ⟨q, hq, hqle.trans hq1le⟩
      · intro b hb p
        rcases List.mem_cons.mp hb with rfl | hrest
        · obtain ⟨q0, hq0, hq0le⟩ := hsp.2 p
          obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_right hq0
          obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
          exact ⟨q, hq, hqle.trans (hq1le.trans hq0le)⟩
        · exact hih.2.2 b hrest p
  have hsw := hsweep (flatBetaCandidates (toFlatRRRS inst)) hbetas_bd none (fun _ _ h ↦ by cases h)
  obtain ⟨x0, y0, α0, β0, hfeas0, hobj0⟩ := hvMip.1
  obtain ⟨β_opt, hβ_mem, p_opt, hp_le⟩ :=
    (lsp_iff_exists_beta inst vStar).mp ⟨x0, y0, α0, β0, hfeas0, le_of_eq hobj0.symm⟩
  obtain ⟨q, hq_eq, hq_le⟩ :=
    hsw.2.2 β_opt (betaCandidates_subset_flatBetaCandidates inst hβ_mem) p_opt
  have hret : solveRRRSFlat (toFlatRRRS inst) = q := by
    rw [solveRRRSFlat_eq, hq_eq]; rfl
  obtain ⟨σ, hch, y, α, β, hfeas, hobj⟩ := hsw.1 q.1 q.2 hq_eq
  have hq_ge : vStar ≤ q.1 := hvMip.2 ⟨choiceToVec inst σ, y, α, β, hfeas, hobj.symm⟩
  have hq_val : q.1 = vStar := le_antisymm (hq_le.trans hp_le) hq_ge
  have hx_mem : choiceToVec inst σ ∈ firstStageSet inst := choiceToVec_mem_firstStageSet inst σ
  obtain ⟨adv, hadv, hLP, _, _⟩ := adversarial_eq_minimax_and_lp hx_mem
  have hadv_le : adv ≤ advRecourseObj inst (advPack y α β) :=
    hLP.2 ⟨advPack y α β, (mipFeasible_iff_advPolyhedron.mp hfeas).2, rfl⟩
  have htot_le : itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) + adv ≤ vStar := by
    have hm := mipObj_eq_add_advRecourseObj inst (choiceToVec inst σ) y α β
    linarith
  have htot_ge : vStar ≤ itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) + adv :=
    (isRRRSVal_iff.mp hvRRRS).2 ⟨choiceToVec inst σ, hx_mem, adv, hadv, rfl⟩
  refine ⟨σ, hret.symm ▸ hch, ?_⟩
  rw [hret, isOptimalRRRS_iff]
  refine ⟨hx_mem, adv, hadv, by linarith, hq_val ▸ hvRRRS⟩

/-- Flat binary-encodable solver for the element-inclusion neighborhood `N_k^I` (`r = n - k`). -/
def solveRRRSFlatInc (p : FlatRRRS × ℕ) : ℚ × List ℕ :=
  solveRRRSFlat ((p.1.1.1, p.1.1.1.length - p.2), p.1.2)

/-- Flat binary-encodable solver for the element-exclusion neighborhood `N_k^E` (`r = n - k`). -/
def solveRRRSFlatExc (p : FlatRRRS × ℕ) : ℚ × List ℕ :=
  solveRRRSFlat ((p.1.1.1, p.1.1.1.length - p.2), p.1.2)

/-- Flat binary-encodable solver for the symmetric-difference neighborhood `N_k^S`
(`r = n - ⌊k / 2⌋`). -/
def solveRRRSFlatSym (p : FlatRRRS × ℕ) : ℚ × List ℕ :=
  solveRRRSFlat ((p.1.1.1, p.1.1.1.length - p.2 / 2), p.1.2)

/-- **Theorem 1 (Turing-Machine Binary Complexity, `main.tex:447--450`)**: For all three recovery
neighborhoods (`inclusionNeighborhood`, `exclusionNeighborhood`, `symmDiffNeighborhood`), the
rational RR-RS problem with binary-encoded costs, deviations, budget, and neighborhood parameter
`k` is solvable in polynomial time on a deterministic multi-tape Turing machine
(`ComputableInPolyTime`), returning both an exact optimal first-stage selection and its exact
optimal value. Combined with `theorem_strongly_poly_rrrs` (`O(n^5 m^3)` arithmetic operations over
any ordered field `K`), this completes the strongly polynomial-time certification. -/
theorem theorem_strongly_poly_rrrs_turing :
    (ComputableInPolyTime solveRRRSFlatInc (encPair encFlatRRRS encNat) encFlatOut ∧
      ∀ (inst : RRRSInstance ℚ) (k : ℕ),
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          (solveRRRSFlatInc (toFlatRRRS inst, k)).2 =
            (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          IsOptimalRRRSWithNeighborhood inst (fun x ↦ inclusionNeighborhood inst x k)
            (choiceToVec inst σ) (solveRRRSFlatInc (toFlatRRRS inst, k)).1) ∧
    (ComputableInPolyTime solveRRRSFlatExc (encPair encFlatRRRS encNat) encFlatOut ∧
      ∀ (inst : RRRSInstance ℚ) (k : ℕ),
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          (solveRRRSFlatExc (toFlatRRRS inst, k)).2 =
            (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          IsOptimalRRRSWithNeighborhood inst (fun x ↦ exclusionNeighborhood inst x k)
            (choiceToVec inst σ) (solveRRRSFlatExc (toFlatRRRS inst, k)).1) ∧
    (ComputableInPolyTime solveRRRSFlatSym (encPair encFlatRRRS encNat) encFlatOut ∧
      ∀ (inst : RRRSInstance ℚ) (k : ℕ),
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          (solveRRRSFlatSym (toFlatRRRS inst, k)).2 =
            (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          IsOptimalRRRSWithNeighborhood inst (fun x ↦ symmDiffNeighborhood inst x k)
            (choiceToVec inst σ) (solveRRRSFlatSym (toFlatRRRS inst, k)).1) := by
  let encIn := encPair encFlatRRRS encNat
  have hx := ComputableInPolyTime.fst encFlatRRRS encNat
  have hk := ComputableInPolyTime.snd encFlatRRRS encNat
  have hgroups : ComputableInPolyTime (fun p : FlatRRRS × ℕ ↦ p.1.1.1) encIn
      (encList encFlatGroup) :=
    (ComputableInPolyTime.fst (encList encFlatGroup) encNat).comp
      ((ComputableInPolyTime.fst (encPair (encList encFlatGroup) encNat) encRat).comp hx)
  have hgamma : ComputableInPolyTime (fun p : FlatRRRS × ℕ ↦ p.1.2) encIn encRat :=
    (ComputableInPolyTime.snd (encPair (encList encFlatGroup) encNat) encRat).comp hx
  have hn_bin : ComputableInPolyTime (fun p : FlatRRRS × ℕ ↦ p.1.1.1.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encFlatGroup).comp hgroups)
  have hsub1 := ComputableInPolyTime.binary_sub' hn_bin hk
  have hsub2 := ComputableInPolyTime.binary_sub' hn_bin
    (ComputableInPolyTime.binary_div' hk (ComputableInPolyTime.const 2))
  have hpolyInc : ComputableInPolyTime solveRRRSFlatInc encIn encFlatOut :=
    solveRRRSFlat_computableInPolyTime.comp ((hgroups.prod hsub1).prod hgamma)
  have hpolySym : ComputableInPolyTime solveRRRSFlatSym encIn encFlatOut :=
    solveRRRSFlat_computableInPolyTime.comp ((hgroups.prod hsub2).prod hgamma)
  have hch_eq : ∀ (inst : RRRSInstance ℚ) (r' : ℕ) (hr' : r' ≤ inst.n)
      (σ : ∀ i : Fin inst.n, Fin (inst.m i)),
      choiceToVec { inst with r := r', hr := hr' } σ = choiceToVec inst σ := fun _ _ _ _ ↦ by
    funext ⟨i, j⟩; simp [choiceToVec_apply]
  refine ⟨⟨hpolyInc, fun inst k ↦ ?_⟩, ⟨hpolyInc, fun inst k ↦ ?_⟩, ⟨hpolySym, fun inst k ↦ ?_⟩⟩
  · let inst' : RRRSInstance ℚ := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
    have heq : solveRRRSFlatInc (toFlatRRRS inst, k) = solveRRRSFlat (toFlatRRRS inst') := by
      unfold solveRRRSFlatInc
      rw [toFlatRRRS_length, ← toFlatRRRS_with_r inst (inst.n - k) (Nat.sub_le inst.n k)]
    obtain ⟨σ, hch, hopt⟩ := solveRRRSFlat_optimal inst'
    rw [hch_eq inst (inst.n - k) (Nat.sub_le inst.n k) σ] at hopt
    refine ⟨σ, by rw [heq]; exact hch, ?_⟩
    rw [heq]
    exact isOptimalRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ inclusionNeighborhood_eq hx k) hopt
  · let inst' : RRRSInstance ℚ := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
    have heq : solveRRRSFlatExc (toFlatRRRS inst, k) = solveRRRSFlat (toFlatRRRS inst') := by
      unfold solveRRRSFlatExc
      rw [toFlatRRRS_length, ← toFlatRRRS_with_r inst (inst.n - k) (Nat.sub_le inst.n k)]
    obtain ⟨σ, hch, hopt⟩ := solveRRRSFlat_optimal inst'
    rw [hch_eq inst (inst.n - k) (Nat.sub_le inst.n k) σ] at hopt
    refine ⟨σ, by rw [heq]; exact hch, ?_⟩
    rw [heq]
    exact isOptimalRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ exclusionNeighborhood_eq hx k) hopt
  · let inst' : RRRSInstance ℚ :=
      { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n (k / 2) }
    have heq : solveRRRSFlatSym (toFlatRRRS inst, k) = solveRRRSFlat (toFlatRRRS inst') := by
      unfold solveRRRSFlatSym
      rw [toFlatRRRS_length, ← toFlatRRRS_with_r inst (inst.n - k / 2) (Nat.sub_le inst.n (k / 2))]
    obtain ⟨σ, hch, hopt⟩ := solveRRRSFlat_optimal inst'
    rw [hch_eq inst (inst.n - k / 2) (Nat.sub_le inst.n (k / 2)) σ] at hopt
    refine ⟨σ, by rw [heq]; exact hch, ?_⟩
    rw [heq]
    exact isOptimalRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n (k / 2))
      (fun x hx ↦ symmDiffNeighborhood_eq hx k) hopt

end OptimalityBridge

end Papers.arxiv_2608_15836
