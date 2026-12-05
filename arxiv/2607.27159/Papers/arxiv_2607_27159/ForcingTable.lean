module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.ForcingDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mask bijections, realizability algebra, and iterated palette-convolution tables

This module supplies the combinatorial and streaming-convolution layer between `ForcingDefs` and
`Forcing` (`Lemma lem:forcing`, `main.tex:230-254`):

* Polynomial-time subset embedding (`embedMask`) and projection (`projectMask`) between
  `V(G) \ A` (in the vertex order `complVerts`) and supersets of `A` in `V(G)`.
* Realizability algebra (`isRealizable_empty_iff`, `isRealizable_card`,
  `isRealizable_disjoint_union_iff`, `hasConstrainedProfileColoring_iff_realizable`).
* Iterated trimmed subset convolution (`paletteRealTable`) computing exact `R`-realizable
  families on `lexBounded G.n s` in time `O*((∑_{i ≤ s} C(G.n, i) + 1) * poly(|input|))`.

## Main definitions

* `Papers.arxiv_2607_27159.complVerts`, `Papers.arxiv_2607_27159.embedMask`,
  `Papers.arxiv_2607_27159.projectMask`: vertex-complement bijection.
* `Papers.arxiv_2607_27159.paletteRealTable`: exact `R`-realizable table on `lexBounded G.n s`.

## Main results

* `Papers.arxiv_2607_27159.hasConstrainedProfileColoring_iff_realizable`: exact reduction of
  constrained profile coloring to complementary realizable subsets on `V(G)` and `G[V \ A]`.
* `Papers.arxiv_2607_27159.paletteRealTable_correct`: semantic correctness.
* `Papers.arxiv_2607_27159.computableInO_paletteRealTable`: multi-tape TM complexity bound.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Mask embedding and projection between `V(G) \ A` and supersets of `A` in `V(G)` -/

/-- Ordered list of vertices outside the bitmask `A_mask` inside `Fin n`. -/
def complVerts (n : ℕ) (A_mask : List Bool) : List ℕ :=
  (List.range n).filter fun w => !A_mask.getD w false

/-- Embed a bitmask `bs` on `V \ A` into `V` as the union `A ∪ S`. -/
def embedMask (n : ℕ) (A_mask bs : List Bool) : List Bool :=
  (List.range n).map fun u =>
    A_mask.getD u false ||
      bs.getD (((List.range u).filter fun w => !A_mask.getD w false).length) false

/-- Project a bitmask `T` on `V` onto `V \ A` (in the vertex order `complVerts n A_mask`). -/
def projectMask (n : ℕ) (A_mask T : List Bool) : List Bool :=
  (complVerts n A_mask).map fun u => T.getD u false

/-- Length of `embedMask n A_mask bs` is `n`. -/
@[simp] theorem length_embedMask (n : ℕ) (A_mask bs : List Bool) :
    (embedMask n A_mask bs).length = n := by
  simp [embedMask]

/-- Length of `projectMask n A_mask T` is `(complVerts n A_mask).length`. -/
@[simp] theorem length_projectMask (n : ℕ) (A_mask T : List Bool) :
    (projectMask n A_mask T).length = (complVerts n A_mask).length := by
  simp [projectMask]

/-- Bit lookup in `embedMask n A_mask bs` at `u < n`. -/
theorem getD_embedMask {n : ℕ} {A_mask bs : List Bool} {u : ℕ} (hu : u < n) :
    (embedMask n A_mask bs).getD u false =
      (A_mask.getD u false ||
        bs.getD ((List.range u).filter fun w => !A_mask.getD w false).length false) := by
  rw [embedMask, List.getD_eq_getElem _ false (by simp [hu]), List.getElem_map, List.getElem_range]

/-- Bit lookup in `projectMask n A_mask T` at `j < (complVerts n A_mask).length`. -/
theorem getD_projectMask {n : ℕ} {A_mask T : List Bool} {j : ℕ}
    (hj : j < (complVerts n A_mask).length) :
    (projectMask n A_mask T).getD j false = T.getD (complVerts n A_mask)[j] false := by
  rw [projectMask, List.getD_eq_getElem _ false (by simp [hj]), List.getElem_map]

/-- Length of `complVerts n A_mask` equals `n - (setOfBits n A_mask).card`. -/
theorem length_complVerts (n : ℕ) (A_mask : List Bool) :
    (complVerts n A_mask).length = n - (setOfBits n A_mask).card := by
  have hsum : ((List.range n).filter fun w => !A_mask.getD w false).length +
      ((List.range n).filter fun w => A_mask.getD w false).length = n := by
    have hgen : ∀ l : List ℕ, (l.filter fun w => !A_mask.getD w false).length +
        (l.filter fun w => A_mask.getD w false).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.filter_cons, List.filter_cons, List.length_cons]
        cases h : A_mask.getD a false
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    simpa [List.length_range] using hgen (List.range n)
  have hbw : ((List.range n).filter fun w => A_mask.getD w false).length =
      (setOfBits n A_mask).card := by
    rw [← bitWeight_range_map_getD]
    have hgen : ∀ l : List ℕ,
        (l.filter fun w => A_mask.getD w false).length =
          bitWeight (l.map fun w => A_mask.getD w false) := by
      intro l; induction l with
      | nil => simp [bitWeight_nil]
      | cons a l ih =>
        rw [List.filter_cons, List.map_cons, bitWeight_cons]
        cases h : A_mask.getD a false
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
        · simp only [↓reduceIte, List.length_cons]; omega
    exact hgen (List.range n)
  dsimp only [complVerts]; omega

/-- Entry `complVerts n A_mask` at the rank of `u` (when `u < n` and `A_mask.getD u false = false`)
equals `u`. -/
theorem getElem_complVerts_rank {n : ℕ} {A_mask : List Bool} {u : ℕ} (hu : u < n)
    (huA : A_mask.getD u false = false) :
    let rk := ((List.range u).filter fun w => !A_mask.getD w false).length
    ∃ hlt : rk < (complVerts n A_mask).length, (complVerts n A_mask)[rk] = u := by
  have hsplit : List.range n = List.range u ++ u :: (List.range (n - u - 1)).map (· + (u + 1)) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    have hin : i < n := by rwa [List.length_range] at hi1
    rw [List.getElem_range]
    by_cases hiu : i < u
    · rw [List.getElem_append_left (by simp [hiu]), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range]
      rcases Nat.eq_or_lt_of_le (show u ≤ i by omega) with rfl | hlt
      · simp
      · obtain ⟨d, hd⟩ : ∃ d, i - u = d + 1 := ⟨i - u - 1, by omega⟩
        simp only [hd, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        omega
  have hfilt : complVerts n A_mask =
      ((List.range u).filter fun w => !A_mask.getD w false) ++
        u :: (((List.range (n - u - 1)).map (· + (u + 1))).filter
          fun w => !A_mask.getD w false) := by
    rw [complVerts, hsplit, List.filter_append, List.filter_cons, huA]; simp
  intro rk
  refine ⟨by rw [hfilt, List.length_append, List.length_cons]; omega, ?_⟩
  simp only [hfilt, rk, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

/-- `complVerts n A_mask` is strictly increasing, duplicate-free, and bounded by `n`. -/
theorem complVerts_spec (n : ℕ) (A_mask : List Bool) :
    (complVerts n A_mask).Nodup ∧
    ∀ u ∈ complVerts n A_mask, u < n ∧ A_mask.getD u false = false := by
  refine ⟨List.Nodup.filter _ List.nodup_range, fun u hu => ?_⟩
  have hm := List.mem_filter.mp hu
  exact ⟨List.mem_range.mp hm.1, by simpa using hm.2⟩

/-- For any index `j < (complVerts n A_mask).length`, the vertex `(complVerts n A_mask)[j]`
has rank `j` among vertices outside `A_mask`. -/
theorem rank_getElem_complVerts {n : ℕ} {A_mask : List Bool} {j : ℕ}
    (hj : j < (complVerts n A_mask).length) :
    ((List.range (complVerts n A_mask)[j]).filter fun w => !A_mask.getD w false).length = j := by
  obtain ⟨hnodup, hmem⟩ := complVerts_spec n A_mask
  obtain ⟨hu_lt, huA⟩ := hmem _ (List.getElem_mem hj)
  obtain ⟨hlt, heq⟩ := getElem_complVerts_rank hu_lt huA
  exact (List.Nodup.getElem_inj_iff hnodup).mp heq

/-- Left inverse: `projectMask n A_mask (embedMask n A_mask bs) = bs` when
`bs.length = (complVerts n A_mask).length`. -/
theorem projectMask_embedMask {n : ℕ} {A_mask bs : List Bool}
    (hbs : bs.length = (complVerts n A_mask).length) :
    projectMask n A_mask (embedMask n A_mask bs) = bs := by
  refine List.ext_getElem (by simp [hbs]) fun j hj1 hj2 => ?_
  have hjc : j < (complVerts n A_mask).length := hbs ▸ hj2
  rw [← List.getD_eq_getElem _ false hj1, getD_projectMask hjc]
  obtain ⟨_, hmem⟩ := complVerts_spec n A_mask
  obtain ⟨hu_lt, huA⟩ := hmem _ (List.getElem_mem hjc)
  rw [getD_embedMask hu_lt, huA, Bool.false_or, rank_getElem_complVerts hjc,
    List.getD_eq_getElem _ false hj2]

/-- Right inverse: `embedMask n A_mask (projectMask n A_mask T) = T` whenever `T.length = n`
and `A ⊆ T`. -/
theorem embedMask_projectMask {n : ℕ} {A_mask T : List Bool} (hT : T.length = n)
    (hAT : ∀ u < n, A_mask.getD u false = true → T.getD u false = true) :
    embedMask n A_mask (projectMask n A_mask T) = T := by
  refine List.ext_getElem (by simp [hT]) fun u hu1 hu2 => ?_
  have hun : u < n := hT ▸ hu2
  rw [← List.getD_eq_getElem _ false hu1, getD_embedMask hun]
  cases huA : A_mask.getD u false
  · rw [Bool.false_or]
    obtain ⟨hlt, heq⟩ := getElem_complVerts_rank hun huA
    rw [getD_projectMask hlt, heq, List.getD_eq_getElem _ false hu2]
  · rw [Bool.true_or, ← List.getD_eq_getElem _ false hu2]
    exact (hAT u hun huA).symm

/-- `complVerts` is polynomial-time computable. -/
theorem computableInPolyTime_complVerts :
    ComputableInPolyTime (fun p : ℕ × List Bool => complVerts p.1 p.2)
      (encPair encUnary encBits) (encList encUnary) :=
  filterWithInput (unary_range' (fst encUnary encBits))
    ((bool_not.comp (bitsGetDWithInput ((snd encUnary encBits).comp (fst _ _))
      (snd _ _) false)).of_enc_eq fun _ => rfl)

/-- `embedMask` is polynomial-time computable. -/
theorem computableInPolyTime_embedMask :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => embedMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  let encP := encPair (encPair encUnary encBits) encBits
  let encQ := encPair encP encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) encP encBits :=
    (snd _ _).comp (fst _ _)
  have hbs : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) encP encBits :=
    snd _ _
  have hAq := hA.comp (fst encP encUnary)
  have hbsq := hbs.comp (fst encP encUnary)
  have huq : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.2)
      encQ encUnary := snd _ _
  have hrk : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
        ((List.range q.2).filter fun w => !q.1.1.2.getD w false).length) encQ encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp
      (computableInPolyTime_complVerts.comp (huq.prod hAq))
  exact mapToBitsWithInput (unary_range' hn)
    ((bool_or' (bitsGetDWithInput hAq huq false)
      (bitsGetDWithInput hbsq hrk false)).of_enc_eq fun _ => rfl)

/-- `projectMask` is polynomial-time computable. -/
theorem computableInPolyTime_projectMask :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => projectMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  let encP := encPair (encPair encUnary encBits) encBits
  have hcv := computableInPolyTime_complVerts.comp (fst (encPair encUnary encBits) encBits)
  have hT : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) encP encBits :=
    snd _ _
  exact mapToBitsWithInput hcv (bitsGetDWithInput (hT.comp (fst encP encUnary)) (snd _ _) false)

/-! ### Realizability algebra and constrained profile-coloring reduction -/

/-- A subset `S` is `∅`-realizable iff `S = ∅`. -/
theorem isRealizable_empty_iff {V : Type*}
    (G : SimpleGraph V) {k n : ℕ} (p : Profile k n) (S : Finset V) :
    IsRealizable G p ∅ S ↔ S = ∅ := by
  rw [isRealizable_iff]
  constructor
  · rintro ⟨c, hcR, _, _⟩
    ext v; simp only [Finset.notMem_empty, iff_false]
    intro hv; exact Finset.notMem_empty _ (hcR ⟨v, hv⟩)
  · rintro rfl
    exact ⟨fun v => False.elim (Finset.notMem_empty _ v.2),
      fun v => False.elim (Finset.notMem_empty _ v.2),
      fun u => False.elim (Finset.notMem_empty _ u.2),
      fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩

/-- Every `R`-realizable subset `S` has cardinality `p.paletteCount R`. -/
theorem isRealizable_card {V : Type*}
    {G : SimpleGraph V} {k n : ℕ} {p : Profile k n} {R : Finset (Fin k)} {S : Finset V}
    (h : IsRealizable G p R S) : S.card = p.paletteCount R := by
  classical
  obtain ⟨c, hcR, _, hcnt⟩ := isRealizable_iff.mp h
  rw [Profile.paletteCount_eq]
  have hsum : ∑ i ∈ R, (Finset.univ.filter fun v : {v // v ∈ S} => c v = i).card =
      (Finset.univ : Finset {v // v ∈ S}).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨c v, hcR v, rfl⟩
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun v h1 h2 =>
        hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Fintype.card_coe, ← Finset.card_univ, ← hsum]
  exact Finset.sum_congr rfl fun i hi => hcnt i hi

/-- Disjoint-union decomposition of `IsRealizable` for disjoint palettes `R₁, R₂`. -/
theorem isRealizable_disjoint_union_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k n : ℕ} {p : Profile k n} {R₁ R₂ : Finset (Fin k)}
    (hdisj : Disjoint R₁ R₂) (S : Finset V) :
    IsRealizable G p (R₁ ∪ R₂) S ↔
      ∃ S₁ S₂, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
        IsRealizable G p R₁ S₁ ∧ IsRealizable G p R₂ S₂ := by
  constructor
  · intro h
    obtain ⟨c, hcR, hprop, hcnt⟩ := isRealizable_iff.mp h
    let S₁ : Finset V := S.filter fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ ∈ R₁
    let S₂ : Finset V := S.filter fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ ∈ R₂
    have hS1_sub : S₁ ⊆ S := Finset.filter_subset _ S
    have hS2_sub : S₂ ⊆ S := Finset.filter_subset _ S
    have hdj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, hv1, hr1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hv2, hr2⟩ := Finset.mem_filter.mp h2
      exact Finset.disjoint_left.mp hdisj hr1 hr2
    have hunion : S₁ ∪ S₂ = S := by
      ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases Finset.mem_union.mp (hcR ⟨v, hv⟩) with h1 | h2
        · exact Or.inl ⟨hv, hv, h1⟩
        · exact Or.inr ⟨hv, hv, h2⟩
    refine ⟨S₁, S₂, hdj, hunion, ?_, ?_⟩
    · rw [isRealizable_iff]
      refine ⟨fun v => c ⟨v.1, hS1_sub v.2⟩,
        fun v => by obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp v.2; exact hr1,
        fun u v hadj => hprop ⟨u.1, hS1_sub u.2⟩ ⟨v.1, hS1_sub v.2⟩ hadj,
        fun i hi => ?_⟩
      have hbi : (Finset.univ.filter fun v : {v // v ∈ S₁} => c ⟨v.1, hS1_sub v.2⟩ = i).card =
          (Finset.univ.filter fun v : {v // v ∈ S} => c v = i).card := by
        refine Finset.card_bij (fun v _ => ⟨v.1, hS1_sub v.2⟩) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : {v // v ∈ S} => x.1) h)
        · intro v hv
          have hvi : c v = i := (Finset.mem_filter.mp hv).2
          have hv1 : v.1 ∈ S₁ := Finset.mem_filter.mpr ⟨v.2, v.2, hvi ▸ hi⟩
          exact ⟨⟨v.1, hv1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩
      rw [hbi, hcnt i (Finset.mem_union_left _ hi)]
    · rw [isRealizable_iff]
      refine ⟨fun v => c ⟨v.1, hS2_sub v.2⟩,
        fun v => by obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp v.2; exact hr2,
        fun u v hadj => hprop ⟨u.1, hS2_sub u.2⟩ ⟨v.1, hS2_sub v.2⟩ hadj,
        fun i hi => ?_⟩
      have hbi : (Finset.univ.filter fun v : {v // v ∈ S₂} => c ⟨v.1, hS2_sub v.2⟩ = i).card =
          (Finset.univ.filter fun v : {v // v ∈ S} => c v = i).card := by
        refine Finset.card_bij (fun v _ => ⟨v.1, hS2_sub v.2⟩) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : {v // v ∈ S} => x.1) h)
        · intro v hv
          have hvi : c v = i := (Finset.mem_filter.mp hv).2
          have hv2 : v.1 ∈ S₂ := Finset.mem_filter.mpr ⟨v.2, v.2, hvi ▸ hi⟩
          exact ⟨⟨v.1, hv2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩
      rw [hbi, hcnt i (Finset.mem_union_right _ hi)]
  · rintro ⟨S₁, S₂, hdj, rfl, h1, h2⟩
    obtain ⟨c₁, hc₁R, hprop₁, hcnt₁⟩ := isRealizable_iff.mp h1
    obtain ⟨c₂, hc₂R, hprop₂, hcnt₂⟩ := isRealizable_iff.mp h2
    rw [isRealizable_iff]
    let c : {v // v ∈ S₁ ∪ S₂} → Fin k := fun v =>
      if h : v.1 ∈ S₁ then c₁ ⟨v.1, h⟩
      else c₂ ⟨v.1, (Finset.mem_union.mp v.2).resolve_left h⟩
    refine ⟨c, fun v => ?_, fun u v hadj => ?_, fun i hi => ?_⟩
    · dsimp only [c]; split_ifs with h
      · exact Finset.mem_union_left _ (hc₁R _)
      · exact Finset.mem_union_right _ (hc₂R _)
    · dsimp only [c]; split_ifs with hu hv hv
      · exact hprop₁ _ _ hadj
      · exact fun heq => Finset.disjoint_left.mp hdisj (hc₁R _) (heq ▸ hc₂R _)
      · exact fun heq => Finset.disjoint_left.mp hdisj (heq.symm ▸ hc₁R _) (hc₂R _)
      · exact hprop₂ _ _ hadj
    · rcases Finset.mem_union.mp hi with hi1 | hi2
      · have hbi : (Finset.univ.filter fun v : {v // v ∈ S₁ ∪ S₂} => c v = i).card =
            (Finset.univ.filter fun v : {v // v ∈ S₁} => c₁ v = i).card := by
          refine Finset.card_bij (fun v hv => ⟨v.1, ?_⟩) ?_ ?_ ?_
          · by_contra hns1
            have hci : c v = i := (Finset.mem_filter.mp hv).2
            simp only [c, hns1, ↓reduceDIte] at hci
            exact Finset.disjoint_left.mp hdisj hi1 (hci ▸ hc₂R _)
          · intro v hv
            have hci : c v = i := (Finset.mem_filter.mp hv).2
            by_cases hvs : v.1 ∈ S₁
            · simp only [c, hvs, ↓reduceDIte] at hci
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
            · simp only [c, hvs, ↓reduceDIte] at hci
              exact False.elim (Finset.disjoint_left.mp hdisj hi1 (hci ▸ hc₂R _))
          · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : {v // v ∈ S₁} => x.1) h)
          · intro v hv
            have hci : c₁ v = i := (Finset.mem_filter.mp hv).2
            exact ⟨⟨v.1, Finset.mem_union_left _ v.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, v.2, hci]⟩, rfl⟩
        rw [hbi, hcnt₁ i hi1]
      · have hbi : (Finset.univ.filter fun v : {v // v ∈ S₁ ∪ S₂} => c v = i).card =
            (Finset.univ.filter fun v : {v // v ∈ S₂} => c₂ v = i).card := by
          refine Finset.card_bij (fun v hv => ⟨v.1, ?_⟩) ?_ ?_ ?_
          · have hci : c v = i := (Finset.mem_filter.mp hv).2
            by_cases hvs : v.1 ∈ S₁
            · simp only [c, hvs, ↓reduceDIte] at hci
              exact False.elim (Finset.disjoint_left.mp hdisj (hci ▸ hc₁R _) hi2)
            · exact (Finset.mem_union.mp v.2).resolve_left hvs
          · intro v hv
            have hci : c v = i := (Finset.mem_filter.mp hv).2
            by_cases hvs : v.1 ∈ S₁
            · simp only [c, hvs, ↓reduceDIte] at hci
              exact False.elim (Finset.disjoint_left.mp hdisj (hci ▸ hc₁R _) hi2)
            · simp only [c, hvs, ↓reduceDIte] at hci
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
          · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : {v // v ∈ S₂} => x.1) h)
          · intro v hv
            have hci : c₂ v = i := (Finset.mem_filter.mp hv).2
            have hns1 : v.1 ∉ S₁ := Finset.disjoint_right.mp hdj v.2
            exact ⟨⟨v.1, Finset.mem_union_right _ v.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, hns1, hci]⟩, rfl⟩
        rw [hbi, hcnt₂ i hi2]

/-- Exact characterization of `HasConstrainedProfileColoring G p A R` as existence of a
complement-mask `bs` on `V \ A` whose embedded superset `A ∪ S` is `R`-realizable in `G` and whose
complement `bs.map (!·)` is `Rᶜ`-realizable in the induced graph `G[V \ A]`. -/
theorem hasConstrainedProfileColoring_iff_realizable {k : ℕ} (G : AdjGraph) (p : Profile k G.n)
    (A : Finset (Fin G.n)) (R : Finset (Fin k)) :
    let A_mask := bitsOfFinset A
    let verts := complVerts G.n A_mask
    let H := induceAdjGraph G verts
    HasConstrainedProfileColoring G.toSimpleGraph p A R ↔
      ∃ bs : List Bool, bs.length = verts.length ∧
        IsRealizable G.toSimpleGraph p R (setOfBits G.n (embedMask G.n A_mask bs)) ∧
        IsRealizable H.toSimpleGraph p Rᶜ (setOfBits H.n (bs.map (!·))) := by
  intro A_mask verts H
  have hcv := complVerts_spec G.n A_mask
  have hHn : H.n = verts.length := induceAdjGraph_n G verts
  -- Bridge `IsRealizable H p Rᶜ T_H` to `IsRealizable G p Rᶜ S₂` via `verts`
  have hH_adj : ∀ (j₁ j₂ : Fin H.n),
      H.toSimpleGraph.Adj j₁ j₂ ↔
        G.toSimpleGraph.Adj
          ⟨verts[j₁.val]'(hHn ▸ j₁.isLt),
            (hcv.2 _ (List.getElem_mem (hHn ▸ j₁.isLt))).1⟩
          ⟨verts[j₂.val]'(hHn ▸ j₂.isLt),
            (hcv.2 _ (List.getElem_mem (hHn ▸ j₂.isLt))).1⟩ := by
    intro j₁ j₂
    have h1 := induceAdjGraph_adj_iff G verts j₁ j₂
    have hlt1 : j₁.val < verts.length := hHn ▸ j₁.isLt
    have hlt2 : j₂.val < verts.length := hHn ▸ j₂.isLt
    have hv1 : verts[j₁.val]'hlt1 < G.n := (hcv.2 _ (List.getElem_mem hlt1)).1
    have hv2 : verts[j₂.val]'hlt2 < G.n := (hcv.2 _ (List.getElem_mem hlt2)).1
    rw [h1, List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2,
      adjBit_eq_true_iff]
    constructor
    · rintro ⟨_, _, hadj⟩; exact hadj
    · intro hadj; exact ⟨hv1, hv2, hadj⟩
  have hreal_H : ∀ (bs : List Bool), bs.length = verts.length →
      (IsRealizable H.toSimpleGraph p Rᶜ (setOfBits H.n (bs.map (!·))) ↔
        IsRealizable G.toSimpleGraph p Rᶜ (setOfBits G.n (embedMask G.n A_mask bs))ᶜ) := by
    intro bs hbs
    set S₁ := setOfBits G.n (embedMask G.n A_mask bs)
    set T_H := setOfBits H.n (bs.map (!·))
    have hbij_to : ∀ j : Fin H.n, j ∈ T_H →
        (⟨verts[j.val]'(hHn ▸ j.isLt),
          (hcv.2 _ (List.getElem_mem (hHn ▸ j.isLt))).1⟩ : Fin G.n) ∈ S₁ᶜ := by
      intro j hj
      have hjv : j.val < verts.length := hHn ▸ j.isLt
      rw [Finset.mem_compl, mem_setOfBits_iff]
      have hjb : (bs.map (!·)).getD j.val false = true := mem_setOfBits_iff.mp hj
      rw [List.getD_eq_getElem _ false (by simp [hbs, hjv]), List.getElem_map] at hjb
      have hbf : bs[j.val]'(hbs.symm ▸ hjv) = false := by
        cases h : bs[j.val]'(hbs.symm ▸ hjv) <;> simp_all
      obtain ⟨hu_lt, huA⟩ := hcv.2 _ (List.getElem_mem hjv)
      rw [getD_embedMask hu_lt, huA, Bool.false_or, rank_getElem_complVerts hjv,
        List.getD_eq_getElem _ false (hbs.symm ▸ hjv), hbf]
      decide
    have hbij_of : ∀ u : Fin G.n, u ∈ S₁ᶜ →
        let rk := ((List.range u.val).filter fun w => !A_mask.getD w false).length
        ∃ hlt : rk < H.n, verts[rk]'(hHn ▸ hlt) = u.val ∧ (⟨rk, hlt⟩ : Fin H.n) ∈ T_H := by
      intro u hu
      rw [Finset.mem_compl, mem_setOfBits_iff, getD_embedMask u.isLt] at hu
      have huA : A_mask.getD u.val false = false := by
        cases h : A_mask.getD u.val false
        · rfl
        · rw [h, Bool.true_or] at hu; exact absurd rfl hu
      rw [huA, Bool.false_or] at hu
      obtain ⟨hlt, heq⟩ := getElem_complVerts_rank u.isLt huA
      refine ⟨hHn.symm ▸ hlt, heq, ?_⟩
      rw [mem_setOfBits_iff, List.getD_eq_getElem _ false (by rw [List.length_map, hbs]; exact hlt),
        List.getElem_map]
      rw [List.getD_eq_getElem _ false (hbs.symm ▸ hlt)] at hu
      cases h : bs[((List.range u.val).filter fun w => !A_mask.getD w false).length]'(
          hbs.symm ▸ hlt)
      · rfl
      · exact absurd h hu
    rw [isRealizable_iff, isRealizable_iff]
    constructor
    · rintro ⟨cH, hcHR, hpropH, hcntH⟩
      refine ⟨fun u => cH ⟨⟨_, (hbij_of u.1 u.2).choose⟩, (hbij_of u.1 u.2).choose_spec.2⟩,
        fun u => hcHR _, fun u v hadj => ?_, fun i hi => ?_⟩
      · have hu_eq := (hbij_of u.1 u.2).choose_spec.1
        have hv_eq := (hbij_of v.1 v.2).choose_spec.1
        apply hpropH
        have hadj' := (hH_adj ⟨_, (hbij_of u.1 u.2).choose⟩ ⟨_, (hbij_of v.1 v.2).choose⟩).mpr
        apply hadj'
        convert hadj using 1 <;> exact Fin.ext (by assumption)
      · have hbi : (Finset.univ.filter fun u : {u // u ∈ S₁ᶜ} =>
            cH ⟨⟨_, (hbij_of u.1 u.2).choose⟩, (hbij_of u.1 u.2).choose_spec.2⟩ = i).card =
            (Finset.univ.filter fun j : {j // j ∈ T_H} => cH j = i).card := by
          refine Finset.card_bij
            (fun u _ => ⟨⟨_, (hbij_of u.1 u.2).choose⟩, (hbij_of u.1 u.2).choose_spec.2⟩)
            ?_ ?_ ?_
          · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          · intro u₁ _ u₂ _ heq
            have h1 := (hbij_of u₁.1 u₁.2).choose_spec.1
            have h2 := (hbij_of u₂.1 u₂.2).choose_spec.1
            have hrk : ((List.range u₁.1.val).filter fun w => !A_mask.getD w false).length =
                ((List.range u₂.1.val).filter fun w => !A_mask.getD w false).length :=
              congrArg (fun x : {j : Fin H.n // j ∈ T_H} => x.1.val) heq
            exact Subtype.ext (Fin.ext (h1.symm.trans (by simp only [hrk]; exact h2)))
          · intro j hj
            have hv_in := hbij_to j.1 j.2
            have hjv : j.1.val < verts.length := hHn ▸ j.1.isLt
            refine ⟨⟨⟨verts[j.1.val]'hjv, (hcv.2 _ (List.getElem_mem hjv)).1⟩, hv_in⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hrk := rank_getElem_complVerts hjv
              have hjeq : (⟨⟨_, (hbij_of _ hv_in).choose⟩,
                  (hbij_of _ hv_in).choose_spec.2⟩ : {j // j ∈ T_H}) = j :=
                Subtype.ext (Fin.ext hrk)
              rw [hjeq]; exact (Finset.mem_filter.mp hj).2
            · exact Subtype.ext (Fin.ext (rank_getElem_complVerts hjv))
        rw [hbi, hcntH i hi]
    · rintro ⟨cG, hcGR, hpropG, hcntG⟩
      refine ⟨fun j => cG ⟨⟨verts[j.1.val]'(hHn ▸ j.1.isLt),
          (hcv.2 _ (List.getElem_mem (hHn ▸ j.1.isLt))).1⟩, hbij_to j.1 j.2⟩,
        fun j => hcGR _,
        fun j₁ j₂ hadj => hpropG _ _ ((hH_adj j₁.1 j₂.1).mp hadj),
        fun i hi => ?_⟩
      have hbi : (Finset.univ.filter fun j : {j // j ∈ T_H} =>
          cG ⟨⟨verts[j.1.val]'(hHn ▸ j.1.isLt),
            (hcv.2 _ (List.getElem_mem (hHn ▸ j.1.isLt))).1⟩,
            hbij_to j.1 j.2⟩ = i).card =
          (Finset.univ.filter fun u : {u // u ∈ S₁ᶜ} => cG u = i).card := by
        refine Finset.card_bij
          (fun j _ => ⟨⟨verts[j.1.val]'(hHn ▸ j.1.isLt),
            (hcv.2 _ (List.getElem_mem (hHn ▸ j.1.isLt))).1⟩,
            hbij_to j.1 j.2⟩)
          ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ heq
          have hval : verts[j₁.1.val]'(hHn ▸ j₁.1.isLt) = verts[j₂.1.val]'(hHn ▸ j₂.1.isLt) :=
            congrArg (fun x : {u // u ∈ S₁ᶜ} => x.1.val) heq
          exact Subtype.ext (Fin.ext ((List.Nodup.getElem_inj_iff hcv.1).mp hval))
        · intro u hu
          obtain ⟨hlt, heq, hmem⟩ := hbij_of u.1 u.2
          refine ⟨⟨⟨_, hlt⟩, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hueq : (⟨⟨verts[_]'(hHn ▸ hlt), _⟩, hbij_to ⟨_, hlt⟩ hmem⟩ : {u // u ∈ S₁ᶜ}) = u :=
              Subtype.ext (Fin.ext heq)
            rw [hueq]; exact (Finset.mem_filter.mp hu).2
          · exact Subtype.ext (Fin.ext heq)
      rw [hbi, hcntG i hi]
  -- Now prove main equivalence via `isRealizable_disjoint_union_iff` on `R ∪ Rᶜ = univ`
  rw [hasConstrainedProfileColoring_iff]
  constructor
  · intro ⟨c, hprof, hA⟩
    rw [coloringHasProfile_iff] at hprof
    let S₁ : Finset (Fin G.n) := Finset.univ.filter fun u => c u ∈ R
    have hAS1 : A ⊆ S₁ := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA u hu⟩
    let bs := projectMask G.n A_mask (bitsOfFinset S₁)
    have hbs_len : bs.length = verts.length := length_projectMask _ _ _
    have hAT : ∀ u < G.n, A_mask.getD u false = true →
        (bitsOfFinset S₁).getD u false = true := by
      intro u hu huA
      have hu_in : (⟨u, hu⟩ : Fin G.n) ∈ A := by
        rw [← setOfBits_bitsOfFinset A, mem_setOfBits_iff]; exact huA
      rw [← mem_setOfBits_iff (n := G.n) (i := ⟨u, hu⟩), setOfBits_bitsOfFinset]
      exact hAS1 hu_in
    have hemb : embedMask G.n A_mask bs = bitsOfFinset S₁ :=
      embedMask_projectMask (length_bitsOfFinset S₁) hAT
    have hset : setOfBits G.n (embedMask G.n A_mask bs) = S₁ := by
      rw [hemb, setOfBits_bitsOfFinset]
    have hreal_univ : IsRealizable G.toSimpleGraph p (R ∪ Rᶜ) Finset.univ := by
      rw [Finset.union_compl, isRealizable_iff]
      refine ⟨fun v => c v.1, fun _ => Finset.mem_univ _, fun u v hadj => c.valid hadj,
        fun i _ => ?_⟩
      have hbi : (Finset.univ.filter fun v :
          {v : Fin G.n // v ∈ (Finset.univ : Finset (Fin G.n))} => c v.1 = i).card =
          (Finset.univ.filter fun v : Fin G.n => c v = i).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv
          exact ⟨⟨v, Finset.mem_univ _⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
      rw [hbi, hprof i]
    have hR1 : IsRealizable G.toSimpleGraph p R S₁ := by
      rw [isRealizable_iff]
      refine ⟨fun v => c v.1, fun v => (Finset.mem_filter.mp v.2).2,
        fun u v hadj => c.valid hadj, fun i hi => ?_⟩
      have hbi : (Finset.univ.filter fun v : {v // v ∈ S₁} => c v.1 = i).card =
          (Finset.univ.filter fun v : Fin G.n => c v = i).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv
          have hvi : c v = i := (Finset.mem_filter.mp hv).2
          exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi ▸ hi⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩
      rw [hbi, hprof i]
    have hR2 : IsRealizable G.toSimpleGraph p Rᶜ S₁ᶜ := by
      rw [isRealizable_iff]
      refine ⟨fun v => c v.1,
        fun v => by
          have hv := Finset.mem_compl.mp v.2
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_compl.mpr hv,
        fun u v hadj => c.valid hadj, fun i hi => ?_⟩
      have hbi : (Finset.univ.filter fun v : {v // v ∈ S₁ᶜ} => c v.1 = i).card =
          (Finset.univ.filter fun v : Fin G.n => c v = i).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv
          have hvi : c v = i := (Finset.mem_filter.mp hv).2
          have hv_in : v ∈ S₁ᶜ := by
            rw [Finset.mem_compl]; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hvi ▸ Finset.mem_compl.mp hi
          exact ⟨⟨v, hv_in⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩
      rw [hbi, hprof i]
    exact ⟨bs, hbs_len, hset ▸ hR1, (hreal_H bs hbs_len).mpr (hset ▸ hR2)⟩
  · rintro ⟨bs, hbs_len, hR1, hR2_H⟩
    have hR2 := (hreal_H bs hbs_len).mp hR2_H
    set S₁ := setOfBits G.n (embedMask G.n A_mask bs)
    have hAS1 : A ⊆ S₁ := by
      intro u hu
      rw [mem_setOfBits_iff, getD_embedMask u.isLt]
      have huA : A_mask.getD u.val false = true :=
        mem_setOfBits_iff.mp (by simpa [A_mask, setOfBits_bitsOfFinset] using hu)
      rw [huA, Bool.true_or]
    obtain ⟨c₁, hc₁R, hprop₁, hcnt₁⟩ := isRealizable_iff.mp hR1
    obtain ⟨c₂, hc₂R, hprop₂, hcnt₂⟩ := isRealizable_iff.mp hR2
    let colFun : Fin G.n → Fin k := fun u =>
      if h : u ∈ S₁ then c₁ ⟨u, h⟩ else c₂ ⟨u, Finset.mem_compl.mpr h⟩
    have hvalid : ∀ {u v : Fin G.n}, G.toSimpleGraph.Adj u v → colFun u ≠ colFun v := by
      intro u v hadj
      dsimp only [colFun]; split_ifs with hu hv hv
      · exact hprop₁ _ _ hadj
      · exact fun heq => Finset.disjoint_left.mp disjoint_compl_right (hc₁R _) (heq ▸ hc₂R _)
      · exact fun heq => Finset.disjoint_left.mp disjoint_compl_right (heq.symm ▸ hc₁R _) (hc₂R _)
      · exact hprop₂ _ _ hadj
    refine ⟨SimpleGraph.Coloring.mk colFun (fun h => hvalid h),
      coloringHasProfile_iff.mpr fun i => ?_, fun u hu => ?_⟩
    · by_cases hi : i ∈ R
      · have hbi : (Finset.univ.filter fun u : Fin G.n => colFun u = i).card =
            (Finset.univ.filter fun v : {v // v ∈ S₁} => c₁ v = i).card := by
          refine Finset.card_bij (fun u hu => ⟨u, ?_⟩) ?_ ?_ ?_
          · by_contra hns1
            have hci : colFun u = i := (Finset.mem_filter.mp hu).2
            simp only [colFun, hns1, ↓reduceDIte] at hci
            exact Finset.disjoint_left.mp disjoint_compl_right hi (hci ▸ hc₂R _)
          · intro u hu
            have hci : colFun u = i := (Finset.mem_filter.mp hu).2
            by_cases hvs : u ∈ S₁
            · simp only [colFun, hvs, ↓reduceDIte] at hci
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
            · simp only [colFun, hvs, ↓reduceDIte] at hci
              exact False.elim (Finset.disjoint_left.mp disjoint_compl_right hi (hci ▸ hc₂R _))
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro v hv
            have hci : c₁ v = i := (Finset.mem_filter.mp hv).2
            exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colFun, v.2, hci]⟩, rfl⟩
        exact hbi.trans (hcnt₁ i hi)
      · have hic : i ∈ Rᶜ := Finset.mem_compl.mpr hi
        have hbi : (Finset.univ.filter fun u : Fin G.n => colFun u = i).card =
            (Finset.univ.filter fun v : {v // v ∈ S₁ᶜ} => c₂ v = i).card := by
          refine Finset.card_bij (fun u hu => ⟨u, ?_⟩) ?_ ?_ ?_
          · have hci : colFun u = i := (Finset.mem_filter.mp hu).2
            by_cases hvs : u ∈ S₁
            · simp only [colFun, hvs, ↓reduceDIte] at hci
              exact False.elim (hi (hci ▸ hc₁R _))
            · exact Finset.mem_compl.mpr hvs
          · intro u hu
            have hci : colFun u = i := (Finset.mem_filter.mp hu).2
            by_cases hvs : u ∈ S₁
            · simp only [colFun, hvs, ↓reduceDIte] at hci
              exact False.elim (hi (hci ▸ hc₁R _))
            · simp only [colFun, hvs, ↓reduceDIte] at hci
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro v hv
            have hci : c₂ v = i := (Finset.mem_filter.mp hv).2
            have hns1 : v.1 ∉ S₁ := Finset.mem_compl.mp v.2
            exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colFun, hns1, hci]⟩,
              rfl⟩
        exact hbi.trans (hcnt₂ i hic)
    · have hu1 := hAS1 hu
      change colFun u ∈ R
      simp only [colFun, hu1, ↓reduceDIte]
      exact hc₁R _

/-- Exact equivalence between `isIndepMask` (plus cardinality) and `IsRealizable` for a 1-color
palette `{i}`. -/
theorem isIndepMask_isRealizable_iff {k n : ℕ} (G : AdjGraph) (p : Profile k n) (i : Fin k)
    (S : List Bool) :
    (decide (bitWeight ((List.range G.n).map fun u => S.getD u false) = p.counts i) &&
      isIndepMask G S) = true ↔
      IsRealizable G.toSimpleGraph p {i} (setOfBits G.n S) := by
  rw [Bool.and_eq_true, decide_eq_true_eq, bitWeight_range_map_getD, isIndepMask_eq_true_iff,
    isRealizable_iff]
  constructor
  · rintro ⟨hcard, hind⟩
    refine ⟨fun _ => i, fun _ => Finset.mem_singleton_self i,
      fun u v hadj => absurd hadj (hind u.1 v.1 u.2 v.2), fun j hj => ?_⟩
    rw [Finset.mem_singleton.mp hj]
    simpa [Finset.card_univ, Fintype.card_coe] using hcard
  · rintro ⟨c, hcR, hprop, hcnt⟩
    have hci : ∀ v : {v : Fin G.n // v ∈ setOfBits G.n S}, c v = i :=
      fun v => Finset.mem_singleton.mp (hcR v)
    refine ⟨?_, fun u v hu hv hadj => ?_⟩
    · have hi := hcnt i (Finset.mem_singleton_self i)
      have hflt : (Finset.univ.filter fun v : {v : Fin G.n // v ∈ setOfBits G.n S} =>
          c v = i) = Finset.univ := Finset.filter_eq_self.mpr fun v _ => hci v
      rw [hflt, Finset.card_univ, Fintype.card_coe] at hi
      exact hi
    · exact hprop ⟨u, hu⟩ ⟨v, hv⟩ hadj ((hci ⟨u, hu⟩).trans (hci ⟨v, hv⟩).symm)

/-! ### Iterated trimmed subset-convolution table `paletteRealTable` -/

/-- Sum of `counts[i]` over active colors `i < r` in `R_bits`. -/
def paletteCountBits (r : ℕ) (counts : List ℕ) (R_bits : List Bool) : ℕ :=
  (((List.range r).filter fun i => R_bits.getD i false).map fun i => counts.getD i 0).sum

/-- Iterated trimmed subset convolution over colors `0, ..., r - 1` on `lexBounded G.n s`. -/
def paletteRealTableAux : ℕ → AdjGraph → List ℕ → List Bool → ℕ → List BoolKey
  | 0, G, _, _, s => (lexBounded G.n s).map fun bs => (bs, decide (bitWeight bs = 0))
  | r + 1, G, counts, R_bits, s =>
    let cur := paletteRealTableAux r G counts R_bits s
    if R_bits.getD r false then
      let t_cur := paletteCountBits r counts R_bits
      let t_new := counts.getD r 0
      if decide (t_cur + t_new ≤ s) then
        let pairTab := cur.map fun row =>
          (row.1, (row.2, decide (bitWeight row.1 = t_new) && isIndepMask G row.1))
        exactSizeConvTable G.n t_cur t_new pairTab
      else cur.map fun row => (row.1, false)
    else cur

/-- Full `k`-color iterated realizability table on `lexBounded G.n s`. -/
def paletteRealTable (k : ℕ) (G : AdjGraph) (counts : List ℕ) (R_bits : List Bool) (s : ℕ) :
    List BoolKey :=
  paletteRealTableAux k G counts R_bits s

/-- Every `paletteRealTableAux` output is unconditionally aligned to `lexBounded G.n s`. -/
theorem paletteRealTableAux_aligned (r : ℕ) (G : AdjGraph) (counts : List ℕ) (R_bits : List Bool)
    (s : ℕ) :
    ∃ b : List Bool → Bool,
      paletteRealTableAux r G counts R_bits s = (lexBounded G.n s).map fun bs => (bs, b bs) := by
  induction r with
  | zero => exact ⟨fun bs => decide (bitWeight bs = 0), rfl⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    dsimp only [paletteRealTableAux]
    rw [hb]
    split_ifs with hR hle
    · rw [List.map_map]
      have heq := exactSizeConvTable_correct (n := G.n) (s := s)
        (t1 := paletteCountBits r counts R_bits) (t2 := counts.getD r 0)
        (decide_eq_true_eq.mp hle) b
        (fun bs => decide (bitWeight bs = counts.getD r 0) && isIndepMask G bs)
      exact ⟨_, heq⟩
    · rw [List.map_map]
      exact ⟨fun _ => false, rfl⟩
    · exact ⟨b, rfl⟩

/-- `paletteCountBits` matches `p.paletteCount` on the prefix `{i : Fin k | i < r ∧ i ∈ R}`. -/
theorem paletteCountBits_eq {k n : ℕ} (p : Profile k n) (R : Finset (Fin k))
    {r : ℕ} (hr : r ≤ k) :
    paletteCountBits r (profileCountsList p) (paletteBits k R) =
      p.paletteCount (R.filter fun i : Fin k => i.val < r) := by
  induction r with
  | zero =>
    simp [paletteCountBits, Profile.paletteCount_eq]
  | succ r ih =>
    rw [paletteCountBits, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have hrb := getD_paletteBits R ⟨r, hr⟩
    have hflt : (R.filter fun i : Fin k => i.val < r + 1) =
        if ⟨r, hr⟩ ∈ R then insert ⟨r, hr⟩ (R.filter fun i : Fin k => i.val < r)
        else R.filter fun i : Fin k => i.val < r := by
      ext i
      split_ifs with hmem
      · simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ⟨hiR, hilt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
          · exact Or.inr ⟨hiR, hlt⟩
          · exact Or.inl (Fin.ext (show i.val = (⟨r, hr⟩ : Fin k).val from heq))
        · rintro (rfl | ⟨hiR, hlt⟩)
          · exact ⟨hmem, Nat.lt_succ_self _⟩
          · exact ⟨hiR, by omega⟩
      · simp only [Finset.mem_filter]
        constructor
        · intro ⟨hiR, hilt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
          · exact ⟨hiR, hlt⟩
          · exact absurd ((Fin.ext (show i.val = (⟨r, hr⟩ : Fin k).val from heq)) ▸ hiR) hmem
        · intro ⟨hiR, hlt⟩; exact ⟨hiR, by omega⟩
    rw [hflt]
    by_cases hmem : (⟨r, hr⟩ : Fin k) ∈ R
    · have hget : (paletteBits k R).getD r false = true := by simpa [hmem] using hrb
      simp only [hget, ↓reduceIte, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, hmem]
      have hnot : (⟨r, hr⟩ : Fin k) ∉ R.filter fun i : Fin k => i.val < r := by simp
      rw [Profile.paletteCount_eq, Finset.sum_insert hnot, ← Profile.paletteCount_eq,
        ← ih (by omega), paletteCountBits, getD_profileCountsList p ⟨r, hr⟩, Nat.add_comm]
    · have hget : (paletteBits k R).getD r false = false := by simpa [hmem] using hrb
      simp only [hget, Bool.false_eq_true, ↓reduceIte, List.append_nil, hmem]
      exact ih (by omega)

/-- Unconditional exact correctness of `paletteRealTable k G (profileCountsList p) (paletteBits k R)
s` for every `s : ℕ`: the output is aligned to `lexBounded G.n s`, and each entry's bit is `true`
iff `setOfBits G.n bs` is `R`-realizable in `G` under `p`. -/
theorem paletteRealTable_correct {k n : ℕ} (G : AdjGraph) (p : Profile k n) (R : Finset (Fin k))
    (s : ℕ) :
    ∃ b : List Bool → Bool,
      paletteRealTable k G (profileCountsList p) (paletteBits k R) s =
        (lexBounded G.n s).map (fun bs => (bs, b bs)) ∧
      ∀ bs ∈ lexBounded G.n s,
        (b bs = true ↔ IsRealizable G.toSimpleGraph p R (setOfBits G.n bs)) := by
  classical
  have haux : ∀ r ≤ k,
      let Rr := R.filter fun i : Fin k => i.val < r
      paletteRealTableAux r G (profileCountsList p) (paletteBits k R) s =
        (lexBounded G.n s).map fun bs =>
          (bs, decide (IsRealizable G.toSimpleGraph p Rr (setOfBits G.n bs))) := by
    intro r
    induction r with
    | zero =>
      intro _
      dsimp only [paletteRealTableAux]
      refine List.map_congr_left fun bs hbs => ?_
      have hlen := (mem_lexBounded_iff.mp hbs).1
      have hR0 : (R.filter fun i : Fin k => i.val < 0) = ∅ := by ext i; simp
      rw [hR0]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq, isRealizable_empty_iff,
        bitWeight_eq_card_setOfBits hlen, Finset.card_eq_zero]
    | succ r ih =>
      intro hr
      dsimp only [paletteRealTableAux]
      rw [ih (by omega)]
      set Rr := R.filter fun i : Fin k => i.val < r
      set Rr1 := R.filter fun i : Fin k => i.val < r + 1
      have hrb := getD_paletteBits R ⟨r, hr⟩
      by_cases hmem : (⟨r, hr⟩ : Fin k) ∈ R
      · have hget : (paletteBits k R).getD r false = true := by simpa [hmem] using hrb
        have hnot : (⟨r, hr⟩ : Fin k) ∉ Rr := by simp [Rr]
        have hRr1 : Rr1 = Rr ∪ {⟨r, hr⟩} := by
          ext i; simp only [Rr1, Rr, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro ⟨hiR, hilt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
            · exact Or.inl ⟨hiR, hlt⟩
            · exact Or.inr (Fin.ext (show i.val = (⟨r, hr⟩ : Fin k).val from heq))
          · rintro (⟨hiR, hlt⟩ | rfl)
            · exact ⟨hiR, by omega⟩
            · exact ⟨hmem, Nat.lt_succ_self _⟩
        have hcnt_cur : paletteCountBits r (profileCountsList p) (paletteBits k R) =
            p.paletteCount Rr := paletteCountBits_eq p R (by omega)
        have hcnt_new : (profileCountsList p).getD r 0 = p.counts ⟨r, hr⟩ :=
          getD_profileCountsList p ⟨r, hr⟩
        have hsum_eq : p.paletteCount Rr + p.counts ⟨r, hr⟩ = p.paletteCount Rr1 := by
          rw [hRr1, Profile.paletteCount_eq, Profile.paletteCount_eq,
            Finset.sum_union (Finset.disjoint_singleton_right.mpr hnot), Finset.sum_singleton]
        by_cases hle_s : paletteCountBits r (profileCountsList p) (paletteBits k R) +
            (profileCountsList p).getD r 0 ≤ s
        · simp only [hget, hle_s, decide_true, ↓reduceIte, List.map_map, Function.comp_def]
          have hconv := exactSizeConvTable_correct (n := G.n) (s := s)
            (t1 := paletteCountBits r (profileCountsList p) (paletteBits k R))
            (t2 := (profileCountsList p).getD r 0) hle_s
            (fun bs => decide (IsRealizable G.toSimpleGraph p Rr (setOfBits G.n bs)))
            (fun bs => decide (bitWeight bs = (profileCountsList p).getD r 0) && isIndepMask G bs)
          rw [hconv]
          refine List.map_congr_left fun bs _ => ?_
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq, decide_eq_true_eq, mem_familyConv_iff, hRr1,
            isRealizable_disjoint_union_iff (Finset.disjoint_singleton_right.mpr hnot)]
          constructor
          · rintro ⟨S₁, hS1, S₂, hS2, hdj, hun⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, setOfBits_bitsOfFinset,
              decide_eq_true_eq, Bool.and_eq_true] at hS1 hS2
            refine ⟨S₁, S₂, hdj, hun, hS1.2, ?_⟩
            have hr2 := (isIndepMask_isRealizable_iff G p ⟨r, hr⟩ (bitsOfFinset S₂)).mp
            rw [setOfBits_bitsOfFinset] at hr2
            apply hr2
            rw [Bool.and_eq_true, decide_eq_true_eq, bitWeight_range_map_getD,
              setOfBits_bitsOfFinset]
            exact ⟨hcnt_new ▸ hS2.1, hS2.2.2⟩
          · rintro ⟨S₁, S₂, hdj, hun, hR1, hR2⟩
            refine ⟨S₁, ?_, S₂, ?_, hdj, hun⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, setOfBits_bitsOfFinset,
                decide_eq_true_eq]
              exact ⟨(isRealizable_card hR1).trans hcnt_cur.symm, hR1⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Bool.and_eq_true, decide_eq_true_eq]
              have hr2 := (isIndepMask_isRealizable_iff G p ⟨r, hr⟩ (bitsOfFinset S₂)).mpr
                (by rwa [setOfBits_bitsOfFinset])
              rw [Bool.and_eq_true, decide_eq_true_eq, bitWeight_range_map_getD,
                setOfBits_bitsOfFinset] at hr2
              have hbw : bitWeight (bitsOfFinset S₂) = S₂.card := by
                rw [bitWeight_eq_card_setOfBits (length_bitsOfFinset S₂), setOfBits_bitsOfFinset]
              exact ⟨hr2.1.trans hcnt_new.symm, hbw.trans (hr2.1.trans hcnt_new.symm), hr2.2⟩
        · have hgt : s < p.paletteCount Rr1 := by omega
          simp only [hget, hle_s, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_map,
            Function.comp_def]
          refine List.map_congr_left fun bs hbs => ?_
          have hnot_real : ¬ IsRealizable G.toSimpleGraph p Rr1 (setOfBits G.n bs) := by
            intro hr_real
            obtain ⟨hlen, hwt⟩ := mem_lexBounded_iff.mp hbs
            have hcard := isRealizable_card hr_real
            rw [bitWeight_eq_card_setOfBits hlen] at hwt
            omega
          exact Prod.ext rfl (by simp [hnot_real])
      · have hget : (paletteBits k R).getD r false = false := by simpa [hmem] using hrb
        have hRr1 : Rr1 = Rr := by
          ext i; simp only [Rr1, Rr, Finset.mem_filter]
          constructor
          · intro ⟨hiR, hilt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
            · exact ⟨hiR, hlt⟩
            · exact absurd ((Fin.ext (show i.val = (⟨r, hr⟩ : Fin k).val from heq)) ▸ hiR) hmem
          · intro ⟨hiR, hlt⟩; exact ⟨hiR, by omega⟩
        simp only [hget, Bool.false_eq_true, ↓reduceIte]
        rw [hRr1]
  have hfull : (R.filter fun i : Fin k => i.val < k) = R :=
    Finset.filter_eq_self.mpr fun i _ => i.isLt
  refine ⟨fun bs => decide (IsRealizable G.toSimpleGraph p R (setOfBits G.n bs)),
    by simpa [paletteRealTable, hfull] using haux k le_rfl,
    fun bs _ => decide_eq_true_iff⟩

/-- Polynomial-time certificate for `paletteCountBits r` (for fixed `r : ℕ`). -/
theorem computableInPolyTime_paletteCountBits (r : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × List Bool => paletteCountBits r p.1 p.2)
      (encPair (encList encUnary) encBits) encUnary := by
  let encP := encPair (encList encUnary) encBits
  have hC : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1) encP (encList encUnary) :=
    fst _ _
  have hR : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2) encP encBits := snd _ _
  induction r with
  | zero => exact (const (0 : ℕ)).of_enc_eq fun _ => rfl
  | succ r ih =>
    have hgetR : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2.getD r false)
        encP encBool := bitsGetDWithInput hR (const r) false
    have hgetC : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1.getD r 0)
        encP encUnary := (listGetD (encA := encUnary) 0).comp (hC.prod (const r))
    have hstep := hgetR.ite' (unary_add' ih hgetC) ih
    refine hstep.of_enc_eq fun p => ?_
    congr 1
    rw [paletteCountBits, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    cases h : p.2.getD r false <;> simp [paletteCountBits]

private theorem computableInO_paletteRealTableAux_zero {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → AdjGraph} {counts : γ → List ℕ} {R_bits : γ → List Bool} {s : γ → ℕ}
    (hG : ComputableInPolyTime G encIn AdjGraph.encAdjGraph)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ∃ d, ComputableInO (fun x => paletteRealTableAux 0 (G x) (counts x) (R_bits x) (s x))
      encIn (encList encBoolKey)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d) := by
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  obtain ⟨c_n, e_n, hcn⟩ := hn.polyBounded_length.exists_le
  obtain ⟨c_s, e_s, hcs⟩ := hs.polyBounded_length.exists_le
  have hn_le : ∀ x, (G x).n ≤ c_n * ((encIn x).length + 1) ^ e_n := fun x => by
    simpa [encUnary_apply] using hcn x
  have hs_le : ∀ x, s x ≤ c_s * ((encIn x).length + 1) ^ e_s := fun x => by
    simpa [encUnary_apply] using hcs x
  obtain ⟨d_lex, hlex⟩ := computableInO_lexBounded
  obtain ⟨d_ns, _, hns_deg⟩ := (hn.prod hs).exists_degree
  have hlex_x := hlex.comp hns_deg.inO
  have hcb0 : ComputableInPolyTime
      (fun q : Unit × List Bool => (q.2, decide (bitWeight q.2 = 0)))
      (encPair encUnit encBits) encBoolKey :=
    (snd _ _).prod ((unary_beq (computableInPolyTime_bitWeight.comp (snd _ _))
      (const 0)).of_enc_eq fun q => by
        dsimp only [Function.comp_apply]
        exact congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])))
  obtain ⟨d_m, hm⟩ := computableInO_streamMap hcb0
  have hpair := (ComputableInO.const (encIn := encIn) (encMid := encUnit) ()).prod hlex_x
  have hraw := hm.comp hpair
  let e0 := max d_ns (max e_n (max (max e_n e_s * d_lex + 1) (max e_n 1 * d_m + 2)))
  let K0 := (3 * (c_n + c_s + 4)) ^ (d_lex + d_m + 2) * 32 + 64
  refine ⟨e0, hraw.mono K0 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set Sx := ∑ i ∈ Finset.range (s x + 1), (G x).n.choose i
    set L := (encIn x).length + 1
    have hL1 : 1 ≤ L := by omega
    have hGn : (G x).n ≤ (c_n + c_s + 4) * L ^ max e_n e_s :=
      (hn_le x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (le_max_left _ _)))
    have hsn : s x ≤ (c_n + c_s + 4) * L ^ max e_n e_s :=
      (hs_le x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (le_max_right _ _)))
    have hns_sum : (G x).n + s x + 1 ≤ 3 * (c_n + c_s + 4) * L ^ max e_n e_s := by
      rw [Nat.mul_assoc]
      have : 1 ≤ (c_n + c_s + 4) * L ^ max e_n e_s :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
      omega
    have helen : (encList encBits (lexBounded (G x).n (s x))).length ≤
        Sx * (2 * (G x).n + 1) := by
      have h1 := length_encList_le encBits (lexBounded (G x).n (s x)) (b := (G x).n)
        fun bs hbs => by rw [encBits_apply, (mem_lexBounded_iff.mp hbs).1]
      rwa [length_lexBounded] at h1
    have hlex_bd : Sx * ((G x).n + s x + 1) ^ d_lex ≤
        (3 * (c_n + c_s + 4)) ^ d_lex * ((Sx + 1) * L ^ e0) := by
      have hp : ((G x).n + s x + 1) ^ d_lex ≤ (3 * (c_n + c_s + 4)) ^ d_lex * L ^ e0 := by
        calc _ ≤ (3 * (c_n + c_s + 4) * L ^ max e_n e_s) ^ d_lex :=
              Nat.pow_le_pow_left hns_sum d_lex
          _ = (3 * (c_n + c_s + 4)) ^ d_lex * L ^ (max e_n e_s * d_lex) := by
              rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (3 * (c_n + c_s + 4)) ^ d_lex * L ^ e0 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega))
      calc Sx * ((G x).n + s x + 1) ^ d_lex
          ≤ (Sx + 1) * ((3 * (c_n + c_s + 4)) ^ d_lex * L ^ e0) :=
            Nat.mul_le_mul (Nat.le_succ _) hp
        _ = (3 * (c_n + c_s + 4)) ^ d_lex * ((Sx + 1) * L ^ e0) := by ring
    have hmap_bd : ((lexBounded (G x).n (s x)).length + 1) *
        ((encUnit ()).length +
          listMax (fun bs => (encBits bs).length) (lexBounded (G x).n (s x)) + 1) ^ d_m ≤
        (2 * (c_n + c_s + 4)) ^ d_m * ((Sx + 1) * L ^ e0) := by
      rw [length_lexBounded, encUnit_apply, List.length_nil, zero_add]
      have hlm : listMax (fun bs => (encBits bs).length) (lexBounded (G x).n (s x)) ≤ (G x).n :=
        listMax_le fun bs hbs => by rw [encBits_apply, (mem_lexBounded_iff.mp hbs).1]
      have h1 : listMax (fun bs => (encBits bs).length) (lexBounded (G x).n (s x)) + 1 ≤
          2 * (c_n + c_s + 4) * L ^ max e_n 1 := by
        rw [Nat.mul_assoc]
        have h2 : (G x).n ≤ (c_n + c_s + 4) * L ^ max e_n 1 :=
          (hn_le x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (le_max_left _ _)))
        have h3 : 1 ≤ (c_n + c_s + 4) * L ^ max e_n 1 :=
          Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
        omega
      have hp : (listMax (fun bs => (encBits bs).length) (lexBounded (G x).n (s x)) + 1) ^ d_m ≤
          (2 * (c_n + c_s + 4)) ^ d_m * L ^ e0 := by
        calc _ ≤ (2 * (c_n + c_s + 4) * L ^ max e_n 1) ^ d_m := Nat.pow_le_pow_left h1 d_m
          _ = (2 * (c_n + c_s + 4)) ^ d_m * L ^ (max e_n 1 * d_m) := by
              rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (2 * (c_n + c_s + 4)) ^ d_m * L ^ e0 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega))
      calc (Sx + 1) * _ ≤ (Sx + 1) * ((2 * (c_n + c_s + 4)) ^ d_m * L ^ e0) :=
            Nat.mul_le_mul_left _ hp
        _ = (2 * (c_n + c_s + 4)) ^ d_m * ((Sx + 1) * L ^ e0) := by ring
    have helen_bd : (encList encBits (lexBounded (G x).n (s x))).length ≤
        3 * (c_n + c_s + 4) * ((Sx + 1) * L ^ e0) := by
      have h2 : 2 * (G x).n + 1 ≤ 3 * (c_n + c_s + 4) * L ^ e0 := by
        rw [Nat.mul_assoc]
        have h3 : (G x).n ≤ (c_n + c_s + 4) * L ^ e0 :=
          (hn_le x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (by omega)))
        have h4 : 1 ≤ (c_n + c_s + 4) * L ^ e0 := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
        omega
      calc (encList encBits (lexBounded (G x).n (s x))).length
          ≤ Sx * (2 * (G x).n + 1) := helen
        _ ≤ (Sx + 1) * (3 * (c_n + c_s + 4) * L ^ e0) := Nat.mul_le_mul (Nat.le_succ _) h2
        _ = 3 * (c_n + c_s + 4) * ((Sx + 1) * L ^ e0) := by ring
    have hdns : L ^ d_ns ≤ (Sx + 1) * L ^ e0 :=
      (Nat.pow_le_pow_right hL1 (le_max_left _ _)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hlen_le : (encIn x).length ≤ (Sx + 1) * L ^ e0 := by
      have h1 : L ≤ L ^ e0 := Nat.le_self_pow (by omega) L
      have h2 : L ^ e0 ≤ (Sx + 1) * L ^ e0 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h1_le : 1 ≤ (Sx + 1) * L ^ e0 := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
    have hB_ge : (3 * (c_n + c_s + 4)) ^ d_lex + (2 * (c_n + c_s + 4)) ^ d_m +
        3 * (c_n + c_s + 4) + 16 ≤ K0 := by
      have hp1 : (3 * (c_n + c_s + 4)) ^ d_lex ≤ (3 * (c_n + c_s + 4)) ^ (d_lex + d_m + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : (2 * (c_n + c_s + 4)) ^ d_m ≤ (3 * (c_n + c_s + 4)) ^ (d_lex + d_m + 2) :=
        (Nat.pow_le_pow_left (by omega) d_m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hp3 : 3 * (c_n + c_s + 4) ≤ (3 * (c_n + c_s + 4)) ^ (d_lex + d_m + 2) :=
        Nat.le_self_pow (by omega) _
      dsimp only [K0]; omega
    dsimp only [Function.comp_apply]
    rw [length_encPair, encUnit_apply, List.length_nil]
    dsimp only
    have hM : ((3 * (c_n + c_s + 4)) ^ d_lex + (2 * (c_n + c_s + 4)) ^ d_m +
        3 * (c_n + c_s + 4) + 16) * ((Sx + 1) * L ^ e0) ≤ K0 * ((Sx + 1) * L ^ e0 + 1) :=
      (Nat.mul_le_mul_right _ hB_ge).trans (Nat.mul_le_mul_left K0 (Nat.le_succ _))
    have hM_exp : ((3 * (c_n + c_s + 4)) ^ d_lex + (2 * (c_n + c_s + 4)) ^ d_m +
        3 * (c_n + c_s + 4) + 16) * ((Sx + 1) * L ^ e0) =
        (3 * (c_n + c_s + 4)) ^ d_lex * ((Sx + 1) * L ^ e0) +
        (2 * (c_n + c_s + 4)) ^ d_m * ((Sx + 1) * L ^ e0) +
        3 * (c_n + c_s + 4) * ((Sx + 1) * L ^ e0) + 16 * ((Sx + 1) * L ^ e0) := by ring
    have hmap_bd' : ((lexBounded (G x).n (s x)).length + 1) *
        (0 + listMax (fun bs => (encBits bs).length) (lexBounded (G x).n (s x)) + 1) ^ d_m ≤
        (2 * (c_n + c_s + 4)) ^ d_m * ((Sx + 1) * L ^ e0) := by
      simpa [encUnit_apply] using hmap_bd
    have hlex_bd' : (∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) *
        ((G x).n + s x + 1) ^ d_lex ≤ (3 * (c_n + c_s + 4)) ^ d_lex * ((Sx + 1) * L ^ e0) :=
      hlex_bd
    omega

private theorem computableInO_paletteRealTableAux_step (r d_prev : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {G : γ → AdjGraph} {counts : γ → List ℕ} {R_bits : γ → List Bool}
    {s : γ → ℕ}
    (hG : ComputableInPolyTime G encIn AdjGraph.encAdjGraph)
    (hC : ComputableInPolyTime counts encIn (encList encUnary))
    (hR : ComputableInPolyTime R_bits encIn encBits)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hprev : ComputableInO (fun x => paletteRealTableAux r (G x) (counts x) (R_bits x) (s x))
      encIn (encList encBoolKey)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d_prev)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d_prev)) :
    ∃ d, ComputableInO (fun x => paletteRealTableAux (r + 1) (G x) (counts x) (R_bits x) (s x))
      encIn (encList encBoolKey)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d) := by
    have hn := computableInPolyTime_adjGraph_n_unary.comp hG
    obtain ⟨c_n, e_n, hcn⟩ := hn.polyBounded_length.exists_le
    obtain ⟨c_G, e_G, hcG⟩ := hG.polyBounded_length.exists_le
    have hn_le : ∀ x, (G x).n ≤ c_n * ((encIn x).length + 1) ^ e_n := fun x => by
      simpa [encUnary_apply] using hcn x
    have hgetR : ComputableInPolyTime (fun x => (R_bits x).getD r false) encIn encBool :=
      bitsGetDWithInput hR (const r) false
    have ht_cur : ComputableInPolyTime (fun x => paletteCountBits r (counts x) (R_bits x))
        encIn encUnary := (computableInPolyTime_paletteCountBits r).comp (hC.prod hR)
    have ht_new : ComputableInPolyTime (fun x => (counts x).getD r 0) encIn encUnary :=
      (listGetD (encA := encUnary) 0).comp (hC.prod (const r))
    have hle : ComputableInPolyTime
        (fun x => decide (paletteCountBits r (counts x) (R_bits x) + (counts x).getD r 0 ≤ s x))
        encIn encBool := unary_le' (unary_add' ht_cur ht_new) hs
    obtain ⟨c_tc, e_tc, hc_tc⟩ := ht_cur.polyBounded_length.exists_le
    obtain ⟨c_tn, e_tn, hc_tn⟩ := ht_new.polyBounded_length.exists_le
    have htc_le : ∀ x, paletteCountBits r (counts x) (R_bits x) ≤
        c_tc * ((encIn x).length + 1) ^ e_tc := fun x => by simpa [encUnary_apply] using hc_tc x
    have htn_le : ∀ x, (counts x).getD r 0 ≤ c_tn * ((encIn x).length + 1) ^ e_tn := fun x => by
      simpa [encUnary_apply] using hc_tn x
    obtain ⟨d_gr, _, hgr_deg⟩ := hgetR.exists_degree
    obtain ⟨d_le, _, hle_deg⟩ := hle.exists_degree
    obtain ⟨d_gn, _, hgn_deg⟩ := (hG.prod ht_new).exists_degree
    obtain ⟨d_hn, _, hn_deg⟩ := hn.exists_degree
    obtain ⟨d_tc, _, htc_deg⟩ := ht_cur.exists_degree
    obtain ⟨d_tn, _, htn_deg⟩ := ht_new.exists_degree
    let d_p := max d_hn (max d_tc d_tn)
    have hn_O : ComputableInO (fun x => (G x).n) encIn encUnary
        (fun x => ((encIn x).length + 1) ^ d_p) (fun x => ((encIn x).length + 1) ^ d_p) :=
      hn_deg.inO.mono 1 (fun x => by
          simpa using (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans
            (Nat.le_succ _))
        (fun x => by
          simpa using (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans
            (Nat.le_succ _))
    have htc_O : ComputableInO (fun x => paletteCountBits r (counts x) (R_bits x)) encIn encUnary
        (fun x => ((encIn x).length + 1) ^ d_p) (fun x => ((encIn x).length + 1) ^ d_p) :=
      htc_deg.inO.mono 1 (fun x => by
          simpa using (Nat.pow_le_pow_right (Nat.succ_pos _)
            (le_trans (le_max_left _ _) (le_max_right _ _))).trans (Nat.le_succ _))
        (fun x => by
          simpa using (Nat.pow_le_pow_right (Nat.succ_pos _)
            (le_trans (le_max_left _ _) (le_max_right _ _))).trans (Nat.le_succ _))
    have htn_O : ComputableInO (fun x => (counts x).getD r 0) encIn encUnary
        (fun x => ((encIn x).length + 1) ^ d_p) (fun x => ((encIn x).length + 1) ^ d_p) :=
      htn_deg.inO.mono 1 (fun x => by
          simpa using (Nat.pow_le_pow_right (Nat.succ_pos _)
            (le_trans (le_max_right _ _) (le_max_right _ _))).trans (Nat.le_succ _))
        (fun x => by
          simpa using (Nat.pow_le_pow_right (Nat.succ_pos _)
            (le_trans (le_max_right _ _) (le_max_right _ _))).trans (Nat.le_succ _))
    have hpair_cb : ComputableInPolyTime
        (fun q : (AdjGraph × ℕ) × BoolKey =>
          (q.2.1, (q.2.2, decide (bitWeight q.2.1 = q.1.2) && isIndepMask q.1.1 q.2.1)))
        (encPair (encPair AdjGraph.encAdjGraph encUnary) encBoolKey) encTaggedKey := by
      let encQ := encPair (encPair AdjGraph.encAdjGraph encUnary) encBoolKey
      have hGq : ComputableInPolyTime (fun q : (AdjGraph × ℕ) × BoolKey => q.1.1)
          encQ AdjGraph.encAdjGraph := (fst _ _).comp (fst _ _)
      have htnq : ComputableInPolyTime (fun q : (AdjGraph × ℕ) × BoolKey => q.1.2)
          encQ encUnary := (snd _ _).comp (fst _ _)
      have hbsq : ComputableInPolyTime (fun q : (AdjGraph × ℕ) × BoolKey => q.2.1)
          encQ encBits := (fst _ _).comp (snd _ _)
      have hb1q : ComputableInPolyTime (fun q : (AdjGraph × ℕ) × BoolKey => q.2.2)
          encQ encBool := (snd _ _).comp (snd _ _)
      have heq_wt : ComputableInPolyTime
          (fun q : (AdjGraph × ℕ) × BoolKey => decide (bitWeight q.2.1 = q.1.2)) encQ encBool :=
        (unary_beq (computableInPolyTime_bitWeight.comp hbsq) htnq).of_enc_eq fun q => by
          dsimp only [Function.comp_apply]
          exact congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
      have hind := computableInPolyTime_isIndepMask.comp (hGq.prod hbsq)
      exact (hbsq.prod (hb1q.prod (bool_and' heq_wt hind))).of_enc_eq fun _ => rfl
    obtain ⟨d_pm, hpm⟩ := computableInO_streamMap hpair_cb
    have hpairTab := hpm.comp (hgn_deg.inO.prod hprev)
    have htab_al : ∀ x, ∃ b1 b2 : List Bool → Bool,
        (paletteRealTableAux r (G x) (counts x) (R_bits x) (s x)).map
          (fun row => (row.1, (row.2, decide (bitWeight row.1 = (counts x).getD r 0) &&
            isIndepMask (G x) row.1))) =
        (lexBounded (G x).n (s x)).map fun bs => (bs, (b1 bs, b2 bs)) := by
      intro x
      obtain ⟨b, hb⟩ := paletteRealTableAux_aligned r (G x) (counts x) (R_bits x) (s x)
      refine ⟨b, fun bs => decide (bitWeight bs = (counts x).getD r 0) && isIndepMask (G x) bs, ?_⟩
      rw [hb, List.map_map]; rfl
    obtain ⟨d_conv, hconv⟩ := computableInO_exactSizeConvTable hn_O htc_O htn_O hpairTab htab_al
    have hfl_cb : ComputableInPolyTime
        (fun q : Unit × BoolKey => (q.2.1, false))
        (encPair encUnit encBoolKey) encBoolKey := ((fst _ _).comp (snd _ _)).prod (const false)
    obtain ⟨d_fm, hfm⟩ := computableInO_streamMap hfl_cb
    have hfl_map := hfm.comp ((ComputableInO.const (encIn := encIn) (encMid := encUnit) ()).prod
      hprev)
    have hinner := ComputableInO.ite hle_deg.inO hconv hfl_map
    have hfull := (ComputableInO.ite hgr_deg.inO hinner hprev).of_enc_eq fun x =>
      congrArg (encList encBoolKey) (by dsimp only [paletteRealTableAux, Function.comp_apply])
    let e_base := max (max e_n e_G) (max e_tc e_tn)
    let e_next := max (max (max d_gr d_le) (max d_gn d_p))
      (max d_prev (max (e_base * (d_pm + d_fm + d_conv + 2) + 2) (e_n + e_G + e_tn + 2)))
    let C_b := 8 * (c_n + c_G + c_tc + c_tn + 8)
    let K_next := C_b ^ (d_pm + d_fm + d_conv + 2) * 32 + 128
    have hbd_both : ∀ x,
        let Sx := ∑ i ∈ Finset.range (s x + 1), (G x).n.choose i
        let L := (encIn x).length + 1
        let cur := paletteRealTableAux r (G x) (counts x) (R_bits x) (s x)
        let B := (Sx + 1) * L ^ e_next
        L ^ d_gr ≤ B ∧ L ^ d_le ≤ B ∧ L ^ d_gn ≤ B ∧ L ^ d_p ≤ B ∧
        (Sx + 1) * L ^ d_prev ≤ B ∧ (encIn x).length ≤ B ∧ 1 ≤ B ∧
        (cur.length + 1) *
          ((encPair AdjGraph.encAdjGraph encUnary (G x, (counts x).getD r 0)).length +
            listMax (fun row => (encBoolKey row).length) cur + 1) ^ d_pm ≤
          C_b ^ (d_pm + d_fm + d_conv + 2) * B ∧
        (cur.length + 1) *
          ((encUnit ()).length + listMax (fun row => (encBoolKey row).length) cur + 1) ^ d_fm ≤
          C_b ^ (d_pm + d_fm + d_conv + 2) * B ∧
        (Sx + 1) *
          ((G x).n + paletteCountBits r (counts x) (R_bits x) + (counts x).getD r 0 + 1) ^ d_conv ≤
          C_b ^ (d_pm + d_fm + d_conv + 2) * B ∧
        (encPair (encPair AdjGraph.encAdjGraph encUnary) (encList encBoolKey)
          ((G x, (counts x).getD r 0), cur)).length ≤ C_b ^ (d_pm + d_fm + d_conv + 2) * B ∧
        (encPair encUnit (encList encBoolKey) ((), cur)).length ≤
          C_b ^ (d_pm + d_fm + d_conv + 2) * B := by
      intro x Sx L cur B
      have hL1 : 1 ≤ L := by omega
      obtain ⟨bx, hbx⟩ := paletteRealTableAux_aligned r (G x) (counts x) (R_bits x) (s x)
      have hcur_len : cur.length = Sx := by
        dsimp only [cur]; rw [hbx, List.length_map, length_lexBounded]
      have hcur_row : ∀ row ∈ cur, (encBoolKey row).length ≤ 2 * (G x).n + 4 := by
        intro row hr; dsimp only [cur] at hr; rw [hbx, List.mem_map] at hr
        rcases hr with ⟨bs, hbs, rfl⟩
        rw [length_encBoolKey]; dsimp only
        rw [(mem_lexBounded_iff.mp hbs).1]; omega
      have hcur_lm : listMax (fun row => (encBoolKey row).length) cur ≤ 2 * (G x).n + 4 :=
        listMax_le hcur_row
      have hcur_enc : (encList encBoolKey cur).length ≤ Sx * (4 * (G x).n + 9) := by
        have h1 := length_encList_le encBoolKey cur hcur_row
        rw [hcur_len] at h1
        exact h1.trans (Nat.mul_le_mul_left Sx (by omega))
      set M_b := (c_n + c_G + c_tc + c_tn + 8) * L ^ e_base
      have hM_ge8 : 8 ≤ M_b := by
        have : 1 ≤ L ^ e_base := Nat.one_le_pow _ _ hL1
        have : 8 ≤ c_n + c_G + c_tc + c_tn + 8 := by omega
        calc 8 = 8 * 1 := by omega
          _ ≤ (c_n + c_G + c_tc + c_tn + 8) * L ^ e_base := Nat.mul_le_mul this (by omega)
      have hCb_eq : C_b * L ^ e_base = 8 * M_b := by dsimp only [C_b, M_b]; rw [Nat.mul_assoc]
      have hGn_b : (G x).n ≤ M_b :=
        (hn_le x).trans (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_max_left _ _))))
      have hGe_b : (AdjGraph.encAdjGraph (G x)).length ≤ M_b :=
        (hcG x).trans (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right hL1 (le_trans (le_max_right _ _) (le_max_left _ _))))
      have htc_b : paletteCountBits r (counts x) (R_bits x) ≤ M_b :=
        (htc_le x).trans (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_max_right _ _))))
      have htn_b : (counts x).getD r 0 ≤ M_b :=
        (htn_le x).trans (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right hL1 (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hpow_le : ∀ q ≤ e_next, L ^ q ≤ B := fun q hq =>
        (Nat.pow_le_pow_right hL1 hq).trans (Nat.le_mul_of_pos_left _ (by omega))
      have h1_le : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
      have hCb_pow : ∀ a ≤ d_pm + d_fm + d_conv + 2,
          C_b ^ a * B ≤ C_b ^ (d_pm + d_fm + d_conv + 2) * B := fun a ha =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp only [C_b]; omega) ha)
      have harg_pm : (encPair AdjGraph.encAdjGraph encUnary (G x, (counts x).getD r 0)).length +
          listMax (fun row => (encBoolKey row).length) cur + 1 ≤ C_b * L ^ e_base := by
        rw [length_encPair, encUnary_apply, List.length_replicate, hCb_eq]; dsimp only; omega
      have hpm_bd : (cur.length + 1) *
          ((encPair AdjGraph.encAdjGraph encUnary (G x, (counts x).getD r 0)).length +
            listMax (fun row => (encBoolKey row).length) cur + 1) ^ d_pm ≤
          C_b ^ d_pm * B := by
        rw [hcur_len]
        have hp : ((encPair AdjGraph.encAdjGraph encUnary (G x, (counts x).getD r 0)).length +
            listMax (fun row => (encBoolKey row).length) cur + 1) ^ d_pm ≤
            C_b ^ d_pm * L ^ e_next := by
          calc _ ≤ (C_b * L ^ e_base) ^ d_pm := Nat.pow_le_pow_left harg_pm d_pm
            _ = C_b ^ d_pm * L ^ (e_base * d_pm) := by rw [Nat.mul_pow, ← pow_mul]
            _ ≤ C_b ^ d_pm * L ^ e_next :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by
                  have : e_base * d_pm ≤ e_base * (d_pm + d_fm + d_conv + 2) :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega))
        calc (Sx + 1) * _ ≤ (Sx + 1) * (C_b ^ d_pm * L ^ e_next) := Nat.mul_le_mul_left _ hp
          _ = C_b ^ d_pm * B := by dsimp only [B]; ring
      have hfm_bd : (cur.length + 1) *
          ((encUnit ()).length + listMax (fun row => (encBoolKey row).length) cur + 1) ^ d_fm ≤
          C_b ^ d_fm * B := by
        rw [hcur_len, encUnit_apply, List.length_nil, zero_add]
        have harg : listMax (fun row => (encBoolKey row).length) cur + 1 ≤ C_b * L ^ e_base := by
          rw [hCb_eq]; omega
        have hp : (listMax (fun row => (encBoolKey row).length) cur + 1) ^ d_fm ≤
            C_b ^ d_fm * L ^ e_next := by
          calc _ ≤ (C_b * L ^ e_base) ^ d_fm := Nat.pow_le_pow_left harg d_fm
            _ = C_b ^ d_fm * L ^ (e_base * d_fm) := by rw [Nat.mul_pow, ← pow_mul]
            _ ≤ C_b ^ d_fm * L ^ e_next :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by
                  have : e_base * d_fm ≤ e_base * (d_pm + d_fm + d_conv + 2) :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega))
        calc (Sx + 1) * _ ≤ (Sx + 1) * (C_b ^ d_fm * L ^ e_next) := Nat.mul_le_mul_left _ hp
          _ = C_b ^ d_fm * B := by dsimp only [B]; ring
      have hconv_bd : (Sx + 1) *
          ((G x).n + paletteCountBits r (counts x) (R_bits x) + (counts x).getD r 0 + 1) ^ d_conv ≤
          C_b ^ d_conv * B := by
        have harg : (G x).n + paletteCountBits r (counts x) (R_bits x) + (counts x).getD r 0 + 1 ≤
            C_b * L ^ e_base := by rw [hCb_eq]; omega
        have hp : ((G x).n + paletteCountBits r (counts x) (R_bits x) +
            (counts x).getD r 0 + 1) ^ d_conv ≤ C_b ^ d_conv * L ^ e_next := by
          calc _ ≤ (C_b * L ^ e_base) ^ d_conv := Nat.pow_le_pow_left harg d_conv
            _ = C_b ^ d_conv * L ^ (e_base * d_conv) := by rw [Nat.mul_pow, ← pow_mul]
            _ ≤ C_b ^ d_conv * L ^ e_next :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by
                  have : e_base * d_conv ≤ e_base * (d_pm + d_fm + d_conv + 2) :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega))
        calc (Sx + 1) * _ ≤ (Sx + 1) * (C_b ^ d_conv * L ^ e_next) := Nat.mul_le_mul_left _ hp
          _ = C_b ^ d_conv * B := by dsimp only [B]; ring
      set M_n := (c_n + c_G + c_tc + c_tn + 8) * L ^ e_next
      have hMn_ge8 : 8 ≤ M_n := by
        have : 1 ≤ L ^ e_next := Nat.one_le_pow _ _ hL1
        have : 8 ≤ c_n + c_G + c_tc + c_tn + 8 := by omega
        calc 8 = 8 * 1 := by omega
          _ ≤ (c_n + c_G + c_tc + c_tn + 8) * L ^ e_next := Nat.mul_le_mul this (by omega)
      have hCbn_eq : C_b * L ^ e_next = 8 * M_n := by dsimp only [C_b, M_n]; rw [Nat.mul_assoc]
      have hGn_n : (G x).n ≤ M_n :=
        (hn_le x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (by omega)))
      have hGe_n : (AdjGraph.encAdjGraph (G x)).length ≤ M_n :=
        (hcG x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (by omega)))
      have htn_n : (counts x).getD r 0 ≤ M_n :=
        (htn_le x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (by omega)))
      have hcur_le : (encList encBoolKey cur).length ≤ C_b * (Sx * L ^ e_next) := by
        have h1 : 4 * (G x).n + 9 ≤ C_b * L ^ e_next := by rw [hCbn_eq]; omega
        calc (encList encBoolKey cur).length ≤ Sx * (4 * (G x).n + 9) := hcur_enc
          _ ≤ Sx * (C_b * L ^ e_next) := Nat.mul_le_mul_left Sx h1
          _ = C_b * (Sx * L ^ e_next) := by ring
      have hdist : C_b * B = C_b * (Sx * L ^ e_next) + C_b * L ^ e_next := by
        dsimp only [B]; ring
      have hpair_enc : (encPair (encPair AdjGraph.encAdjGraph encUnary) (encList encBoolKey)
          ((G x, (counts x).getD r 0), cur)).length ≤ C_b * B := by
        rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
        dsimp only
        have hhead : 2 * (2 * (AdjGraph.encAdjGraph (G x)).length + 1 + (counts x).getD r 0) + 1 ≤
            C_b * L ^ e_next := by rw [hCbn_eq]; omega
        omega
      have hfl_enc : (encPair encUnit (encList encBoolKey) ((), cur)).length ≤ C_b * B := by
        rw [length_encPair, encUnit_apply, List.length_nil]
        dsimp only
        have h1 : 1 ≤ C_b * L ^ e_next := by rw [hCbn_eq]; omega
        omega
      have hC1 : C_b * B ≤ C_b ^ (d_pm + d_fm + d_conv + 2) * B := by
        simpa using hCb_pow 1 (by omega)
      have hlen_in : (encIn x).length ≤ B :=
        (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) L).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
      exact ⟨hpow_le d_gr (by omega), hpow_le d_le (by omega), hpow_le d_gn (by omega),
        hpow_le d_p (by omega),
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega)), hlen_in, h1_le,
        hpm_bd.trans (hCb_pow d_pm (by omega)),
        hfm_bd.trans (hCb_pow d_fm (by omega)),
        hconv_bd.trans (hCb_pow d_conv (by omega)),
        hpair_enc.trans hC1, hfl_enc.trans hC1⟩
    have hmono_one : ∀ x,
        ((encIn x).length + 1) ^ d_gr +
          (if (R_bits x).getD r false = true then
            ((encIn x).length + 1) ^ d_le +
              (if decide (paletteCountBits r (counts x) (R_bits x) +
                  (counts x).getD r 0 ≤ s x) = true then
                ((encIn x).length + 1) ^ d_p +
                  (((encIn x).length + 1) ^ d_gn +
                    ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
                      ((encIn x).length + 1) ^ d_prev +
                    ((encPair (encPair AdjGraph.encAdjGraph encUnary) (encList encBoolKey)
                      ((G x, (counts x).getD r 0),
                        paletteRealTableAux r (G x) (counts x) (R_bits x) (s x))).length +
                      ((paletteRealTableAux r (G x) (counts x) (R_bits x) (s x)).length + 1) *
                        ((encPair AdjGraph.encAdjGraph encUnary
                          (G x, (counts x).getD r 0)).length +
                          listMax (fun a => (encBoolKey a).length)
                            (paletteRealTableAux r (G x) (counts x) (R_bits x) (s x)) + 1) ^
                          d_pm)) +
                  ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
                    ((G x).n + paletteCountBits r (counts x) (R_bits x) +
                      (counts x).getD r 0 + 1) ^ d_conv
              else
                (encIn x).length +
                  ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
                    ((encIn x).length + 1) ^ d_prev +
                  ((encPair encUnit (encList encBoolKey)
                    ((), paletteRealTableAux r (G x) (counts x) (R_bits x) (s x))).length +
                    ((paletteRealTableAux r (G x) (counts x) (R_bits x) (s x)).length + 1) *
                      ((encUnit ()).length +
                        listMax (fun a => (encBoolKey a).length)
                          (paletteRealTableAux r (G x) (counts x) (R_bits x) (s x)) + 1) ^ d_fm))
          else
            ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
              ((encIn x).length + 1) ^ d_prev) ≤
        K_next * (((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
          ((encIn x).length + 1) ^ e_next + 1) := by
      intro x
      obtain ⟨hgr, hle_b, hgn, hp_b, hpr, hlen_in, h1, hpm_b, hfm_b, hcv_b, hpe_b, hfe_b⟩ :=
        hbd_both x
      set B := ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ e_next
      set CB := C_b ^ (d_pm + d_fm + d_conv + 2) * B
      have hC_sum : 8 * CB + 32 * B ≤ K_next * (B + 1) := by
        have hK : 8 * C_b ^ (d_pm + d_fm + d_conv + 2) + 32 ≤ K_next := by
          dsimp only [K_next]; omega
        calc 8 * CB + 32 * B = (8 * C_b ^ (d_pm + d_fm + d_conv + 2) + 32) * B := by
              dsimp only [CB]; ring
          _ ≤ K_next * B := Nat.mul_le_mul_right _ hK
          _ ≤ K_next * (B + 1) := Nat.mul_le_mul_left K_next (Nat.le_succ _)
      split_ifs
      · have h1 := Nat.add_le_add hpe_b hpm_b
        have h2 := Nat.add_le_add (Nat.add_le_add hgn hpr) h1
        have h3 := Nat.add_le_add (Nat.add_le_add hp_b h2) hcv_b
        have h4 := Nat.add_le_add hgr (Nat.add_le_add hle_b h3)
        exact h4.trans ((show B + (B + (B + (B + B + (CB + CB)) + CB)) ≤ 8 * CB + 32 * B by
          omega).trans hC_sum)
      · have h1 := Nat.add_le_add hfe_b hfm_b
        have h2 := Nat.add_le_add (Nat.add_le_add hlen_in hpr) h1
        have h3 := Nat.add_le_add hgr (Nat.add_le_add hle_b h2)
        exact h3.trans ((show B + (B + (B + B + (CB + CB))) ≤ 8 * CB + 32 * B by
          omega).trans hC_sum)
      · exact (Nat.add_le_add hgr hpr).trans
          ((show B + B ≤ 8 * CB + 32 * B by omega).trans hC_sum)
    exact ⟨e_next, hfull.mono K_next hmono_one hmono_one⟩

/-- Multi-tape complexity of `paletteRealTableAux r`: for any fixed `r : ℕ`, computes the table
on `lexBounded (G x).n (s x)` in time and space
`O((∑_{i ≤ s x} C((G x).n, i) + 1) * ((encIn x).length + 1)^d)`. -/
theorem computableInO_paletteRealTableAux (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → AdjGraph} {counts : γ → List ℕ} {R_bits : γ → List Bool} {s : γ → ℕ}
    (hG : ComputableInPolyTime G encIn AdjGraph.encAdjGraph)
    (hC : ComputableInPolyTime counts encIn (encList encUnary))
    (hR : ComputableInPolyTime R_bits encIn encBits)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ∃ d, ComputableInO (fun x => paletteRealTableAux r (G x) (counts x) (R_bits x) (s x))
      encIn (encList encBoolKey)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d) := by
  induction r with
  | zero => exact computableInO_paletteRealTableAux_zero hG hs
  | succ r ih =>
    obtain ⟨d_prev, hprev⟩ := ih
    exact computableInO_paletteRealTableAux_step r d_prev hG hC hR hs hprev

/-- Multi-tape complexity of `paletteRealTable k`. -/
theorem computableInO_paletteRealTable (k : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → AdjGraph} {counts : γ → List ℕ} {R_bits : γ → List Bool} {s : γ → ℕ}
    (hG : ComputableInPolyTime G encIn AdjGraph.encAdjGraph)
    (hC : ComputableInPolyTime counts encIn (encList encUnary))
    (hR : ComputableInPolyTime R_bits encIn encBits)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ∃ d, ComputableInO (fun x => paletteRealTable k (G x) (counts x) (R_bits x) (s x))
      encIn (encList encBoolKey)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d)
      (fun x => ((∑ i ∈ Finset.range (s x + 1), (G x).n.choose i) + 1) *
        ((encIn x).length + 1) ^ d) :=
  computableInO_paletteRealTableAux k hG hC hR hs

end Papers.arxiv_2607_27159
