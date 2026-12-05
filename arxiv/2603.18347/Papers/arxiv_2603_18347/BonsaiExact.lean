module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18347.CompleteCut

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact-Balance Bonsai Algorithms (Algorithms 1 & 2) and Their Equivalence

This module formalizes Section 4.1 of Clelland and Tapp (`arXiv:2603.18347`):

1. **Algorithm 1 (`alg:perfect-balance-1`, Make all possible cuts simultaneously)**:
   `bonsaiStepProb` (single-step probability of a simultaneous valid-cut split, proved equal to the
   unbounded rejection loop over uniform spanning trees in `bonsaiStepProb_eq_rejectionLoop` and
   given in closed form `C(Q) * (∏ H ∈ Q, ST_0(H)) / ST_+(U)` by `bonsaiStepProb_eq_formula`),
   and the full recursive probability `bonsaiAllCutsProb` (`GeneratePlan(H)`).
2. **Algorithm 2 (`alg:perfect-balance-2`, Bonsai with exact population balance)**:
   parameterized by an arbitrary probabilistic valid-cut-edge selector `ExactCutSelector`, with
   recursive probability `bonsaiSingleCutProb` and top-level probability `bonsaiSingleCutTopProb`.
3. **Equivalence of Algorithm 1 and Algorithm 2** (Section 4.1, lines 215, 262, 268):
   for *every* valid-cut-edge selection rule `sel` (deterministic or randomized), Algorithm 2
   generates every exact-balance district plan `P` with the exact same probability as Algorithm 1
   (`bonsaiSingleCutTopProb_eq_bonsaiAllCutsProb`).

## Main definitions

* `Papers.arxiv_2603_18347.bonsaiStepProb`
* `Papers.arxiv_2603_18347.bonsaiAllCutsProb`
* `Papers.arxiv_2603_18347.ExactCutSelector`
* `Papers.arxiv_2603_18347.bonsaiSingleCutProb`
* `Papers.arxiv_2603_18347.bonsaiSingleCutTopProb`

## Main results

* `Papers.arxiv_2603_18347.bonsaiStepProb_eq_rejectionLoop`
* `Papers.arxiv_2603_18347.bonsaiStepProb_eq_formula`
* `Papers.arxiv_2603_18347.allValidCutsPartition_eq_biUnion_of_single_cut`
* `Papers.arxiv_2603_18347.bonsaiSingleCutProb_eq_target`
* `Papers.arxiv_2603_18347.bonsaiSingleCutTopProb_eq_bonsaiAllCutsProb`
-/

public section

namespace Papers.arxiv_2603_18347

open scoped ENNReal

/-! ### Algorithm 1: Single-Step Rejection Sampling and Full Recursion -/

section Algorithm1

variable {V : Type*}

/-- Single-step probability that Algorithm 1 (`alg:perfect-balance-1`) splits a region `U` into
the partition `Q` on its first splittable uniform spanning tree. -/
noncomputable def bonsaiStepProb [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ)
    (U : Finset V) (Q : Finset (Finset V)) : ℝ := by
  classical
  exact if splittableSpanningTreeCount G pop I U = 0 then 0
  else (((splittableSpanningTrees G pop I U).filter fun T ↦
    allValidCutsPartition pop I T = Q).card : ℝ) /
      (splittableSpanningTreeCount G pop I U : ℝ)

/-- Unfolding formula for `bonsaiStepProb` when `ST_+(U) > 0`. -/
theorem bonsaiStepProb_of_pos [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ)
    {U : Finset V} (hpos : 0 < splittableSpanningTreeCount G pop I U) (Q : Finset (Finset V)) :
    bonsaiStepProb G pop I U Q =
      (((splittableSpanningTrees G pop I U).filter fun T ↦
        allValidCutsPartition pop I T = Q).card : ℝ) /
        (splittableSpanningTreeCount G pop I U : ℝ) := by
  classical
  rw [bonsaiStepProb]
  simp only [hpos.ne', ite_false]

/-- The single-step probability `bonsaiStepProb` equals the total mass assigned to trees yielding
`Q` by the unbounded `while true` rejection loop over uniform spanning trees of `G[U]`. -/
theorem bonsaiStepProb_eq_rejectionLoop [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ)
    (U : Finset V) (hpos : 0 < splittableSpanningTreeCount G pop I U) (Q : Finset (Finset V)) :
    bonsaiStepProb G pop I U Q =
      (∑ T ∈ (splittableSpanningTrees G pop I U).filter (fun T ↦ allValidCutsPartition pop I T = Q),
        rejectionLoopWeight (inducedSpanningTrees G U) (splittableSpanningTrees G pop I U)
          T).toReal := by
  classical
  have hne : (splittableSpanningTrees G pop I U).Nonempty :=
    Finset.card_pos.mp (splittableSpanningTreeCount_eq_card G pop I U ▸ hpos)
  have hsub : splittableSpanningTrees G pop I U ⊆ inducedSpanningTrees G U := by
    intro T hT
    exact mem_inducedSpanningTrees.mpr (mem_splittableSpanningTrees.mp hT).1
  have hsum : ∑ T ∈ (splittableSpanningTrees G pop I U).filter
        (fun T ↦ allValidCutsPartition pop I T = Q),
        rejectionLoopWeight (inducedSpanningTrees G U) (splittableSpanningTrees G pop I U) T =
      ∑ _T ∈ (splittableSpanningTrees G pop I U).filter
        (fun T ↦ allValidCutsPartition pop I T = Q),
        ((splittableSpanningTrees G pop I U).card : ℝ≥0∞)⁻¹ := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [rejectionLoopWeight_eq_uniformOfFinset hsub hne T,
      Cslib.Probability.PMF.uniformOfFinset_apply]
    simp [(Finset.mem_filter.mp hT).1]
  rw [bonsaiStepProb]
  simp only [hpos.ne', ite_false]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, splittableSpanningTreeCount_eq_card]

/-- **Single-Step Formula for Algorithm 1**: for any connected partition `Q` of `U` with
`2 ≤ Q.card` whose pieces have populations that are positive integer multiples of `I`,
`bonsaiStepProb G pop I U Q = C(Q) * (∏ H ∈ Q, ST_0(H)) / ST_+(U)`. -/
theorem bonsaiStepProb_eq_formula [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pop : V → ℝ}
    {I : ℝ} (hpop : ∀ v, 0 < pop v) (hI : 0 < I) {U : Finset V}
    (hU : (G.induce (U : Set V)).Connected) {Q : Finset (Finset V)}
    (hQ : IsConnectedPartition G U Q) (hcard : 2 ≤ Q.card)
    (hmul : ∀ H ∈ Q, ∃ r : ℕ, 1 ≤ r ∧ regionPop pop H = (r : ℝ) * I) :
    bonsaiStepProb G pop I U Q =
      ((quotientSpanningTreeCount G Q hQ.pairwiseDisjoint : ℝ) *
        ∏ H ∈ Q, (unsplittableSpanningTreeCount G pop I H : ℝ)) /
        (splittableSpanningTreeCount G pop I U : ℝ) := by
  classical
  have hpos := splittableSpanningTreeCount_pos_of_partition hU hQ hcard hmul
  rw [bonsaiStepProb]
  simp only [hpos.ne', ite_false]
  have hfilt : (splittableSpanningTrees G pop I U).filter
        (fun T ↦ allValidCutsPartition pop I T = Q) =
      (inducedSpanningTrees G U).filter (fun T ↦ allValidCutsPartition pop I T = Q) := by
    ext T
    simp only [Finset.mem_filter, mem_splittableSpanningTrees, mem_inducedSpanningTrees]
    constructor
    · rintro ⟨⟨hT, _⟩, hEq⟩
      exact ⟨hT, hEq⟩
    · rintro ⟨hT, hEq⟩
      refine ⟨⟨hT, ?_⟩, hEq⟩
      have hcardPart := card_liftedComponentPartition_eq_card_add_one hT.2
        (validExactCutEdges_subset_edgeSet pop I T)
      rw [← allValidCutsPartition_eq, hEq] at hcardPart
      exact isSplittable_iff.mpr (Finset.card_pos.mp (by omega))
  rw [hfilt, card_allValidCutsPartition_eq hpop hI hQ hmul, Nat.cast_mul, Nat.cast_prod]

/-- Every part of a nontrivial connected partition `Q` (`2 ≤ Q.card`) of `U` has strictly smaller
cardinality than `U`. -/
theorem card_lt_of_mem_partition_of_two_le [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {Q : Finset (Finset V)} (hQ : IsConnectedPartition G U Q) (hcard : 2 ≤ Q.card)
    {H : Finset V} (hHQ : H ∈ Q) : H.card < U.card := by
  have hsub : H ⊆ U := hQ.subset_of_mem hHQ
  have hother : ∃ H' ∈ Q, H' ≠ H := by
    have hpos : 0 < (Q.erase H).card := by rw [Finset.card_erase_of_mem hHQ]; omega
    obtain ⟨H', hH'⟩ := Finset.card_pos.mp hpos
    exact ⟨H', (Finset.mem_erase.mp hH').2, (Finset.mem_erase.mp hH').1⟩
  obtain ⟨H', hH'Q, hne⟩ := hother
  obtain ⟨v, hvH'⟩ := hQ.nonempty H' hH'Q
  have hvU : v ∈ U := hQ.subset_of_mem hH'Q hvH'
  have hvNotH : v ∉ H := Finset.disjoint_left.mp (hQ.pairwiseDisjoint hH'Q hHQ hne) hvH'
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hvNotH (hEq ▸ hvU)⟩)

/-- Full recursive probability that Algorithm 1 (`alg:perfect-balance-1`, `GeneratePlan(U)`)
outputs the partition `P` of `U` (Section 4.1, lines 192–210). -/
noncomputable def bonsaiAllCutsProb [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ)
    (U : Finset V) (P : Finset (Finset V)) : ℝ := by
  classical
  exact if regionPop pop U = I then
    if P = {U} then 1 else 0
  else if splittableSpanningTreeCount G pop I U = 0 then
    0
  else
    (∑ T ∈ splittableSpanningTrees G pop I U,
      let Q := allValidCutsPartition pop I T
      if hQ : (∀ H ∈ Q, H.card < U.card) ∧ P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
        ∏ H ∈ Q.attach,
          have : H.1.card < U.card := hQ.1 H.1 H.2
          bonsaiAllCutsProb G pop I H.1 (P.filter fun D ↦ D ⊆ H.1)
      else 0) / (splittableSpanningTreeCount G pop I U : ℝ)
termination_by U.card

/-- Base case of `bonsaiAllCutsProb` on a single district (`regionPop pop U = I`). -/
theorem bonsaiAllCutsProb_of_regionPop_eq [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I : ℝ) {U : Finset V} (hU : regionPop pop U = I) (P : Finset (Finset V)) :
    bonsaiAllCutsProb G pop I U P = if P = {U} then 1 else 0 := by
  rw [bonsaiAllCutsProb]
  simp only [hU, ite_true]

/-- Recursive expansion of `bonsaiAllCutsProb` when `regionPop pop U ≠ I` and `ST_+(U) > 0`. -/
theorem bonsaiAllCutsProb_of_ne [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ)
    {U : Finset V} (hUne : regionPop pop U ≠ I)
    (hpos : 0 < splittableSpanningTreeCount G pop I U) (P : Finset (Finset V)) :
    bonsaiAllCutsProb G pop I U P =
      (∑ T ∈ splittableSpanningTrees G pop I U,
        let Q := allValidCutsPartition pop I T
        if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
          ∏ H ∈ Q, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
        else 0) / (splittableSpanningTreeCount G pop I U : ℝ) := by
  classical
  rw [bonsaiAllCutsProb]
  simp only [hUne, ite_false, hpos.ne']
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [mem_splittableSpanningTrees] at hT
  set Q := allValidCutsPartition pop I T
  have hQconn : IsConnectedPartition G U Q := isConnectedPartition_allValidCutsPartition hT.1.1
  have hQcard : 2 ≤ Q.card := by
    have hc := card_liftedComponentPartition_eq_card_add_one hT.1.2
      (validExactCutEdges_subset_edgeSet pop I T)
    rw [← allValidCutsPartition_eq] at hc
    have hne : 0 < (validExactCutEdges pop I T).card :=
      Finset.card_pos.mpr (isSplittable_iff.mp hT.2)
    change Q.card = (validExactCutEdges pop I T).card + 1 at hc
    omega
  have hlt : ∀ H ∈ Q, H.card < U.card := fun H hH ↦
    card_lt_of_mem_partition_of_two_le hQconn hQcard hH
  change (if hQ : (∀ H ∈ Q, H.card < U.card) ∧ P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
      ∏ H ∈ Q.attach, bonsaiAllCutsProb G pop I H.1 (P.filter fun D ↦ D ⊆ H.1) else 0) =
    if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
      ∏ H ∈ Q, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H) else 0
  split_ifs with h1 h2 h2
  · exact Finset.prod_attach Q fun H ↦ bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
  · exact False.elim (h2 ⟨h1.2.1, h1.2.2⟩)
  · exact False.elim (h1 ⟨hlt, h2.1, h2.2⟩)
  · rfl

end Algorithm1

/-! ### Algorithm 2 (Bonsai with Exact Balance) and Equivalence to Algorithm 1 -/

section Algorithm2

variable {V : Type*}

/-- An arbitrary (possibly randomized) strategy for choosing a valid cut edge of `T` whenever at
least one valid cut edge exists (Section 4.1, lines 252 and 262). -/
structure ExactCutSelector (V : Type*) [DecidableEq V] (pop : V → ℝ) (I : ℝ) where
  /-- Distribution over valid cut edges of `T`. -/
  choose : ∀ (U : Finset V) (T : SimpleGraph (U : Set V)),
    (validExactCutEdges pop I T).Nonempty → PMF (Sym2 (U : Set V))
  /-- Every edge in the support is a valid cut edge of `T`. -/
  support_subset : ∀ U T hne e, e ∈ (choose U T hne).support →
    e ∈ validExactCutEdges pop I T

/-- The probabilities assigned by an `ExactCutSelector` over `validExactCutEdges pop I T` sum
to `1`. -/
theorem ExactCutSelector.sum_toReal_eq_one [DecidableEq V] {pop : V → ℝ} {I : ℝ}
    (sel : ExactCutSelector V pop I) (U : Finset V) (T : SimpleGraph (U : Set V))
    (hne : (validExactCutEdges pop I T).Nonempty) :
    ∑ e ∈ validExactCutEdges pop I T, (sel.choose U T hne e).toReal = 1 := by
  have htsum : ∑' e : Sym2 (U : Set V), sel.choose U T hne e = 1 := (sel.choose U T hne).tsum_coe
  have hfin : ∑ e ∈ validExactCutEdges pop I T, sel.choose U T hne e = 1 := by
    rw [← htsum]
    symm
    refine tsum_eq_sum fun e he ↦ ?_
    by_contra hne0
    exact he (sel.support_subset U T hne e ((PMF.mem_support_iff _ _).mpr hne0))
  have hneTop : ∀ e ∈ validExactCutEdges pop I T, sel.choose U T hne e ≠ ⊤ :=
    fun e _ ↦ PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_sum hneTop, hfin, ENNReal.toReal_one]

/-- **Tree-Shattering Decomposition**: removing a single valid cut edge `e` from a spanning tree
`T` of `G[U]` (with `regionPop pop U = m * I`) splits `U` into two components `Q_e = {H₁, H₂}`
whose induced subtrees `T_H` have simultaneous valid-cut partitions forming a pairwise-disjoint
decomposition of `allValidCutsPartition pop I T`. -/
theorem allValidCutsPartition_eq_biUnion_of_single_cut [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} {I : ℝ} (hpop : ∀ v, 0 < pop v) (hI : 0 < I) {U : Finset V}
    {T : SimpleGraph (U : Set V)} (hT : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T)
    {m : ℕ} (hU : regionPop pop U = (m : ℝ) * I) {e : Sym2 (U : Set V)}
    (he : e ∈ validExactCutEdges pop I T) :
    let Q_e := liftedComponentPartition T {e}
    let hQ_e := isConnectedPartition_liftedComponentPartition hT.1 {e}
    allValidCutsPartition pop I T =
      Q_e.attach.biUnion fun H ↦
        allValidCutsPartition pop I (restrictTreeToPart (hQ_e.subset_of_mem H.2) T) := by
  classical
  intro Q_e hQ_e
  have hmulQe : ∀ H ∈ Q_e, ∃ r : ℕ, regionPop pop H = (r : ℝ) * I := by
    intro H hH
    obtain ⟨r, _, hr⟩ := regionPop_mul_of_mem_liftedComponentPartition_subset_valid hpop hI hT.2
      hU (Finset.singleton_subset_iff.mpr he) H (by simpa [Q_e] using hH)
    exact ⟨r, hr⟩
  set Vcut := validExactCutEdges pop I T
  have heV : e ∈ (Vcut : Set (Sym2 (U : Set V))) := he
  -- Two vertices in `U` are connected in `T.deleteEdges Vcut` iff they lie in the same `H ∈ Q_e`
  -- and are connected in `(T|_H).deleteEdges (validExactCutEdges T|_H)`.
  have hreach_iff : ∀ (H : Q_e) (x y : (H.1 : Set V)),
      let T_H := restrictTreeToPart (hQ_e.subset_of_mem H.2) T
      (T.deleteEdges (Vcut : Set _)).Reachable
          ⟨x.1, hQ_e.subset_of_mem H.2 x.2⟩ ⟨y.1, hQ_e.subset_of_mem H.2 y.2⟩ ↔
        (T_H.deleteEdges (validExactCutEdges pop I T_H : Set _)).Reachable x y := by
    intro H x y T_H
    have hHU := hQ_e.subset_of_mem H.2
    obtain ⟨cH, hcHEq⟩ := mem_liftedComponentPartition.mp H.2
    constructor
    · rintro ⟨w⟩
      have hwalk : ∀ {u v : (U : Set V)} (p : (T.deleteEdges (Vcut : Set _)).Walk u v)
          (hu : u.1 ∈ H.1) (hv : v.1 ∈ H.1),
          (T_H.deleteEdges (validExactCutEdges pop I T_H : Set _)).Reachable
            ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
        intro u v p
        induction p with
        | @nil u => intro hu hv; exact SimpleGraph.Reachable.refl _
        | @cons u z v huz tail ih =>
          intro hu hv
          have huzDel : (T.deleteEdges {e}).Adj u z :=
            SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr heV) huz
          have hzH : z.1 ∈ H.1 := by
            have huImg : u.1 ∈ (componentFinset (T.deleteEdges {e}) cH).image Subtype.val :=
              hcHEq.symm ▸ hu
            obtain ⟨u', hu', huEq⟩ := Finset.mem_image.mp huImg
            have huC : (T.deleteEdges {e}).connectedComponentMk u = cH :=
              (Subtype.ext huEq : u' = u) ▸ mem_componentFinset.mp hu'
            have hzC : (T.deleteEdges {e}).connectedComponentMk z = cH :=
              (SimpleGraph.ConnectedComponent.sound huzDel.reachable.symm).trans huC
            exact hcHEq ▸ Finset.mem_image.mpr ⟨z, mem_componentFinset.mpr hzC, rfl⟩
          have huzH : T_H.Adj ⟨u.1, hu⟩ ⟨z.1, hzH⟩ :=
            (restrictTreeToPart_adj hHU T _ _).mpr ((SimpleGraph.deleteEdges_adj).mp huz).1
          have huzNot : s((⟨u.1, hu⟩ : (H.1 : Set V)), ⟨z.1, hzH⟩) ∉
              (validExactCutEdges pop I T_H : Set _) := by
            intro hmem
            have hvalid := (isValidExactCutEdge_restrict_iff hpop hI hT.2 hmulQe H.2 hHU huzH).mp
              (mem_validExactCutEdges.mp hmem)
            exact ((SimpleGraph.deleteEdges_adj).mp huz).2 (mem_validExactCutEdges.mpr hvalid)
          have hadjH : (T_H.deleteEdges (validExactCutEdges pop I T_H : Set _)).Adj
              ⟨u.1, hu⟩ ⟨z.1, hzH⟩ := (SimpleGraph.deleteEdges_adj).mpr ⟨huzH, huzNot⟩
          exact hadjH.reachable.trans (ih hzH hv)
      exact hwalk w x.2 y.2
    · rintro ⟨w⟩
      let f : T_H.deleteEdges (validExactCutEdges pop I T_H : Set _) →g
          T.deleteEdges (Vcut : Set _) :=
        { toFun := fun z ↦ ⟨z.1, hHU z.2⟩
          map_rel' := fun {z₁ z₂} hz ↦ by
            rw [SimpleGraph.deleteEdges_adj] at hz ⊢
            have hzT : T.Adj ⟨z₁.1, hHU z₁.2⟩ ⟨z₂.1, hHU z₂.2⟩ :=
              (restrictTreeToPart_adj hHU T z₁ z₂).mp hz.1
            refine ⟨hzT, fun hmem ↦ hz.2 ?_⟩
            exact mem_validExactCutEdges.mpr
              ((isValidExactCutEdge_restrict_iff hpop hI hT.2 hmulQe H.2 hHU hz.1).mpr
                (mem_validExactCutEdges.mp hmem)) }
      exact ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  ext D
  rw [allValidCutsPartition_eq, mem_liftedComponentPartition, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := componentFinset_nonempty (T.deleteEdges (Vcut : Set _)) c
    obtain ⟨H, ⟨hHQ, hxH⟩, _⟩ := hQ_e.existsUnique_mem x.2
    have hHU := hQ_e.subset_of_mem hHQ
    set T_H := restrictTreeToPart hHU T
    set cH := (T_H.deleteEdges (validExactCutEdges pop I T_H : Set _)).connectedComponentMk
      ⟨x.1, hxH⟩
    refine ⟨⟨H, hHQ⟩, Finset.mem_attach _ _, ?_⟩
    rw [allValidCutsPartition_eq, mem_liftedComponentPartition]
    refine ⟨cH, ?_⟩
    ext v
    simp only [Finset.mem_image, mem_componentFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hrH : (T_H.deleteEdges (validExactCutEdges pop I T_H : Set _)).Reachable
          ⟨x.1, hxH⟩ y := (SimpleGraph.ConnectedComponent.exact hy).symm
      have hrT := (hreach_iff ⟨H, hHQ⟩ ⟨x.1, hxH⟩ y).mpr hrH
      exact ⟨⟨y.1, hHU y.2⟩,
        (SimpleGraph.ConnectedComponent.sound hrT.symm).trans (mem_componentFinset.mp hx), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hrT : (T.deleteEdges (Vcut : Set _)).Reachable x y :=
        SimpleGraph.ConnectedComponent.exact ((mem_componentFinset.mp hx).trans hy.symm)
      have hrQe : (T.deleteEdges {e}).Reachable x y :=
        hrT.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr heV))
      have hyH : y.1 ∈ H := by
        obtain ⟨c₀, hc₀Eq⟩ := mem_liftedComponentPartition.mp hHQ
        have hxImg : x.1 ∈ (componentFinset (T.deleteEdges {e}) c₀).image Subtype.val :=
          hc₀Eq.symm ▸ hxH
        obtain ⟨x', hx', hxEq⟩ := Finset.mem_image.mp hxImg
        have hxC : (T.deleteEdges {e}).connectedComponentMk x = c₀ :=
          (Subtype.ext hxEq : x' = x) ▸ mem_componentFinset.mp hx'
        exact hc₀Eq ▸ Finset.mem_image.mpr
          ⟨y, mem_componentFinset.mpr
            ((SimpleGraph.ConnectedComponent.sound hrQe.symm).trans hxC), rfl⟩
      have hrH := (hreach_iff ⟨H, hHQ⟩ ⟨x.1, hxH⟩ ⟨y.1, hyH⟩).mp hrT
      exact ⟨⟨y.1, hyH⟩, SimpleGraph.ConnectedComponent.sound hrH.symm, rfl⟩
  · rintro ⟨⟨H, hHQ⟩, _, hDmem⟩
    rw [allValidCutsPartition_eq, mem_liftedComponentPartition] at hDmem
    obtain ⟨cH, rfl⟩ := hDmem
    have hHU := hQ_e.subset_of_mem hHQ
    let T_H := restrictTreeToPart hHU T
    obtain ⟨x, hx⟩ := componentFinset_nonempty
      (T_H.deleteEdges (validExactCutEdges pop I T_H : Set _)) cH
    set c := (T.deleteEdges (Vcut : Set _)).connectedComponentMk ⟨x.1, hHU x.2⟩
    refine ⟨c, ?_⟩
    ext v
    simp only [Finset.mem_image, mem_componentFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hrT : (T.deleteEdges (Vcut : Set _)).Reachable ⟨x.1, hHU x.2⟩ y :=
        (SimpleGraph.ConnectedComponent.exact hy).symm
      have hrQe : (T.deleteEdges {e}).Reachable ⟨x.1, hHU x.2⟩ y :=
        hrT.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr heV))
      have hyH : y.1 ∈ H := by
        obtain ⟨c₀, hc₀Eq⟩ := mem_liftedComponentPartition.mp hHQ
        have hxImg : x.1 ∈ (componentFinset (T.deleteEdges {e}) c₀).image Subtype.val :=
          hc₀Eq.symm ▸ x.2
        obtain ⟨x', hx', hxEq⟩ := Finset.mem_image.mp hxImg
        have hxC : (T.deleteEdges {e}).connectedComponentMk ⟨x.1, hHU x.2⟩ = c₀ :=
          (Subtype.ext hxEq : x' = ⟨x.1, hHU x.2⟩) ▸ mem_componentFinset.mp hx'
        exact hc₀Eq ▸ Finset.mem_image.mpr
          ⟨y, mem_componentFinset.mpr
            ((SimpleGraph.ConnectedComponent.sound hrQe.symm).trans hxC), rfl⟩
      have hrH := (hreach_iff ⟨H, hHQ⟩ x ⟨y.1, hyH⟩).mp hrT
      exact ⟨⟨y.1, hyH⟩,
        (SimpleGraph.ConnectedComponent.sound hrH.symm).trans (mem_componentFinset.mp hx), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hrH : (T_H.deleteEdges (validExactCutEdges pop I T_H : Set _)).Reachable x y :=
        SimpleGraph.ConnectedComponent.exact ((mem_componentFinset.mp hx).trans hy.symm)
      have hrT := (hreach_iff ⟨H, hHQ⟩ x y).mpr hrH
      exact ⟨⟨y.1, hHU y.2⟩, SimpleGraph.ConnectedComponent.sound hrT.symm, rfl⟩

/-- Recursive probability that Algorithm 2 (`alg:perfect-balance-2`, `GeneratePlan(U, T)`)
with an arbitrary valid-cut-edge selector `sel` outputs partition `P` of `U` (Section 4.1,
lines 239–259). Uses termination measure `2 * U.card + (if IsSplittable pop I T then 0 else 1)`. -/
noncomputable def bonsaiSingleCutProb [DecidableEq V] {pop : V → ℝ} {I : ℝ}
    (sel : ExactCutSelector V pop I) (G : SimpleGraph V) (U : Finset V)
    (T : SimpleGraph (U : Set V)) (P : Finset (Finset V)) : ℝ := by
  classical
  exact if regionPop pop U = I then
    if P = {U} then 1 else 0
  else if hne : (validExactCutEdges pop I T).Nonempty then
    ∑ e ∈ validExactCutEdges pop I T,
      (sel.choose U T hne e).toReal *
        let Q_e := liftedComponentPartition T {e}
        if hQ : (∀ H ∈ Q_e, H.card < U.card) ∧ (∀ H ∈ Q_e, H ⊆ U) ∧
            P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_e, D ⊆ H then
          ∏ H ∈ Q_e.attach,
            have hlt : H.1.card < U.card := hQ.1 H.1 H.2
            have : 2 * H.1.card + (if (validExactCutEdges pop I
                (restrictTreeToPart (hQ.2.1 H.1 H.2) T)).Nonempty then 0 else 1) <
                2 * U.card + (if (validExactCutEdges pop I T).Nonempty then 0 else 1) := by
              simp only [hne, ite_true]; split_ifs <;> omega
            bonsaiSingleCutProb sel G H.1 (restrictTreeToPart (hQ.2.1 H.1 H.2) T)
              (P.filter fun D ↦ D ⊆ H.1)
        else 0
  else if splittableSpanningTreeCount G pop I U = 0 then
    0
  else
    (∑ T' ∈ (splittableSpanningTrees G pop I U).attach,
      have hne' : (validExactCutEdges pop I T'.1).Nonempty :=
        isSplittable_iff.mp (mem_splittableSpanningTrees.mp T'.2).2
      have : 2 * U.card + (if (validExactCutEdges pop I T'.1).Nonempty then 0 else 1) <
          2 * U.card + (if (validExactCutEdges pop I T).Nonempty then 0 else 1) := by
        simp only [hne', hne, ite_true, ite_false]; omega
      bonsaiSingleCutProb sel G U T'.1 P) / (splittableSpanningTreeCount G pop I U : ℝ)
termination_by 2 * U.card + (if (validExactCutEdges pop I T).Nonempty then 0 else 1)

/-- Top-level probability that Algorithm 2 (`alg:perfect-balance-2`, lines 232–235) outputs the
partition `P` of `G`: sample an initial uniform spanning tree `T` of `G` and invoke
`GeneratePlan(G, T)`. -/
noncomputable def bonsaiSingleCutTopProb [Fintype V] [DecidableEq V] {pop : V → ℝ} {k : ℕ}
    (sel : ExactCutSelector V pop (idealPop pop k)) (G : SimpleGraph V)
    (P : Finset (Finset V)) : ℝ :=
  if spanningTreeCount G = 0 then 0
  else
    (∑ T ∈ inducedSpanningTrees G Finset.univ,
      bonsaiSingleCutProb sel G Finset.univ T P) / (inducedSpanningTreeCount G Finset.univ : ℝ)

private lemma filter_subset_eq_of_subset [DecidableEq V] {P : Finset (Finset V)} {H K : Finset V}
    (hHK : H ⊆ K) :
    (P.filter fun D ↦ D ⊆ K).filter (fun D ↦ D ⊆ H) = P.filter (fun D ↦ D ⊆ H) := by
  ext D
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hD, _⟩, hDH⟩ ↦ ⟨hD, hDH⟩, fun ⟨hD, hDH⟩ ↦ ⟨⟨hD, hDH.trans hHK⟩, hDH⟩⟩

/-- **Core Invariant for Algorithm 1 = Algorithm 2**: for any valid-cut-edge selector `sel`, any
multi-district `U` with `regionPop pop U = m * I`, and any spanning tree `T` of `G[U]`:
- if `T` is splittable, `bonsaiSingleCutProb sel G U T P` equals the product of
  `bonsaiAllCutsProb` over all pieces `H ∈ allValidCutsPartition pop I T` (whenever that
  partition coarsens `P`, and `0` otherwise), completely independent of `sel`;
- if `T` is un-splittable, `bonsaiSingleCutProb sel G U T P = bonsaiAllCutsProb G pop I U P`. -/
theorem bonsaiSingleCutProb_eq_target [DecidableEq V] {G : SimpleGraph V} {pop : V → ℝ} {I : ℝ}
    (hpop : ∀ v, 0 < pop v) (hI : 0 < I) (sel : ExactCutSelector V pop I) :
    ∀ (n : ℕ) (U : Finset V) (T : SimpleGraph (U : Set V)) (P : Finset (Finset V)),
      2 * U.card + (if (validExactCutEdges pop I T).Nonempty then 0 else 1) = n →
      SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T →
      (∃ m : ℕ, 1 ≤ m ∧ regionPop pop U = (m : ℝ) * I) →
      bonsaiSingleCutProb sel G U T P =
        if regionPop pop U = I then
          if P = {U} then 1 else 0
        else if (validExactCutEdges pop I T).Nonempty then
          if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ allValidCutsPartition pop I T, D ⊆ H then
            ∏ H ∈ allValidCutsPartition pop I T,
              bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
          else 0
        else
          bonsaiAllCutsProb G pop I U P := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U T P hn hT ⟨m, hm1, hU⟩
    by_cases hUeq : regionPop pop U = I
    · rw [bonsaiSingleCutProb]; simp only [hUeq, ite_true]
    · by_cases hne : (validExactCutEdges pop I T).Nonempty
      · -- Case 1: `T` is splittable.
        rw [bonsaiSingleCutProb]
        simp only [hUeq, hne, ite_false, dite_true, ite_true]
        set Q_all := allValidCutsPartition pop I T
        let rhs : ℝ :=
          if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_all, D ⊆ H then
            ∏ H ∈ Q_all, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
          else 0
        -- Show every summand `e ∈ validExactCutEdges pop I T` has value `(sel e).toReal * rhs`.
        have hterm : ∀ e ∈ validExactCutEdges pop I T,
            (sel.choose U T hne e).toReal *
              (let Q_e := liftedComponentPartition T {e}
              if hQ : (∀ H ∈ Q_e, H.card < U.card) ∧ (∀ H ∈ Q_e, H ⊆ U) ∧
                  P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_e, D ⊆ H then
                ∏ H ∈ Q_e.attach,
                  bonsaiSingleCutProb sel G H.1 (restrictTreeToPart (hQ.2.1 H.1 H.2) T)
                    (P.filter fun D ↦ D ⊆ H.1)
              else 0) =
            (sel.choose U T hne e).toReal * rhs := by
          intro e he
          congr 1
          set Q_e := liftedComponentPartition T {e}
          have hQeConn : IsConnectedPartition G U Q_e :=
            isConnectedPartition_liftedComponentPartition hT.1 {e}
          have hQeCard : Q_e.card = 2 := by
            have hc := card_liftedComponentPartition_eq_card_add_one hT.2
              (S := {e}) (by simpa using validExactCutEdges_subset_edgeSet pop I T he)
            simpa [Q_e] using hc
          have hlt : ∀ K ∈ Q_e, K.card < U.card := fun K hK ↦
            card_lt_of_mem_partition_of_two_le hQeConn (by omega) hK
          have hsubU : ∀ K ∈ Q_e, K ⊆ U := fun K hK ↦ hQeConn.subset_of_mem hK
          have hbiUnionAll : Q_all = Q_e.attach.biUnion fun K ↦
              allValidCutsPartition pop I (restrictTreeToPart (hQeConn.subset_of_mem K.2) T) :=
            allValidCutsPartition_eq_biUnion_of_single_cut hpop hI hT hU he
          have hdisjAll : (Q_e.attach : Set Q_e).PairwiseDisjoint fun K ↦
              allValidCutsPartition pop I (restrictTreeToPart (hQeConn.subset_of_mem K.2) T) := by
            intro K₁ _ K₂ _ hneK
            rw [Function.onFun, Finset.disjoint_left]
            intro H hH₁ hH₂
            have hT₁ := isSpanningTree_restrictTreeToPart hT K₁.2 (hQeConn.subset_of_mem K₁.2)
            have hT₂ := isSpanningTree_restrictTreeToPart hT K₂.2 (hQeConn.subset_of_mem K₂.2)
            have hP₁ := isConnectedPartition_allValidCutsPartition (pop := pop) (I := I) hT₁.1
            have hP₂ := isConnectedPartition_allValidCutsPartition (pop := pop) (I := I) hT₂.1
            obtain ⟨v, hv⟩ := hP₁.nonempty H hH₁
            have hv₁ : v ∈ K₁.1 := hP₁.subset_of_mem hH₁ hv
            have hv₂ : v ∈ K₂.1 := hP₂.subset_of_mem hH₂ hv
            exact Finset.disjoint_left.mp
              (hQeConn.pairwiseDisjoint K₁.2 K₂.2 (fun h ↦ hneK (Subtype.ext h))) hv₁ hv₂
          have hmulQe : ∀ K ∈ Q_e, ∃ r : ℕ, 1 ≤ r ∧ regionPop pop K = (r : ℝ) * I :=
            fun K hK ↦ regionPop_mul_of_mem_liftedComponentPartition_subset_valid hpop hI hT.2
              hU (Finset.singleton_subset_iff.mpr he) K (by simpa [Q_e] using hK)
          -- Evaluate the IH for every `K ∈ Q_e`.
          have hpiece_eq : ∀ (K : Q_e),
              let T_K := restrictTreeToPart (hQeConn.subset_of_mem K.2) T
              let P_K := P.filter fun D ↦ D ⊆ K.1
              P_K.biUnion id = K.1 →
              bonsaiSingleCutProb sel G K.1 T_K P_K =
                if ∀ D ∈ P_K, ∃ H ∈ allValidCutsPartition pop I T_K, D ⊆ H then
                  ∏ H ∈ allValidCutsPartition pop I T_K,
                    bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
                else 0 := by
            intro K T_K P_K hPKbi
            have hTKspan := isSpanningTree_restrictTreeToPart hT K.2 (hQeConn.subset_of_mem K.2)
            have hKlt : 2 * K.1.card + (if (validExactCutEdges pop I T_K).Nonempty then 0 else 1) <
                n := by
              rw [← hn]
              simp only [hne, ite_true]
              have := hlt K.1 K.2
              split_ifs <;> omega
            rw [ih _ hKlt K.1 T_K P_K rfl hTKspan (hmulQe K.1 K.2)]
            by_cases hKeq : regionPop pop K.1 = I
            · -- Single district: `T_K` is unsplittable, `allValidCutsPartition T_K = {K}`.
              have hunspl : validExactCutEdges pop I T_K = ∅ :=
                isUnsplittable_iff.mp (isUnsplittable_of_regionPop_eq hpop hI hKeq hTKspan.2)
              have hpartK : allValidCutsPartition pop I T_K = {K.1} := by
                have hP_K := isConnectedPartition_allValidCutsPartition
                  (pop := pop) (I := I) hTKspan.1
                have hcard1 : (allValidCutsPartition pop I T_K).card = 1 := by
                  have hc := card_liftedComponentPartition_eq_card_add_one hTKspan.2
                    (validExactCutEdges_subset_edgeSet pop I T_K)
                  rw [← allValidCutsPartition_eq, hunspl, Finset.card_empty] at hc
                  exact hc
                obtain ⟨A, hAEq⟩ := Finset.card_eq_one.mp hcard1
                have hAK : A = K.1 := by
                  have hbi := hP_K.biUnion_eq
                  rw [hAEq, Finset.singleton_biUnion, id_eq] at hbi
                  exact hbi
                rw [hAEq, hAK]
              simp [hKeq, hpartK, P_K, bonsaiAllCutsProb_of_regionPop_eq G pop I hKeq]
            · simp only [hKeq, ite_false]
              by_cases hKne : (validExactCutEdges pop I T_K).Nonempty
              · simp only [hKne, ite_true]
                split_ifs with h1 h2 h2
                · refine Finset.prod_congr rfl fun H hH ↦ ?_
                  have hHK := (isConnectedPartition_allValidCutsPartition
                    (pop := pop) (I := I) hTKspan.1).subset_of_mem hH
                  rw [filter_subset_eq_of_subset hHK]
                · exact False.elim (h2 h1.2)
                · exact False.elim (h1 ⟨hPKbi, h2⟩)
                · rfl
              · simp only [hKne, ite_false]
                have hunspl : validExactCutEdges pop I T_K = ∅ :=
                  Finset.not_nonempty_iff_eq_empty.mp hKne
                have hpartK : allValidCutsPartition pop I T_K = {K.1} := by
                  have hP_K := isConnectedPartition_allValidCutsPartition
                    (pop := pop) (I := I) hTKspan.1
                  have hcard1 : (allValidCutsPartition pop I T_K).card = 1 := by
                    have hc := card_liftedComponentPartition_eq_card_add_one hTKspan.2
                      (validExactCutEdges_subset_edgeSet pop I T_K)
                    rw [← allValidCutsPartition_eq, hunspl, Finset.card_empty] at hc
                    exact hc
                  obtain ⟨A, hAEq⟩ := Finset.card_eq_one.mp hcard1
                  have hAK : A = K.1 := by
                    have hbi := hP_K.biUnion_eq
                    rw [hAEq, Finset.singleton_biUnion, id_eq] at hbi
                    exact hbi
                  rw [hAEq, hAK]
                have hallTrue : ∀ D ∈ P_K, ∃ H ∈ ({K.1} : Finset (Finset V)), D ⊆ H :=
                  fun D hD ↦ ⟨K.1, Finset.mem_singleton_self _, (Finset.mem_filter.mp hD).2⟩
                rw [hpartK]
                split_ifs
                rw [Finset.prod_singleton]
          -- Now compare the `if hQ` branch on the LHS with `rhs`.
          by_cases hCoarseAll : P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_all, D ⊆ H
          · have hCoarseQe : ∀ D ∈ P, ∃ K ∈ Q_e, D ⊆ K := by
              intro D hDP
              obtain ⟨H, hHall, hDH⟩ := hCoarseAll.2 D hDP
              rw [hbiUnionAll, Finset.mem_biUnion] at hHall
              obtain ⟨K, _, hHK⟩ := hHall
              have hTKspan := isSpanningTree_restrictTreeToPart hT K.2 (hQeConn.subset_of_mem K.2)
              have hHKsub := (isConnectedPartition_allValidCutsPartition
                (pop := pop) (I := I) hTKspan.1).subset_of_mem hHK
              exact ⟨K.1, K.2, hDH.trans hHKsub⟩
            have hQcond : (∀ H ∈ Q_e, H.card < U.card) ∧ (∀ H ∈ Q_e, H ⊆ U) ∧
                P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_e, D ⊆ H :=
              ⟨hlt, hsubU, hCoarseAll.1, hCoarseQe⟩
            have hrhs : rhs =
                ∏ H ∈ Q_all, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H) := by
              dsimp only [rhs]; split_ifs; rfl
            rw [hrhs]
            change (if hQ : (∀ H ∈ Q_e, H.card < U.card) ∧ (∀ H ∈ Q_e, H ⊆ U) ∧
                P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_e, D ⊆ H then
                ∏ H ∈ Q_e.attach, bonsaiSingleCutProb sel G H.1
                  (restrictTreeToPart (hQ.2.1 H.1 H.2) T) (P.filter fun D ↦ D ⊆ H.1)
              else 0) = _
            rw [dite_eq_left_of_eq_true (eq_true hQcond)]
            have hPKbi : ∀ K : Q_e, (P.filter fun D ↦ D ⊆ K.1).biUnion id = K.1 := by
              intro K
              ext v
              simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
              constructor
              · rintro ⟨D, ⟨_, hDK⟩, hvD⟩
                exact hDK hvD
              · intro hvK
                have hvU : v ∈ P.biUnion id := hCoarseAll.1.symm ▸ hQeConn.subset_of_mem K.2 hvK
                obtain ⟨D, hDP, hvD⟩ := Finset.mem_biUnion.mp hvU
                obtain ⟨K', hK'Q, hDK'⟩ := hCoarseQe D hDP
                have hKK' : K' = K.1 := by
                  by_contra hneKK'
                  exact Finset.disjoint_left.mp (hQeConn.pairwiseDisjoint hK'Q K.2 hneKK')
                    (hDK' hvD) hvK
                exact ⟨D, ⟨hDP, hKK' ▸ hDK'⟩, hvD⟩
            have hKCoarse : ∀ K : Q_e, ∀ D ∈ P.filter (fun D ↦ D ⊆ K.1),
                ∃ H ∈ allValidCutsPartition pop I
                  (restrictTreeToPart (hQeConn.subset_of_mem K.2) T), D ⊆ H := by
              intro K D hD
              rw [Finset.mem_filter] at hD
              obtain ⟨H, hHall, hDH⟩ := hCoarseAll.2 D hD.1
              rw [hbiUnionAll, Finset.mem_biUnion] at hHall
              obtain ⟨K', _, hHK'⟩ := hHall
              by_cases hDne : D.Nonempty
              · obtain ⟨v, hvD⟩ := hDne
                have hTK' := isSpanningTree_restrictTreeToPart hT K'.2 (hQeConn.subset_of_mem K'.2)
                have hvK' : v ∈ K'.1 :=
                  (isConnectedPartition_allValidCutsPartition
                    (pop := pop) (I := I) hTK'.1).subset_of_mem hHK' (hDH hvD)
                have hEqK : K' = K := by
                  apply Subtype.ext
                  by_contra hneK
                  exact Finset.disjoint_left.mp (hQeConn.pairwiseDisjoint K'.2 K.2 hneK)
                    hvK' (hD.2 hvD)
                exact ⟨H, hEqK ▸ hHK', hDH⟩
              · rw [Finset.not_nonempty_iff_eq_empty] at hDne
                subst hDne
                have hTK := isSpanningTree_restrictTreeToPart hT K.2 (hQeConn.subset_of_mem K.2)
                have hPK := isConnectedPartition_allValidCutsPartition (pop := pop) (I := I) hTK.1
                obtain ⟨v, hvK⟩ := hQeConn.nonempty K.1 K.2
                obtain ⟨H₀, ⟨hH₀, _⟩, _⟩ := hPK.existsUnique_mem hvK
                exact ⟨H₀, hH₀, Finset.empty_subset _⟩
            calc
              ∏ K ∈ Q_e.attach,
                  bonsaiSingleCutProb sel G K.1 (restrictTreeToPart (hQcond.2.1 K.1 K.2) T)
                    (P.filter fun D ↦ D ⊆ K.1)
                = ∏ K ∈ Q_e.attach,
                    ∏ H ∈ allValidCutsPartition pop I
                      (restrictTreeToPart (hQeConn.subset_of_mem K.2) T),
                      bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H) := by
                  refine Finset.prod_congr rfl fun K _ ↦ ?_
                  rw [hpiece_eq K (hPKbi K), ite_eq_left_of_eq_true _ _ (eq_true (hKCoarse K))]
              _ = ∏ H ∈ Q_all, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H) := by
                  rw [hbiUnionAll, Finset.prod_biUnion (fun a ha b hb h ↦ hdisjAll ha hb h)]
          · have hrhs : rhs = 0 := by dsimp only [rhs]; split_ifs; rfl
            rw [hrhs]
            change (if hQ : (∀ H ∈ Q_e, H.card < U.card) ∧ (∀ H ∈ Q_e, H ⊆ U) ∧
                P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_e, D ⊆ H then
                ∏ H ∈ Q_e.attach, bonsaiSingleCutProb sel G H.1
                  (restrictTreeToPart (hQ.2.1 H.1 H.2) T) (P.filter fun D ↦ D ⊆ H.1)
              else 0) = 0
            split_ifs with hQcond
            · -- `Q_e` coarsens `P`, so some `K ∈ Q_e` fails coarsening by `allValidCutsPartition`.
              have hPKbi : ∀ K : Q_e, (P.filter fun D ↦ D ⊆ K.1).biUnion id = K.1 := by
                intro K
                ext v
                simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
                constructor
                · rintro ⟨D, ⟨_, hDK⟩, hvD⟩
                  exact hDK hvD
                · intro hvK
                  have hvU : v ∈ P.biUnion id := hQcond.2.2.1.symm ▸ hQeConn.subset_of_mem K.2 hvK
                  obtain ⟨D, hDP, hvD⟩ := Finset.mem_biUnion.mp hvU
                  obtain ⟨K', hK'Q, hDK'⟩ := hQcond.2.2.2 D hDP
                  have hKK' : K' = K.1 := by
                    by_contra hneKK'
                    exact Finset.disjoint_left.mp (hQeConn.pairwiseDisjoint hK'Q K.2 hneKK')
                      (hDK' hvD) hvK
                  exact ⟨D, ⟨hDP, hKK' ▸ hDK'⟩, hvD⟩
              have hfail : ∃ K : Q_e, ¬ ∀ D ∈ P.filter (fun D ↦ D ⊆ K.1),
                  ∃ H ∈ allValidCutsPartition pop I
                    (restrictTreeToPart (hQeConn.subset_of_mem K.2) T), D ⊆ H := by
                by_contra hall
                push Not at hall
                apply hCoarseAll
                refine ⟨hQcond.2.2.1, fun D hDP ↦ ?_⟩
                obtain ⟨K, hKQ, hDK⟩ := hQcond.2.2.2 D hDP
                obtain ⟨H, hHK, hDH⟩ := hall ⟨K, hKQ⟩ D (Finset.mem_filter.mpr ⟨hDP, hDK⟩)
                exact ⟨H,
                  hbiUnionAll ▸ Finset.mem_biUnion.mpr ⟨⟨K, hKQ⟩, Finset.mem_attach _ _, hHK⟩,
                  hDH⟩
              obtain ⟨K₀, hK₀⟩ := hfail
              refine Finset.prod_eq_zero (Finset.mem_attach Q_e K₀) ?_
              rw [hpiece_eq K₀ (hPKbi K₀)]
              simp only [hK₀, ite_false]
            · rfl
        calc
          ∑ e ∈ validExactCutEdges pop I T,
              (sel.choose U T hne e).toReal *
                (let Q_e := liftedComponentPartition T {e}
                if hQ : (∀ H ∈ Q_e, H.card < U.card) ∧ (∀ H ∈ Q_e, H ⊆ U) ∧
                    P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q_e, D ⊆ H then
                  ∏ H ∈ Q_e.attach,
                    bonsaiSingleCutProb sel G H.1 (restrictTreeToPart (hQ.2.1 H.1 H.2) T)
                      (P.filter fun D ↦ D ⊆ H.1)
                else 0)
            = ∑ e ∈ validExactCutEdges pop I T, (sel.choose U T hne e).toReal * rhs :=
                Finset.sum_congr rfl hterm
          _ = (∑ e ∈ validExactCutEdges pop I T, (sel.choose U T hne e).toReal) * rhs := by
                rw [Finset.sum_mul]
          _ = rhs := by rw [sel.sum_toReal_eq_one U T hne, one_mul]
      · -- Case 2: `T` is un-splittable.
        rw [bonsaiSingleCutProb]
        simp only [hUeq, hne, ite_false, dite_false]
        by_cases h0 : splittableSpanningTreeCount G pop I U = 0
        · rw [bonsaiAllCutsProb]; simp only [hUeq, h0, ite_false, ite_true]
        · have hpos : 0 < splittableSpanningTreeCount G pop I U := Nat.pos_of_ne_zero h0
          simp only [h0, ite_false]
          rw [bonsaiAllCutsProb_of_ne G pop I hUeq hpos P]
          congr 1
          rw [← Finset.sum_attach (splittableSpanningTrees G pop I U) fun T' ↦
            let Q := allValidCutsPartition pop I T'
            if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
              ∏ H ∈ Q, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
            else 0]
          refine Finset.sum_congr rfl fun T' _ ↦ ?_
          have hT'mem := mem_splittableSpanningTrees.mp T'.2
          have hT'ne : (validExactCutEdges pop I T'.1).Nonempty := isSplittable_iff.mp hT'mem.2
          have hlt' : 2 * U.card + (if (validExactCutEdges pop I T'.1).Nonempty then 0 else 1) <
              n := by
            rw [← hn]
            simp only [hT'ne, hne, ite_true, ite_false]
            omega
          rw [ih _ hlt' U T'.1 P rfl hT'mem.1 ⟨m, hm1, hU⟩]
          simp only [hUeq, hT'ne, ite_false, ite_true]

/-- **Equivalence of Algorithm 1 and Algorithm 2 (Section 4.1, lines 215, 262, 268)**:
for any connected finite graph `G` with positive node populations, `k ≥ 1`, and ANY valid-cut-edge
selection strategy `sel` (deterministic or randomized), Algorithm 2 (`alg:perfect-balance-2`)
generates every partition `P` with the exact same probability as Algorithm 1
(`alg:perfect-balance-1`). -/
theorem bonsaiSingleCutTopProb_eq_bonsaiAllCutsProb [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {pop : V → ℝ} (hpop : ∀ v, 0 < pop v)
    {k : ℕ} (hk : 1 ≤ k) (sel : ExactCutSelector V pop (idealPop pop k))
    (P : Finset (Finset V)) :
    bonsaiSingleCutTopProb sel G P =
      bonsaiAllCutsProb G pop (idealPop pop k) Finset.univ P := by
  classical
  have : Nonempty V := hG.nonempty
  have hI : 0 < idealPop pop k := idealPop_pos hpop hk
  have hU : regionPop pop (Finset.univ : Finset V) = (k : ℝ) * idealPop pop k :=
    (mul_idealPop_eq_total pop (by omega)).symm
  have hSTpos : 0 < spanningTreeCount G := spanningTreeCount_pos hG
  have hUconn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    rw [← liftToUniv_eq_induce]
    exact (liftToUnivIso G).connected_iff.mp hG
  have hIndPos : 0 < inducedSpanningTreeCount G Finset.univ := inducedSpanningTreeCount_pos hUconn
  rw [bonsaiSingleCutTopProb]
  simp only [hSTpos.ne', ite_false]
  -- Partition `inducedSpanningTrees G Finset.univ` into unsplittable and splittable trees.
  have hdisj : Disjoint (unsplittableSpanningTrees G pop (idealPop pop k) Finset.univ)
      (splittableSpanningTrees G pop (idealPop pop k) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro T h0 hp
    rw [mem_unsplittableSpanningTrees, isUnsplittable_iff] at h0
    rw [mem_splittableSpanningTrees, isSplittable_iff] at hp
    exact Finset.not_nonempty_empty (h0.2 ▸ hp.2)
  have hunion : unsplittableSpanningTrees G pop (idealPop pop k) Finset.univ ∪
      splittableSpanningTrees G pop (idealPop pop k) Finset.univ =
      inducedSpanningTrees G Finset.univ := by
    ext T
    simp only [Finset.mem_union, mem_unsplittableSpanningTrees, mem_splittableSpanningTrees,
      mem_inducedSpanningTrees, isUnsplittable_iff, isSplittable_iff, Finset.nonempty_iff_ne_empty]
    tauto
  rw [← hunion, Finset.sum_union hdisj]
  -- Evaluate the unsplittable sum.
  have hsum0 : ∑ T ∈ unsplittableSpanningTrees G pop (idealPop pop k) Finset.univ,
      bonsaiSingleCutProb sel G Finset.univ T P =
      (unsplittableSpanningTreeCount G pop (idealPop pop k) Finset.univ : ℝ) *
        bonsaiAllCutsProb G pop (idealPop pop k) Finset.univ P := by
    have hconst : ∀ T ∈ unsplittableSpanningTrees G pop (idealPop pop k) Finset.univ,
        bonsaiSingleCutProb sel G Finset.univ T P =
          bonsaiAllCutsProb G pop (idealPop pop k) Finset.univ P := by
      intro T hT
      rw [mem_unsplittableSpanningTrees] at hT
      have hnot : ¬ (validExactCutEdges pop (idealPop pop k) T).Nonempty :=
        Finset.not_nonempty_iff_eq_empty.mpr (isUnsplittable_iff.mp hT.2)
      rw [bonsaiSingleCutProb_eq_target hpop hI sel _ Finset.univ T P rfl hT.1 ⟨k, hk, hU⟩]
      by_cases hUeq : regionPop pop (Finset.univ : Finset V) = idealPop pop k
      · simp only [hUeq, ite_true, bonsaiAllCutsProb_of_regionPop_eq G pop (idealPop pop k) hUeq P]
      · simp only [hUeq, hnot, ite_false]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      unsplittableSpanningTreeCount_eq_card]
  -- Evaluate the splittable sum.
  have hsumPos : ∑ T ∈ splittableSpanningTrees G pop (idealPop pop k) Finset.univ,
      bonsaiSingleCutProb sel G Finset.univ T P =
      (splittableSpanningTreeCount G pop (idealPop pop k) Finset.univ : ℝ) *
        bonsaiAllCutsProb G pop (idealPop pop k) Finset.univ P := by
    by_cases hUeq : regionPop pop (Finset.univ : Finset V) = idealPop pop k
    · have hemp : splittableSpanningTrees G pop (idealPop pop k) Finset.univ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        rw [mem_splittableSpanningTrees, isSplittable_iff] at hT
        have hunspl := isUnsplittable_iff.mp (isUnsplittable_of_regionPop_eq hpop hI hUeq hT.1.2)
        exact Finset.not_nonempty_empty (hunspl ▸ hT.2)
      rw [splittableSpanningTreeCount_eq_card, hemp, Finset.sum_empty, Finset.card_empty,
        Nat.cast_zero, zero_mul]
    · by_cases h0 : splittableSpanningTreeCount G pop (idealPop pop k) Finset.univ = 0
      · have hemp : splittableSpanningTrees G pop (idealPop pop k) Finset.univ = ∅ := by
          rw [splittableSpanningTreeCount_eq_card] at h0
          exact Finset.card_eq_zero.mp h0
        rw [hemp, Finset.sum_empty, h0, Nat.cast_zero, zero_mul]
      · have hpos : 0 < splittableSpanningTreeCount G pop (idealPop pop k) Finset.univ :=
          Nat.pos_of_ne_zero h0
        rw [bonsaiAllCutsProb_of_ne G pop (idealPop pop k) hUeq hpos P,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [mem_splittableSpanningTrees] at hT
        have hTne : (validExactCutEdges pop (idealPop pop k) T).Nonempty :=
          isSplittable_iff.mp hT.2
        rw [bonsaiSingleCutProb_eq_target hpop hI sel _ Finset.univ T P rfl hT.1 ⟨k, hk, hU⟩]
        simp only [hUeq, hTne, ite_false, ite_true]
  rw [hsum0, hsumPos, ← add_mul, ← Nat.cast_add,
    ← inducedSpanningTreeCount_eq_unsplittable_add_splittable G pop (idealPop pop k) Finset.univ]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hIndPos.ne')

end Algorithm2

end Papers.arxiv_2603_18347
