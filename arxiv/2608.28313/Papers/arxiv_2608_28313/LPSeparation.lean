module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.MultiObjMinCut

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IP Correctness, Capacity Cut Identity, and Separation Oracle (Algorithm 1)

Formalizes Section 2 and the separation oracle of Section 2.1 of *Multi-tier Flexible Graph
Connectivity* (`arXiv:2608.28313`, `main.tex`, L171-372):

* **Lemma 2.1** (`lem:IP-correctness`, `main.tex`, L185-200): `k`-tier-IP (`eq:IP1`)
  formulates `k`-tier FGC (`isTierFGC_iff_indicator_isLPFeasible`).
* **Proposition 2.5** (`prop:capacitycut`, `main.tex`, L232-249): capacity cut identity
  `u_x(δ(R)) = ∑_i Q_i · x(δ_{T_i}(R))` (`capacityCutWeight_eq_sum`).
* **Lemma 2.6** (`lem:genknap`, `main.tex`, L253-305): polynomial-time separation over all
  `J ⊆ δ(R)` for a fixed cut `R` (`findViolatingJ`, `findViolatingJ_spec`).
* **Lemma 2.7** (`lem:gencapacitated`, `main.tex`, L308-344): capacity cut thresholds
  certifying violation (`u_x(δ(R)) < ∏ q_i`) and feasibility (`u_x(δ(R)) ≥ k ∏ q_i`,
  plus the `(1 + δ)`-relaxed threshold `(1 + δ) k ∏ q_i`).
* **Algorithm 1** (`alg:separation_oracle`, `main.tex`, L348-372): `alg1FindViolation` and
  its soundness, completeness, and polynomial cut-enumeration bound (`alg1FindViolation_spec`).
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section Lemma21AndProp25

/-- Congruence of `cutConstraintLHS` when two vectors agree on `G.edgeFinset`. -/
lemma cutConstraintLHS_congr {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) {x y : Sym2 V → ℝ}
    (hxy : ∀ e ∈ G.edgeFinset, x e = y e) (R : Finset V) (J : Finset (Sym2 V)) :
    cutConstraintLHS T Q x R J = cutConstraintLHS T Q y R J := by
  rw [cutConstraintLHS_eq_sum, cutConstraintLHS_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [edgeWeight_eq_sum, edgeWeight_eq_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' : e ∈ tierCutEdges T G.edgeFinset R i := Finset.sdiff_subset he
  rw [tierCutEdges_eq_cutEdges_inter] at he'
  exact hxy e (cutEdges_subset _ _ (Finset.mem_inter.mp he').1)

/-- **Lemma 2.1** (`lem:IP-correctness`, `main.tex`, L185-200): the integer program `k`-tier-IP
(`eq:IP1`) formulates `k`-tier FGC: an edge subset `F ⊆ E` is `(𝒯, 𝒬)`-FGC if and only if its
indicator vector `1_F` satisfies all constraints of `IsLPFeasible T Q`. -/
theorem isTierFGC_iff_indicator_isLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    IsTierFGC T Q F ↔ IsLPFeasible T Q (edgeIndicator F) := by
  rw [isTierFGC_iff, isLPFeasible_iff]
  constructor
  · rintro ⟨_, hsafe⟩
    refine ⟨fun e _ ↦ ?_, fun R hR J hJR ↦ ?_⟩
    · rw [edgeIndicator_apply]
      split_ifs <;> norm_num
    · rw [satisfiesCutConstraint_iff]
      by_cases hneg : ∃ i : Fin k, Q.req i ≤ (J ∩ T.tiers i).card
      · rcases hneg with ⟨i₀, hi₀⟩
        have hrhs0 : cutConstraintRHS T Q J = 0 := by
          rw [cutConstraintRHS_eq_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          apply posPart_eq_zero
          have : (Q.req i₀ : ℝ) ≤ ((J ∩ T.tiers i₀).card : ℝ) := by exact_mod_cast hi₀
          linarith
        rw [hrhs0]
        exact cutConstraintLHS_nonneg T Q (fun e _ ↦ by
          rw [edgeIndicator_apply]; split_ifs <;> norm_num) R J
      · push Not at hneg
        rcases (isSafeCut_iff).mp (hsafe R hR) with ⟨t, ht⟩
        have hterm_ge :
            posPart ((Q.req t : ℝ) - ((J ∩ T.tiers t).card : ℝ)) ≤
              edgeWeight (edgeIndicator F) (tierCutEdges T G.edgeFinset R t \ J) := by
          rw [edgeWeight_indicator]
          have hsub_eq :
              (tierCutEdges T G.edgeFinset R t \ J) ∩ F = tierCutEdges T F R t \ J := by
            ext e
            simp only [Finset.mem_inter, Finset.mem_sdiff, tierCutEdges_eq_cutEdges_inter,
              mem_cutEdges]
            exact ⟨fun ⟨⟨⟨⟨_, hcr⟩, heT⟩, hnJ⟩, heF⟩ ↦ ⟨⟨⟨heF, hcr⟩, heT⟩, hnJ⟩,
              fun ⟨⟨⟨heF, hcr⟩, heT⟩, hnJ⟩ ↦ ⟨⟨⟨⟨hF heF, hcr⟩, heT⟩, hnJ⟩, heF⟩⟩
          rw [hsub_eq]
          have hcard_le :
              (tierCutEdges T F R t).card ≤
                (tierCutEdges T F R t \ J).card + (J ∩ T.tiers t).card := by
            have h1 : tierCutEdges T F R t ⊆ (tierCutEdges T F R t \ J) ∪ (J ∩ T.tiers t) := by
              intro e he
              by_cases heJ : e ∈ J
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                  ⟨heJ, (Finset.mem_inter.mp (tierCutEdges_eq_cutEdges_inter T F R t ▸ he)).2⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, heJ⟩)
            exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
          have hpos_t : 0 ≤ (Q.req t : ℝ) - ((J ∩ T.tiers t).card : ℝ) := by
            have : ((J ∩ T.tiers t).card : ℝ) < (Q.req t : ℝ) := by exact_mod_cast hneg t
            linarith
          rw [posPart_eq_self hpos_t]
          have hnat : Q.req t ≤ (tierCutEdges T F R t \ J).card + (J ∩ T.tiers t).card :=
            ht.trans hcard_le
          have hreal :
              (Q.req t : ℝ) ≤ ((tierCutEdges T F R t \ J).card : ℝ) + ((J ∩ T.tiers t).card : ℝ) :=
            by exact_mod_cast hnat
          linarith
        have hprod_nonneg :
            0 ≤ ∏ j ∈ Finset.univ.erase t, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ)) :=
          Finset.prod_nonneg fun _ _ ↦ posPart_nonneg _
        calc
          cutConstraintRHS T Q J
              = (∏ j ∈ Finset.univ.erase t,
                    posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
                  posPart ((Q.req t : ℝ) - ((J ∩ T.tiers t).card : ℝ)) := by
                rw [cutConstraintRHS_eq_prod, mul_comm]
                exact (Finset.mul_prod_erase Finset.univ
                  (fun j : Fin k ↦ posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ)))
                  (Finset.mem_univ t)).symm
          _ ≤ (∏ j ∈ Finset.univ.erase t,
                    posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
                  edgeWeight (edgeIndicator F) (tierCutEdges T G.edgeFinset R t \ J) :=
                mul_le_mul_of_nonneg_left hterm_ge hprod_nonneg
          _ ≤ cutConstraintLHS T Q (edgeIndicator F) R J := by
                rw [cutConstraintLHS_eq_sum]
                refine Finset.single_le_sum (f := fun i : Fin k ↦
                  (∏ j ∈ Finset.univ.erase i,
                    posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
                    edgeWeight (edgeIndicator F) (tierCutEdges T G.edgeFinset R i \ J))
                  (fun i _ ↦ ?_) (Finset.mem_univ t)
                exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ posPart_nonneg _)
                  (edgeWeight_nonneg fun e _ ↦ by
                    rw [edgeIndicator_apply]; split_ifs <;> norm_num)
  · rintro ⟨_, hcut⟩
    refine ⟨hF, fun R hR ↦ ?_⟩
    by_contra hnot
    rw [isSafeCut_iff] at hnot
    push Not at hnot
    let J : Finset (Sym2 V) := cutEdges F R
    have hJR : J ⊆ cutEdges G.edgeFinset R := cutEdges_mono hF R
    have hsat := (satisfiesCutConstraint_iff).mp (hcut R hR J hJR)
    have hlhs0 : cutConstraintLHS T Q (edgeIndicator F) R J = 0 := by
      rw [cutConstraintLHS_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hw0 : edgeWeight (edgeIndicator F) (tierCutEdges T G.edgeFinset R i \ J) = 0 := by
        rw [edgeWeight_indicator]
        have hemp : (tierCutEdges T G.edgeFinset R i \ J) ∩ F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_inter.mp he with ⟨hsdiff, heF⟩
          rcases Finset.mem_sdiff.mp hsdiff with ⟨hetier, hnJ⟩
          have hecut := (Finset.mem_inter.mp
            (tierCutEdges_eq_cutEdges_inter T G.edgeFinset R i ▸ hetier)).1
          have hcr := (mem_cutEdges.mp hecut).2
          exact hnJ (mem_cutEdges.mpr ⟨heF, hcr⟩)
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      rw [hw0, mul_zero]
    have hrhs_pos : 0 < cutConstraintRHS T Q J := by
      rw [cutConstraintRHS_eq_prod]
      refine Finset.prod_pos fun i _ ↦ ?_
      have hcard_eq : J ∩ T.tiers i = tierCutEdges T F R i :=
        (tierCutEdges_eq_cutEdges_inter T F R i).symm
      rw [hcard_eq]
      have hlt : ((tierCutEdges T F R i).card : ℝ) < (Q.req i : ℝ) := by exact_mod_cast hnot i
      rw [posPart_eq_self (by linarith)]
      linarith
    linarith

/-- **Proposition 2.5** (`prop:capacitycut`, `main.tex`, L232-249): for every real edge vector `x`
and vertex subset `R`, the capacity cut weight equals `∑_i Q_i · x(δ_{T_i}(R))`. -/
theorem capacityCutWeight_eq_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (R : Finset V) :
    capacityCutWeight T Q x R =
      ∑ i : Fin k, tierReqProdExcept Q i * edgeWeight x (tierCutEdges T G.edgeFinset R i) := by
  rw [capacityCutWeight_eq, edgeWeight_eq_sum]
  calc
    ∑ e ∈ cutEdges G.edgeFinset R, capacityWeight T Q x e
        = ∑ e ∈ cutEdges G.edgeFinset R,
            ∑ i : Fin k, if e ∈ T.tiers i then tierReqProdExcept Q i * x e else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [capacityWeight_eq, Finset.sum_mul, Finset.sum_filter]
    _ = ∑ i : Fin k, ∑ e ∈ cutEdges G.edgeFinset R,
            if e ∈ T.tiers i then tierReqProdExcept Q i * x e else 0 := Finset.sum_comm
    _ = ∑ i : Fin k, tierReqProdExcept Q i * edgeWeight x (tierCutEdges T G.edgeFinset R i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edgeWeight_eq_sum, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext e
          simp only [Finset.mem_filter, tierCutEdges_eq_cutEdges_inter, Finset.mem_inter]

end Lemma21AndProp25

section Lemma26KnapsackSeparation

/-- Edges of slice cut `δ_{S_i}(R)` sorted in non-increasing order of `x_e`. -/
noncomputable def sortedSliceCut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (x : Sym2 V → ℝ)
    (R : Finset V) (i : Fin k) : List (Sym2 V) := by
  classical
  exact (sliceCutEdges T G.edgeFinset R i).toList.mergeSort (fun e₁ e₂ ↦ decide (x e₂ ≤ x e₁))

/-- Candidate slice-cardinality tuples `a : Fin k → ℕ` satisfying `a_i ≤ |δ_{S_i}(R)|` and
`∑_{m ≤ j} a_m < q_j` for all `j : Fin k` (`main.tex`, L276-282). -/
def validSliceTuples {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (R : Finset V) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun i : Fin k ↦ Finset.range (Q.req i))).filter fun a ↦
    (∀ i : Fin k, a i ≤ (sliceCutEdges T G.edgeFinset R i).card) ∧
      ∀ j : Fin k, (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m ≤ j), a m) < Q.req j

/-- The cardinality of `validSliceTuples` is at most `∏_i q_i` (`main.tex`, L282). -/
theorem card_validSliceTuples_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (R : Finset V) :
    (validSliceTuples T Q R).card ≤ ∏ i : Fin k, Q.req i := by
  calc
    (validSliceTuples T Q R).card
        ≤ (Fintype.piFinset (fun i : Fin k ↦ Finset.range (Q.req i))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
    _ = ∏ i : Fin k, (Finset.range (Q.req i)).card := Fintype.card_piFinset _
    _ = ∏ i : Fin k, Q.req i := by simp

/-- Candidate subset `J(a)` built by taking the `a_i` edges of largest `x_e` from each slice
`δ_{S_i}(R)` (`main.tex`, L304). -/
noncomputable def topEdgesForTuple {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (x : Sym2 V → ℝ)
    (R : Finset V) (a : Fin k → ℕ) : Finset (Sym2 V) :=
  Finset.univ.biUnion fun i : Fin k ↦ ((sortedSliceCut T x R i).take (a i)).toFinset

/-- Algorithm of **Lemma 2.6** (`lem:genknap`, `main.tex`, L253-305): searches all
`a ∈ validSliceTuples T Q R` for a top-edge subset `J(a) ⊆ δ(R)` violating constraint `(1)`. -/
noncomputable def findViolatingJ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (R : Finset V) : Option (Finset (Sym2 V)) := by
  classical
  exact
    match (validSliceTuples T Q R).toList.find? (fun a ↦
        let J := topEdgesForTuple T x R a
        decide (cutConstraintLHS T Q x R J < cutConstraintRHS T Q J)) with
    | none => none
    | some a => some (topEdgesForTuple T x R a)

private noncomputable def sortDescBy {α : Type*} (S : Finset α) (x : α → ℝ) : List α := by
  classical
  exact S.toList.mergeSort (fun u v ↦ decide (x v ≤ x u))

private lemma top_take_sum_ge {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ)
    (a : ℕ) (ha : a ≤ S.card) {J : Finset α} (hJS : J ⊆ S) (hJcard : J.card = a) :
    ∑ e ∈ J, x e ≤ ∑ e ∈ ((sortDescBy S x).take a).toFinset, x e := by
  classical
  set L := sortDescBy S x
  have hLdef : L = S.toList.mergeSort (fun u v ↦ decide (x v ≤ x u)) := rfl
  have hperm : L.Perm S.toList := hLdef ▸ List.mergeSort_perm _ _
  have hLnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList S)
  have hLlen : L.length = S.card := by rw [hperm.length_eq, Finset.length_toList]
  have hLmem : ∀ e, e ∈ L ↔ e ∈ S := fun e ↦ by rw [hperm.mem_iff, Finset.mem_toList]
  have hLsorted : L.Pairwise (fun u v ↦ x v ≤ x u) := by
    rw [hLdef]
    have hp := List.pairwise_mergeSort (le := fun u v ↦ decide (x v ≤ x u))
      (fun u v w h1 h2 ↦ decide_eq_true ((of_decide_eq_true h2).trans (of_decide_eq_true h1)))
      (fun u v ↦ by cases le_total (x u) (x v) <;> simp [*])
      S.toList
    exact hp.imp fun h ↦ of_decide_eq_true h
  let Top : Finset α := (L.take a).toFinset
  have hTop_card : Top.card = a := by
    rw [List.toFinset_card_of_nodup hLnd.take, List.length_take, hLlen, Nat.min_eq_left ha]
  have hTop_ge_drop : ∀ u ∈ Top, ∀ v ∈ J \ Top, x v ≤ x u := by
    intro u hu v hv
    have hu_take : u ∈ L.take a := List.mem_toFinset.mp hu
    obtain ⟨iu, hiu, hiu_eq⟩ := List.mem_iff_getElem.mp hu_take
    have hiu_a : iu < a := by
      have := List.length_take_le a L
      omega
    have hiu_L : iu < L.length := by omega
    rw [List.getElem_take] at hiu_eq
    have hvS : v ∈ S := hJS (Finset.mem_sdiff.mp hv).1
    have hvL : v ∈ L := (hLmem v).mpr hvS
    obtain ⟨iv, hiv_L, hiv_eq⟩ := List.mem_iff_getElem.mp hvL
    have hiv_ge : a ≤ iv := by
      by_contra hlt
      push Not at hlt
      have hv_take : v ∈ L.take a := by
        rw [List.mem_iff_getElem]
        refine ⟨iv, by rw [List.length_take]; omega, ?_⟩
        rw [List.getElem_take, hiv_eq]
      exact (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hv_take)
    have hlt_idx : iu < iv := lt_of_lt_of_le hiu_a hiv_ge
    have hpair := List.pairwise_iff_getElem.mp hLsorted iu iv hiu_L hiv_L hlt_idx
    simpa [hiu_eq, hiv_eq] using hpair
  have hdisj1 : Disjoint (J ∩ Top) (J \ Top) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (Top ∩ J) (Top \ J) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hU1 : (J ∩ Top) ∪ (J \ Top) = J := by ext e; simp
  have hU2 : (Top ∩ J) ∪ (Top \ J) = Top := by ext e; simp
  have hsplitJ : ∑ e ∈ J, x e = (∑ e ∈ J ∩ Top, x e) + ∑ e ∈ J \ Top, x e := by
    rw [← Finset.sum_union hdisj1, hU1]
  have hsplitTop : ∑ e ∈ Top, x e = (∑ e ∈ J ∩ Top, x e) + ∑ e ∈ Top \ J, x e := by
    rw [Finset.inter_comm, ← Finset.sum_union hdisj2, hU2]
  rw [hsplitJ, hsplitTop]
  have hcard_eq : (J \ Top).card = (Top \ J).card := by
    have h1 : (J ∩ Top).card + (J \ Top).card = J.card := by
      rw [← Finset.card_union_of_disjoint hdisj1, hU1]
    have h2 : (J ∩ Top).card + (Top \ J).card = Top.card := by
      rw [Finset.inter_comm, ← Finset.card_union_of_disjoint hdisj2, hU2]
    omega
  suffices hdiff : ∑ e ∈ J \ Top, x e ≤ ∑ e ∈ Top \ J, x e by linarith
  rcases (Top \ J).eq_empty_or_nonempty with hemp | hne
  · have hJemp : J \ Top = ∅ := by
      rw [← Finset.card_eq_zero, hcard_eq, hemp, Finset.card_empty]
    rw [hemp, hJemp]
  · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := Finset.exists_min_image (Top \ J) x hne
    have hle1 : ∑ e ∈ J \ Top, x e ≤ ((J \ Top).card : ℝ) * x u₀ := by
      calc
        ∑ e ∈ J \ Top, x e ≤ ∑ _e ∈ J \ Top, x u₀ :=
          Finset.sum_le_sum fun v hv ↦ hTop_ge_drop u₀ (Finset.mem_sdiff.mp hu₀_mem).1 v hv
        _ = ((J \ Top).card : ℝ) * x u₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle2 : ((Top \ J).card : ℝ) * x u₀ ≤ ∑ e ∈ Top \ J, x e := by
      calc
        ((Top \ J).card : ℝ) * x u₀ = ∑ _e ∈ Top \ J, x u₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ Top \ J, x e := Finset.sum_le_sum fun u hu ↦ hu₀_min u hu
    rw [hcard_eq] at hle1
    exact hle1.trans hle2

private lemma topEdgesForTuple_subset_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (x : Sym2 V → ℝ)
    (R : Finset V) (a : Fin k → ℕ) :
    topEdgesForTuple T x R a ⊆ cutEdges G.edgeFinset R := by
  classical
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
  have hperm : (sortedSliceCut T x R i).Perm (sliceCutEdges T G.edgeFinset R i).toList :=
    List.mergeSort_perm _ _
  have heL : e ∈ sortedSliceCut T x R i := List.mem_of_mem_take (List.mem_toFinset.mp hei)
  have heS : e ∈ sliceCutEdges T G.edgeFinset R i :=
    Finset.mem_toList.mp (hperm.mem_iff.mp heL)
  exact (Finset.mem_inter.mp (sliceCutEdges_eq_cutEdges_inter T _ R i ▸ heS)).1

private lemma topEdgesForTuple_inter_slice {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (x : Sym2 V → ℝ)
    (R : Finset V) (a : Fin k → ℕ) (i : Fin k) :
    topEdgesForTuple T x R a ∩ T.slice i = ((sortedSliceCut T x R i).take (a i)).toFinset := by
  classical
  ext e
  simp only [topEdgesForTuple, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hej⟩, heSi⟩
    have hperm : (sortedSliceCut T x R j).Perm (sliceCutEdges T G.edgeFinset R j).toList :=
      List.mergeSort_perm _ _
    have heSj : e ∈ T.slice j :=
      (Finset.mem_inter.mp (sliceCutEdges_eq_cutEdges_inter T _ R j ▸
        Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_take
          (List.mem_toFinset.mp hej))))).2
    have hij : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (T.slice_pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ i) hne) heSj heSi
    exact hij ▸ hej
  · intro hei
    have hperm : (sortedSliceCut T x R i).Perm (sliceCutEdges T G.edgeFinset R i).toList :=
      List.mergeSort_perm _ _
    have heSi : e ∈ T.slice i :=
      (Finset.mem_inter.mp (sliceCutEdges_eq_cutEdges_inter T _ R i ▸
        Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_take
          (List.mem_toFinset.mp hei))))).2
    exact ⟨⟨i, hei⟩, heSi⟩

private lemma cutConstraintLHS_eq_slice_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (R : Finset V) (J : Finset (Sym2 V)) :
    cutConstraintLHS T Q x R J =
      ∑ i : Fin k,
        (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m),
          ∏ j ∈ Finset.univ.erase m, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
        edgeWeight x (sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i)) := by
  let α : Fin k → ℝ := fun m ↦
    ∏ j ∈ Finset.univ.erase m, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))
  have htier_decomp : ∀ m : Fin k,
      edgeWeight x (tierCutEdges T G.edgeFinset R m \ J) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ m),
          edgeWeight x (sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i)) := by
    intro m
    have hset :
        tierCutEdges T G.edgeFinset R m \ J =
          (Finset.univ.filter (fun i : Fin k ↦ i ≤ m)).biUnion
            (fun i ↦ sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i)) := by
      ext e
      simp only [Finset.mem_sdiff, tierCutEdges_eq_cutEdges_inter, Finset.mem_inter,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        sliceCutEdges_eq_cutEdges_inter]
      rw [← T.biUnion_slice_le m]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hecut, ⟨i, him, heSi⟩⟩, hnJ⟩
        exact ⟨i, him, ⟨hecut, heSi⟩, fun h ↦ hnJ h.1⟩
      · rintro ⟨i, him, ⟨hecut, heSi⟩, hnJ⟩
        exact ⟨⟨hecut, ⟨i, him, heSi⟩⟩, fun hJ ↦ hnJ ⟨hJ, heSi⟩⟩
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ.filter (fun i : Fin k ↦ i ≤ m) : Finset (Fin k)) : Set (Fin k))
        (fun i ↦ sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i)) := by
      intro a _ b _ hab
      change Disjoint _ _
      refine Disjoint.mono (Finset.sdiff_subset.trans ?_) (Finset.sdiff_subset.trans ?_)
        (T.slice_pairwiseDisjoint (Set.mem_univ a) (Set.mem_univ b) hab)
      · rw [sliceCutEdges_eq_cutEdges_inter]; exact Finset.inter_subset_right
      · rw [sliceCutEdges_eq_cutEdges_inter]; exact Finset.inter_subset_right
    rw [edgeWeight_eq_sum, hset, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun _ _ ↦ (edgeWeight_eq_sum _ _).symm
  rw [cutConstraintLHS_eq_sum]
  calc
    ∑ m : Fin k, α m * edgeWeight x (tierCutEdges T G.edgeFinset R m \ J)
        = ∑ m : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ m),
            α m * edgeWeight x (sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [htier_decomp m, Finset.mul_sum]
    _ = ∑ m : Fin k, ∑ i : Fin k,
          if i ≤ m then
            α m * edgeWeight x (sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i))
          else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_filter _ _
    _ = ∑ i : Fin k, ∑ m : Fin k,
          if i ≤ m then
            α m * edgeWeight x (sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i))
          else 0 := Finset.sum_comm
    _ = ∑ i : Fin k, (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m), α m) *
          edgeWeight x (sliceCutEdges T G.edgeFinset R i \ (J ∩ T.slice i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_filter]

/-- **Lemma 2.6** (`lem:genknap`, `main.tex`, L253-305): for any non-negative `x` and cut `R`,
`findViolatingJ T Q x R` returns `some J` with `J ⊆ δ(R)` violating constraint `(1)` if and
only if such a subset exists, testing at most `∏_i q_i` tuples (`card_validSliceTuples_le`). -/
theorem findViolatingJ_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) {x : Sym2 V → ℝ}
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e) (R : Finset V) :
    (∀ J, findViolatingJ T Q x R = some J →
      J ⊆ cutEdges G.edgeFinset R ∧ ¬ SatisfiesCutConstraint T Q x R J) ∧
    (findViolatingJ T Q x R = none ↔
      ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
        SatisfiesCutConstraint T Q x R J) := by
  classical
  let pred : (Fin k → ℕ) → Bool := fun a ↦
    let J := topEdgesForTuple T x R a
    decide (cutConstraintLHS T Q x R J < cutConstraintRHS T Q J)
  have hsome : ∀ J, findViolatingJ T Q x R = some J →
      J ⊆ cutEdges G.edgeFinset R ∧ ¬ SatisfiesCutConstraint T Q x R J := by
    intro J hEq
    unfold findViolatingJ at hEq
    cases hf : (validSliceTuples T Q R).toList.find? pred with
    | none => simp [pred, hf] at hEq
    | some a =>
      simp only [pred, hf, Option.some.injEq] at hEq
      subst hEq
      have hpred : pred a = true := List.find?_some hf
      have hlt : cutConstraintLHS T Q x R (topEdgesForTuple T x R a) <
          cutConstraintRHS T Q (topEdgesForTuple T x R a) :=
        of_decide_eq_true hpred
      refine ⟨topEdgesForTuple_subset_cut T x R a, ?_⟩
      rw [satisfiesCutConstraint_iff]
      linarith
  refine ⟨hsome, ?_⟩
  constructor
  · intro hnone J hJR
    by_contra hviol
    rw [satisfiesCutConstraint_iff, not_le] at hviol
    have hlt_q : ∀ j : Fin k, (J ∩ T.tiers j).card < Q.req j := by
      intro j
      by_contra hge
      push Not at hge
      have hrhs0 : cutConstraintRHS T Q J = 0 := by
        rw [cutConstraintRHS_eq_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        apply posPart_eq_zero
        have : (Q.req j : ℝ) ≤ ((J ∩ T.tiers j).card : ℝ) := by exact_mod_cast hge
        linarith
      have hlhs0 := cutConstraintLHS_nonneg T Q hx R J
      linarith
    let a : Fin k → ℕ := fun i ↦ (J ∩ T.slice i).card
    have hcard_tier : ∀ j : Fin k,
        (J ∩ T.tiers j).card = ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m ≤ j), a m := by
      intro j
      have hset : J ∩ T.tiers j =
          (Finset.univ.filter (fun m : Fin k ↦ m ≤ j)).biUnion (fun m ↦ J ∩ T.slice m) := by
        rw [← T.biUnion_slice_le j, Finset.inter_biUnion]
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ.filter (fun m : Fin k ↦ m ≤ j) : Finset (Fin k)) : Set (Fin k))
          (fun m ↦ J ∩ T.slice m) := by
        intro u _ v _ huv
        change Disjoint _ _
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (T.slice_pairwiseDisjoint (Set.mem_univ u) (Set.mem_univ v) huv)
      rw [hset, Finset.card_biUnion hdisj]
    have ha_le_slice : ∀ i : Fin k, a i ≤ (sliceCutEdges T G.edgeFinset R i).card := fun i ↦ by
      refine Finset.card_le_card fun e he ↦ ?_
      rw [sliceCutEdges_eq_cutEdges_inter]
      rcases Finset.mem_inter.mp he with ⟨heJ, heSi⟩
      exact Finset.mem_inter.mpr ⟨hJR heJ, heSi⟩
    have ha_lt_q : ∀ i : Fin k, a i < Q.req i := fun i ↦ by
      have hsub : J ∩ T.slice i ⊆ J ∩ T.tiers i :=
        Finset.inter_subset_inter_left (T.slice_subset_tiers i)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hlt_q i)
    have ha_mem : a ∈ validSliceTuples T Q R := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (ha_lt_q i), ha_le_slice, fun j ↦ ?_⟩
      rw [← hcard_tier j]
      exact hlt_q j
    let Jstar := topEdgesForTuple T x R a
    have hJstar_slice_card : ∀ i : Fin k, (Jstar ∩ T.slice i).card = a i := by
      intro i
      rw [topEdgesForTuple_inter_slice]
      have hperm : (sortedSliceCut T x R i).Perm (sliceCutEdges T G.edgeFinset R i).toList :=
        List.mergeSort_perm _ _
      have hnd : (sortedSliceCut T x R i).Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
      rw [List.toFinset_card_of_nodup hnd.take, List.length_take, hperm.length_eq,
        Finset.length_toList, Nat.min_eq_left (ha_le_slice i)]
    have hJstar_tier_card : ∀ j : Fin k, (Jstar ∩ T.tiers j).card = (J ∩ T.tiers j).card := by
      intro j
      have hset : Jstar ∩ T.tiers j =
          (Finset.univ.filter (fun m : Fin k ↦ m ≤ j)).biUnion (fun m ↦ Jstar ∩ T.slice m) := by
        rw [← T.biUnion_slice_le j, Finset.inter_biUnion]
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ.filter (fun m : Fin k ↦ m ≤ j) : Finset (Fin k)) : Set (Fin k))
          (fun m ↦ Jstar ∩ T.slice m) := by
        intro u _ v _ huv
        change Disjoint _ _
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (T.slice_pairwiseDisjoint (Set.mem_univ u) (Set.mem_univ v) huv)
      rw [hset, Finset.card_biUnion hdisj, hcard_tier j]
      exact Finset.sum_congr rfl fun m _ ↦ hJstar_slice_card m
    have hrhs_eq : cutConstraintRHS T Q Jstar = cutConstraintRHS T Q J := by
      rw [cutConstraintRHS_eq_prod, cutConstraintRHS_eq_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hJstar_tier_card j]
    have hlhs_le : cutConstraintLHS T Q x R Jstar ≤ cutConstraintLHS T Q x R J := by
      rw [cutConstraintLHS_eq_slice_sum, cutConstraintLHS_eq_slice_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoeff_eq :
          (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m),
            ∏ j ∈ Finset.univ.erase m, posPart ((Q.req j : ℝ) - ((Jstar ∩ T.tiers j).card : ℝ))) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m),
            ∏ j ∈ Finset.univ.erase m, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) :=
        Finset.sum_congr rfl fun m _ ↦ Finset.prod_congr rfl fun j _ ↦ by rw [hJstar_tier_card j]
      rw [hcoeff_eq]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ posPart_nonneg _)
      have hJsub : J ∩ T.slice i ⊆ sliceCutEdges T G.edgeFinset R i := by
        intro e he
        rw [sliceCutEdges_eq_cutEdges_inter]
        rcases Finset.mem_inter.mp he with ⟨heJ, heSi⟩
        exact Finset.mem_inter.mpr ⟨hJR heJ, heSi⟩
      have hJstarsub : Jstar ∩ T.slice i ⊆ sliceCutEdges T G.edgeFinset R i := by
        intro e he
        rw [sliceCutEdges_eq_cutEdges_inter]
        rcases Finset.mem_inter.mp he with ⟨heJ, heSi⟩
        exact Finset.mem_inter.mpr ⟨topEdgesForTuple_subset_cut T x R a heJ, heSi⟩
      rw [edgeWeight_sdiff, edgeWeight_sdiff,
        Finset.inter_eq_right.mpr hJstarsub, Finset.inter_eq_right.mpr hJsub]
      have hge := top_take_sum_ge (sliceCutEdges T G.edgeFinset R i) x (a i) (ha_le_slice i)
        hJsub rfl
      rw [topEdgesForTuple_inter_slice, edgeWeight_eq_sum, edgeWeight_eq_sum, edgeWeight_eq_sum]
      have htop_ge : ∑ e ∈ J ∩ T.slice i, x e ≤
          ∑ e ∈ ((sortedSliceCut T x R i).take (a i)).toFinset, x e := by
        simpa [sortedSliceCut, sortDescBy] using hge
      linarith
    have hpred_a : pred a = true := decide_eq_true (lt_of_le_of_lt hlhs_le (hrhs_eq ▸ hviol))
    unfold findViolatingJ at hnone
    cases hf : (validSliceTuples T Q R).toList.find? pred with
    | some b => simp [pred, hf] at hnone
    | none =>
      have hfalse := List.find?_eq_none.mp hf a (Finset.mem_toList.mpr ha_mem)
      exact hfalse hpred_a
  · intro hall
    cases hf : findViolatingJ T Q x R with
    | none => rfl
    | some J =>
      rcases hsome J hf with ⟨hJR, hviol⟩
      exact absurd (hall J hJR) hviol

end Lemma26KnapsackSeparation

section Lemma27CapacityThresholds

/-- **Lemma 2.7, Part 1** (`lem:gencapacitated`, `main.tex`, L312): if
`u_x(δ(R)) < ∏_i q_i`, then `x` violates constraint `(1)` for `(J = ∅, R)`. -/
theorem violates_empty_of_capacityCutWeight_lt {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (x : Sym2 V → ℝ)
    (R : Finset V) (hlt : capacityCutWeight T Q x R < tierReqProd Q) :
    ¬ SatisfiesCutConstraint T Q x R ∅ := by
  rw [satisfiesCutConstraint_iff, cutConstraintLHS_empty, cutConstraintRHS_empty,
    ← capacityCutWeight_eq_sum]
  linarith

/-- Relaxed **Lemma 2.7, Part 2** (`lem:gencapacitated`, `main.tex`, L313) for `0 ≤ x ≤ 1 + δ`:
if `u_x(δ(R)) ≥ (1 + δ) · k · ∏_i q_i` (with `k > 0`, `δ ≥ 0`), then `x` satisfies constraint `(1)`
for every `J ⊆ δ(R)`. -/
theorem satisfiesCutConstraint_of_capacityCutWeight_ge_relaxed {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) {δ : ℝ} (hδ : 0 ≤ δ) {x : Sym2 V → ℝ}
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1 + δ) (R : Finset V)
    (hge : (1 + δ) * (k : ℝ) * tierReqProd Q ≤ capacityCutWeight T Q x R)
    {J : Finset (Sym2 V)} (hJR : J ⊆ cutEdges G.edgeFinset R) :
    SatisfiesCutConstraint T Q x R J := by
  rw [satisfiesCutConstraint_iff]
  by_cases hneg : ∃ i : Fin k, Q.req i ≤ (J ∩ T.tiers i).card
  · rcases hneg with ⟨i₀, hi₀⟩
    have hrhs0 : cutConstraintRHS T Q J = 0 := by
      rw [cutConstraintRHS_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      apply posPart_eq_zero
      have : (Q.req i₀ : ℝ) ≤ ((J ∩ T.tiers i₀).card : ℝ) := by exact_mod_cast hi₀
      linarith
    rw [hrhs0]
    exact cutConstraintLHS_nonneg T Q (fun e he ↦ (hx e he).1) R J
  · push Not at hneg
    have hex : ∃ m : Fin k, (1 + δ) * (Q.req m : ℝ) ≤
        edgeWeight x (tierCutEdges T G.edgeFinset R m) := by
      by_contra hall
      push Not at hall
      have hstrict :
          capacityCutWeight T Q x R < (1 + δ) * (k : ℝ) * tierReqProd Q := by
        rw [capacityCutWeight_eq_sum]
        have hlt_sum :
            ∑ i : Fin k, tierReqProdExcept Q i * edgeWeight x (tierCutEdges T G.edgeFinset R i) <
              ∑ i : Fin k, tierReqProdExcept Q i * ((1 + δ) * (Q.req i : ℝ)) := by
          have hpos_q : ∀ i : Fin k, 0 < Q.req i := fun i ↦ lt_of_le_of_lt (Nat.zero_le _) (hneg i)
          have hpos_Q : ∀ i : Fin k, 0 < tierReqProdExcept Q i := fun i ↦ by
            rw [tierReqProdExcept_eq_prod]
            exact Finset.prod_pos fun j _ ↦ by exact_mod_cast hpos_q j
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
          exact mul_lt_mul_of_pos_left (hall i) (hpos_Q i)
        have heq :
            ∑ i : Fin k, tierReqProdExcept Q i * ((1 + δ) * (Q.req i : ℝ)) =
              (1 + δ) * (k : ℝ) * tierReqProd Q := by
          calc
            ∑ i : Fin k, tierReqProdExcept Q i * ((1 + δ) * (Q.req i : ℝ))
                = ∑ _i : Fin k, (1 + δ) * tierReqProd Q := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [tierReqProd_eq_mul_except Q i]
                  ring
            _ = (1 + δ) * (k : ℝ) * tierReqProd Q := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
        linarith
      linarith
    rcases hex with ⟨m, hm⟩
    have hinter_eq : tierCutEdges T G.edgeFinset R m ∩ J = J ∩ T.tiers m := by
      ext e
      simp only [Finset.mem_inter, tierCutEdges_eq_cutEdges_inter]
      exact ⟨fun ⟨⟨_, heT⟩, heJ⟩ ↦ ⟨heJ, heT⟩, fun ⟨heJ, heT⟩ ↦ ⟨⟨hJR heJ, heT⟩, heJ⟩⟩
    have hJ_le : edgeWeight x (J ∩ T.tiers m) ≤ ((J ∩ T.tiers m).card : ℝ) * (1 + δ) :=
      edgeWeight_le_card_mul fun e he ↦
        (hx e (cutEdges_subset _ _ (hJR (Finset.mem_inter.mp he).1))).2
    have hpos_m : 0 ≤ (Q.req m : ℝ) - ((J ∩ T.tiers m).card : ℝ) := by
      have : ((J ∩ T.tiers m).card : ℝ) < (Q.req m : ℝ) := by exact_mod_cast hneg m
      linarith
    have hsdiff_ge :
        posPart ((Q.req m : ℝ) - ((J ∩ T.tiers m).card : ℝ)) ≤
          edgeWeight x (tierCutEdges T G.edgeFinset R m \ J) := by
      rw [posPart_eq_self hpos_m, edgeWeight_sdiff, hinter_eq]
      have h1 : (1 + δ) * ((Q.req m : ℝ) - ((J ∩ T.tiers m).card : ℝ)) ≤
          edgeWeight x (tierCutEdges T G.edgeFinset R m) - edgeWeight x (J ∩ T.tiers m) := by
        linarith
      have h2 : (Q.req m : ℝ) - ((J ∩ T.tiers m).card : ℝ) ≤
          (1 + δ) * ((Q.req m : ℝ) - ((J ∩ T.tiers m).card : ℝ)) := by nlinarith
      exact h2.trans h1
    have hprod_nonneg :
        0 ≤ ∏ j ∈ Finset.univ.erase m, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ)) :=
      Finset.prod_nonneg fun _ _ ↦ posPart_nonneg _
    calc
      cutConstraintRHS T Q J
          = (∏ j ∈ Finset.univ.erase m,
                posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
              posPart ((Q.req m : ℝ) - ((J ∩ T.tiers m).card : ℝ)) := by
            rw [cutConstraintRHS_eq_prod, mul_comm]
            exact (Finset.mul_prod_erase Finset.univ
              (fun j : Fin k ↦ posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ)))
              (Finset.mem_univ m)).symm
      _ ≤ (∏ j ∈ Finset.univ.erase m,
                posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
              edgeWeight x (tierCutEdges T G.edgeFinset R m \ J) :=
            mul_le_mul_of_nonneg_left hsdiff_ge hprod_nonneg
      _ ≤ cutConstraintLHS T Q x R J := by
            rw [cutConstraintLHS_eq_sum]
            refine Finset.single_le_sum (f := fun i : Fin k ↦
              (∏ j ∈ Finset.univ.erase i,
                posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
                edgeWeight x (tierCutEdges T G.edgeFinset R i \ J))
              (fun i _ ↦ ?_) (Finset.mem_univ m)
            refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ posPart_nonneg _)
              (edgeWeight_nonneg fun e he ↦ ?_)
            have he' : e ∈ tierCutEdges T G.edgeFinset R i := Finset.sdiff_subset he
            rw [tierCutEdges_eq_cutEdges_inter] at he'
            exact (hx e (cutEdges_subset _ _ (Finset.mem_inter.mp he').1)).1

/-- **Lemma 2.7, Part 2** (`lem:gencapacitated`, `main.tex`, L313): for `x ∈ [0, 1]^E` and
`k > 0`, if `u_x(δ(R)) ≥ k · ∏_i q_i`, then `x` satisfies constraint `(1)` for all `J ⊆ δ(R)`. -/
theorem satisfiesCutConstraint_of_capacityCutWeight_ge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) {x : Sym2 V → ℝ} (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1)
    (R : Finset V) (hge : (k : ℝ) * tierReqProd Q ≤ capacityCutWeight T Q x R)
    {J : Finset (Sym2 V)} (hJR : J ⊆ cutEdges G.edgeFinset R) :
    SatisfiesCutConstraint T Q x R J :=
  satisfiesCutConstraint_of_capacityCutWeight_ge_relaxed hk T Q le_rfl
    (fun e he ↦ ⟨(hx e he).1, by linarith [(hx e he).2]⟩) R (by linarith) hJR

end Lemma27CapacityThresholds

section Algorithm1

/-- **Algorithm 1** (`alg:separation_oracle`, `main.tex`, L348-366) generalized to box `[0, 1 + δ]`:
given `x` with `0 ≤ x ≤ 1 + δ`, computes the global min-cut `λ` of `(G, u_x)`. If `λ < ∏ q_i`,
returns `(∅, R*)`; otherwise enumerates all cuts with `u_x(δ(R)) ≤ (1 + δ) k ∏ q_i` and runs
`findViolatingJ` on each, returning either a violated `(J, R)` together with the number of
branch-and-bound nodes explored, or `none` certifying all cut constraints hold. -/
noncomputable def alg1FindViolation {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (δ : ℝ) (x : Sym2 V → ℝ) : Option (Finset (Sym2 V) × Finset V) × ℕ := by
  classical
  exact
    if hV : 2 ≤ Fintype.card V then
      let ux := capacityWeight T Q x
      let lam := globalMinCut G ux
      if lam < tierReqProd Q then
        let Rstar := Classical.choose (exists_cut_eq_globalMinCut G ux hV)
        (some (∅, Rstar), 0)
      else
        let res := enumApproxCuts G ux ((1 + δ) * (k : ℝ) * tierReqProd Q)
        let found := res.1.findSome? fun R ↦
          match findViolatingJ T Q x R with
          | none => none
          | some J => some (J, R)
        (found, res.2)
    else
      (none, 0)

/-- Correctness and polynomial complexity of **Algorithm 1** (`alg:separation_oracle`,
`main.tex`, L367-372):
1. Returns `none` iff `x` satisfies all cut constraints `(1)`.
2. Returns `some (J, R)` only for a genuine violation (`IsNonTrivialCut R`, `J ⊆ δ(R)`,
   `¬ SatisfiesCutConstraint T Q x R J`).
3. At `δ = 0` (`x ∈ [0, 1]^E`), explores at most `(2|V| + 1) · |V|^{2k} + 1` branch-and-bound
   nodes; for any `0 ≤ δ ≤ 1`, explores at most `(2|V| + 1) · |V|^{4k} + 1` nodes. -/
theorem alg1FindViolation_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {x : Sym2 V → ℝ} (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1 + δ) :
    let out := alg1FindViolation T Q δ x
    (∀ J R, out.1 = some (J, R) →
      IsNonTrivialCut R ∧ J ⊆ cutEdges G.edgeFinset R ∧ ¬ SatisfiesCutConstraint T Q x R J) ∧
    (out.1 = none ↔
      ∀ R : Finset V, IsNonTrivialCut R →
        ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
          SatisfiesCutConstraint T Q x R J) ∧
    out.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (4 * k) + 1 ∧
    (δ = 0 → out.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1) := by
  classical
  dsimp only
  unfold alg1FindViolation
  by_cases hV : 2 ≤ Fintype.card V
  · simp only [hV, ↓reduceDIte]
    by_cases hlt : globalMinCut G (capacityWeight T Q x) < tierReqProd Q
    · simp only [hlt, ↓reduceIte]
      set ux := capacityWeight T Q x
      set Rstar := Classical.choose (exists_cut_eq_globalMinCut G ux hV)
      have hRstar := Classical.choose_spec (exists_cut_eq_globalMinCut G ux hV)
      have hviol : ¬ SatisfiesCutConstraint T Q x Rstar ∅ := by
        apply violates_empty_of_capacityCutWeight_lt
        rw [capacityCutWeight_eq]
        exact hRstar.2.symm ▸ hlt
      refine ⟨?_, ?_, by omega, fun _ ↦ by omega⟩
      · intro J R hEq
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact ⟨hRstar.1, Finset.empty_subset _, hviol⟩
      · constructor
        · intro h; simp at h
        · intro hall
          exact absurd (hall Rstar hRstar.1 ∅ (Finset.empty_subset _)) hviol
    · simp only [hlt, ↓reduceIte]
      push Not at hlt
      set ux := capacityWeight T Q x
      set B := (1 + δ) * (k : ℝ) * tierReqProd Q
      set res := enumApproxCuts G ux B
      have hux_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ ux e :=
        fun e he ↦ capacityWeight_nonneg T Q (hx e he).1
      have hspec := enumApproxCuts_spec G hux_nonneg B
      have hlam_pos : 0 < globalMinCut G ux :=
        lt_of_lt_of_le (tierReqProd_pos_of_req_zero_pos Q hk hq0) hlt
      have hlen_bound : ∀ m : ℕ, 2 ≤ m → B ≤ ((m : ℝ) / 2) * globalMinCut G ux →
          res.1.length ≤ (Fintype.card V) ^ m := by
        intro m hm hBm
        have hsub : res.1.toFinset ⊆ approxMinCuts G ux (((m : ℝ) / 2) * globalMinCut G ux) := by
          intro R hR
          have hRm := (hspec.1 R).mp (List.mem_toFinset.mp hR)
          rw [mem_approxMinCuts]
          exact ⟨hRm.1, hRm.2.trans hBm⟩
        calc
          res.1.length = res.1.toFinset.card := (List.toFinset_card_of_nodup hspec.2.1).symm
          _ ≤ (approxMinCuts G ux (((m : ℝ) / 2) * globalMinCut G ux)).card :=
              Finset.card_le_card hsub
          _ ≤ (Fintype.card V) ^ m :=
              card_approxMinCuts_halfInt_le G hux_nonneg hlam_pos
                (fun R hR ↦ globalMinCut_le G ux hR) hm
      have hnodes4 : res.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (4 * k) + 1 := by
        have hB4 : B ≤ (((4 * k : ℕ) : ℝ) / 2) * globalMinCut G ux := by
          dsimp only [B]
          push_cast
          have hqnn : 0 ≤ tierReqProd Q := tierReqProd_nonneg Q
          have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          calc
            (1 + δ) * (k : ℝ) * tierReqProd Q
                ≤ (2 * (k : ℝ)) * tierReqProd Q :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hkpos) hqnn
            _ ≤ (2 * (k : ℝ)) * globalMinCut G ux :=
                mul_le_mul_of_nonneg_left hlt (by positivity)
            _ = 4 * (k : ℝ) / 2 * globalMinCut G ux := by ring
        have hlen := hlen_bound (4 * k) (by omega) hB4
        exact hspec.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) 1)
      have hnodes2 : δ = 0 → res.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1 := by
        intro hδ0'
        have hB2 : B ≤ (((2 * k : ℕ) : ℝ) / 2) * globalMinCut G ux := by
          dsimp only [B]
          subst hδ0'
          push_cast
          have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        have hlen := hlen_bound (2 * k) (by omega) hB2
        exact hspec.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) 1)
      have hsome : ∀ J R,
          (res.1.findSome? fun R' ↦
            match findViolatingJ T Q x R' with
            | none => none
            | some J' => some (J', R')) = some (J, R) →
          IsNonTrivialCut R ∧ J ⊆ cutEdges G.edgeFinset R ∧ ¬ SatisfiesCutConstraint T Q x R J := by
        intro J R hEq
        obtain ⟨R', hR'mem, hmatch⟩ := List.exists_of_findSome?_eq_some hEq
        cases hf : findViolatingJ T Q x R' with
        | none => simp [hf] at hmatch
        | some J' =>
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at hmatch
          rcases hmatch with ⟨rfl, rfl⟩
          have hR'nt := ((hspec.1 R').mp hR'mem).1
          have hJ' := (findViolatingJ_spec T Q (fun e he ↦ (hx e he).1) R').1 J' hf
          exact ⟨hR'nt, hJ'.1, hJ'.2⟩
      refine ⟨hsome, ?_, hnodes4, hnodes2⟩
      constructor
      · intro hnone R hR J hJR
        by_cases hcap : B ≤ capacityCutWeight T Q x R
        · exact satisfiesCutConstraint_of_capacityCutWeight_ge_relaxed hk T Q hδ0 hx R hcap hJR
        · push Not at hcap
          have hRmem : R ∈ res.1 :=
            (hspec.1 R).mpr ⟨hR, by rw [← capacityCutWeight_eq]; exact hcap.le⟩
          have hRnone : (match findViolatingJ T Q x R with
              | none => none
              | some J' => some (J', R)) = none :=
            List.findSome?_eq_none_iff.mp hnone R hRmem
          cases hf : findViolatingJ T Q x R with
          | some J' => simp [hf] at hRnone
          | none =>
            exact ((findViolatingJ_spec T Q (fun e he ↦ (hx e he).1) R).2.mp hf) J hJR
      · intro hall
        rw [List.findSome?_eq_none_iff]
        intro R hRmem
        have hRnt := ((hspec.1 R).mp hRmem).1
        have hnone : findViolatingJ T Q x R = none :=
          (findViolatingJ_spec T Q (fun e he ↦ (hx e he).1) R).2.mpr (hall R hRnt)
        simp [hnone]
  · simp only [hV, ↓reduceDIte]
    refine ⟨fun _ _ h ↦ by simp at h, ⟨fun _ R hR ↦ ?_, fun _ ↦ trivial⟩, by omega,
      fun _ ↦ by omega⟩
    have := (isNonTrivialCut_iff_card R).mp hR
    omega

end Algorithm1

end Papers.arxiv_2608_28313
