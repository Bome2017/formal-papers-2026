module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeEDDefs
public import Papers.arxiv_2602_15015.Clustering
public import Papers.arxiv_2602_15015.HeavyCut
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Correctness of Integer ED Metrics and Heavy Sweep-Cut Subroutines

This module bridges the basic exact-integer graph/metric subroutines and the heavy-vertex sweep-cut
subroutine from `PolyTimeEDDefs.lean` to the mathematical definitions on `indexedGraph k edges` with
normalized edge lengths `normEdgeLen k edges L` and node-weighting `natWeight (listWeight k A)`:

- List-to-finset metrics: `listToFinsetFin`, `edSubsetMass_eq`, `edRemCutSize_eq`, `edCutSize_eq`,
  `edTouchWeightInt_eq`, `edInBall_iff`, `edBall_eq`, `edBallMassAt_eq`.
- Heavy-vertex detection and sweep cut: `edHeavyVertex_some_spec`, `edHeavyVertex_none_spec`,
  `edDistToSetOpt_spec`, `edHeavySweepCut_spec` (via `heavy_component_sweep_cut_level`).
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

/-! ### List-to-Finset Bridge and Basic Metric Correspondences -/

section BasicBridge

/-- Finset of vertices in `Fin k` whose indices appear in a list `S : List ℕ`. -/
def listToFinsetFin (k : ℕ) (S : List ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun u => u.1 ∈ S

theorem mem_listToFinsetFin_iff {k : ℕ} {S : List ℕ} {u : Fin k} :
    u ∈ listToFinsetFin k S ↔ u.1 ∈ S := by
  simp [listToFinsetFin]

theorem listToFinsetFin_range (k : ℕ) : listToFinsetFin k (List.range k) = Finset.univ := by
  ext u
  simp [listToFinsetFin]

theorem listToFinsetFin_filter {k : ℕ} {S : List ℕ} (p : ℕ → Bool) :
    listToFinsetFin k (S.filter p) = (listToFinsetFin k S).filter fun u => p u.1 = true := by
  ext u
  simp [listToFinsetFin]

theorem card_listToFinsetFin {k : ℕ} {S : List ℕ} (hnd : S.Nodup) (hlt : ∀ u ∈ S, u < k) :
    #(listToFinsetFin k S) = S.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun u _ => u.1)
    (fun u hu => List.mem_toFinset.mpr (mem_listToFinsetFin_iff.mp hu))
    (fun _ _ _ _ h => Fin.ext h)
    (fun v hv => by
      have hvS : v ∈ S := List.mem_toFinset.mp hv
      exact ⟨⟨v, hlt v hvS⟩, mem_listToFinsetFin_iff.mpr hvS, rfl⟩)

theorem edSubsetMass_eq {k : ℕ} {A : List ℕ} {S : List ℕ}
    (hnd : S.Nodup) (hlt : ∀ u ∈ S, u < k) :
    (edSubsetMass A S : ℝ) =
      nodeWeightSum (natWeight (listWeight k A)) (listToFinsetFin k S) := by
  unfold edSubsetMass
  rw [nodeWeightSum_eq_sum]
  have hsum_nat : (S.map fun v => A.getD v 0).sum =
      ∑ u ∈ listToFinsetFin k S, listWeight k A u := by
    rw [← List.sum_toFinset _ hnd]
    symm
    refine Finset.sum_bij (fun u _ => u.1)
      (fun u hu => List.mem_toFinset.mpr (mem_listToFinsetFin_iff.mp hu))
      (fun _ _ _ _ h => Fin.ext h)
      (fun v hv => by
        have hvS : v ∈ S := List.mem_toFinset.mp hv
        exact ⟨⟨v, hlt v hvS⟩, mem_listToFinsetFin_iff.mpr hvS, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_nat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ => (natWeight_apply _ u).symm

theorem edRemCutSize_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {U S : List ℕ} (hsub : listToFinsetFin k S ⊆ listToFinsetFin k U) :
    edRemCutSize edges U S =
      remCutSize (indexedGraph k edges) (listToFinsetFin k U) (listToFinsetFin k S) := by
  rw [edRemCutSize_eq_length, remCutSize_eq_card_interedges]
  set pred : ℕ × ℕ → Bool := fun e =>
    edListMem U e.1 && edListMem U e.2 &&
      ((edListMem S e.1 && !edListMem S e.2) || (!edListMem S e.1 && edListMem S e.2))
  have hnd : (edges.filter pred).Nodup := hv.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun e he =>
      let hmem : e ∈ edges := (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      let hord := hv.mem_lt hmem
      let u : Fin k := ⟨e.1, lt_trans hord.1 hord.2⟩
      let v : Fin k := ⟨e.2, hord.2⟩
      if edListMem S e.1 then (u, v) else (v, u))
    ?_ ?_ ?_
  · intro e he
    have hfilt := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hmem : e ∈ edges := hfilt.1
    have hpred : pred e = true := hfilt.2
    have hord := hv.mem_lt hmem
    let u : Fin k := ⟨e.1, lt_trans hord.1 hord.2⟩
    let v : Fin k := ⟨e.2, hord.2⟩
    have hadj_uv : (indexedGraph k edges).Adj u v := by
      rw [indexedGraph_adj_iff]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega, Or.inl hmem⟩
    simp only [pred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      edListMem_iff, edListMem_false_iff] at hpred
    rcases hpred with ⟨⟨he1U, he2U⟩, ⟨he1S, he2nS⟩ | ⟨he1nS, he2S⟩⟩
    · have hcond : edListMem S e.1 = true := edListMem_iff.mpr he1S
      simp only [hcond, ↓reduceIte, SimpleGraph.mem_interedges_iff, Finset.mem_sdiff,
        mem_listToFinsetFin_iff]
      exact ⟨he1S, ⟨he2U, he2nS⟩, hadj_uv⟩
    · have hcond : edListMem S e.1 = false := edListMem_false_iff.mpr he1nS
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, SimpleGraph.mem_interedges_iff,
        Finset.mem_sdiff, mem_listToFinsetFin_iff]
      exact ⟨he2S, ⟨he1U, he1nS⟩, hadj_uv.symm⟩
  · intro e1 he1 e2 he2 heq
    have hm1 : e1 ∈ edges := (List.mem_filter.mp (List.mem_toFinset.mp he1)).1
    have hm2 : e2 ∈ edges := (List.mem_filter.mp (List.mem_toFinset.mp he2)).1
    have ho1 := hv.mem_lt hm1
    have ho2 := hv.mem_lt hm2
    by_cases h1 : edListMem S e1.1 = true <;> by_cases h2 : edListMem S e2.1 = true
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext heq.1 heq.2
    · simp only [h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
        Fin.mk.injEq] at heq
      omega
    · simp only [Bool.eq_false_iff.mpr h1, h2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
        Fin.mk.injEq] at heq
      omega
    · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true,
        ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
  · intro p hp
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_sdiff, mem_listToFinsetFin_iff] at hp
    rcases hp with ⟨hp1S, ⟨hp2U, hp2nS⟩, hadj⟩
    have hp1U : p.1.1 ∈ U := mem_listToFinsetFin_iff.mp (hsub (mem_listToFinsetFin_iff.mpr hp1S))
    rw [indexedGraph_adj_iff] at hadj
    rcases hadj with ⟨_, hmem | hmem⟩
    · refine ⟨(p.1.1, p.2.1), ?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_filter]
        refine ⟨hmem, ?_⟩
        simp only [pred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          edListMem_iff, edListMem_false_iff]
        exact ⟨⟨hp1U, hp2U⟩, Or.inl ⟨hp1S, hp2nS⟩⟩
      · have hc : edListMem S p.1.1 = true := edListMem_iff.mpr hp1S
        simp only [hc, ↓reduceIte]
    · refine ⟨(p.2.1, p.1.1), ?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_filter]
        refine ⟨hmem, ?_⟩
        simp only [pred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          edListMem_iff, edListMem_false_iff]
        exact ⟨⟨hp2U, hp1U⟩, Or.inr ⟨hp2nS, hp1S⟩⟩
      · have hc : edListMem S p.2.1 = false := edListMem_false_iff.mpr hp2nS
        simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem edCutSize_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges) (S : List ℕ) :
    edCutSize edges S = cutSize (indexedGraph k edges) (listToFinsetFin k S) := by
  have heq : edCutSize edges S = edRemCutSize edges (List.range k) S := by
    rw [edCutSize_eq_length, edRemCutSize_eq_length]
    congr 1
    apply List.filter_congr
    intro e he
    have hord := hv.mem_lt he
    have h1 : edListMem (List.range k) e.1 = true :=
      edListMem_iff.mpr (List.mem_range.mpr (lt_trans hord.1 hord.2))
    have h2 : edListMem (List.range k) e.2 = true :=
      edListMem_iff.mpr (List.mem_range.mpr hord.2)
    simp [h1, h2]
  rw [heq, edRemCutSize_eq hv (by rw [listToFinsetFin_range]; exact Finset.subset_univ _),
    listToFinsetFin_range, remCutSize_eq_card_interedges, cutSize_eq_card_interedges,
    Finset.sdiff_eq_inter_compl, Finset.univ_inter]

theorem edTouchWeightInt_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (U S : List ℕ) :
    (edTouchWeightInt edges L U S : ℝ) / (L.sum : ℝ) =
      touchWeight (indexedGraph k edges) (normEdgeLen k edges L)
        (listToFinsetFin k U) (listToFinsetFin k S) := by
  unfold edTouchWeightInt
  rw [touchWeight_eq_sum]
  set pred : ℕ → Bool := fun ei =>
    let e := edges.getD ei (0, 0)
    edListMem U e.1 && edListMem U e.2 && (edListMem S e.1 || edListMem S e.2)
  have hnd : ((List.range edges.length).filter pred).Nodup := List.nodup_range.filter _
  have hsum_nat :
      ((((List.range edges.length).filter pred).map fun ei => L.getD ei 0).sum : ℝ) =
      ∑ e ∈ touchedEdges (indexedGraph k edges) (listToFinsetFin k U) (listToFinsetFin k S),
        (unnormEdgeLen k edges L).len e := by
    rw [← List.sum_toFinset _ hnd, Nat.cast_sum]
    refine Finset.sum_bij
      (fun ei hei =>
        edgeSym2OfIdx hv ei (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hei)).1))
      ?_ ?_ ?_ ?_
    · intro ei hei
      have hf := List.mem_filter.mp (List.mem_toFinset.mp hei)
      have hlt : ei < edges.length := List.mem_range.mp hf.1
      have hord := hv.mem_lt (List.getElem_mem hlt)
      have hget : edges.getD ei (0, 0) = edges[ei] := List.getD_eq_getElem edges (0, 0) hlt
      have hpr := hf.2
      simp only [pred, hget, Bool.and_eq_true, Bool.or_eq_true, edListMem_iff] at hpr
      rw [mem_touchedEdges_iff, mem_edgesIn_iff]
      refine ⟨⟨edgeSym2OfIdx_mem_edgeFinset hv ei hlt, ?_⟩, ?_⟩
      · intro w hw
        rw [edgeSym2OfIdx_eq hv ei hlt (lt_trans hord.1 hord.2) hord.2, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact mem_listToFinsetFin_iff.mpr hpr.1.1
        · exact mem_listToFinsetFin_iff.mpr hpr.1.2
      · rw [edgeSym2OfIdx_eq hv ei hlt (lt_trans hord.1 hord.2) hord.2]
        rcases hpr.2 with hs1 | hs2
        · exact ⟨⟨edges[ei].1, lt_trans hord.1 hord.2⟩, Sym2.mem_mk_left _ _,
            mem_listToFinsetFin_iff.mpr hs1⟩
        · exact ⟨⟨edges[ei].2, hord.2⟩, Sym2.mem_mk_right _ _,
            mem_listToFinsetFin_iff.mpr hs2⟩
    · intro i hi j hj heq
      exact edgeSym2OfIdx_injective hv
        (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1)
        (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1) heq
    · intro e he
      rw [mem_touchedEdges_iff, mem_edgesIn_iff, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨⟨hadj, hUab⟩, ⟨w, hwe, hwS⟩⟩
        have haU : a.1 ∈ U := mem_listToFinsetFin_iff.mp (hUab a (Sym2.mem_mk_left a b))
        have hbU : b.1 ∈ U := mem_listToFinsetFin_iff.mp (hUab b (Sym2.mem_mk_right a b))
        have habS : a.1 ∈ S ∨ b.1 ∈ S := by
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact Or.inl (mem_listToFinsetFin_iff.mp hwS)
          · exact Or.inr (mem_listToFinsetFin_iff.mp hwS)
        rw [indexedGraph_adj_iff] at hadj
        rcases hadj.2 with hmem | hmem
        · let ei := edges.idxOf (a.1, b.1)
          have hei : ei < edges.length := List.idxOf_lt_length_of_mem hmem
          have hget : edges[ei] = (a.1, b.1) := List.getElem_idxOf hei
          have hgetD : edges.getD ei (0, 0) = (a.1, b.1) := by
            rw [List.getD_eq_getElem edges (0, 0) hei, hget]
          have hord := hv.mem_lt (List.getElem_mem hei)
          refine ⟨ei, ?_, ?_⟩
          · rw [List.mem_toFinset, List.mem_filter]
            refine ⟨List.mem_range.mpr hei, ?_⟩
            simp only [pred, hgetD, Bool.and_eq_true, Bool.or_eq_true, edListMem_iff]
            exact ⟨⟨haU, hbU⟩, habS⟩
          · rw [edgeSym2OfIdx_eq hv ei hei (lt_trans hord.1 hord.2) hord.2]
            have ha' : (⟨edges[ei].1, lt_trans hord.1 hord.2⟩ : Fin k) = a :=
              Fin.ext (congrArg Prod.fst hget)
            have hb' : (⟨edges[ei].2, hord.2⟩ : Fin k) = b :=
              Fin.ext (congrArg Prod.snd hget)
            rw [ha', hb']
        · let ei := edges.idxOf (b.1, a.1)
          have hei : ei < edges.length := List.idxOf_lt_length_of_mem hmem
          have hget : edges[ei] = (b.1, a.1) := List.getElem_idxOf hei
          have hgetD : edges.getD ei (0, 0) = (b.1, a.1) := by
            rw [List.getD_eq_getElem edges (0, 0) hei, hget]
          have hord := hv.mem_lt (List.getElem_mem hei)
          refine ⟨ei, ?_, ?_⟩
          · rw [List.mem_toFinset, List.mem_filter]
            refine ⟨List.mem_range.mpr hei, ?_⟩
            simp only [pred, hgetD, Bool.and_eq_true, Bool.or_eq_true, edListMem_iff]
            exact ⟨⟨hbU, haU⟩, habS.symm⟩
          · rw [edgeSym2OfIdx_eq hv ei hei (lt_trans hord.1 hord.2) hord.2]
            have hb' : (⟨edges[ei].1, lt_trans hord.1 hord.2⟩ : Fin k) = b :=
              Fin.ext (congrArg Prod.fst hget)
            have ha' : (⟨edges[ei].2, hord.2⟩ : Fin k) = a :=
              Fin.ext (congrArg Prod.snd hget)
            rw [hb', ha', Sym2.eq_swap]
    · intro ei hei
      exact (unnormEdgeLen_edgeSym2OfIdx hv L ei
        (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hei)).1)).symm
  rw [hsum_nat, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => (normEdgeLen_apply k edges L e).symm

theorem edInBall_iff {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL_sum : 0 < L.sum) {num den : ℕ} (hden : 0 < den) (x u : Fin k) :
    edInBall (allPairsDist k edges L) num den x.1 u.1 = true ↔
      weightedDist (indexedGraph k edges) (normEdgeLen k edges L) x u ≤
        ENNReal.ofReal ((num : ℝ) / ((den : ℝ) * (L.sum : ℝ))) := by
  rw [edInBall_eq_getD]
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
  cases hopt : ((allPairsDist k edges L).getD x.1 []).getD u.1 none with
  | none =>
    simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff]
    have hnot_reach : ¬(indexedGraph k edges).Reachable x u := by
      intro hr
      have hsome := (allPairsDist_getD hv L x u).mpr hr
      rw [hopt] at hsome; simp at hsome
    rw [weightedDist_eq_top_of_not_reachable _ hnot_reach]
    exact not_le.mpr ENNReal.ofReal_lt_top
  | some d =>
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
    have hreach : (indexedGraph k edges).Reachable x u :=
      (allPairsDist_getD hv L x u).mp (by rw [hopt]; rfl)
    have hd_unnorm := allPairsDist_eq_some hv L hopt
    have hd_norm : weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) x u =
        (d : ℝ) / (L.sum : ℝ) := by
      rw [weightedDistReal_normEdgeLen k edges L hL_sum x u, ← hd_unnorm]
    have hne_top : weightedDist (indexedGraph k edges) (normEdgeLen k edges L) x u ≠ ⊤ :=
      (weightedDist_ne_top_iff_reachable _ _ _ _).mpr hreach
    have hdist_eq : weightedDist (indexedGraph k edges) (normEdgeLen k edges L) x u =
        ENNReal.ofReal ((d : ℝ) / (L.sum : ℝ)) := by
      rw [← ENNReal.ofReal_toReal hne_top, ← weightedDistReal_eq_toReal, hd_norm]
    rw [hdist_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    constructor
    · intro hle
      have hleR : (den : ℝ) * (d : ℝ) ≤ (num : ℝ) := by exact_mod_cast hle
      rw [div_le_div_iff₀ hSR (by positivity)]
      nlinarith
    · intro hle
      rw [div_le_div_iff₀ hSR (by positivity)] at hle
      have hleR : (den : ℝ) * (d : ℝ) ≤ (num : ℝ) := by nlinarith
      exact_mod_cast hleR

theorem edBall_nodup (k : ℕ) (Dmat : List (List (Option ℕ))) (num den x : ℕ) :
    (edBall k Dmat num den x).Nodup :=
  List.nodup_range.filter _

theorem edBall_lt (k : ℕ) (Dmat : List (List (Option ℕ))) (num den x : ℕ) :
    ∀ u ∈ edBall k Dmat num den x, u < k := fun _ hu =>
  List.mem_range.mp (List.mem_filter.mp hu).1

theorem edBall_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL_sum : 0 < L.sum) {num den : ℕ} (hden : 0 < den) (x : Fin k) :
    listToFinsetFin k (edBall k (allPairsDist k edges L) num den x.1) =
      ball (indexedGraph k edges) (normEdgeLen k edges L) x
        ((num : ℝ) / ((den : ℝ) * (L.sum : ℝ))) := by
  ext u
  rw [mem_listToFinsetFin_iff, mem_ball_iff, mem_edBall_iff]
  simp only [u.2, true_and]
  exact edInBall_iff hv hL_sum hden x u

theorem edBallMassAt_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hAsum : 0 < A.sum) (hL_sum : 0 < L.sum)
    {p' q : ℕ} (hp' : 0 < p') (hq : 0 < q) (x : Fin k) (i : ℕ) :
    (edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 i : ℝ) =
      nodeWeightSum (natWeight (listWeight k A))
        (ball (indexedGraph k edges) (normEdgeLen k edges L) x
          (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) i)) := by
  rw [edBallMassAt_eq_subsetMass]
  have hden : 0 < 4 * p' * A.sum * 8 ^ i := by positivity
  rw [edSubsetMass_eq (edBall_nodup ..) (edBall_lt k _ _ _ _),
    edBall_eq hv hL_sum (num := q * L.sum) hden x]
  congr 1
  rw [radiusThresh_eq, totalWeight_listWeight hA]
  have hpR : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hAR : (0 : ℝ) < (A.sum : ℝ) := by exact_mod_cast hAsum
  have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hpR.ne', hqR.ne', hAR.ne', hSR.ne']

end BasicBridge

/-! ### Heavy Vertex Detection and Exact Integer Sweep Cut -/

section HeavySweepProofs

theorem edHeavyVertex_some_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hAsum : 0 < A.sum) (hL_sum : 0 < L.sum)
    {p' q x0 : ℕ} (hp' : 0 < p') (hq : 0 < q)
    (hsome : edHeavyVertex k (allPairsDist k edges L) A p' q L.sum = some x0) :
    ∃ hx0 : x0 < k,
      0 < A.getD x0 0 ∧
      totalWeight (natWeight (listWeight k A)) / 2 ≤
        nodeWeightSum (natWeight (listWeight k A))
          (ball (indexedGraph k edges) (normEdgeLen k edges L) ⟨x0, hx0⟩
            (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) 0)) := by
  obtain ⟨hx0, hpos, hmass⟩ := edHeavyVertex_some_mem hsome
  refine ⟨hx0, hpos, ?_⟩
  have hm_eq := edBallMassAt_eq hv hA hAsum hL_sum hp' hq ⟨x0, hx0⟩ 0
  rw [← hm_eq, totalWeight_listWeight hA]
  have hle : (A.sum : ℝ) ≤
      2 * (edBallMassAt k (allPairsDist k edges L) A p' q L.sum x0 0 : ℝ) := by
    exact_mod_cast hmass
  linarith

theorem edHeavyVertex_none_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hAsum : 0 < A.sum) (hL_sum : 0 < L.sum)
    {p' q : ℕ} (hp' : 0 < p') (hq : 0 < q)
    (hnone : edHeavyVertex k (allPairsDist k edges L) A p' q L.sum = none) :
    ∀ x ∈ weightSupport (natWeight (listWeight k A)),
      nodeWeightSum (natWeight (listWeight k A))
        (ball (indexedGraph k edges) (normEdgeLen k edges L) x
          (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) 0)) <
        totalWeight (natWeight (listWeight k A)) / 2 := by
  intro x hx
  rw [mem_weightSupport_iff, natWeight_apply] at hx
  have hx_pos : 0 < A.getD x.1 0 := by exact_mod_cast hx
  have hlt_nat := edHeavyVertex_none_lt hnone x.2 hx_pos
  have hm_eq := edBallMassAt_eq hv hA hAsum hL_sum hp' hq x 0
  rw [← hm_eq, totalWeight_listWeight hA]
  have hltR :
      2 * (edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 0 : ℝ) < (A.sum : ℝ) := by
    exact_mod_cast hlt_nat
  linarith

/-- Convert an optional integer unnormalized distance into `ℝ≥0∞` (with `none ↦ ⊤`). -/
noncomputable def optToENNReal (S_L : ℕ) : Option ℕ → ENNReal
  | none => ⊤
  | some d => ENNReal.ofReal ((d : ℝ) / (S_L : ℝ))

private lemma optToENNReal_optMinNat (S_L : ℕ) (a b : Option ℕ) :
    optToENNReal S_L (optMinNat a b) = min (optToENNReal S_L a) (optToENNReal S_L b) := by
  cases a with
  | none => rw [optMinNat_none_left]; simp [optToENNReal]
  | some x =>
    cases b with
    | none => rw [optMinNat_none_right]; simp [optToENNReal]
    | some y =>
      rw [optMinNat_some_some]
      simp only [optToENNReal]
      by_cases h : x ≤ y
      · rw [Nat.min_eq_left h]
        have hle : ENNReal.ofReal ((x : ℝ) / (S_L : ℝ)) ≤ ENNReal.ofReal ((y : ℝ) / (S_L : ℝ)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast h)
            (Nat.cast_nonneg _))
        exact (min_eq_left hle).symm
      · rw [Nat.min_eq_right (le_of_not_ge h)]
        have hyx : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show y ≤ x by omega)
        have hle : ENNReal.ofReal ((y : ℝ) / (S_L : ℝ)) ≤ ENNReal.ofReal ((x : ℝ) / (S_L : ℝ)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hyx (Nat.cast_nonneg _))
        exact (min_eq_right hle).symm

private lemma optToENNReal_allPairsDist {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL_sum : 0 < L.sum) (w v : Fin k) :
    optToENNReal L.sum (((allPairsDist k edges L).getD w.1 []).getD v.1 none) =
      weightedDist (indexedGraph k edges) (normEdgeLen k edges L) v w := by
  cases hopt : ((allPairsDist k edges L).getD w.1 []).getD v.1 none with
  | none =>
    simp only [optToENNReal]
    have hnot : ¬(indexedGraph k edges).Reachable w v := by
      intro hr
      have hs := (allPairsDist_getD hv L w v).mpr hr
      rw [hopt] at hs; simp at hs
    rw [weightedDist_comm, weightedDist_eq_top_of_not_reachable _ hnot]
  | some d =>
    simp only [optToENNReal]
    have hreach : (indexedGraph k edges).Reachable w v :=
      (allPairsDist_getD hv L w v).mp (by rw [hopt]; rfl)
    have hd := allPairsDist_eq_some hv L hopt
    have hne : weightedDist (indexedGraph k edges) (normEdgeLen k edges L) w v ≠ ⊤ :=
      (weightedDist_ne_top_iff_reachable _ _ _ _).mpr hreach
    rw [weightedDist_comm, ← ENNReal.ofReal_toReal hne, ← weightedDistReal_eq_toReal,
      weightedDistReal_normEdgeLen k edges L hL_sum w v, ← hd]

theorem edDistToSetOpt_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL_sum : 0 < L.sum) {K : List ℕ} (hK_ne : K ≠ [])
    (hK_lt : ∀ w ∈ K, w < k) (v : Fin k) :
    optToENNReal L.sum (edDistToSetOpt (allPairsDist k edges L) K v.1) =
      distToSet (indexedGraph k edges) (normEdgeLen k edges L) (listToFinsetFin k K) v := by
  rw [edDistToSetOpt_eq_foldl]
  have hfold : ∀ (ls : List ℕ) (acc : Option ℕ) (hls : ∀ w ∈ ls, w < k),
      let res := optToENNReal L.sum
        (ls.foldl
          (fun a w => optMinNat a (((allPairsDist k edges L).getD w []).getD v.1 none)) acc)
      res ≤ optToENNReal L.sum acc ∧
      (∀ w (hw : w ∈ ls),
        res ≤ weightedDist (indexedGraph k edges) (normEdgeLen k edges L) v ⟨w, hls w hw⟩) ∧
      (res = optToENNReal L.sum acc ∨
        ∃ w, ∃ (hw : w ∈ ls),
          res = weightedDist (indexedGraph k edges) (normEdgeLen k edges L) v ⟨w, hls w hw⟩) := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
    | cons w rest ih =>
      intro acc hlt
      have hwk : w < k := hlt w (List.mem_cons_self ..)
      have hrest : ∀ u ∈ rest, u < k := fun u hu => hlt u (List.mem_cons_of_mem _ hu)
      dsimp only [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ :=
        ih (optMinNat acc (((allPairsDist k edges L).getD w []).getD v.1 none)) hrest
      rw [optToENNReal_optMinNat, optToENNReal_allPairsDist hv hL_sum ⟨w, hwk⟩ v] at h1 h3
      refine ⟨h1.trans (min_le_left _ _), fun u hu => ?_, ?_⟩
      · rcases List.mem_cons.mp hu with huw | hur
        · subst huw; exact h1.trans (min_le_right _ _)
        · exact h2 u hur
      · rcases h3 with heq | ⟨u, hu, heq⟩
        · rcases min_cases (optToENNReal L.sum acc)
            (weightedDist (indexedGraph k edges) (normEdgeLen k edges L) v ⟨w, hwk⟩) with
            ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact Or.inl (heq.trans hmin)
          · exact Or.inr ⟨w, List.mem_cons_self .., heq.trans hmin⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, heq⟩
  obtain ⟨_, hle_all, hach⟩ := hfold K none hK_lt
  have hKfin_ne : (listToFinsetFin k K).Nonempty := by
    rcases List.exists_mem_of_ne_nil K hK_ne with ⟨w, hw⟩
    exact ⟨⟨w, hK_lt w hw⟩, mem_listToFinsetFin_iff.mpr hw⟩
  obtain ⟨w0, hw0K, hw0_eq⟩ := exists_mem_distToSet_eq (normEdgeLen k edges L) hKfin_ne v
  have hle1 : optToENNReal L.sum
      (K.foldl
        (fun a w => optMinNat a (((allPairsDist k edges L).getD w []).getD v.1 none)) none) ≤
      distToSet (indexedGraph k edges) (normEdgeLen k edges L) (listToFinsetFin k K) v := by
    rw [← hw0_eq]
    exact hle_all w0.1 (mem_listToFinsetFin_iff.mp hw0K)
  have hle2 : distToSet (indexedGraph k edges) (normEdgeLen k edges L) (listToFinsetFin k K) v ≤
      optToENNReal L.sum
        (K.foldl
          (fun a w => optMinNat a (((allPairsDist k edges L).getD w []).getD v.1 none)) none) := by
    rcases hach with htop | ⟨w, hw, heq⟩
    · rw [htop]; simp [optToENNReal]
    · rw [heq]; exact distToSet_le_of_mem v (mem_listToFinsetFin_iff.mpr hw)
  exact le_antisymm hle1 hle2

theorem edHeavySweepCut_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hAsum : 0 < A.sum)
    (hL_len : L.length = edges.length) (hL_sum : 0 < L.sum)
    {p' q : ℕ} (hp' : 0 < p') (hq : 0 < q)
    (hdual : 1 / (2 * ((p' : ℝ) / (q : ℝ))) ≤
      unorderedPairSum (fun u v =>
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v))
    {x0 : Fin k}
    (hx0 : totalWeight (natWeight (listWeight k A)) / 2 ≤
      nodeWeightSum (natWeight (listWeight k A))
        (ball (indexedGraph k edges) (normEdgeLen k edges L) x0
          (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) 0))) :
    let S := edHeavySweepCut k edges (allPairsDist k edges L) A p' q L.sum x0.1
    let Sfin := listToFinsetFin k S
    0 < nodeWeightSum (natWeight (listWeight k A)) Sfin ∧
    nodeWeightSum (natWeight (listWeight k A)) Sfin < totalWeight (natWeight (listWeight k A)) ∧
    (cutSize (indexedGraph k edges) Sfin : ℝ) ≤
      12 * ((p' : ℝ) / (q : ℝ)) *
        min (nodeWeightSum (natWeight (listWeight k A)) Sfin)
          (nodeWeightSum (natWeight (listWeight k A)) Sfinᶜ) := by
  let G := indexedGraph k edges
  let ℓ := normEdgeLen k edges L
  let Af := natWeight (listWeight k A)
  let φ' : ℝ := (p' : ℝ) / (q : ℝ)
  have hφ' : 0 < φ' := by positivity
  have hAtot_eq : totalWeight Af = (A.sum : ℝ) := totalWeight_listWeight hA
  have hAtot : 0 < totalWeight Af := by rw [hAtot_eq]; exact_mod_cast hAsum
  have hℓ : ℓ.totalLength ≤ 1 := (normEdgeLen_totalLength hv hL_len hL_sum).le
  set Dmat := allPairsDist k edges L
  set K_list := edBall k Dmat (q * L.sum) (4 * p' * A.sum) x0.1
  have hK_fin : listToFinsetFin k K_list = ball G ℓ x0 (radiusThresh φ' (totalWeight Af) 0) := by
    have h1 := edBall_eq hv hL_sum (num := q * L.sum) (show 0 < 4 * p' * A.sum by positivity) x0
    rw [h1]
    congr 1
    rw [radiusThresh_eq, hAtot_eq]
    have hpR : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hAR : (0 : ℝ) < (A.sum : ℝ) := by exact_mod_cast hAsum
    have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
    simp only [φ', pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hpR.ne', hqR.ne', hAR.ne', hSR.ne']
  have hK_list_ne : K_list ≠ [] := by
    apply List.ne_nil_of_mem (a := x0.1)
    rw [← mem_listToFinsetFin_iff (k := k), hK_fin]
    exact self_mem_ball G ℓ x0 _
  set K := ball G ℓ x0 (radiusThresh φ' (totalWeight Af) 0)
  have hK_mass : totalWeight Af / 3 ≤ nodeWeightSum Af K := by linarith
  have hK_diam : strongDiam G ℓ K ≤ ENNReal.ofReal (1 / (2 * φ' * totalWeight Af)) := by
    have h2 : 2 * radiusThresh φ' (totalWeight Af) 0 = 1 / (2 * φ' * totalWeight Af) := by
      rw [radiusThresh_eq, pow_zero, mul_one]
      field_simp [hφ'.ne', hAtot.ne']; ring
    rw [← h2]
    exact strongDiam_ball_le G ℓ x0 (radiusThresh_pos hφ' hAtot 0).le
  have hmargin : 1 / (4 * φ') ≤
      1 / (2 * φ') - 1 / (2 * φ' * totalWeight Af) * (totalWeight Af / 2) := by
    have heq : 1 / (2 * φ' * totalWeight Af) * (totalWeight Af / 2) = 1 / (4 * φ') := by
      field_simp [hφ'.ne', hAtot.ne']; ring
    rw [heq]
    have hd : 1 / (2 * φ') - 1 / (4 * φ') = 1 / (4 * φ') := by field_simp [hφ'.ne']; ring
    linarith
  have hlevel := heavy_component_sweep_cut_level G ℓ (natWeight_nonneg _) hAtot hφ' hℓ hdual
    hK_mass hK_diam (by positivity) hmargin
  dsimp only at hlevel
  set dK : List (Option ℕ) := (List.range k).map fun v => edDistToSetOpt Dmat K_list v
  set U_list : List ℕ := (List.range k).filter fun v => (dK.getD v none).isSome
  set cands : List (List ℕ) :=
    U_list :: (List.range k).map fun y =>
      (List.range k).filter fun v => decide ((dK.getD v none).getD 0 ≤ (dK.getD y none).getD 0)
  set good := cands.filter fun S =>
    let mS := edSubsetMass A S
    let mC := A.sum - mS
    let mn := if decide (mS ≤ mC) then mS else mC
    decide (0 < mS) && decide (mS < A.sum) && decide (q * edCutSize edges S ≤ 12 * p' * mn)
  have hdK_get : ∀ v : Fin k, dK.getD v.1 none = edDistToSetOpt Dmat K_list v.1 := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [dK, v.2])]
    simp [dK]
  have hdK_some : ∀ v : Fin k, (dK.getD v.1 none).isSome = true ↔ distToSet G ℓ K v ≠ ⊤ := by
    intro v
    rw [hdK_get v]
    have hspec := edDistToSetOpt_spec hv hL_sum hK_list_ne (edBall_lt k _ _ _ _) v
    rw [hK_fin] at hspec
    cases ho : edDistToSetOpt Dmat K_list v.1 with
    | none =>
      rw [ho] at hspec
      simp only [optToENNReal] at hspec
      simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, false_iff, Decidable.not_not]
      exact hspec.symm
    | some d =>
      rw [ho] at hspec
      simp only [optToENNReal] at hspec
      simp only [Option.isSome_some, true_iff]
      rw [← hspec]; exact ENNReal.ofReal_ne_top
  have hdK_val : ∀ v : Fin k,
      (((dK.getD v.1 none).getD 0 : ℕ) : ℝ) / (L.sum : ℝ) =
        if v ∈ Finset.univ.filter fun w => distToSet G ℓ K w ≠ ⊤
        then (distToSet G ℓ K v).toReal else 0 := by
    intro v
    rw [hdK_get v]
    have hspec := edDistToSetOpt_spec hv hL_sum hK_list_ne (edBall_lt k _ _ _ _) v
    rw [hK_fin] at hspec
    cases ho : edDistToSetOpt Dmat K_list v.1 with
    | none =>
      rw [ho] at hspec
      simp only [optToENNReal] at hspec
      have htop : distToSet G ℓ K v = ⊤ := hspec.symm
      simp [htop]
    | some d =>
      rw [ho] at hspec
      simp only [optToENNReal] at hspec
      have hval : distToSet G ℓ K v = ENNReal.ofReal ((d : ℝ) / (L.sum : ℝ)) := hspec.symm
      have hne : distToSet G ℓ K v ≠ ⊤ := by rw [hval]; exact ENNReal.ofReal_ne_top
      have hmem : v ∈ Finset.univ.filter fun w => distToSet G ℓ K w ≠ ⊤ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
      simp only [Option.getD_some, hmem, ↓reduceIte, hval,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (d : ℝ) / (L.sum : ℝ))]
  have hpred_iff : ∀ S : List ℕ, S.Nodup → (∀ u ∈ S, u < k) →
      ((let mS := edSubsetMass A S
        let mC := A.sum - mS
        let mn := if decide (mS ≤ mC) then mS else mC
        (decide (0 < mS) && decide (mS < A.sum) &&
          decide (q * edCutSize edges S ≤ 12 * p' * mn)) = true) ↔
       (0 < nodeWeightSum Af (listToFinsetFin k S) ∧
        nodeWeightSum Af (listToFinsetFin k S) < totalWeight Af ∧
        (cutSize G (listToFinsetFin k S) : ℝ) ≤
          12 * φ' * min (nodeWeightSum Af (listToFinsetFin k S))
            (nodeWeightSum Af (listToFinsetFin k S)ᶜ))) := by
    intro S hnd hlt
    have hmS_eq : (edSubsetMass A S : ℝ) = nodeWeightSum Af (listToFinsetFin k S) :=
      edSubsetMass_eq hnd hlt
    have hadd := nodeWeightSum_add_compl Af (listToFinsetFin k S)
    have hcompl_nn := nodeWeightSum_nonneg (natWeight_nonneg (listWeight k A))
      (listToFinsetFin k S)ᶜ
    have hmS_le : edSubsetMass A S ≤ A.sum := by
      have : (edSubsetMass A S : ℝ) ≤ (A.sum : ℝ) := by linarith
      exact_mod_cast this
    have hmC_eq : ((A.sum - edSubsetMass A S : ℕ) : ℝ) =
        nodeWeightSum Af (listToFinsetFin k S)ᶜ := by
      rw [Nat.cast_sub hmS_le]; linarith
    have hmn_eq : ((if edSubsetMass A S ≤ A.sum - edSubsetMass A S
        then edSubsetMass A S else A.sum - edSubsetMass A S : ℕ) : ℝ) =
        min (nodeWeightSum Af (listToFinsetFin k S)) (nodeWeightSum Af (listToFinsetFin k S)ᶜ) := by
      split_ifs with h
      · have hleR : nodeWeightSum Af (listToFinsetFin k S) ≤
            nodeWeightSum Af (listToFinsetFin k S)ᶜ := by
          rw [← hmS_eq, ← hmC_eq]; exact_mod_cast h
        rw [hmS_eq, min_eq_left hleR]
      · have hgt : A.sum - edSubsetMass A S < edSubsetMass A S := by omega
        have hleR : nodeWeightSum Af (listToFinsetFin k S)ᶜ ≤
            nodeWeightSum Af (listToFinsetFin k S) := by
          rw [← hmS_eq, ← hmC_eq]; exact_mod_cast hgt.le
        rw [hmC_eq, min_eq_right hleR]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    have hcut_eq := edCutSize_eq hv S
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    set M := min (nodeWeightSum Af (listToFinsetFin k S)) (nodeWeightSum Af (listToFinsetFin k S)ᶜ)
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [← hmS_eq]; exact_mod_cast h1,
        by rw [← hmS_eq, hAtot_eq]; exact_mod_cast h2, ?_⟩
      have h3R : (q : ℝ) * (cutSize G (listToFinsetFin k S) : ℝ) ≤ 12 * (p' : ℝ) * M := by
        rw [← hcut_eq, ← hmn_eq]; exact_mod_cast h3
      dsimp only [φ']
      rw [show 12 * ((p' : ℝ) / (q : ℝ)) * M = (12 * (p' : ℝ) * M) / (q : ℝ) by ring,
        le_div_iff₀ hqR]
      linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by exact_mod_cast (show (0 : ℝ) < (edSubsetMass A S : ℝ) by linarith),
        by exact_mod_cast (show (edSubsetMass A S : ℝ) < (A.sum : ℝ) by linarith), ?_⟩
      have h3R : (q : ℝ) * (edCutSize edges S : ℝ) ≤
          12 * (p' : ℝ) * ((if edSubsetMass A S ≤ A.sum - edSubsetMass A S
            then edSubsetMass A S else A.sum - edSubsetMass A S : ℕ) : ℝ) := by
        rw [hcut_eq, hmn_eq]
        dsimp only [φ'] at h3
        rw [show 12 * ((p' : ℝ) / (q : ℝ)) * M = (12 * (p' : ℝ) * M) / (q : ℝ) by ring,
          le_div_iff₀ hqR] at h3
        linarith
      exact_mod_cast h3R
  have hcands_wf : ∀ S ∈ cands, S.Nodup ∧ ∀ u ∈ S, u < k := by
    intro S hS
    rcases List.mem_cons.mp hS with rfl | hrest
    · exact ⟨List.nodup_range.filter _, fun _ hu => List.mem_range.mp (List.mem_filter.mp hu).1⟩
    · rcases List.mem_map.mp hrest with ⟨y, _, rfl⟩
      exact ⟨List.nodup_range.filter _, fun _ hu => List.mem_range.mp (List.mem_filter.mp hu).1⟩
  have hgood_ne : good ≠ [] := by
    have hex : ∃ S ∈ cands, S ∈ good := by
      rcases hlevel with ⟨_, hUpos, hUlt, hUcut0⟩ | ⟨t, ht_img, _, hSpos, hSlt, hScut⟩
      · refine ⟨U_list, List.mem_cons_self .., List.mem_filter.mpr ⟨List.mem_cons_self .., ?_⟩⟩
        have hU_eq : listToFinsetFin k U_list =
            Finset.univ.filter fun v => distToSet G ℓ K v ≠ ⊤ := by
          ext v
          rw [mem_listToFinsetFin_iff, Finset.mem_filter]
          simp only [U_list, List.mem_filter, List.mem_range, v.2, true_and, Finset.mem_univ,
            hdK_some v]
        rw [hpred_iff U_list (hcands_wf U_list (List.mem_cons_self ..)).1
          (hcands_wf U_list (List.mem_cons_self ..)).2, hU_eq]
        refine ⟨hUpos, hUlt, ?_⟩
        rw [hUcut0, Nat.cast_zero]
        exact mul_nonneg (by positivity)
          (le_min (nodeWeightSum_nonneg (natWeight_nonneg _) _)
            (nodeWeightSum_nonneg (natWeight_nonneg _) _))
      · rcases Finset.mem_image.mp ht_img with ⟨y, _, rfl⟩
        let Sy := (List.range k).filter fun v =>
          decide ((dK.getD v none).getD 0 ≤ (dK.getD y.1 none).getD 0)
        have hSy_mem : Sy ∈ cands :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y.1, List.mem_range.mpr y.2, rfl⟩)
        refine ⟨Sy, hSy_mem, List.mem_filter.mpr ⟨hSy_mem, ?_⟩⟩
        have hSy_eq : listToFinsetFin k Sy = Finset.univ.filter fun v =>
            (if v ∈ Finset.univ.filter fun w => distToSet G ℓ K w ≠ ⊤
              then (distToSet G ℓ K v).toReal else 0) ≤
            (if y ∈ Finset.univ.filter fun w => distToSet G ℓ K w ≠ ⊤
              then (distToSet G ℓ K y).toReal else 0) := by
          ext v
          rw [mem_listToFinsetFin_iff, Finset.mem_filter]
          simp only [Sy, List.mem_filter, List.mem_range, v.2, true_and, decide_eq_true_eq,
            Finset.mem_univ, ← hdK_val v, ← hdK_val y]
          have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
          rw [div_le_div_iff_of_pos_right hSR]
          exact_mod_cast Iff.rfl
        rw [hpred_iff Sy (hcands_wf Sy hSy_mem).1 (hcands_wf Sy hSy_mem).2, hSy_eq]
        exact ⟨hSpos, hSlt, hScut⟩
    rcases hex with ⟨S, _, hSg⟩
    exact List.ne_nil_of_mem hSg
  have hhead_mem : good.headD [] ∈ good := by
    cases hg : good with
    | nil => exact absurd hg hgood_ne
    | cons S rest => simp
  have hhead_filt := List.mem_filter.mp hhead_mem
  have hhead_wf := hcands_wf _ hhead_filt.1
  have hspec := (hpred_iff (good.headD []) hhead_wf.1 hhead_wf.2).mp hhead_filt.2
  have hcut_eq : edHeavySweepCut k edges (allPairsDist k edges L) A p' q L.sum x0 =
      good.headD [] := edHeavySweepCut_eq_headD ..
  rw [hcut_eq]
  exact hspec

end HeavySweepProofs

end Papers.arxiv_2602_15015
