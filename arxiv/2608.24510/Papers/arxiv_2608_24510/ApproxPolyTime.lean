/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import Papers.arxiv_2608_24510.Approx
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Section 2.1: Executable Polynomial-Time `Starfy` and Corollaries

This module formalizes the executable polynomial-time implementation of `Starfy`, the
approximation-preserving reduction `ApproxPreservingReducible` from `GiC` to `MLA` on arbitrary
graph classes `P`, and **Corollaries `corollary:starfy` and `corollary:factor-4-approx`**
(`main.tex:617-643`).
-/

public section

namespace Papers.arxiv_2608_24510

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable `Starfy` algorithm and polynomial-time proof -/

/-- Degree of vertex `v` in a `Cslib.Complexity.Graph`, computed by counting adjacent distinct
vertices. -/
def graphDegBool (G : Graph) (v : ℕ) : ℕ :=
  G.distinctVertices.countP fun w ↦ G.adjBool v w

private theorem graphDegBool_eq_degree (G : Graph) (v : {x // x ∈ G.vertices}) :
    graphDegBool G v.1 = G.induced.degree v := by
  classical
  unfold graphDegBool
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnodup := G.nodup_distinctVertices
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_bij
    (fun w hw ↦ ⟨w, G.mem_distinctVertices.mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩)
    ?_ ?_ ?_
  · intro w hw
    have hw' := List.mem_filter.mp (List.mem_toFinset.mp hw)
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    exact (G.adjBool_eq_true_iff v.1 w).mp hw'.2
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu
    refine ⟨u.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨G.mem_distinctVertices.mpr u.2, (G.adjBool_eq_true_iff v.1 u.1).mpr hu⟩), rfl⟩

/-- The `i`-th segment `(order.drop (i * d)).take d` of size at most `d`. -/
def starfySlice (order : List ℕ) (d i : ℕ) : List ℕ :=
  (order.drop (i * d)).take d

/-- Maximum-degree center of a slice `seg`, selected via `filter` + `headD` for direct
polynomial-time computability. -/
def starfySliceCenter (G : Graph) (seg : List ℕ) : ℕ :=
  (seg.filter fun u ↦ seg.all fun v ↦ decide (graphDegBool G v ≤ graphDegBool G u)).headD 0

/-- Executable polynomial-time implementation of the `Starfy` algorithm: given a graph `G` and a
vertex ordering `order : List ℕ` (a duplicate-free enumeration of `G.vertices`), returns a
degree-`Δ` caterpillar on `G.distinctVertices`. -/
def starfyAlg (Δ : ℕ) (G : Graph) (order : List ℕ) : Graph :=
  let d := Δ - 1
  let k := (order.length + d - 1) / d
  let centers := (List.range k).map fun i ↦ starfySliceCenter G (starfySlice order d i)
  let legEdges := (List.range k).flatMap fun i ↦
    let seg := starfySlice order d i
    let s := starfySliceCenter G seg
    (seg.filter fun v ↦ !(v == s)).map fun v ↦ (s, v)
  let spineEdges := (List.range (k - 1)).map fun i ↦
    (centers.getD i 0, centers.getD (i + 1) 0)
  ⟨G.distinctVertices, legEdges ++ spineEdges⟩

theorem starfyAlg_vertices (Δ : ℕ) (G : Graph) (order : List ℕ) :
    (starfyAlg Δ G order).vertices = G.distinctVertices := by
  rfl

private theorem computableInPolyTime_graphDegBool :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ graphDegBool p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  unfold graphDegBool
  refine countPWithInput (encA := encNat) (list := fun p : Graph × ℕ ↦ p.1.distinctVertices)
    (test := fun p w ↦ p.1.adjBool p.2 w) ?_ ?_
  · exact Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat)
  · exact Graph.computableInPolyTime_adjBool_comp
      ((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat))
      ((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat))
      (snd (encPair encGraph encNat) encNat)

private theorem computableInPolyTime_starfySlice (d : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ starfySlice p.1 d p.2)
      (encPair (encList encNat) encUnary) (encList encNat) := by
  unfold starfySlice
  refine listTakeWithInput (count := fun _ ↦ d) ?_ (const d)
  refine listDropWithInput (fst (encList encNat) encUnary) ?_
  exact unary_mul' (snd (encList encNat) encUnary) (const d)

private theorem computableInPolyTime_starfySliceCenter :
    ComputableInPolyTime (fun p : Graph × List ℕ ↦ starfySliceCenter p.1 p.2)
      (encPair encGraph (encList encNat)) encNat := by
  unfold starfySliceCenter
  refine (headD (encA := encNat) (encL := encList encNat) 0).comp ?_
  refine filterWithInput (snd encGraph (encList encNat)) ?_
  refine allWithInput
    (list := fun p : (Graph × List ℕ) × ℕ ↦ p.1.2)
    (test := fun p v ↦ decide (graphDegBool p.1.1 v ≤ graphDegBool p.1.1 p.2))
    ((snd encGraph (encList encNat)).comp (fst (encPair encGraph (encList encNat)) encNat)) ?_
  refine unary_le' ?_ ?_
  · exact computableInPolyTime_graphDegBool.comp
      ((((fst encGraph (encList encNat)).comp
        (fst (encPair encGraph (encList encNat)) encNat)).comp
        (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)).prod
        (snd (encPair (encPair encGraph (encList encNat)) encNat) encNat))
  · exact computableInPolyTime_graphDegBool.comp
      ((((fst encGraph (encList encNat)).comp
        (fst (encPair encGraph (encList encNat)) encNat)).comp
        (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)).prod
        ((snd (encPair encGraph (encList encNat)) encNat).comp
          (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)))

private theorem computableInPolyTime_unaryRange :
    ComputableInPolyTime List.range encUnary (encList encUnary) := by
  have h : List.range = fun n : ℕ ↦ (List.replicate n ()).zipIdx.map Prod.snd := by
    funext n
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [h]
  have hrep : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n ()) encUnary (encList encUnit) :=
    replicate id' (const ())
  have hzip : ComputableInPolyTime (fun n : ℕ ↦ (List.replicate n ()).zipIdx)
      encUnary (encList (encPair encUnit encUnary)) :=
    (zipIdx encUnit).comp hrep
  exact mapWith (par := fun _ ↦ ()) (f := fun p : Unit × (Unit × ℕ) ↦ p.2.2)
    ((snd encUnit encUnary).comp (snd encUnit (encPair encUnit encUnary)))
    (const ()) hzip

/-- `starfyAlg Δ` runs in deterministic polynomial time on `(G, order)`. -/
theorem computableInPolyTime_starfyAlg (Δ : ℕ) :
    ComputableInPolyTime (fun p : Graph × List ℕ ↦ starfyAlg Δ p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  unfold starfyAlg
  set d := Δ - 1
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.1)
      (encPair encGraph (encList encNat)) encGraph := fst encGraph (encList encNat)
  have hO : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := snd encGraph (encList encNat)
  have hk : ComputableInPolyTime (fun p : Graph × List ℕ ↦ (p.2.length + d - 1) / d)
      (encPair encGraph (encList encNat)) encUnary := by
    refine unary_div' ?_ (const d)
    refine unary_sub' ?_ (const 1)
    exact unary_add' ((length_list encNat).comp hO) (const d)
  have hrk : ComputableInPolyTime (fun p : Graph × List ℕ ↦ List.range ((p.2.length + d - 1) / d))
      (encPair encGraph (encList encNat)) (encList encUnary) :=
    computableInPolyTime_unaryRange.comp hk
  have hslice_i : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ ↦ starfySlice q.1.2 d q.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) :=
    (computableInPolyTime_starfySlice d).comp
      ((hO.comp (fst _ _)).prod (snd _ _))
  have hcenter_i : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ ↦ starfySliceCenter q.1.1 (starfySlice q.1.2 d q.2))
      (encPair (encPair encGraph (encList encNat)) encUnary) encNat :=
    computableInPolyTime_starfySliceCenter.comp
      ((hG.comp (fst _ _)).prod hslice_i)
  have hcenters : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦
        (List.range ((p.2.length + d - 1) / d)).map fun i ↦
          starfySliceCenter p.1 (starfySlice p.2 d i))
      (encPair encGraph (encList encNat)) (encList encNat) :=
    mapWith hcenter_i id' hrk
  have hleg : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦
        (List.range ((p.2.length + d - 1) / d)).flatMap fun i ↦
          let seg := starfySlice p.2 d i
          let s := starfySliceCenter p.1 seg
          (seg.filter fun v ↦ !(v == s)).map fun v ↦ (s, v))
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrk ?_
    have hfilt : ComputableInPolyTime
        (fun q : (Graph × List ℕ) × ℕ ↦
          (starfySlice q.1.2 d q.2).filter fun v ↦
            !(v == starfySliceCenter q.1.1 (starfySlice q.1.2 d q.2)))
        (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) := by
      refine filterWithInput hslice_i ?_
      have hne_pair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ !(p.1 == p.2))
          (encPair encNat encNat) encBool := by fun_prop
      exact hne_pair.comp ((snd _ encNat).prod (hcenter_i.comp (fst _ encNat)))
    refine mapWith (par := fun q : (Graph × List ℕ) × ℕ ↦
        starfySliceCenter q.1.1 (starfySlice q.1.2 d q.2))
      (f := fun r : ℕ × ℕ ↦ (r.1, r.2)) id' hcenter_i hfilt
  have hspine : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦
        (List.range ((p.2.length + d - 1) / d - 1)).map fun i ↦
          (((List.range ((p.2.length + d - 1) / d)).map fun j ↦
              starfySliceCenter p.1 (starfySlice p.2 d j)).getD i 0,
           ((List.range ((p.2.length + d - 1) / d)).map fun j ↦
              starfySliceCenter p.1 (starfySlice p.2 d j)).getD (i + 1) 0))
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) := by
    have hrk1 : ComputableInPolyTime
        (fun p : Graph × List ℕ ↦ List.range ((p.2.length + d - 1) / d - 1))
        (encPair encGraph (encList encNat)) (encList encUnary) :=
      computableInPolyTime_unaryRange.comp (unary_sub' hk (const 1))
    refine mapWith (par := fun p : Graph × List ℕ ↦
        (List.range ((p.2.length + d - 1) / d)).map fun j ↦
          starfySliceCenter p.1 (starfySlice p.2 d j))
      (f := fun q : List ℕ × ℕ ↦ (q.1.getD q.2 0, q.1.getD (q.2 + 1) 0)) ?_ hcenters hrk1
    refine (listGetDWithInput (fst (encList encNat) encUnary)
        (snd (encList encNat) encUnary) 0).prod ?_
    exact listGetDWithInput (fst (encList encNat) encUnary)
      (unary_add' (snd (encList encNat) encUnary) (const 1)) 0
  have hedges : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦
        ((List.range ((p.2.length + d - 1) / d)).flatMap fun i ↦
          let seg := starfySlice p.2 d i
          let s := starfySliceCenter p.1 seg
          (seg.filter fun v ↦ !(v == s)).map fun v ↦ (s, v)) ++
        ((List.range ((p.2.length + d - 1) / d - 1)).map fun i ↦
          (((List.range ((p.2.length + d - 1) / d)).map fun j ↦
              starfySliceCenter p.1 (starfySlice p.2 d j)).getD i 0,
           ((List.range ((p.2.length + d - 1) / d)).map fun j ↦
              starfySliceCenter p.1 (starfySlice p.2 d j)).getD (i + 1) 0)))
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp (hleg.prod hspine)
  have hv : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.1.distinctVertices)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  exact encGraph_mk_polyTime hv hedges

/-! ### Semantics of `starfyAlg` and `MinOptProblem` definitions -/

/-- A vertex list `order : List ℕ` represents a linear arrangement of `G.induced` iff it is a
duplicate-free enumeration of `G.vertices`. -/
def IsValidOrder (G : Graph) (order : List ℕ) : Prop :=
  order.Nodup ∧ ∀ v : ℕ, v ∈ order ↔ v ∈ G.vertices

/-- The `LinearArrangement` of `{v // v ∈ G.vertices}` represented by a valid ordering `order`. -/
noncomputable def arrangementOfOrder {G : Graph} {order : List ℕ}
    (ho : IsValidOrder G order) : LinearArrangement {v // v ∈ G.vertices} := by
  classical
  have hlen : order.length = Fintype.card {v // v ∈ G.vertices} := by
    rw [Graph.card_vertexSubtype, ← List.toFinset_card_of_nodup ho.1]
    congr 1; ext v; simp [ho.2]
  let e : Fin order.length ≃ {v // v ∈ G.vertices} :=
    Equiv.ofBijective (fun i ↦ ⟨order.get i, (ho.2 _).mp (List.get_mem _ _)⟩)
      ⟨fun i j hij ↦ List.nodup_iff_injective_get.mp ho.1 (congrArg Subtype.val hij),
       fun ⟨v, hv⟩ ↦ by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((ho.2 v).mpr hv)
        exact ⟨i, Subtype.ext hi⟩⟩
  exact e.symm.trans (finCongr hlen)

private theorem arrangementOfOrder_symm_val {G : Graph} {order : List ℕ}
    (ho : IsValidOrder G order) (i : Fin (Fintype.card {v // v ∈ G.vertices})) :
    ((arrangementOfOrder ho).symm i).1 = order[i.val]'(by
      have hlen : order.length = Fintype.card {v // v ∈ G.vertices} := by
        rw [Graph.card_vertexSubtype, ← List.toFinset_card_of_nodup ho.1]
        congr 1; ext v; simp [ho.2]
      rw [hlen]; exact i.isLt) := by
  classical
  unfold arrangementOfOrder
  simp [List.get_eq_getElem]

private theorem arrangementOfOrder_getElem {G : Graph} {order : List ℕ}
    (ho : IsValidOrder G order) (v : {x // x ∈ G.vertices}) :
    order[(arrangementOfOrder ho v).val]'(by
      have hlen : order.length = Fintype.card {v // v ∈ G.vertices} := by
        rw [Graph.card_vertexSubtype, ← List.toFinset_card_of_nodup ho.1]
        congr 1; ext w; simp [ho.2]
      rw [hlen]; exact (arrangementOfOrder ho v).isLt) = v.1 := by
  have h := arrangementOfOrder_symm_val ho (arrangementOfOrder ho v)
  simpa using h.symm

theorem starfyAlg_mem_vertices_iff (Δ : ℕ) (G : Graph) (order : List ℕ) (v : ℕ) :
    v ∈ (starfyAlg Δ G order).vertices ↔ v ∈ G.vertices := by
  rw [starfyAlg_vertices]
  exact G.mem_distinctVertices

/-- Exact equivalence between the executable graph `(starfyAlg Δ G order).induced` (transported to
`{v // v ∈ G.vertices}`) and the caterpillar layout `starfyLayoutOfCenters`. -/
theorem starfyAlg_correct {Δ : ℕ} (hΔ : 2 ≤ Δ) (G : Graph) [Nonempty {v // v ∈ G.vertices}]
    {order : List ℕ} (ho : IsValidOrder G order) :
    ∃ (center : Fin (starfyNumBlocks {v // v ∈ G.vertices} Δ) → {v // v ∈ G.vertices})
      (hc : IsValidStarfyCenters G.induced (arrangementOfOrder ho) center),
      (starfyAlg Δ G order).induced.map
          (Equiv.subtypeEquivRight (starfyAlg_mem_vertices_iff Δ G order)).toEmbedding =
        (starfyLayoutOfCenters G.induced hΔ (arrangementOfOrder ho) center hc).toSimpleGraph := by
  classical
  set π := arrangementOfOrder ho
  set d := Δ - 1
  have hd : 0 < d := by omega
  have hlen : order.length = Fintype.card {v // v ∈ G.vertices} := by
    rw [Graph.card_vertexSubtype, ← List.toFinset_card_of_nodup ho.1]
    congr 1; ext v; simp [ho.2]
  have hk_eq : (order.length + d - 1) / d = starfyNumBlocks {v // v ∈ G.vertices} Δ := by
    rw [starfyNumBlocks_eq_div, hlen]
  have hslice_mem : ∀ (i : Fin (starfyNumBlocks {v // v ∈ G.vertices} Δ))
      (v : {x // x ∈ G.vertices}),
      v.1 ∈ starfySlice order d i.val ↔ starfyBlock Δ π v = i.val := by
    intro i v
    unfold starfySlice
    rw [starfyBlock_eq_div]
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨r, hr, hget⟩
      have hlen_take : ((order.drop (i.val * d)).take d).length =
          min d (order.length - i.val * d) := by simp
      rw [hlen_take] at hr
      have hidx : i.val * d + r < order.length := by omega
      have hget' : order[i.val * d + r]'hidx = v.1 := by
        simpa [List.getElem_take, List.getElem_drop] using hget
      have hpos : (π v).val = i.val * d + r := by
        have hv' := arrangementOfOrder_getElem ho v
        have hfin : (⟨(π v).val, by rw [hlen]; exact (π v).isLt⟩ : Fin order.length) =
            ⟨i.val * d + r, hidx⟩ :=
          (List.nodup_iff_injective_getElem.mp ho.1) (hv'.trans hget'.symm)
        exact congrArg Fin.val hfin
      rw [hpos, Nat.mul_comm i.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]
      omega
    · intro hblk
      set r := (π v).val % d
      have hr_lt : r < d := Nat.mod_lt _ hd
      have hpos : i.val * d + r = (π v).val := by
        have h := Nat.div_add_mod (π v).val d
        rw [hblk] at h
        have hcomm : d * i.val = i.val * d := mul_comm _ _
        omega
      have hidx : i.val * d + r < order.length := by
        rw [hpos, hlen]; exact (π v).isLt
      have hr : r < ((order.drop (i.val * d)).take d).length := by simp; omega
      refine ⟨r, hr, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]
      have hv' := arrangementOfOrder_getElem ho v
      simpa only [hpos] using hv'
  have hcenter_spec : ∀ i : Fin (starfyNumBlocks {v // v ∈ G.vertices} Δ),
      let seg := starfySlice order d i.val
      let s := starfySliceCenter G seg
      s ∈ seg ∧ ∀ u ∈ seg, graphDegBool G u ≤ graphDegBool G s := by
    intro i seg s
    have hne_seg : seg ≠ [] := by
      obtain ⟨v, hv⟩ := starfySegment_nonempty hΔ π i.isLt
      intro hempty
      have hmem : v.1 ∈ seg := (hslice_mem i v).mpr (mem_starfySegment.mp hv)
      rw [hempty] at hmem
      exact List.not_mem_nil hmem
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image seg.toFinset (graphDegBool G)
      (by rw [Finset.nonempty_iff_ne_empty]; intro h; apply hne_seg
          cases hseg : seg with
          | nil => rfl
          | cons a _ =>
            exfalso
            have : a ∈ seg.toFinset := by simp [hseg]
            rw [h] at this; exact Finset.notMem_empty a this)
    have hm_filt : m ∈ seg.filter (fun u ↦ seg.all fun v ↦
        decide (graphDegBool G v ≤ graphDegBool G u)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_toFinset.mp hm, List.all_eq_true.mpr fun v hv ↦ ?_⟩
      exact decide_eq_true (hmax v (List.mem_toFinset.mpr hv))
    cases hf : seg.filter (fun u ↦ seg.all fun v ↦
        decide (graphDegBool G v ≤ graphDegBool G u)) with
    | nil => rw [hf] at hm_filt; exact absurd hm_filt List.not_mem_nil
    | cons c cs =>
      have hc_mem : c ∈ seg.filter (fun u ↦ seg.all fun v ↦
          decide (graphDegBool G v ≤ graphDegBool G u)) := by rw [hf]; exact List.mem_cons_self
      have ⟨hc_seg, hc_all⟩ := List.mem_filter.mp hc_mem
      have hs_eq : s = c := by simp [s, starfySliceCenter, hf]
      rw [hs_eq]
      exact ⟨hc_seg, fun u hu ↦ of_decide_eq_true (List.all_eq_true.mp hc_all u hu)⟩
  let center : Fin (starfyNumBlocks {v // v ∈ G.vertices} Δ) → {v // v ∈ G.vertices} :=
    fun i ↦ ⟨starfySliceCenter G (starfySlice order d i.val), by
      have hmem := (hcenter_spec i).1
      exact (ho.2 _).mp (List.mem_of_mem_drop (List.mem_of_mem_take hmem))⟩
  have hc : IsValidStarfyCenters G.induced π center := by
    rw [isValidStarfyCenters_iff]
    intro i
    refine ⟨(hslice_mem i (center i)).mp (hcenter_spec i).1, fun v hv ↦ ?_⟩
    rw [← graphDegBool_eq_degree G v, ← graphDegBool_eq_degree G (center i)]
    exact (hcenter_spec i).2 v.1 ((hslice_mem i v).mpr (mem_starfySegment.mp hv))
  refine ⟨center, hc, ?_⟩
  set L := starfyLayoutOfCenters G.induced hΔ π center hc
  set H := starfyAlg Δ G order
  let eV := Equiv.subtypeEquivRight (starfyAlg_mem_vertices_iff Δ G order)
  have hcenter_val : ∀ i : Fin L.spine.length,
      (L.spineVert i).1 = starfySliceCenter G (starfySlice order d i.val) := fun i ↦ by
    rw [starfyLayoutOfCenters_spineVert]
  have hcenters_get : ∀ i : ℕ, i < starfyNumBlocks {v // v ∈ G.vertices} Δ →
      ((List.range ((order.length + d - 1) / d)).map fun j ↦
        starfySliceCenter G (starfySlice order d j)).getD i 0 =
        starfySliceCenter G (starfySlice order d i) := fun i hi ↦ by
    rw [hk_eq]
    have hi' : i < ((List.range (starfyNumBlocks {v // v ∈ G.vertices} Δ)).map
        fun j ↦ starfySliceCenter G (starfySlice order d j)).length := by simp [hi]
    rw [List.getD_eq_getElem _ _ hi']
    simp
  ext a b
  have hmap_adj : (H.induced.map eV.toEmbedding).Adj a b ↔ H.toSimpleGraph.Adj a.1 b.1 := by
    constructor
    · rintro ⟨-, x, y, hxy, hx, hy⟩
      have hxa : x.1 = a.1 := congrArg Subtype.val hx
      have hyb : y.1 = b.1 := congrArg Subtype.val hy
      rw [← hxa, ← hyb]
      exact (Graph.induced_adj).mp hxy
    · intro hab
      refine ⟨fun h ↦ H.toSimpleGraph.ne_of_adj hab (congrArg Subtype.val h),
        eV.symm a, eV.symm b, (Graph.induced_adj).mpr hab, by simp [eV], by simp [eV]⟩
  rw [hmap_adj, Graph.toSimpleGraph_adj, L.toSimpleGraph_adj]
  have hedge_mem : ∀ x y : {v // v ∈ G.vertices},
      (x.1, y.1) ∈ H.edges ↔
        (L.IsSpine x ∧ L.IsLeg y ∧ L.segIdx x = L.segIdx y) ∨
        (L.IsSpine x ∧ L.IsSpine y ∧ (L.segIdx x).val + 1 = (L.segIdx y).val) := by
    intro x y
    change (x.1, y.1) ∈ _ ++ _ ↔ _
    rw [List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (⟨i, hi, hpair⟩ | ⟨i, hi, hpair⟩)
      · rw [List.mem_range, hk_eq] at hi
        rw [List.mem_map] at hpair
        obtain ⟨w, hw, hxy⟩ := hpair
        rw [List.mem_filter] at hw
        obtain ⟨hw_seg, hw_ne⟩ := hw
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨hx_c, hy_w⟩ := hxy
        subst hy_w
        have hxi : x = L.spineVert ⟨i, by rw [starfyLayoutOfCenters_spine_length]; exact hi⟩ := by
          apply Subtype.ext
          rw [hcenter_val]
          exact hx_c.symm
        have hy_blk : starfyBlock Δ π y = i := (hslice_mem ⟨i, hi⟩ y).mp hw_seg
        have hy_seg : L.segIdx y = ⟨i, by rw [starfyLayoutOfCenters_spine_length]; exact hi⟩ :=
          Fin.ext (by
            change (L.segIdx y).val = i
            rw [starfyLayoutOfCenters_segIdx_val]
            exact hy_blk)
        have hxy_ne : y ≠ x := fun h ↦ by
          have : y.1 = starfySliceCenter G (starfySlice order (Δ - 1) i) :=
            (congrArg Subtype.val h).trans hx_c.symm
          simp [this] at hw_ne
        refine Or.inl ⟨?_, ?_, ?_⟩
        · rw [hxi]; exact L.isSpine_spineVert _
        · rw [L.isLeg_iff, hy_seg, ← hxi]; exact fun h ↦ hxy_ne h.symm
        · rw [hxi, L.segIdx_spineVert, hy_seg]
      · rw [List.mem_range, hk_eq] at hi
        have hi1 : i < starfyNumBlocks {v // v ∈ G.vertices} Δ := by omega
        have hi2 : i + 1 < starfyNumBlocks {v // v ∈ G.vertices} Δ := by omega
        rw [hcenters_get i hi1, hcenters_get (i + 1) hi2, Prod.mk.injEq] at hpair
        have hxi : x = L.spineVert ⟨i, by rw [starfyLayoutOfCenters_spine_length]; exact hi1⟩ := by
          apply Subtype.ext; rw [hcenter_val]; exact hpair.1.symm
        have hyi : y =
            L.spineVert ⟨i + 1, by rw [starfyLayoutOfCenters_spine_length]; exact hi2⟩ := by
          apply Subtype.ext; rw [hcenter_val]; exact hpair.2.symm
        refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [hxi]; exact L.isSpine_spineVert _
        · rw [hyi]; exact L.isSpine_spineVert _
        · rw [hxi, hyi, L.segIdx_spineVert, L.segIdx_spineVert]
    · rintro (⟨hxsp, hyleg, hseg⟩ | ⟨hxsp, hysp, hstep⟩)
      · left
        set i := L.segIdx x
        have hi : i.val < starfyNumBlocks {v // v ∈ G.vertices} Δ :=
          lt_of_lt_of_eq i.isLt (starfyLayoutOfCenters_spine_length G.induced hΔ π center hc)
        refine ⟨i.val, List.mem_range.mpr (by rw [hk_eq]; exact hi), ?_⟩
        rw [List.mem_map]
        refine ⟨y.1, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · refine (hslice_mem ⟨i.val, hi⟩ y).mpr ?_
          rw [← starfyLayoutOfCenters_segIdx_val G.induced hΔ π center hc y, ← hseg]
        · have hx_eq : x = L.spineVert i := ((L.isSpine_iff x).mp hxsp).symm
          have hne : y ≠ x := fun h ↦
            (L.isLeg_iff y).mp hyleg (by rw [← hseg, ← hx_eq, h])
          have hne_val : y.1 ≠ starfySliceCenter G (starfySlice order (Δ - 1) i.val) := by
            change y.1 ≠ starfySliceCenter G (starfySlice order d i.val)
            rw [← hcenter_val i, ← hx_eq]
            exact fun h ↦ hne (Subtype.ext h)
          simp [hne_val]
        · rw [Prod.mk.injEq]
          exact ⟨by rw [← hcenter_val i, (L.isSpine_iff x).mp hxsp], rfl⟩
      · right
        set i := L.segIdx x
        have hi2_len : i.val + 1 < L.spine.length := by
          have := (L.segIdx y).isLt; omega
        have hi2 : i.val + 1 < starfyNumBlocks {v // v ∈ G.vertices} Δ :=
          lt_of_lt_of_eq hi2_len (starfyLayoutOfCenters_spine_length G.induced hΔ π center hc)
        have hi1 : i.val < starfyNumBlocks {v // v ∈ G.vertices} Δ := by omega
        refine ⟨i.val, List.mem_range.mpr (by rw [hk_eq]; omega), ?_⟩
        rw [hcenters_get i.val hi1, hcenters_get (i.val + 1) hi2, Prod.mk.injEq]
        refine ⟨by rw [← hcenter_val i, (L.isSpine_iff x).mp hxsp], ?_⟩
        have hyidx : L.segIdx y = ⟨i.val + 1, hi2_len⟩ := Fin.ext hstep.symm
        rw [← hcenter_val ⟨i.val + 1, hi2_len⟩, ← hyidx, (L.isSpine_iff y).mp hysp]
  rw [hedge_mem a b, hedge_mem b a]
  constructor
  · rintro ⟨-, (⟨ha, hlb, hseg⟩ | ⟨ha, hb, hstep⟩) | (⟨hb, hla, hseg⟩ | ⟨hb, ha, hstep⟩)⟩
    · exact Or.inr (Or.inl ⟨ha, hlb, hseg⟩)
    · exact Or.inl ⟨ha, hb, Or.inl hstep⟩
    · exact Or.inr (Or.inr ⟨hla, hb, hseg.symm⟩)
    · exact Or.inl ⟨ha, hb, Or.inr hstep⟩
  · rintro (⟨ha, hb, h1 | h2⟩ | ⟨ha, hlb, hseg⟩ | ⟨hla, hb, hseg⟩)
    · refine ⟨fun h ↦ by
        have : a = b := Subtype.ext h
        subst this; omega, Or.inl (Or.inr ⟨ha, hb, h1⟩)⟩
    · refine ⟨fun h ↦ by
        have : a = b := Subtype.ext h
        subst this; omega, Or.inr (Or.inr ⟨hb, ha, h2⟩)⟩
    · refine ⟨fun h ↦ by
        have : a = b := Subtype.ext h
        subst this; exact (L.isLeg_iff_not_isSpine a).mp hlb ha, Or.inl (Or.inl ⟨ha, hlb, hseg⟩)⟩
    · refine ⟨fun h ↦ by
        have : a = b := Subtype.ext h
        subst this; exact (L.isLeg_iff_not_isSpine a).mp hla hb,
        Or.inr (Or.inl ⟨hb, hla, hseg.symm⟩)⟩

private noncomputable def mlaClassCost (G : Graph) (order : List ℕ) : ℝ := by
  classical
  exact if ho : IsValidOrder G order then (mlaCost G.induced (arrangementOfOrder ho) : ℝ) else 0

private theorem mlaClassCost_eq {G : Graph} {order : List ℕ} (ho : IsValidOrder G order) :
    mlaClassCost G order = (mlaCost G.induced (arrangementOfOrder ho) : ℝ) := by
  unfold mlaClassCost
  classical
  simp only [ho, ↓reduceDIte]

private theorem minMLAClass_opt_le (G : Graph) (order : List ℕ) (ho : IsValidOrder G order) :
    (optMLA G.induced : ℝ) ≤ mlaClassCost G order := by
  rw [mlaClassCost_eq ho]
  obtain ⟨πstar, hπstar⟩ := exists_isOptimalMLA G.induced
  have hle : optMLA G.induced ≤ mlaCost G.induced (arrangementOfOrder ho) := by
    rw [← (isOptimalMLA_iff_optMLA).mp hπstar]
    exact (isOptimalMLA_iff).mp hπstar _
  exact_mod_cast hle

private theorem minMLAClass_exists_opt (G : Graph) :
    ∃ order : List ℕ, IsValidOrder G order ∧ mlaClassCost G order = (optMLA G.induced : ℝ) := by
  classical
  obtain ⟨π, hπ⟩ := exists_isOptimalMLA G.induced
  let order : List ℕ := List.ofFn fun i : Fin (Fintype.card {v // v ∈ G.vertices}) ↦ (π.symm i).1
  have ho : IsValidOrder G order := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [List.nodup_iff_injective_get]
      intro i j hij
      simp only [order, List.get_eq_getElem, List.getElem_ofFn] at hij
      have heq := π.symm.injective (Subtype.ext hij)
      exact Fin.ext (congrArg (Fin.val (n := Fintype.card {v // v ∈ G.vertices})) heq)
    · simp only [order, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩; exact (π.symm i).2
      · intro hv; exact ⟨π ⟨v, hv⟩, by simp⟩
  have hπ_eq : arrangementOfOrder ho = π := by
    ext v
    have h1 := arrangementOfOrder_getElem ho v
    have hlt : (arrangementOfOrder ho v).val < order.length := by
      rw [List.length_ofFn]; exact (arrangementOfOrder ho v).isLt
    have h2 : order[(arrangementOfOrder ho v).val]'hlt =
        (π.symm (arrangementOfOrder ho v)).1 := by
      simp [order]
    rw [h2] at h1
    have h3 := congrArg π (Subtype.ext h1 : π.symm (arrangementOfOrder ho v) = v)
    simp only [Equiv.apply_symm_apply] at h3
    exact congrArg Fin.val h3
  refine ⟨order, ho, ?_⟩
  rw [mlaClassCost_eq ho, hπ_eq, (isOptimalMLA_iff_optMLA).mp hπ]

/-- `MinOptProblem` instance for **Minimum Linear Arrangement (`MLA`)** restricted to graphs
satisfying class predicate `P` (with at least one vertex). -/
noncomputable def minMLAClass (P : Graph → Prop) : MinOptProblem Graph (List ℕ) where
  IsValid := fun G ↦ P G ∧ G.vertices ≠ []
  Feasible := fun G order ↦ IsValidOrder G order
  cost := mlaClassCost
  opt := fun G ↦ (optMLA G.induced : ℝ)
  opt_le := fun G order _ ho ↦ minMLAClass_opt_le G order ho
  exists_opt := fun G _ ↦ minMLAClass_exists_opt G

/-- Feasibility of a `Cslib.Complexity.Graph` solution `H` for degree-`Δ` caterpillar design on
`G`: `H` has the same vertex set as `G` and `H.induced` (transported to `{v // v ∈ G.vertices}`)
is a degree-`Δ` caterpillar. -/
def IsFeasibleGiC (Δ : ℕ) (G H : Graph) : Prop :=
  ∃ hV : ∀ v : ℕ, v ∈ H.vertices ↔ v ∈ G.vertices,
    IsDegreeCaterpillar Δ (H.induced.map (Equiv.subtypeEquivRight hV).toEmbedding)

private theorem nonempty_vertices_of_ne_nil {G : Graph} (hG : G.vertices ≠ []) :
    Nonempty {v // v ∈ G.vertices} := by
  cases hv : G.vertices with
  | nil => exact absurd hv hG
  | cons a _ => exact ⟨⟨a, List.mem_cons_self⟩⟩

private noncomputable def gicClassCost (Δ : ℕ) (G H : Graph) : ℝ := by
  classical
  exact if h : IsFeasibleGiC Δ G H then
    (graphCost G.induced (H.induced.map (Equiv.subtypeEquivRight h.choose).toEmbedding) : ℝ)
  else 0

private theorem gicClassCost_eq {Δ : ℕ} {G H : Graph} (h : IsFeasibleGiC Δ G H) :
    gicClassCost Δ G H =
      (graphCost G.induced (H.induced.map (Equiv.subtypeEquivRight h.choose).toEmbedding) : ℝ) := by
  unfold gicClassCost
  classical
  simp only [h, ↓reduceDIte]

private theorem minGiCClass_opt_le (Δ : ℕ) (G H : Graph) (hH : IsFeasibleGiC Δ G H) :
    (optCost (degreeCaterpillars {v // v ∈ G.vertices} Δ) G.induced : ℝ) ≤ gicClassCost Δ G H := by
  rw [gicClassCost_eq hH]
  have hmem : H.induced.map (Equiv.subtypeEquivRight hH.choose).toEmbedding ∈
      degreeCaterpillars {v // v ∈ G.vertices} Δ :=
    mem_degreeCaterpillars.mpr hH.choose_spec
  obtain ⟨Hstar, hHstar⟩ := exists_isOptimalFor ⟨_, hmem⟩ G.induced
  have hle : optCost (degreeCaterpillars {v // v ∈ G.vertices} Δ) G.induced ≤
      graphCost G.induced (H.induced.map (Equiv.subtypeEquivRight hH.choose).toEmbedding) := by
    rw [← ((isOptimalFor_iff_optCost).mp hHstar).2]
    exact (isOptimalFor_iff.mp hHstar).2 _ hmem
  exact_mod_cast hle

private theorem minGiCClass_exists_opt (Δ : ℕ) (hΔ : 2 ≤ Δ) (G : Graph) (hG : G.vertices ≠ []) :
    ∃ H : Graph, IsFeasibleGiC Δ G H ∧
      gicClassCost Δ G H =
        (optCost (degreeCaterpillars {v // v ∈ G.vertices} Δ) G.induced : ℝ) := by
  classical
  have : Nonempty {v // v ∈ G.vertices} := nonempty_vertices_of_ne_nil hG
  have hne_cat : (degreeCaterpillars {v // v ∈ G.vertices} Δ).Nonempty :=
    ⟨starfyGraph G.induced hΔ (Fintype.equivFin _),
      mem_degreeCaterpillars.mpr (starfyGraph_isDegreeCaterpillar G.induced hΔ _)⟩
  obtain ⟨Hstar, hopt⟩ := exists_isOptimalFor hne_cat G.induced
  let Vlist := G.distinctVertices
  let Elist : List (ℕ × ℕ) :=
    (Vlist.flatMap fun u ↦ Vlist.map fun v ↦ (u, v)).filter fun p ↦
      if hu : p.1 ∈ G.vertices then
        if hv : p.2 ∈ G.vertices then decide (Hstar.Adj ⟨p.1, hu⟩ ⟨p.2, hv⟩) else false
      else false
  let H : Graph := ⟨Vlist, Elist⟩
  have hV : ∀ v : ℕ, v ∈ H.vertices ↔ v ∈ G.vertices := fun v ↦ G.mem_distinctVertices
  have hmap_eq : H.induced.map (Equiv.subtypeEquivRight hV).toEmbedding = Hstar := by
    ext a b
    constructor
    · rintro ⟨-, x, y, hxy, hx, hy⟩
      have hxa : x.1 = a.1 := congrArg Subtype.val hx
      have hyb : y.1 = b.1 := congrArg Subtype.val hy
      have hadj := (Graph.toSimpleGraph_adj).mp ((Graph.induced_adj).mp hxy)
      rw [hxa, hyb] at hadj
      rcases hadj.2 with h1 | h2
      · have hf := (List.mem_filter.mp h1).2
        simp only [a.2, b.2, ↓reduceDIte, decide_eq_true_eq] at hf
        exact hf
      · have hf := (List.mem_filter.mp h2).2
        simp only [a.2, b.2, ↓reduceDIte, decide_eq_true_eq] at hf
        exact hf.symm
    · intro hab
      have hne : a ≠ b := Hstar.ne_of_adj hab
      refine ⟨hne, ⟨a.1, (hV a.1).mpr a.2⟩, ⟨b.1, (hV b.1).mpr b.2⟩, ?_, rfl, rfl⟩
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      refine ⟨fun h ↦ hne (Subtype.ext h), Or.inl ?_⟩
      refine List.mem_filter.mpr ⟨?_, ?_⟩
      · rw [List.mem_flatMap]
        exact ⟨a.1, G.mem_distinctVertices.mpr a.2, List.mem_map.mpr
          ⟨b.1, G.mem_distinctVertices.mpr b.2, rfl⟩⟩
      · simp [a.2, b.2, hab]
  have hfeas : IsFeasibleGiC Δ G H :=
    ⟨hV, hmap_eq ▸ mem_degreeCaterpillars.mp ((isOptimalFor_iff_optCost).mp hopt).1⟩
  refine ⟨H, hfeas, ?_⟩
  rw [gicClassCost_eq hfeas]
  have hEq : H.induced.map (Equiv.subtypeEquivRight hfeas.choose).toEmbedding =
      H.induced.map (Equiv.subtypeEquivRight hV).toEmbedding := rfl
  rw [hEq, hmap_eq, ((isOptimalFor_iff_optCost).mp hopt).2]

/-- `MinOptProblem` instance for **`GiC`** (degree-`Δ` caterpillar design) restricted to graphs
satisfying class predicate `P` (with at least one vertex). -/
noncomputable def minGiCClass (Δ : ℕ) (hΔ : 2 ≤ Δ) (P : Graph → Prop) :
    MinOptProblem Graph Graph where
  IsValid := fun G ↦ P G ∧ G.vertices ≠ []
  Feasible := fun G H ↦ IsFeasibleGiC Δ G H
  cost := gicClassCost Δ
  opt := fun G ↦ (optCost (degreeCaterpillars {v // v ∈ G.vertices} Δ) G.induced : ℝ)
  opt_le := fun G H _ hH ↦ minGiCClass_opt_le Δ G H hH
  exists_opt := fun G hG ↦ minGiCClass_exists_opt Δ hΔ G hG.2

private theorem starfyAlg_approx_step (Δ : ℕ) (hΔ : 2 ≤ Δ) (P : Graph → Prop)
    (G : Graph) (ρ : ℝ) (order : List ℕ) (hG : (minGiCClass Δ hΔ P).IsValid G)
    (ho : (minMLAClass P).Feasible G order)
    (hratio : (minMLAClass P).cost G order ≤ ρ * (minMLAClass P).opt G) :
    (minGiCClass Δ hΔ P).Feasible G (starfyAlg Δ G order) ∧
      (minGiCClass Δ hΔ P).cost G (starfyAlg Δ G order) ≤
        (ρ + (3 - 2 / ((Δ : ℝ) - 1))) * (minGiCClass Δ hΔ P).opt G := by
  classical
  have ho' : IsValidOrder G order := ho
  have : Nonempty {v // v ∈ G.vertices} := nonempty_vertices_of_ne_nil hG.2
  obtain ⟨center, hc, hmap⟩ := starfyAlg_correct hΔ G ho'
  have hfeas : IsFeasibleGiC Δ G (starfyAlg Δ G order) := by
    refine ⟨starfyAlg_mem_vertices_iff Δ G order, ?_⟩
    rw [hmap]
    exact (starfyLayoutOfCenters G.induced hΔ (arrangementOfOrder ho') center
      hc).toSimpleGraph_isDegreeCaterpillar
      (starfyLayoutOfCenters_hasMaxDegree G.induced hΔ _ _ _) (Or.inl (by omega))
  refine ⟨hfeas, ?_⟩
  change gicClassCost Δ G (starfyAlg Δ G order) ≤
    (ρ + (3 - 2 / ((Δ : ℝ) - 1))) *
      (optCost (degreeCaterpillars {v // v ∈ G.vertices} Δ) G.induced : ℝ)
  rw [gicClassCost_eq hfeas]
  have hratio' : (mlaCost G.induced (arrangementOfOrder ho') : ℝ) ≤ ρ * (optMLA G.induced : ℝ) := by
    have h1 : mlaClassCost G order ≤ ρ * (optMLA G.induced : ℝ) := hratio
    rwa [mlaClassCost_eq ho'] at h1
  have hmap' : (starfyAlg Δ G order).induced.map
      (Equiv.subtypeEquivRight hfeas.choose).toEmbedding =
      (starfyLayoutOfCenters G.induced hΔ (arrangementOfOrder ho') center hc).toSimpleGraph :=
    hmap
  rw [hmap']
  have hne_cat : (degreeCaterpillars {v // v ∈ G.vertices} Δ).Nonempty :=
    ⟨starfyGraph G.induced hΔ (Fintype.equivFin _),
      mem_degreeCaterpillars.mpr (starfyGraph_isDegreeCaterpillar G.induced hΔ _)⟩
  obtain ⟨Hstar, hHstar⟩ := exists_isOptimalFor hne_cat G.induced
  have hopt_eq : optCost (degreeCaterpillars {v // v ∈ G.vertices} Δ) G.induced =
      graphCost G.induced Hstar :=
    ((isOptimalFor_iff_optCost).mp hHstar).2.symm
  rw [hopt_eq]
  by_cases hρ0 : 0 ≤ ρ
  · have happrox : IsApproxMLA ρ G.induced (arrangementOfOrder ho') := by
      rw [isApproxMLA_iff]
      intro π'
      obtain ⟨πstar, hπstar⟩ := exists_isOptimalMLA G.induced
      have hopt_le : (optMLA G.induced : ℝ) ≤ (mlaCost G.induced π' : ℝ) := by
        have h : optMLA G.induced ≤ mlaCost G.induced π' := by
          rw [← (isOptimalMLA_iff_optMLA).mp hπstar]
          exact (isOptimalMLA_iff).mp hπstar π'
        exact_mod_cast h
      exact hratio'.trans (mul_le_mul_of_nonneg_left hopt_le hρ0)
    have hmul := starfy_approx_multiplicative_of_centers G.induced hΔ hρ0 happrox center hc
      (mem_degreeCaterpillars.mp ((isOptimalFor_iff_optCost).mp hHstar).1)
    linarith
  · have hm0 : mlaCost G.induced (arrangementOfOrder ho') = 0 := by
      have hopt_nonneg : (0 : ℝ) ≤ (optMLA G.induced : ℝ) := Nat.cast_nonneg _
      have hm_nonneg : (0 : ℝ) ≤ (mlaCost G.induced (arrangementOfOrder ho') : ℝ) :=
        Nat.cast_nonneg _
      have hle0 : (mlaCost G.induced (arrangementOfOrder ho') : ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm hle0 hm_nonneg
    have hE0 : G.induced.edgeFinset.card = 0 := by
      have hconn : (pathOfArrangement (arrangementOfOrder ho')).Connected := by
        refine SimpleGraph.Connected.mk fun u v ↦ ?_
        let iso : pathOfArrangement (arrangementOfOrder ho') ≃g
            SimpleGraph.pathGraph (Fintype.card {v // v ∈ G.vertices}) :=
          { toEquiv := arrangementOfOrder ho'
            map_rel_iff' := fun {a b} ↦ by
              rw [pathOfArrangement_adj, SimpleGraph.pathGraph_adj] }
        obtain ⟨p⟩ := SimpleGraph.preconnected_pathGraph _ (arrangementOfOrder ho' u)
          (arrangementOfOrder ho' v)
        exact ⟨(p.map iso.symm.toHom).copy (by simp [iso]) (by simp [iso])⟩
      have hle := card_edgeFinset_le_graphCost (G := G.induced) hconn
      rw [← mlaCost_eq_graphCost_pathOfArrangement, hm0] at hle
      have hedge_eq : G.induced.edgeFinset = (by classical exact G.induced.edgeFinset) := by
        congr!
      rw [hedge_eq]; omega
    have hcost0 : ∀ K : SimpleGraph {v // v ∈ G.vertices}, graphCost G.induced K = 0 := by
      intro K
      rw [graphCost_eq_sum_edgeFinset]
      have hedge_eq : (by classical exact G.induced.edgeFinset) = G.induced.edgeFinset := by
        congr!
      rw [hedge_eq, Finset.card_eq_zero.mp hE0, Finset.sum_empty]
    rw [hcost0, hcost0]
    simp

/-- **Polynomial-time approximation-preserving reduction from `GiC` to `MLA`** via `starfyAlg`
(on any graph class `P` and any `Δ ≥ 2`): transforms any `ρ`-approximate MLA solution into a
`(ρ + 3 - 2 / (Δ - 1))`-approximate degree-`Δ` caterpillar. -/
theorem starfy_approxPreservingReducible (Δ : ℕ) (hΔ : 2 ≤ Δ) (P : Graph → Prop) :
    ApproxPreservingReducible (minGiCClass Δ hΔ P) (minMLAClass P)
      encGraph encGraph encGraph (encList encNat)
      (fun _ ρ ↦ ρ + (3 - 2 / ((Δ : ℝ) - 1))) := by
  refine ⟨id, starfyAlg Δ, id', computableInPolyTime_starfyAlg Δ,
    fun _ hG ↦ hG, ?_, ?_⟩
  · intro G order hG ho
    classical
    have : Nonempty {v // v ∈ G.vertices} := nonempty_vertices_of_ne_nil hG.2
    obtain ⟨center, hc, hmap⟩ := starfyAlg_correct hΔ G ho
    refine ⟨starfyAlg_mem_vertices_iff Δ G order, ?_⟩
    rw [hmap]
    exact (starfyLayoutOfCenters G.induced hΔ (arrangementOfOrder ho) center
      hc).toSimpleGraph_isDegreeCaterpillar
      (starfyLayoutOfCenters_hasMaxDegree G.induced hΔ _ _ _) (Or.inl (by omega))
  · intro G ρ order hG ho hratio
    exact (starfyAlg_approx_step Δ hΔ P G ρ order hG ho hratio).2

/-- General approximation lifting for any graph class `P` (covering both **Corollary
`corollary:starfy`** and the planar-graph clause of **Corollary `corollary:factor-4-approx`**):
any polynomial-time `α`-approximation for MLA on `P` lifts via `starfyAlg` to a polynomial-time
`(α + 3 - 2 / (Δ - 1))`-approximation for `GiC` on `P`. -/
theorem corollary_class_approx (Δ : ℕ) (hΔ : 2 ≤ Δ) (P : Graph → Prop)
    {A_mla : Graph → List ℕ} {α : Graph → ℝ}
    (hPoly : ComputableInPolyTime A_mla encGraph (encList encNat))
    (hApprox : (minMLAClass P).IsApprox α A_mla) :
    ∃ A_gic : Graph → Graph,
      ComputableInPolyTime A_gic encGraph encGraph ∧
      (minGiCClass Δ hΔ P).IsApprox
        (fun G ↦ α G + (3 - 2 / ((Δ : ℝ) - 1))) A_gic := by
  have hcomp := (computableInPolyTime_starfyAlg Δ).comp (id'.prod hPoly)
  refine ⟨_, hcomp, fun G hG ↦ ?_⟩
  have hG_mla : (minMLAClass P).IsValid G := hG
  obtain ⟨hfeas, hratio⟩ := hApprox G hG_mla
  exact starfyAlg_approx_step Δ hΔ P G (α G) (A_mla G) hG hfeas hratio

/-- **Corollary `corollary:starfy`** (`main.tex:617-625`): given any polynomial-time
`α(n)`-approximation algorithm for MLA (in particular Feige–Lee's
`O(√(log n) log log n)`-approximation), `Starfy` yields a polynomial-time
`(α(n) + 3 - 2 / (Δ - 1))`-approximation algorithm for `GiC` for every `Δ ≥ 2`. -/
theorem corollary_starfy (Δ : ℕ) (hΔ : 2 ≤ Δ)
    {A_mla : Graph → List ℕ} {α : Graph → ℝ}
    (hPoly : ComputableInPolyTime A_mla encGraph (encList encNat))
    (hApprox : (minMLAClass fun _ ↦ True).IsApprox α A_mla) :
    ∃ A_gic : Graph → Graph,
      ComputableInPolyTime A_gic encGraph encGraph ∧
      (minGiCClass Δ hΔ fun _ ↦ True).IsApprox
        (fun G ↦ α G + (3 - 2 / ((Δ : ℝ) - 1))) A_gic :=
  corollary_class_approx Δ hΔ (fun _ ↦ True) hPoly hApprox

/-- **Corollary `corollary:factor-4-approx`** (`main.tex:629-643`):
on any graph class `P` where MLA is polynomial-time solvable (e.g. trees, hypercubes, square
grids), `Starfy` yields a polynomial-time `(4 - 2 / (Δ - 1))`-approximation for `GiC`. -/
theorem corollary_factor_4_approx (Δ : ℕ) (hΔ : 2 ≤ Δ) (P : Graph → Prop)
    {A_mla : Graph → List ℕ}
    (hPoly : ComputableInPolyTime A_mla encGraph (encList encNat))
    (hExact : (minMLAClass P).IsApprox (fun _ ↦ 1) A_mla) :
    ∃ A_gic : Graph → Graph,
      ComputableInPolyTime A_gic encGraph encGraph ∧
      (minGiCClass Δ hΔ P).IsApprox (fun _ ↦ 4 - 2 / ((Δ : ℝ) - 1)) A_gic := by
  obtain ⟨A_gic, hA_poly, hA_approx⟩ := corollary_class_approx Δ hΔ P hPoly hExact
  refine ⟨A_gic, hA_poly, fun G hG ↦ ?_⟩
  obtain ⟨hfeas, hcost⟩ := hA_approx G hG
  refine ⟨hfeas, ?_⟩
  have heq : (1 : ℝ) + (3 - 2 / ((Δ : ℝ) - 1)) = 4 - 2 / ((Δ : ℝ) - 1) := by ring
  simpa only [heq] using hcost

end Papers.arxiv_2608_24510
