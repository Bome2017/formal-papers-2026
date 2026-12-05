module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.PCP.DegreeReduction
import CslibFrontier.Computability.PCP.Encoded.Amplification.Arithmetic
import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-degree Label Cover with arbitrarily small soundness

Applying Dinur's executable degree reduction (`Cslib.PCP.Encoded.Graph.degreeReduce` with
`RotationMap.arithmeticExpanderRotate`) to `GapTwoCSP_npHard`, followed by `deloop`,
`LabelCoverIncidence.reduce`, and `k`-fold parallel repetition (`LabelCoverRepetition.pow k`),
yields NP-hard Label Cover instances with arbitrarily small soundness `η` and uniformly bounded
left and right vertex degrees (`≤ D`).
-/

public section

open Finset Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

namespace Papers.arxiv_2602_14915

/-- The 128-symbol PCP alphabet from `Cslib.Complexity.GapTwoCSP_npHard`. -/
abbrev BaseAlpha := Bool × (Fin 6 → Bool)

theorem card_baseAlpha : Fintype.card BaseAlpha = 128 := by
  simp only [BaseAlpha, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  norm_num

private abbrev ExpLabel := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

private local instance instFinEnumZMod257' : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

private def expLabels : List ExpLabel := FinEnum.toList ExpLabel

private theorem nodup_expLabels : expLabels.Nodup := FinEnum.nodup_toList

private theorem mem_expLabels (d : ExpLabel) : d ∈ expLabels := FinEnum.mem_toList d

private theorem countP_eq_sum_map_blc {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp [Nat.add_comm]

private theorem list_sum_map_eq_fin_sum_blc {α : Type*} (l : List α) (F : α → ℕ) :
    (l.map F).sum = ∑ i : Fin l.length, F (l.get i) := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (ls.length + 1) => F ((a :: ls).get i)).symm

/-- Apply executable degree reduction with the arithmetic expander and evaluate back to
explicit relation tables on `BaseAlpha`. -/
private def degRedBase (g : Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool)) :
    Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool) :=
  let g1 := g.degreeReduce (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate expLabels
  ⟨g1.vertices, g1.edges.map fun e => ⟨e.src, e.dst,
    Cslib.PCP.Encoded.Graph.degreeReduceEval id e.constraint⟩⟩

private theorem isPolyTime_degRedBase :
    ComputableInPolyTime degRedBase
      (Cslib.PCP.Encoded.Graph.encoding encConstraintTable)
      (Cslib.PCP.Encoded.Graph.encoding encConstraintTable) := by
  have hrot := Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinEnum ExpLabel)
  have hdeg := Cslib.PCP.Encoded.Graph.isPolyTime_degreeReduce
    (enc := (encConstraintTable : (BaseAlpha → BaseAlpha → Bool) ↪ List Bool))
    (labelEncoding := encFinEnum ExpLabel)
    (fun _ _ => true) expLabels Cslib.RotationMap.arithmeticExpanderRotate hrot
  have heval : ComputableInPolyTime
      (fun c : Option (Bool × (BaseAlpha → BaseAlpha → Bool)) =>
        Cslib.PCP.Encoded.Graph.degreeReduceEval id c)
      (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint encConstraintTable)
      encConstraintTable := .of_finite _
  have hmapEdge : ComputableInPolyTime
      (fun e : Edge (Option (Bool × (BaseAlpha → BaseAlpha → Bool))) =>
        (⟨e.src, e.dst, Cslib.PCP.Encoded.Graph.degreeReduceEval id e.constraint⟩ :
          Edge (BaseAlpha → BaseAlpha → Bool)))
      (Edge.encoding (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint encConstraintTable))
      (Edge.encoding encConstraintTable) :=
    Edge.isPolyTime_mk (Edge.isPolyTime_src .id') (Edge.isPolyTime_dst .id')
      (heval.comp (Edge.isPolyTime_constraint .id'))
  have hmapEdges := ComputableInPolyTime.mapWithInput
    (f := fun _ e => (⟨e.src, e.dst, Cslib.PCP.Encoded.Graph.degreeReduceEval id e.constraint⟩ :
      Edge (BaseAlpha → BaseAlpha → Bool)))
    (Cslib.PCP.Encoded.Graph.isPolyTime_edges hdeg) (hmapEdge.comp (.snd _ _))
  exact Cslib.PCP.Encoded.Graph.isPolyTime_mk
    (Cslib.PCP.Encoded.Graph.isPolyTime_vertices hdeg) hmapEdges

private theorem constraintGraph_ext {V E α : Type*}
    {G₁ G₂ : ConstraintGraph V E α}
    (hs : ∀ i, G₁.src i = G₂.src i) (hd : ∀ i, G₁.dst i = G₂.dst i)
    (hr : ∀ i a b, G₁.rel i a b ↔ G₂.rel i a b) : G₁ = G₂ := by
  cases G₁; cases G₂; congr 1
  · exact funext hs
  · exact funext hd
  · exact funext fun i => funext fun a => funext fun b => propext (hr i a b)

private theorem toGraph_degRedBase_eq_comap
    (g : Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool)) :
    let g1 := g.degreeReduce (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate expLabels
    (degRedBase g).toGraph id =
      (g1.toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).comap
        (finCongr (by simp [degRedBase, g1] : (degRedBase g).edges.length = g1.edges.length)) := by
  intro g1
  refine constraintGraph_ext ?_ ?_ ?_
  · intro i
    simp only [degRedBase, g1, Cslib.PCP.Encoded.Graph.toGraph, ConstraintGraph.comap,
      List.get_eq_getElem, List.getElem_map]
    rfl
  · intro i
    simp only [degRedBase, g1, Cslib.PCP.Encoded.Graph.toGraph, ConstraintGraph.comap,
      List.get_eq_getElem, List.getElem_map]
    rfl
  · intro i a b
    simp only [degRedBase, g1, Cslib.PCP.Encoded.Graph.toGraph, ConstraintGraph.comap,
      List.get_eq_getElem, List.getElem_map]
    exact Iff.rfl

private theorem unsatVal_degRedBase (g : Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool)) :
    ((degRedBase g).toGraph id).unsatVal =
      ((g.degreeReduce (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate
        expLabels).toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).unsatVal := by
  rw [toGraph_degRedBase_eq_comap]
  exact ConstraintGraph.unsatVal_comap_equiv _ _

private theorem satisfiable_degRedBase_iff
    (g : Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool)) :
    ((degRedBase g).toGraph id).Satisfiable ↔
      ((g.degreeReduce (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate
        expLabels).toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).Satisfiable := by
  rw [← ConstraintGraph.unsatVal_eq_zero_iff, ← ConstraintGraph.unsatVal_eq_zero_iff,
    unsatVal_degRedBase]

private theorem card_univ_sum_expLabel :
    (Finset.univ : Finset (Unit ⊕ ExpLabel)).card = 1 + Fintype.card ExpLabel := by
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_unit]

private theorem card_filter_halfEdge_le {β : Type*} [Fintype β] (m u : ℕ) :
    (Finset.univ.filter fun p : (Fin m × Bool) × β =>
      Cslib.PCP.Encoded.Graph.halfEdgeNumber (p.1.1.val, p.1.2) = u).card ≤
      (Finset.univ : Finset β).card := by
  refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
  intro p₁ hp₁ p₂ hp₂ h2
  have h1 : p₁.1 = p₂.1 :=
    Cslib.PCP.Encoded.Graph.halfEdgeNumber_fin_injective m
      ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm)
  exact Prod.ext h1 h2

private theorem mem_univ_toList {β : Type*} [Fintype β] (x : β) :
    x ∈ (Finset.univ : Finset β).toList :=
  Finset.mem_toList.2 (Finset.mem_univ x)

private theorem dst_degRed_at {α D : Type}
    (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) (fallback : α → α → Bool)
    (family : ∀ n, Cslib.RotationMap (Fin n) D)
    (rotate : ℕ × ℕ × D → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (labels : List D) (hnodup : labels.Nodup) (hmem : ∀ d, d ∈ labels)
    (p : (Fin g.edges.length × Bool) × (Unit ⊕ D)) :
    (g.degreeReduceEdge fallback rotate (Cslib.PCP.Encoded.Graph.numberDart p)).dst =
      Cslib.PCP.Encoded.Graph.halfEdgeNumber
        ((((g.toGraph id).degreeReduce (g.cloudFamily id fallback family)).graph.neighbor
          p.1 p.2).1.val,
         (((g.toGraph id).degreeReduce (g.cloudFamily id fallback family)).graph.neighbor
          p.1 p.2).2) := by
  classical
  let henum := g.degreeReduceEnumeration fallback rotate labels hnodup hmem
  have hdst := Cslib.PCP.Encoded.Graph.toGraph_degreeReduce g id fallback family rotate
    hrotate labels hnodup hmem
  have hcon := congrFun (congrArg ConstraintGraph.dst hdst) (henum.equiv.symm p)
  have hget := henum.get_eq (henum.equiv.symm p)
  simp only [Equiv.apply_symm_apply] at hget
  change ((g.degreeReduce fallback rotate labels).edges.get (henum.equiv.symm p)).dst =
    Cslib.PCP.Encoded.Graph.halfEdgeNumber ((((g.toGraph id).degreeReduce
      (g.cloudFamily id fallback family)).graph.neighbor (henum.equiv (henum.equiv.symm p)).1
      (henum.equiv (henum.equiv.symm p)).2).1.val,
      (((g.toGraph id).degreeReduce (g.cloudFamily id fallback family)).graph.neighbor
      (henum.equiv (henum.equiv.symm p)).1 (henum.equiv (henum.equiv.symm p)).2).2) at hcon
  rw [hget, Equiv.apply_symm_apply] at hcon
  exact hcon

private theorem countP_src_degRedBase_le
    (g : Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool)) (u : ℕ) :
    (degRedBase g).edges.countP (fun e => decide (e.src = u)) ≤ 1 + Fintype.card ExpLabel := by
  let henum := g.degreeReduceEnumeration (fun _ _ => true)
    Cslib.RotationMap.arithmeticExpanderRotate expLabels nodup_expLabels mem_expLabels
  have hcnt : (degRedBase g).edges.countP (fun e => decide (e.src = u)) =
      (Finset.univ.filter fun p : (Fin g.edges.length × Bool) × (Unit ⊕ ExpLabel) =>
        Cslib.PCP.Encoded.Graph.halfEdgeNumber (p.1.1.val, p.1.2) = u).card := by
    simp only [degRedBase, List.countP_map, Function.comp_def]
    rw [countP_eq_sum_map_blc, list_sum_map_eq_fin_sum_blc]
    rw [← Equiv.sum_comp henum.equiv.symm]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hget := henum.get_eq (henum.equiv.symm p)
    simp only [Equiv.apply_symm_apply] at hget
    rw [hget, Cslib.PCP.Encoded.Graph.src_degreeReduceEdge]
    simp only [Cslib.PCP.Encoded.Graph.numberDart]
    by_cases h : Cslib.PCP.Encoded.Graph.halfEdgeNumber (p.1.1.val, p.1.2) = u <;> simp [h]
  rw [hcnt, ← card_univ_sum_expLabel]
  exact card_filter_halfEdge_le g.edges.length u

private theorem countP_dst_degRedBase_le
    (g : Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool)) (w : ℕ) :
    (degRedBase g).edges.countP (fun e => decide (e.dst = w)) ≤ 1 + Fintype.card ExpLabel := by
  let henum := g.degreeReduceEnumeration (fun _ _ => true)
    Cslib.RotationMap.arithmeticExpanderRotate expLabels nodup_expLabels mem_expLabels
  let R := ((g.toGraph id).degreeReduce
    (g.cloudFamily id (fun _ _ => true) Cslib.RotationMap.arithmeticExpander)).graph
  have hcnt : (degRedBase g).edges.countP (fun e => decide (e.dst = w)) =
      (Finset.univ.filter fun p : (Fin g.edges.length × Bool) × (Unit ⊕ ExpLabel) =>
        Cslib.PCP.Encoded.Graph.halfEdgeNumber ((R.neighbor p.1 p.2).1.val,
          (R.neighbor p.1 p.2).2) = w).card := by
    simp only [degRedBase, List.countP_map, Function.comp_def]
    rw [countP_eq_sum_map_blc, list_sum_map_eq_fin_sum_blc]
    rw [← Equiv.sum_comp henum.equiv.symm]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hget := henum.get_eq (henum.equiv.symm p)
    simp only [Equiv.apply_symm_apply] at hget
    rw [hget]
    have hdst_p : (g.degreeReduceEdge (fun _ _ => true)
        Cslib.RotationMap.arithmeticExpanderRotate
        (Cslib.PCP.Encoded.Graph.numberDart p)).dst =
        Cslib.PCP.Encoded.Graph.halfEdgeNumber ((R.neighbor p.1 p.2).1.val,
          (R.neighbor p.1 p.2).2) :=
      dst_degRed_at g (fun _ _ => true) Cslib.RotationMap.arithmeticExpander
        Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq
        expLabels nodup_expLabels mem_expLabels p
    rw [hdst_p]
    by_cases h : Cslib.PCP.Encoded.Graph.halfEdgeNumber ((R.neighbor p.1 p.2).1.val,
        (R.neighbor p.1 p.2).2) = w
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hcnt]
  let rotEquiv : ((Fin g.edges.length × Bool) × (Unit ⊕ ExpLabel)) ≃
      ((Fin g.edges.length × Bool) × (Unit ⊕ ExpLabel)) :=
    { toFun := R.rot
      invFun := R.rot
      left_inv := R.rot_rot
      right_inv := R.rot_rot }
  have hbij : (Finset.univ.filter fun p : (Fin g.edges.length × Bool) × (Unit ⊕ ExpLabel) =>
        Cslib.PCP.Encoded.Graph.halfEdgeNumber ((R.neighbor p.1 p.2).1.val,
          (R.neighbor p.1 p.2).2) = w).card =
      (Finset.univ.filter fun p : (Fin g.edges.length × Bool) × (Unit ⊕ ExpLabel) =>
        Cslib.PCP.Encoded.Graph.halfEdgeNumber (p.1.1.val, p.1.2) = w).card := by
    refine Finset.card_bij (fun p _ => R.rot p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ h; exact rotEquiv.injective h
    · intro q hq
      refine ⟨R.rot q, ?_, R.rot_rot q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      change Cslib.PCP.Encoded.Graph.halfEdgeNumber ((R.rot (R.rot q)).1.1.val,
        (R.rot (R.rot q)).1.2) = w
      rw [R.rot_rot]
      exact hq
  rw [hbij, ← card_univ_sum_expLabel]
  exact card_filter_halfEdge_le g.edges.length w

private theorem countP_deloop_le {α : Type} {g : Cslib.PCP.Encoded.Graph (α → α → Bool)} {D : ℕ}
    (hsrc : ∀ u, g.edges.countP (fun e => decide (e.src = u)) ≤ D)
    (hdst : ∀ w, g.edges.countP (fun e => decide (e.dst = w)) ≤ D) :
    (∀ u, (Cslib.PCP.Encoded.Graph.deloop g).edges.countP (fun e => decide (e.src = u)) ≤ D) ∧
    (∀ w, (Cslib.PCP.Encoded.Graph.deloop g).edges.countP (fun e => decide (e.dst = w)) ≤ D) := by
  have hle_countP {β' : Type} (l : List β') (p q : β' → Bool)
      (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
    induction l with
    | nil => simp
    | cons a ls ih =>
      simp only [List.countP_cons]
      have ha := h a (List.mem_cons_self ..)
      have hls := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases hp : p a <;> cases hq : q a
      · simpa using hls
      · simp; omega
      · exact absurd (ha hp) (by simp [hq])
      · simpa using hls
  constructor
  · intro u
    rw [Cslib.PCP.Encoded.Graph.deloop, List.countP_map]
    refine (hle_countP g.edges _ (fun e => decide (e.src = u / 2)) fun e _ he => ?_).trans (hsrc _)
    simp only [Function.comp_apply, decide_eq_true_eq] at he ⊢
    unfold Cslib.PCP.Encoded.Graph.deloopEdge at he
    split at he <;> simp only at he <;> omega
  · intro w
    rw [Cslib.PCP.Encoded.Graph.deloop, List.countP_map]
    by_cases hw : w % 2 = 0
    · refine (hle_countP g.edges _ (fun e => decide (e.dst = w / 2)) fun e _ he => ?_).trans
        (hdst _)
      simp only [Function.comp_apply, decide_eq_true_eq] at he ⊢
      unfold Cslib.PCP.Encoded.Graph.deloopEdge at he
      split at he <;> simp only at he <;> omega
    · refine (hle_countP g.edges _ (fun e => decide (e.src = w / 2)) fun e _ he => ?_).trans
        (hsrc _)
      simp only [Function.comp_apply, decide_eq_true_eq] at he ⊢
      unfold Cslib.PCP.Encoded.Graph.deloopEdge at he
      split at he <;> simp only at he <;> omega

private theorem countP_incidence_reduce_le {α : Type} (pairs : List (α × α)) (a b : α)
    {g : Cslib.PCP.Encoded.Graph (α → α → Bool)} {D : ℕ} (hD : 1 ≤ D)
    (hsrc : ∀ u, g.edges.countP (fun e => decide (e.src = u)) ≤ D)
    (hdst : ∀ w, g.edges.countP (fun e => decide (e.dst = w)) ≤ D) :
    (∀ u, (LabelCoverIncidence.reduce pairs a b g).edges.countP (fun e => decide (e.src = u)) ≤ 2) ∧
    (∀ w, (LabelCoverIncidence.reduce pairs a b g).edges.countP (fun e => decide (e.dst = w)) ≤
      2 * D) := by
  unfold LabelCoverIncidence.reduce
  split
  · constructor
    · intro u
      simp only [LabelCoverIncidence.contradiction, List.countP_cons, List.countP_nil,
        decide_eq_true_eq]
      split_ifs <;> omega
    · intro w
      simp only [LabelCoverIncidence.contradiction, List.countP_cons, List.countP_nil,
        decide_eq_true_eq]
      split_ifs <;> omega
  · unfold LabelCoverIncidence.incidence
    constructor
    · intro u
      rw [List.countP_flatMap]
      simp only [Function.comp_def]
      have hzip : ∀ (l : List (Edge (α → α → Bool))) (k : ℕ),
          ((l.zipIdx k).map fun p =>
            (LabelCoverIncidence.block pairs (a, a) p.1 p.2).countP
              (fun e => decide (e.src = u))).sum ≤ if k ≤ u then 2 else 0 := by
        intro l
        induction l with
        | nil => intro k; simp
        | cons e es ih =>
          intro k
          have htail := ih (k + 1)
          rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
          have hhead : (LabelCoverIncidence.block pairs (a, a) e k).countP
              (fun e => decide (e.src = u)) = if k = u then 2 else 0 := by
            simp only [LabelCoverIncidence.block, List.countP_cons, List.countP_nil,
              decide_eq_true_eq]
            split_ifs <;> omega
          rw [hhead]
          split_ifs at htail ⊢ <;> omega
      have h0 := hzip g.edges 0
      simpa using h0
    · intro w
      rw [List.countP_flatMap]
      simp only [Function.comp_def]
      have hzip : ∀ (l : List (Edge (α → α → Bool))) (k : ℕ),
          ((l.zipIdx k).map fun p =>
            (LabelCoverIncidence.block pairs (a, a) p.1 p.2).countP
              (fun e => decide (e.dst = w))).sum =
          l.countP (fun e => decide (e.src = w)) + l.countP (fun e => decide (e.dst = w)) := by
        intro l
        induction l with
        | nil => intro k; simp
        | cons e es ih =>
          intro k
          rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1)]
          simp only [LabelCoverIncidence.block, List.countP_cons, List.countP_nil,
            decide_eq_true_eq]
          split_ifs <;> omega
      rw [hzip g.edges 0]
      have := hsrc w; have := hdst w; omega

private theorem countP_pow_le {β γ : Type} {g : Cslib.PCP.Encoded.Graph (β → γ)} {Ds Dd : ℕ}
    (hsrc : ∀ u, g.edges.countP (fun e => decide (e.src = u)) ≤ Ds)
    (hdst : ∀ w, g.edges.countP (fun e => decide (e.dst = w)) ≤ Dd) (k : ℕ) :
    (∀ u, (LabelCoverRepetition.pow k g).edges.countP (fun e => decide (e.src = u)) ≤ Ds ^ k) ∧
    (∀ w, (LabelCoverRepetition.pow k g).edges.countP (fun e => decide (e.dst = w)) ≤ Dd ^ k) := by
  induction k with
  | zero =>
    constructor <;> intro v <;> simp [LabelCoverRepetition.pow, LabelCoverRepetition.tuples,
      LabelCoverRepetition.repEdge, LabelCoverRepetition.tupleCode] <;> split_ifs <;> omega
  | succ k ih =>
    constructor
    · intro u
      rw [LabelCoverRepetition.edges_pow_succ, List.countP_flatMap]
      simp only [Function.comp_def]
      have hbound : ∀ l : List (Edge (β → γ)),
          (l.map fun d =>
            ((LabelCoverRepetition.pow k g).edges.map (LabelCoverRepetition.consEdge d)).countP
              (fun e => decide (e.src = u))).sum ≤
          l.countP (fun d => decide (d.src = (Nat.unpair u).1)) * Ds ^ k := by
        intro l
        induction l with
        | nil => simp
        | cons d ds ihL =>
          rw [List.map_cons, List.sum_cons, List.countP_cons]
          have hhead : ((LabelCoverRepetition.pow k g).edges.map
              (LabelCoverRepetition.consEdge d)).countP (fun e => decide (e.src = u)) =
              (LabelCoverRepetition.pow k g).edges.countP
                (fun e => decide (Nat.pair d.src e.src = u)) := by
            rw [List.countP_map]; rfl
          rw [hhead]
          by_cases h1 : d.src = (Nat.unpair u).1
          · have hinner : (LabelCoverRepetition.pow k g).edges.countP
                (fun e => decide (Nat.pair d.src e.src = u)) ≤ Ds ^ k := by
              have heq : (fun e : Edge ((Fin k → β) → Fin k → γ) =>
                  decide (Nat.pair d.src e.src = u)) =
                  fun e => decide (e.src = (Nat.unpair u).2) := by
                funext e
                simp only [decide_eq_decide]
                constructor
                · intro h; rw [← h, Nat.unpair_pair]
                · intro h; rw [h1, h, Nat.pair_unpair]
              rw [heq]; exact ih.1 _
            simp only [decide_eq_true h1, ↓reduceIte, Nat.add_mul, one_mul]
            omega
          · have hzero : (LabelCoverRepetition.pow k g).edges.countP
                (fun e => decide (Nat.pair d.src e.src = u)) = 0 := by
              rw [List.countP_eq_zero]
              intro e _ he
              have := of_decide_eq_true he
              apply h1; rw [← this, Nat.unpair_pair]
            simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, hzero, zero_add]
            exact ihL
      exact (hbound g.edges).trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (hsrc _))
    · intro w
      rw [LabelCoverRepetition.edges_pow_succ, List.countP_flatMap]
      simp only [Function.comp_def]
      have hbound : ∀ l : List (Edge (β → γ)),
          (l.map fun d =>
            ((LabelCoverRepetition.pow k g).edges.map (LabelCoverRepetition.consEdge d)).countP
              (fun e => decide (e.dst = w))).sum ≤
          l.countP (fun d => decide (d.dst = (Nat.unpair w).1)) * Dd ^ k := by
        intro l
        induction l with
        | nil => simp
        | cons d ds ihL =>
          rw [List.map_cons, List.sum_cons, List.countP_cons]
          have hhead : ((LabelCoverRepetition.pow k g).edges.map
              (LabelCoverRepetition.consEdge d)).countP (fun e => decide (e.dst = w)) =
              (LabelCoverRepetition.pow k g).edges.countP
                (fun e => decide (Nat.pair d.dst e.dst = w)) := by
            rw [List.countP_map]; rfl
          rw [hhead]
          by_cases h1 : d.dst = (Nat.unpair w).1
          · have hinner : (LabelCoverRepetition.pow k g).edges.countP
                (fun e => decide (Nat.pair d.dst e.dst = w)) ≤ Dd ^ k := by
              have heq : (fun e : Edge ((Fin k → β) → Fin k → γ) =>
                  decide (Nat.pair d.dst e.dst = w)) =
                  fun e => decide (e.dst = (Nat.unpair w).2) := by
                funext e
                simp only [decide_eq_decide]
                constructor
                · intro h; rw [← h, Nat.unpair_pair]
                · intro h; rw [h1, h, Nat.pair_unpair]
              rw [heq]; exact ih.2 _
            simp only [decide_eq_true h1, ↓reduceIte, Nat.add_mul, one_mul]
            omega
          · have hzero : (LabelCoverRepetition.pow k g).edges.countP
                (fun e => decide (Nat.pair d.dst e.dst = w)) = 0 := by
              rw [List.countP_eq_zero]
              intro e _ he
              have := of_decide_eq_true he
              apply h1; rw [← this, Nat.unpair_pair]
            simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, hzero, zero_add]
            exact ihL
      exact (hbound g.edges).trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (hdst _))

/-- **Bounded-degree Label Cover with arbitrarily small soundness**: for every `0 < η < 1` and
every lower bound `k₀`, there exist `k ≥ max k₀ 1` and a degree bound `D ≥ 1` such that Label Cover
restricted to graphs with left and right vertex degrees at most `D` is NP-hard at completeness `1`
and soundness `η`. -/
theorem exists_boundedDeg_GapLabelCover_npHard {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (k₀ : ℕ) :
    ∃ (k D : ℕ), k₀ ≤ k ∧ 0 < k ∧ 1 ≤ D ∧
      PromiseProblem.NPHard
        (Cslib.PCP.Encoded.Graph.encoding (encPi (encPi (encPair encBool (encPi encBool)))))
        ((GapLabelCover (Fin k → BaseAlpha × BaseAlpha) (Fin k → BaseAlpha) 1 η).restrict
          {g | (∀ u, g.edges.countP (fun e => decide (e.src = u)) ≤ D) ∧
               (∀ w, g.edges.countP (fun e => decide (e.dst = w)) ≤ D)}) := by
  let μ : ℝ := 1 - 9 / (400 * (257 : ℝ) ^ 16)
  let cDeg : ℝ := min 1 ((1 - μ) * Fintype.card ExpLabel) / (2 * (1 + Fintype.card ExpLabel))
  have hcDeg_pos : 0 < cDeg := by
    have h1 : 0 < 1 - μ := by dsimp only [μ]; norm_num
    have h2 : (0 : ℝ) < Fintype.card ExpLabel := Nat.cast_pos.2 Fintype.card_pos
    exact div_pos (lt_min one_pos (mul_pos h1 h2)) (by positivity)
  have hcDeg_le : cDeg ≤ 1 := by
    have hnum : min 1 ((1 - μ) * Fintype.card ExpLabel) ≤ 1 := min_le_left _ _
    have hden : (1 : ℝ) ≤ 2 * (1 + Fintype.card ExpLabel) := by
      have : (0 : ℝ) ≤ Fintype.card ExpLabel := Nat.cast_nonneg _
      linarith
    exact (div_le_one (by positivity)).2 (hnum.trans hden)
  let ε₁ : ℝ := cDeg / (2 ^ 61 : ℝ)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le : ε₁ ≤ 1 := by
    have : (1 : ℝ) ≤ 2 ^ 61 := by norm_num
    exact (div_le_one (by positivity)).2 (hcDeg_le.trans this)
  let D₀ : ℕ := 1 + Fintype.card ExpLabel
  have hD₀_ge : 1 ≤ D₀ := Nat.le_add_right 1 _
  have hDegTwoCSP : PromiseProblem.NPHard
      (Cslib.PCP.Encoded.Graph.encoding encConstraintTable)
      ((GapTwoCSP BaseAlpha (1 - ε₁)).restrict
        {g | (∀ u, g.edges.countP (fun e => decide (e.src = u)) ≤ D₀) ∧
             (∀ w, g.edges.countP (fun e => decide (e.dst = w)) ≤ D₀)}) := by
    refine GapTwoCSP_npHard.trans ⟨degRedBase, isPolyTime_degRedBase, fun g hg => ?_,
      fun g hg => ?_⟩
    · simp only [PromiseProblem.yes_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨?_, countP_src_degRedBase_le g, countP_dst_degRedBase_le g⟩
      rw [mem_yes_GapTwoCSP, satisfiable_degRedBase_iff,
        Cslib.PCP.Encoded.Graph.satisfiable_degreeReduce_iff g id (fun _ _ => true)
          Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
          Cslib.RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels]
      exact (g.toGraph id).satisfiable_degreeReduce _ (mem_yes_GapTwoCSP.1 hg)
    · simp only [PromiseProblem.no_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨?_, countP_src_degRedBase_le g, countP_dst_degRedBase_le g⟩
      rw [mem_no_GapTwoCSP (by linarith)]
      have hno := (mem_no_GapTwoCSP (by norm_num)).1 hg
      rw [unsatVal_degRedBase]
      have hgap := Cslib.PCP.Encoded.Graph.le_unsatVal_degreeReduce g id (fun _ _ => true)
        Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
        Cslib.RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels
        μ (fun n => by
          convert Cslib.RotationMap.spectralExpansion_arithmeticExpander_le n using 2)
      have hsub : 1 - (1 - ε₁) = ε₁ := by ring
      rw [hsub]
      calc ε₁ = cDeg * (1 - (1 - 1 / 2 ^ 61)) := by dsimp only [ε₁]; ring
        _ ≤ cDeg * (g.toGraph id).unsatVal := mul_le_mul_of_nonneg_left hno hcDeg_pos.le
        _ ≤ _ := hgap
  let baseLC : ℝ := 1 - (ε₁ / 2) ^ 3 / 6000
  have hbase0 : 0 ≤ baseLC := by
    have : (ε₁ / 2) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    dsimp only [baseLC]; linarith
  have hbase1 : baseLC < 1 := by
    have : 0 < (ε₁ / 2) ^ 3 := by positivity
    dsimp only [baseLC]; linarith
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hη0 hbase1
  let n : ℕ := max n₁ k₀ + 1
  let k : ℕ := 21 * n
  let D : ℕ := (2 * D₀) ^ k
  have h2D₀_ge : 2 ≤ 2 * D₀ := by omega
  have hD1 : 1 ≤ D := Nat.one_le_pow k (2 * D₀) (by omega)
  let a : BaseAlpha := (false, fun _ => false)
  let b : BaseAlpha := (true, fun _ => false)
  have hab : a ≠ b := by decide
  let pairs : List (BaseAlpha × BaseAlpha) := Finset.univ.toList
  have hpairs : ∀ p, p ∈ pairs := mem_univ_toList
  let encA : BaseAlpha ↪ List Bool := encPair encBool (encPi encBool)
  have hred_fn : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (BaseAlpha → BaseAlpha → Bool) =>
        LabelCoverRepetition.pow k (LabelCoverIncidence.reduce pairs a b
          (Cslib.PCP.Encoded.Graph.deloop g)))
      (Cslib.PCP.Encoded.Graph.encoding encConstraintTable)
      (Cslib.PCP.Encoded.Graph.encoding (encPi (encPi encA))) :=
    (LabelCoverRepetition.isPolyTime_pow encA k).comp
      ((LabelCoverIncidence.isPolyTime_reduce pairs a b encA).comp
        Cslib.PCP.Encoded.Graph.isPolyTime_deloop)
  have hcard : 2 ≤ Fintype.card (BaseAlpha × BaseAlpha) * Fintype.card BaseAlpha := by
    simp only [BaseAlpha, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hlog : Real.logb 2 (Fintype.card (BaseAlpha × BaseAlpha) * Fintype.card BaseAlpha) = 21 := by
    rw [show (Fintype.card (BaseAlpha × BaseAlpha) * Fintype.card BaseAlpha : ℝ) = 2 ^ (21 : ℝ) by
      simp only [BaseAlpha, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
        Fintype.card_fin]; norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  refine ⟨k, D, by dsimp only [k, n]; omega, by dsimp only [k, n]; omega, hD1, ?_⟩
  refine hDegTwoCSP.trans ⟨fun g => LabelCoverRepetition.pow k
    (LabelCoverIncidence.reduce pairs a b (Cslib.PCP.Encoded.Graph.deloop g)), hred_fn,
    fun g hg => ?_, fun g hg => ?_⟩
  · simp only [PromiseProblem.yes_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg ⊢
    obtain ⟨hdel_src, hdel_dst⟩ := countP_deloop_le hg.2.1 hg.2.2
    obtain ⟨hinc_src, hinc_dst⟩ := countP_incidence_reduce_le pairs a b hD₀_ge hdel_src hdel_dst
    obtain ⟨hpow_src, hpow_dst⟩ := countP_pow_le hinc_src hinc_dst k
    refine ⟨?_, fun u => (hpow_src u).trans (Nat.pow_le_pow_left h2D₀_ge k), hpow_dst⟩
    have hsat := LabelCoverRepetition.satisfiable_pow k
      (LabelCoverIncidence.satisfiable_reduce pairs hpairs a b
        ((Cslib.PCP.Encoded.Graph.satisfiable_deloop_iff g).2 (mem_yes_GapTwoCSP.1 hg.1)))
    rw [GapLabelCover, PromiseProblem.mem_yes_gapMax,
      (ConstraintGraph.unsatVal_eq_zero_iff _).2 hsat]
    norm_num
  · simp only [PromiseProblem.no_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg ⊢
    obtain ⟨hdel_src, hdel_dst⟩ := countP_deloop_le hg.2.1 hg.2.2
    obtain ⟨hinc_src, hinc_dst⟩ := countP_incidence_reduce_le pairs a b hD₀_ge hdel_src hdel_dst
    obtain ⟨hpow_src, hpow_dst⟩ := countP_pow_le hinc_src hinc_dst k
    refine ⟨?_, fun u => (hpow_src u).trans (Nat.pow_le_pow_left h2D₀_ge k), hpow_dst⟩
    have hno := (mem_no_GapTwoCSP (by linarith)).1 hg.1
    have hgap := LabelCoverIncidence.half_unsatVal_le_reduce pairs a b hab
      (Cslib.PCP.Encoded.Graph.deloop g)
    rw [Cslib.PCP.Encoded.Graph.unsatVal_deloop] at hgap
    have hpow := LabelCoverRepetition.one_sub_unsatVal_pow_le
      (LabelCoverIncidence.noParallelEdges_reduce pairs a b
        (Cslib.PCP.Encoded.Graph.isLoopless_deloop g)) hcard (ε := ε₁ / 2) (by linarith) k
    rw [hlog] at hpow
    have hk21 : (k : ℝ) / 21 = (n : ℝ) := by push_cast [k]; ring
    rw [hk21, Real.rpow_natCast] at hpow
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax_of_lt hη1]
    exact hpow.trans <| (pow_le_pow_of_le_one hbase0 hbase1.le
      ((le_max_left n₁ k₀).trans (Nat.le_succ _))).trans hn₁.le

end Papers.arxiv_2602_14915
