module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05286.PlanarIsolation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Macrocell Layout and Exact Equivalence with Satisfiability

Assembles the macrocell variable loops, literal wires, and clause points from `PlanarGadgets`
and `PlanarIsolation` along a supplied planar orthogonal drawing of the CNF incidence graph
(`SAT.incidenceGraph`), and proves that `ψ.Satisfiable` holds if and only if the induced
continuous Stationary Disk Cover instance admits a cover of squared-radius sum at most
`layoutBudget ψ d B`.

## Main definitions

- `layoutPoints`, `layoutCenters`, `layoutBudget`: integer-grid Stationary DC instance derived
  from a planar orthogonal incidence drawing.

## Main results

- `satisfiable_iff_layout_covers`: exact equivalence between `ψ.Satisfiable` and existence of a
  continuous real disk cover of squared-radius sum `≤ layoutBudget ψ d B`.
- `layout_nonempty`: nonemptiness of `layoutPoints` for nonempty CNF formulas.
-/

namespace Papers.arxiv_2603_05286

public section

open Cslib.Logic.PL Cslib.Complexity Cslib.Orthogonal

/-- Integer-grid points (variable loop points, literal wire points, and clause points) for a
planar orthogonal drawing of `ψ`. -/
@[expose] def layoutPoints (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (B : ℕ) : List (ℤ × ℤ) :=
  let G := SAT.incidenceGraph ψ
  let nv := ψ.distinctVars.length
  let nc := ψ.length
  let occs := occurrences ψ
  let varPts := (List.range nv).flatMap fun u => varLoopPoints (Graph.drawingPosition G d u)
  let wirePts := occs.zipIdx.flatMap fun oi =>
    wirePoints oi.1.lit.2 (layoutUnitRoute ψ d B oi.2)
  let clausePts := (List.range nc).map fun j =>
    scaleGrid (Graph.drawingPosition G d (nv + j))
  varPts ++ wirePts ++ clausePts

/-- Integer-grid centers (variable loop centers and literal wire centers) for a planar orthogonal
drawing of `ψ`. -/
@[expose] def layoutCenters (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (B : ℕ) : List (ℤ × ℤ) :=
  let G := SAT.incidenceGraph ψ
  let nv := ψ.distinctVars.length
  let occs := occurrences ψ
  let varCtrs := (List.range nv).flatMap fun u => varLoopCenters (Graph.drawingPosition G d u)
  let wireCtrs := occs.zipIdx.flatMap fun oi =>
    wireCenters oi.1.lit.2 (layoutUnitRoute ψ d B oi.2)
  varCtrs ++ wireCtrs

/-- Target integer squared-radius sum budget `64 * nv + ∑_i (36 + 40 * (L_i - 1))`. -/
@[expose] def layoutBudget (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (B : ℕ) : ℕ :=
  let nv := ψ.distinctVars.length
  let occs := occurrences ψ
  64 * nv + (occs.zipIdx.map fun oi => 36 + 40 * ((layoutUnitRoute ψ d B oi.2).length - 2)).sum

/-! ### Indexing equivalences and budget decomposition -/

private def layoutWireK (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (B : ℕ)
    (i : Fin (occurrences ψ).length) : ℕ :=
  36 + 40 * ((layoutUnitRoute ψ d B i.1).length - 2)

private lemma layoutWireK_pos (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (B : ℕ)
    (i : Fin (occurrences ψ).length) : 1 ≤ layoutWireK ψ d B i := by
  dsimp [layoutWireK]; omega

private lemma layoutWire_lengths {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    (i : Fin (occurrences ψ).length) :
    (wirePoints (occurrences ψ)[i.1].lit.2 (layoutUnitRoute ψ d B i.1)).length =
      2 * layoutWireK ψ d B i ∧
    (wireCenters (occurrences ψ)[i.1].lit.2 (layoutUnitRoute ψ d B i.1)).length =
      2 * layoutWireK ψ d B i := by
  have hp := route_properties hd hB i.2
  rcases hr : layoutUnitRoute ψ d B i.1 with _ | ⟨q₀, _ | ⟨q₁, rest⟩⟩
  · rw [hr] at hp; simp at hp
  · rw [hr] at hp; simp at hp
  · simp only [layoutWireK, hr, wirePoints_length, wireCenters_length, List.length_cons]
    omega

private lemma layoutUnitRoute_cons_cons {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {i : ℕ} (hi : i < (occurrences ψ).length) :
    ∃ q₀ q₁ rest, layoutUnitRoute ψ d B i = q₀ :: q₁ :: rest := by
  have hp := route_properties hd hB hi
  rcases h : layoutUnitRoute ψ d B i with _ | ⟨q₀, _ | ⟨q₁, rest⟩⟩
  · rw [h] at hp; simp at hp
  · rw [h] at hp; simp at hp
  · exact ⟨q₀, q₁, rest, rfl⟩

private def layoutCtrEquiv {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B) :
    (Fin ψ.distinctVars.length × Fin 128 ⊕
      Σ i : Fin (occurrences ψ).length, Fin (2 * layoutWireK ψ d B i)) ≃
      Fin (layoutCenters ψ d B).length :=
  let G := SAT.incidenceGraph ψ
  let nv := ψ.distinctVars.length
  let occs := occurrences ψ
  let varCtrList :=
    (List.range nv).flatMap fun u => varLoopCenters (Graph.drawingPosition G d u)
  let wireCtrList :=
    occs.zipIdx.flatMap fun oi => wireCenters oi.1.lit.2 (layoutUnitRoute ψ d B oi.2)
  let eVarCtr : (Fin nv × Fin 128) ≃ Fin varCtrList.length :=
    (Equiv.sigmaEquivProd (Fin nv) (Fin 128)).symm.trans
      ((Equiv.sigmaCongr (finCongr (List.length_range (n := nv)).symm)
        fun _ => finCongr (by rw [varLoopCenters_length])).trans
        (flatMapSigmaEquiv (List.range nv) fun k =>
          varLoopCenters (Graph.drawingPosition G d k)))
  let eWireCtr : (Σ i : Fin occs.length, Fin (2 * layoutWireK ψ d B i)) ≃
      Fin wireCtrList.length :=
    (Equiv.sigmaCongr (finCongr (List.length_zipIdx (l := occs)).symm)
      fun i => finCongr (by
        have h := (layoutWire_lengths hd hB i).2
        have hget : occs.zipIdx[(finCongr (List.length_zipIdx (l := occs)).symm i).1] =
            (occs[i.1], i.1) := by
          simp [finCongr, List.getElem_zipIdx]
        simpa [hget] using h.symm)).trans
      (flatMapSigmaEquiv occs.zipIdx fun oi =>
        wireCenters oi.1.lit.2 (layoutUnitRoute ψ d B oi.2))
  ((Equiv.sumCongr eVarCtr eWireCtr).trans (listAppendEquiv varCtrList wireCtrList)).trans
    (finCongr (by unfold layoutCenters; rfl))

private lemma layoutCtrEquiv_var {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    (u : Fin ψ.distinctVars.length) (r : Fin 128) :
    (layoutCenters ψ d B)[(layoutCtrEquiv hd hB (Sum.inl (u, r))).1] =
      (varLoopCenters (Graph.drawingPosition (SAT.incidenceGraph ψ) d u.1))[r.1]'(by
        rw [varLoopCenters_length]; exact r.2) := by
  unfold layoutCtrEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaEquivProd_symm_apply,
    finCongr_apply, Fin.val_cast]
  unfold layoutCenters
  dsimp only
  rw [listAppendEquiv_inl]
  dsimp only [Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
    Equiv.coe_fn_mk]
  have h := flatMapSigmaEquiv_getElem (List.range ψ.distinctVars.length)
    (fun k => varLoopCenters (Graph.drawingPosition (SAT.incidenceGraph ψ) d k))
    (finCongr (List.length_range (n := ψ.distinctVars.length)).symm u)
    (finCongr (by rw [varLoopCenters_length]) r)
  refine h.trans ?_
  simp [finCongr_apply]
  rfl

private lemma layoutCtrEquiv_wire {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    (i : Fin (occurrences ψ).length) (r : Fin (2 * layoutWireK ψ d B i)) :
    (layoutCenters ψ d B)[(layoutCtrEquiv hd hB (Sum.inr ⟨i, r⟩)).1] =
      (wireCenters (occurrences ψ)[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
        rw [(layoutWire_lengths hd hB i).2]; exact r.2) := by
  unfold layoutCtrEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finCongr_apply, Fin.val_cast]
  unfold layoutCenters
  dsimp only
  rw [listAppendEquiv_inr]
  dsimp only [Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
    Equiv.coe_fn_mk]
  have h := flatMapSigmaEquiv_getElem (occurrences ψ).zipIdx
    (fun oi => wireCenters oi.1.lit.2 (layoutUnitRoute ψ d B oi.2))
    (finCongr (List.length_zipIdx (l := occurrences ψ)).symm i)
    (finCongr (by
      have hl := (layoutWire_lengths hd hB i).2
      have hget : (occurrences ψ).zipIdx[
          (finCongr (List.length_zipIdx (l := occurrences ψ)).symm i).1] =
          ((occurrences ψ)[i.1], i.1) := by
        simp [finCongr, List.getElem_zipIdx]
      simpa [hget] using hl.symm) r)
  refine h.trans ?_
  simp [finCongr_apply, List.getElem_zipIdx]
  rfl

private def layoutPtEquiv {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B) :
    ((Fin ψ.distinctVars.length × Fin 128 ⊕
      Σ i : Fin (occurrences ψ).length, Fin (2 * layoutWireK ψ d B i)) ⊕ Fin ψ.length) ≃
      Fin (layoutPoints ψ d B).length :=
  let G := SAT.incidenceGraph ψ
  let nv := ψ.distinctVars.length
  let nc := ψ.length
  let occs := occurrences ψ
  let varPtList := (List.range nv).flatMap fun u => varLoopPoints (Graph.drawingPosition G d u)
  let wirePtList :=
    occs.zipIdx.flatMap fun oi => wirePoints oi.1.lit.2 (layoutUnitRoute ψ d B oi.2)
  let clausePtList :=
    (List.range nc).map fun j => scaleGrid (Graph.drawingPosition G d (nv + j))
  let eVarPt : (Fin nv × Fin 128) ≃ Fin varPtList.length :=
    (Equiv.sigmaEquivProd (Fin nv) (Fin 128)).symm.trans
      ((Equiv.sigmaCongr (finCongr (List.length_range (n := nv)).symm)
        fun _ => finCongr (by rw [varLoopPoints_length])).trans
        (flatMapSigmaEquiv (List.range nv) fun k =>
          varLoopPoints (Graph.drawingPosition G d k)))
  let eWirePt : (Σ i : Fin occs.length, Fin (2 * layoutWireK ψ d B i)) ≃
      Fin wirePtList.length :=
    (Equiv.sigmaCongr (finCongr (List.length_zipIdx (l := occs)).symm)
      fun i => finCongr (by
        have h := (layoutWire_lengths hd hB i).1
        have hget : occs.zipIdx[(finCongr (List.length_zipIdx (l := occs)).symm i).1] =
            (occs[i.1], i.1) := by
          simp [finCongr, List.getElem_zipIdx]
        simpa [hget] using h.symm)).trans
      (flatMapSigmaEquiv occs.zipIdx fun oi =>
        wirePoints oi.1.lit.2 (layoutUnitRoute ψ d B oi.2))
  let eClausePt : Fin nc ≃ Fin clausePtList.length :=
    finCongr (by simp [clausePtList])
  ((Equiv.sumCongr
    ((Equiv.sumCongr eVarPt eWirePt).trans (listAppendEquiv varPtList wirePtList))
    eClausePt).trans (listAppendEquiv (varPtList ++ wirePtList) clausePtList)).trans
    (finCongr (by unfold layoutPoints; rfl))

private lemma layoutPtEquiv_var {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    (u : Fin ψ.distinctVars.length) (r : Fin 128) :
    (layoutPoints ψ d B)[(layoutPtEquiv hd hB (Sum.inl (Sum.inl (u, r)))).1] =
      (varLoopPoints (Graph.drawingPosition (SAT.incidenceGraph ψ) d u.1))[r.1]'(by
        rw [varLoopPoints_length]; exact r.2) := by
  unfold layoutPtEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaEquivProd_symm_apply,
    finCongr_apply, Fin.val_cast]
  unfold layoutPoints
  dsimp only
  rw [listAppendEquiv_inl, listAppendEquiv_inl]
  dsimp only [Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
    Equiv.coe_fn_mk]
  have h := flatMapSigmaEquiv_getElem (List.range ψ.distinctVars.length)
    (fun k => varLoopPoints (Graph.drawingPosition (SAT.incidenceGraph ψ) d k))
    (finCongr (List.length_range (n := ψ.distinctVars.length)).symm u)
    (finCongr (by rw [varLoopPoints_length]) r)
  refine h.trans ?_
  simp [finCongr_apply]
  rfl

private lemma layoutPtEquiv_wire {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    (i : Fin (occurrences ψ).length) (r : Fin (2 * layoutWireK ψ d B i)) :
    (layoutPoints ψ d B)[(layoutPtEquiv hd hB (Sum.inl (Sum.inr ⟨i, r⟩))).1] =
      (wirePoints (occurrences ψ)[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
        rw [(layoutWire_lengths hd hB i).1]; exact r.2) := by
  unfold layoutPtEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    finCongr_apply, Fin.val_cast]
  unfold layoutPoints
  dsimp only
  rw [listAppendEquiv_inl, listAppendEquiv_inr]
  dsimp only [Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
    Equiv.coe_fn_mk]
  have h := flatMapSigmaEquiv_getElem (occurrences ψ).zipIdx
    (fun oi => wirePoints oi.1.lit.2 (layoutUnitRoute ψ d B oi.2))
    (finCongr (List.length_zipIdx (l := occurrences ψ)).symm i)
    (finCongr (by
      have hl := (layoutWire_lengths hd hB i).1
      have hget : (occurrences ψ).zipIdx[
          (finCongr (List.length_zipIdx (l := occurrences ψ)).symm i).1] =
          ((occurrences ψ)[i.1], i.1) := by
        simp [finCongr, List.getElem_zipIdx]
      simpa [hget] using hl.symm) r)
  refine h.trans ?_
  simp [finCongr_apply, List.getElem_zipIdx]
  rfl

private lemma layoutPtEquiv_clause {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    (j : Fin ψ.length) :
    (layoutPoints ψ d B)[(layoutPtEquiv hd hB (Sum.inr j)).1] =
      scaleGrid (Graph.drawingPosition (SAT.incidenceGraph ψ) d (ψ.distinctVars.length + j.1)) := by
  unfold layoutPtEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finCongr_apply, Fin.val_cast]
  unfold layoutPoints
  dsimp only
  rw [listAppendEquiv_inr]
  simp

private lemma layoutBudget_eq_sum (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (B : ℕ) :
    layoutBudget ψ d B =
      64 * ψ.distinctVars.length + ∑ i : Fin (occurrences ψ).length, layoutWireK ψ d B i := by
  unfold layoutBudget
  dsimp only
  congr 1
  have hsum : ∀ (l : List (Occurrence ℕ × ℕ)) (f : Occurrence ℕ × ℕ → ℕ),
      (l.map f).sum = ∑ k : Fin l.length, f l[k] := by
    intro l f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp [Fin.sum_univ_succ]
  rw [hsum]
  refine Fintype.sum_equiv (finCongr (List.length_zipIdx (l := occurrences ψ))) _ _ fun k => ?_
  have hk_lt : k.1 < (occurrences ψ).length := by simpa [List.length_zipIdx] using k.2
  have hget : (occurrences ψ).zipIdx[k.1]'k.2 = ((occurrences ψ)[k.1]'hk_lt, k.1) := by
    simp [List.getElem_zipIdx]
  simp [layoutWireK, hget, finCongr]

private lemma wireCenter_adj_wirePoint_same (pol : Bool) {u : List (ℤ × ℤ)}
    {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)} (hu : u = q₀ :: q₁ :: rest)
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1)
    {r : ℕ} (hr : r < (wirePoints pol u).length)
    (hrc : r < (wireCenters pol u).length) :
    ‖gridToPoint2 (wireCenters pol u)[r] - gridToPoint2 (wirePoints pol u)[r]‖ ≤ 1 := by
  subst hu
  rw [wirePoints_length] at hr
  have hadj := wireVertices_adj_succ pol hunit (2 * r) (by omega)
  rw [wireCenters_getElem_eq pol q₀ q₁ rest r hr, wirePoints_getElem_eq pol q₀ q₁ rest r hr]
  have hlen1 : length
      ((wireVertices pol (q₀ :: q₁ :: rest))[2 * r + 1]'(by rw [wireVertices_length]; omega))
      ((wireVertices pol (q₀ :: q₁ :: rest))[2 * r]'(by rw [wireVertices_length]; omega)) = 1 := by
    unfold length at hadj ⊢; omega
  exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)

private lemma wireCenter_prev_adj_wirePoint (pol : Bool) {u : List (ℤ × ℤ)}
    {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)} (hu : u = q₀ :: q₁ :: rest)
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1)
    {r : ℕ} (hr_pos : 0 < r) (hr : r < (wirePoints pol u).length)
    (hrc : r - 1 < (wireCenters pol u).length) :
    ‖gridToPoint2 (wireCenters pol u)[r - 1] - gridToPoint2 (wirePoints pol u)[r]‖ ≤ 1 := by
  subst hu
  rw [wirePoints_length] at hr
  have hadj := wireVertices_adj_succ pol hunit (2 * (r - 1) + 1) (by omega)
  rw [wireCenters_getElem_eq pol q₀ q₁ rest (r - 1) (by omega),
    wirePoints_getElem_eq pol q₀ q₁ rest r hr]
  have heq : 2 * r = 2 * (r - 1) + 1 + 1 := by omega
  have hlen1 : length
      ((wireVertices pol (q₀ :: q₁ :: rest))[2 * (r - 1) + 1]'(by rw [wireVertices_length]; omega))
      ((wireVertices pol (q₀ :: q₁ :: rest))[2 * r]'(by rw [wireVertices_length]; omega)) = 1 := by
    simpa [heq] using hadj
  exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)

private lemma fin_two_mul_filter_mod_card (k b : ℕ) (hb : b < 2) :
    (Finset.univ.filter fun r : Fin (2 * k) => r.1 % 2 = b).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).image
      (fun j : Fin k => (⟨2 * j.1 + b, by omega⟩ : Fin (2 * k))) =
      Finset.univ.filter fun r : Fin (2 * k) => r.1 % 2 = b := by
    ext ⟨rv, hrv⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.mk.injEq]
    constructor
    · rintro ⟨⟨jv, hjv⟩, h⟩; omega
    · intro h; exact ⟨⟨rv / 2, by omega⟩, by dsimp; omega⟩
  rw [← hbij, Finset.card_image_of_injective _ (fun a c h => by
    ext; have := congrArg Fin.val h; dsimp at this; omega), Finset.card_fin]

private def chosenBool {nv ne : ℕ} (wireK : Fin ne → ℕ)
    (vflag : Fin nv → Bool) (wflag : Fin ne → Bool) :
    (Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i)) → Bool
  | Sum.inl (u, r) => (vflag u && decide (r.1 % 2 = 0)) || (!vflag u && decide (r.1 % 2 = 1))
  | Sum.inr ⟨i, r⟩ => (wflag i && decide (r.1 % 2 = 1)) || (!wflag i && decide (r.1 % 2 = 0))

private lemma chosenBool_inl_iff {nv ne : ℕ} (wireK : Fin ne → ℕ)
    (vflag : Fin nv → Bool) (wflag : Fin ne → Bool) (u : Fin nv) (r : Fin 128) :
    chosenBool wireK vflag wflag (Sum.inl (u, r)) = true ↔
      (vflag u = true ∧ r.1 % 2 = 0) ∨ (vflag u = false ∧ r.1 % 2 = 1) := by
  cases hv : vflag u <;> simp [chosenBool, hv]

private lemma chosenBool_inr_iff {nv ne : ℕ} (wireK : Fin ne → ℕ)
    (vflag : Fin nv → Bool) (wflag : Fin ne → Bool) (i : Fin ne) (r : Fin (2 * wireK i)) :
    chosenBool wireK vflag wflag (Sum.inr ⟨i, r⟩) = true ↔
      (wflag i = true ∧ r.1 % 2 = 1) ∨ (wflag i = false ∧ r.1 % 2 = 0) := by
  cases hw : wflag i <;> simp [chosenBool, hw]

private lemma chosen_card_eq {nv ne : ℕ} (wireK : Fin ne → ℕ)
    (vflag : Fin nv → Bool) (wflag : Fin ne → Bool) :
    (Finset.univ.filter fun tag : Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i) =>
      chosenBool wireK vflag wflag tag = true).card =
      64 * nv + ∑ i : Fin ne, wireK i := by
  have hpart :
      (Finset.univ.filter fun tag : Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i) =>
        chosenBool wireK vflag wflag tag = true) =
      (Finset.univ.biUnion fun u : Fin nv =>
        (Finset.univ.filter fun r : Fin 128 =>
          (vflag u = true ∧ r.1 % 2 = 0) ∨ (vflag u = false ∧ r.1 % 2 = 1)).image
          fun r => Sum.inl (u, r)) ∪
      (Finset.univ.biUnion fun i : Fin ne =>
        (Finset.univ.filter fun r : Fin (2 * wireK i) =>
          (wflag i = true ∧ r.1 % 2 = 1) ∨ (wflag i = false ∧ r.1 % 2 = 0)).image
          fun r =>
            (Sum.inr ⟨i, r⟩ : Fin nv × Fin 128 ⊕ Σ k : Fin ne, Fin (2 * wireK k))) := by
    ext tag
    rcases tag with ⟨u, r⟩ | ⟨i, r⟩
    · simp [chosenBool_inl_iff]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, chosenBool_inr_iff, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_image, Sum.inl_ne_inr, and_false, exists_false,
        false_or, Sum.inr.injEq, Sigma.mk.inj_iff]
      constructor
      · intro h; exact ⟨i, r, h, rfl, HEq.rfl⟩
      · rintro ⟨_, _, h, rfl, rfl⟩; exact h
  rw [hpart, Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.card_biUnion]
      · calc ∑ u : Fin nv, ((Finset.univ.filter fun r : Fin 128 =>
              (vflag u = true ∧ r.1 % 2 = 0) ∨ (vflag u = false ∧ r.1 % 2 = 1)).image
              fun r => Sum.inl (u, r)).card
            = ∑ _u : Fin nv, 64 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
              cases hv : vflag u
              · have : (Finset.univ.filter fun r : Fin 128 =>
                    (false = true ∧ r.1 % 2 = 0) ∨ (false = false ∧ r.1 % 2 = 1)) =
                    Finset.univ.filter fun r : Fin (2 * 64) => r.1 % 2 = 1 := by
                  ext r; simp
                rw [this]; exact fin_two_mul_filter_mod_card 64 1 (by omega)
              · have : (Finset.univ.filter fun r : Fin 128 =>
                    (true = true ∧ r.1 % 2 = 0) ∨ (true = false ∧ r.1 % 2 = 1)) =
                    Finset.univ.filter fun r : Fin (2 * 64) => r.1 % 2 = 0 := by
                  ext r; simp
                rw [this]; exact fin_two_mul_filter_mod_card 64 0 (by omega)
          _ = 64 * nv := by simp [mul_comm]
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
        simp only [Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := hx₁
        obtain ⟨_, _, h⟩ := hx₂
        exact hne (congrArg Prod.fst (Sum.inl.inj h)).symm
    · rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
        cases hw : wflag i
        · have : (Finset.univ.filter fun r : Fin (2 * wireK i) =>
              (false = true ∧ r.1 % 2 = 1) ∨ (false = false ∧ r.1 % 2 = 0)) =
              Finset.univ.filter fun r : Fin (2 * wireK i) => r.1 % 2 = 0 := by
            ext r; simp
          rw [this]; exact fin_two_mul_filter_mod_card (wireK i) 0 (by omega)
        · have : (Finset.univ.filter fun r : Fin (2 * wireK i) =>
              (true = true ∧ r.1 % 2 = 1) ∨ (true = false ∧ r.1 % 2 = 0)) =
              Finset.univ.filter fun r : Fin (2 * wireK i) => r.1 % 2 = 1 := by
            ext r; simp
          rw [this]; exact fin_two_mul_filter_mod_card (wireK i) 1 (by omega)
      · intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
        simp only [Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := hx₁
        obtain ⟨_, _, h⟩ := hx₂
        exact hne (congrArg Sigma.fst (Sum.inr.inj h)).symm
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
    obtain ⟨_, _, _, _, rfl⟩ := hx₁
    obtain ⟨_, _, _, _, h⟩ := hx₂
    cases h

private lemma layout_covers_of_satisfiable {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B) :
    ψ.Satisfiable →
      ∃ r : Fin (layoutCenters ψ d B).length → NNReal,
        (StaticDCInstance.mk
          (fun (j : Fin (layoutPoints ψ d B).length) => gridToPoint2 (layoutPoints ψ d B)[j.1])
          (fun (i : Fin (layoutCenters ψ d B).length) =>
            gridToPoint2 (layoutCenters ψ d B)[i.1])).Covers r ∧
        squaredRadiusSum r ≤ (layoutBudget ψ d B : ℝ) := by
    classical
    let G := SAT.incidenceGraph ψ
    let nv := ψ.distinctVars.length
    let nc := ψ.length
    let occs := occurrences ψ
    let ne := occs.length
    let pts := layoutPoints ψ d B
    let ctrs := layoutCenters ψ d B
    let varPos (u : ℕ) : ℤ × ℤ := Graph.drawingPosition G d u
    let clausePos (j : ℕ) : ℤ × ℤ := Graph.drawingPosition G d (nv + j)
    let wireK := layoutWireK ψ d B
    have hwireK_pos : ∀ i : Fin ne, 1 ≤ wireK i := layoutWireK_pos ψ d B
    have hwire_len : ∀ i : Fin ne,
        (wirePoints occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1)).length = 2 * wireK i ∧
        (wireCenters occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1)).length = 2 * wireK i :=
      layoutWire_lengths hd hB
    let eCtr : (Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i)) ≃ Fin ctrs.length :=
      layoutCtrEquiv hd hB
    have heCtr_var : ∀ (u : Fin nv) (r : Fin 128),
        ctrs[(eCtr (Sum.inl (u, r))).1] =
          (varLoopCenters (varPos u.1))[r.1]'(by rw [varLoopCenters_length]; exact r.2) :=
      layoutCtrEquiv_var hd hB
    have heCtr_wire : ∀ (i : Fin ne) (r : Fin (2 * wireK i)),
        ctrs[(eCtr (Sum.inr ⟨i, r⟩)).1] =
          (wireCenters occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
            rw [(hwire_len i).2]; exact r.2) :=
      layoutCtrEquiv_wire hd hB
    let ePt : ((Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i)) ⊕ Fin nc) ≃ Fin pts.length :=
      layoutPtEquiv hd hB
    have hePt_var : ∀ (u : Fin nv) (r : Fin 128),
        pts[(ePt (Sum.inl (Sum.inl (u, r)))).1] =
          (varLoopPoints (varPos u.1))[r.1]'(by rw [varLoopPoints_length]; exact r.2) :=
      layoutPtEquiv_var hd hB
    have hePt_wire : ∀ (i : Fin ne) (r : Fin (2 * wireK i)),
        pts[(ePt (Sum.inl (Sum.inr ⟨i, r⟩))).1] =
          (wirePoints occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
            rw [(hwire_len i).1]; exact r.2) :=
      layoutPtEquiv_wire hd hB
    have hePt_clause : ∀ j : Fin nc,
        pts[(ePt (Sum.inr j)).1] = scaleGrid (clausePos j.1) :=
      layoutPtEquiv_clause hd hB
    have hbudget_eq : layoutBudget ψ d B = 64 * nv + ∑ i : Fin ne, wireK i :=
      layoutBudget_eq_sum ψ d B
    rintro ⟨val, hval⟩
    let vflag : Fin nv → Bool := fun u => val ψ.distinctVars[u.1]
    let wflag : Fin ne → Bool := fun i => decide (val occs[i.1].lit.1 = occs[i.1].lit.2)
    let chosen : Finset (Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i)) :=
      Finset.univ.filter fun tag => chosenBool wireK vflag wflag tag = true
    let S : Finset (Fin ctrs.length) := chosen.map eCtr.toEmbedding
    let rad : Fin ctrs.length → NNReal := fun idx => if idx ∈ S then 1 else 0
    refine ⟨rad, ?_, ?_⟩
    · rw [StaticDCInstance.covers_iff]
      intro ptIdx
      dsimp only
      obtain ⟨tag, rfl⟩ := ePt.surjective ptIdx
      rcases tag with (⟨u, r⟩ | ⟨i, r⟩) | j
      · -- Variable loop point `(u, r)`
        rw [hePt_var u r]
        by_cases hvu : val ψ.distinctVars[u.1] = true
        · by_cases heven : r.1 % 2 = 0
          · refine ⟨eCtr (Sum.inl (u, r)), ?_⟩
            have hmem : eCtr (Sum.inl (u, r)) ∈ S := by
              simp [S, chosen, chosenBool_inl_iff, vflag, hvu, heven]
            simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
            rw [heCtr_var u r]
            have hlen1 : length ((varLoopCenters (varPos u.1))[r.1]'(by
                rw [varLoopCenters_length]; exact r.2))
                ((varLoopPoints (varPos u.1))[r.1]'(by
                  rw [varLoopPoints_length]; exact r.2)) = 1 := by
              rw [varLoopCenters_getElem _ _ r.2, varLoopPoints_getElem _ _ r.2]
              rw [shiftGrid_length]
              have h := loopStep_adj_succ (k := 2 * r.1) (by omega)
              have hmod : (2 * r.1 + 1) % 256 = 2 * r.1 + 1 := by omega
              rw [hmod] at h
              unfold length at h ⊢; omega
            exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)
          · let r' : Fin 128 := ⟨(r.1 + 127) % 128, by omega⟩
            refine ⟨eCtr (Sum.inl (u, r')), ?_⟩
            have hmem : eCtr (Sum.inl (u, r')) ∈ S := by
              simp only [S, Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
                exists_eq_right, chosen, Finset.mem_filter, Finset.mem_univ, true_and,
                chosenBool_inl_iff, vflag]
              left; exact ⟨hvu, by dsimp [r']; omega⟩
            simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
            rw [heCtr_var u r']
            have hlen1 : length ((varLoopCenters (varPos u.1))[r'.1]'(by
                rw [varLoopCenters_length]; exact r'.2))
                ((varLoopPoints (varPos u.1))[r.1]'(by
                  rw [varLoopPoints_length]; exact r.2)) = 1 := by
              rw [varLoopCenters_getElem _ _ r'.2, varLoopPoints_getElem _ _ r.2]
              rw [shiftGrid_length]
              have h := loopStep_adj_succ (k := 2 * r'.1 + 1) (by omega)
              have hmod : (2 * r'.1 + 1 + 1) % 256 = 2 * r.1 := by dsimp [r']; omega
              rw [hmod] at h
              exact h
            exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)
        · have hvuf : val ψ.distinctVars[u.1] = false := by
            cases h : val ψ.distinctVars[u.1] with
            | false => rfl
            | true => exact (hvu h).elim
          by_cases hodd : r.1 % 2 = 1
          · refine ⟨eCtr (Sum.inl (u, r)), ?_⟩
            have hmem : eCtr (Sum.inl (u, r)) ∈ S := by
              simp [S, chosen, chosenBool_inl_iff, vflag, hvuf, hodd]
            simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
            rw [heCtr_var u r]
            have hlen1 : length ((varLoopCenters (varPos u.1))[r.1]'(by
                rw [varLoopCenters_length]; exact r.2))
                ((varLoopPoints (varPos u.1))[r.1]'(by
                  rw [varLoopPoints_length]; exact r.2)) = 1 := by
              rw [varLoopCenters_getElem _ _ r.2, varLoopPoints_getElem _ _ r.2]
              rw [shiftGrid_length]
              have h := loopStep_adj_succ (k := 2 * r.1) (by omega)
              have hmod : (2 * r.1 + 1) % 256 = 2 * r.1 + 1 := by omega
              rw [hmod] at h
              unfold length at h ⊢; omega
            exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)
          · let r' : Fin 128 := ⟨(r.1 + 127) % 128, by omega⟩
            refine ⟨eCtr (Sum.inl (u, r')), ?_⟩
            have hmem : eCtr (Sum.inl (u, r')) ∈ S := by
              simp only [S, Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
                exists_eq_right, chosen, Finset.mem_filter, Finset.mem_univ, true_and,
                chosenBool_inl_iff, vflag]
              right; exact ⟨hvuf, by dsimp [r']; omega⟩
            simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
            rw [heCtr_var u r']
            have hlen1 : length ((varLoopCenters (varPos u.1))[r'.1]'(by
                rw [varLoopCenters_length]; exact r'.2))
                ((varLoopPoints (varPos u.1))[r.1]'(by
                  rw [varLoopPoints_length]; exact r.2)) = 1 := by
              rw [varLoopCenters_getElem _ _ r'.2, varLoopPoints_getElem _ _ r.2]
              rw [shiftGrid_length]
              have h := loopStep_adj_succ (k := 2 * r'.1 + 1) (by omega)
              have hmod : (2 * r'.1 + 1 + 1) % 256 = 2 * r.1 := by dsimp [r']; omega
              rw [hmod] at h
              exact h
            exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)
      · -- Wire point `(i, r)`
        rw [hePt_wire i r]
        have hp := route_properties hd hB i.2
        rcases layoutUnitRoute_cons_cons hd hB i.2 with ⟨q₀, q₁, rest, hr_eq⟩
        · have hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1 :=
            hr_eq ▸ hp.2.2.2.2.2.2.2.2.1
          have hr_len : 2 * wireK i = 72 + 80 * rest.length := by
            have := (hwire_len i).1; rw [hr_eq, wirePoints_length] at this; exact this.symm
          by_cases hlit : val occs[i.1].lit.1 = occs[i.1].lit.2
          · -- Literal is TRUE: odd wire centers + loop tap center are active!
            by_cases hr0 : r.1 = 0
            · -- Covered by loop tap center!
              have hu_lt : ψ.distinctVars.idxOf occs[i.1].lit.1 < nv := hp.1
              let u : Fin nv := ⟨ψ.distinctVars.idxOf occs[i.1].lit.1, hu_lt⟩
              have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
                isCardinalDir_sub_of_length_eq_one (hunit (q₀, q₁)
                  (by simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
                    List.mem_cons, true_or]))
              have htap := tapIndex_spec hd0 occs[i.1].lit.2
              let c : Fin 128 := ⟨tapIndex (q₁.1 - q₀.1, q₁.2 - q₀.2) occs[i.1].lit.2, htap.1⟩
              refine ⟨eCtr (Sum.inl (u, c)), ?_⟩
              have hv_eq : ψ.distinctVars[u.1] = occs[i.1].lit.1 := by
                have hmem_dv : occs[i.1].lit.1 ∈ ψ.distinctVars :=
                  CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences (List.getElem_mem i.2))
                exact List.getElem_idxOf hu_lt
              have hmem : eCtr (Sum.inl (u, c)) ∈ S := by
                simp only [S, Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
                  exists_eq_right, chosen, Finset.mem_filter, Finset.mem_univ, true_and,
                  chosenBool_inl_iff, vflag, hv_eq]
                cases hpol : occs[i.1].lit.2
                · right
                  refine ⟨by rw [hlit, hpol], ?_⟩
                  dsimp [c]; rw [htap.2.1, hpol]; rfl
                · left
                  refine ⟨by rw [hlit, hpol], ?_⟩
                  dsimp [c]; rw [htap.2.1, hpol]; rfl
              simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
              rw [heCtr_var u c]
              have hq0 : varPos u.1 = q₀ := by
                have := hp.2.2.2.2.1; rw [hr_eq] at this; exact (Option.some.inj this).symm
              have hadj := wirePoints_zero_adj_tap occs[i.1].lit.2 hunit
              dsimp only at hadj
              have hlen1 : length
                  ((varLoopCenters (varPos u.1))[c.1]'(by rw [varLoopCenters_length]; exact c.2))
                  ((wirePoints occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
                    rw [(hwire_len i).1]; exact r.2)) = 1 := by
                have hr_zero : (wirePoints occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
                    rw [(hwire_len i).1]; exact r.2) =
                    (wirePoints occs[i.1].lit.2 (q₀ :: q₁ :: rest))[0]'(by
                      rw [wirePoints_length]; omega) := by
                  simp [hr_eq, hr0]
                rw [hr_zero, hq0]
                dsimp only [c]
                unfold length at hadj ⊢; omega
              exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)
            · -- `r > 0`: covered by `r` (if `r` odd) or `r - 1` (if `r` even)
              by_cases hodd : r.1 % 2 = 1
              · refine ⟨eCtr (Sum.inr ⟨i, r⟩), ?_⟩
                have hmem : eCtr (Sum.inr ⟨i, r⟩) ∈ S := by
                  simp only [S, Finset.mem_map, Equiv.coe_toEmbedding,
                    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, chosen, Finset.mem_filter,
                    Finset.mem_univ, true_and, chosenBool_inr_iff, wflag, decide_eq_true_eq]
                  left; exact ⟨hlit, hodd⟩
                simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
                rw [heCtr_wire i r]
                exact wireCenter_adj_wirePoint_same _ hr_eq hunit _ _
              · let r' : Fin (2 * wireK i) := ⟨r.1 - 1, by omega⟩
                refine ⟨eCtr (Sum.inr ⟨i, r'⟩), ?_⟩
                have hmem : eCtr (Sum.inr ⟨i, r'⟩) ∈ S := by
                  simp only [S, Finset.mem_map, Equiv.coe_toEmbedding,
                    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, chosen, Finset.mem_filter,
                    Finset.mem_univ, true_and, chosenBool_inr_iff, wflag, decide_eq_true_eq]
                  left; exact ⟨hlit, by dsimp [r']; omega⟩
                simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
                rw [heCtr_wire i r']
                exact wireCenter_prev_adj_wirePoint _ hr_eq hunit (by omega) _ _
          · -- Literal is FALSE: even wire centers are active!
            by_cases heven : r.1 % 2 = 0
            · refine ⟨eCtr (Sum.inr ⟨i, r⟩), ?_⟩
              have hmem : eCtr (Sum.inr ⟨i, r⟩) ∈ S := by
                simp only [S, Finset.mem_map, Equiv.coe_toEmbedding,
                  EmbeddingLike.apply_eq_iff_eq, exists_eq_right, chosen, Finset.mem_filter,
                  Finset.mem_univ, true_and, chosenBool_inr_iff, wflag, decide_eq_false_iff_not]
                right; exact ⟨hlit, heven⟩
              simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
              rw [heCtr_wire i r]
              exact wireCenter_adj_wirePoint_same _ hr_eq hunit _ _
            · let r' : Fin (2 * wireK i) := ⟨r.1 - 1, by omega⟩
              refine ⟨eCtr (Sum.inr ⟨i, r'⟩), ?_⟩
              have hmem : eCtr (Sum.inr ⟨i, r'⟩) ∈ S := by
                simp only [S, Finset.mem_map, Equiv.coe_toEmbedding,
                  EmbeddingLike.apply_eq_iff_eq, exists_eq_right, chosen, Finset.mem_filter,
                  Finset.mem_univ, true_and, chosenBool_inr_iff, wflag, decide_eq_false_iff_not]
                right; exact ⟨hlit, by dsimp [r']; omega⟩
              simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
              rw [heCtr_wire i r']
              exact wireCenter_prev_adj_wirePoint _ hr_eq hunit (by omega) _ _
      · -- Clause point `j`: pick a TRUE literal in `ψ[j]`.
        rw [hePt_clause j]
        have hcl_sat : Clause.eval val ψ[j.1] = true :=
          (CNF.eval_eq_true_iff val ψ).mp hval ψ[j.1] (List.getElem_mem j.2)
        obtain ⟨lit, hlit_mem, hlit_val⟩ := (Clause.eval_eq_true_iff val ψ[j.1]).mp hcl_sat
        obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hlit_mem
        have hocc_mem : (⟨j.1, pos, ψ[j.1][pos]⟩ : Occurrence ℕ) ∈ occs :=
          mem_occurrences.mpr ⟨j.2, hpos, rfl⟩
        obtain ⟨i, hi, hget_i⟩ := List.getElem_of_mem hocc_mem
        let iFin : Fin ne := ⟨i, hi⟩
        have hlast_lt : 2 * wireK iFin - 1 < 2 * wireK iFin := by
          have := hwireK_pos iFin; omega
        let lastR : Fin (2 * wireK iFin) := ⟨2 * wireK iFin - 1, hlast_lt⟩
        refine ⟨eCtr (Sum.inr ⟨iFin, lastR⟩), ?_⟩
        have hmem : eCtr (Sum.inr ⟨iFin, lastR⟩) ∈ S := by
          simp only [S, Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
            exists_eq_right, chosen, Finset.mem_filter, Finset.mem_univ, true_and,
            chosenBool_inr_iff, wflag, decide_eq_true_eq]
          left
          refine ⟨by simpa [iFin, hget_i] using hlit_val, ?_⟩
          dsimp [lastR]; have := hwireK_pos iFin; omega
        simp only [rad, hmem, ↓reduceIte, NNReal.coe_one]
        rw [heCtr_wire iFin lastR]
        have hp := route_properties hd hB hi
        obtain ⟨q₀, q₁, rest, hr_eq⟩ := layoutUnitRoute_cons_cons hd hB hi
        have hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1 :=
          hr_eq ▸ hp.2.2.2.2.2.2.2.2.1
        have hqL : (q₀ :: q₁ :: rest).getLast (by simp) = clausePos j.1 := by
          have := hp.2.2.2.2.2.1
          rw [hr_eq, List.getLast?_eq_some_getLast (by simp)] at this
          have hcl_j : occs[i].clause = j.1 := congrArg Occurrence.clause hget_i
          simpa [clausePos, G, nv, occs, hcl_j] using Option.some.inj this
        have h2k : 2 * wireK iFin = 72 + 80 * rest.length := by
          have := (hwire_len iFin).2; rw [hr_eq, wireCenters_length] at this; exact this.symm
        have hadj := wireCenters_last_adj_clause occs[i].lit.2 hunit
        dsimp only at hadj
        rw [hqL] at hadj
        have hlen1 : length
            ((wireCenters occs[iFin.1].lit.2 (layoutUnitRoute ψ d B iFin.1))[lastR.1]'(by
              rw [(hwire_len iFin).2]; exact lastR.2))
            (scaleGrid (clausePos j.1)) = 1 := by
          simpa [iFin, lastR, hr_eq, h2k] using hadj
        exact le_of_eq ((norm_gridToPoint2_sub_eq_one_iff_length _ _).mpr hlen1)
    · -- Squared-radius sum equals `S.card = chosen.card = layoutBudget`.
      rw [squaredRadiusSum_eq_sum]
      have hsum_rad : ∑ idx : Fin ctrs.length, (rad idx : ℝ) ^ 2 = (S.card : ℝ) := by
        have hterm : ∀ idx : Fin ctrs.length, (rad idx : ℝ) ^ 2 = if idx ∈ S then 1 else 0 := by
          intro idx; by_cases h : idx ∈ S <;> simp [rad, h]
        simp_rw [hterm]
        simp
      rw [hsum_rad, Finset.card_map, hbudget_eq]
      have hcard_chosen : chosen.card = 64 * nv + ∑ i : Fin ne, wireK i :=
        chosen_card_eq wireK vflag wflag
      exact_mod_cast le_of_eq hcard_chosen

private lemma layout_unitDiskCover_of_covers {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hclauses : ∀ c ∈ ψ, c ≠ [])
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {r : Fin (layoutCenters ψ d B).length → NNReal}
    (hcov : (StaticDCInstance.mk
      (fun (j : Fin (layoutPoints ψ d B).length) => gridToPoint2 (layoutPoints ψ d B)[j.1])
      (fun (i : Fin (layoutCenters ψ d B).length) =>
        gridToPoint2 (layoutCenters ψ d B)[i.1])).Covers r)
    (hsum : squaredRadiusSum r ≤ (layoutBudget ψ d B : ℝ)) :
    ∃ S : Finset (Fin (layoutCenters ψ d B).length),
      (∀ j : Fin (layoutPoints ψ d B).length, ∃ i ∈ S,
        ‖gridToPoint2 (layoutCenters ψ d B)[i.1] - gridToPoint2 (layoutPoints ψ d B)[j.1]‖ = 1) ∧
      S.card ≤ 64 * ψ.distinctVars.length +
        ∑ i : Fin (occurrences ψ).length, layoutWireK ψ d B i := by
  have hwire_len := layoutWire_lengths hd hB
  have hex_wire_for_clause :
      ∀ j : Fin ψ.length, ∃ i : Fin (occurrences ψ).length, (occurrences ψ)[i.1].clause = j.1 := by
    intro j
    have hcj_ne : ψ[j.1] ≠ [] := hclauses ψ[j.1] (List.getElem_mem j.2)
    have hpos : 0 < ψ[j.1].length := List.length_pos_of_ne_nil hcj_ne
    have hmem : (⟨j.1, 0, ψ[j.1][0]'hpos⟩ : Occurrence ℕ) ∈ occurrences ψ :=
      mem_occurrences.mpr ⟨j.2, hpos, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, congrArg Occurrence.clause hget⟩
  have hPpar : ∀ j : Fin (layoutPoints ψ d B).length,
      ((layoutPoints ψ d B)[j.1].1 + (layoutPoints ψ d B)[j.1].2) % 2 = 0 := by
    intro j
    obtain ⟨x, rfl⟩ := (layoutPtEquiv hd hB).surjective j
    rcases x with (⟨u, idx⟩ | ⟨i, idx⟩) | cl
    · rw [layoutPtEquiv_var hd hB u idx]
      exact (varLoopPoints_mem_props (List.getElem_mem _)).1
    · rw [layoutPtEquiv_wire hd hB i idx]
      have hp := route_properties hd hB i.2
      obtain ⟨q₀, q₁, rest, hr⟩ := layoutUnitRoute_cons_cons hd hB i.2
      have hmem : (wirePoints (occurrences ψ)[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[idx.1]'(by
          rw [(hwire_len i).1]; exact idx.2) ∈
            wirePoints (occurrences ψ)[i.1].lit.2 (q₀ :: q₁ :: rest) := by
        simp [hr]
      exact (wirePoints_mem_props _ (hr ▸ hp.2.2.2.2.2.2.2.2.1) hmem).1
    · rw [layoutPtEquiv_clause hd hB cl, scaleGrid_fst, scaleGrid_snd]; omega
  have hYpar : ∀ i : Fin (layoutCenters ψ d B).length,
      ((layoutCenters ψ d B)[i.1].1 + (layoutCenters ψ d B)[i.1].2) % 2 = 1 := by
    intro i
    obtain ⟨x, rfl⟩ := (layoutCtrEquiv hd hB).surjective i
    rcases x with ⟨u, idx⟩ | ⟨w, idx⟩
    · rw [layoutCtrEquiv_var hd hB u idx]
      exact (varLoopCenters_mem_props (List.getElem_mem _)).1
    · rw [layoutCtrEquiv_wire hd hB w idx]
      have hp := route_properties hd hB w.2
      obtain ⟨q₀, q₁, rest, hr⟩ := layoutUnitRoute_cons_cons hd hB w.2
      have hmem : (wireCenters (occurrences ψ)[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[idx.1]'(by
          rw [(hwire_len w).2]; exact idx.2) ∈
            wireCenters (occurrences ψ)[w.1].lit.2 (q₀ :: q₁ :: rest) := by
        simp [hr]
      exact (wireCenters_mem_props _ (hr ▸ hp.2.2.2.2.2.2.2.2.1) hmem).1
  have hPgrid : ∀ j : Fin (layoutPoints ψ d B).length,
      IsSpacedGridLine (layoutPoints ψ d B)[j.1].1 ∨
      IsSpacedGridLine (layoutPoints ψ d B)[j.1].2 := by
    intro j
    obtain ⟨x, rfl⟩ := (layoutPtEquiv hd hB).surjective j
    rcases x with (⟨u, idx⟩ | ⟨i, idx⟩) | cl
    · rw [layoutPtEquiv_var hd hB u idx]
      exact (varLoopPoints_mem_props (List.getElem_mem _)).2.1
    · rw [layoutPtEquiv_wire hd hB i idx]
      have hp := route_properties hd hB i.2
      obtain ⟨q₀, q₁, rest, hr⟩ := layoutUnitRoute_cons_cons hd hB i.2
      have hmem : (wirePoints (occurrences ψ)[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[idx.1]'(by
          rw [(hwire_len i).1]; exact idx.2) ∈
            wirePoints (occurrences ψ)[i.1].lit.2 (q₀ :: q₁ :: rest) := by
        simp [hr]
      exact (wirePoints_mem_props _ (hr ▸ hp.2.2.2.2.2.2.2.2.1) hmem).2
    · rw [layoutPtEquiv_clause hd hB cl]; left; rw [isSpacedGridLine_iff, scaleGrid_fst]; omega
  have hYgrid : ∀ i : Fin (layoutCenters ψ d B).length,
      IsSpacedGridLine (layoutCenters ψ d B)[i.1].1 ∨
      IsSpacedGridLine (layoutCenters ψ d B)[i.1].2 := by
    intro i
    obtain ⟨x, rfl⟩ := (layoutCtrEquiv hd hB).surjective i
    rcases x with ⟨u, idx⟩ | ⟨w, idx⟩
    · rw [layoutCtrEquiv_var hd hB u idx]
      exact (varLoopCenters_mem_props (List.getElem_mem _)).2.1
    · rw [layoutCtrEquiv_wire hd hB w idx]
      have hp := route_properties hd hB w.2
      obtain ⟨q₀, q₁, rest, hr⟩ := layoutUnitRoute_cons_cons hd hB w.2
      have hmem : (wireCenters (occurrences ψ)[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[idx.1]'(by
          rw [(hwire_len w).2]; exact idx.2) ∈
            wireCenters (occurrences ψ)[w.1].lit.2 (q₀ :: q₁ :: rest) := by
        simp [hr]
      exact (wireCenters_mem_props _ (hr ▸ hp.2.2.2.2.2.2.2.2.1) hmem).2
  have hunit_cov : ∀ j : Fin (layoutPoints ψ d B).length,
      ∃ i : Fin (layoutCenters ψ d B).length,
        ‖gridToPoint2 (layoutCenters ψ d B)[i.1] - gridToPoint2 (layoutPoints ψ d B)[j.1]‖ = 1 := by
    intro j
    obtain ⟨x, rfl⟩ := (layoutPtEquiv hd hB).surjective j
    rcases x with (⟨u, idx⟩ | ⟨w, idx⟩) | cl
    · refine ⟨layoutCtrEquiv hd hB (Sum.inl (u, idx)), ?_⟩
      rw [layoutCtrEquiv_var hd hB u idx, layoutPtEquiv_var hd hB u idx,
        norm_gridToPoint2_sub_eq_one_iff_length]
      rw [varLoopCenters_getElem _ _ idx.2, varLoopPoints_getElem _ _ idx.2, shiftGrid_length]
      have h := loopStep_adj_succ (k := 2 * idx.1) (by omega)
      have hmod : (2 * idx.1 + 1) % 256 = 2 * idx.1 + 1 := by omega
      rw [hmod] at h; unfold length at h ⊢; omega
    · refine ⟨layoutCtrEquiv hd hB (Sum.inr ⟨w, idx⟩), ?_⟩
      rw [layoutCtrEquiv_wire hd hB w idx, layoutPtEquiv_wire hd hB w idx,
        norm_gridToPoint2_sub_eq_one_iff_length]
      have hp := route_properties hd hB w.2
      obtain ⟨q₀, q₁, rest, hr⟩ := layoutUnitRoute_cons_cons hd hB w.2
      have h2k : 2 * layoutWireK ψ d B w = 72 + 80 * rest.length := by
        have := (hwire_len w).1; rw [hr, wirePoints_length] at this; exact this.symm
      have hadj := wireVertices_adj_succ (occurrences ψ)[w.1].lit.2
        (hr ▸ hp.2.2.2.2.2.2.2.2.1) (2 * idx.1) (by omega)
      have h1 : (wireCenters (occurrences ψ)[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[idx.1]'(by
          rw [(hwire_len w).2]; exact idx.2) =
          (wireVertices (occurrences ψ)[w.1].lit.2 (q₀ :: q₁ :: rest))[2 * idx.1 + 1]'(by
            rw [wireVertices_length]; omega) := by
        simpa [hr] using
          wireCenters_getElem_eq (occurrences ψ)[w.1].lit.2 q₀ q₁ rest idx.1 (by omega)
      have h2 : (wirePoints (occurrences ψ)[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[idx.1]'(by
          rw [(hwire_len w).1]; exact idx.2) =
          (wireVertices (occurrences ψ)[w.1].lit.2 (q₀ :: q₁ :: rest))[2 * idx.1]'(by
            rw [wireVertices_length]; omega) := by
        simpa [hr] using
          wirePoints_getElem_eq (occurrences ψ)[w.1].lit.2 q₀ q₁ rest idx.1 (by omega)
      rw [h1, h2]; unfold length at hadj ⊢; omega
    · obtain ⟨w, hw_cl⟩ := hex_wire_for_clause cl
      have hlast_lt : 2 * layoutWireK ψ d B w - 1 < 2 * layoutWireK ψ d B w := by
        have := layoutWireK_pos ψ d B w; omega
      let lastR : Fin (2 * layoutWireK ψ d B w) := ⟨2 * layoutWireK ψ d B w - 1, hlast_lt⟩
      refine ⟨layoutCtrEquiv hd hB (Sum.inr ⟨w, lastR⟩), ?_⟩
      rw [layoutCtrEquiv_wire hd hB w lastR, layoutPtEquiv_clause hd hB cl,
        norm_gridToPoint2_sub_eq_one_iff_length]
      have hp := route_properties hd hB w.2
      obtain ⟨q₀, q₁, rest, hr⟩ := layoutUnitRoute_cons_cons hd hB w.2
      have hqL : (q₀ :: q₁ :: rest).getLast (by simp) =
          Graph.drawingPosition (SAT.incidenceGraph ψ) d (ψ.distinctVars.length + cl.1) := by
        have := hp.2.2.2.2.2.1
        rw [hr, List.getLast?_eq_some_getLast (by simp)] at this
        simpa [hw_cl] using Option.some.inj this
      have h2k : 2 * layoutWireK ψ d B w = 72 + 80 * rest.length := by
        have := (hwire_len w).2; rw [hr, wireCenters_length] at this; exact this.symm
      have hadj := wireCenters_last_adj_clause (occurrences ψ)[w.1].lit.2
        (hr ▸ hp.2.2.2.2.2.2.2.2.1)
      dsimp only at hadj
      rw [hqL] at hadj
      simpa [lastR, hr, h2k] using hadj
  obtain ⟨S, hScov, hScard_le⟩ :=
    exists_unitDiskCover_le_of_covers
      (P := fun j : Fin (layoutPoints ψ d B).length => (layoutPoints ψ d B)[j.1])
      (Y := fun i : Fin (layoutCenters ψ d B).length => (layoutCenters ψ d B)[i.1])
      hPpar hYpar hPgrid hYgrid hunit_cov hcov
  refine ⟨S, hScov, ?_⟩
  have hreal : (S.card : ℝ) ≤ (layoutBudget ψ d B : ℝ) := hScard_le.trans hsum
  have hnat : S.card ≤ layoutBudget ψ d B := by exact_mod_cast hreal
  rwa [layoutBudget_eq_sum ψ d B] at hnat

private lemma satisfiable_of_layout_covers {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hclauses : ∀ c ∈ ψ, c ≠ [])
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B) :
    (∃ r : Fin (layoutCenters ψ d B).length → NNReal,
      (StaticDCInstance.mk
        (fun (j : Fin (layoutPoints ψ d B).length) => gridToPoint2 (layoutPoints ψ d B)[j.1])
        (fun (i : Fin (layoutCenters ψ d B).length) =>
          gridToPoint2 (layoutCenters ψ d B)[i.1])).Covers r ∧
      squaredRadiusSum r ≤ (layoutBudget ψ d B : ℝ)) →
    ψ.Satisfiable := by
    classical
    let G := SAT.incidenceGraph ψ
    let nv := ψ.distinctVars.length
    let nc := ψ.length
    let occs := occurrences ψ
    let ne := occs.length
    let pts := layoutPoints ψ d B
    let ctrs := layoutCenters ψ d B
    let varPos (u : ℕ) : ℤ × ℤ := Graph.drawingPosition G d u
    let clausePos (j : ℕ) : ℤ × ℤ := Graph.drawingPosition G d (nv + j)
    let wireK := layoutWireK ψ d B
    have hwireK_pos : ∀ i : Fin ne, 1 ≤ wireK i := layoutWireK_pos ψ d B
    have hwire_len : ∀ i : Fin ne,
        (wirePoints occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1)).length = 2 * wireK i ∧
        (wireCenters occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1)).length = 2 * wireK i :=
      layoutWire_lengths hd hB
    let eCtr : (Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i)) ≃ Fin ctrs.length :=
      layoutCtrEquiv hd hB
    have heCtr_var : ∀ (u : Fin nv) (r : Fin 128),
        ctrs[(eCtr (Sum.inl (u, r))).1] =
          (varLoopCenters (varPos u.1))[r.1]'(by rw [varLoopCenters_length]; exact r.2) :=
      layoutCtrEquiv_var hd hB
    have heCtr_wire : ∀ (i : Fin ne) (r : Fin (2 * wireK i)),
        ctrs[(eCtr (Sum.inr ⟨i, r⟩)).1] =
          (wireCenters occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
            rw [(hwire_len i).2]; exact r.2) :=
      layoutCtrEquiv_wire hd hB
    let ePt : ((Fin nv × Fin 128 ⊕ Σ i : Fin ne, Fin (2 * wireK i)) ⊕ Fin nc) ≃ Fin pts.length :=
      layoutPtEquiv hd hB
    have hePt_var : ∀ (u : Fin nv) (r : Fin 128),
        pts[(ePt (Sum.inl (Sum.inl (u, r)))).1] =
          (varLoopPoints (varPos u.1))[r.1]'(by rw [varLoopPoints_length]; exact r.2) :=
      layoutPtEquiv_var hd hB
    have hePt_wire : ∀ (i : Fin ne) (r : Fin (2 * wireK i)),
        pts[(ePt (Sum.inl (Sum.inr ⟨i, r⟩))).1] =
          (wirePoints occs[i.1].lit.2 (layoutUnitRoute ψ d B i.1))[r.1]'(by
            rw [(hwire_len i).1]; exact r.2) :=
      layoutPtEquiv_wire hd hB
    have hePt_clause : ∀ j : Fin nc, pts[(ePt (Sum.inr j)).1] = scaleGrid (clausePos j.1) :=
      layoutPtEquiv_clause hd hB
    rintro ⟨r, hcov, hsum⟩
    obtain ⟨S, hScov, hScard_nat⟩ := layout_unitDiskCover_of_covers hd hclauses hB hcov hsum
    change S.card ≤ 64 * nv + ∑ w : Fin ne, wireK w at hScard_nat
    -- Pull `S` back along `eCtr` into per-variable and per-wire slices.
    let Svar (u : Fin nv) : Finset (Fin 128) :=
      Finset.univ.filter fun idx => eCtr (Sum.inl (u, idx)) ∈ S
    let Swire (w : Fin ne) : Finset (Fin (2 * wireK w)) :=
      Finset.univ.filter fun idx => eCtr (Sum.inr ⟨w, idx⟩) ∈ S
    have hScard_decomp : S.card = (∑ u : Fin nv, (Svar u).card) + ∑ w : Fin ne, (Swire w).card := by
      have hS_eq : S =
          (Finset.univ.biUnion fun u : Fin nv =>
            (Svar u).image fun idx => eCtr (Sum.inl (u, idx))) ∪
          (Finset.univ.biUnion fun w : Fin ne =>
            (Swire w).image fun idx => eCtr (Sum.inr ⟨w, idx⟩)) := by
        ext i
        obtain ⟨tag, rfl⟩ := eCtr.surjective i
        rcases tag with ⟨u, idx⟩ | ⟨w, idx⟩
        · simp [Svar, Swire]
        · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, Sum.inl_ne_inr, and_false,
            exists_false, false_or, Sum.inr.injEq, Sigma.mk.inj_iff, Swire, Finset.mem_filter]
          constructor
          · intro h; exact ⟨w, idx, h, rfl, HEq.rfl⟩
          · rintro ⟨_, _, h, rfl, rfl⟩; exact h
      rw [hS_eq, Finset.card_union_of_disjoint]
      · congr 1
        · rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _
              (fun a b h => by have := eCtr.injective h; simpa using this)
          · intro u₁ _ u₂ _ hne
            refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
            simp only [Finset.mem_image] at hx₁ hx₂
            obtain ⟨_, _, rfl⟩ := hx₁
            obtain ⟨_, _, h⟩ := hx₂
            exact hne (congrArg Prod.fst (Sum.inl.inj (eCtr.injective h))).symm
        · rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun w _ => Finset.card_image_of_injective _
              (fun a b h => by have := eCtr.injective h; simpa using this)
          · intro w₁ _ w₂ _ hne
            refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
            simp only [Finset.mem_image] at hx₁ hx₂
            obtain ⟨_, _, rfl⟩ := hx₁
            obtain ⟨_, _, h⟩ := hx₂
            exact hne (congrArg Sigma.fst (Sum.inr.inj (eCtr.injective h))).symm
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, _, _, rfl⟩ := hx₁
        obtain ⟨_, _, _, _, h⟩ := hx₂
        have := eCtr.injective h
        cases this
    -- Apply variable loop forcing to every `u : Fin nv`.
    have hvar_cov : ∀ (u : Fin nv) (idx : Fin 128),
        idx ∈ Svar u ∨ ⟨(idx.1 + 127) % 128, by omega⟩ ∈ Svar u := by
      intro u idx
      obtain ⟨cIdx, hcS, hcDist⟩ := hScov (ePt (Sum.inl (Sum.inl (u, idx))))
      obtain ⟨tag, rfl⟩ := eCtr.surjective cIdx
      rw [hePt_var u idx, norm_gridToPoint2_sub_eq_one_iff_length] at hcDist
      rcases tag with ⟨u', c'⟩ | ⟨w, s⟩
      · rw [heCtr_var u' c'] at hcDist
        rw [varLoopCenters_getElem _ _ c'.2, varLoopPoints_getElem _ _ idx.2] at hcDist
        have hu_eq : u' = u := by
          by_contra hne_u
          have hpos_ne : varPos u'.1 ≠ varPos u.1 := fun h =>
            hne_u (Fin.ext (Graph.OrthogonalDrawing.drawingPosition_injOn hd
              (by simp only [SAT.incidenceGraph, List.mem_range]; omega)
              (by simp only [SAT.incidenceGraph, List.mem_range]; omega) h))
          have hlb1 := loopStep_bounds (k := 2 * c'.1 + 1) (by omega)
          have hlb2 := loopStep_bounds (k := 2 * idx.1) (by omega)
          have h1 : (varPos u'.1).1 ≠ (varPos u.1).1 ∨ (varPos u'.1).2 ≠ (varPos u.1).2 := by
            by_contra h; push Not at h; exact hpos_ne (Prod.ext h.1 h.2)
          unfold length at hcDist
          simp only [shiftGrid_fst, shiftGrid_snd] at hcDist
          rcases h1 with h1 | h1 <;> omega
        subst hu_eq
        rw [shiftGrid_length] at hcDist
        have hadj := (loopStep_unit_adj_iff (a := 2 * c'.1 + 1) (b := 2 * idx.1)
          (by omega) (by omega)).mp hcDist
        have hc_in : c' ∈ Svar u' := by
          simp only [Svar, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcS
        rcases hadj with h1 | h2
        · right
          have : c' = ⟨(idx.1 + 127) % 128, by omega⟩ := by ext; dsimp only; omega
          rwa [← this]
        · left
          have : c' = idx := by ext; omega
          rwa [← this]
      · rw [heCtr_wire w s] at hcDist
        have hsymm : length
            ((varLoopPoints (varPos u.1))[idx.1]'(by rw [varLoopPoints_length]; exact idx.2))
            ((wireCenters occs[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[s.1]'(by
              rw [(hwire_len w).2]; exact s.2)) = 1 := by
          unfold length at hcDist ⊢; omega
        exact (varPoint_not_adj_wireCenter hd hB u.2 idx.2 w.2
          (by rw [(hwire_len w).2]; exact s.2) hsymm).elim
    have hvar_force : ∀ u : Fin nv, 64 ≤ (Svar u).card ∧
        ((Svar u).card = 64 →
          (∀ c : Fin 128, c ∈ Svar u ↔ c.1 % 2 = 0) ∨
          (∀ c : Fin 128, c ∈ Svar u ↔ c.1 % 2 = 1)) :=
      fun u => varLoop_unitCover_forcing (Svar u) (hvar_cov u)
    -- Apply literal wire forcing to every `w : Fin ne`.
    let tapAct (w : Fin ne) : Bool :=
      decide (∃ (u : Fin nv) (c : Fin 128), c ∈ Svar u ∧
        length
          ((wirePoints occs[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[0]'(by
            rw [(hwire_len w).1]; have := hwireK_pos w; omega))
          ((varLoopCenters (varPos u.1))[c.1]'(by rw [varLoopCenters_length]; exact c.2)) = 1)
    have hwire_force : ∀ w : Fin ne, wireK w ≤ (Swire w).card ∧
        ((Swire w).card = wireK w →
          (⟨2 * wireK w - 1, by have := hwireK_pos w; omega⟩ : Fin (2 * wireK w)) ∈ Swire w →
          tapAct w = true) := by
      intro w
      refine wire_unitCover_forcing (hwireK_pos w) (Swire w) (tapAct w) ?_ ?_
      · -- Point `0` of wire `w`
        have h0lt : 0 < 2 * wireK w := by have := hwireK_pos w; omega
        obtain ⟨cIdx, hcS, hcDist⟩ := hScov (ePt (Sum.inl (Sum.inr ⟨w, ⟨0, h0lt⟩⟩)))
        obtain ⟨tag, rfl⟩ := eCtr.surjective cIdx
        rw [hePt_wire w ⟨0, h0lt⟩, norm_gridToPoint2_sub_eq_one_iff_length] at hcDist
        dsimp only at hcDist
        rcases tag with ⟨u, c⟩ | ⟨w', s⟩
        · rw [heCtr_var u c] at hcDist
          left
          simp only [tapAct, decide_eq_true_eq]
          refine ⟨u, c, ?_, ?_⟩
          · simp only [Svar, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hcS
          · unfold length at hcDist ⊢; omega
        · rw [heCtr_wire w' s] at hcDist
          have hsymm : length
              ((wirePoints occs[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[0]'(by
                rw [(hwire_len w).1]; exact h0lt))
              ((wireCenters occs[w'.1].lit.2 (layoutUnitRoute ψ d B w'.1))[s.1]'(by
                rw [(hwire_len w').2]; exact s.2)) = 1 := by
            unfold length at hcDist ⊢; omega
          by_cases hww : w' = w
          · subst hww
            have hp := route_properties hd hB w'.2
            obtain ⟨q₀, q₁, rest, hru⟩ := layoutUnitRoute_cons_cons hd hB w'.2
            have h2k : 2 * wireK w' = 72 + 80 * rest.length := by
              have := (hwire_len w').1; rw [hru, wirePoints_length] at this; exact this.symm
            have h1 : (wirePoints occs[w'.1].lit.2 (layoutUnitRoute ψ d B w'.1))[0]'(by
                rw [(hwire_len w').1]; exact h0lt) =
                (wireVertices occs[w'.1].lit.2 (q₀ :: q₁ :: rest))[0]'(by
                  rw [wireVertices_length]; omega) := by
              simpa [hru] using wirePoints_getElem_eq occs[w'.1].lit.2 q₀ q₁ rest 0 (by omega)
            have h2 : (wireCenters occs[w'.1].lit.2 (layoutUnitRoute ψ d B w'.1))[s.1]'(by
                rw [(hwire_len w').2]; exact s.2) =
                (wireVertices occs[w'.1].lit.2 (q₀ :: q₁ :: rest))[2 * s.1 + 1]'(by
                  rw [wireVertices_length]; omega) := by
              simpa [hru] using wireCenters_getElem_eq occs[w'.1].lit.2 q₀ q₁ rest s.1 (by omega)
            rw [h1, h2] at hsymm
            have hadj := same_wire_unit_adj occs[w'.1].lit.2 (hru ▸ hp.2.2.2.2.2.2.2.1)
              (hru ▸ hp.2.2.2.2.2.2.2.2.1) (by omega) (by omega) hsymm
            have hs0 : s = ⟨0, h0lt⟩ := by ext; dsimp only; omega
            right
            rw [← hs0]
            simp only [Swire, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hcS
          · exact (wirePoint_not_adj_other_wireCenter hd hB w.2 w'.2
              (fun h => hww (Fin.ext h.symm))
              (by rw [(hwire_len w).1]; exact h0lt)
              (by rw [(hwire_len w').2]; exact s.2) hsymm).elim
      · -- Point `idx > 0` of wire `w`
        intro idx hidx_pos
        obtain ⟨cIdx, hcS, hcDist⟩ := hScov (ePt (Sum.inl (Sum.inr ⟨w, idx⟩)))
        obtain ⟨tag, rfl⟩ := eCtr.surjective cIdx
        rw [hePt_wire w idx, norm_gridToPoint2_sub_eq_one_iff_length] at hcDist
        rcases tag with ⟨u, c⟩ | ⟨w', s⟩
        · rw [heCtr_var u c] at hcDist
          have hsymm : length
              ((wirePoints occs[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[idx.1]'(by
                rw [(hwire_len w).1]; exact idx.2))
              ((varLoopCenters (varPos u.1))[c.1]'(by rw [varLoopCenters_length]; exact c.2)) =
                1 := by
            unfold length at hcDist ⊢; omega
          have h0 := (wirePoint_adj_varCenter_iff hd hB w.2 (by rw [(hwire_len w).1]; exact idx.2)
            u.2 c.2 hsymm).1
          omega
        · rw [heCtr_wire w' s] at hcDist
          have hsymm : length
              ((wirePoints occs[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[idx.1]'(by
                rw [(hwire_len w).1]; exact idx.2))
              ((wireCenters occs[w'.1].lit.2 (layoutUnitRoute ψ d B w'.1))[s.1]'(by
                rw [(hwire_len w').2]; exact s.2)) = 1 := by
            unfold length at hcDist ⊢; omega
          by_cases hww : w' = w
          · subst hww
            have hp := route_properties hd hB w'.2
            obtain ⟨q₀, q₁, rest, hru⟩ := layoutUnitRoute_cons_cons hd hB w'.2
            have h2k : 2 * wireK w' = 72 + 80 * rest.length := by
              have := (hwire_len w').1; rw [hru, wirePoints_length] at this; exact this.symm
            have h1 : (wirePoints occs[w'.1].lit.2 (layoutUnitRoute ψ d B w'.1))[idx.1]'(by
                rw [(hwire_len w').1]; exact idx.2) =
                (wireVertices occs[w'.1].lit.2 (q₀ :: q₁ :: rest))[2 * idx.1]'(by
                  rw [wireVertices_length]; omega) := by
              simpa [hru] using wirePoints_getElem_eq occs[w'.1].lit.2 q₀ q₁ rest idx.1 (by omega)
            have h2 : (wireCenters occs[w'.1].lit.2 (layoutUnitRoute ψ d B w'.1))[s.1]'(by
                rw [(hwire_len w').2]; exact s.2) =
                (wireVertices occs[w'.1].lit.2 (q₀ :: q₁ :: rest))[2 * s.1 + 1]'(by
                  rw [wireVertices_length]; omega) := by
              simpa [hru] using wireCenters_getElem_eq occs[w'.1].lit.2 q₀ q₁ rest s.1 (by omega)
            rw [h1, h2] at hsymm
            have hadj := same_wire_unit_adj occs[w'.1].lit.2 (hru ▸ hp.2.2.2.2.2.2.2.1)
              (hru ▸ hp.2.2.2.2.2.2.2.2.1) (by omega) (by omega) hsymm
            have hs_in : s ∈ Swire w' := by
              simp only [Swire, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hcS
            rcases hadj with h1 | h2
            · right; have : s = idx := by ext; omega
              rwa [← this]
            · left; have : s = ⟨idx.1 - 1, by omega⟩ := by ext; dsimp only; omega
              rwa [← this]
          · exact (wirePoint_not_adj_other_wireCenter hd hB w.2 w'.2
              (fun h => hww (Fin.ext h.symm))
              (by rw [(hwire_len w).1]; exact idx.2)
              (by rw [(hwire_len w').2]; exact s.2) hsymm).elim
    -- Budget tightness forces exact equality on EVERY variable loop and EVERY wire!
    have hvar_sum_ge : 64 * nv ≤ ∑ u : Fin nv, (Svar u).card := by
      calc 64 * nv = ∑ _u : Fin nv, 64 := by simp [mul_comm]
        _ ≤ ∑ u : Fin nv, (Svar u).card := Finset.sum_le_sum fun u _ => (hvar_force u).1
    have hwire_sum_ge : ∑ w : Fin ne, wireK w ≤ ∑ w : Fin ne, (Swire w).card :=
      Finset.sum_le_sum fun w _ => (hwire_force w).1
    have hvar_eq : ∀ u : Fin nv, (Svar u).card = 64 := by
      intro u
      have hsum_eq : ∑ u' : Fin nv, (Svar u').card = 64 * nv := by omega
      by_contra hne_u
      have hgt : 64 < (Svar u).card := by have := (hvar_force u).1; omega
      have hlt : ∑ _u' : Fin nv, 64 < ∑ u' : Fin nv, (Svar u').card :=
        Finset.sum_lt_sum (fun u' _ => (hvar_force u').1) ⟨u, Finset.mem_univ u, hgt⟩
      simp [mul_comm] at hlt
      omega
    have hwire_eq : ∀ w : Fin ne, (Swire w).card = wireK w := by
      intro w
      have hsum_eq : ∑ w' : Fin ne, (Swire w').card = ∑ w' : Fin ne, wireK w' := by omega
      by_contra hne_w
      have hgt : wireK w < (Swire w).card := by have := (hwire_force w).1; omega
      have hlt : ∑ w' : Fin ne, wireK w' < ∑ w' : Fin ne, (Swire w').card :=
        Finset.sum_lt_sum (fun w' _ => (hwire_force w').1) ⟨w, Finset.mem_univ w, hgt⟩
      omega
    -- Extract the satisfying Boolean assignment `val : ℕ → Bool`!
    let val : ℕ → Bool := fun v =>
      if h : v ∈ ψ.distinctVars then
        decide ((⟨0, by omega⟩ : Fin 128) ∈ Svar ⟨ψ.distinctVars.idxOf v,
          List.idxOf_lt_length_of_mem h⟩)
      else false
    refine ⟨val, (CNF.eval_eq_true_iff val ψ).mpr ?_⟩
    intro c hc_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc_mem
    -- Clause point `j` must be covered by the final center of some incident wire `w`!
    obtain ⟨cIdx, hcS, hcDist⟩ := hScov (ePt (Sum.inr ⟨j, hj⟩))
    obtain ⟨tag, rfl⟩ := eCtr.surjective cIdx
    rw [hePt_clause ⟨j, hj⟩, norm_gridToPoint2_sub_eq_one_iff_length] at hcDist
    dsimp only at hcDist
    rcases tag with ⟨u, idx⟩ | ⟨w, s⟩
    · -- Clause point cannot be adjacent to a variable loop center (`pos_u ≠ pos_{nv+j}`).
      rw [heCtr_var u idx, varLoopCenters_getElem _ _ idx.2] at hcDist
      have hpos_ne : varPos u.1 ≠ clausePos j := fun h => by
        have := Graph.OrthogonalDrawing.drawingPosition_injOn hd
          (by simp only [SAT.incidenceGraph, List.mem_range]; omega)
          (by simp only [SAT.incidenceGraph, List.mem_range]; omega) h
        omega
      have hlb := loopStep_bounds (k := 2 * idx.1 + 1) (by omega)
      have h1 : (varPos u.1).1 ≠ (clausePos j).1 ∨ (varPos u.1).2 ≠ (clausePos j).2 := by
        by_contra h; push Not at h; exact hpos_ne (Prod.ext h.1 h.2)
      unfold length at hcDist
      simp only [shiftGrid_fst, shiftGrid_snd, scaleGrid_fst, scaleGrid_snd] at hcDist
      rcases h1 with h1 | h1 <;> omega
    · rw [heCtr_wire w s] at hcDist
      have hsymm : length (scaleGrid (clausePos j))
          ((wireCenters occs[w.1].lit.2 (layoutUnitRoute ψ d B w.1))[s.1]'(by
            rw [(hwire_len w).2]; exact s.2)) = 1 := by
        unfold length at hcDist ⊢; omega
      have hcl_last := clausePoint_adj_wireCenter_only_last hd hB hj w.2
        (by rw [(hwire_len w).2]; exact s.2) hsymm
      have hs_last : s = ⟨2 * wireK w - 1, by have := hwireK_pos w; omega⟩ := by
        ext; rw [hcl_last.2, (hwire_len w).2]
      have hlast_in : (⟨2 * wireK w - 1, by have := hwireK_pos w; omega⟩ :
          Fin (2 * wireK w)) ∈ Swire w := by
        rw [← hs_last]
        simp only [Swire, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcS
      have htap_true : tapAct w = true := (hwire_force w).2 (hwire_eq w) hlast_in
      simp only [tapAct, decide_eq_true_eq] at htap_true
      obtain ⟨u, cIdx', hc'_in, htap_dist⟩ := htap_true
      have htap_spec := wirePoint_adj_varCenter_iff hd hB w.2
        (by rw [(hwire_len w).1]; have := hwireK_pos w; omega) u.2 cIdx'.2 htap_dist
      obtain ⟨_, hu_eq, q₀, q₁, rest, hru, hc_tap⟩ := htap_spec
      have hp := route_properties hd hB w.2
      have hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1 :=
        hru ▸ hp.2.2.2.2.2.2.2.2.1
      have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
        isCardinalDir_sub_of_length_eq_one
          (hunit (q₀, q₁) (by simp only [List.consecutivePairs, List.tail_cons,
            List.zip_cons_cons, List.mem_cons, true_or]))
      have htap_par := (tapIndex_spec hd0 (occs[w.1]'w.2).lit.2).2.1
      have hvar_mode := (hvar_force u).2 (hvar_eq u)
      have hvar_mem : (occs[w.1]'w.2).lit.1 ∈ ψ.distinctVars :=
        CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences (List.getElem_mem w.2))
      have hu_fin : u = ⟨ψ.distinctVars.idxOf (occs[w.1]'w.2).lit.1,
          List.idxOf_lt_length_of_mem hvar_mem⟩ := Fin.ext hu_eq
      have hlit_holds : val (occs[w.1]'w.2).lit.1 = (occs[w.1]'w.2).lit.2 := by
        simp only [val, hvar_mem, ↓reduceDIte, ← hu_fin]
        rcases hvar_mode with heven | hodd
        · have h0in : (⟨0, by omega⟩ : Fin 128) ∈ Svar u := (heven ⟨0, by omega⟩).mpr rfl
          have hc_even : cIdx'.1 % 2 = 0 := (heven cIdx').mp hc'_in
          rw [hc_tap, htap_par] at hc_even
          cases hpol : (occs[w.1]'w.2).lit.2
          · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hc_even; omega
          · simp only [h0in, decide_true]
        · have h0out : (⟨0, by omega⟩ : Fin 128) ∉ Svar u := fun h => by
            have := (hodd ⟨0, by omega⟩).mp h; simp at this
          have hc_odd : cIdx'.1 % 2 = 1 := (hodd cIdx').mp hc'_in
          rw [hc_tap, htap_par] at hc_odd
          cases hpol : (occs[w.1]'w.2).lit.2
          · simp only [h0out, decide_false]
          · simp only [hpol, ↓reduceIte] at hc_odd; omega
      rw [Clause.eval_eq_true_iff]
      obtain ⟨h1, h2, h3⟩ := mem_occurrences.mp (List.getElem_mem w.2)
      refine ⟨(occs[w.1]'w.2).lit, ?_, hlit_holds⟩
      have hcl_j : (occs[w.1]'w.2).clause = j := hcl_last.1
      rw [h3]
      simp [hcl_j]

/-! ### Main equivalence theorem: `ψ.Satisfiable ↔ StaticDCInstance` cover within budget -/

/-- **Main Planar Macrocell Equivalence**: For any CNF formula `ψ` with all clauses nonempty,
any planar orthogonal drawing `d` of `SAT.incidenceGraph ψ`, and any per-segment subdivision
budget `B` dominating all route segment lengths, `ψ` is satisfiable if and only if the
`160`-scaled spaced-grid Stationary DC instance `(layoutPoints ψ d B, layoutCenters ψ d B)`
admits a continuous real disk cover of squared-radius sum at most `layoutBudget ψ d B`. -/
theorem satisfiable_iff_layout_covers {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hclauses : ∀ c ∈ ψ, c ≠ [])
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B) :
    ψ.Satisfiable ↔
      ∃ r : Fin (layoutCenters ψ d B).length → NNReal,
        (StaticDCInstance.mk
          (fun (j : Fin (layoutPoints ψ d B).length) => gridToPoint2 (layoutPoints ψ d B)[j.1])
          (fun (i : Fin (layoutCenters ψ d B).length) =>
            gridToPoint2 (layoutCenters ψ d B)[i.1])).Covers r ∧
        squaredRadiusSum r ≤ (layoutBudget ψ d B : ℝ) :=
  ⟨layout_covers_of_satisfiable hd hB, satisfiable_of_layout_covers hd hclauses hB⟩

/-- For a nonempty CNF formula, `layoutPoints` is nonempty. -/
theorem layout_nonempty {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hnonempty : ψ ≠ []) :
    (layoutPoints ψ d B) ≠ [] := by
  unfold layoutPoints
  intro h
  have hcl : ((List.range ψ.length).map fun j =>
      scaleGrid (Graph.drawingPosition (SAT.incidenceGraph ψ) d (ψ.distinctVars.length + j))) =
        [] := by
    simp only [List.append_eq_nil_iff] at h
    exact h.2
  have hlen := congrArg List.length hcl
  simp only [List.length_map, List.length_range, List.length_nil, List.length_eq_zero_iff] at hlen
  exact hnonempty hlen

end

end Papers.arxiv_2603_05286
