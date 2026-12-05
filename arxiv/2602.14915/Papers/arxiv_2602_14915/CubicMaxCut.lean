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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2602_14915.Ising
import Papers.arxiv_2602_14915.AmpTable
import Papers.arxiv_2602_14915.CubicGadget
import Papers.arxiv_2602_14915.CubicReduction
import Papers.arxiv_2602_14915.FourLin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-hardness of approximating Cubic MaxCut within `0.997` (Lemma 1 / `lem:BK`)

This module proves **Lemma 1** of the paper (Berman–Karpinski 1999, Theorem 1(1)) unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): distinguishing cubic
graphs `G` on `n ≥ 10` vertices with `maxCutSize G ≥ K` (and `n ≤ K ≤ 3 * n`) from those with
`1000 * maxCutSize G < 997 * K` is NP-hard (`gapCubicMaxCut_0997_npHard`), and consequently no
polynomial-time algorithm approximates MaxCut on cubic graphs within factor `0.997` unless
`P = NP` (`P_eq_NP_of_cubicMaxCut_approx_0997`).
-/

public section

open Finset Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

namespace Papers.arxiv_2602_14915

/-! ### Public problem definition: 0.997-GAP-CUBIC-MAX-CUT -/

/-- A `Cslib.Complexity.Graph` represents a valid cubic graph on at least `10` vertices when its
declared vertex list has no duplicates, has length at least `10`, and its induced simple graph
is `3`-regular. -/
@[expose] def IsValidCubicGraph (G : Cslib.Complexity.Graph) : Prop :=
  G.vertices.Nodup ∧ 10 ≤ G.vertices.length ∧ G.induced.IsRegularOfDegree 3

/-- The gap problem **0.997-GAP-CUBIC-MAX-CUT** (Lemma 1 / `lem:BK`):
given `(G, K)` where `G` is a cubic graph on `n ≥ 10` vertices (`G.vertices.Nodup`) and
`n ≤ K ≤ 3 * n`, distinguish instances with `K ≤ maxCutSize G.induced` from those with
`1000 * maxCutSize G.induced < 997 * K`. -/
@[expose] def GapCubicMaxCut : PromiseProblem (Cslib.Complexity.Graph × ℕ) where
  yes := {p | IsValidCubicGraph p.1 ∧ p.1.vertices.length ≤ p.2 ∧
    p.2 ≤ 3 * p.1.vertices.length ∧ p.2 ≤ maxCutSize p.1.induced}
  no := {p | IsValidCubicGraph p.1 ∧ p.1.vertices.length ≤ p.2 ∧
    p.2 ≤ 3 * p.1.vertices.length ∧ 1000 * maxCutSize p.1.induced < 997 * p.2}
  disjoint := Set.disjoint_left.2 fun p h1 h2 => by
    have h10 : 10 ≤ p.1.vertices.length := h1.1.2.1
    have hK : p.1.vertices.length ≤ p.2 := h1.2.1
    have hy : p.2 ≤ maxCutSize p.1.induced := h1.2.2.2
    have hn : 1000 * maxCutSize p.1.induced < 997 * p.2 := h2.2.2.2
    omega

/-! ### Completeness and Soundness of `fourLinToCubic` -/

private theorem list_sum_map_zipIdx {α : Type*} (L : List α) (f : α → ℕ) :
    (L.zipIdx.map fun p => f p.1).sum = (L.map f).sum := by
  rw [show (fun p : α × ℕ => f p.1) = f ∘ Prod.fst from rfl, ← List.map_map,
    list_map_fst_zipIdx]

private theorem countP_unsat_le_sum_gadgetBase (L : List (Constraint Bool ℕ)) (α : ℕ → Bool) :
    L.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤
      (L.map fun c => gadgetBase c.rel).sum := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    have hgb : 1 ≤ gadgetBase c.rel := by cases c.rel <;> decide
    cases Constraint.eval CSP.paritySem α c <;> simp only [Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem sum_mul_sub_unsat (T : ℕ) (L : List (Constraint Bool ℕ)) (α : ℕ → Bool) :
    (L.map fun c =>
      T * (gadgetBase c.rel - if Constraint.eval CSP.paritySem α c then 0 else 1)).sum =
      T * (L.map fun c => gadgetBase c.rel).sum -
        T * L.countP (fun c => !Constraint.eval CSP.paritySem α c) := by
  have h1 : (L.map fun c =>
      gadgetBase c.rel - if Constraint.eval CSP.paritySem α c then 0 else 1).sum =
      (L.map fun c => gadgetBase c.rel).sum -
        L.countP (fun c => !Constraint.eval CSP.paritySem α c) := by
    induction L with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      have hgb : 1 ≤ gadgetBase c.rel := by cases c.rel <;> decide
      have hcs := countP_unsat_le_sum_gadgetBase cs α
      cases Constraint.eval CSP.paritySem α c <;> simp only [Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  have h2 : ∀ (M : List (Constraint Bool ℕ)) (g : Constraint Bool ℕ → ℕ),
      (M.map fun c => T * g c).sum = T * (M.map g).sum := by
    intro M g
    induction M with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [h2, h1, Nat.mul_sub]

private theorem sum_mul_unsat (T : ℕ) (L : List (Constraint Bool ℕ)) (α : ℕ → Bool) :
    T * L.countP (fun c => !Constraint.eval CSP.paritySem α c) =
      (L.map fun c => T * (if Constraint.eval CSP.paritySem α c then 0 else 1)).sum := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    cases Constraint.eval CSP.paritySem α c <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        add_zero, mul_zero, zero_add]
    · rw [Nat.mul_add, ih]; ring
    · exact ih

private theorem sum_mul_gadgetBase (T : ℕ) (L : List (Constraint Bool ℕ)) :
    T * (L.map fun c => gadgetBase c.rel).sum = (L.map fun c => T * gadgetBase c.rel).sum := by
  induction L with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.mul_add, ih]

private theorem one_le_dis4 (x0 x1 x2 x3 a0 a1 a2 a3 : Bool)
    (h : ¬ (x0 = a0 ∧ x1 = a1 ∧ x2 = a2 ∧ x3 = a3)) :
    1 ≤ (if x0 != a0 then 1 else 0) + (if x1 != a1 then 1 else 0) +
      (if x2 != a2 then 1 else 0) + (if x3 != a3 then 1 else 0) := by
  by_cases h0 : x0 = a0
  · by_cases h1 : x1 = a1
    · by_cases h2 : x2 = a2
      · have h3 : x3 ≠ a3 := fun h3 => h ⟨h0, h1, h2, h3⟩
        have hb : (x3 != a3) = true := bne_iff_ne.2 h3
        simp [hb]
      · have hb : (x2 != a2) = true := bne_iff_ne.2 h2
        simp [hb]; omega
    · have hb : (x1 != a1) = true := bne_iff_ne.2 h1
      simp [hb]; omega
  · have hb : (x0 != a0) = true := bne_iff_ne.2 h0
    simp [hb]; omega

private theorem eval_paritySem_four (c : Constraint Bool ℕ) (hc : c.scope.length = 4)
    (α : ℕ → Bool) :
    Constraint.eval CSP.paritySem α c =
      ((α (c.scope.getD 0 0) ^^ α (c.scope.getD 1 0) ^^
        α (c.scope.getD 2 0) ^^ α (c.scope.getD 3 0)) == c.rel) := by
  match hs : c.scope, hc with
  | [v0, v1, v2, v3], _ =>
    rw [Constraint.eval, CSP.paritySem, hs]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      List.getD_cons_zero, List.getD_cons_succ, Bool.false_xor]

private theorem fourLinToCubic_complete {B T : ℕ} (tbl : AmpTable B T) {F : CSP Bool ℕ}
    (hF : IsBoundedFourLin B F) (α : ℕ → Bool) :
    fourLinBase T F - T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤
      maxCutSize (fourLinToCubic tbl F).1.induced := by
  have hclean := (fourLinToCubic_clean tbl hF).1
  set G := (fourLinToCubic tbl F).1
  -- Define a spin coloring `σ : ℕ → Bool` on `G`:
  -- Even vertex `2 * (vi * stride + u)`: `xor (α (vars.getD vi 0)) (A_{vi}.col u)`.
  -- Odd vertex `2 * ((ei * T + t) * 72 + w) + 1`: `gadgetOptColor c.rel (α ∘ scope) w`.
  let vars := F.distinctVars
  let σ : ℕ → Bool := fun x =>
    if x % 2 = 0 then
      let vi := (x / 2) / tbl.stride
      let u := (x / 2) % tbl.stride
      let v := vars.getD vi 0
      let d := varOcc F v
      if h : 1 ≤ d ∧ d ≤ B then xor (α v) ((tbl.spec d h.1 h.2).col u) else false
    else
      let q := (x / 2) / 72
      let w := (x / 2) % 72
      let ei := q / T
      let c := F.getD ei ⟨false, []⟩
      let xvec : Fin 4 → Bool :=
        ![α (c.scope.getD 0 0), α (c.scope.getD 1 0),
          α (c.scope.getD 2 0), α (c.scope.getD 3 0)]
      gadgetOptColor c.rel xvec w
  have hstride_pos : 0 < tbl.stride := by rw [AmpTable.stride_eq]; omega
  have hσ_amp : ∀ (p : ℕ × ℕ), p ∈ vars.zipIdx → ∀ (u : ℕ), u < tbl.stride →
      ∀ (hd1 : 1 ≤ varOcc F p.1) (hdB : varOcc F p.1 ≤ B),
      σ (ampVid tbl.stride p.2 u) = xor (α p.1) ((tbl.spec (varOcc F p.1) hd1 hdB).col u) := by
    intro p hp u hu hd1 hdB
    rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
    have hdiv : (ampVid tbl.stride p.2 u / 2) / tbl.stride = p.2 := by
      rw [ampVid_eq, Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.mul_comm,
        Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hu, add_zero]
    have hmod : (ampVid tbl.stride p.2 u / 2) % tbl.stride = u := by
      rw [ampVid_eq, Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.mul_comm,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    have hev : ampVid tbl.stride p.2 u % 2 = 0 := by rw [ampVid_eq]; omega
    have hget : vars.getD p.2 0 = p.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hpGet
    dsimp only [σ]
    simp only [hev, ↓reduceIte]
    rw [hdiv, hmod, hget]
    simp only [hd1, hdB, and_self, ↓reduceDIte]
  have hσ_eq : ∀ (p : Constraint Bool ℕ × ℕ), p ∈ F.zipIdx → ∀ t < T, ∀ w < 72,
      σ (eqVid T p.2 t w) = gadgetOptColor p.1.rel
        ![α (p.1.scope.getD 0 0), α (p.1.scope.getD 1 0),
          α (p.1.scope.getD 2 0), α (p.1.scope.getD 3 0)] w := by
    intro p hp t ht w hw
    rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
    have hodd : eqVid T p.2 t w % 2 ≠ 0 := by rw [eqVid_eq]; omega
    have hq : (eqVid T p.2 t w / 2) / 72 = p.2 * T + t := by
      rw [eqVid_eq]
      have h2 : (2 * ((p.2 * T + t) * 72 + w) + 1) / 2 = (p.2 * T + t) * 72 + w := by omega
      rw [h2, Nat.mul_comm _ 72, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, add_zero]
    have hw' : (eqVid T p.2 t w / 2) % 72 = w := by
      rw [eqVid_eq]
      have h2 : (2 * ((p.2 * T + t) * 72 + w) + 1) / 2 = (p.2 * T + t) * 72 + w := by omega
      rw [h2, Nat.mul_comm _ 72, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
    have hei : (p.2 * T + t) / T = p.2 := by
      rw [Nat.mul_comm, Nat.mul_add_div tbl.hT, Nat.div_eq_of_lt ht, add_zero]
    have hget : F.getD p.2 ⟨false, []⟩ = p.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hpGet
    simp only [σ, hodd, ↓reduceIte, hq, hw', hei, hget]
  have hcountP_flatMap : ∀ {α β : Type} (L : List α) (f : α → List β) (P : β → Bool),
      (L.flatMap f).countP P = (L.map fun a => (f a).countP P).sum := by
    intro α β L f P
    induction L with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.countP_append, ih]
  -- Evaluate `cutSize G.induced (fun u => σ u.1)` = `ampCuts + eqCuts`.
  have hcut_amp : (buildAmpEdges tbl F).countP (fun e => σ e.1 != σ e.2) = 48 * T * F.length := by
    rw [buildAmpEdges_eq]
    rw [hcountP_flatMap]
    have hper : ∀ p ∈ vars.zipIdx,
        ((tbl.edgesList.getD (F.countP fun c => decide (p.1 ∈ c.scope)) []).map
          fun e => (ampVid tbl.stride p.2 e.1, ampVid tbl.stride p.2 e.2)).countP
          (fun e => σ e.1 != σ e.2) = 12 * (varOcc F p.1 * T) := by
      intro p hp
      rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
      have hv_mem : p.1 ∈ vars := by rw [← hpGet]; exact List.getElem_mem (by omega)
      have hd1 := varOcc_pos_of_mem_distinctVars hv_mem
      have hdB := hF.2.2 p.1
      change ((tbl.edgesList.getD (varOcc F p.1) []).map _).countP _ = _
      rw [tbl.edgesList_getD hd1 hdB, List.countP_map]
      have hstr : (tbl.spec (varOcc F p.1) hd1 hdB).nVerts < tbl.stride := by
        have := (tbl.spec (varOcc F p.1) hd1 hdB).nVerts_le
        rw [AmpTable.stride_eq]
        have : 9 * (varOcc F p.1 * T) ≤ 9 * B * T := by
          have := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 9 hdB); linarith
        omega
      rw [List.countP_congr (q := fun e =>
          (xor (α p.1) ((tbl.spec (varOcc F p.1) hd1 hdB).col e.1)) !=
          (xor (α p.1) ((tbl.spec (varOcc F p.1) hd1 hdB).col e.2))) fun e he => by
        have ho := (tbl.spec (varOcc F p.1) hd1 hdB).edges_ordered e he
        simp only [Function.comp_apply,
          hσ_amp p hp e.1 (by omega) hd1 hdB, hσ_amp p hp e.2 (by omega) hd1 hdB]]
      exact (tbl.spec (varOcc F p.1) hd1 hdB).cut_const_color (α p.1)
    rw [congrArg List.sum (List.map_congr_left hper)]
    have hmap_zip : (vars.zipIdx.map fun p => 12 * (varOcc F p.1 * T)).sum =
        (vars.map fun v => 12 * (varOcc F v * T)).sum :=
      list_sum_map_zipIdx vars (fun v => 12 * (varOcc F v * T))
    have h12 : (vars.map fun v => 12 * (varOcc F v * T)).sum =
        12 * T * (vars.map (varOcc F)).sum := by
      induction vars with
      | nil => simp
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmap_zip, h12, sum_varOcc_eq_four_mul hF]; ring
  have hcut_eq : (buildEqIntEdges T F).countP (fun e => σ e.1 != σ e.2) +
      (buildEqExtEdges tbl F).countP (fun e => σ e.1 != σ e.2) =
      T * (F.map fun c => gadgetBase c.rel).sum -
        T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) := by
    rw [buildEqIntEdges_eq, buildEqExtEdges_eq]
    rw [hcountP_flatMap, hcountP_flatMap]
    have hsum_add : ∀ {ι : Type} (L : List ι) (f g : ι → ℕ),
        (L.map f).sum + (L.map g).sum = (L.map fun x => f x + g x).sum := by
      intro ι L f g; induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
    rw [hsum_add]
    have hper_eq : ∀ p ∈ F.zipIdx,
        (((List.range T).flatMap fun t => (gadgetInternalEdges p.1.rel).map
            fun e => (eqVid T p.2 t e.1, eqVid T p.2 t e.2)).countP (fun e => σ e.1 != σ e.2)) +
        (((List.range T).flatMap fun t => buildEqExtEdgesCopy tbl.stride T F p.1 p.2 t).countP
            (fun e => σ e.1 != σ e.2)) =
        T * (gadgetBase p.1.rel - if Constraint.eval CSP.paritySem α p.1 then 0 else 1) := by
      intro p hp
      rw [hcountP_flatMap, hcountP_flatMap, hsum_add]
      rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
      have hpF : p.1 ∈ F := by rw [← hpGet]; exact List.getElem_mem (by omega)
      have hsc4 := (hF.2.1 p.1 hpF).1
      have hper_t : ∀ t ∈ List.range T,
          (((gadgetInternalEdges p.1.rel).map
              fun e => (eqVid T p.2 t e.1, eqVid T p.2 t e.2)).countP (fun e => σ e.1 != σ e.2)) +
          ((buildEqExtEdgesCopy tbl.stride T F p.1 p.2 t).countP (fun e => σ e.1 != σ e.2)) =
          gadgetBase p.1.rel - if Constraint.eval CSP.paritySem α p.1 then 0 else 1 := by
        intro t ht
        have htT := List.mem_range.1 ht
        let xvec : Fin 4 → Bool :=
          ![α (p.1.scope.getD 0 0), α (p.1.scope.getD 1 0),
            α (p.1.scope.getD 2 0), α (p.1.scope.getD 3 0)]
        have hint_eq : ((gadgetInternalEdges p.1.rel).map
            fun e => (eqVid T p.2 t e.1, eqVid T p.2 t e.2)).countP (fun e => σ e.1 != σ e.2) =
            (gadgetInternalEdges p.1.rel).countP
              (fun e => gadgetOptColor p.1.rel xvec e.1 != gadgetOptColor p.1.rel xvec e.2) := by
          rw [List.countP_map]
          refine List.countP_congr fun e he => ?_
          have ho := gadgetInternalEdges_ordered p.1.rel e he
          have h72 : gadgetNumVerts p.1.rel ≤ 72 := by cases p.1.rel <;> decide
          simp only [Function.comp_apply, xvec,
            hσ_eq p hp t htT e.1 (by omega), hσ_eq p hp t htT e.2 (by omega)]
        have hct_val : ∀ j : Fin 4,
            σ (ampVid tbl.stride (vars.idxOf (p.1.scope.getD j.val 0))
              (occBefore F p.2 (p.1.scope.getD j.val 0) * T + t)) = xvec j := by
          intro j
          have hj4 : j.val < p.1.scope.length := by omega
          have hvj_mem : p.1.scope.getD j.val 0 ∈ p.1.scope := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj4, Option.getD_some]
            exact List.getElem_mem hj4
          have hvj_vars : p.1.scope.getD j.val 0 ∈ vars :=
            CSP.mem_distinctVars.2 (List.mem_flatMap.2 ⟨p.1, hpF, hvj_mem⟩)
          set vj := p.1.scope.getD j.val 0
          set vi := vars.idxOf vj
          have hvi_lt : vi < vars.length := List.idxOf_lt_length_of_mem hvj_vars
          have hzip : (vj, vi) ∈ vars.zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]; simp [vi, hvi_lt, List.getElem_idxOf]
          have hd1 := varOcc_pos_of_mem_distinctVars hvj_vars
          have hdB := hF.2.2 vj
          have hocc := occBefore_lt_varOcc (by omega) (by simpa [hpGet] using hvj_mem)
          have hct_lt : occBefore F p.2 vj * T + t < varOcc F vj * T := by
            have : (occBefore F p.2 vj + 1) * T ≤ varOcc F vj * T :=
              Nat.mul_le_mul_right T (by omega)
            linarith
          have hct_str : occBefore F p.2 vj * T + t < tbl.stride := by
            rw [AmpTable.stride_eq]
            have : varOcc F vj * T ≤ B * T := Nat.mul_le_mul_right T hdB
            nlinarith
          rw [hσ_amp (vj, vi) hzip _ hct_str hd1 hdB,
            (tbl.spec (varOcc F vj) hd1 hdB).col_contact _ hct_lt, Bool.xor_false]
          fin_cases j <;> rfl
        have hport_val : ∀ j : Fin 4,
            σ (eqVid T p.2 t (gadgetPort p.1.rel j)) =
              gadgetOptColor p.1.rel xvec (gadgetPort p.1.rel j) := by
          intro j
          have hjp := gadgetPort_lt p.1.rel j
          have h72 : gadgetNumVerts p.1.rel ≤ 72 := by cases p.1.rel <;> decide
          exact hσ_eq p hp t htT _ (by omega)
        have hext_eq : (buildEqExtEdgesCopy tbl.stride T F p.1 p.2 t).countP
            (fun e => σ e.1 != σ e.2) =
            (if xvec 0 != gadgetOptColor p.1.rel xvec (gadgetPort p.1.rel 0) then 1 else 0) +
            (if xvec 1 != gadgetOptColor p.1.rel xvec (gadgetPort p.1.rel 1) then 1 else 0) +
            (if xvec 2 != gadgetOptColor p.1.rel xvec (gadgetPort p.1.rel 2) then 1 else 0) +
            (if xvec 3 != gadgetOptColor p.1.rel xvec (gadgetPort p.1.rel 3) then 1 else 0) := by
          have hc0 : σ (ampVid tbl.stride (F.distinctVars.idxOf (p.1.scope.getD 0 0))
              (occBefore F p.2 (p.1.scope.getD 0 0) * T + t)) = xvec 0 := hct_val 0
          have hc1 : σ (ampVid tbl.stride (F.distinctVars.idxOf (p.1.scope.getD 1 0))
              (occBefore F p.2 (p.1.scope.getD 1 0) * T + t)) = xvec 1 := hct_val 1
          have hc2 : σ (ampVid tbl.stride (F.distinctVars.idxOf (p.1.scope.getD 2 0))
              (occBefore F p.2 (p.1.scope.getD 2 0) * T + t)) = xvec 2 := hct_val 2
          have hc3 : σ (ampVid tbl.stride (F.distinctVars.idxOf (p.1.scope.getD 3 0))
              (occBefore F p.2 (p.1.scope.getD 3 0) * T + t)) = xvec 3 := hct_val 3
          rw [buildEqExtEdgesCopy_eq]
          dsimp only
          simp only [List.countP_cons, List.countP_nil]
          rw [hc0, hc1, hc2, hc3, hport_val 0, hport_val 1, hport_val 2, hport_val 3]
          omega
        have hcut_g := gadgetCut_optColor p.1.rel xvec
        rw [gadgetCut_eq] at hcut_g
        have hev := eval_paritySem_four p.1 hsc4 α
        rw [hev]
        have hxpar : (xvec 0 ^^ xvec 1 ^^ xvec 2 ^^ xvec 3) =
            (α (p.1.scope.getD 0 0) ^^ α (p.1.scope.getD 1 0) ^^
             α (p.1.scope.getD 2 0) ^^ α (p.1.scope.getD 3 0)) := rfl
        rw [hint_eq, hext_eq, ← hxpar]
        omega
      rw [congrArg List.sum (List.map_congr_left hper_t)]
      simp
    rw [congrArg List.sum (List.map_congr_left hper_eq)]
    rw [list_sum_map_zipIdx F (fun c =>
      T * (gadgetBase c.rel - if Constraint.eval CSP.paritySem α c then 0 else 1))]
    exact sum_mul_sub_unsat T F α
  have hcut_tot : cutSize G.induced (fun u => σ u.1) =
      fourLinBase T F - T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) := by
    rw [hclean.cutSize_eq_countP σ]
    change (buildAmpEdges tbl F ++ buildEqIntEdges T F ++ buildEqExtEdges tbl F).countP
      (fun e => σ e.1 != σ e.2) = _
    rw [List.countP_append, List.countP_append, hcut_amp, add_assoc, hcut_eq, fourLinBase_eq_sum]
    have hle : T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤
        T * (F.map fun c => gadgetBase c.rel).sum :=
      Nat.mul_le_mul_left T (countP_unsat_le_sum_gadgetBase F α)
    omega
  exact hcut_tot ▸ cutSize_le_maxCutSize G.induced (fun u => σ u.1)

private theorem fourLinToCubic_sound {B T : ℕ} (tbl : AmpTable B T) {F : CSP Bool ℕ}
    (hF : IsBoundedFourLin B F) (σG : {v // v ∈ (fourLinToCubic tbl F).1.vertices} → Bool) :
    ∃ α : ℕ → Bool,
      cutSize (fourLinToCubic tbl F).1.induced σG ≤
        fourLinBase T F - T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) := by
  have hclean := (fourLinToCubic_clean tbl hF).1
  let G := (fourLinToCubic tbl F).1
  let σ : ℕ → Bool := fun x => if h : x ∈ G.vertices then σG ⟨x, h⟩ else false
  have hcut_eq : cutSize G.induced σG = G.edges.countP (fun e => σ e.1 != σ e.2) := by
    have hfun : σG = fun u => σ u.1 := by ext u; dsimp only [σ, G]; simp [u.2]
    rw [hfun]; exact hclean.cutSize_eq_countP σ
  let vars := F.distinctVars
  -- Majority decoding `α v`: `true` iff at least half of `v`'s contacts have `σ = true`.
  let contactSpin : ℕ → ℕ → Bool := fun v c => σ (ampVid tbl.stride (vars.idxOf v) c)
  let α : ℕ → Bool := fun v =>
    let k := varOcc F v * T
    decide ((List.range k).countP (fun c => contactSpin v c == false) ≤
      (List.range k).countP (fun c => contactSpin v c == true))
  let disVar : ℕ → ℕ := fun v =>
    (List.range (varOcc F v * T)).countP (fun c => contactSpin v c != α v)
  have hdis_min : ∀ v, disVar v =
      min ((List.range (varOcc F v * T)).countP (fun c => contactSpin v c == true))
          ((List.range (varOcc F v * T)).countP (fun c => contactSpin v c == false)) := by
    intro v
    dsimp only [disVar, α]
    set ct := (List.range (varOcc F v * T)).countP (fun c => contactSpin v c == true)
    set cf := (List.range (varOcc F v * T)).countP (fun c => contactSpin v c == false)
    by_cases h : cf ≤ ct
    · simp only [decide_eq_true h, min_eq_right h]
      refine List.countP_congr fun c _ => by cases contactSpin v c <;> rfl
    · simp only [decide_eq_false h, min_eq_left (Nat.le_of_not_le h)]
      refine List.countP_congr fun c _ => by cases contactSpin v c <;> rfl
  have hcountP_flatMap : ∀ {α β : Type} (L : List α) (f : α → List β) (P : β → Bool),
      (L.flatMap f).countP P = (L.map fun a => (f a).countP P).sum := by
    intro α β L f P
    induction L with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.countP_append, ih]
  have hsum_add : ∀ {ι : Type} (L : List ι) (f g : ι → ℕ),
      (L.map f).sum + (L.map g).sum = (L.map fun x => f x + g x).sum := by
    intro ι L f g; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
  -- 1. Amplifier upper bound: `ampCuts + ∑_{v ∈ vars} disVar v ≤ 48 * T * F.length`.
  have hamp_ub : (buildAmpEdges tbl F).countP (fun e => σ e.1 != σ e.2) +
      (vars.map disVar).sum ≤ 48 * T * F.length := by
    rw [buildAmpEdges_eq]
    rw [hcountP_flatMap]
    have hmap_zip : (vars.map disVar).sum = (vars.zipIdx.map fun p => disVar p.1).sum :=
      (list_sum_map_zipIdx vars disVar).symm
    rw [hmap_zip, hsum_add]
    have hper : ∀ p ∈ vars.zipIdx,
        (((tbl.edgesList.getD (F.countP fun c => decide (p.1 ∈ c.scope)) []).map
            fun e => (ampVid tbl.stride p.2 e.1, ampVid tbl.stride p.2 e.2)).countP
            (fun e => σ e.1 != σ e.2)) + disVar p.1 ≤ 12 * (varOcc F p.1 * T) := by
      intro p hp
      rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
      have hv_mem : p.1 ∈ vars := by rw [← hpGet]; exact List.getElem_mem (by omega)
      have hidx_p : vars.idxOf p.1 = p.2 := by
        dsimp only [vars] at hpGet ⊢
        rw [← hpGet]
        exact (CSP.distinctVars_varCNF F ▸ CNF.nodup_distinctVars F.varCNF).idxOf_getElem p.2
          (by omega)
      have hd1 := varOcc_pos_of_mem_distinctVars hv_mem
      have hdB := hF.2.2 p.1
      change ((tbl.edgesList.getD (varOcc F p.1) []).map _).countP _ + _ ≤ _
      rw [tbl.edgesList_getD hd1 hdB, List.countP_map, hdis_min p.1]
      have hcomp : ((fun e : ℕ × ℕ => σ e.1 != σ e.2) ∘
          fun e : ℕ × ℕ => (ampVid tbl.stride p.2 e.1, ampVid tbl.stride p.2 e.2)) =
          (fun e : ℕ × ℕ => σ (ampVid tbl.stride p.2 e.1) != σ (ampVid tbl.stride p.2 e.2)) := rfl
      rw [hcomp]
      have hub := (tbl.spec (varOcc F p.1) hd1 hdB).cut_ub (fun u => σ (ampVid tbl.stride p.2 u))
      simpa only [contactSpin, hidx_p] using hub
    have hsum_le : _ ≤ (vars.zipIdx.map fun p => 12 * (varOcc F p.1 * T)).sum :=
      List.sum_le_sum hper
    refine hsum_le.trans_eq ?_
    have hmz : (vars.zipIdx.map fun p => 12 * (varOcc F p.1 * T)).sum =
        (vars.map fun v => 12 * (varOcc F v * T)).sum :=
      list_sum_map_zipIdx vars (fun v => 12 * (varOcc F v * T))
    have h12 : (vars.map fun v => 12 * (varOcc F v * T)).sum =
        12 * T * (vars.map (varOcc F)).sum := by
      induction vars with
      | nil => simp
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmz, h12, sum_varOcc_eq_four_mul hF]; ring
  -- 2. Gadget upper bound per equation & copy:
  -- `eqCuts(ei, t) + unsat(F[ei], α) ≤ gadgetBase(F[ei].rel) + disCopy(ei, t)`.
  let disCopy : Constraint Bool ℕ → ℕ → ℕ → ℕ := fun c ei t =>
    (if contactSpin (c.scope.getD 0 0) (occBefore F ei (c.scope.getD 0 0) * T + t) !=
        α (c.scope.getD 0 0) then 1 else 0) +
    (if contactSpin (c.scope.getD 1 0) (occBefore F ei (c.scope.getD 1 0) * T + t) !=
        α (c.scope.getD 1 0) then 1 else 0) +
    (if contactSpin (c.scope.getD 2 0) (occBefore F ei (c.scope.getD 2 0) * T + t) !=
        α (c.scope.getD 2 0) then 1 else 0) +
    (if contactSpin (c.scope.getD 3 0) (occBefore F ei (c.scope.getD 3 0) * T + t) !=
        α (c.scope.getD 3 0) then 1 else 0)
  have heq_ub : (buildEqIntEdges T F).countP (fun e => σ e.1 != σ e.2) +
      (buildEqExtEdges tbl F).countP (fun e => σ e.1 != σ e.2) +
      T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤
      T * (F.map fun c => gadgetBase c.rel).sum +
        (F.zipIdx.map fun p => ((List.range T).map fun t => disCopy p.1 p.2 t).sum).sum := by
    rw [buildEqIntEdges_eq, buildEqExtEdges_eq]
    rw [hcountP_flatMap, hcountP_flatMap, hsum_add]
    have hcnt_sum : T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) =
        (F.zipIdx.map fun p =>
          T * (if Constraint.eval CSP.paritySem α p.1 then 0 else 1)).sum := by
      rw [list_sum_map_zipIdx F (fun c => T * (if Constraint.eval CSP.paritySem α c then 0 else 1))]
      exact sum_mul_unsat T F α
    have hbase_sum : T * (F.map fun c => gadgetBase c.rel).sum =
        (F.zipIdx.map fun p => T * gadgetBase p.1.rel).sum := by
      rw [list_sum_map_zipIdx F (fun c => T * gadgetBase c.rel)]
      exact sum_mul_gadgetBase T F
    rw [hcnt_sum, hbase_sum, hsum_add, hsum_add]
    refine List.sum_le_sum fun p hp => ?_
    rw [hcountP_flatMap, hcountP_flatMap, hsum_add]
    rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
    have hpF : p.1 ∈ F := by rw [← hpGet]; exact List.getElem_mem (by omega)
    have hsc4 := (hF.2.1 p.1 hpF).1
    have hT_unsat : T * (if Constraint.eval CSP.paritySem α p.1 then 0 else 1) =
        ((List.range T).map fun _ => if Constraint.eval CSP.paritySem α p.1 then 0 else 1).sum := by
      simp
    have hT_base : T * gadgetBase p.1.rel =
        ((List.range T).map fun _ => gadgetBase p.1.rel).sum := by
      simp
    rw [hT_unsat, hT_base, hsum_add, hsum_add]
    refine List.sum_le_sum fun t ht => ?_
    let xact : Fin 4 → Bool :=
      ![contactSpin (p.1.scope.getD 0 0) (occBefore F p.2 (p.1.scope.getD 0 0) * T + t),
        contactSpin (p.1.scope.getD 1 0) (occBefore F p.2 (p.1.scope.getD 1 0) * T + t),
        contactSpin (p.1.scope.getD 2 0) (occBefore F p.2 (p.1.scope.getD 2 0) * T + t),
        contactSpin (p.1.scope.getD 3 0) (occBefore F p.2 (p.1.scope.getD 3 0) * T + t)]
    let τ : ℕ → Bool := fun w => σ (eqVid T p.2 t w)
    have hg := gadgetCut_le p.1.rel xact τ
    have hcut_g : ((gadgetInternalEdges p.1.rel).map
          fun e => (eqVid T p.2 t e.1, eqVid T p.2 t e.2)).countP (fun e => σ e.1 != σ e.2) +
        (buildEqExtEdgesCopy tbl.stride T F p.1 p.2 t).countP (fun e => σ e.1 != σ e.2) =
        gadgetCut p.1.rel xact τ := by
      rw [gadgetCut_eq, buildEqExtEdgesCopy_eq]
      rw [List.countP_map]
      dsimp only [xact, τ, contactSpin, vars]
      simp only [List.countP_cons, List.countP_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Nat.zero_add]
      ac_rfl
    rw [hcut_g]
    have hev := eval_paritySem_four p.1 hsc4 α
    rw [hev]
    dsimp only [disCopy]
    by_cases hagree :
        xact 0 = α (p.1.scope.getD 0 0) ∧ xact 1 = α (p.1.scope.getD 1 0) ∧
        xact 2 = α (p.1.scope.getD 2 0) ∧ xact 3 = α (p.1.scope.getD 3 0)
    · rw [hagree.1, hagree.2.1, hagree.2.2.1, hagree.2.2.2] at hg
      have hgb : 1 ≤ gadgetBase p.1.rel := by cases p.1.rel <;> decide
      split_ifs at hg ⊢ <;> omega
    · have hdis_ge : 1 ≤
          (if xact 0 != α (p.1.scope.getD 0 0) then 1 else 0) +
          (if xact 1 != α (p.1.scope.getD 1 0) then 1 else 0) +
          (if xact 2 != α (p.1.scope.getD 2 0) then 1 else 0) +
          (if xact 3 != α (p.1.scope.getD 3 0) then 1 else 0) :=
        one_le_dis4 _ _ _ _ _ _ _ _ hagree
      have hg_le : gadgetCut p.1.rel xact τ ≤ gadgetBase p.1.rel :=
        hg.trans (Nat.sub_le _ _)
      have h01 : (if ((α (p.1.scope.getD 0 0) ^^ α (p.1.scope.getD 1 0) ^^
          α (p.1.scope.getD 2 0) ^^ α (p.1.scope.getD 3 0)) == p.1.rel) = true
          then 0 else 1) ≤ 1 := by
        split_ifs <;> omega
      exact Nat.add_le_add hg_le (h01.trans hdis_ge)
  -- 3. Contact-bijection identity: `∑_{ei, t} disCopy(ei, t) = ∑_{v ∈ vars} disVar v`!
  have hdis_eq : (F.zipIdx.map fun p => ((List.range T).map fun t => disCopy p.1 p.2 t).sum).sum =
      (vars.map disVar).sum := by
    classical
    -- Express both sides as the sum over `(v, c)` with `v ∈ vars`, `c < varOcc F v * T`!
    -- For each `v ∈ vars`, split `disVar v` into `r < varOcc F v` and `t < T`.
    have hsplit_v : ∀ v ∈ vars,
        disVar v = (F.zipIdx.map fun p =>
          if v ∈ p.1.scope then
            ((List.range T).map fun t =>
              if contactSpin v (occBefore F p.2 v * T + t) != α v then 1 else 0).sum
          else 0).sum := by
      intro v hv
      -- Rewrite `disVar v` as sum over `r < varOcc F v`, `t < T` via `(r, t) ↦ r * T + t`.
      have hrange : ∀ k : ℕ, (List.range (k * T)).countP (fun c => contactSpin v c != α v) =
          ((List.range k).map fun r =>
            ((List.range T).map fun t =>
              if contactSpin v (r * T + t) != α v then 1 else 0).sum).sum := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, List.range_add, List.countP_append, ih, List.range_succ,
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          congr 1
          rw [List.countP_map]
          clear ih
          induction (List.range T) with
          | nil => simp
          | cons t ts its =>
            simp only [List.countP_cons, List.map_cons, List.sum_cons, Function.comp_apply, its]
            exact Nat.add_comm _ _
      dsimp only [disVar]
      rw [hrange (varOcc F v)]
      -- Match each `r < varOcc F v` bijectively with the unique `p = (F[ei], ei) ∈ F.zipIdx`
      -- having `v ∈ F[ei].scope` and `occBefore F ei v = r`!
      have hfin_lhs : ((List.range (varOcc F v)).map fun r =>
          ((List.range T).map fun t =>
            if contactSpin v (r * T + t) != α v then 1 else 0).sum).sum =
          ∑ r ∈ (List.range (varOcc F v)).toFinset,
            ((List.range T).map fun t =>
              if contactSpin v (r * T + t) != α v then 1 else 0).sum := by
        rw [List.sum_toFinset _ List.nodup_range]
      have hfin_rhs : (F.zipIdx.map fun p =>
          if v ∈ p.1.scope then
            ((List.range T).map fun t =>
              if contactSpin v (occBefore F p.2 v * T + t) != α v then 1 else 0).sum
          else 0).sum =
          ∑ p ∈ F.zipIdx.toFinset.filter (fun p => v ∈ p.1.scope),
            ((List.range T).map fun t =>
              if contactSpin v (occBefore F p.2 v * T + t) != α v then 1 else 0).sum := by
        rw [← List.sum_toFinset _ (list_nodup_zipIdx _), ← Finset.sum_filter]
      rw [hfin_lhs, hfin_rhs]
      symm
      refine Finset.sum_bij (fun p _ => occBefore F p.2 v) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpZ, hvp⟩ := Finset.mem_filter.1 hp
        rcases list_mem_zipIdx (List.mem_toFinset.1 hpZ) with ⟨hpLen, hpGet⟩
        rw [List.mem_toFinset, List.mem_range]
        exact occBefore_lt_varOcc (by omega) (by simpa [hpGet] using hvp)
      · intro p1 hp1 p2 hp2 heq
        obtain ⟨hp1Z, hv1⟩ := Finset.mem_filter.1 hp1
        obtain ⟨hp2Z, hv2⟩ := Finset.mem_filter.1 hp2
        rcases list_mem_zipIdx (List.mem_toFinset.1 hp1Z) with ⟨h1L, h1G⟩
        rcases list_mem_zipIdx (List.mem_toFinset.1 hp2Z) with ⟨h2L, h2G⟩
        have h2 : p1.2 = p2.2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (occBefore_strictMono hlt (by omega) (by simpa [h1G] using hv1)).ne heq
          · exact (occBefore_strictMono hgt (by omega) (by simpa [h2G] using hv2)).ne' heq
        exact list_zipIdx_eq_of_snd_eq (List.mem_toFinset.1 hp1Z) (List.mem_toFinset.1 hp2Z) h2
      · intro r hr
        have hr' : r < varOcc F v := List.mem_range.1 (List.mem_toFinset.1 hr)
        obtain ⟨ei, hei, hv_ei, hocc_ei⟩ := exists_eq_of_lt_varOcc hr'
        refine ⟨(F[ei], ei), Finset.mem_filter.2 ⟨List.mem_toFinset.2 ?_, hv_ei⟩, hocc_ei⟩
        rw [List.mem_zipIdx_iff_getElem?]; simp [hei]
      · intro _ _; rfl
    -- Swap the sums over `v ∈ vars` and `p ∈ F.zipIdx`!
    rw [congrArg List.sum (List.map_congr_left hsplit_v)]
    have hswap : ∀ (A : List ℕ) (B : List (Constraint Bool ℕ × ℕ))
        (f : ℕ → Constraint Bool ℕ × ℕ → ℕ),
        (A.map fun a => (B.map fun b => f a b).sum).sum =
        (B.map fun b => (A.map fun a => f a b).sum).sum := by
      intro A B f
      induction A with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [hsum_add]
    rw [hswap]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
    have hpF : p.1 ∈ F := by rw [← hpGet]; exact List.getElem_mem (by omega)
    have hsc4 := (hF.2.1 p.1 hpF).1
    have hscNd := (hF.2.1 p.1 hpF).2
    have hsc_eq : p.1.scope = [p.1.scope.getD 0 0, p.1.scope.getD 1 0,
        p.1.scope.getD 2 0, p.1.scope.getD 3 0] := by
      match hs : p.1.scope, hsc4 with
      | [a, b, c, d], _ => rfl
    -- Sum over `v ∈ vars` of `if v ∈ p.1.scope then g v else 0` equals `g v0 + g v1 + g v2 + g v3`!
    let g : ℕ → ℕ := fun v =>
      ((List.range T).map fun t =>
        if contactSpin v (occBefore F p.2 v * T + t) != α v then 1 else 0).sum
    have hsum_v : (vars.map fun v => if v ∈ p.1.scope then g v else 0).sum =
        g (p.1.scope.getD 0 0) + g (p.1.scope.getD 1 0) +
        g (p.1.scope.getD 2 0) + g (p.1.scope.getD 3 0) := by
      dsimp only [vars]
      rw [← List.sum_toFinset _ (CSP.distinctVars_varCNF F ▸ CNF.nodup_distinctVars F.varCNF),
        ← Finset.sum_filter]
      have hset : F.distinctVars.toFinset.filter (fun v => v ∈ p.1.scope) = p.1.scope.toFinset := by
        ext v; simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨CSP.mem_distinctVars.2
          (List.mem_flatMap.2 ⟨p.1, hpF, h⟩), h⟩⟩
      rw [hset, List.sum_toFinset _ hscNd, hsc_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      omega
    change _ = (vars.map fun v => if v ∈ p.1.scope then g v else 0).sum
    rw [hsum_v]
    dsimp only [g, disCopy]
    rw [hsum_add, hsum_add, hsum_add]
  refine ⟨α, ?_⟩
  rw [hcut_eq]
  change (buildAmpEdges tbl F ++ buildEqIntEdges T F ++ buildEqExtEdges tbl F).countP
    (fun e => σ e.1 != σ e.2) ≤ _
  rw [List.countP_append, List.countP_append, fourLinBase_eq_sum]
  rw [hdis_eq] at heq_ub
  omega


/-! ### Main Theorem: Lemma 1 (`lem:BK`, Berman–Karpinski 1999) -/

/-- **Lemma 1 (`lem:BK`, Berman–Karpinski 1999, Theorem 1(1))**:
The promise problem `GapCubicMaxCut` (distinguishing cubic graphs on `n ≥ 10` vertices with
`maxCutSize G ≥ K ≥ n` from those with `1000 * maxCutSize G < 997 * K`) is NP-hard, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem gapCubicMaxCut_0997_npHard :
    PromiseProblem.NPHard (encPair Cslib.Complexity.encGraph encNat) GapCubicMaxCut := by
  -- 1. Bounded-occurrence 4-LIN hardness at `δ = ε = 1 / 1000`.
  obtain ⟨B, hB, hFourLin⟩ := exists_GapBoundedFourLin_npHard
    (δ := 1 / 1000) (ε := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
  -- 2. Bipartite `(2, 3)`-amplifier existence; fix `T := 3 * k₀`.
  obtain ⟨k₀, hk₀, hamp⟩ := exists_ampSpec
  let T : ℕ := 3 * k₀
  have hT : 1 ≤ T := by omega
  have hspec_exists : ∀ d : ℕ, 1 ≤ d → d ≤ B → Nonempty (AmpSpec (d * T)) := fun d hd1 _ =>
    hamp (d * T) (by dsimp only [T]; nlinarith) ⟨d * k₀, by dsimp only [T]; ring⟩
  let tbl : AmpTable B T :=
    ⟨hB, hT, fun d hd1 hdB => Classical.choice (hspec_exists d hd1 hdB)⟩
  -- 3. Reduce `GapBoundedFourLin B (1 - 1/1000) (1/2 + 1/1000)` to `GapCubicMaxCut`.
  refine hFourLin.trans ⟨fourLinToCubic tbl, computableInPolyTime_fourLinToCubic tbl,
    fun F hF => ?_, fun F hF => ?_⟩
  · -- Completeness (YES instance): `1 - unsatVal ≥ 999 / 1000`.
    rw [mem_yes_GapBoundedFourLin] at hF
    obtain ⟨hBnd, hval⟩ := hF
    obtain ⟨hclean, h10, hleK, hKle3⟩ := fourLinToCubic_clean tbl hBnd
    have hcub := fourLinToCubic_cubic tbl hBnd
    refine ⟨⟨hclean.verts_nodup, h10, hcub⟩, hleK, hKle3, ?_⟩
    have hM_pos : 0 < F.length := List.length_pos_of_ne_nil hBnd.1
    have hMR : (0 : ℝ) < F.length := Nat.cast_pos.2 hM_pos
    obtain ⟨α, hα_eq⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
    have hα : (F.countP (fun c => !Constraint.eval CSP.paritySem α c) : ℝ) / F.length ≤
        1 / 1000 := by
      linarith
    have hu_nat : 1000 * F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤ F.length := by
      rw [div_le_div_iff₀ hMR (by norm_num)] at hα
      exact_mod_cast (by push_cast; linarith :
        ((1000 * F.countP (fun c => !Constraint.eval CSP.paritySem α c) : ℕ) : ℝ) ≤ F.length)
    have hTu : T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤
        (T * F.length) / 1000 := by
      have hmul : 1000 * (T * F.countP (fun c => !Constraint.eval CSP.paritySem α c)) ≤
          T * F.length := by
        have := Nat.mul_le_mul_left T hu_nat; linarith
      omega
    have hcomp := fourLinToCubic_complete tbl hBnd α
    rw [fourLinToCubic_eq] at hcomp ⊢
    dsimp only at hcomp ⊢
    omega
  · -- Soundness (NO instance): `1 - unsatVal ≤ 501 / 1000`.
    rw [mem_no_GapBoundedFourLin (by norm_num)] at hF
    obtain ⟨hBnd, hval⟩ := hF
    obtain ⟨hclean, h10, hleK, hKle3⟩ := fourLinToCubic_clean tbl hBnd
    have hcub := fourLinToCubic_cubic tbl hBnd
    refine ⟨⟨hclean.verts_nodup, h10, hcub⟩, hleK, hKle3, ?_⟩
    obtain ⟨σ₀, hσ₀⟩ := exists_cutSize_eq_maxCutSize (fourLinToCubic tbl F).1.induced
    obtain ⟨α, hα⟩ := fourLinToCubic_sound tbl hBnd σ₀
    rw [hσ₀] at hα
    have hM_pos : 0 < F.length := List.length_pos_of_ne_nil hBnd.1
    have hMR : (0 : ℝ) < F.length := Nat.cast_pos.2 hM_pos
    have hfrac : (499 / 1000 : ℝ) ≤
        (F.countP (fun c => !Constraint.eval CSP.paritySem α c) : ℝ) / F.length := by
      have hle := CSP.unsatVal_le (sem := CSP.paritySem) (F := F) α
      linarith
    have hu_nat : 499 * F.length ≤
        1000 * F.countP (fun c => !Constraint.eval CSP.paritySem α c) := by
      rw [div_le_div_iff₀ (by norm_num) hMR] at hfrac
      exact_mod_cast (by push_cast; linarith :
        ((499 * F.length : ℕ) : ℝ) ≤
          ((1000 * F.countP (fun c => !Constraint.eval CSP.paritySem α c) : ℕ) : ℝ))
    set N := T * F.length
    have hN_pos : 1 ≤ N := Nat.mul_pos hT hM_pos
    have hbase_le : fourLinBase T F ≤ 150 * N := by
      rw [fourLinBase_eq_sum]
      have hg : (F.map fun c => gadgetBase c.rel).sum ≤ 102 * F.length := by
        calc _ ≤ (F.map fun _ => 102).sum := List.sum_le_sum fun c _ => by cases c.rel <;> decide
          _ = 102 * F.length := by simp [mul_comm]
      have h1 : 48 * T * F.length = 48 * N := by dsimp only [N]; ring
      have h2 : T * (F.map fun c => gadgetBase c.rel).sum ≤ 102 * N := by
        calc T * (F.map fun c => gadgetBase c.rel).sum ≤ T * (102 * F.length) :=
              Nat.mul_le_mul_left T hg
          _ = 102 * N := by dsimp only [N]; ring
      omega
    have hT_unsat : 499 * N ≤
        1000 * (T * F.countP (fun c => !Constraint.eval CSP.paritySem α c)) := by
      have := Nat.mul_le_mul_left T hu_nat
      dsimp only [N]
      linarith
    have hdiv_le : N / 1000 ≤ N := Nat.div_le_self _ _
    have hdiv_mul : 1000 * (N / 1000) ≤ N := Nat.mul_div_le _ _
    have hunsat_le_base : T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤
        fourLinBase T F := by
      have hcnt_le : F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤ F.length :=
        List.countP_le_length
      have hbase_ge : 48 * N ≤ fourLinBase T F := by
        rw [fourLinBase_eq]
        have h48 : 48 * T * F.length = 48 * N := by dsimp only [N]; ring
        omega
      have : T * F.countP (fun c => !Constraint.eval CSP.paritySem α c) ≤ N := by
        dsimp only [N]; exact Nat.mul_le_mul_left T hcnt_le
      omega
    rw [fourLinToCubic_eq] at hα ⊢
    dsimp only at hα ⊢
    change 1000 * maxCutSize _ < 997 * (fourLinBase T F - N / 1000)
    omega

/-- **Corollary of Lemma 1 (`lem:BK`)**: any polynomial-time `0.997`-approximation algorithm for
`maxCutSize` on cubic graphs implies `P = NP`. -/
theorem P_eq_NP_of_cubicMaxCut_approx_0997 {α : Type} {enc : α ↪ List Bool}
    (A : Cslib.Complexity.Graph → ℕ)
    (hA_poly : ComputableInPolyTime A Cslib.Complexity.encGraph encNat)
    (hA_approx : ∀ G : Cslib.Complexity.Graph, IsValidCubicGraph G →
      997 * maxCutSize G.induced ≤ 1000 * A G ∧ A G ≤ maxCutSize G.induced) :
    P enc = NP enc := by
  -- Use `A` to decide `GapCubicMaxCut` in `PromiseP`, hence every `L ∈ NP enc` is in `P enc`.
  have hdec : GapCubicMaxCut ∈ PromiseP (encPair Cslib.Complexity.encGraph encNat) := by
    refine ⟨{p | 997 * p.2 ≤ 1000 * A p.1}, ?_, ?_, ?_⟩
    · refine ⟨fun p => decide (997 * p.2 ≤ 1000 * A p.1), ?_, fun p => by simp⟩
      have hL : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => 997 * p.2)
          (encPair Cslib.Complexity.encGraph encNat) encNat :=
        ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 997)
          (ComputableInPolyTime.snd _ _)
      have hR : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => 1000 * A p.1)
          (encPair Cslib.Complexity.encGraph encNat) encNat :=
        ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 1000)
          (hA_poly.comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.binary_le' hL hR
    · intro p hp
      obtain ⟨hvalid, _, _, hK⟩ := hp
      have hAp := (hA_approx p.1 hvalid).1
      change 997 * p.2 ≤ 1000 * A p.1
      omega
    · rw [Set.disjoint_left]
      intro p hmem hp
      obtain ⟨hvalid, _, _, hno⟩ := hp
      have hAp := (hA_approx p.1 hvalid).2
      change 997 * p.2 ≤ 1000 * A p.1 at hmem
      omega
  refine Set.Subset.antisymm P_subset_NP fun L hL => ?_
  have hred := gapCubicMaxCut_0997_npHard enc L hL
  exact (ofSet_mem_PromiseP (enc := enc) (A := L)).1
    (hred.mem_PromiseP hdec)

end Papers.arxiv_2602_14915
