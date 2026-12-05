module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690, https://arxiv.org/abs/2602.00690. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.HardnessCommon

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# `NP` Membership of Miniature Painting on 3-Color Grid Graphs (`arXiv:2602.00690`)

This module proves that `MiniaturePaintingLang` restricted to rectangular grid graphs with at most
`3` template colors belongs to `Cslib.Complexity.NP encPaintingDecisionInstance`.

Given a painting instance `inst` with `n = |V(G)|`, a certificate of length `2 * n + 2 * n^2`
encodes the grid dimensions `(a, b)` (`a * b = n`) and the row and column coordinates `(r_i, c_i) ∈
Fin a × Fin b` of each vertex in unary slices of length `n`.

## Main results

* `miniaturePainting_grid_threeColors_mem_NP`: `MiniaturePaintingLang (fun inst ↦ IsGridGraph
  inst.graph.induced ∧ AtMostThreeColors inst) ∈ Cslib.Complexity.NP encPaintingDecisionInstance`.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

private def gridAdjBool (r₁ c₁ r₂ c₂ : ℕ) : Bool :=
  (decide (r₁ = r₂) && (decide (c₁ + 1 = c₂) || decide (c₂ + 1 = c₁))) ||
    (decide (c₁ = c₂) && (decide (r₁ + 1 = r₂) || decide (r₂ + 1 = r₁)))

private def gridRowOf (w : List Bool) (n i : ℕ) : ℕ :=
  ((w.drop (2 * n + 2 * i * n)).take n).countP id

private def gridColOf (w : List Bool) (n i : ℕ) : ℕ :=
  ((w.drop (2 * n + (2 * i + 1) * n)).take n).countP id

private def checkGridThreeColors (p : PaintingInstance × List Bool) : Bool :=
  let V := p.1.graph.distinctVertices
  let n := V.length
  let a := (p.2.take n).countP id
  let b := ((p.2.drop n).take n).countP id
  decide ((usedColorsSorted p.1).length ≤ 3) &&
  decide (a * b = n) &&
  ((List.range n).all fun i ↦
    decide (gridRowOf p.2 n i < a) && decide (gridColOf p.2 n i < b)) &&
  ((List.range n).all fun i ↦
    (List.range n).all fun j ↦
      if decide (i = j) then true
      else !decide (gridRowOf p.2 n i = gridRowOf p.2 n j) ||
        !decide (gridColOf p.2 n i = gridColOf p.2 n j)) &&
  ((List.range n).all fun i ↦
    (List.range n).all fun j ↦
      let lhs := p.1.graph.adjBool (V.getD i 0) (V.getD j 0)
      let rhs := gridAdjBool (gridRowOf p.2 n i) (gridColOf p.2 n i)
        (gridRowOf p.2 n j) (gridColOf p.2 n j)
      if lhs then rhs else !rhs)

private theorem computableInPolyTime_gridAdjBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {r₁ c₁ r₂ c₂ : γ → ℕ}
    (hr₁ : ComputableInPolyTime r₁ enc encUnary) (hc₁ : ComputableInPolyTime c₁ enc encUnary)
    (hr₂ : ComputableInPolyTime r₂ enc encUnary) (hc₂ : ComputableInPolyTime c₂ enc encUnary) :
    ComputableInPolyTime (fun x ↦ gridAdjBool (r₁ x) (c₁ x) (r₂ x) (c₂ x)) enc encBool := by
  unfold gridAdjBool
  have h1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_eq' hr₁ hr₂)
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hc₁ (ComputableInPolyTime.const 1)) hc₂)
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hc₂ (ComputableInPolyTime.const 1)) hc₁))
  have h2 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_eq' hc₁ hc₂)
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hr₁ (ComputableInPolyTime.const 1)) hr₂)
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hr₂ (ComputableInPolyTime.const 1)) hr₁))
  exact ComputableInPolyTime.bool_or' h1 h2

private theorem computableInPolyTime_countP_bits {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x ↦ (f x).countP id) enc encUnary :=
  ComputableInPolyTime.countPWithInput
    ((bits_encList_polyTime encBool).1.comp hf) (ComputableInPolyTime.snd _ encBool)

private theorem computableInPolyTime_gridRowOf_comp {γ : Type} {enc : γ ↪ List Bool}
    {fw : γ → List Bool} {fn fi : γ → ℕ}
    (hw : ComputableInPolyTime fw enc encBits)
    (hn : ComputableInPolyTime fn enc encUnary)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun x ↦ gridRowOf (fw x) (fn x) (fi x)) enc encUnary := by
  unfold gridRowOf
  have hoff := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi) hn)
  exact computableInPolyTime_countP_bits
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hoff) hn)

private theorem computableInPolyTime_gridColOf_comp {γ : Type} {enc : γ ↪ List Bool}
    {fw : γ → List Bool} {fn fi : γ → ℕ}
    (hw : ComputableInPolyTime fw enc encBits)
    (hn : ComputableInPolyTime fn enc encUnary)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun x ↦ gridColOf (fw x) (fn x) (fi x)) enc encUnary := by
  unfold gridColOf
  have hoff := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi)
        (ComputableInPolyTime.const 1))
      hn)
  exact computableInPolyTime_countP_bits
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hoff) hn)

private theorem computableInPolyTime_checkGridThreeColors :
    ComputableInPolyTime checkGridThreeColors (encPair encPaintingInstance encBits) encBool := by
  unfold checkGridThreeColors
  set e0 := encPair encPaintingInstance encBits
  set e1 := encPair e0 encUnary
  set e2 := encPair e1 encUnary
  have hinst0 : ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ p.1)
      e0 encPaintingInstance := ComputableInPolyTime.fst _ _
  have hw0 : ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ p.2) e0 encBits :=
    ComputableInPolyTime.snd _ _
  have hG0 := encPaintingInstance_graph_polyTime hinst0
  have hV0 := Graph.computableInPolyTime_distinctVertices.comp hG0
  have hn0 := (ComputableInPolyTime.length_list encNat).comp hV0
  have ha0 := computableInPolyTime_countP_bits (ComputableInPolyTime.bitsTakeWithInput hw0 hn0)
  have hb0 := computableInPolyTime_countP_bits
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw0 hn0) hn0)
  have hcol := ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_usedColorsSorted.comp hinst0))
    (ComputableInPolyTime.const 3)
  have hprod := ComputableInPolyTime.unary_eq'
    (ComputableInPolyTime.unary_mul' ha0 hb0) hn0
  have hrng0 := ComputableInPolyTime.range.comp hn0
  have hbounds : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          decide (gridRowOf p.2 p.1.graph.distinctVertices.length i <
              (p.2.take p.1.graph.distinctVertices.length).countP id) &&
            decide (gridColOf p.2 p.1.graph.distinctVertices.length i <
              ((p.2.drop p.1.graph.distinctVertices.length).take
                p.1.graph.distinctVertices.length).countP id))
      e0 encBool := by
    refine ComputableInPolyTime.allWithInput hrng0 ?_
    have hp1 : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.1) e1 e0 :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.2)
        e1 encUnary := ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt'
        (computableInPolyTime_gridRowOf_comp (hw0.comp hp1) (hn0.comp hp1) hi1) (ha0.comp hp1))
      (ComputableInPolyTime.unary_lt'
        (computableInPolyTime_gridColOf_comp (hw0.comp hp1) (hn0.comp hp1) hi1) (hb0.comp hp1))
  have hinj : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          (List.range p.1.graph.distinctVertices.length).all fun j ↦
            if decide (i = j) then true
            else !decide (gridRowOf p.2 p.1.graph.distinctVertices.length i =
                gridRowOf p.2 p.1.graph.distinctVertices.length j) ||
              !decide (gridColOf p.2 p.1.graph.distinctVertices.length i =
                gridColOf p.2 p.1.graph.distinctVertices.length j))
      e0 encBool := by
    refine ComputableInPolyTime.allWithInput hrng0 ?_
    have hp1 : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.1) e1 e0 :=
      ComputableInPolyTime.fst _ _
    refine ComputableInPolyTime.allWithInput (hrng0.comp hp1) ?_
    have hq2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1) e2 e1 :=
      ComputableInPolyTime.fst _ _
    have hp2 := hp1.comp hq2
    have hi2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1.2) e2 encUnary :=
      (ComputableInPolyTime.snd e0 encUnary).comp hq2
    have hj2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hri := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hrj := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    have hci := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hcj := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_eq' hi2 hj2)
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hri hrj))
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hci hcj)))
  have hadj : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          (List.range p.1.graph.distinctVertices.length).all fun j ↦
            let lhs := p.1.graph.adjBool (p.1.graph.distinctVertices.getD i 0)
              (p.1.graph.distinctVertices.getD j 0)
            let rhs := gridAdjBool
              (gridRowOf p.2 p.1.graph.distinctVertices.length i)
              (gridColOf p.2 p.1.graph.distinctVertices.length i)
              (gridRowOf p.2 p.1.graph.distinctVertices.length j)
              (gridColOf p.2 p.1.graph.distinctVertices.length j)
            if lhs then rhs else !rhs)
      e0 encBool := by
    refine ComputableInPolyTime.allWithInput hrng0 ?_
    have hp1 : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.1) e1 e0 :=
      ComputableInPolyTime.fst _ _
    refine ComputableInPolyTime.allWithInput (hrng0.comp hp1) ?_
    have hq2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1) e2 e1 :=
      ComputableInPolyTime.fst _ _
    have hp2 := hp1.comp hq2
    have hi2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1.2) e2 encUnary :=
      (ComputableInPolyTime.snd e0 encUnary).comp hq2
    have hj2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hV2 := hV0.comp hp2
    have hvi := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      (hV2.prod hi2)
    have hvj := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      (hV2.prod hj2)
    have hlhs := Graph.computableInPolyTime_adjBool_comp (hG0.comp hp2) hvi hvj
    have hri := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hrj := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    have hci := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hcj := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    have hrhs := computableInPolyTime_gridAdjBool_comp hri hci hrj hcj
    exact ComputableInPolyTime.ite' hlhs hrhs (ComputableInPolyTime.bool_not.comp hrhs)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hcol hprod) hbounds) hinj) hadj

private theorem gridAdjBool_eq_true_iff {a b : ℕ} (p q : Fin a × Fin b) :
    gridAdjBool p.1.1 p.2.1 q.1.1 q.2.1 = true ↔ (gridGraph a b).Adj p q := by
  rw [gridGraph_adj]
  unfold gridAdjBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  tauto

private theorem checkGridThreeColors_sound (inst : PaintingInstance) (w : List Bool)
    (h : checkGridThreeColors (inst, w) = true) :
    IsGridGraph inst.graph.induced ∧ AtMostThreeColors inst := by
  classical
  unfold checkGridThreeColors at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hcol, hprod⟩, hbounds⟩, hinj⟩, hadj⟩ := h
  refine ⟨?_, (atMostThreeColors_iff_usedColorsSorted inst).mpr hcol⟩
  set V := inst.graph.distinctVertices
  set n := V.length
  set a := (w.take n).countP id
  set b := ((w.drop n).take n).countP id
  rw [isGridGraph_iff]
  refine ⟨a, b, ?_⟩
  have hidx_lt : ∀ v : {x // x ∈ inst.graph.vertices}, V.idxOf v.1 < n :=
    fun v ↦ List.idxOf_lt_length_iff.mpr (inst.graph.mem_distinctVertices.mpr v.2)
  let f : {x // x ∈ inst.graph.vertices} → Fin a × Fin b := fun v ↦
    (⟨gridRowOf w n (V.idxOf v.1), (hbounds _ (hidx_lt v)).1⟩,
     ⟨gridColOf w n (V.idxOf v.1), (hbounds _ (hidx_lt v)).2⟩)
  have hf_inj : Function.Injective f := by
    intro u v hEq
    have hr : gridRowOf w n (V.idxOf u.1) = gridRowOf w n (V.idxOf v.1) :=
      congrArg (fun p : Fin a × Fin b ↦ p.1.1) hEq
    have hc : gridColOf w n (V.idxOf u.1) = gridColOf w n (V.idxOf v.1) :=
      congrArg (fun p : Fin a × Fin b ↦ p.2.1) hEq
    have hchk := hinj (V.idxOf u.1) (hidx_lt u) (V.idxOf v.1) (hidx_lt v)
    by_cases hiu : V.idxOf u.1 = V.idxOf v.1
    · have hopt : V[V.idxOf u.1]? = V[V.idxOf v.1]? := congrArg (fun k ↦ V[k]?) hiu
      rw [List.getElem?_eq_getElem (hidx_lt u), List.getElem?_eq_getElem (hidx_lt v),
        List.getElem_idxOf (hidx_lt u), List.getElem_idxOf (hidx_lt v)] at hopt
      exact Subtype.ext (Option.some.inj hopt)
    · simp only [hiu, ↓reduceIte, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hchk
      rcases hchk with hne | hne
      · exact (hne hr).elim
      · exact (hne hc).elim
  have hcardV : Fintype.card {x // x ∈ inst.graph.vertices} = n := by
    dsimp only [n, V]
    rw [← List.toFinset_card_of_nodup inst.graph.nodup_distinctVertices]
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v _; exact List.mem_toFinset.mpr (inst.graph.mem_distinctVertices.mpr v.2)
    · intro _ _ _ _ hEq; exact Subtype.ext hEq
    · intro u hu
      exact ⟨⟨u, inst.graph.mem_distinctVertices.mp (List.mem_toFinset.mp hu)⟩,
        Finset.mem_univ _, rfl⟩
  have hcard_eq : Fintype.card {x // x ∈ inst.graph.vertices} = Fintype.card (Fin a × Fin b) := by
    rw [hcardV, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hprod]
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hcard_eq⟩
  refine ⟨⟨Equiv.ofBijective f hf_bij, ?_⟩⟩
  intro u v
  have hchk := hadj (V.idxOf u.1) (hidx_lt u) (V.idxOf v.1) (hidx_lt v)
  have hgu : V.getD (V.idxOf u.1) 0 = u.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt u), Option.getD_some,
      List.getElem_idxOf (hidx_lt u)]
  have hgv : V.getD (V.idxOf v.1) 0 = v.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt v), Option.getD_some,
      List.getElem_idxOf (hidx_lt v)]
  rw [hgu, hgv] at hchk
  have hiff_bool :
      inst.graph.adjBool u.1 v.1 =
        gridAdjBool (gridRowOf w n (V.idxOf u.1)) (gridColOf w n (V.idxOf u.1))
          (gridRowOf w n (V.idxOf v.1)) (gridColOf w n (V.idxOf v.1)) := by
    cases hl : inst.graph.adjBool u.1 v.1 <;>
      cases hr : gridAdjBool (gridRowOf w n (V.idxOf u.1)) (gridColOf w n (V.idxOf u.1))
        (gridRowOf w n (V.idxOf v.1)) (gridColOf w n (V.idxOf v.1)) <;>
      simp [hl, hr] at hchk ⊢
  change (gridGraph a b).Adj (f u) (f v) ↔ inst.graph.toSimpleGraph.Adj u.1 v.1
  rw [← gridAdjBool_eq_true_iff (f u) (f v), ← inst.graph.adjBool_eq_true_iff]
  exact ⟨fun h1 ↦ hiff_bool.trans h1, fun h1 ↦ hiff_bool.symm.trans h1⟩

private theorem slice_countP_block (n : ℕ) (blocks : List (List Bool))
    (hlen : ∀ blk ∈ blocks, blk.length = n) (j : ℕ) (hj : j < blocks.length) (k : ℕ) :
    (((blocks.flatten ++ List.replicate k false).drop (j * n)).take n) = blocks[j]'hj := by
  induction blocks generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have hb : b.length = n := hlen b List.mem_cons_self
    cases j with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.append_assoc,
        List.getElem_cons_zero]
      exact List.take_left' hb
    | succ j' =>
      simp only [List.flatten_cons, List.append_assoc, List.getElem_cons_succ]
      rw [show (j' + 1) * n = n + j' * n by ring, List.drop_append,
        List.drop_eq_nil_of_le (by omega), List.nil_append, hb, Nat.add_sub_cancel_left]
      exact ih (fun x hx ↦ hlen x (List.mem_cons_of_mem b hx)) j' (by simpa using hj)

private theorem checkGridThreeColors_complete (inst : PaintingInstance)
    (h : IsGridGraph inst.graph.induced ∧ AtMostThreeColors inst) :
    ∃ w : List Bool,
      w.length ≤ (2 * Polynomial.X ^ 2 + 2 * Polynomial.X : Polynomial ℕ).eval
        inst.graph.distinctVertices.length ∧
      ∀ k : ℕ, checkGridThreeColors (inst, w ++ List.replicate k false) = true := by
  classical
  obtain ⟨hgrid, h3col⟩ := h
  obtain ⟨a0, b0, ⟨e⟩⟩ := isGridGraph_iff.mp hgrid
  set V := inst.graph.distinctVertices
  set n := V.length
  have hcardV : Fintype.card {x // x ∈ inst.graph.vertices} = n := by
    dsimp only [n, V]
    rw [← List.toFinset_card_of_nodup inst.graph.nodup_distinctVertices]
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v _; exact List.mem_toFinset.mpr (inst.graph.mem_distinctVertices.mpr v.2)
    · intro _ _ _ _ hEq; exact Subtype.ext hEq
    · intro u hu
      exact ⟨⟨u, inst.graph.mem_distinctVertices.mp (List.mem_toFinset.mp hu)⟩,
        Finset.mem_univ _, rfl⟩
  have hab0 : a0 * b0 = n := by
    have := Fintype.card_congr e.toEquiv
    rw [hcardV, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  by_cases hn0 : n = 0
  · refine ⟨[], by simp, fun k ↦ ?_⟩
    unfold checkGridThreeColors
    simp only [V, n] at *
    simp [hn0, (atMostThreeColors_iff_usedColorsSorted inst).mp h3col]
  · have ha_pos : 0 < a0 := Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [h0, zero_mul] at hab0; omega)
    have hb_pos : 0 < b0 := Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [h0, mul_zero] at hab0; omega)
    have ha_le : a0 ≤ n := by rw [← hab0]; exact Nat.le_mul_of_pos_right a0 hb_pos
    have hb_le : b0 ≤ n := by rw [← hab0]; exact Nat.le_mul_of_pos_left b0 ha_pos
    let mkBlock (m : ℕ) : List Bool := List.replicate m true ++ List.replicate (n - m) false
    have hmkLen : ∀ m ≤ n, (mkBlock m).length = n := fun m hm ↦ by simp [mkBlock]; omega
    have hmkCnt : ∀ m ≤ n, (mkBlock m).countP id = m := fun m _ ↦ by
      simp [mkBlock, List.countP_append, List.countP_replicate]
    let vtxOf (i : ℕ) : {x // x ∈ inst.graph.vertices} :=
      if hi : i < n then ⟨V[i]'hi, inst.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩
      else ⟨V[0]'(Nat.pos_of_ne_zero hn0),
        inst.graph.mem_distinctVertices.mp (List.getElem_mem (Nat.pos_of_ne_zero hn0))⟩
    let blocks : List (List Bool) :=
      mkBlock a0 :: mkBlock b0 ::
        ((List.range n).flatMap fun i ↦ [mkBlock (e (vtxOf i)).1.1, mkBlock (e (vtxOf i)).2.1])
    have hblocks_len : blocks.length = 2 + 2 * n := by
      simp only [blocks, List.length_cons, List.length_nil, List.length_flatMap, List.map_const',
        List.sum_replicate, List.length_range, smul_eq_mul]
      omega
    have hblocks_each : ∀ blk ∈ blocks, blk.length = n := by
      intro blk hblk
      rcases List.mem_cons.mp hblk with rfl | h1
      · exact hmkLen a0 ha_le
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hmkLen b0 hb_le
        · obtain ⟨i, _, hmem⟩ := List.mem_flatMap.mp h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact hmkLen _ (le_trans (Nat.le_of_lt (e (vtxOf i)).1.2) ha_le)
          · exact hmkLen _ (le_trans (Nat.le_of_lt (e (vtxOf i)).2.2) hb_le)
    have hblocks_get_rc : ∀ (i : ℕ) (hi : i < n),
        blocks[2 + 2 * i]'(by omega) = mkBlock (e (vtxOf i)).1.1 ∧
        blocks[2 + 2 * i + 1]'(by omega) = mkBlock (e (vtxOf i)).2.1 := by
      intro i hi
      have hflat : ∀ (l : List ℕ) (f g : ℕ → List Bool) (j : ℕ) (hj : j < l.length),
          (l.flatMap fun x ↦ [f x, g x])[2 * j]'(by
            simp [List.length_flatMap]; omega) = f (l[j]'hj) ∧
          (l.flatMap fun x ↦ [f x, g x])[2 * j + 1]'(by
            simp [List.length_flatMap]; omega) = g (l[j]'hj) := by
        intro l f g
        induction l with
        | nil => intro j hj; simp at hj
        | cons x xs ih =>
          intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              show 2 * (j' + 1) = (2 * j') + 2 by omega,
              List.getElem_cons_succ]
            exact ih j' (by simpa using hj)
      have hr := hflat (List.range n) (fun i ↦ mkBlock (e (vtxOf i)).1.1)
        (fun i ↦ mkBlock (e (vtxOf i)).2.1) i (by simpa using hi)
      simp only [List.getElem_range] at hr
      simpa [blocks, show 2 + 2 * i = 2 * i + 2 by omega,
        show 2 + 2 * i + 1 = (2 * i + 1) + 2 by omega] using hr
    refine ⟨blocks.flatten, ?_, fun k ↦ ?_⟩
    · have hflen : blocks.flatten.length = (2 + 2 * n) * n := by
        rw [List.length_flatten]
        have hmap : blocks.map List.length = List.replicate blocks.length n :=
          List.eq_replicate_iff.mpr ⟨by simp, fun l hl ↦ by
            obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hl; exact hblocks_each blk hblk⟩
        rw [hmap, List.sum_replicate, smul_eq_mul, hblocks_len]
      rw [hflen]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
    · have ha_val : ((blocks.flatten ++ List.replicate k false).take n).countP id = a0 := by
        have hs := slice_countP_block n blocks hblocks_each 0 (by omega) k
        simp only [Nat.zero_mul, List.drop_zero, blocks, List.getElem_cons_zero] at hs
        rw [hs, hmkCnt a0 ha_le]
      have hb_val :
          (((blocks.flatten ++ List.replicate k false).drop n).take n).countP id = b0 := by
        have hs := slice_countP_block n blocks hblocks_each 1 (by omega) k
        simp only [one_mul, blocks, List.getElem_cons_succ, List.getElem_cons_zero] at hs
        rw [hs, hmkCnt b0 hb_le]
      have hrow_val : ∀ (i : ℕ) (hi : i < n),
          gridRowOf (blocks.flatten ++ List.replicate k false) n i = (e (vtxOf i)).1.1 := by
        intro i hi
        unfold gridRowOf
        have hs := slice_countP_block n blocks hblocks_each (2 + 2 * i) (by omega) k
        rw [show (2 + 2 * i) * n = 2 * n + 2 * i * n by ring] at hs
        rw [hs, (hblocks_get_rc i hi).1, hmkCnt _ (le_trans (Nat.le_of_lt (e (vtxOf i)).1.2) ha_le)]
      have hcol_val : ∀ (i : ℕ) (hi : i < n),
          gridColOf (blocks.flatten ++ List.replicate k false) n i = (e (vtxOf i)).2.1 := by
        intro i hi
        unfold gridColOf
        have hs := slice_countP_block n blocks hblocks_each (2 + 2 * i + 1) (by omega) k
        rw [show (2 + 2 * i + 1) * n = 2 * n + (2 * i + 1) * n by ring] at hs
        rw [hs, (hblocks_get_rc i hi).2, hmkCnt _ (le_trans (Nat.le_of_lt (e (vtxOf i)).2.2) hb_le)]
      unfold checkGridThreeColors
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨⟨⟨(atMostThreeColors_iff_usedColorsSorted inst).mp h3col, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [ha_val, hb_val]; exact hab0
      · intro i hi
        rw [ha_val, hb_val, hrow_val i hi, hcol_val i hi]
        exact ⟨(e (vtxOf i)).1.2, (e (vtxOf i)).2.2⟩
      · intro i hi j hj
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          rw [hrow_val i hi, hrow_val j hj, hcol_val i hi, hcol_val j hj]
          by_contra hnot
          push Not at hnot
          have heq : e (vtxOf i) = e (vtxOf j) :=
            Prod.ext (Fin.ext hnot.1) (Fin.ext hnot.2)
          have hveq : vtxOf i = vtxOf j := e.injective heq
          have hval : V[i]'hi = V[j]'hj := by
            have hi' : i < n := hi
            have hj' : j < n := hj
            have hsub := congrArg Subtype.val hveq
            simp only [vtxOf, hi', hj', ↓reduceDIte] at hsub
            exact hsub
          have hfin := List.nodup_iff_injective_getElem.mp inst.graph.nodup_distinctVertices
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hval
          exact hij (congrArg Fin.val hfin)
      · intro i hi j hj
        have hi' : i < n := hi
        have hj' : j < n := hj
        rw [hrow_val i hi', hrow_val j hj', hcol_val i hi', hcol_val j hj']
        have hgi : V.getD i 0 = (vtxOf i).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          simp only [vtxOf, hi', ↓reduceDIte]; rfl
        have hgj : V.getD j 0 = (vtxOf j).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          simp only [vtxOf, hj', ↓reduceDIte]; rfl
        rw [hgi, hgj]
        have hiff : inst.graph.adjBool (vtxOf i).1 (vtxOf j).1 = true ↔
            gridAdjBool (e (vtxOf i)).1.1 (e (vtxOf i)).2.1
              (e (vtxOf j)).1.1 (e (vtxOf j)).2.1 = true := by
          rw [inst.graph.adjBool_eq_true_iff (vtxOf i).1 (vtxOf j).1,
            gridAdjBool_eq_true_iff (e (vtxOf i)) (e (vtxOf j))]
          exact e.map_rel_iff'.symm
        cases hl : inst.graph.adjBool (vtxOf i).1 (vtxOf j).1 <;>
          cases hr : gridAdjBool (e (vtxOf i)).1.1 (e (vtxOf i)).2.1
            (e (vtxOf j)).1.1 (e (vtxOf j)).2.1 <;>
          simp_all

/-- `MiniaturePaintingLang` restricted to 3-color rectangular grid graphs lies in `NP`. -/
theorem miniaturePainting_grid_threeColors_mem_NP :
    MiniaturePaintingLang (fun inst ↦ IsGridGraph inst.graph.induced ∧ AtMostThreeColors inst) ∈
      Cslib.Complexity.NP encPaintingDecisionInstance :=
  miniaturePainting_mem_NP_of_npPred
    (2 * Polynomial.X ^ 2 + 2 * Polynomial.X)
    checkGridThreeColors
    computableInPolyTime_checkGridThreeColors
    checkGridThreeColors_sound
    checkGridThreeColors_complete

end Papers.arxiv_2602_00690
