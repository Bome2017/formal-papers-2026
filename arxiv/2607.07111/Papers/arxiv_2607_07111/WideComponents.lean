module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Václav Blažej, Jadwiga
   Czyżewska, Michał Pilipczuk, Evangelos Protopapas, "A coarse block-cut tree theorem",
   arXiv:2607.07111v1, https://arxiv.org/abs/2607.07111. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07111.LayerBfs

/-!
# Linear-Time Wide-Component Labeling on `blockTreeAdj`

This module implements linear-time FIFO wide-component labeling for Phase 4 of the coarse
block-cut tree-decomposition algorithm from Section 3 of *A coarse block-cut tree theorem*
(`arXiv:2607.07111v1`), under standard Lean axioms:

- `wideNeighborScanVec`, `wideExploreLoop`, and `computeWideComps`: labels connected components
  of non-compact blocks in `blockTreeAdj` via materialized `Vector` tables in at most `5 * k`
  instrumented steps (`computeWideComps_spec`, `computeWideComps_steps_le_of_isTree`).

## Source correspondence

Corresponds to `notes.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 1. Linear-Time Wide-Component Labeling on `blockTreeAdj` -/

section WideComponents

/-- Scan neighbor list `ws` of a non-compact block, collecting unvisited non-compact neighbors
(`isCompact w = false` and `compVec[w.1] = none`) and labeling them with representative `cId`. -/
def wideNeighborScanVec {k : ℕ} (isCompact : Fin k → Bool) (cId : Fin k) :
    List (Fin k) → Vector (Option (Fin k)) k → List (Fin k) × Vector (Option (Fin k)) k
  | [], comp => ([], comp)
  | w :: ws, comp =>
    if isCompact w then wideNeighborScanVec isCompact cId ws comp
    else match comp[w.1] with
    | some _ => wideNeighborScanVec isCompact cId ws comp
    | none =>
      let res := wideNeighborScanVec isCompact cId ws (comp.set w.1 (some cId))
      (w :: res.1, res.2)

/-- Base case of `wideNeighborScanVec` on the empty list. -/
@[simp, grind =]
lemma wideNeighborScanVec_nil {k : ℕ} (isCompact : Fin k → Bool) (cId : Fin k)
    (comp : Vector (Option (Fin k)) k) :
    wideNeighborScanVec isCompact cId [] comp = ([], comp) := rfl

private lemma wideNeighborScanVec_spec {k : ℕ} (isCompact : Fin k → Bool) (cId : Fin k)
    (ws : List (Fin k)) (hnd : ws.Nodup) (comp : Vector (Option (Fin k)) k) :
    let res := wideNeighborScanVec isCompact cId ws comp
    res.1.Nodup ∧ (∀ x : Fin k, x ∈ res.1 ↔ x ∈ ws ∧ isCompact x = false ∧ comp[x.1] = none) ∧
      (∀ x : Fin k, res.2[x.1] =
        if x ∈ ws ∧ isCompact x = false ∧ comp[x.1] = none then some cId else comp[x.1]) := by
  induction ws generalizing comp with
  | nil => simp [wideNeighborScanVec]
  | cons w ws ih =>
    rcases List.nodup_cons.mp hnd with ⟨hw, hnd'⟩
    by_cases hskip : isCompact w = true ∨ ∃ c, comp[w.1] = some c
    · obtain ⟨h1, h2, h3⟩ := ih hnd' comp
      have hres : wideNeighborScanVec isCompact cId (w :: ws) comp =
          wideNeighborScanVec isCompact cId ws comp := by
        rcases hskip with h | ⟨c, h⟩ <;>
          [simp [wideNeighborScanVec, h];
           by_cases hc : isCompact w <;> simp [wideNeighborScanVec, hc, h]]
      rw [hres]; refine ⟨h1, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
        · simp only [h2, h3, List.mem_cons]; by_cases hxw : x = w
          · subst hxw; rcases hskip with h | ⟨c, h⟩ <;> simp [h]
          · simp [hxw]
    · simp only [not_or, not_exists, Bool.not_eq_true] at hskip
      obtain ⟨hcw_f, hdw⟩ : isCompact w = false ∧ comp[w.1] = none :=
        ⟨hskip.1, by cases h : comp[w.1] <;> [rfl; exact False.elim (hskip.2 _ h)]⟩
      let comp₁ := comp.set w.1 (some cId)
      obtain ⟨h1, h2, h3⟩ := ih hnd' comp₁
      have hne : ∀ {x : Fin k}, x ≠ w → comp₁[x.1] = comp[x.1] := fun {x} hx ↦
        Vector.getElem_set_ne w.isLt x.isLt (fun h ↦ hx (Fin.ext h).symm)
      simp only [wideNeighborScanVec, hcw_f, hdw, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨⟨fun hm ↦ hw ((h2 w).mp hm).1, h1⟩, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
        simp only [List.mem_cons]
      · by_cases hxw : x = w
        · subst hxw; simp [hcw_f, hdw]
        · simp only [hxw, false_or]; exact (h2 x).trans (by simp [hne hxw])
      · by_cases hxw : x = w
        · subst hxw; rw [h3 x]; simp [hw, hcw_f, hdw, comp₁]
        · rw [h3 x]; simp [hxw, hne hxw]

/-- Fuel-bounded FIFO exploration loop for a connected component of non-compact blocks in
`treeAdj` using an `O(1)`-indexed `Vector`, returning `(compVec, steps)`. -/
def wideExploreLoop {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (cId : Fin k) : ℕ → List (Fin k) → Vector (Option (Fin k)) k → ℕ →
    Vector (Option (Fin k)) k × ℕ
  | 0, _, comp, steps => (comp, steps)
  | _ + 1, [], comp, steps => (comp, steps)
  | fuel + 1, u :: rest, comp, steps =>
    let res := wideNeighborScanVec isCompact cId (treeAdj.adj u) comp
    wideExploreLoop treeAdj isCompact cId fuel (rest ++ res.1) res.2
      (steps + (1 + (treeAdj.adj u).length))

/-- Zero-fuel base case of `wideExploreLoop`. -/
@[simp, grind =]
lemma wideExploreLoop_zero {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (cId : Fin k) (q : List (Fin k)) (comp : Vector (Option (Fin k)) k) (steps : ℕ) :
    wideExploreLoop treeAdj isCompact cId 0 q comp steps = (comp, steps) := rfl

/-- Empty-queue base case of `wideExploreLoop`. -/
@[simp, grind =]
lemma wideExploreLoop_nil {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (cId : Fin k) (fuel : ℕ) (comp : Vector (Option (Fin k)) k) (steps : ℕ) :
    wideExploreLoop treeAdj isCompact cId fuel [] comp steps = (comp, steps) := by
  cases fuel <;> rfl

/-- Outer scan over `List.finRange k` labeling every connected component of non-compact blocks in
`treeAdj` inside a materialized `Vector (Option (Fin k)) k`. -/
def computeWideCompsAux {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool) :
    List (Fin k) → Vector (Option (Fin k)) k → ℕ → Vector (Option (Fin k)) k × ℕ
  | [], comp, steps => (comp, steps)
  | b :: bs, comp, steps =>
    if !isCompact b && (comp[b.1]).isNone then
      let res := wideExploreLoop treeAdj isCompact b k [b]
        (comp.set b.1 (some b)) (steps + 1)
      computeWideCompsAux treeAdj isCompact bs res.1 res.2
    else computeWideCompsAux treeAdj isCompact bs comp (steps + 1)

/-- Computes materialized connected-component labels `compVec : Vector (Option (Fin k)) k` and
total instrumented elementary steps (including `k`-element allocation) for the subgraph of
non-compact blocks in `treeAdj`. -/
def computeWideComps {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (steps : ℕ := 0) : Vector (Option (Fin k)) k × ℕ :=
  let init := replicateVecSteps k (none : Option (Fin k)) steps
  computeWideCompsAux treeAdj isCompact (List.finRange k) init.1 init.2

/-- Definitional expansion of `computeWideComps`. -/
lemma computeWideComps_def {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (steps : ℕ := 0) :
    computeWideComps treeAdj isCompact steps =
      let init := replicateVecSteps k (none : Option (Fin k)) steps
      computeWideCompsAux treeAdj isCompact (List.finRange k) init.1 init.2 := rfl

private structure WideStateInv {k : ℕ} (H : SimpleGraph (Fin k)) (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) (queue : List (Fin k)) (comp : Vector (Option (Fin k)) k)
    (outerCount steps : ℕ) : Prop where
  comp_wide : ∀ x c, comp[x.1] = some c →
    isCompact x = false ∧ isCompact c = false ∧ comp[c.1] = some c
  comp_reach : ∀ x c, comp[x.1] = some c → ∀ (hx : isCompact x = false) (hc : isCompact c = false),
    (H.induce {b | isCompact b = false}).Reachable ⟨x, hx⟩ ⟨c, hc⟩
  closed : ∀ x c, comp[x.1] = some c → x ∉ queue →
    ∀ y, H.Adj x y → isCompact y = false → comp[y.1] = some c
  steps_eq : steps = outerCount +
    ∑ x ∈ Finset.univ.filter (fun x : Fin k ↦ (comp[x.1]).isSome ∧ x ∉ queue),
      (1 + (treeAdj.adj x).length)

private lemma wideExploreLoop_inv {k : ℕ} {H : SimpleGraph (Fin k)} {treeAdj : AdjListGraph k}
    (hH : treeAdj.Represents H) {isCompact : Fin k → Bool} {cId : Fin k} {outerCount : ℕ} :
    ∀ (fuel : ℕ) (queue : List (Fin k)) (comp : Vector (Option (Fin k)) k) (steps : ℕ),
      WideStateInv H treeAdj isCompact queue comp outerCount steps →
      isCompact cId = false → comp[cId.1] = some cId → queue.Nodup →
      (∀ v ∈ queue, comp[v.1] = some cId) →
      queue.length + (Finset.univ.filter fun v : Fin k ↦ comp[v.1] = none).card ≤ fuel →
      let res := wideExploreLoop treeAdj isCompact cId fuel queue comp steps
      WideStateInv H treeAdj isCompact [] res.1 outerCount res.2 ∧
        res.1[cId.1] = some cId ∧ (∀ x : Fin k, (comp[x.1]).isSome = true → res.1[x.1] = comp[x.1])
  | 0, queue, _, _, hinv, _, hcs, _, _, hfuel => by
    obtain rfl : queue = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨hinv, hcs, fun _ _ ↦ rfl⟩
  | _ + 1, [], _, _, hinv, _, hcs, _, _, _ => ⟨hinv, hcs, fun _ _ ↦ rfl⟩
  | fuel + 1, u :: rest, comp, steps, hinv, hcw, hcs, hndq, hqeq, hfuel => by
    obtain ⟨hnd, hmem, hceq⟩ :=
      wideNeighborScanVec_spec isCompact cId (treeAdj.adj u) (hH.nodup u) comp
    set res := wideNeighborScanVec isCompact cId (treeAdj.adj u) comp
    rcases List.nodup_cons.mp hndq with ⟨hu_rest, hrest_nd⟩
    have hu_eq : comp[u.1] = some cId := hqeq u (by simp)
    have hu_wide : isCompact u = false := (hinv.comp_wide u cId hu_eq).1
    have hpres : ∀ x : Fin k, (comp[x.1]).isSome = true → res.2[x.1] = comp[x.1] := fun x hx ↦ by
      rw [hceq x]; split_ifs with hc <;> [simp [hc.2.2] at hx; rfl]
    have hfp : ∀ w ∈ res.1, H.Adj u w ∧ isCompact w = false ∧ comp[w.1] = none := fun w hw ↦
      ⟨(hH.mem_adj_iff u w).mp ((hmem w).mp hw).1, ((hmem w).mp hw).2.1, ((hmem w).mp hw).2.2⟩
    have hinv' : WideStateInv H treeAdj isCompact (rest ++ res.1) res.2 outerCount
        (steps + (1 + (treeAdj.adj u).length)) :=
      { comp_wide := fun x c hxc ↦ by
          rw [hceq x] at hxc; split_ifs at hxc with hc
          · obtain rfl := Option.some.inj hxc
            exact ⟨hc.2.1, hcw, by rw [hpres cId (by simp [hcs]), hcs]⟩
          · obtain ⟨hx, hc', hcc⟩ := hinv.comp_wide x c hxc
            exact ⟨hx, hc', by rw [hpres c (by simp [hcc]), hcc]⟩
        comp_reach := fun x c hxc hx hc ↦ by
          rw [hceq x] at hxc; split_ifs at hxc with hc'
          · obtain rfl := Option.some.inj hxc
            have hadj_ind : (H.induce {b | isCompact b = false}).Adj ⟨x, hx⟩ ⟨u, hu_wide⟩ :=
              ((hH.mem_adj_iff u x).mp hc'.1).symm
            exact hadj_ind.reachable.trans (hinv.comp_reach u cId hu_eq hu_wide hc)
          · exact hinv.comp_reach x c hxc hx hc
        closed := fun x c hxc hnq y hxy hy ↦ by
          rw [List.mem_append, not_or] at hnq
          have hxc0 : comp[x.1] = some c := by
            rwa [hceq x, ite_eq_right_iff.mpr fun h ↦ absurd ((hmem x).mpr h) hnq.2] at hxc
          by_cases hxu : x = u
          · obtain rfl : c = cId := Option.some.inj ((hxu ▸ hxc0).symm.trans hu_eq)
            cases hcy : comp[y.1] with
            | none => rw [hceq y, ite_eq_left_iff.mpr fun h ↦
                absurd ⟨(hH.mem_adj_iff u y).mpr (hxu ▸ hxy), hy, hcy⟩ h]
            | some c' =>
              have hc' : c' = c := Option.some.inj <|
                if hyq : y ∈ u :: rest then hcy.symm.trans (hqeq y hyq)
                else (hinv.closed y c' hcy hyq u (hxu ▸ hxy).symm hu_wide).symm.trans hu_eq
              rw [hpres y (by simp [hcy]), hcy, hc']
          · have hcy := hinv.closed x c hxc0 (by simp [hxu, hnq.1]) y hxy hy
            rw [hpres y (by simp [hcy]), hcy]
        steps_eq := by
          have hset :
              Finset.univ.filter (fun v : Fin k ↦ (res.2[v.1]).isSome ∧ v ∉ rest ++ res.1) =
                insert u
                  (Finset.univ.filter (fun v : Fin k ↦ (comp[v.1]).isSome ∧ v ∉ u :: rest)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              List.mem_append, List.mem_cons, not_or]
            have his : (res.2[v.1]).isSome = true ↔ (comp[v.1]).isSome = true ∨ v ∈ res.1 := by
              rw [hceq v, hmem v]
              by_cases hc : v ∈ treeAdj.adj u ∧ isCompact v = false ∧ comp[v.1] = none <;> simp [hc]
            rw [his]; by_cases hvu : v = u
            · subst hvu; by_cases hvr : v ∈ res.1
              · have hnone := (hfp v hvr).2.2; rw [hnone] at hu_eq; cases hu_eq
              · simp [hu_eq, hu_rest, hvr]
            · by_cases hvr : v ∈ res.1 <;> [simp [hvu, hvr, (hfp v hvr).2.2]; simp [hvu, hvr]]
          rw [hset, Finset.sum_insert (by simp), hinv.steps_eq]; ring }
    have hsub : res.1.toFinset ⊆ Finset.univ.filter (fun v : Fin k ↦ comp[v.1] = none) :=
      fun v hv ↦ by simpa using ((hmem v).mp (List.mem_toFinset.mp hv)).2.2
    have hsdiff : Finset.univ.filter (fun v : Fin k ↦ res.2[v.1] = none) =
        (Finset.univ.filter (fun v : Fin k ↦ comp[v.1] = none)) \ res.1.toFinset := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        List.mem_toFinset]; rw [hceq v, hmem v]
      by_cases hv : v ∈ treeAdj.adj u ∧ isCompact v = false ∧ comp[v.1] = none <;> simp [hv]
    have hfuel' : (rest ++ res.1).length +
        (Finset.univ.filter fun v : Fin k ↦ res.2[v.1] = none).card ≤ fuel := by
      rw [List.length_append, hsdiff, Finset.card_sdiff_of_subset hsub,
        List.toFinset_card_of_nodup hnd]
      have hle := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hnd] at hle
      rw [List.length_cons] at hfuel; omega
    obtain ⟨hend, hcs', hpend⟩ := wideExploreLoop_inv hH fuel (rest ++ res.1) res.2
      (steps + (1 + (treeAdj.adj u).length)) hinv' hcw (by rw [hpres cId (by simp [hcs]), hcs])
      (List.nodup_append.mpr ⟨hrest_nd, hnd, fun a ha b hb hab ↦ by
        have hxq := hqeq a (List.mem_cons_of_mem u ha); rw [(hfp a (hab ▸ hb)).2.2] at hxq
        simp at hxq⟩)
      (fun v hv ↦ (List.mem_append.mp hv).elim
        (fun h1 ↦ by
          have hve := hqeq v (List.mem_cons_of_mem u h1); rw [hpres v (by simp [hve]), hve])
        (fun h2 ↦ by rw [hceq v, ite_eq_left_iff.mpr fun h ↦ absurd ((hmem v).mp h2) h])) hfuel'
    exact ⟨hend, hcs', fun x hx ↦ (hpend x (by rw [hpres x hx]; exact hx)).trans (hpres x hx)⟩

private lemma computeWideCompsAux_inv {k : ℕ} {H : SimpleGraph (Fin k)}
    {treeAdj : AdjListGraph k} (hH : treeAdj.Represents H) (isCompact : Fin k → Bool)
    (initSteps : ℕ) :
    ∀ (todo : List (Fin k)) (comp : Vector (Option (Fin k)) k) (steps : ℕ),
      todo.length ≤ k →
      WideStateInv H treeAdj isCompact [] comp (initSteps + (k - todo.length)) steps →
      (∀ b, b ∉ todo → isCompact b = false → (comp[b.1]).isSome = true) →
      let res := computeWideCompsAux treeAdj isCompact todo comp steps
      WideStateInv H treeAdj isCompact [] res.1 (initSteps + k) res.2 ∧
        (∀ b : Fin k, isCompact b = false → (res.1[b.1]).isSome = true)
  | [], _, _, _, hinv, hcov =>
      ⟨by simpa [computeWideCompsAux] using hinv, fun b hb ↦ hcov b (by simp) hb⟩
  | b :: bs, comp, steps, hlen, hinv, hcov => by
    dsimp only [computeWideCompsAux]
    have hlen_bs : bs.length ≤ k := by simp at hlen; omega
    by_cases hcond : (!isCompact b && (comp[b.1]).isNone) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hcond
      obtain ⟨hb_w, hb_n⟩ := hcond
      let comp' := comp.set b.1 (some b)
      have hne : ∀ {z : Fin k}, z ≠ b → comp'[z.1] = comp[z.1] := fun {z} hz ↦
        Vector.getElem_set_ne b.isLt z.isLt (fun h ↦ hz (Fin.ext h).symm)
      have hset : Finset.univ.filter (fun x : Fin k ↦ (comp'[x.1]).isSome ∧ x ∉ [b]) =
          Finset.univ.filter (fun x : Fin k ↦ (comp[x.1]).isSome ∧ x ∉ []) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
          List.not_mem_nil, not_false_eq_true, and_true]
        by_cases hxb : x = b
        · subst hxb; simp [hb_n]
        · simp [hne hxb, hxb]
      have hexp : WideStateInv H treeAdj isCompact [b] comp' (initSteps + (k - bs.length))
          (steps + 1) :=
        { comp_wide := fun x c hxc ↦ by
            by_cases hxb : x = b
            · subst hxb; simp only [comp', Vector.getElem_set_self, Option.some.injEq] at hxc
              subst hxc; exact ⟨hb_w, hb_w, by simp [comp']⟩
            · rw [hne hxb] at hxc; obtain ⟨hx, hc, hcc⟩ := hinv.comp_wide x c hxc
              exact ⟨hx, hc, by rw [hne (fun h ↦ by simp [h, hb_n] at hcc), hcc]⟩
          comp_reach := fun x c hxc hx hc ↦ by
            by_cases hxb : x = b
            · subst hxb; simp only [comp', Vector.getElem_set_self, Option.some.injEq] at hxc
              subst hxc; exact Reachable.rfl
            · rw [hne hxb] at hxc; exact hinv.comp_reach x c hxc hx hc
          closed := fun x c hxc hnq y hxy hy ↦ by
            simp only [List.mem_singleton] at hnq; rw [hne hnq] at hxc
            have hcy := hinv.closed x c hxc (by simp) y hxy hy
            rw [hne (fun h ↦ by simp [h, hb_n] at hcy), hcy]
          steps_eq := by
            rw [hset]; have := hinv.steps_eq; rw [List.length_cons] at hlen this; omega }
      have hfuel :
          [b].length + (Finset.univ.filter fun v : Fin k ↦ comp'[v.1] = none).card ≤ k := by
        have hsub : Finset.univ.filter (fun v : Fin k ↦ comp'[v.1] = none) ⊆ Finset.univ.erase b :=
          fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ by simp [comp', h] at hv, Finset.mem_univ v⟩
        have hcard := (Finset.card_le_card hsub).trans_eq
          (Finset.card_erase_of_mem (Finset.mem_univ b))
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        have hkpos : 0 < k := b.pos; simp only [List.length_singleton]; omega
      obtain ⟨hend, hcs, hpres⟩ := wideExploreLoop_inv hH k [b] comp' (steps + 1) hexp hb_w
        (by simp [comp']) (List.nodup_singleton b)
        (fun v hv ↦ by simp only [List.mem_singleton] at hv; subst hv; simp [comp']) hfuel
      refine computeWideCompsAux_inv hH isCompact initSteps bs _ _ hlen_bs hend fun w hw hcw ↦ by
        by_cases hwb : w = b
        · subst hwb; rw [hcs]; rfl
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hcov w (by simp [hwb, hw]) hcw)
          have hc' : comp'[w.1] = some c := by rw [hne hwb, hc]
          rw [hpres w (by simp [hc']), hc']; rfl
    · rw [ite_eq_right hcond]
      have hinv' : WideStateInv H treeAdj isCompact [] comp (initSteps + (k - bs.length))
          (steps + 1) :=
        { hinv with
          steps_eq := by
            have h := hinv.steps_eq
            rw [List.length_cons] at hlen h
            omega }
      refine computeWideCompsAux_inv hH isCompact initSteps bs comp (steps + 1) hlen_bs hinv'
        fun w hw hcw ↦ by
          by_cases hwb : w = b
          · subst hwb; simp only [Bool.and_eq_true, Bool.not_eq_true',
              Option.isNone_iff_eq_none, not_and] at hcond
            exact Option.isSome_iff_ne_none.mpr (hcond hcw)
          · exact hcov w (by simp [hwb, hw]) hcw

/-- Full correctness and exact linear step-count bound for `computeWideComps` on any graph `H`
represented by `treeAdj`. -/
theorem computeWideComps_spec {k : ℕ} {treeAdj : AdjListGraph k} {H : SimpleGraph (Fin k)}
    (hH : treeAdj.Represents H) (isCompact : Fin k → Bool) (steps : ℕ := 0) :
    let res := computeWideComps treeAdj isCompact steps
    (∀ b : Fin k, (res.1[b.1]).isSome = true ↔ isCompact b = false) ∧
    (∀ b c : Fin k, res.1[b.1] = some c → isCompact c = false ∧ res.1[c.1] = some c) ∧
    (∀ {b₁ b₂ : Fin k} (hb₁ : isCompact b₁ = false) (hb₂ : isCompact b₂ = false),
      res.1[b₁.1] = res.1[b₂.1] ↔
        (H.induce {b | isCompact b = false}).connectedComponentMk ⟨b₁, hb₁⟩ =
          (H.induce {b | isCompact b = false}).connectedComponentMk ⟨b₂, hb₂⟩) ∧
    res.2 ≤ steps + k + k + k + ∑ b : Fin k, (treeAdj.adj b).length := by
  let init := replicateVecSteps k (none : Option (Fin k)) steps
  have hinit : init.2 = steps + k := replicateVecSteps_steps k none steps
  obtain ⟨hend, hcov⟩ := computeWideCompsAux_inv hH isCompact (steps + k) (List.finRange k)
    init.1 init.2 (by simp)
    { comp_wide := fun _ _ h ↦ by simp [init] at h
      comp_reach := fun _ _ h ↦ by simp [init] at h
      closed := fun _ _ h ↦ by simp [init] at h
      steps_eq := by simp [init, hinit] }
    (fun b hb _ ↦ absurd (List.mem_finRange b) hb)
  refine ⟨fun b ↦ ⟨fun h ↦ let ⟨c, hc⟩ := Option.isSome_iff_exists.mp h;
      (hend.comp_wide b c hc).1, hcov b⟩, fun b c h ↦ (hend.comp_wide b c h).2,
    fun {b₁ b₂} hb₁ hb₂ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · obtain ⟨c, hc₁⟩ := Option.isSome_iff_exists.mp (hcov b₁ hb₁)
    have hc₂ : (computeWideCompsAux treeAdj isCompact (List.finRange k) init.1 init.2).1[b₂.1] =
        some c := h.symm.trans hc₁
    have hcc := (hend.comp_wide b₁ c hc₁).2.1
    exact ConnectedComponent.eq.mpr
      ((hend.comp_reach b₁ c hc₁ hb₁ hcc).trans (hend.comp_reach b₂ c hc₂ hb₂ hcc).symm)
  · obtain ⟨c, hc₁⟩ := Option.isSome_iff_exists.mp (hcov b₁ hb₁)
    obtain ⟨q⟩ := ConnectedComponent.eq.mp h
    suffices ∀ {x y : {b | isCompact b = false}}, (H.induce {b | isCompact b = false}).Walk x y →
        (computeWideCompsAux treeAdj isCompact (List.finRange k) init.1 init.2).1[x.1.1] = some c →
        (computeWideCompsAux treeAdj isCompact (List.finRange k) init.1 init.2).1[y.1.1] = some c
      from hc₁.trans (this q hc₁).symm
    intro x y p; induction p with
    | nil => exact id
    | @cons a a' _ hadj _ ih => intro ha; exact ih (hend.closed a.1 c ha (by simp) a'.1 hadj a'.2)
  · have hsum := hend.steps_eq
    have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter fun x : Fin k ↦
      ((computeWideCompsAux treeAdj isCompact (List.finRange k) init.1 init.2).1[x.1]).isSome ∧
        x ∉ []) (f := fun x ↦ 1 + (treeAdj.adj x).length) fun _ ↦ Nat.zero_le _
    have hrhs : ∑ x : Fin k, (1 + (treeAdj.adj x).length) =
        k + ∑ x : Fin k, (treeAdj.adj x).length := by simp [Finset.sum_add_distrib]
    change (computeWideCompsAux treeAdj isCompact (List.finRange k) init.1 init.2).2 ≤ _
    omega

/-- When `treeAdj` represents a tree `T` on `Fin k`, `computeWideComps treeAdj isCompact steps`
terminates in at most `steps + 5 * k` steps. -/
theorem computeWideComps_steps_le_of_isTree {k : ℕ} {treeAdj : AdjListGraph k}
    {T : SimpleGraph (Fin k)} (hT_rep : treeAdj.Represents T) (hT : T.IsTree)
    (isCompact : Fin k → Bool) (steps : ℕ := 0) :
    (computeWideComps treeAdj isCompact steps).2 ≤ steps + 5 * k := by
  have h1 := (computeWideComps_spec hT_rep isCompact steps).2.2.2
  have h2 := hT_rep.sum_adj_length_of_isTree hT; omega

end WideComponents

end Papers.arxiv_2607_07111
